/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.UniformOn
public import TauCeti.Combinatorics.Tree.Plane.Labelling.Fringe
public import TauCeti.Combinatorics.Tree.Plane.Labelling.Positive
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# The uniform labelled tree with positive labels and its fringe subtrees

Give the root of a labelled tree with `n` edges the label `i` instead of `0`, by adding `i` to all
labels. The set `LabelledTree.positive n i` consists of the labelled trees whose labels are then all
positive, and `LabelledTree.positiveLaw n i` is the uniform law on it: the law of a uniform labelled
tree started at the label `i` and conditioned to have positive labels.

This law has a spatial Markov property at the vertices of a tree. Let `E` be an event that does not
depend on the fringe subtrees at finitely many pairwise incomparable addresses `u`, and suppose
that `u` has the label `b u` on `E`. Given `E` and the numbers of edges `m u` of these fringe
subtrees, the fringe subtrees are independent, with the laws `positiveLaw (m u) (b u)`. The
statement is multiplied through by the probability of the conditioning, so that no event is assumed
to have positive probability. The proof counts: exchanging the fringe subtree at `u` with an
independent labelled tree of the same size is an involution.

## Main definitions

* `TauCeti.LabelledTree.positive n i`: the labelled trees with `n` edges whose labels are positive
  when `i` is added to them.
* `TauCeti.LabelledTree.positiveLaw n i`: the uniform law on `positive n i`.

## Main statements

* `TauCeti.LabelledTree.positiveLaw_eq_cond`: the law `positiveLaw n i` is the uniform law on all
  labelled trees conditioned on `positive n i`.
* `TauCeti.LabelledTree.isProbabilityMeasure_positiveLaw`: it is a probability measure for `0 < i`.
* `TauCeti.LabelledTree.positiveLaw_real_exists_hasFringe`: the Markov property at one address.
* `TauCeti.LabelledTree.positiveLaw_real_forall_exists_hasFringe`: the Markov property at finitely
  many pairwise incomparable addresses.

## References

* J.-F. Le Gall, *A conditional limit theorem for tree-indexed random walk*, Stochastic Process.
  Appl. 116 (2006), 539–567, §5, for the Markov property at the first hits of a level.
  https://www.imo.universite-paris-saclay.fr/~jean-francois.le-gall/Invar.pdf
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.PlaneTree TauCeti.Probability

namespace TauCeti.LabelledTree

variable {n m i : ℕ} {u : List ℕ}

/-! ### Labelled trees with positive labels -/

/-- The labelled trees with `n` edges all of whose labels become positive when `i` is added to
them. -/
def positive (n i : ℕ) : Set (LabelledTree n) :=
  {x | ∀ v ∈ x.val.1.vertices, 0 < (i : ℤ) + x.val.2 v}

@[simp] theorem mem_positive_iff {x : LabelledTree n} :
    x ∈ positive n i ↔ ∀ v ∈ x.val.1.vertices, 0 < (i : ℤ) + x.val.2 v :=
  Iff.rfl

/-- The number of labelled trees with positive labels is `positiveLabelCount i n`. -/
@[simp] theorem ncard_positive (n i : ℕ) : (positive n i).ncard = positiveLabelCount i n := by
  rw [positiveLabelCount_def, ← Nat.card_coe_set_eq]
  rfl

/-- There is a labelled tree with positive labels exactly when the label of the root is positive:
then all labels may be equal. -/
@[simp] theorem positive_nonempty_iff : (positive n i).Nonempty ↔ 0 < i := by
  refine ⟨fun ⟨x, hx⟩ ↦ by simpa [x.property.2.apply_nil] using hx [] (by simp), fun hi ↦ ?_⟩
  have : 0 < positiveLabelCount (n + 1) n := by
    rw [positiveLabelCount_eq_of_lt n.lt_succ_self]
    have := succ_mul_catalan_eq_centralBinom n
    have := n.centralBinom_pos
    exact Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero fun h ↦ by simp_all)
  rw [← ncard_positive, Set.ncard_pos] at this
  obtain ⟨x, -⟩ := this
  -- The anonymous constructor unfolds the `@[expose]` definition `LabelledTree` to its subtype, as
  -- recorded by `labelledTree_def`.
  exact ⟨⟨(x.val.1, 0), x.property.1, (isLabelling_def _ _).2 (by simp)⟩,
    fun v _ ↦ by simpa using hi⟩

/-- The fringe subtree of a tree with positive labels has positive labels, when started at the label
of its root. -/
theorem HasFringe.mem_positive {x : LabelledTree n} {y : LabelledTree m} (h : x.HasFringe u y)
    (hx : x ∈ positive n i) {b : ℕ} (hb : (i : ℤ) + x.val.2 u = b) : y ∈ positive m b := by
  intro v hv
  have := hx _ (h.append_mem_vertices_iff.2 hv)
  rw [h.apply_append hv] at this
  omega

/-- Replacing a fringe subtree by a tree with positive labels, started at the label of the root of
the fringe subtree, keeps the labels positive. -/
theorem graft_mem_positive {x : LabelledTree n} {y : LabelledTree m}
    {h : ∃ z : LabelledTree m, x.HasFringe u z} (hx : x ∈ positive n i) {b : ℕ}
    (hb : (i : ℤ) + x.val.2 u = b) (hy : y ∈ positive m b) : x.graft u y h ∈ positive n i := by
  intro v hv
  have hgr := hasFringe_graft (h := h) (y := y)
  have hag := agreeOff_graft (h := h) (y := y)
  by_cases huv : u <+: v
  · obtain ⟨w, rfl⟩ := huv
    have hw := hgr.append_mem_vertices_iff.1 hv
    have := hy w hw
    rw [hgr.apply_append hw, ← hag.apply_self]
    omega
  · obtain ⟨h₁, h₂⟩ := agreeOff_def.1 hag v (by simp [huv])
    exact h₂ ▸ hx v (h₁.2 hv)

/-! ### The uniform law -/

/-- The discrete measurable-space structure on labelled plane trees with `n` edges. -/
instance instMeasurableSpace (n : ℕ) : MeasurableSpace (LabelledTree n) := ⊤

instance instDiscreteMeasurableSpace (n : ℕ) : DiscreteMeasurableSpace (LabelledTree n) :=
  ⟨fun _ ↦ trivial⟩

/-- The uniform law on the labelled trees with `n` edges whose labels are positive when `i` is added
to them. For `i = 0` there is no such tree and this is the zero measure. -/
noncomputable def positiveLaw (n i : ℕ) : Measure (LabelledTree n) :=
  uniformOn (positive n i)

/-- The defining formula of `TauCeti.LabelledTree.positiveLaw`. -/
theorem positiveLaw_def (n i : ℕ) : positiveLaw n i = uniformOn (positive n i) := (rfl)

/-- The law `positiveLaw n i` is that of a uniform labelled tree with `n` edges, conditioned to have
positive labels when started at the label `i`. -/
theorem positiveLaw_eq_cond (n i : ℕ) :
    positiveLaw n i = (uniformOn (Set.univ : Set (LabelledTree n)))[|positive n i] := by
  rw [Set.finite_univ.cond_uniformOn, Set.univ_inter, positiveLaw_def]

/-- The probability of an event under `positiveLaw n i`, by counting. -/
theorem positiveLaw_real_apply (n i : ℕ) (A : Set (LabelledTree n)) :
    (positiveLaw n i).real A = (positive n i ∩ A).ncard / positiveLabelCount i n := by
  rw [positiveLaw_def, measureReal_def, uniformOn_toReal, ← ncard_positive,
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]

@[simp] theorem positiveLaw_zero_right (n : ℕ) : positiveLaw n 0 = 0 := by
  rw [positiveLaw_def, uniformOn_eq_zero]
  exact .inr (Set.not_nonempty_iff_eq_empty.1 (by simp))

/-- For a positive label of the root, `positiveLaw n i` is a probability measure. -/
theorem isProbabilityMeasure_positiveLaw (n : ℕ) (hi : 0 < i) :
    IsProbabilityMeasure (positiveLaw n i) :=
  isProbabilityMeasure_uniformOn (Set.toFinite _) (positive_nonempty_iff.2 hi)

/-! ### The Markov property -/

open Classical in
/-- Exchange the fringe subtree of a labelled tree at `u` with a second labelled tree, if the two
have the same number of edges. -/
private noncomputable def exchange (u : List ℕ) (p : LabelledTree n × LabelledTree m) :
    LabelledTree n × LabelledTree m :=
  if h : ∃ z : LabelledTree m, p.1.HasFringe u z then (p.1.graft u p.2 h, h.choose) else p

private theorem exchange_of_hasFringe {x : LabelledTree n} {y z : LabelledTree m}
    (hz : x.HasFringe u z) : exchange u (x, y) = (x.graft u y ⟨z, hz⟩, z) := by
  have h : ∃ z : LabelledTree m, x.HasFringe u z := ⟨z, hz⟩
  rw [exchange, dite_eq_left h, h.choose_spec.unique hz]

private theorem exchange_exchange {x : LabelledTree n} {y z : LabelledTree m}
    (hz : x.HasFringe u z) : exchange u (exchange u (x, y)) = (x, y) := by
  rw [exchange_of_hasFringe hz, exchange_of_hasFringe hasFringe_graft, graft_graft hz]

variable {E : Set (LabelledTree n)} {b : ℕ}

/-- Exchanging the fringe subtree at `u` with an independent tree shows that the number of trees in
`E` with a fringe subtree in `A` is proportional to the number of trees with positive labels in
`A`. -/
private theorem ncard_mul_positiveLabelCount
    (hE : ∀ x ∈ E, ∀ x', AgreeOff {u} x x' → x' ∈ E) (hb : ∀ x ∈ E, (i : ℤ) + x.val.2 u = b)
    (A : Set (LabelledTree m)) :
    (positive n i ∩ {x | x ∈ E ∧ ∃ y ∈ A, x.HasFringe u y}).ncard * positiveLabelCount b m =
      (positive n i ∩ {x | x ∈ E ∧ ∃ y : LabelledTree m, x.HasFringe u y}).ncard *
        (positive m b ∩ A).ncard := by
  rw [← ncard_positive, ← Set.ncard_prod, ← Set.ncard_prod]
  refine Set.BijOn.ncard_eq (f := exchange u) (Set.InvOn.bijOn (f' := exchange u) ⟨?_, ?_⟩ ?_ ?_)
  · rintro ⟨x, y⟩ ⟨⟨-, -, z, -, hz⟩, -⟩
    exact exchange_exchange hz
  · rintro ⟨x, y⟩ ⟨⟨-, -, z, hz⟩, -⟩
    exact exchange_exchange hz
  · rintro ⟨x, y⟩ ⟨⟨hx, hxE, z, hzA, hz⟩, hy⟩
    rw [exchange_of_hasFringe hz]
    exact ⟨⟨graft_mem_positive hx (hb x hxE) hy, hE x hxE _ agreeOff_graft, y, hasFringe_graft⟩,
      hz.mem_positive hx (hb x hxE), hzA⟩
  · rintro ⟨x, y⟩ ⟨⟨hx, hxE, z, hz⟩, hy, hyA⟩
    rw [exchange_of_hasFringe hz]
    exact ⟨⟨graft_mem_positive hx (hb x hxE) hy, hE x hxE _ agreeOff_graft, y, hyA,
      hasFringe_graft⟩, hz.mem_positive hx (hb x hxE)⟩

/-- **The Markov property at an address.** Let `E` be an event that does not depend on the strict
descendants of the address `u`, and on which `u` has the label `b` when the root has the label `i`.
Given `E` and that there is a fringe subtree at `u` with `m` edges, this fringe subtree has the law
`positiveLaw m b`. -/
theorem positiveLaw_real_exists_hasFringe
    (hE : ∀ x ∈ E, ∀ x', AgreeOff {u} x x' → x' ∈ E) (hb : ∀ x ∈ E, (i : ℤ) + x.val.2 u = b)
    (A : Set (LabelledTree m)) :
    (positiveLaw n i).real {x | x ∈ E ∧ ∃ y ∈ A, x.HasFringe u y} =
      (positiveLaw n i).real {x | x ∈ E ∧ ∃ y : LabelledTree m, x.HasFringe u y} *
        (positiveLaw m b).real A := by
  have key := ncard_mul_positiveLabelCount hE hb A
  simp only [positiveLaw_real_apply]
  rcases Nat.eq_zero_or_pos b with rfl | hpos
  · -- A tree with positive labels has no vertex with the label `0`.
    have : positive n i ∩ {x | x ∈ E ∧ ∃ y ∈ A, x.HasFringe u y} = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro x ⟨hx, hxE, y, -, hy⟩
      simpa using positive_nonempty_iff.1 ⟨y, hy.mem_positive hx (hb x hxE)⟩
    simp [this]
  · have hne : (positiveLabelCount b m : ℝ) ≠ 0 := by
      rw [← ncard_positive, Nat.cast_ne_zero]
      exact ((Set.ncard_pos (Set.toFinite _)).2 (positive_nonempty_iff.2 hpos)).ne'
    rw [div_mul_div_comm, mul_comm (positiveLabelCount i n : ℝ), ← div_div, ← Nat.cast_mul, ← key,
      Nat.cast_mul, mul_div_cancel_right₀ _ hne]

/-- **The Markov property at incomparable addresses.** Let `U` be a finite set of pairwise
incomparable addresses, and `E` an event that, for every `u ∈ U`, does not depend on the strict
descendants of `u`, and on which `u` has the label `b u` when the root has the label `i`. Given `E`
and that there is a fringe subtree with `m u` edges at every `u ∈ U`, these fringe subtrees are
independent, and that at `u` has the law `positiveLaw (m u) (b u)`. -/
theorem positiveLaw_real_forall_exists_hasFringe {U : Finset (List ℕ)}
    (hU : IsAntichain (· <+: ·) (U : Set (List ℕ)))
    (hE : ∀ u ∈ U, ∀ x ∈ E, ∀ x', AgreeOff {u} x x' → x' ∈ E) {b : List ℕ → ℕ}
    (hb : ∀ u ∈ U, ∀ x ∈ E, (i : ℤ) + x.val.2 u = b u) (m : List ℕ → ℕ)
    (A : ∀ u, Set (LabelledTree (m u))) :
    (positiveLaw n i).real {x | x ∈ E ∧ ∀ u ∈ U, ∃ y ∈ A u, x.HasFringe u y} =
      (positiveLaw n i).real
          {x | x ∈ E ∧ ∀ u ∈ U, ∃ y : LabelledTree (m u), x.HasFringe u y} *
        ∏ u ∈ U, (positiveLaw (m u) (b u)).real (A u) := by
  induction U using Finset.induction_on generalizing E with
  | empty => simp
  | insert w U hw ih =>
    simp only [Finset.forall_mem_insert] at hE hb
    rw [Finset.coe_insert] at hU
    -- The fringe subtrees at `w` and at `u ∈ U` do not depend on each other.
    have hwU {u : List ℕ} (hu : u ∈ U) : ¬w <+: u ∧ ¬u <+: w := by
      have hne : w ≠ u := fun h ↦ hw (h ▸ hu)
      exact ⟨hU (by simp) (by simp [hu]) hne, hU (by simp [hu]) (by simp) hne.symm⟩
    -- Use the property at `w` for the event `E` with fringe subtrees in `A u` for `u ∈ U`, then the
    -- induction hypothesis for the event `E` with a fringe subtree with `m w` edges at `w`.
    have h₁ := positiveLaw_real_exists_hasFringe (n := n) (i := i) (u := w) (b := b w)
      (E := {x | x ∈ E ∧ ∀ u ∈ U, ∃ y ∈ A u, x.HasFringe u y})
      (fun x hx x' hxx' ↦ ⟨hE.1 x hx.1 x' hxx', fun u hu ↦
        let ⟨y, hyA, hy⟩ := hx.2 u hu
        ⟨y, hyA, hy.of_agreeOff hxx' (hwU hu).2 (hwU hu).1⟩⟩)
      (fun x hx ↦ hb.1 x hx.1) (A w)
    have h₂ := ih (E := {x | x ∈ E ∧ ∃ y : LabelledTree (m w), x.HasFringe w y})
      (hU.subset (Set.subset_insert _ _))
      (fun u hu x hx x' hxx' ↦ ⟨hE.2 u hu x hx.1 x' hxx',
        let ⟨y, hy⟩ := hx.2
        ⟨y, hy.of_agreeOff hxx' (hwU hu).1 (hwU hu).2⟩⟩)
      (fun u hu x hx ↦ hb.2 u hu x hx.1)
    simp only [Set.mem_ofPred_eq, and_assoc, and_comm (a := ∀ u ∈ U, _)] at h₁ h₂
    simp only [Finset.forall_mem_insert, Finset.prod_insert hw]
    rw [h₁, h₂, mul_assoc, mul_comm (∏ u ∈ U, _)]

end TauCeti.LabelledTree
