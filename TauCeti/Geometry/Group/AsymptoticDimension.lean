/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Group.WordMetric.Space
public import TauCeti.GroupTheory.Finiteness
public import TauCeti.Topology.MetricSpace.AsymptoticDimension.CoarseEmbedding
public import TauCeti.Topology.MetricSpace.AsymptoticDimension.Product
public import Mathlib.GroupTheory.Schreier
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Finite.Lattice

/-!
# The asymptotic dimension of a finitely generated group

The asymptotic dimension of a generating family `P` of a group is the asymptotic dimension of its
word metric, `P.asdim = Metric.asdim P.WithWordMetric`. For finite families it does not depend on
the family, because the change of generators is bi-Lipschitz, so a finitely generated group `G`
has an asymptotic dimension `Group.asdim G : ℕ∞`, computed by any finite generating family
(`Group.asdim_eq`).

The comparisons between groups all come from one fact: for finite generating families, a
homomorphism with finite kernel is a coarse embedding of word metrics
(`Group.Generators.isCoarseEmbedding_map`). It is Lipschitz, and the elements whose images have
bounded word length form finitely many cosets of the kernel, so they have bounded word length.

## Main definitions

* `Group.Generators.asdim P`: the asymptotic dimension of the word metric of `P`.
* `Group.asdim G`: the asymptotic dimension of a finitely generated group.
* `Group.Generators.prod P Q`: the generating family of `G × H` made of the generators of the two
  factors.

## Main statements

* `Group.Generators.asdim_eq_asdim`: finite generating families give the same asymptotic dimension.
* `Group.asdim_le_of_finite_ker`, `Group.asdim_le_of_injective`, `Subgroup.asdim_le`: a
  homomorphism with finite kernel, in particular an injective one or the inclusion of a finitely
  generated subgroup, does not decrease the asymptotic dimension of the source.
* `Group.asdim_eq_of_surjective`, `QuotientGroup.asdim_eq`, `Subgroup.asdim_eq_of_finiteIndex`,
  `MulEquiv.asdim_eq`: equality along surjections with finite kernel, in particular for the
  quotient by a finite normal subgroup, for a subgroup of finite index, and along isomorphisms.
* `Group.asdim_eq_of_quasiIsometric`: groups with quasi-isometric word metrics have the same
  asymptotic dimension.
* `Group.asdim_prod_le`: `Group.asdim (G × H) ≤ Group.asdim G + Group.asdim H`.
* `Group.asdim_eq_zero_iff`: a finitely generated group has asymptotic dimension `0` if and only if
  it is finite.

## References

* G. Bell, *Asymptotic dimension*, Office Hour 11 of M. Clay and D. Margalit (eds.),
  *Office Hours with a Geometric Group Theorist*, Princeton University Press (2017),
  Theorem 11.3 and Exercise 13.
* G. Bell and A. Dranishnikov, *Asymptotic dimension*, Topology Appl. 155 (2008), 1265–1296.
-/

public section

open Function Metric Set

namespace Group

variable {G H ι κ : Type*} [Group G] [Group H]

namespace Generators

variable (P : Generators G ι)

/-! ### The asymptotic dimension of a generating family -/

/-- The asymptotic dimension of the word metric of the generating family `P`. -/
@[to_additive /-- The asymptotic dimension of the additive word metric of the generating family
`P`. -/]
noncomputable def asdim : ℕ∞ :=
  Metric.asdim P.WithWordMetric

/-- Unfolds `Group.Generators.asdim`. -/
@[to_additive /-- Unfolds `AddGroup.Generators.asdim`. -/]
theorem asdim_def : P.asdim = Metric.asdim P.WithWordMetric :=
  (rfl)

/-- The distance between the images of two points under a homomorphism, read in the word
metrics, is the target word length of the image of the quotient of their preimages. -/
@[to_additive /-- The distance between the images of two points under an additive homomorphism,
read in the word metrics, is the target word length of the image of the difference of their
preimages. -/]
private theorem dist_map (Q : Generators H κ) (f : G →* H) (x y : P.WithWordMetric) :
    dist ((Q.toWithWordMetric ∘ f ∘ P.toWithWordMetric.symm) x)
        ((Q.toWithWordMetric ∘ f ∘ P.toWithWordMetric.symm) y) =
      Q.wordLength (f ((P.toWithWordMetric.symm x)⁻¹ * P.toWithWordMetric.symm y)) := by
  simp only [comp_apply, Q.dist_toWithWordMetric, map_mul, map_inv]

/-- A homomorphism is a coarse embedding of word metrics if and only if bounds on the word
lengths of elements give bounds on the word lengths of their images, and conversely. -/
@[to_additive /-- An additive homomorphism is a coarse embedding of word metrics if and only if
bounds on the word lengths of elements give bounds on the word lengths of their images, and
conversely. -/]
theorem isCoarseEmbedding_map_iff (Q : Generators H κ) (f : G →* H) :
    IsCoarseEmbedding (Q.toWithWordMetric ∘ f ∘ P.toWithWordMetric.symm) ↔
      (∀ R : ℝ, ∃ S : ℝ, ∀ g, (P.wordLength g : ℝ) ≤ R → (Q.wordLength (f g) : ℝ) ≤ S) ∧
        ∀ S : ℝ, ∃ R : ℝ, ∀ g, (Q.wordLength (f g) : ℝ) ≤ S → (P.wordLength g : ℝ) ≤ R := by
  have hP (g : G) : P.toWithWordMetric.symm (P.toWithWordMetric g) = g := by simp
  rw [isCoarseEmbedding_iff, bornologous_iff]
  refine and_congr
    (forall_congr' fun R ↦ exists_congr fun S ↦ ⟨fun h g hg ↦ ?_, fun h x y hxy ↦ ?_⟩)
    (forall_congr' fun S ↦ exists_congr fun R ↦ ⟨fun h g hg ↦ ?_, fun h x y hxy ↦ ?_⟩)
  · simpa [P.dist_map, hP] using
      h (P.toWithWordMetric 1) (P.toWithWordMetric g) (by simpa [P.dist_toWithWordMetric] using hg)
  · rw [P.dist_map]
    exact h _ (by rwa [← P.dist_eq_wordLength])
  · simpa [P.dist_toWithWordMetric] using
      h (P.toWithWordMetric 1) (P.toWithWordMetric g) (by simpa [P.dist_map, hP] using hg)
  · rw [P.dist_eq_wordLength]
    exact h _ (by rwa [← P.dist_map])

/-- **Homomorphisms with finite kernel are coarse embeddings.** For finite generating families,
a homomorphism with finite kernel is a coarse embedding of the word metrics. -/
@[to_additive /-- **Additive homomorphisms with finite kernel are coarse embeddings.** For finite
generating families, an additive homomorphism with finite kernel is a coarse embedding of the word
metrics. -/]
theorem isCoarseEmbedding_map [Finite ι] [Finite κ] (Q : Generators H κ) {f : G →* H}
    (hf : Finite f.ker) : IsCoarseEmbedding (Q.toWithWordMetric ∘ f ∘ P.toWithWordMetric.symm) := by
  refine (P.isCoarseEmbedding_map_iff Q f).2 ⟨fun R ↦ ?_, fun S ↦ ?_⟩
  · -- The homomorphism multiplies word lengths by at most the longest image of a generator.
    let M := ⨆ i, Q.wordLength (f (P.val i))
    refine ⟨M * R, fun g hg ↦ ?_⟩
    have h := P.wordLength_map_le_mul Q f
      (fun i ↦ Finite.le_ciSup (fun i ↦ Q.wordLength (f (P.val i))) i) g
    calc (Q.wordLength (f g) : ℝ) ≤ M * P.wordLength g := by exact_mod_cast h
      _ ≤ M * R := by gcongr
  · -- The elements whose images are short lie in finitely many cosets of the kernel.
    have hfin : {g | Q.wordLength (f g) ≤ ⌈S⌉₊}.Finite := by
      refine (Q.finite_setOf_wordLength_le ⌈S⌉₊).preimage' fun h _ ↦ ?_
      rcases (f ⁻¹' {h}).eq_empty_or_nonempty with he | ⟨a, ha⟩
      · simp [he]
      · refine ((Set.toFinite (f.ker : Set G)).image (a * ·)).subset fun x hx ↦
          ⟨a⁻¹ * x, ?_, by simp⟩
        rw [mem_preimage, mem_singleton_iff] at ha hx
        simp [MonoidHom.mem_ker, ha, hx]
    obtain ⟨R, hR⟩ := (hfin.image P.wordLength).bddAbove
    exact ⟨R, fun g hg ↦ by exact_mod_cast hR ⟨g, Nat.cast_le.1 (hg.trans (Nat.le_ceil S)), rfl⟩⟩

/-- A homomorphism with finite kernel does not decrease asymptotic dimension, computed for
finite generating families. -/
@[to_additive /-- An additive homomorphism with finite kernel does not decrease asymptotic
dimension, computed for finite generating families. -/]
theorem asdim_le_of_finite_ker [Finite ι] [Finite κ] (Q : Generators H κ) {f : G →* H}
    (hf : Finite f.ker) : P.asdim ≤ Q.asdim :=
  (P.isCoarseEmbedding_map Q hf).asdim_le

/-- A surjective homomorphism with finite kernel preserves asymptotic dimension, computed for
finite generating families. -/
@[to_additive /-- A surjective additive homomorphism with finite kernel preserves asymptotic
dimension, computed for finite generating families. -/]
theorem asdim_eq_of_surjective [Finite ι] [Finite κ] (Q : Generators H κ) {f : G →* H}
    (hf : Surjective f) (hker : Finite f.ker) : P.asdim = Q.asdim :=
  (isCoarseEquivalence_iff.2 ⟨P.isCoarseEmbedding_map Q hker, 0, fun y ↦ by
    obtain ⟨g, hg⟩ := hf (Q.toWithWordMetric.symm y)
    exact ⟨P.toWithWordMetric g, by simp [hg]⟩⟩).asdim_eq

/-- **Independence of the generators.** Two finite generating families of a group give the same
asymptotic dimension. -/
@[to_additive /-- **Independence of the generators.** Two finite generating families of an
additive group give the same asymptotic dimension. -/]
theorem asdim_eq_asdim [Finite ι] [Finite κ] (Q : Generators G κ) : P.asdim = Q.asdim :=
  P.asdim_eq_of_surjective Q (f := MonoidHom.id G) surjective_id
    (by rw [MonoidHom.ker_id]; infer_instance)

/-! ### Products -/

/-- The generating family of `G × H` made of the generators of `G` in the first factor and the
generators of `H` in the second. -/
@[to_additive /-- The generating family of `G × H` made of the generators of `G` in the first
summand and the generators of `H` in the second. -/]
def prod (Q : Generators H κ) : Generators (G × H) (ι ⊕ κ) where
  val := Sum.elim (fun i ↦ (P.val i, 1)) fun k ↦ (1, Q.val k)
  closure_eq_top := by
    have hS : range (Sum.elim (fun i ↦ (P.val i, 1)) fun k ↦ ((1 : G), Q.val k)) =
        MonoidHom.inl G H '' range P.val ∪ MonoidHom.inr G H '' range Q.val := by
      ext; simp
    rw [eq_top_iff]
    rintro ⟨g, h⟩ -
    rw [← Prod.fst_mul_snd (g, h), hS]
    refine Subgroup.mul_mem _ ?_ ?_
    · refine Subgroup.closure_mono subset_union_left ?_
      rw [← MonoidHom.map_closure, P.closure_eq_top]
      exact ⟨g, Subgroup.mem_top g, rfl⟩
    · refine Subgroup.closure_mono subset_union_right ?_
      rw [← MonoidHom.map_closure, Q.closure_eq_top]
      exact ⟨h, Subgroup.mem_top h, rfl⟩

variable (Q : Generators H κ)

@[to_additive (attr := simp)]
theorem prod_val_inl (i : ι) : (P.prod Q).val (.inl i) = (P.val i, 1) :=
  (rfl)

@[to_additive (attr := simp)]
theorem prod_val_inr (k : κ) : (P.prod Q).val (.inr k) = (1, Q.val k) :=
  (rfl)

/-- The word length of the first coordinate is at most the word length in the product. -/
@[to_additive /-- The word length of the first coordinate is at most the word length in the
product. -/]
theorem wordLength_fst_le (x : G × H) : P.wordLength x.1 ≤ (P.prod Q).wordLength x := by
  simpa using (P.prod Q).wordLength_map_le_mul P (MonoidHom.fst G H) (M := 1)
    (fun i ↦ by cases i <;> simp [P.wordLength_val_le_one]) x

/-- The word length of the second coordinate is at most the word length in the product. -/
@[to_additive /-- The word length of the second coordinate is at most the word length in the
product. -/]
theorem wordLength_snd_le (x : G × H) : Q.wordLength x.2 ≤ (P.prod Q).wordLength x := by
  simpa using (P.prod Q).wordLength_map_le_mul Q (MonoidHom.snd G H) (M := 1)
    (fun i ↦ by cases i <;> simp [Q.wordLength_val_le_one]) x

/-- The word length in the product is at most the sum of the word lengths of the coordinates. -/
@[to_additive /-- The word length in the product is at most the sum of the word lengths of the
coordinates. -/]
theorem prod_wordLength_le_add (x : G × H) :
    (P.prod Q).wordLength x ≤ P.wordLength x.1 + Q.wordLength x.2 := by
  have h₁ := P.wordLength_map_le_mul (P.prod Q) (MonoidHom.inl G H) (M := 1)
    (fun i ↦ by simpa using (P.prod Q).wordLength_val_le_one (.inl i)) x.1
  have h₂ := Q.wordLength_map_le_mul (P.prod Q) (MonoidHom.inr G H) (M := 1)
    (fun k ↦ by simpa using (P.prod Q).wordLength_val_le_one (.inr k)) x.2
  rw [one_mul, MonoidHom.inl_apply] at h₁
  rw [one_mul, MonoidHom.inr_apply] at h₂
  calc (P.prod Q).wordLength x = (P.prod Q).wordLength ((x.1, 1) * (1, x.2)) := by simp
    _ ≤ _ := ((P.prod Q).wordLength_mul_le _ _).trans (add_le_add h₁ h₂)

/-- The word metric of the product family is coarsely the product of the word metrics. -/
@[to_additive /-- The word metric of the product family is coarsely the product of the word
metrics. -/]
private theorem isCoarseEmbedding_prod :
    IsCoarseEmbedding fun x : (P.prod Q).WithWordMetric ↦
      (P.toWithWordMetric ((P.prod Q).toWithWordMetric.symm x).1,
        Q.toWithWordMetric ((P.prod Q).toWithWordMetric.symm x).2) := by
  have hd (x y : (P.prod Q).WithWordMetric) :
      dist (P.toWithWordMetric ((P.prod Q).toWithWordMetric.symm x).1,
          Q.toWithWordMetric ((P.prod Q).toWithWordMetric.symm x).2)
        (P.toWithWordMetric ((P.prod Q).toWithWordMetric.symm y).1,
          Q.toWithWordMetric ((P.prod Q).toWithWordMetric.symm y).2) =
      max (P.wordLength (((P.prod Q).toWithWordMetric.symm x)⁻¹ *
          (P.prod Q).toWithWordMetric.symm y).1 : ℝ)
        (Q.wordLength (((P.prod Q).toWithWordMetric.symm x)⁻¹ *
          (P.prod Q).toWithWordMetric.symm y).2 : ℝ) := by
    simp [Prod.dist_eq, P.dist_toWithWordMetric, Q.dist_toWithWordMetric]
  refine ⟨bornologous_iff.2 fun R ↦ ⟨R, fun x y hxy ↦ ?_⟩, fun S ↦ ⟨2 * S, fun x y hxy ↦ ?_⟩⟩
  · rw [hd]
    rw [(P.prod Q).dist_eq_wordLength] at hxy
    exact max_le ((Nat.cast_le.2 (P.wordLength_fst_le Q _)).trans hxy)
      ((Nat.cast_le.2 (P.wordLength_snd_le Q _)).trans hxy)
  · rw [hd, max_le_iff] at hxy
    rw [(P.prod Q).dist_eq_wordLength]
    calc ((P.prod Q).wordLength _ : ℝ) ≤ P.wordLength _ + Q.wordLength _ := by
          exact_mod_cast P.prod_wordLength_le_add Q _
      _ ≤ 2 * S := by linarith [hxy.1, hxy.2]

/-- The asymptotic dimension of the product family is at most the sum of the asymptotic dimensions
of the two families. -/
@[to_additive /-- The asymptotic dimension of the product family is at most the sum of the
asymptotic dimensions of the two families. -/]
theorem asdim_prod_le : (P.prod Q).asdim ≤ P.asdim + Q.asdim :=
  (P.isCoarseEmbedding_prod Q).asdim_le.trans Metric.asdim_prod_le

/-! ### Finite groups -/

/-- With a finite generating family, the asymptotic dimension vanishes if and only if the group is
finite: at scale `1`, every element is joined to the identity by the prefixes of a word. -/
@[to_additive /-- With a finite generating family, the asymptotic dimension vanishes if and only if
the additive group is finite: at scale `1`, every element is joined to zero by the prefixes of a
word. -/]
theorem asdim_eq_zero_iff [Finite ι] : P.asdim = 0 ↔ Finite G := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · rw [asdim_def, Metric.asdim_eq_zero_iff, asdimLE_zero_iff] at h
    obtain ⟨D, hD⟩ := hasDimZeroAtScale_iff_reflTransGen.1 (h 1)
    have hchain (l : List (ι × Bool)) (k : ℕ) : Relation.ReflTransGen
        (fun a b ↦ a ∈ (univ : Set P.WithWordMetric) ∧ b ∈ univ ∧ dist a b ≤ ((1 : NNReal) : ℝ))
        (P.toWithWordMetric 1) (P.toWithWordMetric (P.wordProd (l.take k))) := by
      induction k with
      | zero => rw [List.take_zero, wordProd_nil]
      | succ k ih =>
        refine ih.tail ⟨mem_univ _, mem_univ _, ?_⟩
        rw [P.dist_toWithWordMetric, NNReal.coe_one]
        exact_mod_cast P.wordLength_inv_wordProd_take_mul_wordProd_take_succ l k
    refine Set.finite_univ_iff.1 ((P.finite_setOf_wordLength_le ⌈(D : ℝ)⌉₊).subset fun g _ ↦ ?_)
    obtain ⟨l, -, rfl⟩ := P.exists_isGeodesic g
    have h := hD _ (mem_univ _) _ (mem_univ _)
      (by simpa only [List.take_length] using hchain l l.length)
    rw [P.dist_toWithWordMetric, inv_one, one_mul] at h
    exact Nat.cast_le.1 (h.trans (Nat.le_ceil _))
  · have : Finite P.WithWordMetric := Finite.of_equiv G P.toWithWordMetric.toEquiv
    exact Metric.asdim_eq_zero_of_boundedSpace

end Generators

/-! ### The asymptotic dimension of a finitely generated group -/

/-- The asymptotic dimension of a finitely generated group: the asymptotic dimension of the word
metric of any finite generating family (`Group.asdim_eq`). -/
@[to_additive /-- The asymptotic dimension of a finitely generated additive group: the asymptotic
dimension of the word metric of any finite generating family (`AddGroup.asdim_eq`). -/]
noncomputable def asdim (G : Type*) [Group G] [IsMulFG G] : ℕ∞ :=
  (Classical.choice (fg_iff_nonempty_finite_generators.1 ‹IsMulFG G›).choose_spec).asdim

/-- The asymptotic dimension of a finitely generated group is that of the word metric of any finite
generating family. -/
@[to_additive /-- The asymptotic dimension of a finitely generated additive group is that of the
word metric of any finite generating family. -/]
theorem asdim_eq [IsMulFG G] (P : Generators G ι) [Finite ι] : asdim G = P.asdim :=
  Generators.asdim_eq_asdim _ P

/-- A finitely generated group has asymptotic dimension at most `n` if and only if the word metric
of one, equivalently of every, finite generating family has. -/
@[to_additive /-- A finitely generated additive group has asymptotic dimension at most `n` if and
only if the word metric of one, equivalently of every, finite generating family has. -/]
theorem asdim_le_iff [IsMulFG G] (P : Generators G ι) [Finite ι] {n : ℕ} :
    asdim G ≤ n ↔ AsdimLE P.WithWordMetric n := by
  rw [asdim_eq P, Generators.asdim_def, Metric.asdim_le_iff]

/-- **Monotonicity.** A homomorphism with finite kernel between finitely generated groups does not
decrease asymptotic dimension. -/
@[to_additive /-- **Monotonicity.** An additive homomorphism with finite kernel between finitely
generated additive groups does not decrease asymptotic dimension. -/]
theorem asdim_le_of_finite_ker [IsMulFG G] [IsMulFG H] {f : G →* H} (hf : Finite f.ker) :
    asdim G ≤ asdim H := by
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.1 ‹IsMulFG G›
  obtain ⟨_, ⟨Q⟩⟩ := fg_iff_nonempty_finite_generators.1 ‹IsMulFG H›
  rw [asdim_eq P, asdim_eq Q]
  exact P.asdim_le_of_finite_ker Q hf

/-- An injective homomorphism between finitely generated groups does not decrease asymptotic
dimension. -/
@[to_additive /-- An injective additive homomorphism between finitely generated additive groups
does not decrease asymptotic dimension. -/]
theorem asdim_le_of_injective [IsMulFG G] [IsMulFG H] {f : G →* H} (hf : Injective f) :
    asdim G ≤ asdim H :=
  asdim_le_of_finite_ker (by rw [(MonoidHom.ker_eq_bot_iff f).2 hf]; infer_instance)

/-- A surjective homomorphism with finite kernel between finitely generated groups preserves
asymptotic dimension. -/
@[to_additive /-- A surjective additive homomorphism with finite kernel between finitely generated
additive groups preserves asymptotic dimension. -/]
theorem asdim_eq_of_surjective [IsMulFG G] [IsMulFG H] {f : G →* H} (hf : Surjective f)
    (hker : Finite f.ker) : asdim G = asdim H := by
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.1 ‹IsMulFG G›
  obtain ⟨_, ⟨Q⟩⟩ := fg_iff_nonempty_finite_generators.1 ‹IsMulFG H›
  rw [asdim_eq P, asdim_eq Q]
  exact P.asdim_eq_of_surjective Q hf hker

/-- **Quasi-isometry invariance.** Finitely generated groups whose word metrics for some finite
generating families are quasi-isometric have the same asymptotic dimension. -/
@[to_additive /-- **Quasi-isometry invariance.** Finitely generated additive groups whose word
metrics for some finite generating families are quasi-isometric have the same asymptotic
dimension. -/]
theorem asdim_eq_of_quasiIsometric [IsMulFG G] [IsMulFG H] (P : Generators G ι)
    (Q : Generators H κ) [Finite ι] [Finite κ]
    (h : QuasiIsometric P.WithWordMetric Q.WithWordMetric) : asdim G = asdim H := by
  rw [asdim_eq P, asdim_eq Q]
  exact h.asdim_eq

/-- **Product theorem.** The asymptotic dimension of a product of finitely generated groups is at
most the sum of the asymptotic dimensions of the factors. -/
@[to_additive /-- **Product theorem.** The asymptotic dimension of a product of finitely generated
additive groups is at most the sum of the asymptotic dimensions of the summands. -/]
theorem asdim_prod_le [IsMulFG G] [IsMulFG H] : asdim (G × H) ≤ asdim G + asdim H := by
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.1 ‹IsMulFG G›
  obtain ⟨_, ⟨Q⟩⟩ := fg_iff_nonempty_finite_generators.1 ‹IsMulFG H›
  rw [asdim_eq P, asdim_eq Q, asdim_eq (P.prod Q)]
  exact P.asdim_prod_le Q

/-- A finitely generated group has asymptotic dimension `0` if and only if it is finite. -/
@[to_additive (attr := simp) /-- A finitely generated additive group has asymptotic dimension `0`
if and only if it is finite. -/]
theorem asdim_eq_zero_iff [IsMulFG G] : asdim G = 0 ↔ Finite G := by
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.1 ‹IsMulFG G›
  rw [asdim_eq P, P.asdim_eq_zero_iff]

/-- A finite group has asymptotic dimension `0`. -/
@[to_additive (attr := simp) /-- A finite additive group has asymptotic dimension `0`. -/]
theorem asdim_of_finite [Finite G] : asdim G = 0 :=
  asdim_eq_zero_iff.2 ‹_›

end Group

/-- Isomorphic finitely generated groups have the same asymptotic dimension. -/
@[to_additive /-- Isomorphic finitely generated additive groups have the same asymptotic
dimension. -/]
theorem MulEquiv.asdim_eq {G H : Type*} [Group G] [Group H] [IsMulFG G] [IsMulFG H]
    (e : G ≃* H) : Group.asdim G = Group.asdim H :=
  Group.asdim_eq_of_surjective (f := e.toMonoidHom) e.surjective
    (by rw [(MonoidHom.ker_eq_bot_iff _).2 e.injective]; infer_instance)

/-- A finitely generated subgroup of a finitely generated group has at most the asymptotic dimension
of the group. -/
@[to_additive /-- A finitely generated additive subgroup of a finitely generated additive group has
at most the asymptotic dimension of the group. -/]
theorem Subgroup.asdim_le {G : Type*} [Group G] [IsMulFG G] (K : Subgroup G) [IsMulFG K] :
    Group.asdim K ≤ Group.asdim G :=
  Group.asdim_le_of_injective K.subtype_injective

/-- A subgroup of finite index of a finitely generated group has the asymptotic dimension of the
group: every element lies within a bounded distance of the subgroup. -/
@[to_additive /-- An additive subgroup of finite index of a finitely generated additive group has
the asymptotic dimension of the group: every element lies within a bounded distance of the
subgroup. -/]
theorem Subgroup.asdim_eq_of_finiteIndex {G : Type*} [Group G] [IsMulFG G] (K : Subgroup G)
    [K.FiniteIndex] : Group.asdim K = Group.asdim G := by
  obtain ⟨_, ⟨P⟩⟩ := Group.fg_iff_nonempty_finite_generators.1 (inferInstance : IsMulFG K)
  obtain ⟨_, ⟨Q⟩⟩ := Group.fg_iff_nonempty_finite_generators.1 ‹IsMulFG G›
  rw [Group.asdim_eq P, Group.asdim_eq Q, Group.Generators.asdim_def,
    Group.Generators.asdim_def]
  refine (isCoarseEquivalence_iff.2 ⟨P.isCoarseEmbedding_map Q (f := K.subtype)
    (by rw [(MonoidHom.ker_eq_bot_iff _).2 K.subtype_injective]; infer_instance),
    ((⨆ q : G ⧸ K, Q.wordLength q.out : ℕ) : ℝ), fun y ↦ ?_⟩).asdim_eq
  obtain ⟨h, hK, hh⟩ := Q.exists_wordLength_le_of_finiteIndex K (Q.toWithWordMetric.symm y)
  refine ⟨P.toWithWordMetric ⟨h, hK⟩, ?_⟩
  rw [dist_comm, Q.dist_eq_wordLength]
  simpa using (Nat.cast_le (α := ℝ)).2 hh

/-- The quotient of a finitely generated group by a finite normal subgroup has the asymptotic
dimension of the group. -/
@[to_additive /-- The quotient of a finitely generated additive group by a finite additive subgroup
has the asymptotic dimension of the group. -/]
theorem QuotientGroup.asdim_eq {G : Type*} [Group G] [IsMulFG G] (N : Subgroup G) [N.Normal]
    [Finite N] : Group.asdim (G ⧸ N) = Group.asdim G :=
  (Group.asdim_eq_of_surjective (QuotientGroup.mk'_surjective N)
    (by rw [QuotientGroup.ker_mk']; infer_instance)).symm
