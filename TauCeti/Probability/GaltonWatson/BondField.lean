/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Combinatorics.Tree.LocallyFinite
import Mathlib.Probability.Independence.InfinitePi

/-!
# Shared Bernoulli bond field on Ulam–Harris trees

To couple Bernoulli(`p`) bond percolation simultaneously across all locally finite plane trees —
and in particular on a random Bienaymé–Galton–Watson tree — we place one Bernoulli(`p`) random set
on all non-root Ulam–Harris words: `TauCeti.Probability.bondField p := setBer({x | x ≠ []}, p)`.
For any fixed tree `T : TauCeti.LocallyFiniteTree`, words outside `T` are never read by the open
cluster of the root `TauCeti.Probability.openRootCluster T ω`, and intersecting the bond field with
the non-root vertices of `T` yields the tree percolation law
`setBer({x | T.IsVertex x ∧ x ≠ []}, p)`. Consequently, the probability under `bondField p` that
`openRootCluster T ω` is infinite agrees with the fixed-tree percolation probability `θ_T(p)`.

At the root, every non-root word decomposes uniquely either as a child edge `[i]` or as a non-root
word `i :: y` (`y ≠ []`) inside the `i`-th subtree. Under `bondField p`, the root-edge indicators
`i ↦ ([i] ∈ ω)` form an i.i.d. Bernoulli(`p`) family, the shifted subtree fields
`i ↦ {y | y ≠ [] ∧ i :: y ∈ ω}` form an i.i.d. family of copies of `bondField p`, and the two
families are mutually independent. This root-splitting law is the input used to identify the open
cluster of a Galton–Watson tree as a thinned Galton–Watson tree and to derive the child recursion
for `θ_T(p)`.

## Main definitions

* `TauCeti.Probability.bondField p`: the Bernoulli(`p`) random set of non-root Ulam–Harris words
  `setBer({x : List ℕ | x ≠ []}, p)`.
* `TauCeti.Probability.openRootCluster T ω`: the set of vertices of `T` all of whose non-root
  prefixes belong to `ω`.
* `TauCeti.Probability.shiftBondField i ω`: the non-root words `y` such that `i :: y ∈ ω`.

## Main statements

* `TauCeti.Probability.map_inter_setBernoulli`: intersecting a Bernoulli random set `setBer(u, p)`
  with `v` yields `setBer(u ∩ v, p)`.
* `TauCeti.Probability.iIndepFun_mem_setBernoulli` and
  `TauCeti.Probability.indepFun_inter_setBernoulli`: coordinate memberships are mutually
  independent under `setBer(u, p)`, and restrictions to disjoint sets are independent.
* `TauCeti.Probability.map_inter_nonRootVertices_bondField`: restricting `bondField p` to the
  non-root vertices of `T` produces the tree percolation law
  `setBer({x | T.IsVertex x ∧ x ≠ []}, p)`.
* `TauCeti.Probability.openRootCluster_inter_nonRootVertices`: the open cluster of the root reads
  the configuration only on the non-root vertices of `T`.
* `TauCeti.Probability.percolationProb_eq_bondField`: for every `T : LocallyFiniteTree` and
  `p : I`, `(bondField p).real {ω | (openRootCluster T ω).Infinite}` equals the tree percolation
  probability `setBer({x | T.IsVertex x ∧ x ≠ []}, p).real {ω | (openRootCluster T ω).Infinite}`.
* `TauCeti.Probability.measurable_bondField_real_openRootCluster_infinite`: the map
  `T ↦ (bondField p).real {ω | (openRootCluster T ω).Infinite}` is measurable.
* `TauCeti.Probability.map_shiftBondField_bondField`,
  `TauCeti.Probability.iIndepFun_shiftBondField_bondField`,
  `TauCeti.Probability.indepFun_rootEdges_shiftBondField_bondField`, and
  `TauCeti.Probability.map_rootEdges_prod_shiftBondField_bondField`: root-edge and shifted-subtree
  laws and independence under `bondField p`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  Chapter 5, Proposition 5.9 and (5.7), p. 141.
-/

public section

noncomputable section

open TauCeti MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace TauCeti.Probability

/-! ### Restriction and independence of Bernoulli random sets -/

/-- Intersecting a set with a fixed set `v` is measurable on `Set ι`. -/
@[fun_prop]
theorem measurable_inter_const {ι : Type*} (v : Set ι) :
    Measurable fun s : Set ι ↦ s ∩ v :=
  measurable_set_iff.2 fun i ↦ (measurable_set_mem i).and measurable_const

/-- Intersecting a Bernoulli random set `setBer(u, p)` with a fixed set `v` gives
`setBer(u ∩ v, p)`. -/
theorem map_inter_setBernoulli {ι : Type*} (u v : Set ι) (p : I) :
    setBer(u, p).map (fun s ↦ s ∩ v) = setBer(u ∩ v, p) := by
  have hcomp : (fun s : Set ι ↦ s ∩ v) ∘ (fun f : ι → Prop ↦ {i | f i}) =
      (fun f : ι → Prop ↦ {i | f i}) ∘ fun f i ↦ f i ∧ i ∈ v := by
    funext f
    ext i
    simp
  have hg : Measurable fun (f : ι → Prop) (i : ι) ↦ f i ∧ i ∈ v :=
    measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i).and measurable_const
  rw [setBernoulli_eq_map, setBernoulli_eq_map,
    Measure.map_map (f := fun f : ι → Prop ↦ {i | f i}) (measurable_inter_const v)
      MeasurableEquiv.setOfPred.measurable, hcomp,
    ← Measure.map_map (g := fun f : ι → Prop ↦ {i | f i})
      MeasurableEquiv.setOfPred.measurable hg,
    Measure.infinitePi_map_pi (f := fun (i : ι) (P : Prop) ↦ P ∧ i ∈ v) _
      (fun _ ↦ measurable_id.and measurable_const)]
  congr 2
  funext i
  rw [map_bernoulliMeasure' (f := fun P : Prop ↦ P ∧ i ∈ v) _ _
    (measurable_id.and measurable_const)]
  simp [Set.mem_inter_iff]

/-- Intersecting `setBer(u, p)` with a subset `v ⊆ u` gives `setBer(v, p)`. -/
theorem map_inter_setBernoulli_of_subset {ι : Type*} {u v : Set ι} (hvu : v ⊆ u) (p : I) :
    setBer(u, p).map (fun s ↦ s ∩ v) = setBer(v, p) := by
  rw [map_inter_setBernoulli, Set.inter_eq_right.2 hvu]

/-- Under `setBer(u, p)`, the indicator of `i ∈ s` has law `Ber(i ∈ u, False, p)`. -/
theorem map_mem_setBernoulli {ι : Type*} (u : Set ι) (i : ι) (p : I) :
    setBer(u, p).map (fun s ↦ i ∈ s) = Ber(i ∈ u, False, p) := by
  rw [setBernoulli_eq_map,
    Measure.map_map (f := fun f : ι → Prop ↦ {j | f j}) (measurable_set_mem i)
      MeasurableEquiv.setOfPred.measurable]
  exact Measure.infinitePi_map_eval _ i

/-- Under `setBer(u, p)`, the coordinate membership indicators `i ↦ (i ∈ s)` are mutually
independent. -/
theorem iIndepFun_mem_setBernoulli {ι : Type*} (u : Set ι) (p : I) :
    iIndepFun (fun (i : ι) (s : Set ι) ↦ i ∈ s) setBer(u, p) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun i ↦ measurable_set_mem i]
  have h1 : ((fun (s : Set ι) (i : ι) ↦ i ∈ s) ∘ fun (f : ι → Prop) ↦ {i | f i}) = id := by
    funext f i
    rfl
  simp_rw [map_mem_setBernoulli]
  rw [setBernoulli_eq_map,
    Measure.map_map (f := fun f : ι → Prop ↦ {i | f i}) (by fun_prop)
      MeasurableEquiv.setOfPred.measurable, h1, Measure.map_id]

/-- Extending a predicate on a subtype `v : Set ι` by `False` outside `v` is measurable. -/
private theorem measurable_extend_subtype {ι : Type*} (v : Set ι) :
    Measurable fun f : v → Prop ↦ {i : ι | ∃ hi : i ∈ v, f ⟨i, hi⟩} := by
  refine measurable_set_iff.2 fun i ↦ ?_
  by_cases hi : i ∈ v
  · simpa [hi] using measurable_pi_apply (⟨i, hi⟩ : v)
  · simp [hi, measurable_const]

/-- Under `setBer(u, p)`, restrictions to disjoint sets `v` and `w` are independent. -/
theorem indepFun_inter_setBernoulli {ι : Type*} (u : Set ι) {v w : Set ι}
    (hvw : Disjoint v w) (p : I) :
    IndepFun (fun s ↦ s ∩ v) (fun s ↦ s ∩ w) setBer(u, p) := by
  have hind := (iIndepFun_mem_setBernoulli u p).indepFun_set v w hvw fun i ↦ measurable_set_mem i
  have hcomp (t : Set ι) :
      ((fun f : t → Prop ↦ {i : ι | ∃ hi : i ∈ t, f ⟨i, hi⟩}) ∘
        fun (s : Set ι) (i : t) ↦ i.val ∈ s) = fun s ↦ s ∩ t := by
    funext s
    ext i
    simp [and_comm]
  simpa only [hcomp] using hind.comp (measurable_extend_subtype v) (measurable_extend_subtype w)

/-! ### The shared bond field on Ulam–Harris words -/

/-- The shared Bernoulli(`p`) bond field on Ulam–Harris words: every non-root word is open
independently with probability `p`, and the root `[]` is closed. -/
def bondField (p : I) : Measure (Set (List ℕ)) :=
  setBer({x : List ℕ | x ≠ []}, p)

/-- Unfolding `TauCeti.Probability.bondField`. -/
theorem bondField_def (p : I) : bondField p = setBer({x : List ℕ | x ≠ []}, p) := by
  rw [bondField]

/-- The bond field is a probability measure. -/
instance (p : I) : IsProbabilityMeasure (bondField p) := by
  rw [bondField_def]
  infer_instance

/-- At `p = 0`, the bond field is the point mass at the empty set. -/
@[simp]
theorem bondField_zero : bondField 0 = Measure.dirac ∅ :=
  setBernoulli_zero _

/-- At `p = 1`, the bond field is the point mass at the set of all non-root words. -/
@[simp]
theorem bondField_one : bondField 1 = Measure.dirac {x : List ℕ | x ≠ []} :=
  setBernoulli_one _

/-- Almost surely under the bond field, the root word `[]` is not open. -/
theorem bondField_ae_notMem_nil (p : I) : ∀ᵐ ω ∂bondField p, [] ∉ ω := by
  filter_upwards [setBernoulli_ae_subset (u := {x : List ℕ | x ≠ []}) (p := p)] with ω hω hnil
  exact hω hnil rfl

/-- Intersecting the bond field with a set `V` of words yields the Bernoulli random set on the
non-root words of `V`. -/
theorem map_inter_bondField (V : Set (List ℕ)) (p : I) :
    (bondField p).map (fun ω ↦ ω ∩ V) = setBer({x : List ℕ | x ≠ []} ∩ V, p) :=
  map_inter_setBernoulli _ V p

/-- Intersecting the bond field with a set `V` of non-root words yields `setBer(V, p)`. -/
theorem map_inter_bondField_of_notMem_nil {V : Set (List ℕ)} (hV : [] ∉ V) (p : I) :
    (bondField p).map (fun ω ↦ ω ∩ V) = setBer(V, p) := by
  have hsub : V ⊆ {x : List ℕ | x ≠ []} := fun _ hx hnil ↦ hV (hnil ▸ hx)
  rw [bondField_def]
  exact map_inter_setBernoulli_of_subset hsub p

/-- The image of the bond field under intersection with the non-root vertices of a locally finite
tree `T` is the tree percolation law `setBer({x | T.IsVertex x ∧ x ≠ []}, p)`. -/
theorem map_inter_nonRootVertices_bondField (T : LocallyFiniteTree) (p : I) :
    (bondField p).map (fun ω ↦ ω ∩ {x | T.IsVertex x ∧ x ≠ []}) =
      setBer({x | T.IsVertex x ∧ x ≠ []}, p) :=
  map_inter_bondField_of_notMem_nil (V := {x | T.IsVertex x ∧ x ≠ []}) (fun ⟨_, hne⟩ ↦ hne rfl) p

/-! ### Shifted bond fields and root-edge decomposition -/

/-- The bond configuration shifted into the subtree at the `i`-th child of the root: the non-root
words `y` whose prefixed word `i :: y` is open in `ω`. -/
def shiftBondField (i : ℕ) (ω : Set (List ℕ)) : Set (List ℕ) :=
  {y | y ≠ [] ∧ i :: y ∈ ω}

/-- Membership in the shifted bond field. -/
theorem mem_shiftBondField_iff {i : ℕ} {ω : Set (List ℕ)} {y : List ℕ} :
    y ∈ shiftBondField i ω ↔ y ≠ [] ∧ i :: y ∈ ω := by
  rw [shiftBondField]
  rfl

/-- Shifting the empty configuration yields the empty configuration. -/
@[simp]
theorem shiftBondField_empty (i : ℕ) : shiftBondField i ∅ = ∅ := by
  ext y
  simp [shiftBondField]

/-- Shifting a bond configuration into the `i`-th subtree is measurable. -/
@[fun_prop]
theorem measurable_shiftBondField (i : ℕ) : Measurable (shiftBondField i) :=
  measurable_set_iff.2 fun y ↦ measurable_const.and (measurable_set_mem (i :: y))

/-- Under `bondField p`, the root edge `[i]` is open with probability `p`. -/
theorem map_mem_singleton_bondField (i : ℕ) (p : I) :
    (bondField p).map (fun ω ↦ [i] ∈ ω) = Ber(True, False, p) := by
  simpa [bondField_def] using map_mem_setBernoulli {x : List ℕ | x ≠ []} [i] p

/-- Rewriting a product of `Ber(True, False, p)` on all words as `bondField p` by masking `[]`. -/
private theorem map_maskNil_infinitePi_bernoulli (p : I) :
    (Measure.infinitePi fun _ : List ℕ ↦ Ber(True, False, p)).map
        (fun Q : List ℕ → Prop ↦ {y : List ℕ | y ≠ [] ∧ Q y}) =
      bondField p := by
  have hcomp : (fun Q : List ℕ → Prop ↦ {y : List ℕ | y ≠ [] ∧ Q y}) =
      (fun Q : List ℕ → Prop ↦ {y | Q y}) ∘ fun Q y ↦ y ≠ [] ∧ Q y := rfl
  have hm : Measurable fun (Q : List ℕ → Prop) (y : List ℕ) ↦ y ≠ [] ∧ Q y :=
    measurable_pi_iff.2 fun _ ↦ measurable_const.and (measurable_pi_apply _)
  rw [bondField_def, setBernoulli_eq_map, hcomp,
    ← Measure.map_map (g := fun Q : List ℕ → Prop ↦ {y | Q y})
      MeasurableEquiv.setOfPred.measurable hm,
    Measure.infinitePi_map_pi (f := fun (y : List ℕ) (P : Prop) ↦ y ≠ [] ∧ P) _
      (fun _ ↦ measurable_const.and measurable_id)]
  congr 2
  funext y
  rw [map_bernoulliMeasure' (f := fun P : Prop ↦ y ≠ [] ∧ P) _ _
    (measurable_const.and measurable_id)]
  simp

/-- Under `bondField p`, the family of shifted subtree configurations `i ↦ shiftBondField i ω` has
the product law `infinitePi fun _ ↦ bondField p`. -/
theorem map_shiftBondField_pi_bondField (p : I) :
    (bondField p).map (fun ω (i : ℕ) ↦ shiftBondField i ω) =
      Measure.infinitePi fun _ : ℕ ↦ bondField p := by
  have hinj : Function.Injective fun q : ℕ × List ℕ ↦ q.fst :: q.snd := by
    rintro ⟨i₁, y₁⟩ ⟨i₂, y₂⟩ h
    cases h
    rfl
  have hm : Measurable fun (Q : List ℕ → Prop) ↦ {y : List ℕ | y ≠ [] ∧ Q y} :=
    measurable_set_iff.2 fun y ↦ measurable_const.and (measurable_pi_apply y)
  have hstep1 :
      (Measure.infinitePi fun x : List ℕ ↦ Ber(x ≠ [], False, p)).map
          (fun P (i : ℕ) (y : List ℕ) ↦ P (i :: y)) =
        Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : List ℕ ↦ Ber(True, False, p) := by
    have hcur : (fun (P : List ℕ → Prop) (i : ℕ) (y : List ℕ) ↦ P (i :: y)) =
        (MeasurableEquiv.curry ℕ (List ℕ) Prop) ∘ fun P (q : ℕ × List ℕ) ↦ P (q.fst :: q.snd) := rfl
    rw [hcur, ← Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_infinitePi_infinitePi_of_inj hinj]
    simpa using Measure.infinitePi_map_curry
      (fun (_ : ℕ) (_ : List ℕ) ↦ Ber(True, False, p))
  have hcomp :
      (fun ω (i : ℕ) ↦ shiftBondField i ω) ∘ (fun P : List ℕ → Prop ↦ {x | P x}) =
        (fun F (i : ℕ) ↦ {y : List ℕ | y ≠ [] ∧ F i y}) ∘
          fun P (i : ℕ) (y : List ℕ) ↦ P (i :: y) := rfl
  conv_lhs => rw [bondField_def, setBernoulli_eq_map]
  simp only [Set.mem_ofPred_eq]
  rw [Measure.map_map (f := fun P : List ℕ → Prop ↦ {x | P x}) (by fun_prop)
      MeasurableEquiv.setOfPred.measurable, hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop), hstep1,
    Measure.infinitePi_map_pi (f := fun (_ : ℕ) (Q : List ℕ → Prop) ↦ {y : List ℕ | y ≠ [] ∧ Q y})
      _ (fun _ ↦ hm)]
  simp_rw [map_maskNil_infinitePi_bernoulli]

/-- For each child index `i`, shifting `bondField p` into the `i`-th subtree yields
`bondField p`. -/
theorem map_shiftBondField_bondField (i : ℕ) (p : I) :
    (bondField p).map (shiftBondField i) = bondField p := by
  have hcomp : shiftBondField i = (fun F : ℕ → Set (List ℕ) ↦ F i) ∘
      fun ω j ↦ shiftBondField j ω := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply i) (by fun_prop),
    map_shiftBondField_pi_bondField, Measure.infinitePi_map_eval]

/-- Under `bondField p`, the root-edge indicators `i ↦ ([i] ∈ ω)` are mutually independent. -/
theorem iIndepFun_rootEdges_bondField (p : I) :
    iIndepFun (fun (i : ℕ) (ω : Set (List ℕ)) ↦ [i] ∈ ω) (bondField p) := by
  have hinj : Function.Injective (fun i : ℕ ↦ ([i] : List ℕ)) := fun _ _ h ↦ by simpa using h
  exact (iIndepFun_mem_setBernoulli {x : List ℕ | x ≠ []} p).precomp hinj

/-- Under `bondField p`, the family of root-edge indicators `i ↦ ([i] ∈ ω)` has law
`infinitePi fun _ ↦ Ber(True, False, p)`. -/
theorem map_rootEdges_bondField (p : I) :
    (bondField p).map (fun ω (i : ℕ) ↦ [i] ∈ ω) =
      Measure.infinitePi fun _ : ℕ ↦ Ber(True, False, p) := by
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map fun i ↦ measurable_set_mem [i]).1
    (iIndepFun_rootEdges_bondField p)]
  simp_rw [map_mem_singleton_bondField]

/-- Under `bondField p`, the shifted subtree bond fields `i ↦ shiftBondField i ω` are mutually
independent. -/
theorem iIndepFun_shiftBondField_bondField (p : I) :
    iIndepFun shiftBondField (bondField p) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_shiftBondField]
  simp_rw [map_shiftBondField_bondField]
  exact map_shiftBondField_pi_bondField p

/-- Under `bondField p`, the family of root edges `i ↦ ([i] ∈ ω)` is independent of the family of
shifted subtree bond fields `i ↦ shiftBondField i ω`. -/
theorem indepFun_rootEdges_shiftBondField_bondField (p : I) :
    IndepFun (fun ω (i : ℕ) ↦ [i] ∈ ω) (fun ω (i : ℕ) ↦ shiftBondField i ω) (bondField p) := by
  let S : Set (List ℕ) := {x | x.length = 1}
  let T : Set (List ℕ) := {x | 2 ≤ x.length}
  have hST : Disjoint S T := Set.disjoint_left.2 fun _ hS hT ↦ by
    simp only [S, T, Set.mem_ofPred_eq] at hS hT
    omega
  have hind := (iIndepFun_mem_setBernoulli {x : List ℕ | x ≠ []} p).indepFun_set S T hST
    fun x ↦ measurable_set_mem x
  let φ : (S → Prop) → (ℕ → Prop) := fun f i ↦ f ⟨[i], rfl⟩
  let ψ : (T → Prop) → (ℕ → Set (List ℕ)) := fun g i ↦
    {y | ∃ hy : y ≠ [], g ⟨i :: y, by
      cases y with
      | nil => exact absurd rfl hy
      | cons _ _ => simp [T]⟩}
  have hφ : Measurable φ := measurable_pi_iff.2 fun i ↦ measurable_pi_apply (⟨[i], rfl⟩ : S)
  have hψ : Measurable ψ := by
    refine measurable_pi_iff.2 fun i ↦ measurable_set_iff.2 fun y ↦ ?_
    by_cases hy : y = []
    · simp [ψ, hy, measurable_const]
    · simpa [ψ, hy] using measurable_pi_apply (⟨i :: y, by
        cases y with
        | nil => exact absurd rfl hy
        | cons _ _ => simp [T]⟩ : T)
  have h1 : φ ∘ (fun (ω : Set (List ℕ)) (x : S) ↦ x.val ∈ ω) = fun ω i ↦ [i] ∈ ω := rfl
  have h2 : ψ ∘ (fun (ω : Set (List ℕ)) (x : T) ↦ x.val ∈ ω) = fun ω i ↦ shiftBondField i ω := by
    funext ω i
    ext y
    simp [ψ, shiftBondField]
  rw [bondField_def]
  simpa only [h1, h2] using hind.comp hφ hψ

/-- Joint root-splitting law of `bondField p`: the root-edge indicators and shifted subtree fields
form a product of independent Bernoulli(`p`) edges and independent copies of `bondField p`. -/
theorem map_rootEdges_prod_shiftBondField_bondField (p : I) :
    (bondField p).map (fun ω ↦ (fun i : ℕ ↦ [i] ∈ ω, fun i : ℕ ↦ shiftBondField i ω)) =
      (Measure.infinitePi fun _ : ℕ ↦ Ber(True, False, p)).prod
        (Measure.infinitePi fun _ : ℕ ↦ bondField p) := by
  rw [(indepFun_rootEdges_shiftBondField_bondField p).map_prod_eq_prod_map_map
      (by fun_prop) (by fun_prop),
    map_rootEdges_bondField, map_shiftBondField_pi_bondField]

/-! ### Open root cluster and equality with tree percolation probability -/

/-- The open cluster of the root in a locally finite tree `T` for a configuration `ω`: the vertices
of `T` all of whose non-root prefixes belong to `ω`. -/
def openRootCluster (T : LocallyFiniteTree) (ω : Set (List ℕ)) : Set (List ℕ) :=
  {x | T.IsVertex x ∧ ∀ k, 1 ≤ k → k ≤ x.length → x.take k ∈ ω}

/-- Membership in `TauCeti.Probability.openRootCluster`. -/
theorem mem_openRootCluster_iff {T : LocallyFiniteTree} {ω : Set (List ℕ)} {x : List ℕ} :
    x ∈ openRootCluster T ω ↔ T.IsVertex x ∧ ∀ k, 1 ≤ k → k ≤ x.length → x.take k ∈ ω := by
  rw [openRootCluster]
  rfl

/-- The root always belongs to its open cluster. -/
@[simp]
theorem nil_mem_openRootCluster (T : LocallyFiniteTree) (ω : Set (List ℕ)) :
    [] ∈ openRootCluster T ω :=
  ⟨LocallyFiniteTree.isVertex_nil, fun k hk1 hk2 ↦ by simp at hk2; omega⟩

/-- Every element of `openRootCluster T ω` is a vertex of `T`. -/
theorem openRootCluster_subset_isVertex (T : LocallyFiniteTree) (ω : Set (List ℕ)) :
    openRootCluster T ω ⊆ {x | T.IsVertex x} :=
  fun _ hx ↦ hx.left

/-- The open cluster of the root is monotone in the bond configuration `ω`. -/
theorem openRootCluster_mono (T : LocallyFiniteTree) {ω₁ ω₂ : Set (List ℕ)} (h : ω₁ ⊆ ω₂) :
    openRootCluster T ω₁ ⊆ openRootCluster T ω₂ :=
  fun _ hx ↦ ⟨hx.left, fun k hk1 hk2 ↦ h (hx.right k hk1 hk2)⟩

/-- The open cluster of the root is closed under taking prefixes. -/
theorem openRootCluster_of_prefix {T : LocallyFiniteTree} {ω : Set (List ℕ)} {u v : List ℕ}
    (huv : u <+: v) (hv : v ∈ openRootCluster T ω) :
    u ∈ openRootCluster T ω := by
  obtain ⟨w, rfl⟩ := huv
  refine ⟨hv.left.of_append, fun k hk1 hk2 ↦ ?_⟩
  rw [← List.take_append_of_le_length hk2]
  exact hv.right k hk1 (hk2.trans (by simp))

/-- The open cluster of the root is closed under `List.take`, for every length `m`. -/
theorem openRootCluster_take {T : LocallyFiniteTree} {ω : Set (List ℕ)} {x : List ℕ}
    (hx : x ∈ openRootCluster T ω) (m : ℕ) :
    x.take m ∈ openRootCluster T ω :=
  openRootCluster_of_prefix (List.take_prefix m x) hx

/-- For the empty configuration, the open cluster of the root consists only of the root. -/
@[simp]
theorem openRootCluster_empty (T : LocallyFiniteTree) : openRootCluster T ∅ = {[]} := by
  ext x
  simp only [mem_openRootCluster_iff, Set.mem_empty_iff_false, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hx⟩
    cases x with
    | nil => rfl
    | cons a l => exact absurd (hx 1 le_rfl (by simp)) id
  · rintro rfl
    exact nil_mem_openRootCluster T ∅

/-- If every non-root vertex of `T` is open in `ω`, the open cluster is the full vertex set. -/
theorem openRootCluster_eq_isVertex_of_subset {T : LocallyFiniteTree} {ω : Set (List ℕ)}
    (h : {x | T.IsVertex x ∧ x ≠ []} ⊆ ω) :
    openRootCluster T ω = {x | T.IsVertex x} := by
  ext x
  refine ⟨fun hx ↦ hx.left, fun hx ↦ ⟨hx, fun k hk1 hk2 ↦ h ⟨?_, ?_⟩⟩⟩
  · exact LocallyFiniteTree.IsVertex.of_append (v := x.drop k) (by rwa [List.take_append_drop])
  · intro hnil
    have hlen := congrArg List.length hnil
    rw [List.length_take, List.length_nil] at hlen
    omega

/-- The open cluster of `T` depends on `ω` only through its restriction to the non-root vertices
of `T`. -/
theorem openRootCluster_congr_nonRootVertices (T : LocallyFiniteTree) {ω₁ ω₂ : Set (List ℕ)}
    (h : ∀ x, T.IsVertex x → x ≠ [] → (x ∈ ω₁ ↔ x ∈ ω₂)) :
    openRootCluster T ω₁ = openRootCluster T ω₂ := by
  ext x
  refine and_congr_right fun hx ↦ forall_congr' fun k ↦ forall_congr' fun hk1 ↦
    forall_congr' fun hk2 ↦ h (x.take k) ?_ ?_
  · exact LocallyFiniteTree.IsVertex.of_append (v := x.drop k) (by rwa [List.take_append_drop])
  · intro hnil
    have hlen := congrArg List.length hnil
    rw [List.length_take, List.length_nil] at hlen
    omega

/-- Intersecting `ω` with the non-root vertices of `T` leaves `openRootCluster T ω` unchanged. -/
theorem openRootCluster_inter_nonRootVertices (T : LocallyFiniteTree) (ω : Set (List ℕ)) :
    openRootCluster T (ω ∩ {x | T.IsVertex x ∧ x ≠ []}) = openRootCluster T ω :=
  openRootCluster_congr_nonRootVertices T fun _ hx hne ↦ by simp [hx, hne]

/-- Child decomposition of the open cluster of the root: `j :: u` lies in `openRootCluster T ω`
iff `[j]` is an open child of the root and `u` lies in the open cluster of `T.child j` under
`shiftBondField j ω`. -/
theorem cons_mem_openRootCluster_iff (T : LocallyFiniteTree) (ω : Set (List ℕ))
    (j : ℕ) (u : List ℕ) :
    j :: u ∈ openRootCluster T ω ↔
      1 ≤ j ∧ j ≤ T.rootDegree ∧ [j] ∈ ω ∧
        u ∈ openRootCluster (T.child j) (shiftBondField j ω) := by
  simp only [mem_openRootCluster_iff, LocallyFiniteTree.isVertex_cons, mem_shiftBondField_iff]
  constructor
  · rintro ⟨⟨hj1, hj2, hu⟩, hopen⟩
    refine ⟨hj1, hj2, hopen 1 le_rfl (by simp), hu, fun k hk1 hk2 ↦ ⟨?_, ?_⟩⟩
    · intro hnil
      have hlen := congrArg List.length hnil
      rw [List.length_take, List.length_nil] at hlen
      omega
    · simpa [List.take_succ_cons] using hopen (k + 1) (by omega) (by simpa using hk2)
  · rintro ⟨hj1, hj2, hjω, hu, hopen⟩
    refine ⟨⟨hj1, hj2, hu⟩, fun k hk1 hk2 ↦ ?_⟩
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero => simpa using hjω
      | succ r =>
        simpa [List.take_succ_cons] using (hopen (r + 1) (by omega) (by simp at hk2; omega)).right

/-- The open root cluster is jointly measurable in `(T, ω)`. -/
@[fun_prop]
theorem measurable_openRootCluster_uncurry :
    Measurable (Function.uncurry openRootCluster) := by
  refine measurable_set_iff.2 fun x ↦ ?_
  have hset : {p : LocallyFiniteTree × Set (List ℕ) | p.fst.IsVertex x} =
      (Subtype.val ∘ Prod.fst) ⁻¹' {d | IsAddress d x} := by
    ext p
    simp [LocallyFiniteTree.isVertex_iff]
  have h1 : Measurable fun p : LocallyFiniteTree × Set (List ℕ) ↦ p.fst.IsVertex x :=
    measurableSet_setOfPred.1 <|
      hset ▸ (measurableSet_setOf_isAddress x).preimage (measurable_subtypeVal.comp measurable_fst)
  have h2 : Measurable fun p : LocallyFiniteTree × Set (List ℕ) ↦
      ∀ k, 1 ≤ k → k ≤ x.length → x.take k ∈ p.snd :=
    Measurable.forall fun k ↦ Measurable.imp measurable_const <|
      Measurable.imp measurable_const ((measurable_set_mem (x.take k)).comp measurable_snd)
  exact h1.and h2

/-- For a fixed tree `T`, `ω ↦ openRootCluster T ω` is measurable. -/
@[fun_prop]
theorem measurable_openRootCluster (T : LocallyFiniteTree) :
    Measurable (openRootCluster T) :=
  measurable_openRootCluster_uncurry.comp (measurable_const.prodMk measurable_id)

/-- The event `{(T, ω) | (openRootCluster T ω).Infinite}` is jointly measurable. -/
theorem measurableSet_setOf_openRootCluster_infinite_prod :
    MeasurableSet {p : LocallyFiniteTree × Set (List ℕ) |
      (openRootCluster p.fst p.snd).Infinite} :=
  MeasurableSet.setOfPred_infinite.preimage measurable_openRootCluster_uncurry

/-- For a fixed tree `T`, the event that the open cluster of the root is infinite is measurable. -/
theorem measurableSet_setOf_openRootCluster_infinite (T : LocallyFiniteTree) :
    MeasurableSet {ω | (openRootCluster T ω).Infinite} :=
  MeasurableSet.setOfPred_infinite.preimage (measurable_openRootCluster T)

/-- Under the shared bond field `bondField p`, the `ℝ≥0∞`-probability that `openRootCluster T ω` is
infinite equals its probability under the fixed-tree percolation law
`setBer({x | T.IsVertex x ∧ x ≠ []}, p)`. -/
theorem bondField_setOf_openRootCluster_infinite (T : LocallyFiniteTree) (p : I) :
    bondField p {ω | (openRootCluster T ω).Infinite} =
      setBer({x | T.IsVertex x ∧ x ≠ []}, p) {ω | (openRootCluster T ω).Infinite} := by
  set V : Set (List ℕ) := {x | T.IsVertex x ∧ x ≠ []}
  have hpre : (fun ω ↦ ω ∩ V) ⁻¹' {ω | (openRootCluster T ω).Infinite} =
      {ω | (openRootCluster T ω).Infinite} := by
    ext ω
    simp [V, openRootCluster_inter_nonRootVertices]
  rw [← map_inter_nonRootVertices_bondField T p,
    Measure.map_apply (measurable_inter_const V) (measurableSet_setOf_openRootCluster_infinite T),
    hpre]

/-- For every locally finite tree `T` and parameter `p ∈ [0, 1]`, the real probability under the
shared bond field that `openRootCluster T ω` is infinite equals the fixed-tree percolation
probability `θ_T(p)`. -/
theorem percolationProb_eq_bondField (T : LocallyFiniteTree) (p : I) :
    (bondField p).real {ω | (openRootCluster T ω).Infinite} =
      setBer({x | T.IsVertex x ∧ x ≠ []}, p).real {ω | (openRootCluster T ω).Infinite} := by
  simp only [measureReal_def, bondField_setOf_openRootCluster_infinite]

/-- The percolation probability `T ↦ θ_T(p)` is measurable on `LocallyFiniteTree`. -/
@[fun_prop]
theorem measurable_bondField_real_openRootCluster_infinite (p : I) :
    Measurable fun T : LocallyFiniteTree ↦
      (bondField p).real {ω | (openRootCluster T ω).Infinite} :=
  ENNReal.measurable_toReal.comp
    (measurable_measure_prodMk_left measurableSet_setOf_openRootCluster_infinite_prod)

/-- On a finite tree, the open cluster of the root is infinite with probability `0`. -/
theorem bondField_real_openRootCluster_infinite_of_isFinite {T : LocallyFiniteTree}
    (hT : T.IsFinite) (p : I) :
    (bondField p).real {ω | (openRootCluster T ω).Infinite} = 0 := by
  have hempty : {ω | (openRootCluster T ω).Infinite} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Set.not_infinite]
    exact (LocallyFiniteTree.isFinite_iff.1 hT).subset (openRootCluster_subset_isVertex T ω)
  rw [hempty, measureReal_empty]

/-- At `p = 0`, the open cluster of the root is finite almost surely, so its infinite-cluster
probability is `0`. -/
theorem bondField_real_openRootCluster_infinite_zero (T : LocallyFiniteTree) :
    (bondField 0).real {ω | (openRootCluster T ω).Infinite} = 0 := by
  rw [bondField_zero, measureReal_def,
    Measure.dirac_apply' _ (measurableSet_setOf_openRootCluster_infinite T)]
  simp

/-- At `p = 1` on an infinite tree, every non-root vertex is open almost surely, so the open
cluster of the root is infinite with probability `1`. -/
theorem bondField_real_openRootCluster_infinite_one {T : LocallyFiniteTree} (hT : ¬T.IsFinite) :
    (bondField 1).real {ω | (openRootCluster T ω).Infinite} = 1 := by
  have hmem : {x : List ℕ | x ≠ []} ∈ {ω | (openRootCluster T ω).Infinite} := by
    change (openRootCluster T {x : List ℕ | x ≠ []}).Infinite
    rw [openRootCluster_eq_isVertex_of_subset fun _ hx ↦ hx.right]
    exact LocallyFiniteTree.isFinite_iff.not.1 hT
  rw [bondField_one, measureReal_def,
    Measure.dirac_apply' _ (measurableSet_setOf_openRootCluster_infinite T),
    Set.indicator_of_mem hmem]
  simp

end TauCeti.Probability

/-! ### Checks -/

section Checks

open TauCeti MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval

/-- On the one-vertex tree, both sides of `percolationProb_eq_bondField` are `0`. -/
example (p : I) :
    (bondField p).real {ω | (openRootCluster (prune fun _ ↦ 0) ω).Infinite} = 0 ∧
      setBer({x | (prune fun _ ↦ 0).IsVertex x ∧ x ≠ []}, p).real
        {ω | (openRootCluster (prune fun _ ↦ 0) ω).Infinite} = 0 := by
  have h0 := bondField_real_openRootCluster_infinite_of_isFinite
    (LocallyFiniteTree.isFinite_prune_const_iff.2 rfl) p
  exact ⟨h0, by rw [← percolationProb_eq_bondField, h0]⟩

/-- On the infinite ray at `p = 1`, both sides of `percolationProb_eq_bondField` are `1`. -/
example :
    (bondField 1).real {ω | (openRootCluster (prune fun _ ↦ 1) ω).Infinite} = 1 ∧
      setBer({x | (prune fun _ ↦ 1).IsVertex x ∧ x ≠ []}, 1).real
        {ω | (openRootCluster (prune fun _ ↦ 1) ω).Infinite} = 1 := by
  have h1 := bondField_real_openRootCluster_infinite_one (T := prune fun _ ↦ 1)
    (by simp [LocallyFiniteTree.isFinite_prune_const_iff])
  exact ⟨h1, by rw [← percolationProb_eq_bondField, h1]⟩

/-- Sharpness of `[] ∉ V` in `map_inter_bondField_of_notMem_nil`: for `V = {[]}` and `p = 1`,
intersecting `bondField 1` with `{[]}` gives `dirac ∅`, whereas `setBer({[]}, 1) = dirac {[]}`. -/
example : (bondField 1).map (fun ω ↦ ω ∩ {[]}) ≠ setBer({([] : List ℕ)}, 1) := by
  intro h
  have hval := congrArg (fun μ : Measure (Set (List ℕ)) ↦ μ {∅}) h
  rw [map_inter_bondField, setBernoulli_one, setBernoulli_one] at hval
  have hempty : ({x : List ℕ | x ≠ []} ∩ {[]}) = ∅ := by
    ext x
    simp
  rw [hempty, Measure.dirac_apply' _ (MeasurableSet.singleton _),
    Measure.dirac_apply' _ (MeasurableSet.singleton _)] at hval
  simp at hval

/-- Sharpness of `¬T.IsFinite` in `bondField_real_openRootCluster_infinite_one`: for the finite
one-vertex tree `prune fun _ ↦ 0`, the probability at `p = 1` is `0`, not `1`. -/
example :
    (bondField 1).real {ω | (openRootCluster (prune fun _ ↦ 0) ω).Infinite} ≠ 1 := by
  rw [bondField_real_openRootCluster_infinite_of_isFinite
    (LocallyFiniteTree.isFinite_prune_const_iff.2 rfl) 1]
  norm_num

/-- Sharpness of `Disjoint v w` in `indepFun_inter_setBernoulli`: for `u = v = w = {0}` and
`p = 1/2`, the identity `s ↦ s ∩ {0}` is not independent of itself under `setBer({0}, 1/2)`. -/
example :
    ¬IndepFun (fun s : Set ℕ ↦ s ∩ {0}) (fun s : Set ℕ ↦ s ∩ {0})
      setBer({(0 : ℕ)}, ⟨1 / 2, by norm_num, by norm_num⟩) := by
  let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let A : Set (Set ℕ) := {s | 0 ∈ s}
  have hA : MeasurableSet A := measurableSet_setOfPred.2 (measurable_set_mem 0)
  have hpre : (fun s : Set ℕ ↦ s ∩ {0}) ⁻¹' A = A := by
    ext s
    simp [A]
  have hmass : setBer({(0 : ℕ)}, p) A = (1 / 2 : ℝ≥0∞) := by
    have hmap := congrArg (fun μ : Measure Prop ↦ μ {True}) (map_mem_setBernoulli {(0 : ℕ)} 0 p)
    rw [Measure.map_apply (measurable_set_mem 0) (MeasurableSet.singleton True)] at hmap
    have hpreT : (fun s : Set ℕ ↦ (0 : ℕ) ∈ s) ⁻¹' {True} = A := by
      ext s
      simp [A]
    rw [hpreT] at hmap
    have hhalf : (unitInterval.toNNReal p : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
      rw [one_div, ← ENNReal.coe_ofNat, ← ENNReal.coe_inv two_ne_zero]
      congr 1
      ext
      simp [p]
    simpa [hhalf] using hmap
  intro hind
  have heq := hind.measure_inter_preimage_eq_mul A A hA hA
  rw [hpre, Set.inter_self, hmass] at heq
  have hne : ((1 / 2 : ℝ≥0∞) : ℝ≥0∞) ≠ (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) := by
    intro h
    have hr := congrArg ENNReal.toReal h
    norm_num at hr
  exact hne heq

end Checks
