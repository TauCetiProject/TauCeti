/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.Labeled.Basic

import Mathlib.LinearAlgebra.StdBasis
import TauCeti.Algebra.Group.Pi.Lemmas
import TauCeti.Analysis.Normed.Module.Dual.Pi
import TauCeti.LinearAlgebra.Dimension.RankNullity
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# The weighted simplex as a rational simple polytope

The moment polytope of the weighted projective space `ℙ(1, w₁, …, wₙ)`, for the residual torus
`Tⁿ` rotating the last `n` homogeneous coordinates, is a *weighted simplex*. On `ℝ^κ` with its
integral lattice `ℤ^κ` (`(Int.castAddHom ℝ).compLeft κ`), and for positive integer weights `w k`,
the inward normals

* `e k` for each `k : κ`, with support constant `0`, and
* `-w = -∑ k, w k e k`, with support constant `-a`,

(`TauCeti.Toric.weightedSimplexNormal w` and `TauCeti.Toric.simplexSupport a`, indexed by
`Option κ`) cut out the simplex

`{x ∈ (ℝ^κ)* | 0 ≤ x (e k) for every k, and ∑ k, w k x (e k) ≤ a}`

(`TauCeti.Toric.mem_facetPolyhedron_weightedSimplex_iff`). For all weights one it is the standard
simplex, the polytope of `ℂPⁿ`, whose facets, vertices and Delzant property
`TauCeti.Geometry.Toric.Delzant.Simplex` derives from the results here. Its vertices are `0`
and the points `(a / w p) e p*`
(`TauCeti.Toric.mem_extremePoints_facetPolyhedron_weightedSimplex_iff`), and at each vertex
exactly `#κ` of the `#κ + 1` constraints are active: all but the slanted one at `0`
(`TauCeti.Toric.activeSet_weightedSimplex_zero`), and all but the `p`-th coordinate facet at
`(a / w p) e p*` (`TauCeti.Toric.activeSet_weightedSimplex_smul_proj`). So for `a > 0` and a
primitive weight vector the presentation is rational simple
(`TauCeti.Toric.isRationalSimple_weightedSimplex`): it is a labeled polytope in the sense of
Lerman–Tolman for any positive labels.

It is not a Delzant polytope unless all weights are one. At the vertex `0` the active normals are
the coordinate vectors, which form a basis of `ℤ^κ`. At the vertex `(a / w p) e p*` they are `-w`
and the `e k` with `k ≠ p`, which span the same sublattice as the vectors `w p e p` and `e k`,
`k ≠ p` (`TauCeti.Toric.span_weightedSimplexNormal_compl_some`): the vertex cone lattice has index
`w p` (`TauCeti.Toric.card_quotient_span_weightedSimplexNormal_compl_some`). With labels `m` on
the facets, the structure group `ℤ^κ ⧸ labeledActiveLattice` over that vertex therefore has
`(∏ m) · w p` elements, the product over the labels of the active facets
(`TauCeti.Toric.card_quotient_labeledActiveLattice_weightedSimplex_smul_proj`), while over the
vertex `0` it has the product of the labels of the coordinate facets
(`TauCeti.Toric.card_quotient_labeledActiveLattice_weightedSimplex_zero`). In particular, with
unit labels the structure group over the vertex `(a / w p) e p*` has order `w p`, the order of the
isotropy of the corresponding orbifold point of `ℙ(1, w₁, …, wₙ)`.

Consequently every vertex cone is unimodular exactly when all weights are one
(`TauCeti.Toric.forall_span_activeSet_weightedSimplex_eq_top_iff`), the weighted simplex is
Delzant exactly then (`TauCeti.Toric.isDelzant_weightedSimplex_iff`), and its labeled presentation
is Delzant exactly when all labels and all weights are one
(`TauCeti.Toric.isDelzant_nsmul_weightedSimplex_iff`). The last two statements also allow zero
weights and zero labels, for which the presentation is not Delzant. The weighted simplex with unit
labels and a weight `w p > 1` is thus a labeled polytope whose labels are all one but which is not
Delzant: in Lerman–Tolman's smoothness criterion, unit labels do not suffice without unimodular
vertex cones.

## Main definitions

* `TauCeti.Toric.weightedSimplexNormal w`: the normals `e k` and `-w` of the weighted simplex.
* `TauCeti.Toric.simplexSupport a`: the support constants `0` and `-a`.
* `TauCeti.Toric.weightedSimplexWeight w`: the weights `(1, w)` of the relation between the
  normals, indexed by `Option κ`.

## Main results

* `TauCeti.Toric.linearCombination_weightedSimplexNormal`: the combinations of the real normals.
* `TauCeti.Toric.ker_linearCombination_weightedSimplexNormal`: the relations between the real
  normals are the multiples of `(1, w)`.
* `TauCeti.Toric.mem_facetPolyhedron_weightedSimplex_iff`: the polyhedron is the weighted simplex.
* `TauCeti.Toric.isBounded_facetPolyhedron_weightedSimplex`: for positive weights it is bounded.
* `TauCeti.Toric.exists_activeSet_weightedSimplex_eq_compl`: at a vertex all constraints but one
  are active.
* `TauCeti.Toric.mem_extremePoints_facetPolyhedron_weightedSimplex_iff`: for `a > 0` its vertices
  are `0` and the points `(a / w p) e p*`.
* `TauCeti.Toric.exists_activeSet_weightedSimplex_eq_none`,
  `TauCeti.Toric.exists_activeSet_weightedSimplex_eq_some`: points lying on only one facet.
* `TauCeti.Toric.isRationalSimple_weightedSimplex`: for `a > 0`, positive weights and a primitive
  weight vector it is a rational simple polytope.
* `TauCeti.Toric.span_weightedSimplexNormal_compl_some`,
  `TauCeti.Toric.card_quotient_span_weightedSimplexNormal_compl_some`: the vertex cone lattice at
  `(a / w p) e p*` and its index `w p`.
* `TauCeti.Toric.card_quotient_labeledActiveLattice_weightedSimplex_zero`,
  `TauCeti.Toric.card_quotient_labeledActiveLattice_weightedSimplex_smul_proj`: the orders of the
  structure groups over the vertices.
* `TauCeti.Toric.isDelzant_weightedSimplex_iff`: for `a > 0` and nonempty `κ`, the weighted simplex
  is Delzant exactly when all weights are one.
* `TauCeti.Toric.isDelzant_nsmul_weightedSimplex_iff`: under the same hypotheses, its labeled
  presentation is Delzant exactly when all labels and all weights are one.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Sections 1
  and 9 (labeled polytopes, and weighted projective spaces as toric orbifolds).
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1.
-/

public section

noncomputable section

open Set

namespace TauCeti.Toric

variable {κ : Type*}

/-- The support constants of the (weighted) simplex of size `a`: `-a` for the slanted facet,
indexed by `none`, and `0` for the coordinate facets. -/
def simplexSupport (a : ℝ) : Option κ → ℝ
  | none => -a
  | some _ => 0

@[simp]
theorem simplexSupport_none (a : ℝ) : simplexSupport (κ := κ) a none = -a :=
  (rfl)

@[simp]
theorem simplexSupport_some (a : ℝ) (k : κ) : simplexSupport a (some k) = 0 :=
  (rfl)

/-- The weights `(1, w)` of the weighted projective space `ℙ(1, w)`, indexed by `Option κ`: the
weight `1` of the homogeneous coordinate `none` and the weight `w k` of the coordinate `some k`.
-/
def weightedSimplexWeight (w : κ → ℕ) : Option κ → ℕ
  | none => 1
  | some k => w k

@[simp]
theorem weightedSimplexWeight_none (w : κ → ℕ) : weightedSimplexWeight w none = 1 :=
  (rfl)

@[simp]
theorem weightedSimplexWeight_some (w : κ → ℕ) (k : κ) : weightedSimplexWeight w (some k) = w k :=
  (rfl)

theorem weightedSimplexWeight_ne_zero {w : κ → ℕ} (hw : ∀ k, w k ≠ 0) (o : Option κ) :
    weightedSimplexWeight w o ≠ 0 := by
  cases o with
  | none => exact one_ne_zero
  | some k => exact hw k

variable [DecidableEq κ]

/-- The inward facet normals of the weighted simplex in `ℝ^κ` with weights `w`: the coordinate
vectors `e k` of `ℤ^κ`, indexed by `some k`, and `-w = -∑ k, w k e k`, indexed by `none`. -/
def weightedSimplexNormal (w : κ → ℕ) : Option κ → κ → ℤ
  | none => -fun k ↦ (w k : ℤ)
  | some k => Pi.single k 1

@[simp]
theorem weightedSimplexNormal_none (w : κ → ℕ) :
    weightedSimplexNormal w none = -fun k ↦ (w k : ℤ) :=
  (rfl)

@[simp]
theorem weightedSimplexNormal_some (w : κ → ℕ) (k : κ) :
    weightedSimplexNormal w (some k) = Pi.single k 1 :=
  (rfl)

variable [Fintype κ] {w : κ → ℕ} {a : ℝ}

/-- The combination `∑ o, t_o u_o` of the real normals of the weighted simplex is the vector
`(t_(some k) - w k t_none)_k`. -/
theorem linearCombination_weightedSimplexNormal (t : Option κ → ℝ) :
    Fintype.linearCombination ℝ
        (fun o ↦ (Int.castAddHom ℝ).compLeft κ (weightedSimplexNormal w o)) t =
      fun k ↦ t (some k) - w k * t none := by
  ext k
  simp [Fintype.linearCombination_apply, Fintype.sum_option, Pi.single_apply, sub_eq_neg_add,
    mul_comm]

/-- **The real normals of the weighted simplex span `ℝ^κ`**, since the coordinate vectors are among
them. This is the hypothesis under which the Delzant quotient carries its reduced moment map. -/
theorem surjective_linearCombination_weightedSimplexNormal :
    Function.Surjective (Fintype.linearCombination ℝ
      fun o ↦ (Int.castAddHom ℝ).compLeft κ (weightedSimplexNormal w o)) := fun v ↦
  ⟨fun o ↦ o.elim 0 v, by
    rw [linearCombination_weightedSimplexNormal]
    simp⟩

/-- **The normals of the weighted simplex generate `ℤ^κ`**, since the coordinate vectors are among
them. This is the hypothesis under which the kernel torus is connected. -/
theorem surjective_linearCombination_int_weightedSimplexNormal :
    Function.Surjective (Fintype.linearCombination ℤ (weightedSimplexNormal w)) := fun n ↦
  ⟨fun o ↦ o.elim 0 n, by
    ext k
    simp [Fintype.linearCombination_apply, Fintype.sum_option, Pi.single_apply]⟩

/-- **The relation between the normals of the weighted simplex.** The relations between the real
normals `e k` and `-w` of the weighted simplex are the multiples of `-w + ∑ k, w k e k = 0`, with
the weights `(1, w)`. -/
theorem ker_linearCombination_weightedSimplexNormal :
    LinearMap.ker (Fintype.linearCombination ℝ
        fun o ↦ (Int.castAddHom ℝ).compLeft κ (weightedSimplexNormal w o)) =
      ℝ ∙ fun o ↦ (weightedSimplexWeight w o : ℝ) := by
  refine LinearMap.ker_eq_span_singleton_of_finrank_eq_add_one
    surjective_linearCombination_weightedSimplexNormal (by simp) ?_
    fun h ↦ by simpa using congrFun h none
  rw [LinearMap.mem_ker, linearCombination_weightedSimplexNormal]
  ext k
  simp

/-- The functional on `ℝ^κ` taking the value `y k` on the coordinate vector `e k`. -/
private def coordFunctional (y : κ → ℝ) : StrongDual ℝ (κ → ℝ) :=
  ∑ k, y k • ContinuousLinearMap.proj k

private theorem coordFunctional_apply_single (y : κ → ℝ) (m : κ) :
    coordFunctional y (Pi.single m 1) = y m := by
  simp [coordFunctional, Pi.single_apply]

-- The two characterisations below have `high` priority so that `simp` reaches the coordinate
-- forms before the general `mem_facetPolyhedron` and `mem_activeSet` unfold their left-hand sides.

/-- **The weighted simplex.** The polyhedron cut out by the normals `e k` and `-w` with support
constants `0` and `-a` is `{x | 0 ≤ x (e k) for every k, and ∑ k, w k x (e k) ≤ a}`. -/
@[simp high]
theorem mem_facetPolyhedron_weightedSimplex_iff {x : StrongDual ℝ (κ → ℝ)} :
    x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
        (simplexSupport a) ↔
      (∀ k, 0 ≤ x (Pi.single k 1)) ∧ ∑ k, (w k : ℝ) * x (Pi.single k 1) ≤ a := by
  simp [Option.forall, x.apply_eq_sum_smul_single ((Int.castAddHom ℝ).compLeft κ fun k ↦ (w k : ℤ)),
    and_comm]

/-- The slanted facet `∑ k, w k x (e k) = a` of the weighted simplex. -/
@[simp high]
theorem none_mem_activeSet_weightedSimplex_iff {x : StrongDual ℝ (κ → ℝ)} :
    none ∈ activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w))
      (simplexSupport a) x ↔ ∑ k, (w k : ℝ) * x (Pi.single k 1) = a := by
  simp [x.apply_eq_sum_smul_single ((Int.castAddHom ℝ).compLeft κ fun k ↦ (w k : ℤ))]

/-- The coordinate facet `x (e k) = 0` of the weighted simplex. -/
theorem some_mem_activeSet_weightedSimplex_iff {x : StrongDual ℝ (κ → ℝ)} {k : κ} :
    some k ∈ activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w))
      (simplexSupport a) x ↔ x (Pi.single k 1) = 0 := by
  simp

/-- **The weighted simplex is bounded** for positive weights: its points have norm at most `|a|`,
since the norm of a functional `x` on `ℝ^κ` is `∑ k, |x (e k)|`. -/
theorem isBounded_facetPolyhedron_weightedSimplex (hw : ∀ k, w k ≠ 0) (a : ℝ) :
    Bornology.IsBounded (facetPolyhedron ((Int.castAddHom ℝ).compLeft κ)
      (weightedSimplexNormal w) (simplexSupport a)) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨|a|, fun x hx ↦ ?_⟩
  obtain ⟨hx₀, hxa⟩ := mem_facetPolyhedron_weightedSimplex_iff.1 hx
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖x‖ = ∑ k, x (Pi.single k 1) := by
        rw [StrongDual.norm_eq_sum_norm_apply_single]
        exact Finset.sum_congr rfl fun k _ ↦ Real.norm_of_nonneg (hx₀ k)
    _ ≤ ∑ k, (w k : ℝ) * x (Pi.single k 1) := Finset.sum_le_sum fun k _ ↦
        le_mul_of_one_le_left (hx₀ k) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (hw k))
    _ ≤ |a| := hxa.trans (le_abs_self a)

omit [Fintype κ] in
/-- Any two of the normals can be omitted by a nonzero functional on `ℝ^κ` vanishing on all the
others: a coordinate, or the combination `w l e k* - w k e l*` of two coordinates. -/
private theorem exists_ne_zero_forall_apply_weightedSimplexNormal_eq_zero (hw : ∀ k, w k ≠ 0)
    {o₁ o₂ : Option κ} (h : o₁ ≠ o₂) : ∃ f : StrongDual ℝ (κ → ℝ), f ≠ 0 ∧ ∀ o, o ≠ o₁ → o ≠ o₂ →
      f ((Int.castAddHom ℝ).compLeft κ (weightedSimplexNormal w o)) = 0 := by
  let p (k : κ) : StrongDual ℝ (κ → ℝ) := ContinuousLinearMap.proj k
  have hp (k : κ) : p k ≠ 0 := fun h ↦ by simpa [p] using congrArg (· (Pi.single k 1)) h
  match o₁, o₂ with
  | none, none => exact absurd rfl h
  | none, some l =>
    refine ⟨p l, hp l, fun o h₁ h₂ ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Option.ne_none_iff_exists'.1 h₁
    have hml : m ≠ l := fun hml ↦ h₂ (congrArg some hml)
    simp [p, hml]
  | some k, none =>
    refine ⟨p k, hp k, fun o h₁ h₂ ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Option.ne_none_iff_exists'.1 h₂
    have hmk : m ≠ k := fun hmk ↦ h₁ (congrArg some hmk)
    simp [p, hmk]
  | some k, some l =>
    have hkl : k ≠ l := fun hkl ↦ h (hkl ▸ rfl)
    refine ⟨(w l : ℝ) • p k - (w k : ℝ) • p l, fun h ↦ hw l ?_, fun o h₁ h₂ ↦ ?_⟩
    · simpa [p, hkl] using congrArg (· (Pi.single k 1)) h
    cases o with
    | none => simp [p, mul_comm]
    | some m =>
      have hmk : m ≠ k := fun hmk ↦ h₁ (congrArg some hmk)
      have hml : m ≠ l := fun hml ↦ h₂ (congrArg some hml)
      simp [p, hmk, hml]

/-- At a vertex of the weighted simplex, all constraints but one are active. -/
theorem exists_activeSet_weightedSimplex_eq_compl (hw : ∀ k, w k ≠ 0) (ha : a ≠ 0)
    {x : StrongDual ℝ (κ → ℝ)} (hx : x ∈ (facetPolyhedron ((Int.castAddHom ℝ).compLeft κ)
      (weightedSimplexNormal w) (simplexSupport a)).extremePoints ℝ) :
    ∃ o, activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w))
      (simplexSupport a) x = {o}ᶜ := by
  obtain ⟨-, hker⟩ := mem_extremePoints_facetPolyhedron_iff.1 hx
  set A := activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w))
    (simplexSupport a) x
  -- Not every constraint is active: otherwise `∑ k, w k x (e k)` would be both `0` and `a`.
  obtain ⟨o, ho⟩ : ∃ o, o ∉ A := by
    by_contra! hall
    have h₀ : ∀ k, x (Pi.single k 1) = 0 :=
      fun k ↦ some_mem_activeSet_weightedSimplex_iff.1 (hall _)
    exact ha (by simpa [h₀] using (none_mem_activeSet_weightedSimplex_iff.1 (hall none)).symm)
  -- Two inactive constraints would leave a nonzero functional vanishing on the active normals.
  refine ⟨o, Set.ext fun o' ↦ ⟨fun h₁ h₂ ↦ ho (h₂ ▸ h₁), fun h₁ ↦ ?_⟩⟩
  by_contra h₂
  obtain ⟨f, hf, hf₀⟩ := exists_ne_zero_forall_apply_weightedSimplexNormal_eq_zero hw h₁
  exact hf (hker f fun j hj ↦ hf₀ j (fun h ↦ h₂ (h ▸ hj)) fun h ↦ ho (h ▸ hj))

/-- The facets of the weighted simplex active at the vertex `0`: the coordinate facets. -/
theorem activeSet_weightedSimplex_zero (ha : a ≠ 0) :
    activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w))
      (simplexSupport a) 0 = {none}ᶜ := by
  ext o
  cases o with
  | none => simpa using ha.symm
  | some k => simp

/-- The facets of the weighted simplex active at the vertex `(a / w p) e p*`: all of them except
the coordinate facet `x (e p) = 0`. -/
theorem activeSet_weightedSimplex_smul_proj (ha : a ≠ 0) {p : κ} (hp : w p ≠ 0) :
    activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w))
      (simplexSupport a) ((a / w p) • ContinuousLinearMap.proj p) = {some p}ᶜ := by
  ext o
  cases o with
  | none =>
    -- Only the `p`-th coordinate is nonzero, and it is `a / w p`.
    simp only [none_mem_activeSet_weightedSimplex_iff, mem_compl_iff, mem_singleton_iff,
      reduceCtorEq, not_false_eq_true, iff_true, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    rw [Fintype.sum_eq_single p fun k hk ↦ by rw [Pi.single_eq_of_ne hk.symm, mul_zero, mul_zero],
      Pi.single_eq_same, mul_one, mul_div_cancel₀ a (Nat.cast_ne_zero.2 hp)]
  | some k => simp [Pi.single_apply, ha, hp, eq_comm]

/-- At a vertex of the weighted simplex the inactive constraint determines the vertex: it is `0`
when the slanted facet is inactive and `(a / w p) e p*` when the facet `x (e p) = 0` is. -/
private theorem eq_zero_or_eq_smul_proj_of_mem_extremePoints_weightedSimplex (hw : ∀ k, w k ≠ 0)
    (ha : 0 < a) {x : StrongDual ℝ (κ → ℝ)}
    (hx : x ∈ (facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
      (simplexSupport a)).extremePoints ℝ) :
    x = 0 ∨ ∃ k, x = (a / w k) • ContinuousLinearMap.proj k := by
  obtain ⟨o, ho⟩ := exists_activeSet_weightedSimplex_eq_compl hw ha.ne' hx
  have hzero {k : κ} (hk : some k ≠ o) : x (Pi.single k 1) = 0 :=
    some_mem_activeSet_weightedSimplex_iff.1 (by rw [ho]; exact hk)
  rcases o with _ | p
  · exact Or.inl <| ContinuousLinearMap.pi_ext_single_one fun k ↦ by
      simpa using hzero (Option.some_ne_none k)
  · -- All values but the `p`-th vanish, and the weighted sum of the values is `a`.
    have hsum := none_mem_activeSet_weightedSimplex_iff.1 (by rw [ho]; simp)
    rw [Fintype.sum_eq_single p fun k hk ↦ by
      rw [hzero fun h ↦ hk (Option.some_injective _ h), mul_zero]] at hsum
    refine Or.inr ⟨p, ContinuousLinearMap.pi_ext_single_one fun k ↦ ?_⟩
    by_cases hk : k = p
    · subst hk
      have hwk : (w k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hw k)
      simp only [smul_apply, ContinuousLinearMap.proj_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one, ← hsum]
      field_simp
    · simpa [Pi.single_apply, hk] using hzero fun h ↦ hk (Option.some_injective _ h)

/-- **The vertices of the weighted simplex.** For `a > 0` and positive weights, the vertices are
`0` and the points `(a / w k) e k*`, where `e k*` is the `k`-th coordinate functional. -/
theorem mem_extremePoints_facetPolyhedron_weightedSimplex_iff (hw : ∀ k, w k ≠ 0) (ha : 0 < a)
    {x : StrongDual ℝ (κ → ℝ)} :
    x ∈ (facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
        (simplexSupport a)).extremePoints ℝ ↔
      x = 0 ∨ ∃ k, x = (a / w k) • ContinuousLinearMap.proj k := by
  refine ⟨eq_zero_or_eq_smul_proj_of_mem_extremePoints_weightedSimplex hw ha, fun hx ↦ ?_⟩
  have hmem : x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
      (simplexSupport a) := by
    rw [mem_facetPolyhedron_weightedSimplex_iff]
    rcases hx with rfl | ⟨p, rfl⟩
    · simp [ha.le]
    · refine ⟨fun k ↦ ?_, ?_⟩
      · simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
          Pi.single_apply]
        split_ifs <;> positivity
      · -- The slanted facet is active at this vertex.
        refine (none_mem_activeSet_weightedSimplex_iff.1 ?_).le
        rw [activeSet_weightedSimplex_smul_proj ha.ne' (hw p)]
        simp
  -- The active normals span: a functional vanishing on them vanishes on every `e k`.
  refine mem_extremePoints_facetPolyhedron_iff.2 ⟨hmem, fun f hf ↦ ?_⟩
  have hsome (k : κ) (hk : some k ∈ activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ)
      (weightedSimplexNormal w)) (simplexSupport a) x) : f (Pi.single k 1) = 0 := by
    simpa using hf (some k) hk
  rcases hx with rfl | ⟨p, rfl⟩
  · exact ContinuousLinearMap.pi_ext_single_one fun k ↦ by
      simpa using hsome k (by rw [activeSet_weightedSimplex_zero ha.ne']; simp)
  · -- The active normals are the `e k` with `k ≠ p` and `-w`.
    have hA := activeSet_weightedSimplex_smul_proj (w := w) ha.ne' (hw p)
    have hk (k : κ) (hk : k ≠ p) : f (Pi.single k 1) = 0 :=
      hsome k (by rw [hA]; simpa using hk)
    have hp : f (Pi.single p 1) = 0 := by
      have hsum := hf none (by rw [hA]; simp)
      rw [weightedSimplexNormal_none, map_neg, map_neg, f.apply_eq_sum_smul_single, neg_eq_zero,
        Fintype.sum_eq_single p fun k hkp ↦ by rw [hk k hkp, smul_zero], smul_eq_zero] at hsum
      exact hsum.resolve_left (by simpa using hw p)
    refine ContinuousLinearMap.pi_ext_single_one fun k ↦ ?_
    by_cases hkp : k = p
    · simpa [hkp] using hp
    · simpa using hk k hkp

/-- At every vertex of the weighted simplex exactly `#κ = rank ℤ^κ` constraints are active. -/
theorem ncard_activeSet_weightedSimplex (hw : ∀ k, w k ≠ 0) (ha : a ≠ 0)
    {x : StrongDual ℝ (κ → ℝ)} (hx : x ∈ (facetPolyhedron ((Int.castAddHom ℝ).compLeft κ)
      (weightedSimplexNormal w) (simplexSupport a)).extremePoints ℝ) :
    (activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w))
      (simplexSupport a) x).ncard = Module.finrank ℤ (κ → ℤ) := by
  obtain ⟨o, ho⟩ := exists_activeSet_weightedSimplex_eq_compl hw ha hx
  rw [ho, ncard_compl, ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_option,
    Nat.add_sub_cancel, Module.finrank_fintype_fun_eq_card]

/-- **A point only on the slanted facet.** For `a > 0`, nonempty `κ` and positive weights, the
point of the weighted simplex with coordinates `x (e k) = a / (#κ w k)` lies on the facet
`∑ k, w k x (e k) = a` and on no other facet. -/
theorem exists_activeSet_weightedSimplex_eq_none [Nonempty κ] (ha : 0 < a) (hw : ∀ k, w k ≠ 0) :
    ∃ x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
        (simplexSupport a),
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w))
        (simplexSupport a) x = {none} := by
  have hw₀ (k : κ) : (0 : ℝ) < w k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (hw k))
  have hn : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hsum : ∑ k, (w k : ℝ) *
      coordFunctional (fun k ↦ a / (Fintype.card κ * w k)) (Pi.single k 1) = a := by
    have h (k : κ) : (w k : ℝ) * (a / (Fintype.card κ * w k)) = a / Fintype.card κ := by
      field_simp [(hw₀ k).ne']
    simp only [coordFunctional_apply_single, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  refine ⟨coordFunctional fun k ↦ a / (Fintype.card κ * w k),
    mem_facetPolyhedron_weightedSimplex_iff.2 ⟨fun k ↦ ?_, hsum.le⟩, Set.ext fun o ↦ ?_⟩
  · rw [coordFunctional_apply_single]
    have := hw₀ k
    positivity
  · cases o with
    | none => simp only [none_mem_activeSet_weightedSimplex_iff, hsum, mem_singleton_iff]
    | some k => simp [coordFunctional_apply_single, ha.ne', hn.ne', (hw₀ k).ne']

/-- **A point only on a coordinate facet.** For `b > 0` with `(∑ m, w m - w k) b < a`, the point
of the weighted simplex of size `a` with the coordinate `x (e k) = 0` and all other coordinates
equal to `b` lies on the facet `x (e k) = 0` and on no other facet. Its weighted coordinate sum is
`(∑ m, w m - w k) b`. -/
theorem exists_activeSet_weightedSimplex_eq_some {b : ℝ} (hb : 0 < b) (k : κ)
    (hba : (∑ m, (w m : ℝ) - w k) * b < a) :
    ∃ x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
        (simplexSupport a),
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w))
          (simplexSupport a) x = {some k} ∧
        ∑ m, (w m : ℝ) * x (Pi.single m 1) = (∑ m, (w m : ℝ) - w k) * b := by
  have hsum : ∑ m, (w m : ℝ) * coordFunctional (fun m ↦ if m = k then 0 else b) (Pi.single m 1) =
      (∑ m, (w m : ℝ) - w k) * b := by
    have h (m : κ) :
        (w m : ℝ) * (if m = k then 0 else b) = w m * b - if m = k then w k * b else 0 := by
      split_ifs with hm <;> simp [hm]
    simp only [coordFunctional_apply_single, h, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, ← Finset.sum_mul, sub_mul]
  refine ⟨coordFunctional fun m ↦ if m = k then 0 else b,
    mem_facetPolyhedron_weightedSimplex_iff.2 ⟨fun m ↦ ?_, by rw [hsum]; exact hba.le⟩,
    Set.ext fun o ↦ ?_, hsum⟩
  · rw [coordFunctional_apply_single]
    split_ifs <;> simp [hb.le]
  · cases o with
    | none =>
      simp only [none_mem_activeSet_weightedSimplex_iff, hsum, mem_singleton_iff, reduceCtorEq,
        iff_false]
      exact hba.ne
    | some m => simp [coordFunctional_apply_single, hb.ne']

/-- **The weighted simplex is rational simple.** For `a > 0`, nonempty `κ`, positive weights and
a primitive weight vector `w`, the weighted simplex `{x | 0 ≤ x (e k), ∑ k, w k x (e k) ≤ a}` cut
out by the normals `e k` and `-w` of `ℤ^κ` is a rational simple polytope: with positive labels on
its facets it is a labeled polytope in the sense of Lerman–Tolman. -/
theorem isRationalSimple_weightedSimplex [Nonempty κ] (ha : 0 < a) (hw : ∀ k, w k ≠ 0)
    (hprim : IsPrimitive fun k ↦ (w k : ℤ)) :
    IsRationalSimple ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
      (simplexSupport a) where
  isBounded := isBounded_facetPolyhedron_weightedSimplex hw a
  ncard_activeSet _ hx := ncard_activeSet_weightedSimplex hw ha.ne' hx
  irredundant o := by
    cases o with
    | none => exact exists_activeSet_weightedSimplex_eq_none ha hw
    | some k =>
      -- A point with `x (e k) = 0` and all other coordinates equal to `a / (∑ m, w m + 1)`.
      have hS : 0 ≤ ∑ m, (w m : ℝ) := Finset.sum_nonneg fun m _ ↦ Nat.cast_nonneg (w m)
      have hba : (∑ m, (w m : ℝ) - w k) * (a / (∑ m, (w m : ℝ) + 1)) < a := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [(Nat.cast_nonneg (w k) : (0 : ℝ) ≤ w k)]
      obtain ⟨x, hxP, hx, -⟩ := exists_activeSet_weightedSimplex_eq_some (by positivity) k hba
      exact ⟨x, hxP, hx⟩
  isPrimitive o := by
    cases o with
    | none => exact hprim.neg
    | some k => simpa using (Pi.basisFun ℤ κ).isPrimitive k

/-! ### The vertex cones and the structure groups -/

omit [Fintype κ] in
/-- The labeled normals other than the one of the slanted facet are the rescaled coordinate
vectors `m (some k) e k`. -/
private theorem image_nsmul_weightedSimplexNormal_compl_none [Finite κ] (m : Option κ → ℕ) :
    (fun o ↦ m o • weightedSimplexNormal w o) '' {none}ᶜ =
      range fun k ↦ m (some k) • Pi.basisFun ℤ κ k := by
  ext v
  constructor
  · rintro ⟨o, ho, rfl⟩
    obtain ⟨k, rfl⟩ := Option.ne_none_iff_exists'.1 ho
    exact ⟨k, by simp⟩
  · rintro ⟨k, rfl⟩
    exact ⟨some k, by simp, by simp⟩

omit [Fintype κ] in
/-- The normals other than `-w` are the coordinate vectors, which generate `ℤ^κ`. -/
theorem span_weightedSimplexNormal_compl_none [Finite κ] :
    Submodule.span ℤ (weightedSimplexNormal w '' {none}ᶜ) = ⊤ := by
  have h := image_nsmul_weightedSimplexNormal_compl_none (w := w) 1
  simp only [Pi.one_apply, one_smul] at h
  exact (congrArg (Submodule.span ℤ) h).trans (Pi.basisFun ℤ κ).span_eq

omit [Fintype κ] in
/-- **The vertex cone lattice at `(a / w p) e p*`.** The normals other than `e p`, namely `-w`
and the `e k` with `k ≠ p`, span the sublattice of `ℤ^κ` spanned by `w p e p` and the `e k` with
`k ≠ p`. -/
theorem span_weightedSimplexNormal_compl_some [Finite κ] (p : κ) :
    Submodule.span ℤ (weightedSimplexNormal w '' {some p}ᶜ) =
      Submodule.span ℤ (range fun k ↦ (if k = p then w p else 1) • Pi.basisFun ℤ κ k) := by
  have := Fintype.ofFinite κ
  set S := Submodule.span ℤ (weightedSimplexNormal w '' {some p}ᶜ)
  set T := Submodule.span ℤ (range fun k ↦ (if k = p then w p else 1) • Pi.basisFun ℤ κ k)
  have hS {o : Option κ} (ho : o ≠ some p) : weightedSimplexNormal w o ∈ S :=
    Submodule.subset_span ⟨o, ho, rfl⟩
  have hT (k : κ) : (if k = p then w p else 1) • Pi.single k (1 : ℤ) ∈ T :=
    Submodule.subset_span ⟨k, by simp⟩
  have hTk {k : κ} (hk : k ≠ p) : Pi.single k (1 : ℤ) ∈ T := by simpa [hk] using hT k
  -- `w = w p e p + ∑_{k ≠ p} w k e k`.
  have hw : (fun k ↦ (w k : ℤ)) =
      w p • Pi.single p 1 + ∑ k ∈ Finset.univ.erase p, w k • Pi.single k (1 : ℤ) := by
    rw [Finset.add_sum_erase _ (fun k ↦ w k • Pi.single k (1 : ℤ)) (Finset.mem_univ p)]
    ext m
    simp [Finset.sum_apply, Pi.single_apply]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨o, ho, rfl⟩
    cases o with
    | none =>
      rw [SetLike.mem_coe, weightedSimplexNormal_none, neg_mem_iff, hw]
      refine T.add_mem (by simpa using hT p) (T.sum_mem fun k hk ↦ ?_)
      exact T.smul_of_tower_mem _ (hTk (Finset.ne_of_mem_erase hk))
    | some k => exact hTk fun h ↦ ho (h ▸ rfl)
  · rintro _ ⟨k, rfl⟩
    by_cases hk : k = p
    · -- `w p e p = -(-w) - ∑_{k ≠ p} w k e k`.
      subst hk
      have hwk : w k • Pi.single k (1 : ℤ) =
          -weightedSimplexNormal w none -
            ∑ m ∈ Finset.univ.erase k, w m • Pi.single m (1 : ℤ) := by
        rw [weightedSimplexNormal_none, neg_neg, hw, add_sub_cancel_right]
      simp only [↓reduceIte, Pi.basisFun_apply, SetLike.mem_coe, hwk]
      refine S.sub_mem (S.neg_mem (hS (by simp))) (S.sum_mem fun m hm ↦ ?_)
      exact S.smul_of_tower_mem _ (hS (o := some m) (by simpa using Finset.ne_of_mem_erase hm))
    · simpa [hk] using hS (o := some k) (by simpa using hk)

omit [Fintype κ] in
/-- **The vertex cone lattice at `(a / w p) e p*` has index `w p`.** -/
theorem card_quotient_span_weightedSimplexNormal_compl_some [Finite κ] (p : κ) :
    Nat.card ((κ → ℤ) ⧸ Submodule.span ℤ (weightedSimplexNormal w '' {some p}ᶜ)) = w p := by
  have := Fintype.ofFinite κ
  rw [span_weightedSimplexNormal_compl_some, (Pi.basisFun ℤ κ).card_quotient_span_range_nsmul]
  simp

/-- **The structure group over the vertex `0`.** With labels `m` on the facets of the weighted
simplex, the quotient of `ℤ^κ` by the labeled lattice of the vertex `0` has the product of the
labels of the coordinate facets as its `Nat.card`. -/
theorem card_quotient_labeledActiveLattice_weightedSimplex_zero (ha : a ≠ 0)
    (m : Option κ → ℕ) :
    Nat.card ((κ → ℤ) ⧸ labeledActiveLattice ((Int.castAddHom ℝ).compLeft κ)
      (weightedSimplexNormal w) (simplexSupport a) m 0) = ∏ k, m (some k) := by
  rw [labeledActiveLattice_def, activeSet_weightedSimplex_zero ha,
    image_nsmul_weightedSimplexNormal_compl_none, (Pi.basisFun ℤ κ).card_quotient_span_range_nsmul]

/-- **The structure group over the vertex `(a / w p) e p*`.** With labels `m` on the facets of the
weighted simplex of size `a > 0` with positive weights, the quotient of `ℤ^κ` by the labeled
lattice of the vertex `(a / w p) e p*` has `Nat.card` equal to the product of the labels of the
active facets, all but `some p`, times the weight `w p`. With unit labels it has `w p` elements
(`TauCeti.Toric.card_quotient_span_weightedSimplexNormal_compl_some`). -/
theorem card_quotient_labeledActiveLattice_weightedSimplex_smul_proj
    (hi : IsIntegralLattice ((Int.castAddHom ℝ).compLeft κ)) (hw : ∀ k, w k ≠ 0) (ha : 0 < a)
    (m : Option κ → ℕ) (p : κ) :
    Nat.card ((κ → ℤ) ⧸ labeledActiveLattice ((Int.castAddHom ℝ).compLeft κ)
      (weightedSimplexNormal w) (simplexSupport a) m ((a / w p) • ContinuousLinearMap.proj p)) =
        (∏ o ∈ Finset.univ.erase (some p), m o) * w p := by
  have hx : (a / w p) • ContinuousLinearMap.proj p ∈ (facetPolyhedron
      ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
        (simplexSupport a)).extremePoints ℝ :=
    (mem_extremePoints_facetPolyhedron_weightedSimplex_iff hw ha).2 (Or.inr ⟨p, rfl⟩)
  rw [card_quotient_labeledActiveLattice (linearIndepOn_activeSet_of_ncard_eq hi hx
      (ncard_activeSet_weightedSimplex hw ha.ne' hx)),
    activeSet_weightedSimplex_smul_proj ha.ne' (hw p),
    card_quotient_span_weightedSimplexNormal_compl_some,
    show ({some p}ᶜ : Set (Option κ)) = ↑(Finset.univ.erase (some p)) by ext; simp,
    finprod_mem_coe_finset]

/-- **Unimodular vertex cones.** For `a > 0` and positive weights, the normals active at every
vertex of the weighted simplex generate `ℤ^κ` exactly when all weights are one. -/
theorem forall_span_activeSet_weightedSimplex_eq_top_iff (hw : ∀ k, w k ≠ 0) (ha : 0 < a) :
    (∀ x ∈ (facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
        (simplexSupport a)).extremePoints ℝ,
      Submodule.span ℤ (weightedSimplexNormal w '' activeSet (facetPairing
        ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)) (simplexSupport a) x) = ⊤) ↔
      ∀ k, w k = 1 := by
  have hcard {S : Submodule ℤ (κ → ℤ)} : Nat.card ((κ → ℤ) ⧸ S) = 1 ↔ S = ⊤ := by
    rw [Nat.card_eq_one_iff_unique, and_iff_left (inferInstance : Nonempty ((κ → ℤ) ⧸ S)),
      Submodule.Quotient.subsingleton_iff]
  refine ⟨fun h k ↦ ?_, fun h x hx ↦ ?_⟩
  · have := h _ ((mem_extremePoints_facetPolyhedron_weightedSimplex_iff hw ha).2 (Or.inr ⟨k, rfl⟩))
    rw [activeSet_weightedSimplex_smul_proj ha.ne' (hw k), ← hcard,
      card_quotient_span_weightedSimplexNormal_compl_some] at this
    exact this
  · rcases (mem_extremePoints_facetPolyhedron_weightedSimplex_iff hw ha).1 hx with rfl | ⟨p, rfl⟩
    · rw [activeSet_weightedSimplex_zero ha.ne', span_weightedSimplexNormal_compl_none]
    · rw [activeSet_weightedSimplex_smul_proj ha.ne' (hw p), ← hcard,
        card_quotient_span_weightedSimplexNormal_compl_some, h]

/-! ### Delzant weighted simplices -/

/-- **The weighted simplex is Delzant exactly when all weights are one**, for `a > 0` and nonempty
`κ`. Then it is the standard simplex, the moment polytope of `ℂPⁿ`. Otherwise it is not Delzant: a
weight `w p > 1` gives a vertex cone at `(a / w p) e p*` of index `w p`, which is not unimodular,
and a weight `w p = 0` makes the polyhedron unbounded. -/
theorem isDelzant_weightedSimplex_iff [Nonempty κ] (ha : 0 < a) :
    IsDelzant ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w) (simplexSupport a) ↔
      ∀ k, w k = 1 := by
  by_cases hw : ∀ k, w k ≠ 0
  · rw [isDelzant_iff_isRationalSimple, forall_span_activeSet_weightedSimplex_eq_top_iff hw ha]
    refine ⟨And.right, fun h ↦ ⟨isRationalSimple_weightedSimplex ha hw ?_, h⟩⟩
    -- With all weights one, any coordinate functional sends `w` to `1`.
    obtain ⟨k⟩ := ‹Nonempty κ›
    exact isPrimitive_def.2 ⟨LinearMap.proj k, by simp [h]⟩
  refine iff_of_false (fun h ↦ ?_) fun h ↦ hw fun k ↦ by simp [h k]
  obtain ⟨k, hk⟩ : ∃ k, w k = 0 := by simpa using hw
  -- With `w k = 0`, the `k`-th coordinate functional spans a half-line in the polyhedron.
  have h0 : (0 : StrongDual ℝ (κ → ℝ)) ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft κ)
      (weightedSimplexNormal w) (simplexSupport a) :=
    mem_facetPolyhedron_weightedSimplex_iff.2 (by simp [ha.le])
  have hf : coordFunctional (Pi.single k 1) = 0 :=
    eq_zero_of_isBounded_facetPolyhedron h.isBounded h0 fun o ↦ by
      rw [(coordFunctional _).apply_eq_sum_smul_single
        ((Int.castAddHom ℝ).compLeft κ (weightedSimplexNormal w o))]
      cases o <;> simp [coordFunctional_apply_single, Pi.single_apply, hk, apply_ite]
  simpa [coordFunctional_apply_single] using DFunLike.congr_fun hf (Pi.single k 1)

/-- **Labeled weighted simplices.** For `a > 0`, nonempty `κ` and natural-number labels `m`, the
labeled presentation `(m o • u o, m o * c o)` of the weighted simplex is Delzant exactly when all
labels and all weights are one. In Lerman–Tolman's smoothness criterion both conditions are needed:
with unit labels and a weight `w p > 1`, the labeled weighted simplex is not Delzant. -/
theorem isDelzant_nsmul_weightedSimplex_iff [Nonempty κ] (ha : 0 < a) {m : Option κ → ℕ} :
    IsDelzant ((Int.castAddHom ℝ).compLeft κ) (fun o ↦ m o • weightedSimplexNormal w o)
        (fun o ↦ m o * simplexSupport a o) ↔
      (∀ o, m o = 1) ∧ ∀ k, w k = 1 := by
  rw [TauCeti.Toric.isDelzant_nsmul_iff, isDelzant_weightedSimplex_iff ha]

end TauCeti.Toric
