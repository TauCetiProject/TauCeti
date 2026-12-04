/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.Basic
public import TauCeti.Geometry.Toric.Delzant.TangentCone

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.Algebra.Group.Pi.Lemmas
import Mathlib.LinearAlgebra.Pi
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# The standard simplex as a Delzant polytope

The moment polytope of complex projective space `ℂPⁿ`, for the action of the torus `Tⁿ` rotating
the last `n` homogeneous coordinates, is a standard simplex. On `ℝ^κ` with its integral lattice
`ℤ^κ` (`(Int.castAddHom ℝ).compLeft κ`), the inward normals

* `e k` for each `k : κ`, with support constant `0`, and
* `-∑ k, e k = -1`, with support constant `-a`,

(`TauCeti.Toric.simplexNormal κ` and `TauCeti.Toric.simplexSupport a`, indexed by `Option κ`)
cut out the simplex

`{x ∈ (ℝ^κ)* | 0 ≤ x (e k) for every k, and ∑ k, x (e k) ≤ a}`

(`TauCeti.Toric.mem_facetPolyhedron_simplex_iff`). It is bounded, since its points have norm at
most `|a|` (`TauCeti.Toric.isBounded_facetPolyhedron_simplex`). For `a > 0` and `κ` nonempty
this is a Delzant polytope (`TauCeti.Toric.isDelzant_simplex`), and its vertices are `0` and the
points `a e k*` (`TauCeti.Toric.mem_extremePoints_facetPolyhedron_simplex_iff`). Each of its
`#κ + 1` facets is cut out by one of the normals. At a vertex all constraints but one are active:
if two constraints `o₁ ≠ o₂` were inactive, a nonzero functional on `ℝ^κ` (a coordinate, or a
difference of two coordinates) would vanish on all the active normals. At the vertex `0` the
edge vectors are the coordinate functionals `e k*`; at the vertex `a e p*` they are `-e p*`, the
edge leaving the slanted facet towards `0`, and, for `k ≠ p`, `e k* - e p*`, the edge in the
slanted facet towards `a e k*`. The edge vector indexed by a facet is the edge leaving it. Any
`#κ` of the `#κ + 1` normals generate `ℤ^κ`: when the missing normal is `-1`, the remaining
normals are the coordinate vectors `e k`, which generate `ℤ^κ`; when it is `e k`, it is recovered
as `e k = -(-1) - ∑_{m ≠ k} e m`. Having `#κ = rank ℤ^κ` elements, they then form a basis of `ℤ^κ`.

## Main definitions

* `TauCeti.Toric.simplexNormal κ`: the normals `e k` and `-1` of the standard simplex.
* `TauCeti.Toric.simplexSupport a`: the support constants `0` and `-a`.

## Main results

* `TauCeti.Toric.mem_facetPolyhedron_simplex_iff`: the polyhedron is the simplex of size `a`.
* `TauCeti.Toric.none_mem_activeSet_simplex_iff`, `TauCeti.Toric.some_mem_activeSet_simplex_iff`:
  the facets of the simplex.
* `TauCeti.Toric.mem_facetPolyhedron_simplex_of_sum_le`: the simplex of size `ε ≤ a` at the
  corner `0` lies in it.
* `TauCeti.Toric.isBounded_facetPolyhedron_simplex`: the simplex is bounded.
* `TauCeti.Toric.mem_extremePoints_facetPolyhedron_simplex_iff`: for `a > 0` its vertices are `0`
  and the points `a e k*`.
* `TauCeti.Toric.ncard_extremePoints_facetPolyhedron_simplex`: for `a > 0` it has `#κ + 1`
  vertices.
* `TauCeti.Toric.exists_activeSet_simplex_eq_none`,
  `TauCeti.Toric.exists_activeSet_simplex_eq_some`: points lying on only one facet.
* `TauCeti.Toric.isDelzant_simplex`: for `a > 0` and `κ` nonempty it is a Delzant polytope.
* `TauCeti.Toric.none_notMem_activeSet_simplex_zero`,
  `TauCeti.Toric.coe_map_some_eq_activeSet_simplex_zero`,
  `TauCeti.Toric.mem_activeSet_simplex_smul_proj_iff`: the facets active at the vertices.
* `TauCeti.Toric.edgeBasis_simplex_zero`, `TauCeti.Toric.edgeBasis_simplex_smul_proj_none`,
  `TauCeti.Toric.edgeBasis_simplex_smul_proj_some`: the edge vectors at the vertices: `e k*` at
  `0`, and `-e p*` and `e k* - e p*` at `a e p*`.
* `TauCeti.Toric.linearCombination_simplexNormal`: the combinations of the real normals.
* `TauCeti.Toric.surjective_linearCombination_simplexNormal`: the real normals span `ℝ^κ`.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 27 and 28.
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1.
-/

public section

noncomputable section

open Set

namespace TauCeti.Toric

variable {κ : Type*}

/-- The support constants of the standard simplex of size `a`: `-a` for the facet with normal
`-1`, indexed by `none`, and `0` for the coordinate facets. -/
def simplexSupport (a : ℝ) : Option κ → ℝ
  | none => -a
  | some _ => 0

@[simp]
theorem simplexSupport_none (a : ℝ) : simplexSupport (κ := κ) a none = -a :=
  (rfl)

@[simp]
theorem simplexSupport_some (a : ℝ) (k : κ) : simplexSupport a (some k) = 0 :=
  (rfl)

variable [DecidableEq κ]

variable (κ) in
/-- The inward facet normals of the standard simplex in `ℝ^κ`: the coordinate vectors `e k` of
`ℤ^κ`, indexed by `some k`, and `-∑ k, e k = -1`, indexed by `none`. -/
def simplexNormal : Option κ → κ → ℤ
  | none => -1
  | some k => Pi.single k 1

@[simp]
theorem simplexNormal_none : simplexNormal κ none = -1 :=
  (rfl)

@[simp]
theorem simplexNormal_some (k : κ) : simplexNormal κ (some k) = Pi.single k 1 :=
  (rfl)

/-- Any two of the normals can be omitted by a nonzero functional on `ℝ^κ` vanishing on all the
others: a coordinate, or a difference of two coordinates. -/
private theorem exists_ne_zero_forall_apply_simplexNormal_eq_zero {o₁ o₂ : Option κ}
    (h : o₁ ≠ o₂) : ∃ w : StrongDual ℝ (κ → ℝ), w ≠ 0 ∧ ∀ o, o ≠ o₁ → o ≠ o₂ →
      w ((Int.castAddHom ℝ).compLeft κ (simplexNormal κ o)) = 0 := by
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
    refine ⟨p k - p l, fun h ↦ ?_, fun o h₁ h₂ ↦ ?_⟩
    · simpa [p, hkl] using congrArg (· (Pi.single k 1)) h
    cases o with
    | none => simp [p]
    | some m =>
      have hmk : m ≠ k := fun hmk ↦ h₁ (congrArg some hmk)
      have hml : m ≠ l := fun hml ↦ h₂ (congrArg some hml)
      simp [p, hmk, hml]

/-- The normals other than `simplexNormal κ o` generate `ℤ^κ`. -/
private theorem span_simplexNormal_compl [Finite κ] (o : Option κ) :
    Submodule.span ℤ (simplexNormal κ '' {o}ᶜ) = ⊤ := by
  have := Fintype.ofFinite κ
  set S := Submodule.span ℤ (simplexNormal κ '' {o}ᶜ)
  have hmem {o'} (h : o' ≠ o) : simplexNormal κ o' ∈ S := Submodule.subset_span ⟨o', h, rfl⟩
  have hsingle (k : κ) (hk : some k ≠ o) : Pi.single k (1 : ℤ) ∈ S := hmem hk
  rw [eq_top_iff, ← (Pi.basisFun ℤ κ).span_eq, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  rw [Pi.basisFun_apply]
  by_cases hk : some k = o
  · -- The omitted normal is `e k`, which is `-(-1) - ∑_{m ≠ k} e m`.
    subst hk
    have hsum : Pi.single k (1 : ℤ) + ∑ m ∈ Finset.univ.erase k, (Pi.single m 1 : κ → ℤ) = 1 := by
      rw [Finset.add_sum_erase _ (fun m ↦ (Pi.single m 1 : κ → ℤ)) (Finset.mem_univ k)]
      simpa using Finset.univ_sum_single (1 : κ → ℤ)
    rw [SetLike.mem_coe, eq_sub_iff_add_eq.2 hsum]
    refine S.sub_mem (by simpa using S.neg_mem (hmem (o' := none) (by simp))) ?_
    exact S.sum_mem fun m hm ↦ hsingle m (by simpa using Finset.ne_of_mem_erase hm)
  · exact hsingle k hk

variable [Fintype κ]

/-- A functional on `ℝ^κ` sends the image `1` of `1 ∈ ℤ^κ` to the sum of its values on the
coordinate vectors. -/
private theorem apply_compLeft_one (x : StrongDual ℝ (κ → ℝ)) :
    x ((Int.castAddHom ℝ).compLeft κ 1) = ∑ k, x (Pi.single k 1) := by
  have h₁ : (Int.castAddHom ℝ).compLeft κ 1 = 1 := by ext; simp
  rw [h₁]
  simpa [← Pi.single_apply, Pi.single_comm _ (1 : ℝ)] using
    (x : (κ → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ 1

-- The two characterisations below have `high` priority so that `simp` reaches the coordinate
-- forms before the general `mem_facetPolyhedron` and `mem_activeSet` unfold their left-hand sides.

/-- **The standard simplex.** The polyhedron cut out by the normals `e k` and `-1` with support
constants `0` and `-a` is the simplex `{x | 0 ≤ x (e k) for every k, and ∑ k, x (e k) ≤ a}`. -/
@[simp high]
theorem mem_facetPolyhedron_simplex_iff {a : ℝ} {x : StrongDual ℝ (κ → ℝ)} :
    x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) (simplexSupport a) ↔
      (∀ k, 0 ≤ x (Pi.single k 1)) ∧ ∑ k, x (Pi.single k 1) ≤ a := by
  simp [Option.forall, apply_compLeft_one, and_comm]

/-- The slanted facet `∑ k, x (e k) = a` of the simplex. -/
@[simp high]
theorem none_mem_activeSet_simplex_iff {a : ℝ} {x : StrongDual ℝ (κ → ℝ)} :
    none ∈ activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
      (simplexSupport a) x ↔ ∑ k, x (Pi.single k 1) = a := by
  simp [apply_compLeft_one]

/-- The coordinate facet `x (e k) = 0` of the simplex. -/
theorem some_mem_activeSet_simplex_iff {a : ℝ} {x : StrongDual ℝ (κ → ℝ)} {k : κ} :
    some k ∈ activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
      (simplexSupport a) x ↔ x (Pi.single k 1) = 0 := by
  simp

/-- Up to the depth `a`, the simplex `{0 ≤ x(eₖ), ∑ k, x(eₖ) ≤ ε}` at the corner `0` of the
simplex of size `a` lies in it. -/
theorem mem_facetPolyhedron_simplex_of_sum_le {a ε : ℝ} (hεa : ε ≤ a) {x : StrongDual ℝ (κ → ℝ)}
    (hxs : ∀ j ∈ (Finset.univ.map .some : Finset (Option κ)),
      simplexSupport a j ≤ x ((Int.castAddHom ℝ).compLeft κ (simplexNormal κ j)))
    (hxε : ∑ j ∈ (Finset.univ.map .some : Finset (Option κ)),
      (x ((Int.castAddHom ℝ).compLeft κ (simplexNormal κ j)) - simplexSupport a j) ≤ ε) :
    x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) (simplexSupport a) := by
  have hu (k : κ) :
      (Int.castAddHom ℝ).compLeft κ (simplexNormal κ (some k)) = Pi.single k 1 := by
    simp
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.some_apply,
    forall_exists_index, forall_apply_eq_imp_iff, hu, simplexSupport_some] at hxs
  simp only [Finset.sum_map, Function.Embedding.some_apply, hu, simplexSupport_some,
    sub_zero] at hxε
  exact mem_facetPolyhedron_simplex_iff.2 ⟨hxs, hxε.trans hεa⟩

/-- **The simplex is bounded.** Its points have norm at most `|a|`. -/
theorem isBounded_facetPolyhedron_simplex (a : ℝ) :
    Bornology.IsBounded
      (facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) (simplexSupport a)) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨|a|, fun x hx ↦ ?_⟩
  obtain ⟨hx₀, hxa⟩ := mem_facetPolyhedron_simplex_iff.1 hx
  rw [Metric.mem_closedBall, dist_zero_right]
  refine ContinuousLinearMap.opNorm_le_bound x (abs_nonneg a) fun v ↦ ?_
  have hxv : x v = ∑ k, v k * x (Pi.single k 1) := by
    simpa [← Pi.single_apply, Pi.single_comm _ (1 : ℝ)] using
      (x : (κ → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ v
  rw [hxv, mul_comm |a|]
  calc ‖∑ k, v k * x (Pi.single k 1)‖ ≤ ∑ k, ‖v‖ * x (Pi.single k 1) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_mul, Real.norm_of_nonneg (hx₀ k)]
        exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v k) (hx₀ k)
    _ ≤ ‖v‖ * |a| := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hxa.trans (le_abs_self a)) (norm_nonneg v)

/-- At a vertex of the simplex, all constraints but one are active. -/
private theorem exists_activeSet_eq_compl_of_mem_extremePoints {a : ℝ} (ha : a ≠ 0)
    {x : StrongDual ℝ (κ → ℝ)} (hx : x ∈ (facetPolyhedron ((Int.castAddHom ℝ).compLeft κ)
      (simplexNormal κ) (simplexSupport a)).extremePoints ℝ) :
    ∃ o, activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
      (simplexSupport a) x = {o}ᶜ := by
  obtain ⟨-, hker⟩ := mem_extremePoints_facetPolyhedron_iff.1 hx
  set A := activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
    (simplexSupport a) x
  -- Not every constraint is active: otherwise `∑ k, x (e k)` would be both `0` and `a`.
  obtain ⟨o, ho⟩ : ∃ o, o ∉ A := by
    by_contra! hall
    have h₀ : ∀ k, x (Pi.single k 1) = 0 := fun k ↦ some_mem_activeSet_simplex_iff.1 (hall _)
    exact ha (by simpa [h₀] using (none_mem_activeSet_simplex_iff.1 (hall none)).symm)
  -- Two inactive constraints would leave a nonzero functional vanishing on the active normals.
  refine ⟨o, Set.ext fun o' ↦ ⟨fun h₁ h₂ ↦ ho (h₂ ▸ h₁), fun h₁ ↦ ?_⟩⟩
  by_contra h₂
  obtain ⟨w, hw, hw₀⟩ := exists_ne_zero_forall_apply_simplexNormal_eq_zero h₁
  exact hw (hker w fun j hj ↦ hw₀ j (fun h ↦ h₂ (h ▸ hj)) fun h ↦ ho (h ▸ hj))

/-- A point at which all constraints but one are active is a smooth vertex: the remaining `#κ`
normals form a basis of `ℤ^κ`. -/
private theorem isSmoothVertex_simplex_of_activeSet_eq_compl {a : ℝ}
    {x : StrongDual ℝ (κ → ℝ)} {o : Option κ}
    (hx : activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
      (simplexSupport a) x = {o}ᶜ) :
    IsSmoothVertex ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) (simplexSupport a) x := by
  rw [isSmoothVertex_iff_linearIndepOn, hx]
  refine ⟨linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_, span_simplexNormal_compl o⟩
  · rw [← image_eq_range, span_simplexNormal_compl]
  · rw [Module.finrank_fintype_fun_eq_card, Fintype.card_compl_set, Fintype.card_option,
      Set.card_singleton, Nat.add_sub_cancel]

/-- At a vertex of the simplex the inactive constraint determines the vertex: it is `0` when the
slanted facet is inactive and `a e p*` when the facet `x (e p) = 0` is. -/
private theorem eq_zero_or_eq_smul_proj_of_mem_extremePoints {a : ℝ} (ha : 0 < a)
    {x : StrongDual ℝ (κ → ℝ)} (hx : x ∈ (facetPolyhedron ((Int.castAddHom ℝ).compLeft κ)
      (simplexNormal κ) (simplexSupport a)).extremePoints ℝ) :
    x = 0 ∨ ∃ k, x = a • ContinuousLinearMap.proj k := by
  obtain ⟨o, ho⟩ := exists_activeSet_eq_compl_of_mem_extremePoints ha.ne' hx
  have hzero {k : κ} (hk : some k ≠ o) : x (Pi.single k 1) = 0 :=
    some_mem_activeSet_simplex_iff.1 (by rw [ho]; exact hk)
  rcases o with _ | p
  · exact Or.inl <| ContinuousLinearMap.pi_ext_single_one fun k ↦ by
      simpa using hzero (Option.some_ne_none k)
  · -- All values but the `p`-th vanish, and the values sum to `a`.
    have hsum := none_mem_activeSet_simplex_iff.1 (by rw [ho]; simp)
    rw [Fintype.sum_eq_single p fun k hk ↦ hzero fun h ↦ hk (Option.some_injective _ h)] at hsum
    refine Or.inr ⟨p, ContinuousLinearMap.pi_ext_single_one fun k ↦ ?_⟩
    by_cases hk : k = p
    · subst hk
      simpa using hsum
    · simpa [Pi.single_apply, hk] using hzero fun h ↦ hk (Option.some_injective _ h)

/-- **The vertices of the standard simplex.** For `a > 0`, the vertices are `0` and the points
`a e k*`, where `e k*` is the `k`-th coordinate functional. -/
theorem mem_extremePoints_facetPolyhedron_simplex_iff {a : ℝ} (ha : 0 < a)
    {x : StrongDual ℝ (κ → ℝ)} :
    x ∈ (facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ)
        (simplexSupport a)).extremePoints ℝ ↔
      x = 0 ∨ ∃ k, x = a • ContinuousLinearMap.proj k := by
  refine ⟨eq_zero_or_eq_smul_proj_of_mem_extremePoints ha, fun hx ↦ ?_⟩
  have hmem : x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ)
      (simplexSupport a) := by
    rw [mem_facetPolyhedron_simplex_iff]
    rcases hx with rfl | ⟨p, rfl⟩
    · simp [ha.le]
    · refine ⟨fun k ↦ ?_, by simp [Pi.single_apply]⟩
      simp only [Pi.single_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      split_ifs <;> simp [ha.le]
  -- The active normals span: a functional vanishing on them vanishes on every `e k`.
  refine mem_extremePoints_facetPolyhedron_iff.2 ⟨hmem, fun w hw ↦ ?_⟩
  have hsome (k : κ) (hk : some k ∈ activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ)
      (simplexNormal κ)) (simplexSupport a) x) : w (Pi.single k 1) = 0 := by
    simpa using hw (some k) hk
  rcases hx with rfl | ⟨p, rfl⟩
  · exact ContinuousLinearMap.pi_ext_single_one fun k ↦ by
      simpa using hsome k (some_mem_activeSet_simplex_iff.2 (by simp))
  · -- The active normals are the `e k` with `k ≠ p` and `-1`.
    have hk (k : κ) (hk : k ≠ p) : w (Pi.single k 1) = 0 :=
      hsome k (some_mem_activeSet_simplex_iff.2 (by simp [hk]))
    have hp : w (Pi.single p 1) = 0 := by
      have hsum := hw none (none_mem_activeSet_simplex_iff.2 (by simp [Pi.single_apply]))
      rwa [simplexNormal_none, map_neg, map_neg, apply_compLeft_one, neg_eq_zero,
        Fintype.sum_eq_single p hk] at hsum
    refine ContinuousLinearMap.pi_ext_single_one fun k ↦ ?_
    by_cases hkp : k = p
    · simpa [hkp] using hp
    · simpa using hk k hkp

/-- **The standard simplex has `#κ + 1` vertices**: for `a > 0`, the vertex `0` and the `#κ`
distinct points `a e k*`. -/
theorem ncard_extremePoints_facetPolyhedron_simplex {a : ℝ} (ha : 0 < a) :
    ((facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ)
        (simplexSupport a)).extremePoints ℝ).ncard = Fintype.card κ + 1 := by
  let f : κ → StrongDual ℝ (κ → ℝ) := fun k ↦ a • ContinuousLinearMap.proj k
  have hf (k m : κ) : f k (Pi.single m 1) = if k = m then a else 0 := by
    simp [f, Pi.single_apply]
  have hinj : Function.Injective f := fun k m h ↦
    (by simpa [hf, ha.ne'] using congrArg (· (Pi.single k 1)) h : m = k).symm
  have hS : (facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ)
      (simplexSupport a)).extremePoints ℝ = insert 0 (range f) := by
    ext x
    rw [mem_extremePoints_facetPolyhedron_simplex_iff ha, mem_insert_iff, mem_range]
    simp only [f, eq_comm (b := x)]
  rw [hS, ncard_insert_of_notMem, ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
  rintro ⟨k, hk⟩
  simpa [hf, ha.ne'] using congrArg (· (Pi.single k 1)) hk

/-- **A point only on the slanted facet.** For `a > 0` and `κ` nonempty, the barycentre of the
facet `∑ k, x (e k) = a` of the simplex lies on no other facet. -/
theorem exists_activeSet_simplex_eq_none [Nonempty κ] {a : ℝ} (ha : 0 < a) :
    ∃ x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) (simplexSupport a),
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
        (simplexSupport a) x = {none} := by
  -- The point with coordinates `y`.
  let pt (y : κ → ℝ) : StrongDual ℝ (κ → ℝ) := ∑ k, y k • ContinuousLinearMap.proj k
  have hpt (y : κ → ℝ) (m : κ) : pt y (Pi.single m 1) = y m := by
    simp [pt, Pi.single_apply]
  have hn : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨pt fun _ ↦ a / Fintype.card κ,
    mem_facetPolyhedron_simplex_iff.2 ⟨fun k ↦ ?_, ?_⟩, Set.ext fun o ↦ ?_⟩
  · rw [hpt]; positivity
  · simp [hpt, mul_div_cancel₀ _ hn.ne']
  · cases o with
    | none => simp [hpt, mul_div_cancel₀ _ hn.ne']
    | some k => simp [hpt, ha.ne', hn.ne']

/-- **A point only on a coordinate facet.** For `b > 0` with `(#κ - 1) b < a`, the point of the
simplex of size `a` with the coordinate `x (e k) = 0` and all other coordinates equal to `b` lies on
the facet `x (e k) = 0` and on no other facet. Its coordinates sum to `(#κ - 1) b`. -/
theorem exists_activeSet_simplex_eq_some {a b : ℝ} (hb : 0 < b) (k : κ)
    (hba : (Fintype.card κ - 1) * b < a) :
    ∃ x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) (simplexSupport a),
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
          (simplexSupport a) x = {some k} ∧
        ∑ m, x (Pi.single m 1) = (Fintype.card κ - 1) * b := by
  -- The point with coordinates `y`.
  let pt (y : κ → ℝ) : StrongDual ℝ (κ → ℝ) := ∑ k, y k • ContinuousLinearMap.proj k
  have hpt (y : κ → ℝ) (m : κ) : pt y (Pi.single m 1) = y m := by
    simp [pt, Pi.single_apply]
  have hsum : ∑ m, pt (fun m ↦ if m = k then 0 else b) (Pi.single m 1) =
      (Fintype.card κ - 1) * b := by
    have h (m : κ) : (if m = k then 0 else b) = b - if m = k then b else 0 := by
      split_ifs <;> ring
    simp only [hpt, h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  refine ⟨pt fun m ↦ if m = k then 0 else b,
    mem_facetPolyhedron_simplex_iff.2 ⟨fun m ↦ ?_, by rw [hsum]; exact hba.le⟩,
    Set.ext fun o ↦ ?_, hsum⟩
  · rw [hpt]; split_ifs <;> simp [hb.le]
  · cases o with
    | none =>
      simp only [none_mem_activeSet_simplex_iff, hsum, mem_singleton_iff, reduceCtorEq, iff_false]
      exact hba.ne
    | some m => simp [hpt, hb.ne']

/-- **The standard simplex is a Delzant polytope.** For `a > 0` and `κ` nonempty, the simplex
`{x | 0 ≤ x (e k), ∑ k, x (e k) ≤ a}` cut out by the normals `e k` and `-1` of `ℤ^κ` is a Delzant
polytope: the moment polytope of `ℂPⁿ` for `n = #κ`. -/
theorem isDelzant_simplex [Nonempty κ] {a : ℝ} (ha : 0 < a) :
    IsDelzant ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) (simplexSupport a) := by
  refine ⟨isBounded_facetPolyhedron_simplex a, fun x hx ↦ ?_, fun o ↦ ?_⟩
  · obtain ⟨o, ho⟩ := exists_activeSet_eq_compl_of_mem_extremePoints ha.ne' hx
    exact isSmoothVertex_simplex_of_activeSet_eq_compl ho
  · cases o with
    | none => exact exists_activeSet_simplex_eq_none ha
    | some k =>
      -- A point with `x (e k) = 0` and all other coordinates equal to `a / (#κ + 1)`.
      have hba : (Fintype.card κ - 1) * (a / (Fintype.card κ + 1)) < a := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        linarith
      obtain ⟨x, hxP, hx, -⟩ := exists_activeSet_simplex_eq_some (by positivity) k hba
      exact ⟨x, hxP, hx⟩

/-! ### The edge vectors -/

/-- At the vertex `0` of the simplex, the slanted facet `∑ k, x (e k) = a` is not active. -/
theorem none_notMem_activeSet_simplex_zero {a : ℝ} (ha : a ≠ 0) :
    none ∉ activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
      (simplexSupport a) 0 := by
  simpa using ha.symm

/-- The corner `0` of the simplex is where its coordinate facets meet. -/
theorem coe_map_some_eq_activeSet_simplex_zero {a : ℝ} (ha : a ≠ 0) :
    ((Finset.univ.map .some : Finset (Option κ)) : Set (Option κ)) =
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
        (simplexSupport a) 0 := by
  ext o
  cases o with
  | none => exact iff_of_false (by simp) (none_notMem_activeSet_simplex_zero ha)
  | some k => exact iff_of_true (by simp) (some_mem_activeSet_simplex_iff.2 (by simp))

/-- The facets of the simplex active at the vertex `a e p*`: all of them except the coordinate
facet `x (e p) = 0`. -/
theorem mem_activeSet_simplex_smul_proj_iff {a : ℝ} (ha : a ≠ 0) {p : κ} {o : Option κ} :
    o ∈ activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
      (simplexSupport a) (a • ContinuousLinearMap.proj p) ↔ o ≠ some p := by
  cases o with
  | none => simp [Pi.single_apply]
  | some l => simp [Pi.single_apply, ha, eq_comm]

/-- At the vertex `0` of the standard simplex, the edge vector indexed by (leaving) the facet
`x (e k) ≥ 0` is the coordinate functional `e k*`, the edge towards `a e k*`. -/
theorem edgeBasis_simplex_zero {a : ℝ} (ha : a ≠ 0)
    (hi : IsIntegralLattice ((Int.castAddHom ℝ).compLeft κ))
    (hv : IsSmoothVertex ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) (simplexSupport a) 0)
    (e : activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
      (simplexSupport a) 0) {k : κ} (he : e.val = some k) :
    hv.edgeBasis hi e = ContinuousLinearMap.proj k := by
  classical
  refine ((hv.eq_edgeBasis_iff _ e _).2 fun ⟨j, hj⟩ ↦ ?_).symm
  cases j with
  | none => exact absurd hj (none_notMem_activeSet_simplex_zero ha)
  | some l => simp [Subtype.ext_iff, he, simplexNormal_some, Pi.single_apply]

/-- At the vertex `a e p*` of the standard simplex, the edge vector indexed by (leaving) the
slanted facet is `-e p*`, the edge towards `0`. -/
theorem edgeBasis_simplex_smul_proj_none {a : ℝ} (ha : a ≠ 0) {p : κ}
    (hi : IsIntegralLattice ((Int.castAddHom ℝ).compLeft κ))
    (hv : IsSmoothVertex ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) (simplexSupport a)
      (a • ContinuousLinearMap.proj p))
    (e : activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
      (simplexSupport a) (a • ContinuousLinearMap.proj p)) (he : e.val = none) :
    hv.edgeBasis hi e = -ContinuousLinearMap.proj p := by
  classical
  refine ((hv.eq_edgeBasis_iff _ e _).2 fun ⟨j, hj⟩ ↦ ?_).symm
  cases j with
  | none => simp [Subtype.ext_iff, he, simplexNormal_none]
  | some l =>
    have hlp : l ≠ p := fun h ↦ (mem_activeSet_simplex_smul_proj_iff ha).1 hj (h ▸ rfl)
    simp [Subtype.ext_iff, he, simplexNormal_some, hlp.symm]

/-- At the vertex `a e p*` of the standard simplex, the edge vector indexed by (leaving) the facet
`x (e k) ≥ 0`, `k ≠ p`, is `e k* - e p*`, the edge in the slanted facet towards `a e k*`. -/
theorem edgeBasis_simplex_smul_proj_some {a : ℝ} (ha : a ≠ 0) {p : κ}
    (hi : IsIntegralLattice ((Int.castAddHom ℝ).compLeft κ))
    (hv : IsSmoothVertex ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) (simplexSupport a)
      (a • ContinuousLinearMap.proj p))
    (e : activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
      (simplexSupport a) (a • ContinuousLinearMap.proj p)) {k : κ} (he : e.val = some k) :
    hv.edgeBasis hi e =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) p := by
  classical
  refine ((hv.eq_edgeBasis_iff _ e _).2 fun ⟨j, hj⟩ ↦ ?_).symm
  cases j with
  | none => simp [Subtype.ext_iff, he, simplexNormal_none]
  | some l =>
    have hlp : l ≠ p := fun h ↦ (mem_activeSet_simplex_smul_proj_iff ha).1 hj (h ▸ rfl)
    simp [Subtype.ext_iff, he, simplexNormal_some, hlp.symm, Pi.single_apply]

/-! ### The real normals -/

/-- The combination `∑ o, t_o u_o` of the real normals of the standard simplex is the vector
`(t_(some k) - t_none)_k`. -/
theorem linearCombination_simplexNormal (t : Option κ → ℝ) :
    Fintype.linearCombination ℝ (fun o ↦ (Int.castAddHom ℝ).compLeft κ (simplexNormal κ o)) t =
      fun k ↦ t (some k) - t none := by
  ext k
  simp [Fintype.linearCombination_apply, Fintype.sum_option, Pi.single_apply, sub_eq_neg_add]

/-- The combination `∑ o, t_o u_o` of the real normals of the standard simplex has coordinates
`t_(some k) - t_none`. -/
theorem linearCombination_simplexNormal_apply (t : Option κ → ℝ) (k : κ) :
    Fintype.linearCombination ℝ (fun o ↦ (Int.castAddHom ℝ).compLeft κ (simplexNormal κ o)) t k =
      t (some k) - t none := by
  rw [linearCombination_simplexNormal]

/-- **The real normals of the standard simplex span `ℝ^κ`**, since the coordinate vectors are among
them. This is the hypothesis under which the Delzant quotient carries its reduced moment map. -/
theorem surjective_linearCombination_simplexNormal :
    Function.Surjective (Fintype.linearCombination ℝ
      fun o ↦ (Int.castAddHom ℝ).compLeft κ (simplexNormal κ o)) := fun v ↦
  ⟨fun o ↦ o.elim 0 v, funext fun k ↦ by
    rw [linearCombination_simplexNormal_apply, Option.elim_some, Option.elim_none, sub_zero]⟩

end TauCeti.Toric
