/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Segment
public import TauCeti.Geometry.Symplectic.Volume
public import TauCeti.LinearAlgebra.Orientation.Basis
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.TwoForm
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# The four-dimensional mixed-wedge lemma

Let `E` be a real vector space containing two planes, spanned by `e₁, f₁` and by `e₂, f₂` and
oriented by these pairs, and let `ω₀` be a two-form that is a product for this splitting: it pairs
the two planes trivially, `ω₀(x, y) = 0` for `x ∈ {e₁, f₁}` and `y ∈ {e₂, f₂}`. If `ω₀` and a
second two-form `β` are both positive on each plane, `ω₀(eᵢ, fᵢ) > 0` and `β(eᵢ, fᵢ) > 0`, then
the four-form `ω₀ ∧ β` is positive on `(e₁, f₁, e₂, f₂)`
(`ContinuousAlternatingMap.pairedWedge_mul_apply_pos_of_cross_eq_zero`). Its value there is
`ω₀(e₁, f₁) β(e₂, f₂) + ω₀(e₂, f₂) β(e₁, f₁)`: the other four terms of the six-term formula
`ContinuousAlternatingMap.pairedWedge_mul_apply_two_two` each contain a value of `ω₀` on a pair
from different planes. No condition is imposed on `β` across the planes.

The square of `ω₀` is positive there as well, with value `2 ω₀(e₁, f₁) ω₀(e₂, f₂)`. If also
`β² > 0` on `(e₁, f₁, e₂, f₂)`, the binomial formula `(a ω₀ + b β)² = a² ω₀² + 2 a b ω₀ ∧ β + b² β²`
shows that every form on the segment from `ω₀` to `β` has positive square there
(`ContinuousAlternatingMap.wedgePow_two_apply_pos_of_mem_segment`). On a four-dimensional space
the volume criterion `ContinuousAlternatingMap.wedgePow_ne_zero_iff` then makes every form on that
segment nondegenerate (`ContinuousAlternatingMap.nondegenerate_of_mem_segment`): the linear
interpolation from `ω₀` to `β` is a path of linear symplectic forms. On a product `V × W` of vector
spaces of any dimension the same holds when `ω₀` is nondegenerate on both factors and the
positivity conditions hold for all pairs of vectors of the factors
(`ContinuousAlternatingMap.nondegenerate_prod_of_mem_segment`).

Positivity of a top-degree form is a property of an orientation rather than of a basis: its values
on two bases differ by their change-of-basis determinant. When `(e₁, f₁, e₂, f₂)` is a basis,
`ω₀ ∧ β` and the squares along the segment are therefore positive on every basis inducing the
product orientation (`ContinuousAlternatingMap.pairedWedge_mul_apply_basis_pos_of_cross_eq_zero`
and `ContinuousAlternatingMap.wedgePow_two_apply_basis_pos_of_mem_segment`), so these conclusions
are unchanged by orientation-preserving linear changes of coordinates. Pulling all
forms back along a linear map commutes with the wedge
(`ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap`), so the statements may equally be
read for the pullbacks along a linear map of the vectors.

This is the pointwise linear algebra of the interpolation step in Gromov's recognition of the
standard symplectic structures on `ℝ⁴` and on `S² × S²`: for an orientation-preserving map `F`
whose differential carries the two coordinate planes to positive symplectic planes of `ω`, so
that also `(F^* ω)² > 0`, the forms `(1 - t) ω₀ + t F^* ω` are symplectic. This nondegeneracy is
the pointwise input to Moser's argument along that path, which further needs the forms to be
cohomologous and the resulting time-dependent vector field to integrate, for instance by
compactness or compact support of the deformation.

## Main results

* `ContinuousAlternatingMap.pairedWedge_mul_apply_of_cross_eq_zero`: the value of `ω₀ ∧ β` on
  `(e₁, f₁, e₂, f₂)` for a product form `ω₀`.
* `ContinuousAlternatingMap.pairedWedge_mul_apply_pos_of_cross_eq_zero`: the mixed-wedge lemma,
  `ω₀ ∧ β > 0`.
* `ContinuousAlternatingMap.apply_add_apply_eq_of_cross_eq_zero`: the Kähler component
  `β(e₁, f₁) + β(e₂, f₂)` of a two-form is the same in every quadruple on which `ω₀` takes the
  standard values `ω₀(e₁, f₁) = ω₀(e₂, f₂) = 1`, in dimension four.
* `ContinuousAlternatingMap.wedgePow_two_apply_of_cross_eq_zero`: the value of `ω₀²`.
* `ContinuousAlternatingMap.wedgePow_two_apply_pos_of_mem_segment`: positivity of the squares
  along the segment from `ω₀` to `β`.
* `ContinuousAlternatingMap.nondegenerate_of_mem_segment`: nondegeneracy of every form on that
  segment, in dimension four.
* `ContinuousAlternatingMap.nondegenerate_prod_of_mem_segment`: the same on a product of two vector
  spaces of any dimension.
* `ContinuousAlternatingMap.pairedWedge_mul_apply_basis_pos_of_cross_eq_zero` and
  `ContinuousAlternatingMap.wedgePow_two_apply_basis_pos_of_mem_segment`: the same positivity on
  every basis of the product orientation.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012, Section 9.4.
-/

public section

open Module

namespace ContinuousAlternatingMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {ω₀ β : E [⋀^Fin 2]→L[ℝ] ℝ} {e₁ f₁ e₂ f₂ : E}

/-- For a two-form `ω₀` pairing the planes spanned by `e₁, f₁` and by `e₂, f₂` trivially, the
four-form `ω₀ ∧ β` takes on `(e₁, f₁, e₂, f₂)` the value
`ω₀(e₁, f₁) β(e₂, f₂) + ω₀(e₂, f₂) β(e₁, f₁)`, for every two-form `β`. -/
theorem pairedWedge_mul_apply_of_cross_eq_zero (h₁ : ω₀ ![e₁, e₂] = 0) (h₂ : ω₀ ![e₁, f₂] = 0)
    (h₃ : ω₀ ![f₁, e₂] = 0) (h₄ : ω₀ ![f₁, f₂] = 0) (β : E [⋀^Fin 2]→L[ℝ] ℝ) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ω₀ β
        ![e₁, f₁, e₂, f₂] =
      ω₀ ![e₁, f₁] * β ![e₂, f₂] + ω₀ ![e₂, f₂] * β ![e₁, f₁] := by
  rw [pairedWedge_mul_apply_two_two, h₁, h₂, h₃, h₄]
  ring

/-- **The Kähler component in a symplectic frame.** On a four-dimensional space, let a two-form
`ω₀` take the standard values on the two quadruples `(e₁, f₁, e₂, f₂)` and `(e₁', f₁', e₂', f₂')`:
`ω₀(e₁, f₁) = ω₀(e₂, f₂) = 1` and `ω₀` vanishes on the four pairs across the two planes, and
likewise for the primed vectors. Then every two-form `β` has the same Kähler component
`β(e₁, f₁) + β(e₂, f₂)` on both quadruples: it is the ratio of `ω₀ ∧ β` to `ω₀² / 2`, two
four-forms whose values on the two quadruples differ by the same determinant. -/
theorem apply_add_apply_eq_of_cross_eq_zero (hE : finrank ℝ E = 4)
    (h₁ : ω₀ ![e₁, e₂] = 0) (h₂ : ω₀ ![e₁, f₂] = 0) (h₃ : ω₀ ![f₁, e₂] = 0)
    (h₄ : ω₀ ![f₁, f₂] = 0) (hω₁ : ω₀ ![e₁, f₁] = 1) (hω₂ : ω₀ ![e₂, f₂] = 1)
    {e₁' f₁' e₂' f₂' : E} (h₁' : ω₀ ![e₁', e₂'] = 0) (h₂' : ω₀ ![e₁', f₂'] = 0)
    (h₃' : ω₀ ![f₁', e₂'] = 0) (h₄' : ω₀ ![f₁', f₂'] = 0) (hω₁' : ω₀ ![e₁', f₁'] = 1)
    (hω₂' : ω₀ ![e₂', f₂'] = 1) (β : E [⋀^Fin 2]→L[ℝ] ℝ) :
    β ![e₁', f₁'] + β ![e₂', f₂'] = β ![e₁, f₁] + β ![e₂, f₂] := by
  have : Module.Finite ℝ E := Module.finite_of_finrank_eq_succ hE
  let b := finBasisOfFinrankEq ℝ E hE
  -- The values of `ω₀ ∧ β` and `ω₀ ∧ ω₀` on both quadruples, as multiples of their values on `b`.
  have hβ := pairedWedge_mul_apply_of_cross_eq_zero h₁ h₂ h₃ h₄ β
  have hβ' := pairedWedge_mul_apply_of_cross_eq_zero h₁' h₂' h₃' h₄' β
  have hω := pairedWedge_mul_apply_of_cross_eq_zero h₁ h₂ h₃ h₄ ω₀
  have hω' := pairedWedge_mul_apply_of_cross_eq_zero h₁' h₂' h₃' h₄' ω₀
  rw [apply_eq_det_mul _ b] at hβ hβ' hω hω'
  rw [hω₁, hω₂] at hβ hω
  rw [hω₁', hω₂'] at hβ' hω'
  -- The squares are both `2`, so the two quadruples have the same determinant on `b`.
  have hne : pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      ω₀ ω₀ b ≠ 0 := fun h ↦ by norm_num [h] at hω
  have hdet : b.det ![e₁', f₁', e₂', f₂'] = b.det ![e₁, f₁, e₂, f₂] :=
    mul_right_cancel₀ hne (by linarith)
  rw [hdet] at hβ'
  linarith

/-- **The mixed-wedge lemma.** Let `ω₀` pair the planes spanned by `e₁, f₁` and by `e₂, f₂`
trivially and be positive on both, `ω₀(eᵢ, fᵢ) > 0`. If a two-form `β` is positive on both planes
as well, then `ω₀ ∧ β` is positive on `(e₁, f₁, e₂, f₂)`. -/
theorem pairedWedge_mul_apply_pos_of_cross_eq_zero (h₁ : ω₀ ![e₁, e₂] = 0)
    (h₂ : ω₀ ![e₁, f₂] = 0) (h₃ : ω₀ ![f₁, e₂] = 0) (h₄ : ω₀ ![f₁, f₂] = 0)
    (hω₁ : 0 < ω₀ ![e₁, f₁]) (hω₂ : 0 < ω₀ ![e₂, f₂]) (hβ₁ : 0 < β ![e₁, f₁])
    (hβ₂ : 0 < β ![e₂, f₂]) :
    0 < pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ω₀ β
      ![e₁, f₁, e₂, f₂] := by
  rw [pairedWedge_mul_apply_of_cross_eq_zero h₁ h₂ h₃ h₄]
  positivity

/-- For a two-form `ω₀` pairing the planes spanned by `e₁, f₁` and by `e₂, f₂` trivially, the
square `ω₀²` takes on `(e₁, f₁, e₂, f₂)` the value `2 ω₀(e₁, f₁) ω₀(e₂, f₂)`. -/
theorem wedgePow_two_apply_of_cross_eq_zero (h₁ : ω₀ ![e₁, e₂] = 0) (h₂ : ω₀ ![e₁, f₂] = 0)
    (h₃ : ω₀ ![f₁, e₂] = 0) (h₄ : ω₀ ![f₁, f₂] = 0) :
    wedgePow ω₀ 2 ![e₁, f₁, e₂, f₂] = 2 * (ω₀ ![e₁, f₁] * ω₀ ![e₂, f₂]) := by
  rw [wedgePow_two_eq, pairedWedge_mul_apply_of_cross_eq_zero h₁ h₂ h₃ h₄]
  ring

/-- Let `ω₀` pair the planes spanned by `e₁, f₁` and by `e₂, f₂` trivially, and let `ω₀` and `β`
both be positive on both planes. If `β²` is positive on `(e₁, f₁, e₂, f₂)`, then so is the square
of every two-form on the segment from `ω₀` to `β`. -/
theorem wedgePow_two_apply_pos_of_mem_segment (h₁ : ω₀ ![e₁, e₂] = 0) (h₂ : ω₀ ![e₁, f₂] = 0)
    (h₃ : ω₀ ![f₁, e₂] = 0) (h₄ : ω₀ ![f₁, f₂] = 0) (hω₁ : 0 < ω₀ ![e₁, f₁])
    (hω₂ : 0 < ω₀ ![e₂, f₂]) (hβ₁ : 0 < β ![e₁, f₁]) (hβ₂ : 0 < β ![e₂, f₂])
    (hβ : 0 < wedgePow β 2 ![e₁, f₁, e₂, f₂]) {γ : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hγ : γ ∈ segment ℝ ω₀ β) :
    0 < wedgePow γ 2 ![e₁, f₁, e₂, f₂] := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hγ
  have hmix := pairedWedge_mul_apply_pos_of_cross_eq_zero h₁ h₂ h₃ h₄ hω₁ hω₂ hβ₁ hβ₂
  have hω : 0 < wedgePow ω₀ 2 ![e₁, f₁, e₂, f₂] := by
    rw [wedgePow_two_apply_of_cross_eq_zero h₁ h₂ h₃ h₄]
    positivity
  rw [wedgePow_two_add, wedgePow_smul, wedgePow_smul, pairedWedge_smul_left,
    pairedWedge_smul_right]
  simp only [add_apply, smul_apply, smul_eq_mul]
  -- All three terms are nonnegative, and the first or the last is positive since `a + b = 1`.
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    nlinarith
  · nlinarith [mul_pos (mul_pos ha' ha') hω, mul_nonneg (mul_nonneg ha hb) hmix.le,
      mul_nonneg (mul_nonneg hb hb) hβ.le]

/-- On a four-dimensional space, let `ω₀` pair the planes spanned by `e₁, f₁` and by `e₂, f₂`
trivially, and let `ω₀` and `β` both be positive on both planes. If `β²` is positive on
`(e₁, f₁, e₂, f₂)`, then every two-form `γ` on the segment from `ω₀` to `β` is nondegenerate: the
only vector `v` with `γ(v, w) = 0` for every `w` is zero. -/
theorem nondegenerate_of_mem_segment (hE : finrank ℝ E = 4)
    (h₁ : ω₀ ![e₁, e₂] = 0) (h₂ : ω₀ ![e₁, f₂] = 0) (h₃ : ω₀ ![f₁, e₂] = 0)
    (h₄ : ω₀ ![f₁, f₂] = 0) (hω₁ : 0 < ω₀ ![e₁, f₁]) (hω₂ : 0 < ω₀ ![e₂, f₂])
    (hβ₁ : 0 < β ![e₁, f₁]) (hβ₂ : 0 < β ![e₂, f₂]) (hβ : 0 < wedgePow β 2 ![e₁, f₁, e₂, f₂])
    {γ : E [⋀^Fin 2]→L[ℝ] ℝ} (hγ : γ ∈ segment ℝ ω₀ β) (v : E) (hv : ∀ w, γ ![v, w] = 0) :
    v = 0 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  refine (wedgePow_ne_zero_iff (n := 2) hE γ).1 (fun h ↦ ?_) v hv
  have hpos := wedgePow_two_apply_pos_of_mem_segment h₁ h₂ h₃ h₄ hω₁ hω₂ hβ₁ hβ₂ hβ hγ
  rw [h] at hpos
  exact lt_irrefl _ hpos

/-- **The mixed-wedge segment on a product of any dimension.** Let `ω₀` be a two-form on `V × W`
which pairs the two factors trivially and is nondegenerate on each. Let `β` be a two-form which is
positive on two vectors of the same factor whenever `ω₀` is, and whose square is positive on
`(v, v', w, w')` whenever `ω₀(v, v') > 0` and `ω₀(w, w') > 0`, for `v, v' ∈ V` and `w, w' ∈ W`. Then
every two-form `γ` on the segment from `ω₀` to `β` is nondegenerate. -/
theorem nondegenerate_prod_of_mem_segment {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {ω₀ β γ : (V × W) [⋀^Fin 2]→L[ℝ] ℝ} (h₀ : ∀ v w, ω₀ ![(v, 0), (0, w)] = 0)
    (hω₁ : ∀ v, (∀ v', ω₀ ![(v, 0), (v', 0)] = 0) → v = 0)
    (hω₂ : ∀ w, (∀ w', ω₀ ![(0, w), (0, w')] = 0) → w = 0)
    (hβ₁ : ∀ v v', 0 < ω₀ ![(v, 0), (v', 0)] → 0 < β ![(v, 0), (v', 0)])
    (hβ₂ : ∀ w w', 0 < ω₀ ![(0, w), (0, w')] → 0 < β ![(0, w), (0, w')])
    (hβ : ∀ v v' w w', 0 < ω₀ ![(v, 0), (v', 0)] → 0 < ω₀ ![(0, w), (0, w')] →
      0 < wedgePow β 2 ![(v, 0), (v', 0), (0, w), (0, w')])
    (hγ : γ ∈ segment ℝ ω₀ β) (u : V × W) (hu : ∀ z, γ ![u, z] = 0) : u = 0 := by
  have hpos {m : Fin 2 → V × W} (h : 0 < ω₀ m) (h' : 0 < β m) : 0 < γ m := by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hγ
    simpa using convex_Ioi (0 : ℝ) h h' ha hb hab
  have hv {v : V} (hv : v ≠ 0) : ∃ v', 0 < ω₀ ![(v, 0), (v', 0)] := by
    by_contra! h
    exact hv <| hω₁ v fun v' ↦ (h v').antisymm <| neg_nonpos.1 <| by
      rw [← apply_vecCons_neg_right]
      simpa only [Prod.neg_mk, neg_zero] using h (-v')
  have hw {w : W} (hw : w ≠ 0) : ∃ w', 0 < ω₀ ![(0, w), (0, w')] := by
    by_contra! h
    exact hw <| hω₂ w fun w' ↦ (h w').antisymm <| neg_nonpos.1 <| by
      rw [← apply_vecCons_neg_right]
      simpa only [Prod.neg_mk, neg_zero] using h (-w')
  obtain ⟨v, w⟩ := u
  -- `(v, 0)` and `-(0, w)` pair equally with every vector under `γ`.
  have hz (z : V × W) : γ ![(v, 0), z] = -γ ![(0, w), z] := by
    rw [eq_neg_iff_add_eq_zero, ← vecCons_add, Prod.mk_add_mk, add_zero, zero_add, hu]
  rcases eq_or_ne v 0 with rfl | hv0 <;> rcases eq_or_ne w 0 with rfl | hw0
  · rfl
  · obtain ⟨w', hw'⟩ := hw hw0
    exact absurd (hu _) (hpos hw' (hβ₂ _ _ hw')).ne'
  · obtain ⟨v', hv'⟩ := hv hv0
    exact absurd (hu _) (hpos hv' (hβ₁ _ _ hv')).ne'
  obtain ⟨v', hv'⟩ := hv hv0
  obtain ⟨w', hw'⟩ := hw hw0
  -- `γ²` is positive on `((v, 0), (v', 0), (0, w), (0, w'))`, where the Pfaffian formula gives `0`.
  have h2 := wedgePow_two_apply_pos_of_mem_segment (h₀ _ _) (h₀ _ _) (h₀ _ _) (h₀ _ _) hv' hw'
    (hβ₁ _ _ hv') (hβ₂ _ _ hw') (hβ _ _ _ _ hv' hw') hγ
  have h0 : γ ![(0, w), (0, w)] = 0 := γ.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  rw [wedgePow_two_apply, hz, hz, hz, h0, apply_vecCons_swap γ (0, w) (v', 0)] at h2
  linarith

/-- **The mixed-wedge lemma, for an orientation.** Let `(e₁, f₁, e₂, f₂)` be a basis `b₀`, let
`ω₀` pair the planes spanned by `e₁, f₁` and by `e₂, f₂` trivially, and let `ω₀` and `β` both be
positive on both planes. Then `ω₀ ∧ β` is positive on every basis with the orientation of `b₀`. -/
theorem pairedWedge_mul_apply_basis_pos_of_cross_eq_zero {b₀ : Basis (Fin 4) ℝ E}
    (hb₀ : ⇑b₀ = ![e₁, f₁, e₂, f₂]) (h₁ : ω₀ ![e₁, e₂] = 0) (h₂ : ω₀ ![e₁, f₂] = 0)
    (h₃ : ω₀ ![f₁, e₂] = 0) (h₄ : ω₀ ![f₁, f₂] = 0) (hω₁ : 0 < ω₀ ![e₁, f₁])
    (hω₂ : 0 < ω₀ ![e₂, f₂]) (hβ₁ : 0 < β ![e₁, f₁]) (hβ₂ : 0 < β ![e₂, f₂])
    {b : Basis (Fin 4) ℝ E} (hb : b.orientation = b₀.orientation) :
    0 < pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ω₀ β
      b := by
  refine (toAlternatingMap _).apply_pos_of_orientation_eq hb ?_
  rw [coe_toAlternatingMap, hb₀]
  exact pairedWedge_mul_apply_pos_of_cross_eq_zero h₁ h₂ h₃ h₄ hω₁ hω₂ hβ₁ hβ₂

/-- Let `(e₁, f₁, e₂, f₂)` be a basis `b₀`, let `ω₀` pair the planes spanned by `e₁, f₁` and by
`e₂, f₂` trivially, and let `ω₀` and `β` both be positive on both planes. If `β²` is positive on
`b₀`, then the square of every two-form on the segment from `ω₀` to `β` is positive on every basis
with the orientation of `b₀`. -/
theorem wedgePow_two_apply_basis_pos_of_mem_segment {b₀ : Basis (Fin 4) ℝ E}
    (hb₀ : ⇑b₀ = ![e₁, f₁, e₂, f₂]) (h₁ : ω₀ ![e₁, e₂] = 0) (h₂ : ω₀ ![e₁, f₂] = 0)
    (h₃ : ω₀ ![f₁, e₂] = 0) (h₄ : ω₀ ![f₁, f₂] = 0) (hω₁ : 0 < ω₀ ![e₁, f₁])
    (hω₂ : 0 < ω₀ ![e₂, f₂]) (hβ₁ : 0 < β ![e₁, f₁]) (hβ₂ : 0 < β ![e₂, f₂])
    (hβ : 0 < wedgePow β 2 b₀) {γ : E [⋀^Fin 2]→L[ℝ] ℝ} (hγ : γ ∈ segment ℝ ω₀ β)
    {b : Basis (Fin 4) ℝ E} (hb : b.orientation = b₀.orientation) :
    0 < wedgePow γ 2 b := by
  refine (toAlternatingMap (wedgePow γ 2)).apply_pos_of_orientation_eq hb ?_
  rw [coe_toAlternatingMap, hb₀]
  rw [hb₀] at hβ
  exact wedgePow_two_apply_pos_of_mem_segment h₁ h₂ h₃ h₄ hω₁ hω₂ hβ₁ hβ₂ hβ hγ

end ContinuousAlternatingMap
