/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import TauCeti.Geometry.Manifold.DifferentialOperator.Elliptic
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Conormal.Basic
import TauCeti.Algebra.Module.LinearMap.UnitSMul
import TauCeti.Geometry.Manifold.RegularValue

/-!
# Characteristic hypersurfaces of a differential operator

Let `P : Γ(V) → Γ(W)` be a differential operator of order at most `m` between the smooth sections
of two vector bundles over a manifold `M`. A covector `ξ ≠ 0` at an interior point is
*characteristic* for `P` when the principal symbol `σ(P)(ξ) : V_x → W_x`
(`TauCeti.sectionPrincipalSymbol`) is not invertible. A hypersurface, given as a `C¹` immersion
`F : S → M` of codimension one, is *characteristic* for `P` when its conormal covectors, the
nonzero covectors that vanish on the tangent image `dF_y(T_y S)`, are characteristic at every
point. These are the nonzero elements of `TauCeti.CotangentBundle.conormalSpace`.

The conormals at a point form a line without its origin, and `σ(P)` is homogeneous, so one
conormal at each point decides (`TauCeti.isCharacteristicHypersurface_iff_of_conormal`). For a
hypersurface in a level `{u = c}` with `du ≠ 0` the condition is that `σ(P)(du)` is not invertible
along it (`TauCeti.isCharacteristicHypersurface_iff_of_level`), which is the usual definition.

The condition depends on `P` only through its principal symbol, so it does not change when a term
of lower order is added to `P`, or when `P` is multiplied by a nonzero constant.

As for ellipticity (`TauCeti.IsSectionEllipticAt`), the principal symbol is only defined at
interior points of `M`, and the definition asks nothing at boundary points.

## Main definitions

* `TauCeti.IsCharacteristicHypersurface J P F`: the immersed hypersurface `F` is characteristic
  for `P`.

## Main results

* `TauCeti.isCharacteristicHypersurface_iff_of_conormal` and
  `TauCeti.isCharacteristicHypersurface_iff_of_level`: the condition read off one conormal at each
  point, and off a defining function.
* `TauCeti.isCharacteristicHypersurface_add_iff`, `TauCeti.isCharacteristicHypersurface_smul_iff`
  and `TauCeti.isCharacteristicHypersurface_neg_iff`: terms of lower order, nonzero constant
  multiples and the negative of an operator.
* `TauCeti.IsSectionEllipticAt.not_isCharacteristicHypersurface`: a hypersurface through an
  interior point of `M` at which the operator is elliptic is not characteristic.
-/

public section

open Bundle Function Module Set TauCeti.CotangentBundle Topology
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {J : ModelWithCorners ℝ E₁ H₁}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H₁ S] {F : S → M}

/-! ### Characteristic hypersurfaces -/

variable [IsManifold I ∞ M] [T2Space M]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  {V : M → Type*} [TopologicalSpace (TotalSpace F₀ V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F₀ V] [VectorBundle ℝ F₀ V] [ContMDiffVectorBundle ∞ F₀ V I]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {W : M → Type*} [TopologicalSpace (TotalSpace F₁ W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F₁ W] [VectorBundle ℝ F₁ W]
  {m : ℕ} {P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F₀, V⟯ Cₛ^∞⟮I; F₁, W⟯ m}

variable (J P) in
/-- A **characteristic hypersurface** of a differential operator `P : Γ(V) → Γ(W)` of order at most
`m`: a `C¹` immersion `F : S → M` of codimension one such that, at every `y` whose image is an
interior point of `M`, the principal symbol `σ(P)(ξ) : V_x → W_x`, `x = F y`, is not bijective for
the conormals `ξ` of `F`, the nonzero covectors that vanish on the tangent image `dF_y(T_y S)`. For
a hypersurface in a level `{u = c}` with `du ≠ 0` this says that `σ(P)(du)` is not invertible at its
points (`TauCeti.isCharacteristicHypersurface_iff_of_level`). -/
@[mk_iff]
structure IsCharacteristicHypersurface (F : S → M) : Prop where
  /-- The map is a `C¹` immersion. -/
  isImmersion : Manifold.IsImmersion J I 1 F
  /-- The immersion has codimension one. -/
  finrank_add_one : finrank ℝ E₁ + 1 = finrank ℝ E
  /-- The conormals are characteristic covectors. -/
  not_sectionPrincipalSymbol_bijective (y : S) (hy : I.IsInteriorPoint (F y))
    (ξ : TangentSpace I (F y) →L[ℝ] ℝ) (hξ : ξ ≠ 0) (hmem : ξ ∈ conormalSpace J I F y) :
    ¬ Bijective (sectionPrincipalSymbol I hy P ξ)

/-- **One conormal at each point decides.** A codimension-one immersion with a chosen conormal
`ξ y` at each `y` is characteristic for `P` exactly when `σ(P)(ξ y)` is nowhere bijective. -/
theorem isCharacteristicHypersurface_iff_of_conormal (hF : Manifold.IsImmersion J I 1 F)
    (hdim : finrank ℝ E₁ + 1 = finrank ℝ E) {ξ : (y : S) → TangentSpace I (F y) →L[ℝ] ℝ}
    (hξ : ∀ y, ξ y ≠ 0) (hmem : ∀ y, ξ y ∈ conormalSpace J I F y) :
    IsCharacteristicHypersurface J P F ↔
      ∀ (y : S) (hy : I.IsInteriorPoint (F y)),
        ¬ Bijective (sectionPrincipalSymbol I hy P (ξ y)) := by
  refine ⟨fun h y hy ↦ h.not_sectionPrincipalSymbol_bijective y hy (ξ y) (hξ y) (hmem y),
    fun h ↦ ⟨hF, hdim, fun y hy η hη hηF ↦ ?_⟩⟩
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one
    (finrank_conormalSpace_eq_one (hF.mfderiv_injective one_ne_zero y) hdim)
    (x := ⟨ξ y, hmem y⟩) (Subtype.coe_ne_coe.1 (hξ y)) ⟨η, hηF⟩
  obtain rfl : c • ξ y = η := congrArg Subtype.val hc
  rw [sectionPrincipalSymbol_smul_covector_bijective_iff hy P (left_ne_zero_of_smul hη)]
  exact h y hy

/-- **Characteristic levels.** Let `u` be locally constant along a codimension-one immersion `F`,
with `du ≠ 0` at the points of `F`. Then `F` is characteristic for `P` exactly when `σ(P)(du)` is
nowhere bijective along `F`. -/
theorem isCharacteristicHypersurface_iff_of_level (hF : Manifold.IsImmersion J I 1 F)
    (hdim : finrank ℝ E₁ + 1 = finrank ℝ E) {u : M → ℝ}
    (hu : ∀ y, ∀ᶠ z in 𝓝 y, u (F z) = u (F y)) (hdu : ∀ y, mvfderiv I u (F y) ≠ 0) :
    IsCharacteristicHypersurface J P F ↔
      ∀ (y : S) (hy : I.IsInteriorPoint (F y)),
        ¬ Bijective (sectionPrincipalSymbol I hy P (mvfderiv I u (F y))) :=
  isCharacteristicHypersurface_iff_of_conormal hF hdim hdu fun y ↦ by
    rw [mem_conormalSpace_iff_range_le_ker, ker_mvfderiv,
      (isRegularPoint_iff_mvfderiv_ne_zero.mpr (hdu y)).range_mfderiv_eq_ker_mfderiv (hu y)
      (hF.mfderiv_injective one_ne_zero y) (by simpa using hdim)]

/-! ### Operations on the operator -/

/-- **Perturbations of lower order.** Adding an operator of order at most `m` to an operator of
order at most `m + 1` does not change its characteristic hypersurfaces, since it does not change
its principal symbol. -/
theorem isCharacteristicHypersurface_add_iff
    {P Q : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F₀, V⟯ Cₛ^∞⟮I; F₁, W⟯ (m + 1)}
    (hQ : (Q : Cₛ^∞⟮I; F₀, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F₁, W⟯) ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F₀, V⟯ Cₛ^∞⟮I; F₁, W⟯ m) :
    IsCharacteristicHypersurface J (P + Q) F ↔ IsCharacteristicHypersurface J P F := by
  simp only [isCharacteristicHypersurface_iff, sectionPrincipalSymbol_add,
    sectionPrincipalSymbol_eq_zero_of_mem_differentialOperators _ Q hQ, add_zero]

/-- Multiplying an operator by a nonzero constant does not change its characteristic
hypersurfaces. -/
theorem isCharacteristicHypersurface_smul_iff {c : ℝ} (hc : c ≠ 0) :
    IsCharacteristicHypersurface J (c • P) F ↔ IsCharacteristicHypersurface J P F := by
  simp only [isCharacteristicHypersurface_iff, sectionPrincipalSymbol_smul,
    LinearMap.bijective_smul_iff hc.isUnit]

/-- An operator and its negative have the same characteristic hypersurfaces. -/
@[simp]
theorem isCharacteristicHypersurface_neg_iff :
    IsCharacteristicHypersurface J (-P) F ↔ IsCharacteristicHypersurface J P F := by
  rw [← neg_one_smul ℝ P, isCharacteristicHypersurface_smul_iff (neg_ne_zero.2 one_ne_zero)]

/-! ### Elliptic operators -/

/-- **A hypersurface through an interior point of `M` at which the operator is elliptic is not
characteristic.** At boundary points of `M` nothing is asked, so a hypersurface contained in the
boundary is characteristic for every operator, elliptic or not. -/
theorem IsSectionEllipticAt.not_isCharacteristicHypersurface {y : S}
    (hP : IsSectionEllipticAt P (F y)) (hy : I.IsInteriorPoint (F y)) :
    ¬ IsCharacteristicHypersurface J P F := fun h ↦ by
  obtain ⟨ξ, hmem, hξ⟩ := Submodule.exists_mem_ne_zero_of_ne_bot <| Submodule.one_le_finrank_iff.1
    (finrank_conormalSpace_eq_one (h.isImmersion.mfderiv_injective one_ne_zero y)
      h.finrank_add_one).ge
  exact h.not_sectionPrincipalSymbol_bijective y hy ξ hξ hmem
    (hP.sectionPrincipalSymbol_bijective hy hξ)

end TauCeti
