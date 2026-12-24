/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import TauCeti.Geometry.Manifold.DifferentialOperator.Elliptic
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.Conormal
import TauCeti.Geometry.Manifold.RegularValue

/-!
# Characteristic hypersurfaces of a differential operator

Let `P : Γ(V) → Γ(W)` be a differential operator of order at most `m` between the smooth sections
of two vector bundles over a manifold `M`. A covector `ξ ≠ 0` at an interior point is
*characteristic* for `P` when the principal symbol `σ(P)(ξ) : V_x → W_x`
(`TauCeti.sectionPrincipalSymbol`) is not invertible. A hypersurface, given as a `C¹` immersion
`F : S → M` of codimension one, is *characteristic* for `P` when its conormal covectors, the
nonzero covectors that vanish on the tangent image `dF_y(T_y S)`, are characteristic at every
point.

The conormals at a point form a line without its origin, and `σ(P)` is homogeneous, so one
conormal at each point decides (`TauCeti.isCharacteristicHypersurface_iff_of_conormal`). For a
hypersurface in a level `{u = c}` with `du ≠ 0` the condition is that `σ(P)(du)` is not invertible
along it (`TauCeti.isCharacteristicHypersurface_iff_of_level`), which is the usual definition.

As for ellipticity (`TauCeti.IsSectionEllipticAt`), the principal symbol is only defined at
interior points of `M`, and the definition asks nothing at boundary points.

## Main definitions

* `TauCeti.IsCharacteristicHypersurface J P F`: the immersed hypersurface `F` is characteristic
  for `P`.

## Main results

* `TauCeti.sectionPrincipalSymbol_smul_covector_bijective_iff`: nonzero multiples of a covector are
  characteristic together.
* `TauCeti.isCharacteristicHypersurface_iff_of_conormal` and
  `TauCeti.isCharacteristicHypersurface_iff_of_level`: the condition read off one conormal at each
  point, and off a defining function.
* `TauCeti.IsSectionEllipticAt.not_isCharacteristicHypersurface`: elliptic operators have no
  characteristic hypersurfaces.
-/

public section

open Bundle Function Module Set Topology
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

/-- A nonzero multiple of a covector is characteristic exactly when the covector is, since the
principal symbol is homogeneous. -/
theorem sectionPrincipalSymbol_smul_covector_bijective_iff {x : M} (hx : I.IsInteriorPoint x)
    {c : ℝ} (hc : c ≠ 0) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    Bijective (sectionPrincipalSymbol I hx P (c • ξ)) ↔
      Bijective (sectionPrincipalSymbol I hx P ξ) := by
  have h : ⇑(sectionPrincipalSymbol I hx P (c • ξ)) =
      (LinearEquiv.smulOfNeZero ℝ (W x) (c ^ m) (pow_ne_zero m hc)) ∘
        sectionPrincipalSymbol I hx P ξ := by
    funext v
    rw [sectionPrincipalSymbol_smul_covector]
    simp
  rw [h, (LinearEquiv.bijective _).of_comp_iff']

variable (J P) in
/-- A **characteristic hypersurface** of a differential operator `P : Γ(V) → Γ(W)` of order at most
`m`: a `C¹` immersion `F : S → M` of codimension one such that, at every `y` whose image is an
interior point of `M`, the principal symbol `σ(P)(ξ) : V_x → W_x`, `x = F y`, is not bijective for
the conormals `ξ` of `F`, the nonzero covectors that vanish on the tangent image `dF_y(T_y S)`. For
a hypersurface in a level `{u = c}` with `du ≠ 0` this says that `σ(P)(du)` is not invertible at its
points (`TauCeti.isCharacteristicHypersurface_iff_of_level`). -/
structure IsCharacteristicHypersurface (F : S → M) : Prop where
  /-- The map is a `C¹` immersion. -/
  isImmersion : Manifold.IsImmersion J I 1 F
  /-- The immersion has codimension one. -/
  finrank_add_one : finrank ℝ E₁ + 1 = finrank ℝ E
  /-- The conormals are characteristic covectors. -/
  not_bijective (y : S) (hy : I.IsInteriorPoint (F y)) (ξ : TangentSpace I (F y) →L[ℝ] ℝ)
    (hξ : ξ ≠ 0) (hker : (mfderiv J I F y).range ≤ ξ.ker) :
    ¬ Bijective (sectionPrincipalSymbol I hy P ξ)

/-- **One conormal at each point decides.** A codimension-one immersion with a chosen conormal
`ξ y` at each `y` is characteristic for `P` exactly when `σ(P)(ξ y)` is nowhere bijective. -/
theorem isCharacteristicHypersurface_iff_of_conormal (hF : Manifold.IsImmersion J I 1 F)
    (hdim : finrank ℝ E₁ + 1 = finrank ℝ E) {ξ : (y : S) → TangentSpace I (F y) →L[ℝ] ℝ}
    (hξ : ∀ y, ξ y ≠ 0) (hker : ∀ y, (mfderiv J I F y).range ≤ (ξ y).ker) :
    IsCharacteristicHypersurface J P F ↔
      ∀ (y : S) (hy : I.IsInteriorPoint (F y)),
        ¬ Bijective (sectionPrincipalSymbol I hy P (ξ y)) := by
  refine ⟨fun h y hy ↦ h.not_bijective y hy (ξ y) (hξ y) (hker y),
    fun h ↦ ⟨hF, hdim, fun y hy η hη hηF ↦ ?_⟩⟩
  obtain ⟨c, hc, rfl⟩ := hF.exists_smul_eq_of_range_mfderiv_le_ker one_ne_zero hdim (hξ y) hη
    (hker y) hηF
  rw [sectionPrincipalSymbol_smul_covector_bijective_iff hy hc]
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
    rw [ker_mvfderiv, (isRegularPoint_iff_mvfderiv_ne_zero.mpr (hdu y)).range_mfderiv_eq_ker_mfderiv
      (hu y) (hF.mfderiv_injective one_ne_zero y) (by simpa using hdim)]

/-- **Elliptic operators have no characteristic hypersurfaces**, not even near one point: a
hypersurface with a point in the interior of `M` is not characteristic for an operator elliptic at
that point. -/
theorem IsSectionEllipticAt.not_isCharacteristicHypersurface {y : S}
    (hP : IsSectionEllipticAt P (F y)) (hy : I.IsInteriorPoint (F y)) :
    ¬ IsCharacteristicHypersurface J P F := fun h ↦ by
  obtain ⟨ξ, hξ, hker⟩ := h.isImmersion.exists_ne_zero_range_mfderiv_le_ker one_ne_zero
    h.finrank_add_one y
  exact h.not_bijective y hy ξ hξ hker (hP.sectionPrincipalSymbol_bijective hy hξ)

end TauCeti
