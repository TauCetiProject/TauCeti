/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.CenterProjection
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Pointwise
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff

/-!
# The central part of the curvature for a compact structure group

Let `P → B` be a smooth principal `K`-bundle whose structure group `K` is a compact Lie group,
possibly disconnected, with Lie algebra `𝔨 = 𝔷 ⊕ [𝔨, 𝔨]`, and let `p_𝔷` be the projection onto
the centre `𝔷` along the derived algebra (`TauCeti.Lie.centerProjection`). It commutes with the
adjoint action of every element of `K`
(`TauCeti.Lie.centerProjection_adjointContinuousLinearMap`), so it maps tensorial forms of type
`Ad`, the forms `Ω^k(B; ad P)` on the base with values in the adjoint bundle, to tensorial forms
(`TauCeti.PrincipalBundle.adCenterProjection`). Its image consists of the tensorial forms with
central values (`TauCeti.PrincipalBundle.adCenterProjection_eq_self_iff`): these are the forms
`Ω^k(B; 𝔷_P)` on the base with values in the associated bundle `𝔷_P = P ×_Ad 𝔷`. The adjoint
action on `𝔷` factors through the component group `K ⧸ K⁰`
(`TauCeti.Lie.componentGroupCenterRepresentation`), and may be nontrivial: in `O(2)` a reflection
acts on `𝔷 = 𝔰𝔬(2)` by `-1`. So `𝔷_P` is a flat bundle that need not be trivial, and the results
of `TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central`, which concern
`Ad`-invariant maps, do not apply to `p_𝔷`.

Under a bilinear form `κ` on `𝔨` invariant under the adjoint action, the centre is orthogonal to
the derived algebra (`LinearMap.BilinForm.center_le_orthogonal_derivedSeries_one`). So the
invariant pairing `κ(η ∧ ξ)_B` of a tensorial form `η` with a tensorial form `ξ` with central values
only sees the central part of `η`, `κ(p_𝔷 η ∧ ξ)_B = κ(η ∧ ξ)_B`
(`TauCeti.PrincipalBundle.adPairing_adCenterProjection_left`).

This file studies the **central part** `F^𝔷_A = p_𝔷 ∘ F_A` of the curvature of a connection
form `A`, a tensorial two-form with central values.

* **The flat connection of `𝔷_P`.** On tensorial forms with central values the covariant
  exterior derivative `d_A b = db + [A ∧ b]` is the exterior derivative of the total space
  (`TauCeti.PrincipalBundle.coe_adCovariantExtDeriv_adCenterProjection`), since central values
  bracket to zero. So it does not depend on the connection
  (`TauCeti.PrincipalBundle.adCovariantExtDeriv_adCenterProjection_eq`): it is the covariant
  derivative `d^𝔷` of the canonical flat connection of `𝔷_P`. The projection intertwines the
  covariant derivatives, `p_𝔷 (d_A b) = d^𝔷 (p_𝔷 b)`
  (`TauCeti.PrincipalBundle.adCenterProjection_adCovariantExtDeriv`).
* **The central curvature.** As `p_𝔷` kills brackets, the bracket term of `F_A = dA + ½ [A ∧ A]`
  drops out and `F^𝔷_A = d(p_𝔷 ∘ A)` on the total space
  (`TauCeti.PrincipalBundle.coe_adCenterProjection_adCurvature`); in particular
  `d^𝔷 F^𝔷_A = 0` (`TauCeti.PrincipalBundle.mextDerivₗ_coe_adCenterProjection_adCurvature`). The
  one-form `p_𝔷 ∘ A` is not tensorial, since it takes the value `p_𝔷 ξ` on the fundamental vector
  `ξ♯`, so this does not make `F^𝔷_A` exact in `Ω²(B; 𝔷_P)`.
* **Change of connection.** For a tensorial one-form `a`,
  `F^𝔷_(A + a) = F^𝔷_A + d^𝔷 a_𝔷` with `a_𝔷 = p_𝔷 ∘ a`
  (`TauCeti.PrincipalBundle.adCenterProjection_adCurvature_add`), and for two connection forms
  `F^𝔷_A = F^𝔷_A' + d^𝔷 (A - A')_𝔷`
  (`TauCeti.PrincipalBundle.adCenterProjection_adCurvature_eq_add`). These are the identities
  that make the class of `F^𝔷_A` in the twisted de Rham cohomology `H²(B; 𝔷_P)` depend only on
  the bundle; that cohomology and the class are constructed in
  `TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Cohomology`.
* **Gauge transformations.** A gauge transformation `u` transforms the central curvature by
  pullback, `F^𝔷_(Φ_u^* A) = Φ_u^* F^𝔷_A`
  (`TauCeti.PrincipalBundle.adCenterProjection_adCurvature_mpullback_gaugeMap`); pointwise, it acts
  by `Ad(u⁻¹)`, which on central values only depends on the connected component of `u`
  (`TauCeti.PrincipalBundle.adCenterProjection_adCurvature_mpullback_gaugeMap_apply`).

## Main definitions

* `TauCeti.PrincipalBundle.adCenterProjection`: the central part `η ↦ p_𝔷 ∘ η` of tensorial forms.

## Main results

* `TauCeti.PrincipalBundle.adCenterProjection_eq_self_iff`: the central part of `η` is `η`
  exactly when `η` has central values.
* `TauCeti.PrincipalBundle.adCenterProjection_eq_zero_iff`: the central part of `η` vanishes
  exactly when `η` has values in the derived algebra.
* `TauCeti.PrincipalBundle.adPairing_adCenterProjection_left`: `κ(p_𝔷 η ∧ ξ)_B = κ(η ∧ ξ)_B` when
  `ξ` has central values.
* `TauCeti.PrincipalBundle.adPairing_adCenterProjection_left_eq_zero`: `κ(p_𝔷 η ∧ ξ)_B = 0` when
  `ξ` has values in the derived algebra.
* `TauCeti.PrincipalBundle.adCenterProjection_baseFormSMul`: the central part commutes with
  products `(π^* c) ξ` by real forms on the base.
* `TauCeti.PrincipalBundle.coe_adCovariantExtDeriv_adCenterProjection`: `d^𝔷 = d` on central
  tensorial one-forms, for every connection.
* `TauCeti.PrincipalBundle.adCenterProjection_adCovariantExtDeriv`: `p_𝔷 ∘ d_A = d^𝔷 ∘ p_𝔷`.
* `TauCeti.PrincipalBundle.adCenterProjection_adCovariantDeriv`: `p_𝔷 ∘ d_A = d_A ∘ p_𝔷` on
  sections of the adjoint bundle.
* `TauCeti.PrincipalBundle.exists_adCovariantDeriv_eq_of_adCenterProjection_eq_zero`: if `d_A ξ` has
  values in the derived algebra, it is `d_A ζ` for a section `ζ` with values in the derived algebra.
* `TauCeti.PrincipalBundle.coe_adCenterProjection_adCurvature`: `F^𝔷_A = d(p_𝔷 ∘ A)`.
* `TauCeti.PrincipalBundle.adCenterProjection_adCurvature_add`:
  `F^𝔷_(A + a) = F^𝔷_A + d^𝔷 a_𝔷`.
* `TauCeti.PrincipalBundle.adCurvature_add_of_adCenterProjection_eq_self`: `F_(A + a) = F_A + d_A a`
  when `a` has central values.
* `TauCeti.PrincipalBundle.adCenterProjection_adCurvature_eq_self_iff`: `F^𝔷_A = F_A` exactly when
  the curvature brackets to zero with `𝔨`.
* `TauCeti.PrincipalBundle.apply_gaugeCurvature_eq_zero_of_adCurvature_eq_baseFormSMul`: a
  curvature `F_A = (π^* c) ξ`, for a section `ξ` with central values, brackets to zero with `𝔨`.
* `TauCeti.PrincipalBundle.adCenterProjection_adCurvature_mpullback_gaugeMap`:
  `F^𝔷_(Φ_u^* A) = Φ_u^* F^𝔷_A`.

## References

* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces I*, Duke Math. J. 80
  (1995), 737–756, §1 (the central part of the curvature and its constant value on central
  Yang–Mills connections).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (tensorial forms and the covariant exterior derivative).
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*} {P : B → Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [CompactSpace G]
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {k : ℕ}

variable (G P IB IG k) in
/-- The **central part** `η ↦ p_𝔷 ∘ η` of tensorial forms of type `Ad`, for a compact structure
group: the projection of the values onto the centre `𝔷` of the Lie algebra along the derived
algebra (`TauCeti.Lie.centerProjection`). Its image consists of the tensorial forms with central
values, the forms on the base with values in the flat bundle `P ×_Ad 𝔷`. -/
def adCenterProjection : adTensorialForms G P IB IG k →ₗ[ℝ] adTensorialForms G P IB IG k :=
  (SmoothForm.mapCoeff (F := EG) (G := EG) (Lie.centerProjection IG G)).restrict fun _ hη ↦
    mem_adTensorialForms.2
      ((mem_adTensorialForms.1 hη).mapCoeff Lie.centerProjection_adjointContinuousLinearMap)

@[simp]
theorem coe_adCenterProjection (η : adTensorialForms G P IB IG k) :
    (adCenterProjection G P IB IG k η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k) =
      SmoothForm.mapCoeff (F := EG) (G := EG) (Lie.centerProjection IG G) η :=
  (rfl)

/-- The central part of a tensorial form, pointwise: its value at `v` is `p_𝔷` of the value of
the form at `v`. -/
theorem adCenterProjection_val_apply (η : adTensorialForms G P IB IG k)
    (x : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) x) :
    (adCenterProjection G P IB IG k η : SmoothForm (IB.prod IG) _ EG k).val x v =
      Lie.centerProjection IG G ((η : SmoothForm (IB.prod IG) _ EG k).val x v) := by
  rw [coe_adCenterProjection,
    SmoothForm.coe_mapCoeff (F := EG) (G := EG) (Lie.centerProjection IG G)]
  -- `exact` rather than `rw`: the two sides apply `p_𝔷` through the instances of `EG` and of
  -- its synonym `GroupLieAlgebra IG G` respectively, which agree only up to instance unfolding.
  exact RoughForm.mapCoeff_apply (F := EG) (G := EG) (Lie.centerProjection IG G) _ x v

/-- The central part of a tensorial form takes central values. -/
theorem adCenterProjection_val_apply_mem_center (η : adTensorialForms G P IB IG k)
    (x : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) x) :
    ((adCenterProjection G P IB IG k η : SmoothForm (IB.prod IG) _ EG k).val x v :
        GroupLieAlgebra IG G) ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G) := by
  rw [adCenterProjection_val_apply]
  exact Lie.centerProjection_apply_mem_center _

/-- **Tensorial forms with central values.** The central part of a tensorial form `η` is `η`
exactly when all values of `η` are central. -/
theorem adCenterProjection_eq_self_iff {η : adTensorialForms G P IB IG k} :
    adCenterProjection G P IB IG k η = η ↔
      ∀ (x : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) x),
        ((η : SmoothForm (IB.prod IG) _ EG k).val x v : GroupLieAlgebra IG G) ∈
          LieAlgebra.center ℝ (GroupLieAlgebra IG G) := by
  simp only [Subtype.ext_iff, funext_iff, ContinuousAlternatingMap.ext_iff,
    adCenterProjection_val_apply]
  exact forall₂_congr fun x v ↦ Lie.centerProjection_apply_eq_self_iff

/-- **The kernel of the central part.** The central part of a tensorial form `η` vanishes exactly
when all values of `η` lie in the derived algebra. -/
theorem adCenterProjection_eq_zero_iff {η : adTensorialForms G P IB IG k} :
    adCenterProjection G P IB IG k η = 0 ↔
      ∀ (x : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) x),
        ((η : SmoothForm (IB.prod IG) _ EG k).val x v : GroupLieAlgebra IG G) ∈
          LieAlgebra.derivedSeries ℝ (GroupLieAlgebra IG G) 1 := by
  simp only [Subtype.ext_iff, funext_iff, ContinuousAlternatingMap.ext_iff,
    adCenterProjection_val_apply]
  exact forall₂_congr fun x v ↦ Lie.centerProjection_apply_eq_zero_iff

/-- The central part is idempotent. -/
@[simp]
theorem adCenterProjection_adCenterProjection (η : adTensorialForms G P IB IG k) :
    adCenterProjection G P IB IG k (adCenterProjection G P IB IG k η) =
      adCenterProjection G P IB IG k η :=
  adCenterProjection_eq_self_iff.2 (adCenterProjection_val_apply_mem_center η)

variable [PrincipalBundle G P]

/-- The central part of a product `(π^* c) ξ` of a real form `c` on the base with a section `ξ` of
`ad P` is the product of `c` with the central part of `ξ`. -/
theorem adCenterProjection_baseFormSMul {l : ℕ} (c : SmoothForm IB B ℝ l)
    (ξ : adTensorialForms G P IB IG 0) :
    adCenterProjection G P IB IG l (baseFormSMul c ξ) =
      baseFormSMul c (adCenterProjection G P IB IG 0 ξ) :=
  adTensorialForms_ext fun x v ↦ by
    rw [adCenterProjection_val_apply, baseFormSMul_apply, baseFormSMul_apply,
      adCenterProjection_val_apply]
    exact (Lie.centerProjection IG G).map_smul _ _

/-- The central part commutes with the pullback by gauge transformations. -/
theorem adCenterProjection_gaugePullback (u : gaugeGroup G P IB IG)
    (η : adTensorialForms G P IB IG k) :
    adCenterProjection G P IB IG k (gaugePullback u η) =
      gaugePullback u (adCenterProjection G P IB IG k η) :=
  Subtype.ext <| by
    rw [coe_adCenterProjection, coe_gaugePullback, coe_gaugePullback, coe_adCenterProjection]
    exact (SmoothForm.mpullback_mapCoeff (F := EG) (G := EG) (Lie.centerProjection IG G) _ _ _).symm

section Pairing

variable [IB.Boundaryless] [IG.Boundaryless] {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  {hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v}

/-- **An invariant pairing with a central form only sees the central part**: if `ξ` has central
values, then `κ(p_𝔷 η ∧ ξ)_B = κ(η ∧ ξ)_B` for every tensorial form `η`. -/
theorem adPairing_adCenterProjection_left (η : adTensorialForms G P IB IG k) {l : ℕ}
    {ξ : adTensorialForms G P IB IG l} (hξ : adCenterProjection G P IB IG l ξ = ξ) :
    adPairing κ hκ (adCenterProjection G P IB IG k η) ξ = adPairing κ hκ η ξ := by
  -- `κ (p_𝔷 X) (p_𝔷 Y) = κ X (p_𝔷 Y)`, as `p_𝔷 Y` is central.
  have hp (X Y : GroupLieAlgebra IG G) :
      κ (Lie.centerProjection IG G X) (Lie.centerProjection IG G Y) =
        κ X (Lie.centerProjection IG G Y) :=
    Lie.apply_centerProjection_left_of_mem_center hκ X (Lie.centerProjection_apply_mem_center Y)
  refine eq_adPairing_iff.2 ?_
  rw [mpullback_proj_adPairing, ← hξ, coe_adCenterProjection, coe_adCenterProjection]
  -- The type arguments are explicit, as `Lie.centerProjection` is typed on `GroupLieAlgebra IG G`.
  refine (SmoothForm.mapCoeff_wedgeWith_mapCoeff (G₁ := EG) (G₂ := EG) κ
    (Lie.centerProjection IG G) (Lie.centerProjection IG G) _ _).trans (.trans ?_
      (SmoothForm.wedgeWith_mapCoeff_right (G₂ := EG) κ (Lie.centerProjection IG G) _ _).symm)
  refine congrArg (fun μ : EG →L[ℝ] EG →L[ℝ] ℝ ↦ SmoothForm.wedgeWith μ
    (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k)
    (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG l)) ?_
  ext X Y
  exact hp X Y

/-- **The central part of a form is orthogonal to the forms with values in the derived algebra**: if
`p_𝔷 ξ = 0`, then `κ(p_𝔷 η ∧ ξ)_B = 0` for every tensorial form `η` and every invariant `κ`. -/
theorem adPairing_adCenterProjection_left_eq_zero (η : adTensorialForms G P IB IG k) {l : ℕ}
    {ξ : adTensorialForms G P IB IG l} (hξ : adCenterProjection G P IB IG l ξ = 0) :
    adPairing κ hκ (adCenterProjection G P IB IG k η) ξ = 0 := by
  -- `κ(p_𝔷 X, Y) = κ(p_𝔷 X, p_𝔷 Y)`, by the invariance of the flipped form, and `p_𝔷 Y = 0`. The
  -- steps are terms, not `rw [hY, map_zero]`: `p_𝔷` is typed on `GroupLieAlgebra IG G` and `κ` on
  -- its model space `EG`, and rewriting does not see through this identification.
  have hp (X Y : EG) (hY : (Lie.centerProjection IG G Y : EG) = 0) :
      κ (Lie.centerProjection IG G X : EG) Y = 0 :=
    calc κ (Lie.centerProjection IG G X : EG) Y
        = κ (Lie.centerProjection IG G X : EG) (Lie.centerProjection IG G Y : EG) :=
          (Lie.apply_centerProjection_left_of_mem_center (b := κ.flip) (fun g u v ↦ hκ g v u) Y
            (Lie.centerProjection_apply_mem_center X)).symm
      _ = κ (Lie.centerProjection IG G X : EG) 0 := congrArg (κ _) hY
      _ = 0 := map_zero _
  refine (eq_adPairing_iff.2 (SmoothBundleForm.ext fun x v ↦ ?_)).symm
  rw [map_zero, SmoothForm.wedgeWith_apply]
  refine (smul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ ↦ smul_eq_zero_of_right _ ?_)).symm
  rw [adCenterProjection_val_apply]
  exact hp _ _ (Lie.centerProjection_apply_eq_zero_iff.2 (adCenterProjection_eq_zero_iff.1 hξ x _))

end Pairing

section Connection

variable (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

include hβ in
/-- The projection onto the centre kills the bracket `β`. -/
private theorem centerProjection_bracket (a b : EG) : Lie.centerProjection IG G (β a b) = 0 :=
  (congrArg _ (hβ a b)).trans (Lie.centerProjection_lie a b)

variable [IB.Boundaryless] [IG.Boundaryless]
  {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The flat connection of `𝔷_P`.** On a tensorial one-form with central values, the covariant
exterior derivative of any connection form is the exterior derivative on the total space,
`d_A (p_𝔷 ∘ b) = d(p_𝔷 ∘ b)`: central values bracket to zero with `A`. -/
theorem coe_adCovariantExtDeriv_adCenterProjection (hA : IsConnectionForm A)
    (b : adTensorialForms G P IB IG 1) :
    (adCovariantExtDeriv hβ hA (adCenterProjection G P IB IG 1 b) :
        SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2) =
      mextDerivₗ (IB.prod IG) 1
        (SmoothForm.mapCoeff (F := EG) (G := EG) (Lie.centerProjection IG G) b) := by
  rw [coe_adCovariantExtDeriv, coe_adCenterProjection]
  refine gaugeCovariantExtDeriv_eq_mextDerivₗ β A fun x v a ↦ ?_
  rw [← coe_adCenterProjection, adCenterProjection_val_apply]
  exact (hβ _ _).trans (Lie.lie_centerProjection a _)

/-- **The covariant derivative of central forms does not depend on the connection**: it is the
covariant derivative `d^𝔷` of the flat bundle `P ×_Ad 𝔷`. -/
theorem adCovariantExtDeriv_adCenterProjection_eq (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (b : adTensorialForms G P IB IG 1) :
    adCovariantExtDeriv hβ hA (adCenterProjection G P IB IG 1 b) =
      adCovariantExtDeriv hβ hA' (adCenterProjection G P IB IG 1 b) :=
  Subtype.ext <| by
    rw [coe_adCovariantExtDeriv_adCenterProjection, coe_adCovariantExtDeriv_adCenterProjection]

/-- **The central part intertwines the covariant derivatives**: `p_𝔷 (d_A b) = d^𝔷 (p_𝔷 b)` for
a tensorial one-form `b`, since `p_𝔷` kills the bracket term `[A ∧ b]`. -/
theorem adCenterProjection_adCovariantExtDeriv (hA : IsConnectionForm A)
    (b : adTensorialForms G P IB IG 1) :
    adCenterProjection G P IB IG 2 (adCovariantExtDeriv hβ hA b) =
      adCovariantExtDeriv hβ hA (adCenterProjection G P IB IG 1 b) :=
  Subtype.ext <| by
    rw [coe_adCovariantExtDeriv_adCenterProjection, coe_adCenterProjection,
      coe_adCovariantExtDeriv]
    exact mapCoeff_gaugeCovariantExtDeriv_eq_mextDerivₗ (F := EG) β _
      (centerProjection_bracket hβ) A b

omit [IB.Boundaryless] in
/-- **The covariant derivative of a section with central values** is its exterior derivative on the
total space, `d_A (p_𝔷 ξ) = d(p_𝔷 ξ)`, for every connection form `A`: the central values of `p_𝔷 ξ`
bracket to zero with `A`. This is the degree-zero counterpart of
`TauCeti.PrincipalBundle.coe_adCovariantExtDeriv_adCenterProjection`. -/
theorem coe_adCovariantDeriv_adCenterProjection (hA : IsConnectionForm A)
    (ξ : adTensorialForms G P IB IG 0) :
    (adCovariantDeriv hβ hA (adCenterProjection G P IB IG 0 ξ) :
        SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) =
      mextDerivₗ (IB.prod IG) 0
        (adCenterProjection G P IB IG 0 ξ :
          SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0) :=
  Subtype.ext <| by
  rw [coe_adCovariantDeriv, mextDerivₗ_apply]
  refine gaugeCovariantDeriv_val_eq_mextDeriv β A fun x a ↦ ?_
  rw [adCenterProjection_val_apply]
  exact (hβ _ _).trans (Lie.lie_centerProjection a _)

omit [IB.Boundaryless] in
/-- **The central part intertwines the covariant derivatives of sections**:
`p_𝔷 (d_A ξ) = d_A (p_𝔷 ξ)` for a section `ξ` of the adjoint bundle. Both sides are `d(p_𝔷 ξ)`:
`p_𝔷` kills the bracket term `[A, ξ]`, and the central values of `p_𝔷 ξ` bracket to zero with
`A`. -/
theorem adCenterProjection_adCovariantDeriv (hA : IsConnectionForm A)
    (ξ : adTensorialForms G P IB IG 0) :
    adCenterProjection G P IB IG 1 (adCovariantDeriv hβ hA ξ) =
      adCovariantDeriv hβ hA (adCenterProjection G P IB IG 0 ξ) :=
  Subtype.ext <| by
  rw [coe_adCovariantDeriv_adCenterProjection, coe_adCenterProjection, coe_adCovariantDeriv,
    mapCoeff_gaugeCovariantDeriv_eq_mextDerivₗ (F := EG) β _ (centerProjection_bracket hβ),
    ← coe_adCenterProjection]

omit [IB.Boundaryless] in
/-- **Derived primitives.** If the covariant derivative `d_A ξ` of a section of `ad P` has values
in the derived algebra, then it is the covariant derivative of the section `ξ - p_𝔷 ξ`, which has
values in the derived algebra. -/
theorem exists_adCovariantDeriv_eq_of_adCenterProjection_eq_zero
    (hA : IsConnectionForm A) {ξ : adTensorialForms G P IB IG 0}
    (h : adCenterProjection G P IB IG 1 (adCovariantDeriv hβ hA ξ) = 0) :
    ∃ ζ : adTensorialForms G P IB IG 0, adCenterProjection G P IB IG 0 ζ = 0 ∧
      adCovariantDeriv hβ hA ζ = adCovariantDeriv hβ hA ξ :=
  ⟨ξ - adCenterProjection G P IB IG 0 ξ,
    by rw [map_sub, adCenterProjection_adCenterProjection, sub_self],
    by rw [map_sub, ← adCenterProjection_adCovariantDeriv, h, sub_zero]⟩

/-- **The central curvature on the total space.** The central part of the curvature is the
exterior derivative of the central part of the connection form, `F^𝔷_A = d(p_𝔷 ∘ A)`: the
projection kills the bracket term of `F_A = dA + ½ [A ∧ A]`. The one-form `p_𝔷 ∘ A` is not
tensorial, so this does not make `F^𝔷_A` exact as a form on the base. -/
theorem coe_adCenterProjection_adCurvature (hA : IsConnectionForm A) :
    (adCenterProjection G P IB IG 2 (adCurvature hβ hA) :
        SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2) =
      mextDerivₗ (IB.prod IG) 1
        (SmoothForm.mapCoeff (F := EG) (G := EG) (Lie.centerProjection IG G) A) := by
  rw [coe_adCenterProjection, coe_adCurvature]
  exact mapCoeff_gaugeCurvature_eq_mextDerivₗ (F := EG) β _ (centerProjection_bracket hβ) A

/-- **The Bianchi identity for the central curvature**: the exterior derivative of `F^𝔷_A` on the
total space vanishes, `d^𝔷 F^𝔷_A = 0`. -/
theorem mextDerivₗ_coe_adCenterProjection_adCurvature (hA : IsConnectionForm A) :
    mextDerivₗ (IB.prod IG) 2
        (adCenterProjection G P IB IG 2 (adCurvature hβ hA) :
          SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2) = 0 := by
  rw [coe_adCenterProjection_adCurvature]
  exact LinearMap.congr_fun
    (mextDerivₗ_comp_mextDerivₗ (I := IB.prod IG) (M := ManifoldTotalSpace G P) (F := EG) 1) _

/-- **Change of connection for the central curvature**: for a connection form `A` and a
tensorial one-form `a`, `F^𝔷_(A + a) = F^𝔷_A + d^𝔷 a_𝔷` with `a_𝔷 = p_𝔷 ∘ a`: the central
curvatures of two connections differ by the covariant derivative of a central tensorial
one-form. -/
theorem adCenterProjection_adCurvature_add (hA : IsConnectionForm A)
    (a : adTensorialForms G P IB IG 1) :
    adCenterProjection G P IB IG 2
        (adCurvature hβ (hA.add_isAdTensorialForm (mem_adTensorialForms.1 a.property))) =
      adCenterProjection G P IB IG 2 (adCurvature hβ hA) +
        adCovariantExtDeriv hβ hA (adCenterProjection G P IB IG 1 a) :=
  Subtype.ext <| by
    rw [Submodule.coe_add, coe_adCovariantExtDeriv_adCenterProjection,
      coe_adCenterProjection_adCurvature, coe_adCenterProjection_adCurvature, map_add, map_add]

/-- **The curvature is affine in the central directions**: `F_(A + a) = F_A + d_A a` for a tensorial
one-form `a` with central values, since `[a ∧ a] = 0`. -/
theorem adCurvature_add_of_adCenterProjection_eq_self (hA : IsConnectionForm A)
    {a : adTensorialForms G P IB IG 1} (ha : adCenterProjection G P IB IG 1 a = a) :
    adCurvature hβ (hA.add_isAdTensorialForm (mem_adTensorialForms.1 a.property)) =
      adCurvature hβ hA + adCovariantExtDeriv hβ hA a := by
  have h0 : adBracket hβ a a = 0 := adTensorialForms_ext fun x v ↦ by
    have hv (u w : TangentSpace (IB.prod IG) x) : β (a.val.val x ![u]) (a.val.val x ![w]) = 0 :=
      (hβ _ _).trans ((LieModule.mem_maxTrivSubmodule ℝ (GroupLieAlgebra IG G)
        (GroupLieAlgebra IG G) _).1 (adCenterProjection_eq_self_iff.1 ha x ![w]) _)
    obtain ⟨u, w, rfl⟩ : ∃ u w, v = ![u, w] :=
      ⟨v 0, v 1, funext fun i ↦ by fin_cases i <;> rfl⟩
    rw [coe_adBracket, SmoothForm.wedgeWith_apply_one_one, hv, hv, sub_zero]
    rfl
  simpa only [one_smul, h0, smul_zero, add_zero] using adCurvature_add_smul hβ hA a 1

/-- **The central curvatures of two connections** differ by the covariant derivative of the
central part of their difference: `F^𝔷_A = F^𝔷_A' + d^𝔷 (A - A')_𝔷`. -/
theorem adCenterProjection_adCurvature_eq_add (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') :
    adCenterProjection G P IB IG 2 (adCurvature hβ hA) =
      adCenterProjection G P IB IG 2 (adCurvature hβ hA') +
        adCovariantExtDeriv hβ hA'
          (adCenterProjection G P IB IG 1
            ⟨A - A', mem_adTensorialForms.2 (hA.isAdTensorialForm_sub hA')⟩) :=
  Subtype.ext <| by
    rw [Submodule.coe_add, coe_adCovariantExtDeriv_adCenterProjection,
      coe_adCenterProjection_adCurvature, coe_adCenterProjection_adCurvature, ← map_add, ← map_add,
      add_sub_cancel]

/-- **A curvature equal to its central part**: `F^𝔷_A = F_A` if and only if the curvature of `A`
takes central values, `[F_A(v, w), z] = 0` for all `z`. -/
theorem adCenterProjection_adCurvature_eq_self_iff (hA : IsConnectionForm A) :
    adCenterProjection G P IB IG 2 (adCurvature hβ hA) = adCurvature hβ hA ↔
      ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0 := by
  rw [adCenterProjection_eq_self_iff, coe_adCurvature]
  exact forall₂_congr fun _ _ ↦ Lie.mem_center_iff_of_eq_lie hβ

/-- **A curvature `(π^* c) ξ` with `ξ` central has central values.** If the curvature of `A` is
`F_A = (π^* c) ξ` for a real two-form `c` on the base and a section `ξ` of `ad P` with central
values, then `[F_A(v, w), z] = 0` for all `z`. -/
theorem apply_gaugeCurvature_eq_zero_of_adCurvature_eq_baseFormSMul (hA : IsConnectionForm A)
    {c : SmoothForm IB B ℝ 2} {ξ : adTensorialForms G P IB IG 0}
    (hξ : adCenterProjection G P IB IG 0 ξ = ξ) (h : adCurvature hβ hA = baseFormSMul c ξ)
    (x : ManifoldTotalSpace G P) (v : Fin 2 → TangentSpace (IB.prod IG) x) (z : EG) :
    β ((gaugeCurvature β A).val x v) z = 0 :=
  (adCenterProjection_adCurvature_eq_self_iff hβ hA).1
    (by rw [h, adCenterProjection_baseFormSMul, hξ]) x v z

/-- **The central curvature under gauge transformations**: `F^𝔷_(Φ_u^* A) = Φ_u^* F^𝔷_A`. -/
theorem adCenterProjection_adCurvature_mpullback_gaugeMap (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) :
    adCenterProjection G P IB IG 2 (adCurvature hβ (hA.mpullback_gaugeMap u.property)) =
      gaugePullback u (adCenterProjection G P IB IG 2 (adCurvature hβ hA)) := by
  rw [adCurvature_mpullback_gaugeMap, adCenterProjection_gaugePullback]

/-- **The central curvature under gauge transformations, pointwise**: at each point `x` of the
total space, a gauge transformation `u` acts on the central curvature by `Ad(u(x)⁻¹)`, which on
central values only depends on the connected component of `u(x)` in the structure group. -/
theorem adCenterProjection_adCurvature_mpullback_gaugeMap_apply (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) (x : ManifoldTotalSpace G P) (v w : TangentSpace (IB.prod IG) x) :
    (adCenterProjection G P IB IG 2 (adCurvature hβ (hA.mpullback_gaugeMap u.property)) :
        SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2).val x ![v, w] =
      Lie.adjointContinuousLinearMap (I := IG) ((u : ManifoldTotalSpace G P → G) x)⁻¹
        ((adCenterProjection G P IB IG 2 (adCurvature hβ hA) :
          SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2).val x ![v, w]) := by
  simp only [adCenterProjection_val_apply, coe_adCurvature,
    IsConnectionForm.gaugeCurvature_mpullback_gaugeMap_apply hβ hA
      (contMDiff_of_mem_gaugeGroup u.property)]
  exact Lie.centerProjection_adjointContinuousLinearMap _ _

end Connection

end TauCeti.PrincipalBundle
