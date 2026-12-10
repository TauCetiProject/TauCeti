/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central

import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic

/-!
# The central curvature level of a principal bundle over a closed surface

Let `P → Σ` be a smooth principal `G`-bundle and let `L : 𝔤 → ℝ` be a real linear functional
invariant under the adjoint action, `L ∘ Ad(g) = L`. For a compact connected group these are the
functionals on its centre `𝔷`, read through the `Ad`-invariant projection `𝔤 → 𝔷` along
`[𝔤, 𝔤]`. The central curvature form `c_L(A) = ⟨L, F_A⟩` of a connection form `A`
(`TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing`) is a closed two-form on the base,
gauge invariant, and changes by the exact form `d ⟨L, a⟩` when `A` changes to `A + a`. This file
describes the two-forms that occur as central curvatures when the base is a closed surface, and
their harmonic representative.

**The central degree.** On a closed oriented surface the integral `∫_Σ c_L(A)` does not depend on
the connection (`TauCeti.PrincipalBundle.IsConnectionForm.integralTopForm_curvaturePairing_eq`),
and no metric enters its definition.

**The affine space of central curvatures.** Suppose that some `ξ ∈ 𝔤` fixed by the adjoint
action has `L ξ = 1`. For a compact connected group and `L ≠ 0` such a `ξ` exists in the centre,
which the adjoint action fixes and on which `L` does not vanish identically. Then
the one-form `π^* β ⊗ ξ` is tensorial for every one-form `β` on the base, and adding it to `A`
adds `dβ` to the central curvature. So the central curvatures of the connections on `P` are
exactly the forms `c_L(A) + η` with `η` exact
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_curvaturePairing_eq_add_iff`): the central
tangent of the curvature map is the space of exact two-forms. On a closed connected oriented
surface the exact two-forms are those of integral zero
(`TauCeti.mem_exactForms_iff_integralTopForm_eq_zero`), so a two-form is the central curvature of
some connection exactly when its integral is the central degree of `P`
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_curvaturePairing_eq_iff`).

**The harmonic central level.** Fix a Riemannian metric on the closed oriented surface. The
harmonic projection of `c_L(A)` (`TauCeti.harmonicProjectionTop`) is the same for every connection
form (`TauCeti.PrincipalBundle.IsConnectionForm.harmonicProjectionTop_curvaturePairing_eq`). In
particular it is preserved by the whole gauge group, connected or not, since `Φ_u^* A` is again a
connection form. On a connected surface this harmonic form is the constant multiple
`X_L vol_Σ`, with `X_L = ∫_Σ c_L(A) / area(Σ)` (`TauCeti.coe_harmonicProjectionTop_eq_smul`). A
connection whose central curvature is harmonic (this is the case for Yang–Mills connections) has
central curvature exactly this constant form
(`TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing_mem_harmonicForms_iff`). For a compact
connected group, letting `L` run over the functionals on `𝔷` recovers the constant central
curvature `X_P ⊗ vol_Σ`, `X_P ∈ 𝔷` being fixed by the topology of `P`.

## Main results

All in the namespace `TauCeti.PrincipalBundle.IsConnectionForm`.

* `integralTopForm_curvaturePairing_eq`: the central degree `∫_Σ c_L(A)` does not depend on `A`.
* `exists_curvaturePairing_eq_add_iff`: the central curvatures form the affine space
  `c_L(A) + d Ω¹(Σ)`.
* `exists_curvaturePairing_eq_iff`: on a closed connected surface, a two-form is a central
  curvature exactly when its integral is the central degree.
* `harmonicProjectionTop_curvaturePairing_eq`: the harmonic projection of `c_L(A)` does not depend
  on `A`.
* `curvaturePairing_mem_harmonicForms_iff`: a central curvature is harmonic exactly when it is
  `(∫_Σ c_L(A₀) / area(Σ)) vol_Σ`, for any connection form `A₀`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (the central constant curvature of
  Yang–Mills connections over a surface).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2 (the central curvature
  `X_P ⊗ vol_Σ` fixed by the topology of the bundle).
-/

public section

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [IG.Boundaryless]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {L : EG →L[ℝ] ℝ} {hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆}
  {hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X}

namespace IsConnectionForm

section General

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-! ### The central degree -/

/-- **The central degree does not depend on the connection.** On a compact oriented boundaryless
surface, the integrals of the central curvature forms of any two connection forms agree:
`∫_Σ c_L(A) = ∫_Σ c_L(A')`, since the two forms differ by an exact form. -/
theorem integralTopForm_curvaturePairing_eq [FiniteDimensional ℝ EB] [T2Space B] [CompactSpace B]
    (o : Manifold.Orientation IB B (Fin 2)) (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') :
    integralTopForm o (hA.curvaturePairing hβ hL).val =
      integralTopForm o (hA'.curvaturePairing hβ hL).val := by
  rw [← sub_eq_zero, ← SmoothForm.integralTopFormₗ_apply, ← SmoothForm.integralTopFormₗ_apply,
    ← map_sub, SmoothForm.integralTopFormₗ_apply]
  refine integralTopForm_eq_zero_of_mem_exactForms o ?_
  rw [curvaturePairing_eq_add_mextDerivₗ hA hA', add_sub_cancel_left, exactForms_succ]
  exact LinearMap.mem_range_self _ _

/-! ### The affine space of central curvatures -/

omit [FiniteDimensional ℝ EG] in
/-- The tensorial one-form `π^* β ⊗ ξ` of a one-form `β` on the base and an element `ξ` fixed by
the adjoint action, with descended pairing `⟨L, π^* β ⊗ ξ⟩ = L(ξ) β`. -/
private theorem exists_descendedPairing_eq {ξ : EG}
    (hξ : ∀ g : G, Lie.adjointContinuousLinearMap (I := IG) g ξ = ξ) (hLξ : L ξ = 1)
    (b : SmoothForm IB B ℝ 1) :
    ∃ (a : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (ha : IsAdTensorialForm a),
      descendedPairing hL ⟨a, mem_adTensorialForms.2 ha⟩ = b := by
  let c := SmoothForm.mapCoeff (ContinuousLinearMap.toSpanSingleton ℝ ξ) b
  -- The values `b(v) ξ` of `c` are fixed by the adjoint action.
  have hc : ∀ (g : G) (x : B) (v : Fin 1 → TangentSpace IB x),
      Lie.adjointContinuousLinearMap (I := IG) g (c.val x v) = c.val x v := fun g x v ↦ by
    simp only [c, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    exact ((Lie.adjointContinuousLinearMap (I := IG) g).map_smul _ ξ).trans
      (congrArg _ (hξ g))
  refine ⟨_, isAdTensorialForm_mpullback_proj_of_forall_adjoint c hc, ?_⟩
  -- `L ∘ (t ↦ t ξ)` is the identity of `ℝ`, so `⟨L, π^* c⟩ = π^* b`.
  have hL1 : L.comp (ContinuousLinearMap.toSpanSingleton ℝ ξ) = ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun t ↦ by simp [hLξ]
  rw [eq_comm, eq_descendedPairing_iff, ← SmoothForm.mpullback_mapCoeff,
    SmoothForm.mapCoeff_mapCoeff, hL1, SmoothForm.mapCoeff_id, LinearMap.id_apply]

/-- **The central curvatures form an affine space modelled on the exact two-forms.** Let `ξ` be
an element of the Lie algebra fixed by the adjoint action with `L ξ = 1`. A two-form `η` on the
base satisfies `c_L(A') = c_L(A) + η` for some connection form `A'` exactly when `η` is exact.
The forward direction holds for every `Ad`-invariant `L`; the element `ξ` provides, for a
primitive `b` of `η`, the connection form `A + π^* b ⊗ ξ`. -/
theorem exists_curvaturePairing_eq_add_iff {ξ : EG}
    (hξ : ∀ g : G, Lie.adjointContinuousLinearMap (I := IG) g ξ = ξ) (hLξ : L ξ = 1)
    (hA : IsConnectionForm A) {η : SmoothForm IB B ℝ 2} :
    (∃ (A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
        (hA' : IsConnectionForm A'), hA'.curvaturePairing hβ hL = hA.curvaturePairing hβ hL + η) ↔
      η ∈ exactForms IB B 2 := by
  rw [exactForms_succ]
  constructor
  · rintro ⟨A', hA', h⟩
    rw [curvaturePairing_eq_add_mextDerivₗ hA' hA, add_left_cancel_iff] at h
    exact ⟨_, h⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨a, ha, hab⟩ := exists_descendedPairing_eq (P := P) hξ hLξ b
    exact ⟨A + a, hA.add_isAdTensorialForm ha, by rw [curvaturePairing_add hA ha, hab]⟩

end General

/-! ### Surfaces with a Riemannian metric -/

section Riemannian

variable {n : ℕ} [TopologicalSpace B] [ChartedSpace (CoordinateSpace n) B]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ B]
  [RiemannianBundle (fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space B] [CompactSpace B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  {A A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) B (Fin 2))

/-- **A two-form on a closed connected surface is a central curvature exactly when it has the
central degree.** With `ξ` fixed by the adjoint action and `L ξ = 1`, a two-form `φ` is the
central curvature `c_L(A')` of some connection form `A'` exactly when `∫_Σ φ = ∫_Σ c_L(A)`. The
metric only serves to identify the exact two-forms with those of integral zero. -/
theorem exists_curvaturePairing_eq_iff [PreconnectedSpace B] {ξ : EG}
    (hξ : ∀ g : G, Lie.adjointContinuousLinearMap (I := IG) g ξ = ξ) (hLξ : L ξ = 1)
    (hA : IsConnectionForm A) {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) B ℝ 2} :
    (∃ (A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1)
        (hA' : IsConnectionForm A'), hA'.curvaturePairing hβ hL = φ) ↔
      integralTopForm o φ.val = integralTopForm o (hA.curvaturePairing hβ hL).val := by
  rw [← sub_eq_zero, ← SmoothForm.integralTopFormₗ_apply, ← SmoothForm.integralTopFormₗ_apply,
    ← map_sub, SmoothForm.integralTopFormₗ_apply, ← mem_exactForms_iff_integralTopForm_eq_zero o,
    ← exists_curvaturePairing_eq_add_iff hξ hLξ hA, add_sub_cancel]

/-- **The harmonic central level does not depend on the connection.** The harmonic projections of
the central curvature forms of any two connection forms agree. In particular the harmonic central
curvature is preserved by every gauge transformation, since `Φ_u^* A` is again a connection
form. -/
theorem harmonicProjectionTop_curvaturePairing_eq (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') :
    harmonicProjectionTop o rfl (hA.curvaturePairing hβ hL) =
      harmonicProjectionTop o rfl (hA'.curvaturePairing hβ hL) := by
  rw [harmonicProjectionTop_eq_harmonicProjectionTop_iff, curvaturePairing_eq_add_mextDerivₗ hA hA',
    add_sub_cancel_left, exactForms_succ]
  exact LinearMap.mem_range_self _ _

/-- **A harmonic central curvature is the constant central curvature.** On a closed connected
oriented Riemannian surface, the central curvature form of `A` is harmonic exactly when it is the
constant multiple `(∫_Σ c_L(A₀) / area(Σ)) vol_Σ` of the volume form, for any connection form
`A₀`. -/
theorem curvaturePairing_mem_harmonicForms_iff [PreconnectedSpace B] (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') :
    hA.curvaturePairing hβ hL ∈ harmonicForms o (rfl : 1 + 1 + 0 = 2) ↔
      (hA.curvaturePairing hβ hL).val =
        (integralTopForm o (hA'.curvaturePairing hβ hL).val /
          integralTopForm o (riemannianVolumeForm o)) • riemannianVolumeForm o := by
  rw [← integralTopForm_curvaturePairing_eq o hA, ← coe_harmonicProjectionTop_eq_smul]
  refine ⟨fun h ↦ by rw [coe_harmonicProjectionTop_of_mem o rfl h], fun h ↦ ?_⟩
  rw [show hA.curvaturePairing hβ hL = _ from Subtype.ext h]
  exact Submodule.coe_mem _

end Riemannian

end IsConnectionForm

end TauCeti.PrincipalBundle
