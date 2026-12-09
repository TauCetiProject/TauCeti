/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Projection
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central

import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer

/-!
# The central curvature class in `H²(B; 𝔷_P)`

Let `P → B` be a smooth principal `K`-bundle whose structure group `K` is a compact Lie group,
possibly disconnected, with Lie algebra `𝔨 = 𝔷 ⊕ [𝔨, 𝔨]`, and let `p_𝔷` be the projection onto
the centre along the derived algebra. The tensorial forms with central values, the fixed points
of `p_𝔷` (`TauCeti.PrincipalBundle.adCenterProjection`), are the forms on the base with values in
the flat bundle `𝔷_P = P ×_Ad 𝔷`, which need not be trivial when `K` is disconnected. On them the
covariant derivative `d^𝔷` of the canonical flat connection of `𝔷_P` is the exterior derivative of
the total space, whatever connection is used to write it
(`TauCeti.PrincipalBundle.coe_adCovariantExtDeriv_adCenterProjection`). This file builds the
second cohomology of this twisted de Rham complex and the class of the central curvature in it.

* **The twisted cohomology.** The *closed central two-forms*
  (`TauCeti.PrincipalBundle.adCenterClosedForms`) are the tensorial two-forms `η` with central
  values and `dη = 0`; the *exact central two-forms*
  (`TauCeti.PrincipalBundle.adCenterExactForms`) are the forms `d^𝔷 a = d a` for `a` a tensorial
  one-form with central values, written `a = p_𝔷 b`. The second are among the first
  (`TauCeti.PrincipalBundle.adCenterExactForms_le_adCenterClosedForms`), and the quotient is
  `H²(B; 𝔷_P)` (`TauCeti.PrincipalBundle.adCenterCohomologyTwo`). Neither space refers to a
  connection; for any connection form `A`, the exact central two-forms are the covariant
  derivatives `d_A a` of central tensorial one-forms
  (`TauCeti.PrincipalBundle.mem_adCenterExactForms_iff_adCovariantExtDeriv`).
* **The gauge action.** Pulling back along the automorphism `Φ_u : x ↦ x · u(x)` of a gauge
  transformation `u` preserves both spaces, so it induces a linear automorphism of `H²(B; 𝔷_P)`
  (`TauCeti.PrincipalBundle.adCenterCohomologyTwo.gaugeEquiv`), and these form a right action of
  the gauge group (`TauCeti.PrincipalBundle.adCenterCohomologyTwo.gaugeEquiv_mul`). Pointwise
  `Φ_u^*` acts on central values by `Ad(u⁻¹)`, which only depends on the connected component of
  `u`, and need not be the identity: on the trivial `O(2)`-bundle, the constant gauge
  transformation at a reflection acts on central forms by `-1`.
* **The central curvature class.** For a connection form `A`, the central part
  `F^𝔷_A = p_𝔷 ∘ F_A` of its curvature is a closed central two-form, with class
  `[F^𝔷_A] ∈ H²(B; 𝔷_P)` (`TauCeti.PrincipalBundle.adCenterCurvatureClass`). Since
  `F^𝔷_A = F^𝔷_A' + d^𝔷 (A - A')_𝔷`, this class does not depend on `A`
  (`TauCeti.PrincipalBundle.adCenterCurvatureClass_eq`): it is an invariant of the bundle. It is
  fixed by every gauge transformation
  (`TauCeti.PrincipalBundle.gaugeEquiv_adCenterCurvatureClass`), because
  `F^𝔷_(Φ_u^* A) = Φ_u^* F^𝔷_A`, even where the gauge group acts nontrivially on `H²(B; 𝔷_P)`.
* **The obstruction to central flatness.** The class vanishes exactly when the bundle carries a
  connection form whose curvature has zero central part
  (`TauCeti.PrincipalBundle.adCenterCurvatureClass_eq_zero_iff`): if `F^𝔷_A = d^𝔷 (p_𝔷 b)`, the
  connection `A - p_𝔷 b` has `F^𝔷 = 0`. In particular a flat connection forces the class to
  vanish (`TauCeti.PrincipalBundle.adCenterCurvatureClass_eq_zero_of_gaugeCurvature_eq_zero`).

* **Comparison with the real classes.** An `Ad`-invariant linear map `L : 𝔨 → ℝ` pairs a closed
  central two-form `η` to a closed real two-form `⟨L, η⟩_B` on the base, and exact forms to exact
  forms, so it induces a linear map `H²(B; 𝔷_P) → H²(B)`
  (`TauCeti.PrincipalBundle.adCenterCohomologyTwo.descendedPairing`). Since `L` kills `[𝔨, 𝔨]`,
  `L ∘ p_𝔷 = L`, and this map sends the central curvature class to the de Rham class of the form
  `L ∘ F_A` of `TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central`
  (`TauCeti.PrincipalBundle.adCenterCohomologyTwo.descendedPairing_adCenterCurvatureClass`). Such
  an `L` also vanishes on `Ad(g) X - X`, so these real classes only see the coinvariants of `𝔷`
  under the component group, whereas `[F^𝔷_A]` keeps the whole centre with its twisting.

## Main definitions

* `TauCeti.PrincipalBundle.adCenterClosedForms`, `TauCeti.PrincipalBundle.adCenterExactForms`:
  the closed and the exact tensorial two-forms with central values.
* `TauCeti.PrincipalBundle.adCenterCohomologyTwo`: the twisted de Rham cohomology `H²(B; 𝔷_P)`.
* `TauCeti.PrincipalBundle.adCenterCohomologyTwo.gaugeEquiv`: the action of a gauge
  transformation on `H²(B; 𝔷_P)`.
* `TauCeti.PrincipalBundle.adCenterCurvatureClass`: the central curvature class `[F^𝔷_A]`.
* `TauCeti.PrincipalBundle.adCenterCohomologyTwo.descendedPairing`: the map
  `H²(B; 𝔷_P) → H²(B)` induced by an `Ad`-invariant linear form on `𝔨`.

## Main results

* `TauCeti.PrincipalBundle.adCenterCurvatureClass_eq`: `[F^𝔷_A] = [F^𝔷_A']` for any two
  connection forms.
* `TauCeti.PrincipalBundle.gaugeEquiv_adCenterCurvatureClass`: the central curvature class is
  gauge invariant.
* `TauCeti.PrincipalBundle.adCenterCurvatureClass_eq_zero_iff`: the class vanishes exactly when
  some connection has curvature with zero central part.
* `TauCeti.PrincipalBundle.adCenterCurvatureClass_eq_zero_of_gaugeCurvature_eq_zero`: a flat
  connection forces the class to vanish.
* `TauCeti.PrincipalBundle.adCenterCohomologyTwo.descendedPairing_adCenterCurvatureClass`: an
  `Ad`-invariant linear form sends `[F^𝔷_A]` to the de Rham class of `L ∘ F_A`.

## References

* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces I*, Duke Math. J. 80
  (1995), 737–756, §1.2 (the central part of the curvature and its class).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §6 (the central curvature determined by the
  topology of the bundle).
-/

public section

noncomputable section

open Bundle Function Manifold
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

/-! ### Closed and exact central two-forms -/

variable (G P IB IG) in
/-- The **closed central two-forms**: the tensorial two-forms `η` of type `Ad` with central values,
`p_𝔷 ∘ η = η`, and with `dη = 0` on the total space. These are the two-forms on the base with
values in the flat bundle `𝔷_P = P ×_Ad 𝔷` that are closed for its flat connection. -/
def adCenterClosedForms : Submodule ℝ (adTensorialForms G P IB IG 2) :=
  LinearMap.ker (adCenterProjection G P IB IG 2 - LinearMap.id) ⊓
    LinearMap.ker ((mextDerivₗ (IB.prod IG) 2).comp (adTensorialForms G P IB IG 2).subtype)

theorem mem_adCenterClosedForms {η : adTensorialForms G P IB IG 2} :
    η ∈ adCenterClosedForms G P IB IG ↔
      adCenterProjection G P IB IG 2 η = η ∧
        mextDerivₗ (IB.prod IG) 2 (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2) =
          0 := by
  simp [adCenterClosedForms, sub_eq_zero]

variable (G P IB IG) in
/-- The **exact central two-forms**: the exterior derivatives `d (p_𝔷 ∘ b)` of the central parts
of tensorial one-forms `b`. These are the derivatives `d^𝔷 a` of the one-forms `a` on the base with
values in `𝔷_P`, for the flat connection of `𝔷_P`; every such `a` is `p_𝔷 ∘ a`. -/
def adCenterExactForms : Submodule ℝ (adTensorialForms G P IB IG 2) :=
  (LinearMap.range ((mextDerivₗ (IB.prod IG) 1).comp
    ((adTensorialForms G P IB IG 1).subtype.comp (adCenterProjection G P IB IG 1)))).comap
    (adTensorialForms G P IB IG 2).subtype

theorem mem_adCenterExactForms {η : adTensorialForms G P IB IG 2} :
    η ∈ adCenterExactForms G P IB IG ↔
      ∃ b : adTensorialForms G P IB IG 1,
        mextDerivₗ (IB.prod IG) 1
            (adCenterProjection G P IB IG 1 b :
              SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) =
          (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2) := by
  simp [adCenterExactForms]

/-- **Exact central two-forms are closed central two-forms**: `d (p_𝔷 ∘ b)` has central values,
since `p_𝔷` commutes with `d` and is idempotent, and it is closed, since `d ∘ d = 0`. -/
theorem adCenterExactForms_le_adCenterClosedForms :
    adCenterExactForms G P IB IG ≤ adCenterClosedForms G P IB IG := by
  intro η hη
  obtain ⟨b, hb⟩ := mem_adCenterExactForms.1 hη
  refine mem_adCenterClosedForms.2 ⟨Subtype.ext ?_, ?_⟩
  · rw [coe_adCenterProjection, ← hb,
      ← SmoothForm.mextDerivₗ_mapCoeff (F := EG) (G := EG) (Lie.centerProjection IG G),
      ← coe_adCenterProjection, adCenterProjection_adCenterProjection]
  · rw [← hb]
    exact LinearMap.congr_fun
      (mextDerivₗ_comp_mextDerivₗ (I := IB.prod IG) (M := ManifoldTotalSpace G P) (F := EG) 1) _

/-! ### The twisted cohomology `H²(B; 𝔷_P)` -/

variable (G P IB IG) in
/-- The **second cohomology `H²(B; 𝔷_P)`** of the base with coefficients in the flat bundle
`𝔷_P = P ×_Ad 𝔷`, for a compact structure group: the closed central tensorial two-forms modulo the
exact ones (`TauCeti.PrincipalBundle.adCenterExactForms_le_adCenterClosedForms`). -/
abbrev adCenterCohomologyTwo : Type _ :=
  adCenterClosedForms G P IB IG ⧸
    (adCenterExactForms G P IB IG).comap (adCenterClosedForms G P IB IG).subtype

/-- The additive group structure of `H²(B; 𝔷_P)`, the one of a quotient module. Recorded as an
instance because finding it through the quotient of a submodule of tensorial forms exhausts the
typeclass budget. -/
instance : AddCommGroup (adCenterCohomologyTwo G P IB IG) :=
  Submodule.Quotient.addCommGroup _

/-- The real vector space structure of `H²(B; 𝔷_P)`, the one of a quotient module. -/
instance : Module ℝ (adCenterCohomologyTwo G P IB IG) :=
  Submodule.Quotient.module _

namespace adCenterCohomologyTwo

variable (G P IB IG) in
/-- The **class** in `H²(B; 𝔷_P)` of a closed central tensorial two-form. -/
def mk : adCenterClosedForms G P IB IG →ₗ[ℝ] adCenterCohomologyTwo G P IB IG :=
  Submodule.mkQ _

theorem mk_apply (η : adCenterClosedForms G P IB IG) :
    mk G P IB IG η = Submodule.Quotient.mk η :=
  (rfl)

/-- Every class in `H²(B; 𝔷_P)` is represented by a closed central tensorial two-form. -/
theorem mk_surjective : Surjective (mk G P IB IG) :=
  Submodule.mkQ_surjective _

/-- A closed central two-form has zero class exactly when it is `d (p_𝔷 ∘ b)` for a tensorial
one-form `b`. -/
@[simp]
theorem mk_eq_zero_iff (η : adCenterClosedForms G P IB IG) :
    mk G P IB IG η = 0 ↔
      ∃ b : adTensorialForms G P IB IG 1,
        mextDerivₗ (IB.prod IG) 1
            (adCenterProjection G P IB IG 1 b :
              SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) =
          ((η : adTensorialForms G P IB IG 2) :
            SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2) := by
  rw [mk_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
    mem_adCenterExactForms]

/-- Two closed central two-forms have the same class exactly when they differ by
`d (p_𝔷 ∘ b)` for a tensorial one-form `b`. -/
theorem mk_eq_mk_iff (η η' : adCenterClosedForms G P IB IG) :
    mk G P IB IG η = mk G P IB IG η' ↔
      ∃ b : adTensorialForms G P IB IG 1,
        mextDerivₗ (IB.prod IG) 1
            (adCenterProjection G P IB IG 1 b :
              SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) =
          ((η : adTensorialForms G P IB IG 2) :
            SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2) - η' := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, Submodule.coe_sub, Submodule.coe_sub]

end adCenterCohomologyTwo

/-! ### The gauge action -/

section Gauge

variable [PrincipalBundle G P]

/-- A gauge transformation maps closed central two-forms to closed central two-forms: `Φ_u^*`
commutes with `p_𝔷` and with `d`. -/
theorem gaugePullback_mem_adCenterClosedForms (u : gaugeGroup G P IB IG)
    {η : adTensorialForms G P IB IG 2} (hη : η ∈ adCenterClosedForms G P IB IG) :
    gaugePullback u η ∈ adCenterClosedForms G P IB IG := by
  obtain ⟨hp, hd⟩ := mem_adCenterClosedForms.1 hη
  refine mem_adCenterClosedForms.2 ⟨by rw [adCenterProjection_gaugePullback, hp], ?_⟩
  rw [coe_gaugePullback, SmoothForm.mextDerivₗ_mpullback, hd, map_zero]

/-- A gauge transformation maps exact central two-forms to exact central two-forms:
`Φ_u^* d (p_𝔷 ∘ b) = d (p_𝔷 ∘ Φ_u^* b)`. -/
theorem gaugePullback_mem_adCenterExactForms (u : gaugeGroup G P IB IG)
    {η : adTensorialForms G P IB IG 2} (hη : η ∈ adCenterExactForms G P IB IG) :
    gaugePullback u η ∈ adCenterExactForms G P IB IG := by
  obtain ⟨b, hb⟩ := mem_adCenterExactForms.1 hη
  refine mem_adCenterExactForms.2 ⟨gaugePullback u b, ?_⟩
  rw [adCenterProjection_gaugePullback, coe_gaugePullback, SmoothForm.mextDerivₗ_mpullback, hb,
    coe_gaugePullback]

omit [FiniteDimensional ℝ EG] [CompactSpace G] in
/-- A submodule of tensorial two-forms mapped into itself by every gauge transformation contains
`Φ_u^* η` exactly when it contains `η`, since `Φ_u^*` has inverse `Φ_u⁻¹^*`. -/
private theorem gaugePullback_mem_iff {S : Submodule ℝ (adTensorialForms G P IB IG 2)}
    (hS : ∀ (u : gaugeGroup G P IB IG) η, η ∈ S → gaugePullback u η ∈ S)
    (u : gaugeGroup G P IB IG) {η : adTensorialForms G P IB IG 2} :
    gaugePullback u η ∈ S ↔ η ∈ S :=
  ⟨fun h ↦ by
    have h' := hS u⁻¹ _ h
    rwa [← gaugePullbackEquiv_symm_apply, ← gaugePullbackEquiv_apply,
      LinearEquiv.symm_apply_apply] at h',
    hS u η⟩

/-- A tensorial two-form is a closed central two-form exactly when its pullback by a gauge
transformation is. -/
@[simp]
theorem gaugePullback_mem_adCenterClosedForms_iff (u : gaugeGroup G P IB IG)
    {η : adTensorialForms G P IB IG 2} :
    gaugePullback u η ∈ adCenterClosedForms G P IB IG ↔ η ∈ adCenterClosedForms G P IB IG :=
  gaugePullback_mem_iff (fun u _ ↦ gaugePullback_mem_adCenterClosedForms u) u

/-- A tensorial two-form is an exact central two-form exactly when its pullback by a gauge
transformation is. -/
@[simp]
theorem gaugePullback_mem_adCenterExactForms_iff (u : gaugeGroup G P IB IG)
    {η : adTensorialForms G P IB IG 2} :
    gaugePullback u η ∈ adCenterExactForms G P IB IG ↔ η ∈ adCenterExactForms G P IB IG :=
  gaugePullback_mem_iff (fun u _ ↦ gaugePullback_mem_adCenterExactForms u) u

/-- A gauge transformation maps the closed central two-forms onto themselves. -/
theorem map_gaugePullbackEquiv_adCenterClosedForms (u : gaugeGroup G P IB IG) :
    (adCenterClosedForms G P IB IG).map
        (gaugePullbackEquiv (k := 2) u : adTensorialForms G P IB IG 2 →ₗ[ℝ] _) =
      adCenterClosedForms G P IB IG :=
  SetLike.ext fun η ↦ by
    rw [Submodule.mem_map_equiv, gaugePullbackEquiv_symm_apply,
      gaugePullback_mem_adCenterClosedForms_iff]

namespace adCenterCohomologyTwo

/-- The **action of a gauge transformation** `u` on `H²(B; 𝔷_P)`, induced by the pullback along
`Φ_u : x ↦ x · u(x)`. On central values `Φ_u^*` acts pointwise by `Ad(u⁻¹)`, which depends only on
the connected component of `u`, so this action can be nontrivial when the structure group is
disconnected. -/
def gaugeEquiv (u : gaugeGroup G P IB IG) :
    adCenterCohomologyTwo G P IB IG ≃ₗ[ℝ] adCenterCohomologyTwo G P IB IG :=
  Submodule.Quotient.equiv _ _
    ((gaugePullbackEquiv u).ofSubmodules _ _ (map_gaugePullbackEquiv_adCenterClosedForms u)) <| by
      ext ⟨η, hη⟩
      rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_comap,
        Submodule.subtype_apply, Submodule.subtype_apply, LinearEquiv.ofSubmodules_symm_apply,
        gaugePullbackEquiv_symm_apply, gaugePullback_mem_adCenterExactForms_iff]

@[simp]
theorem gaugeEquiv_mk (u : gaugeGroup G P IB IG) (η : adCenterClosedForms G P IB IG) :
    gaugeEquiv u (mk G P IB IG η) =
      mk G P IB IG ⟨gaugePullback u η, gaugePullback_mem_adCenterClosedForms u η.property⟩ := by
  rw [mk_apply, mk_apply, gaugeEquiv, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  congr 1
  ext1
  simp

/-- The gauge transformations act on `H²(B; 𝔷_P)` on the right: `Φ_{u v}^* = Φ_v^* ∘ Φ_u^*`. -/
theorem gaugeEquiv_mul (u v : gaugeGroup G P IB IG) :
    gaugeEquiv (u * v) = (gaugeEquiv u).trans (gaugeEquiv v) := by
  refine LinearEquiv.toLinearMap_injective <| LinearMap.ext fun c ↦ ?_
  obtain ⟨η, rfl⟩ := mk_surjective c
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, gaugeEquiv_mk, gaugePullback_mul,
    LinearMap.comp_apply]

/-- The identity gauge transformation acts trivially on `H²(B; 𝔷_P)`. -/
@[simp]
theorem gaugeEquiv_one : gaugeEquiv (1 : gaugeGroup G P IB IG) = LinearEquiv.refl ℝ _ := by
  refine LinearEquiv.toLinearMap_injective <| LinearMap.ext fun c ↦ ?_
  obtain ⟨η, rfl⟩ := mk_surjective c
  simp only [LinearEquiv.coe_toLinearMap, gaugeEquiv_mk, gaugePullback_one, LinearMap.id_apply,
    LinearEquiv.refl_apply]

end adCenterCohomologyTwo

end Gauge

/-! ### The central curvature class -/

section Connection

variable [PrincipalBundle G P]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  [IB.Boundaryless] [IG.Boundaryless] {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- For a connection form `A`, the exact central two-forms are the covariant derivatives
`d_A a` of the central tensorial one-forms `a = p_𝔷 ∘ b`: on central forms `d_A = d`. -/
theorem mem_adCenterExactForms_iff_adCovariantExtDeriv (hA : IsConnectionForm A)
    {η : adTensorialForms G P IB IG 2} :
    η ∈ adCenterExactForms G P IB IG ↔
      ∃ b : adTensorialForms G P IB IG 1,
        adCovariantExtDeriv hβ hA (adCenterProjection G P IB IG 1 b) = η := by
  simp only [mem_adCenterExactForms, Subtype.ext_iff, coe_adCovariantExtDeriv_adCenterProjection,
    coe_adCenterProjection]

/-- The **central curvature** `F^𝔷_A = p_𝔷 ∘ F_A` of a connection form is a closed central
two-form. -/
theorem adCenterProjection_adCurvature_mem_adCenterClosedForms (hA : IsConnectionForm A) :
    adCenterProjection G P IB IG 2 (adCurvature hβ hA) ∈ adCenterClosedForms G P IB IG :=
  mem_adCenterClosedForms.2 ⟨adCenterProjection_adCenterProjection _,
    mextDerivₗ_coe_adCenterProjection_adCurvature hβ hA⟩

/-- The **central curvature class** `[F^𝔷_A] ∈ H²(B; 𝔷_P)` of a connection form `A`: the class of
the central part of its curvature. It does not depend on `A`
(`TauCeti.PrincipalBundle.adCenterCurvatureClass_eq`). -/
def adCenterCurvatureClass (hA : IsConnectionForm A) : adCenterCohomologyTwo G P IB IG :=
  adCenterCohomologyTwo.mk G P IB IG
    ⟨_, adCenterProjection_adCurvature_mem_adCenterClosedForms hβ hA⟩

theorem adCenterCurvatureClass_def (hA : IsConnectionForm A) :
    adCenterCurvatureClass hβ hA =
      adCenterCohomologyTwo.mk G P IB IG
        ⟨_, adCenterProjection_adCurvature_mem_adCenterClosedForms hβ hA⟩ :=
  (rfl)

/-- **The central curvature class does not depend on the connection**: `[F^𝔷_A] = [F^𝔷_A']` for
any two connection forms, since `F^𝔷_A = F^𝔷_A' + d^𝔷 (A - A')_𝔷`. It is an invariant of the
principal bundle. -/
theorem adCenterCurvatureClass_eq (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    adCenterCurvatureClass hβ hA = adCenterCurvatureClass hβ hA' := by
  rw [adCenterCurvatureClass_def, adCenterCurvatureClass_def, adCenterCohomologyTwo.mk_eq_mk_iff]
  refine ⟨⟨A - A', mem_adTensorialForms.2 (hA.isAdTensorialForm_sub hA')⟩, ?_⟩
  -- Unfold the coercions of the anonymous constructors, whose membership proofs mention the
  -- central curvatures and so block rewriting them.
  dsimp only
  rw [adCenterProjection_adCurvature_eq_add hβ hA hA', Submodule.coe_add, add_sub_cancel_left,
    coe_adCovariantExtDeriv_adCenterProjection, coe_adCenterProjection]

/-- **The central curvature class is gauge invariant**: every gauge transformation fixes
`[F^𝔷_A]`, since `F^𝔷_(Φ_u^* A) = Φ_u^* F^𝔷_A` and the class does not depend on the connection. -/
theorem gaugeEquiv_adCenterCurvatureClass (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) :
    adCenterCohomologyTwo.gaugeEquiv u (adCenterCurvatureClass hβ hA) =
      adCenterCurvatureClass hβ hA := by
  rw [adCenterCurvatureClass_def, adCenterCohomologyTwo.gaugeEquiv_mk]
  refine Eq.trans ?_ (adCenterCurvatureClass_eq hβ (hA.mpullback_gaugeMap u.property) hA)
  rw [adCenterCurvatureClass_def]
  congr 1
  ext1
  exact (adCenterProjection_adCurvature_mpullback_gaugeMap hβ hA u).symm

/-- **The central curvature class is the obstruction to central flatness**: `[F^𝔷_A] = 0` exactly
when the bundle carries a connection form `A'` whose curvature has zero central part,
`F^𝔷_A' = 0`. If `F^𝔷_A = d^𝔷 (p_𝔷 b)`, then `A' = A - p_𝔷 b` is such a connection. -/
theorem adCenterCurvatureClass_eq_zero_iff (hA : IsConnectionForm A) :
    adCenterCurvatureClass hβ hA = 0 ↔
      ∃ (A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (hA' : IsConnectionForm A'),
        adCenterProjection G P IB IG 2 (adCurvature hβ hA') = 0 := by
  constructor
  · rw [adCenterCurvatureClass_def, adCenterCohomologyTwo.mk_eq_zero_iff]
    rintro ⟨b, hb⟩
    -- Subtract the central one-form `a = p_𝔷 b` whose derivative is `F^𝔷_A`.
    set a := -adCenterProjection G P IB IG 1 b with ha
    refine ⟨A + a, hA.add_isAdTensorialForm (mem_adTensorialForms.1 a.property), ?_⟩
    rw [adCenterProjection_adCurvature_add hβ hA a, ha, map_neg,
      adCenterProjection_adCenterProjection, map_neg, add_neg_eq_zero]
    refine Subtype.ext ?_
    rw [coe_adCovariantExtDeriv_adCenterProjection, ← coe_adCenterProjection, hb]
  · rintro ⟨A', hA', h⟩
    rw [adCenterCurvatureClass_eq hβ hA hA', adCenterCurvatureClass_def,
      show (⟨_, adCenterProjection_adCurvature_mem_adCenterClosedForms hβ hA'⟩ :
        adCenterClosedForms G P IB IG) = 0 from Subtype.ext h, map_zero]

/-- **Flat connections force the central curvature class to vanish.** If the bundle carries a flat
connection form `A'`, then `[F^𝔷_A] = 0` for every connection form `A`. -/
theorem adCenterCurvatureClass_eq_zero_of_gaugeCurvature_eq_zero (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (hflat : gaugeCurvature β A' = 0) :
    adCenterCurvatureClass hβ hA = 0 :=
  (adCenterCurvatureClass_eq_zero_iff hβ hA).2
    ⟨A', hA', by rw [show adCurvature hβ hA' = 0 from
      Subtype.ext (by rw [coe_adCurvature, hflat, Submodule.coe_zero]), map_zero]⟩

end Connection

/-! ### Comparison with the real classes of `Ad`-invariant linear forms -/

section Pairing

variable [PrincipalBundle G P] [IB.Boundaryless] [IG.Boundaryless] {L : EG →L[ℝ] ℝ}
  (hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X)

/-- The descended pairing of an exact central two-form `d (p_𝔷 ∘ b)` with `L` is the exact form
`d ⟨L, p_𝔷 ∘ b⟩_B` on the base. -/
theorem descendedPairing_mem_exactForms {η : adTensorialForms G P IB IG 2}
    (hη : η ∈ adCenterExactForms G P IB IG) :
    PrincipalBundle.descendedPairing hL η ∈ exactForms IB B 2 := by
  obtain ⟨b, hb⟩ := mem_adCenterExactForms.1 hη
  rw [descendedPairing_eq_mextDerivₗ hb.symm, exactForms_succ]
  exact LinearMap.mem_range_self _ _

namespace adCenterCohomologyTwo

/-- The **real class of an `Ad`-invariant linear form** on `H²(B; 𝔷_P)`: the linear map
`H²(B; 𝔷_P) → H²(B)`, `[η] ↦ [⟨L, η⟩_B]`, induced by the descended pairing with a real linear
form `L` on the Lie algebra invariant under the adjoint action
(`TauCeti.PrincipalBundle.descendedPairing`). -/
def descendedPairing : adCenterCohomologyTwo G P IB IG →ₗ[ℝ] deRhamCohomology IB B 2 :=
  Submodule.liftQ _ (deRhamCohomology.mk IB 2 ∘ₗ
    (PrincipalBundle.descendedPairing hL ∘ₗ (adCenterClosedForms G P IB IG).subtype).codRestrict _
      fun η ↦ (isClosed_descendedPairing (hL := hL)
        (mem_adCenterClosedForms.1 η.property).2).mem_closedForms)
    fun _ hη ↦ LinearMap.mem_ker.2 <|
      (deRhamCohomology.mk_eq_zero_iff IB 2 _).2 (descendedPairing_mem_exactForms hL hη)

@[simp]
theorem descendedPairing_mk (η : adCenterClosedForms G P IB IG) :
    descendedPairing hL (mk G P IB IG η) =
      deRhamCohomology.mk IB 2
        ⟨PrincipalBundle.descendedPairing hL (η : adTensorialForms G P IB IG 2),
          (isClosed_descendedPairing (hL := hL)
            (mem_adCenterClosedForms.1 η.property).2).mem_closedForms⟩ :=
  (rfl)

variable {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The central curvature class refines the real curvature classes**: an `Ad`-invariant linear
form `L` sends `[F^𝔷_A] ∈ H²(B; 𝔷_P)` to the de Rham class of the closed form `⟨L, F_A⟩_B`,
because `L` kills the derived algebra and so `L ∘ p_𝔷 = L`. -/
theorem descendedPairing_adCenterCurvatureClass (hA : IsConnectionForm A) :
    descendedPairing hL (adCenterCurvatureClass hβ hA) =
      deRhamCohomology.mk IB 2
        ⟨hA.curvaturePairing hβ hL, hA.isClosed_curvaturePairing.mem_closedForms⟩ := by
  -- `L ∘ p_𝔷 = L`, since `L` kills brackets.
  have hLp (X : GroupLieAlgebra IG G) : L (Lie.centerProjection IG G X) = L X := by
    rw [Lie.centerProjection_apply]
    exact LieAlgebra.apply_centerProjection_of_forall_apply_lie_eq_zero _
      (f := ((L : EG →ₗ[ℝ] ℝ) : GroupLieAlgebra IG G →ₗ[ℝ] ℝ))
      (Lie.apply_lie_eq_zero_of_apply_adjointContinuousLinearMap_eq hL) X
  rw [adCenterCurvatureClass_def, descendedPairing_mk]
  congr 2
  rw [IsConnectionForm.eq_curvaturePairing_iff, mpullback_proj_descendedPairing]
  refine Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [SmoothForm.coe_mapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    RoughForm.mapCoeff_apply, adCenterProjection_val_apply, coe_adCurvature]
  exact hLp _

end adCenterCohomologyTwo

end Pairing

end TauCeti.PrincipalBundle
