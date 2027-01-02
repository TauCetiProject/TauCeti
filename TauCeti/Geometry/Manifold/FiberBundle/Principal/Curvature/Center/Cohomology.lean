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
# The twisted cohomology `H^k(B; 𝔷_P)` and the central curvature class

Let `P → B` be a smooth principal `K`-bundle whose structure group `K` is a compact Lie group,
possibly disconnected, with Lie algebra `𝔨 = 𝔷 ⊕ [𝔨, 𝔨]`, and let `p_𝔷` be the projection onto
the centre along the derived algebra. The tensorial forms with central values, the fixed points
of `p_𝔷` (`TauCeti.PrincipalBundle.adCenterProjection`), are the forms on the base with values in
the flat bundle `𝔷_P = P ×_Ad 𝔷`, which need not be trivial when `K` is disconnected. On them the
covariant derivative `d^𝔷` of the canonical flat connection of `𝔷_P` is the exterior derivative of
the total space, whatever connection is used to write it
(`TauCeti.PrincipalBundle.coe_adCovariantExtDeriv_adCenterProjection`). This file builds the
cohomology of this twisted de Rham complex in every degree, and the class of the central curvature
in degree two.

* **The twisted cohomology.** The *closed central `k`-forms*
  (`TauCeti.PrincipalBundle.adCenterClosedForms`) are the tensorial `k`-forms `η` with central
  values and `dη = 0`; the *exact central `k`-forms*
  (`TauCeti.PrincipalBundle.adCenterExactForms`) are `0` in degree `0`, and in degree `k + 1` the
  forms `d^𝔷 a = d a` for `a` a tensorial `k`-form with central values, written `a = p_𝔷 b`. The
  second are among the first (`TauCeti.PrincipalBundle.adCenterExactForms_le_adCenterClosedForms`),
  and the quotient is `H^k(B; 𝔷_P)` (`TauCeti.PrincipalBundle.adCenterCohomology`). Neither space
  refers to a connection; for any connection form `A`, the exact central two-forms are the
  covariant derivatives `d_A a` of central tensorial one-forms
  (`TauCeti.PrincipalBundle.mem_adCenterExactForms_iff_adCovariantExtDeriv`), the exact central
  one-forms are the covariant derivatives of the sections with central values
  (`TauCeti.PrincipalBundle.mem_adCenterExactForms_iff_adCovariantDeriv`), and the closed central
  one-forms are the central one-forms `b` with `d_A b = 0`
  (`TauCeti.PrincipalBundle.mem_adCenterClosedForms_one_iff`).
* **The gauge action.** Pulling back along the automorphism `Φ_u : x ↦ x · u(x)` of a gauge
  transformation `u` preserves both spaces, so it induces a linear automorphism of `H^k(B; 𝔷_P)`
  (`TauCeti.PrincipalBundle.adCenterCohomology.gaugeEquiv`), and these form a right action of
  the gauge group (`TauCeti.PrincipalBundle.adCenterCohomology.gaugeEquiv_mul`). Pointwise
  `Φ_u^*` acts on central values by `Ad(u⁻¹)`, which only depends on the connected component of
  `u`, and need not be the identity: on the trivial `O(2)`-bundle, the constant gauge
  transformation at a reflection acts on central forms by `-1`.
* **The central curvature class.** For a connection form `A`, the central part
  `F^𝔷_A = p_𝔷 ∘ F_A` of its curvature is a closed central two-form, with class
  `[F^𝔷_A] ∈ H²(B; 𝔷_P)` (`TauCeti.PrincipalBundle.adCenterCurvatureClass`). Since
  `F^𝔷_A = F^𝔷_A' + d^𝔷 (A - A')_𝔷`, this class does not depend on `A`
  (`TauCeti.PrincipalBundle.adCenterCurvatureClass_eq`): it is an invariant of the bundle. It is
  fixed by every gauge transformation
  (`TauCeti.PrincipalBundle.adCenterCohomology.gaugeEquiv_adCenterCurvatureClass`), because
  `F^𝔷_(Φ_u^* A) = Φ_u^* F^𝔷_A`, even where the gauge group acts nontrivially on `H²(B; 𝔷_P)`.
* **The central curvatures form an affine space.** The central curvatures of the connection forms
  on `P` are exactly the forms `F^𝔷_A + η` with `η` an exact central two-form
  (`TauCeti.PrincipalBundle.exists_adCenterProjection_adCurvature_eq_add_iff`): the connection form
  `A + p_𝔷 b` has central curvature `F^𝔷_A + d^𝔷 (p_𝔷 b)`. This is the twisted form of
  `TauCeti.PrincipalBundle.IsConnectionForm.exists_curvaturePairing_eq_add_iff`, and needs no
  element of `𝔨` fixed by the adjoint action.
* **The obstruction to central flatness.** The class vanishes exactly when the bundle carries a
  connection form whose curvature has zero central part
  (`TauCeti.PrincipalBundle.adCenterCurvatureClass_eq_zero_iff`): if `F^𝔷_A = d^𝔷 (p_𝔷 b)`, the
  connection `A - p_𝔷 b` has `F^𝔷 = 0`. In particular a flat connection forces the class to
  vanish (`TauCeti.PrincipalBundle.adCenterCurvatureClass_eq_zero_of_gaugeCurvature_eq_zero`).

* **Comparison with the real classes.** An `Ad`-invariant linear map `L : 𝔨 → ℝ` pairs a closed
  central `k`-form `η` to a closed real `k`-form `⟨L, η⟩_B` on the base, and exact forms to exact
  forms, so it induces a linear map `H^k(B; 𝔷_P) → H^k(B)`
  (`TauCeti.PrincipalBundle.adCenterCohomology.descendedPairing`). Since `L` kills `[𝔨, 𝔨]`,
  `L ∘ p_𝔷 = L`, and this map sends the central curvature class to the de Rham class of the form
  `L ∘ F_A` of `TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central`
  (`TauCeti.PrincipalBundle.adCenterCohomology.descendedPairing_adCenterCurvatureClass`). Such
  an `L` also vanishes on `Ad(g) X - X`, so these real classes only see the coinvariants of `𝔷`
  under the component group, whereas `[F^𝔷_A]` keeps the whole centre with its twisting.

## Main definitions

* `TauCeti.PrincipalBundle.adCenterClosedForms`, `TauCeti.PrincipalBundle.adCenterExactForms`:
  the closed and the exact tensorial `k`-forms with central values.
* `TauCeti.PrincipalBundle.adCenterCohomology`: the twisted de Rham cohomology `H^k(B; 𝔷_P)`.
* `TauCeti.PrincipalBundle.adCenterCohomology.gaugeEquiv`: the action of a gauge
  transformation on `H^k(B; 𝔷_P)`.
* `TauCeti.PrincipalBundle.adCenterCurvatureClass`: the central curvature class `[F^𝔷_A]`.
* `TauCeti.PrincipalBundle.adCenterCohomology.descendedPairing`: the map
  `H^k(B; 𝔷_P) → H^k(B)` induced by an `Ad`-invariant linear form on `𝔨`.

## Main results

* `TauCeti.PrincipalBundle.adCenterCurvatureClass_eq`: `[F^𝔷_A] = [F^𝔷_A']` for any two
  connection forms.
* `TauCeti.PrincipalBundle.adCenterCohomology.gaugeEquiv_adCenterCurvatureClass`: the central
  curvature class is gauge invariant.
* `TauCeti.PrincipalBundle.exists_adCenterProjection_adCurvature_eq_add_iff`: the central
  curvatures form the affine space `F^𝔷_A + d^𝔷 Ω¹(B; 𝔷_P)`.
* `TauCeti.PrincipalBundle.range_adCovariantExtDeriv_le_comap_adCenterExactForms`: every
  `d_A b` has exact central part.
* `TauCeti.PrincipalBundle.adCenterCurvatureClass_eq_zero_iff`: the class vanishes exactly when
  some connection has curvature with zero central part.
* `TauCeti.PrincipalBundle.adCenterCurvatureClass_eq_zero_of_gaugeCurvature_eq_zero`: a flat
  connection forces the class to vanish.
* `TauCeti.PrincipalBundle.exists_isConnectionForm_gaugeCurvature_eq_zero_iff`: for an abelian Lie
  algebra, the class vanishes exactly when the bundle carries a flat connection.
* `TauCeti.PrincipalBundle.adCenterCohomology.descendedPairing_adCenterCurvatureClass`: an
  `Ad`-invariant linear form sends `[F^𝔷_A]` to the de Rham class of `L ∘ F_A`.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2 (the central part of the
  curvature and its class).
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

/-! ### Closed and exact central forms -/

variable (G P IB IG) in
/-- The **closed central `k`-forms**: the tensorial `k`-forms `η` of type `Ad` with central values,
`p_𝔷 ∘ η = η`, and with `dη = 0` on the total space. These are the `k`-forms on the base with
values in the flat bundle `𝔷_P = P ×_Ad 𝔷` that are closed for its flat connection. -/
def adCenterClosedForms (k : ℕ) : Submodule ℝ (adTensorialForms G P IB IG k) :=
  LinearMap.ker (adCenterProjection G P IB IG k - LinearMap.id) ⊓
    LinearMap.ker ((mextDerivₗ (IB.prod IG) k).comp (adTensorialForms G P IB IG k).subtype)

@[simp]
theorem mem_adCenterClosedForms {k : ℕ} {η : adTensorialForms G P IB IG k} :
    η ∈ adCenterClosedForms G P IB IG k ↔
      adCenterProjection G P IB IG k η = η ∧
        mextDerivₗ (IB.prod IG) k (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k) =
          0 := by
  simp [adCenterClosedForms, sub_eq_zero]

variable (G P IB IG) in
/-- The **exact central `k`-forms**: none but `0` in degree `0`, and in degree `k + 1` the exterior
derivatives `d (p_𝔷 ∘ b)` of the central parts of tensorial `k`-forms `b`. These are the
derivatives `d^𝔷 a` of the `k`-forms `a` on the base with values in `𝔷_P`, for the flat connection
of `𝔷_P`; every such `a` is `p_𝔷 ∘ a`. -/
def adCenterExactForms : (k : ℕ) → Submodule ℝ (adTensorialForms G P IB IG k)
  | 0 => ⊥
  | k + 1 => (LinearMap.range ((mextDerivₗ (IB.prod IG) k).comp
      ((adTensorialForms G P IB IG k).subtype.comp (adCenterProjection G P IB IG k)))).comap
      (adTensorialForms G P IB IG (k + 1)).subtype

@[simp]
theorem adCenterExactForms_zero : adCenterExactForms G P IB IG 0 = ⊥ :=
  (rfl)

@[simp]
theorem mem_adCenterExactForms {k : ℕ} {η : adTensorialForms G P IB IG (k + 1)} :
    η ∈ adCenterExactForms G P IB IG (k + 1) ↔
      ∃ b : adTensorialForms G P IB IG k,
        mextDerivₗ (IB.prod IG) k
            (adCenterProjection G P IB IG k b :
              SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k) =
          (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG (k + 1)) := by
  simp [adCenterExactForms]

/-- **Exact central forms are closed central forms**: `d (p_𝔷 ∘ b)` has central values, since
`p_𝔷` commutes with `d` and is idempotent, and it is closed, since `d ∘ d = 0`. -/
theorem adCenterExactForms_le_adCenterClosedForms (k : ℕ) :
    adCenterExactForms G P IB IG k ≤ adCenterClosedForms G P IB IG k := by
  rcases k with _ | k
  · exact bot_le
  intro η hη
  obtain ⟨b, hb⟩ := mem_adCenterExactForms.1 hη
  refine mem_adCenterClosedForms.2 ⟨Subtype.ext ?_, ?_⟩
  · rw [coe_adCenterProjection, ← hb,
      ← SmoothForm.mextDerivₗ_mapCoeff (F := EG) (G := EG) (Lie.centerProjection IG G),
      ← coe_adCenterProjection, adCenterProjection_adCenterProjection]
  · rw [← hb]
    exact LinearMap.congr_fun
      (mextDerivₗ_comp_mextDerivₗ (I := IB.prod IG) (M := ManifoldTotalSpace G P) (F := EG) k) _

/-! ### The twisted cohomology `H^k(B; 𝔷_P)` -/

variable (G P IB IG) in
/-- The **cohomology `H^k(B; 𝔷_P)`** of the base with coefficients in the flat bundle
`𝔷_P = P ×_Ad 𝔷`, for a compact structure group: the closed central tensorial `k`-forms modulo
the exact ones (`TauCeti.PrincipalBundle.adCenterExactForms_le_adCenterClosedForms`). -/
abbrev adCenterCohomology (k : ℕ) : Type _ :=
  adCenterClosedForms G P IB IG k ⧸
    (adCenterExactForms G P IB IG k).comap (adCenterClosedForms G P IB IG k).subtype

/-- The additive group structure of `H^k(B; 𝔷_P)`, the one of a quotient module. Recorded as an
instance because finding it through the quotient of a submodule of tensorial forms exhausts the
typeclass budget. -/
instance (k : ℕ) : AddCommGroup (adCenterCohomology G P IB IG k) :=
  Submodule.Quotient.addCommGroup _

/-- The real vector space structure of `H^k(B; 𝔷_P)`, the one of a quotient module. -/
instance (k : ℕ) : Module ℝ (adCenterCohomology G P IB IG k) :=
  Submodule.Quotient.module _

namespace adCenterCohomology

variable (G P IB IG) in
/-- The **class** in `H^k(B; 𝔷_P)` of a closed central tensorial `k`-form. -/
def mk (k : ℕ) : adCenterClosedForms G P IB IG k →ₗ[ℝ] adCenterCohomology G P IB IG k :=
  Submodule.mkQ _

theorem mk_apply {k : ℕ} (η : adCenterClosedForms G P IB IG k) :
    mk G P IB IG k η = Submodule.Quotient.mk η :=
  (rfl)

/-- Every class in `H^k(B; 𝔷_P)` is represented by a closed central tensorial `k`-form. -/
theorem mk_surjective (k : ℕ) : Surjective (mk G P IB IG k) :=
  Submodule.mkQ_surjective _

/-- A closed central form has zero class exactly when it is an exact central form; in positive
degree, when it is `d (p_𝔷 ∘ b)` for a tensorial form `b`
(`TauCeti.PrincipalBundle.mem_adCenterExactForms`). -/
@[simp]
theorem mk_eq_zero_iff {k : ℕ} (η : adCenterClosedForms G P IB IG k) :
    mk G P IB IG k η = 0 ↔ (η : adTensorialForms G P IB IG k) ∈ adCenterExactForms G P IB IG k := by
  rw [mk_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]

/-- Two closed central forms have the same class exactly when they differ by an exact central
form. -/
theorem mk_eq_mk_iff {k : ℕ} (η η' : adCenterClosedForms G P IB IG k) :
    mk G P IB IG k η = mk G P IB IG k η' ↔
      (η : adTensorialForms G P IB IG k) - η' ∈ adCenterExactForms G P IB IG k := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, Submodule.coe_sub]

end adCenterCohomology

/-! ### The gauge action -/

section Gauge

variable [PrincipalBundle G P]

/-- A gauge transformation maps closed central forms to closed central forms: `Φ_u^*` commutes
with `p_𝔷` and with `d`. -/
theorem gaugePullback_mem_adCenterClosedForms (u : gaugeGroup G P IB IG) {k : ℕ}
    {η : adTensorialForms G P IB IG k} (hη : η ∈ adCenterClosedForms G P IB IG k) :
    gaugePullback u η ∈ adCenterClosedForms G P IB IG k := by
  obtain ⟨hp, hd⟩ := mem_adCenterClosedForms.1 hη
  refine mem_adCenterClosedForms.2 ⟨by rw [adCenterProjection_gaugePullback, hp], ?_⟩
  rw [coe_gaugePullback, SmoothForm.mextDerivₗ_mpullback, hd, map_zero]

/-- A gauge transformation maps exact central forms to exact central forms:
`Φ_u^* d (p_𝔷 ∘ b) = d (p_𝔷 ∘ Φ_u^* b)`. -/
theorem gaugePullback_mem_adCenterExactForms (u : gaugeGroup G P IB IG) {k : ℕ}
    {η : adTensorialForms G P IB IG k} (hη : η ∈ adCenterExactForms G P IB IG k) :
    gaugePullback u η ∈ adCenterExactForms G P IB IG k := by
  rcases k with _ | k
  · rw [adCenterExactForms_zero, Submodule.mem_bot] at hη ⊢
    rw [hη, map_zero]
  obtain ⟨b, hb⟩ := mem_adCenterExactForms.1 hη
  refine mem_adCenterExactForms.2 ⟨gaugePullback u b, ?_⟩
  rw [adCenterProjection_gaugePullback, coe_gaugePullback, SmoothForm.mextDerivₗ_mpullback, hb,
    coe_gaugePullback]

omit [FiniteDimensional ℝ EG] [CompactSpace G] in
/-- A submodule of tensorial forms mapped into itself by every gauge transformation contains
`Φ_u^* η` exactly when it contains `η`, since `Φ_u^*` has inverse `Φ_u⁻¹^*`. -/
private theorem gaugePullback_mem_iff {k : ℕ} {S : Submodule ℝ (adTensorialForms G P IB IG k)}
    (hS : ∀ (u : gaugeGroup G P IB IG) η, η ∈ S → gaugePullback u η ∈ S)
    (u : gaugeGroup G P IB IG) {η : adTensorialForms G P IB IG k} :
    gaugePullback u η ∈ S ↔ η ∈ S :=
  ⟨fun h ↦ by
    have h' := hS u⁻¹ _ h
    rwa [← gaugePullbackEquiv_symm_apply, ← gaugePullbackEquiv_apply,
      LinearEquiv.symm_apply_apply] at h',
    hS u η⟩

/-- A tensorial form is a closed central form exactly when its pullback by a gauge transformation
is. Not `@[simp]`: `simp` unfolds the membership with
`TauCeti.PrincipalBundle.mem_adCenterClosedForms`. -/
theorem gaugePullback_mem_adCenterClosedForms_iff (u : gaugeGroup G P IB IG) {k : ℕ}
    {η : adTensorialForms G P IB IG k} :
    gaugePullback u η ∈ adCenterClosedForms G P IB IG k ↔ η ∈ adCenterClosedForms G P IB IG k :=
  gaugePullback_mem_iff (fun u _ ↦ gaugePullback_mem_adCenterClosedForms u) u

/-- A tensorial form is an exact central form exactly when its pullback by a gauge transformation
is. -/
@[simp]
theorem gaugePullback_mem_adCenterExactForms_iff (u : gaugeGroup G P IB IG) {k : ℕ}
    {η : adTensorialForms G P IB IG k} :
    gaugePullback u η ∈ adCenterExactForms G P IB IG k ↔ η ∈ adCenterExactForms G P IB IG k :=
  gaugePullback_mem_iff (fun u _ ↦ gaugePullback_mem_adCenterExactForms u) u

/-- A gauge transformation maps the closed central forms onto themselves. -/
theorem map_gaugePullbackEquiv_adCenterClosedForms (u : gaugeGroup G P IB IG) (k : ℕ) :
    (adCenterClosedForms G P IB IG k).map
        (gaugePullbackEquiv (k := k) u : adTensorialForms G P IB IG k →ₗ[ℝ] _) =
      adCenterClosedForms G P IB IG k :=
  SetLike.ext fun η ↦ by
    rw [Submodule.mem_map_equiv, gaugePullbackEquiv_symm_apply,
      gaugePullback_mem_adCenterClosedForms_iff]

namespace adCenterCohomology

/-- The **action of a gauge transformation** `u` on `H^k(B; 𝔷_P)`, induced by the pullback along
`Φ_u : x ↦ x · u(x)`. On central values `Φ_u^*` acts pointwise by `Ad(u⁻¹)`, which depends only on
the connected component of `u`, so this action can be nontrivial when the structure group is
disconnected. -/
def gaugeEquiv (u : gaugeGroup G P IB IG) {k : ℕ} :
    adCenterCohomology G P IB IG k ≃ₗ[ℝ] adCenterCohomology G P IB IG k :=
  Submodule.Quotient.equiv _ _
    ((gaugePullbackEquiv u).ofSubmodules _ _ (map_gaugePullbackEquiv_adCenterClosedForms u k)) <| by
      ext ⟨η, hη⟩
      rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_comap,
        Submodule.subtype_apply, Submodule.subtype_apply, LinearEquiv.ofSubmodules_symm_apply,
        gaugePullbackEquiv_symm_apply, gaugePullback_mem_adCenterExactForms_iff]

@[simp]
theorem gaugeEquiv_mk (u : gaugeGroup G P IB IG) {k : ℕ} (η : adCenterClosedForms G P IB IG k) :
    gaugeEquiv u (mk G P IB IG k η) =
      mk G P IB IG k ⟨gaugePullback u η, gaugePullback_mem_adCenterClosedForms u η.property⟩ := by
  rw [mk_apply, mk_apply, gaugeEquiv, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  congr 1
  ext1
  simp

/-- The gauge transformations act on `H^k(B; 𝔷_P)` on the right: `Φ_{u v}^* = Φ_v^* ∘ Φ_u^*`. -/
theorem gaugeEquiv_mul (u v : gaugeGroup G P IB IG) {k : ℕ} :
    gaugeEquiv (k := k) (u * v) = (gaugeEquiv u).trans (gaugeEquiv v) := by
  refine LinearEquiv.toLinearMap_injective <| LinearMap.ext fun c ↦ ?_
  obtain ⟨η, rfl⟩ := mk_surjective k c
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, gaugeEquiv_mk, gaugePullback_mul,
    LinearMap.comp_apply]

/-- The identity gauge transformation acts trivially on `H^k(B; 𝔷_P)`. -/
@[simp]
theorem gaugeEquiv_one {k : ℕ} :
    gaugeEquiv (k := k) (1 : gaugeGroup G P IB IG) = LinearEquiv.refl ℝ _ := by
  refine LinearEquiv.toLinearMap_injective <| LinearMap.ext fun c ↦ ?_
  obtain ⟨η, rfl⟩ := mk_surjective k c
  simp only [LinearEquiv.coe_toLinearMap, gaugeEquiv_mk, gaugePullback_one, LinearMap.id_apply,
    LinearEquiv.refl_apply]

end adCenterCohomology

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
    η ∈ adCenterExactForms G P IB IG 2 ↔
      ∃ b : adTensorialForms G P IB IG 1,
        adCovariantExtDeriv hβ hA (adCenterProjection G P IB IG 1 b) = η := by
  simp only [mem_adCenterExactForms, Subtype.ext_iff, coe_adCovariantExtDeriv_adCenterProjection,
    coe_adCenterProjection]

/-- **The covariant derivatives `d_A b` have exact central part**, since
`p_𝔷 (d_A b) = d^𝔷 (p_𝔷 b)`: the image of `d_A` lies in the space of the two-forms with exact
central part, the direction of the central-curvature level. -/
theorem range_adCovariantExtDeriv_le_comap_adCenterExactForms (hA : IsConnectionForm A) :
    LinearMap.range (adCovariantExtDeriv (k := 1) hβ hA) ≤
      (adCenterExactForms G P IB IG 2).comap (adCenterProjection G P IB IG 2) := by
  rintro _ ⟨b, rfl⟩
  rw [Submodule.mem_comap, adCenterProjection_adCovariantExtDeriv,
    mem_adCenterExactForms_iff_adCovariantExtDeriv hβ hA]
  exact ⟨b, rfl⟩

omit [IB.Boundaryless] in
/-- The exact central one-forms are the covariant derivatives `d_A (p_𝔷 ξ)` of the sections of
`ad P` with central values, for any connection form `A`. -/
theorem mem_adCenterExactForms_iff_adCovariantDeriv (hA : IsConnectionForm A)
    {η : adTensorialForms G P IB IG 1} :
    η ∈ adCenterExactForms G P IB IG 1 ↔
      ∃ ξ : adTensorialForms G P IB IG 0,
        adCovariantDeriv hβ hA (adCenterProjection G P IB IG 0 ξ) = η := by
  simp only [mem_adCenterExactForms, Subtype.ext_iff,
    coe_adCovariantDeriv_adCenterProjection hβ hA]

/-- The closed central one-forms are the one-forms `b` with `d_A b = 0` and `p_𝔷 b = b`, for any
connection form `A`. -/
theorem mem_adCenterClosedForms_one_iff (hA : IsConnectionForm A)
    {b : adTensorialForms G P IB IG 1} :
    b ∈ adCenterClosedForms G P IB IG 1 ↔
      b ∈ LinearMap.ker (adCovariantExtDeriv (k := 1) hβ hA) ∧
        adCenterProjection G P IB IG 1 b = b := by
  rw [mem_adCenterClosedForms, and_comm, LinearMap.mem_ker]
  refine and_congr_left fun hp ↦ ?_
  have h := coe_adCovariantExtDeriv_adCenterProjection hβ hA b
  rw [← coe_adCenterProjection, hp] at h
  rw [← h, ZeroMemClass.coe_eq_zero]

/-- The central part of a one-form `b` with `d_A b = 0` is a closed central one-form. -/
theorem adCenterProjection_mem_adCenterClosedForms_one_of_mem_ker
    (hA : IsConnectionForm A) {b : adTensorialForms G P IB IG 1}
    (hb : b ∈ LinearMap.ker (adCovariantExtDeriv (k := 1) hβ hA)) :
    adCenterProjection G P IB IG 1 b ∈ adCenterClosedForms G P IB IG 1 :=
  (mem_adCenterClosedForms_one_iff hβ hA).2
    ⟨by rw [LinearMap.mem_ker, ← adCenterProjection_adCovariantExtDeriv, LinearMap.mem_ker.1 hb,
      map_zero], adCenterProjection_adCenterProjection b⟩

/-- The **central curvature** `F^𝔷_A = p_𝔷 ∘ F_A` of a connection form is a closed central
two-form. -/
theorem adCenterProjection_adCurvature_mem_adCenterClosedForms (hA : IsConnectionForm A) :
    adCenterProjection G P IB IG 2 (adCurvature hβ hA) ∈ adCenterClosedForms G P IB IG 2 :=
  mem_adCenterClosedForms.2 ⟨adCenterProjection_adCenterProjection _,
    mextDerivₗ_coe_adCenterProjection_adCurvature hβ hA⟩

/-- The **central curvature class** `[F^𝔷_A] ∈ H²(B; 𝔷_P)` of a connection form `A`: the class of
the central part of its curvature. It does not depend on `A`
(`TauCeti.PrincipalBundle.adCenterCurvatureClass_eq`). -/
def adCenterCurvatureClass (hA : IsConnectionForm A) : adCenterCohomology G P IB IG 2 :=
  adCenterCohomology.mk G P IB IG 2
    ⟨_, adCenterProjection_adCurvature_mem_adCenterClosedForms hβ hA⟩

theorem adCenterCurvatureClass_def (hA : IsConnectionForm A) :
    adCenterCurvatureClass hβ hA =
      adCenterCohomology.mk G P IB IG 2
        ⟨_, adCenterProjection_adCurvature_mem_adCenterClosedForms hβ hA⟩ :=
  (rfl)

/-- **The central curvature class does not depend on the connection**: `[F^𝔷_A] = [F^𝔷_A']` for
any two connection forms, since `F^𝔷_A = F^𝔷_A' + d^𝔷 (A - A')_𝔷`. It is an invariant of the
principal bundle. -/
theorem adCenterCurvatureClass_eq (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    adCenterCurvatureClass hβ hA = adCenterCurvatureClass hβ hA' := by
  rw [adCenterCurvatureClass_def, adCenterCurvatureClass_def, adCenterCohomology.mk_eq_mk_iff,
    mem_adCenterExactForms]
  refine ⟨⟨A - A', mem_adTensorialForms.2 (hA.isAdTensorialForm_sub hA')⟩, ?_⟩
  -- Unfold the coercions of the anonymous constructors, whose membership proofs mention the
  -- central curvatures and so block rewriting them.
  dsimp only
  rw [adCenterProjection_adCurvature_eq_add hβ hA hA', add_sub_cancel_left,
    coe_adCovariantExtDeriv_adCenterProjection, coe_adCenterProjection]

/-- **The central curvatures form an affine space modelled on the exact central two-forms.** A
tensorial two-form `η` satisfies `F^𝔷_A' = F^𝔷_A + η` for some connection form `A'` exactly when `η`
is an exact central two-form. -/
theorem exists_adCenterProjection_adCurvature_eq_add_iff (hA : IsConnectionForm A)
    {η : adTensorialForms G P IB IG 2} :
    (∃ (A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (hA' : IsConnectionForm A'),
        adCenterProjection G P IB IG 2 (adCurvature hβ hA') =
          adCenterProjection G P IB IG 2 (adCurvature hβ hA) + η) ↔
      η ∈ adCenterExactForms G P IB IG 2 := by
  rw [mem_adCenterExactForms_iff_adCovariantExtDeriv hβ hA]
  constructor
  · rintro ⟨A', hA', h⟩
    rw [adCenterProjection_adCurvature_eq_add hβ hA' hA, add_right_inj] at h
    exact ⟨_, h⟩
  · rintro ⟨b, rfl⟩
    refine ⟨A + (adCenterProjection G P IB IG 1 b : SmoothForm _ _ EG 1),
      hA.add_isAdTensorialForm (mem_adTensorialForms.1 (adCenterProjection G P IB IG 1 b).property),
      ?_⟩
    rw [adCenterProjection_adCurvature_add hβ hA, adCenterProjection_adCenterProjection]

/-- **The central curvature class is the obstruction to central flatness**: `[F^𝔷_A] = 0` exactly
when the bundle carries a connection form `A'` whose curvature has zero central part,
`F^𝔷_A' = 0`. If `F^𝔷_A = d^𝔷 (p_𝔷 b)`, then `A' = A - p_𝔷 b` is such a connection. -/
theorem adCenterCurvatureClass_eq_zero_iff (hA : IsConnectionForm A) :
    adCenterCurvatureClass hβ hA = 0 ↔
      ∃ (A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (hA' : IsConnectionForm A'),
        adCenterProjection G P IB IG 2 (adCurvature hβ hA') = 0 := by
  constructor
  · rw [adCenterCurvatureClass_def, adCenterCohomology.mk_eq_zero_iff, mem_adCenterExactForms]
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
        adCenterClosedForms G P IB IG 2) = 0 from Subtype.ext h, map_zero]

/-- **Flat connections force the central curvature class to vanish.** If the bundle carries a flat
connection form `A'`, then `[F^𝔷_A] = 0` for every connection form `A`. -/
theorem adCenterCurvatureClass_eq_zero_of_gaugeCurvature_eq_zero (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (hflat : gaugeCurvature β A' = 0) :
    adCenterCurvatureClass hβ hA = 0 :=
  (adCenterCurvatureClass_eq_zero_iff hβ hA).2
    ⟨A', hA', by rw [show adCurvature hβ hA' = 0 from
      Subtype.ext (by rw [coe_adCurvature, hflat, Submodule.coe_zero]), map_zero]⟩

/-- **For an abelian Lie algebra the central curvature class is the obstruction to flatness**: if
`𝔨` is abelian, for instance for a torus or for `O(2)`, the bundle carries a flat connection form
exactly when `[F^𝔷_A] = 0`. The whole curvature is then central. -/
theorem exists_isConnectionForm_gaugeCurvature_eq_zero_iff [IsLieAbelian (GroupLieAlgebra IG G)]
    (hA : IsConnectionForm A) :
    (∃ A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1,
        IsConnectionForm A' ∧ gaugeCurvature β A' = 0) ↔ adCenterCurvatureClass hβ hA = 0 := by
  refine ⟨fun ⟨_, hA', h⟩ ↦ adCenterCurvatureClass_eq_zero_of_gaugeCurvature_eq_zero hβ hA hA' h,
    fun h ↦ ?_⟩
  obtain ⟨A', hA', h'⟩ := (adCenterCurvatureClass_eq_zero_iff hβ hA).1 h
  rw [(adCenterProjection_adCurvature_eq_self_iff hβ hA').2 fun _ _ _ ↦
    (hβ _ _).trans
      (trivial_lie_zero (GroupLieAlgebra IG G) (GroupLieAlgebra IG G) _ _)] at h'
  exact ⟨A', hA', by rw [← coe_adCurvature hβ hA', h', Submodule.coe_zero]⟩

namespace adCenterCohomology

/-- **The central curvature class is gauge invariant**: every gauge transformation fixes
`[F^𝔷_A]`, since `F^𝔷_(Φ_u^* A) = Φ_u^* F^𝔷_A` and the class does not depend on the connection. -/
theorem gaugeEquiv_adCenterCurvatureClass (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) :
    gaugeEquiv u (adCenterCurvatureClass hβ hA) = adCenterCurvatureClass hβ hA := by
  rw [adCenterCurvatureClass_def, gaugeEquiv_mk]
  refine Eq.trans ?_ (adCenterCurvatureClass_eq hβ (hA.mpullback_gaugeMap u.property) hA)
  rw [adCenterCurvatureClass_def]
  congr 1
  ext1
  exact (adCenterProjection_adCurvature_mpullback_gaugeMap hβ hA u).symm

end adCenterCohomology

end Connection

/-! ### Comparison with the real classes of `Ad`-invariant linear forms -/

section Pairing

variable [PrincipalBundle G P] [IB.Boundaryless] [IG.Boundaryless] {L : EG →L[ℝ] ℝ}
  (hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X)

/-- The descended pairing of an exact central form `d (p_𝔷 ∘ b)` with `L` is the exact form
`d ⟨L, p_𝔷 ∘ b⟩_B` on the base. -/
theorem descendedPairing_mem_exactForms {k : ℕ} {η : adTensorialForms G P IB IG k}
    (hη : η ∈ adCenterExactForms G P IB IG k) :
    PrincipalBundle.descendedPairing hL η ∈ exactForms IB B k := by
  rcases k with _ | k
  · rw [adCenterExactForms_zero, Submodule.mem_bot] at hη
    rw [hη, map_zero]
    exact zero_mem _
  obtain ⟨b, hb⟩ := mem_adCenterExactForms.1 hη
  rw [descendedPairing_eq_mextDerivₗ hb.symm, exactForms_succ]
  exact LinearMap.mem_range_self _ _

namespace adCenterCohomology

/-- The **real class of an `Ad`-invariant linear form** on `H^k(B; 𝔷_P)`: the linear map
`H^k(B; 𝔷_P) → H^k(B)`, `[η] ↦ [⟨L, η⟩_B]`, induced by the descended pairing with a real linear
form `L` on the Lie algebra invariant under the adjoint action
(`TauCeti.PrincipalBundle.descendedPairing`). -/
def descendedPairing {k : ℕ} : adCenterCohomology G P IB IG k →ₗ[ℝ] deRhamCohomology IB B k :=
  Submodule.liftQ _ (deRhamCohomology.mk IB k ∘ₗ
    (PrincipalBundle.descendedPairing hL ∘ₗ (adCenterClosedForms G P IB IG k).subtype).codRestrict _
      fun η ↦ (isClosed_descendedPairing (hL := hL)
        (mem_adCenterClosedForms.1 η.property).2).mem_closedForms)
    fun _ hη ↦ LinearMap.mem_ker.2 <|
      (deRhamCohomology.mk_eq_zero_iff IB k _).2 (descendedPairing_mem_exactForms hL hη)

@[simp]
theorem descendedPairing_mk {k : ℕ} (η : adCenterClosedForms G P IB IG k) :
    descendedPairing hL (mk G P IB IG k η) =
      deRhamCohomology.mk IB k
        ⟨PrincipalBundle.descendedPairing hL (η : adTensorialForms G P IB IG k),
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

end adCenterCohomology

end Pairing

end TauCeti.PrincipalBundle
