/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Equiv.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative
import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Bianchi

/-!
# The deformation complex of a connection with central curvature

Let `A` be a connection form on a smooth principal `G`-bundle `P → B`, with Lie algebra `𝔤` and
bracket `β`. Its covariant derivatives act on the tensorial forms of type `Ad`, the forms on `B`
with values in the adjoint bundle `ad P`:
`Ω⁰(B; ad P) → Ω¹(B; ad P) → Ω²(B; ad P)`, `ξ ↦ d_A ξ`, `b ↦ d_A b`
(`TauCeti.PrincipalBundle.adCovariantDeriv`, `TauCeti.PrincipalBundle.adCovariantExtDeriv`).
This file shows that they form a complex exactly as far as the curvature allows, and that the
gauge group acts on it.

* **The square of the covariant derivative is the curvature.** `d_A (d_A ξ) = [F_A, ξ]` on
  tensorial zero-forms (`TauCeti.PrincipalBundle.adCovariantExtDeriv_adCovariantDeriv`), the
  descent of `TauCeti.gaugeCovariantExtDeriv_gaugeCovariantDeriv` from the total space. So when the
  curvature is central, meaning that every bracket `[F_A(v, w), z]` vanishes, and in particular for
  a flat connection, the composite vanishes
  (`TauCeti.PrincipalBundle.adCovariantExtDeriv_comp_adCovariantDeriv`) and
  `Ω⁰ → Ω¹ → Ω²` is a complex, the *deformation complex* of `A`. Its degree-zero cohomology is the
  kernel of `d_A`, the parallel sections of `ad P`, which is the Lie algebra of the stabilizer of
  `A` in the gauge group; its first cohomology
  `H¹_A(B; ad P) = ker (d_A : Ω¹ → Ω²) / im (d_A : Ω⁰ → Ω¹)`
  (`TauCeti.PrincipalBundle.adCohomologyOne`) is the space of first-order deformations of `A`
  among the connections with the same curvature, the velocities `b` with
  `d/dt F_(A + t b) = d_A b = 0` at `t = 0` (`TauCeti.PrincipalBundle.adCurvature_add_smul`), modulo
  the tangent space `im d_A` of the gauge orbit. Central curvature is what is needed for the
  connection induced on `ad P` to be flat.
* **Gauge naturality.** For a gauge transformation `u`, pulling back along its automorphism
  `Φ_u : x ↦ x · u(x)` intertwines the covariant derivatives of `A` and of `Φ_u^* A`:
  `Φ_u^* (d_A η) = d_(Φ_u^* A) (Φ_u^* η)`
  (`TauCeti.PrincipalBundle.gaugePullback_adCovariantDeriv`,
  `TauCeti.PrincipalBundle.gaugePullback_adCovariantExtDeriv`). Hence `Φ_u^*` carries the kernels
  and images of the covariant derivatives of `A` onto those of `Φ_u^* A`, and induces a linear
  isomorphism `H¹_A ≃ H¹_(Φ_u^* A)`
  (`TauCeti.PrincipalBundle.adCohomologyOne.gaugeEquiv`).

## Main definitions

* `TauCeti.PrincipalBundle.adCohomologyOne hβ hA`: the first cohomology `H¹_A(B; ad P)` of the
  deformation complex, the closed tensorial one-forms modulo the covariant derivatives of
  tensorial zero-forms.
* `TauCeti.PrincipalBundle.adCohomologyOne.mk hβ hA`: the class of a closed tensorial one-form.
* `TauCeti.PrincipalBundle.adCohomologyOne.gaugeEquiv hA u`: the isomorphism of first cohomologies
  induced by a gauge transformation.

## Main results

* `TauCeti.PrincipalBundle.adCovariantExtDeriv_adCovariantDeriv`: `d_A (d_A ξ) = [F_A, ξ]`.
* `TauCeti.PrincipalBundle.adCovariantExtDeriv_comp_adCovariantDeriv`: `d_A ∘ d_A = 0` for a
  connection with central curvature.
* `TauCeti.PrincipalBundle.gaugePullback_adCovariantDeriv`,
  `TauCeti.PrincipalBundle.gaugePullback_adCovariantExtDeriv`: gauge naturality of the covariant
  derivatives.
* `TauCeti.PrincipalBundle.map_gaugePullbackEquiv_ker_adCovariantDeriv`,
  `TauCeti.PrincipalBundle.map_gaugePullbackEquiv_ker_adCovariantExtDeriv`,
  `TauCeti.PrincipalBundle.map_gaugePullbackEquiv_range_adCovariantDeriv`: a gauge
  transformation maps the parallel sections, the closed one-forms and the exact one-forms of `A`
  onto those of `Φ_u^* A`.
* `TauCeti.PrincipalBundle.mem_comap_range_adCovariantDeriv_iff` and
  `TauCeti.PrincipalBundle.adCohomologyOne.mk_eq_zero_iff`: a closed one-form lies in the
  quotiented submodule, equivalently has zero class, exactly when it is `d_A ξ` for a section `ξ`
  of `ad P`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (the deformation complex of a flat connection).
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces*, Duke Math. J. 80
  (1995), §1.2 (the cohomology `H^*_A(Σ; ad P)` of a flat connection on a surface).
* I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, Theorem 11.15 (`d_∇² = ρ_*(F) ∧ ·`).
-/

public section

noncomputable section

open Bundle Function Manifold
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-! ### The square of the covariant derivative -/

/-- **The square of the covariant derivative is the curvature**: for a connection form `A` and a
tensorial zero-form `ξ`, a section of the adjoint bundle, `d_A (d_A ξ) = [F_A, ξ]`. -/
theorem adCovariantExtDeriv_adCovariantDeriv (hA : IsConnectionForm A)
    (ξ : adTensorialForms G P IB IG 0) :
    adCovariantExtDeriv hβ hA (adCovariantDeriv hβ hA ξ) = adBracket hβ (adCurvature hβ hA) ξ := by
  refine Subtype.ext ?_
  rw [coe_adCovariantExtDeriv, coe_adCovariantDeriv, coe_adBracket, coe_adCurvature]
  exact gaugeCovariantExtDeriv_gaugeCovariantDeriv β (Lie.skew_of_eq_lie hβ)
    (Lie.leibniz_of_eq_lie hβ) A ξ

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [FiniteDimensional ℝ EG] [IB.Boundaryless]
  [IG.Boundaryless] in
/-- **A flat connection has central curvature**: if `F_A = 0`, every bracket `[F_A(v, w), z]`
vanishes. -/
theorem gaugeCurvature_bracket_eq_zero_of_gaugeCurvature_eq_zero (hF : gaugeCurvature β A = 0)
    (x : ManifoldTotalSpace G P) (v : Fin 2 → TangentSpace (IB.prod IG) x) (z : EG) :
    β ((gaugeCurvature β A).val x v) z = 0 := by
  simp [hF]

/-- **The deformation complex of a connection with central curvature**: if every bracket
`[F_A(v, w), z]` vanishes, in particular if `F_A = 0`, then `d_A ∘ d_A = 0` on the sections of the
adjoint bundle. -/
theorem adCovariantExtDeriv_comp_adCovariantDeriv (hA : IsConnectionForm A)
    (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0) :
    adCovariantExtDeriv hβ hA ∘ₗ adCovariantDeriv hβ hA = 0 := by
  refine LinearMap.ext fun ξ ↦ Subtype.ext (SmoothBundleForm.ext fun x v ↦ ?_)
  rw [LinearMap.comp_apply, adCovariantExtDeriv_adCovariantDeriv, coe_adBracket, coe_adCurvature]
  exact (SmoothForm.wedgeWith_apply_zero_right β _ _ x v).trans (hF x v _)

/-- For a connection with central curvature, in particular for a flat one, the covariant derivative
of a section of the adjoint bundle is closed: `d_A (d_A ξ) = 0`. -/
theorem adCovariantDeriv_mem_ker_adCovariantExtDeriv (hA : IsConnectionForm A)
    (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0) (ξ : adTensorialForms G P IB IG 0) :
    adCovariantDeriv hβ hA ξ ∈ LinearMap.ker (adCovariantExtDeriv hβ hA) :=
  LinearMap.mem_ker.2 (LinearMap.congr_fun (adCovariantExtDeriv_comp_adCovariantDeriv hβ hA hF) ξ)

/-- For a connection with central curvature, in particular for a flat one, the exact tensorial
one-forms are closed: `im d_A ≤ ker d_A`. -/
theorem range_adCovariantDeriv_le_ker_adCovariantExtDeriv (hA : IsConnectionForm A)
    (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0) :
    LinearMap.range (adCovariantDeriv hβ hA) ≤ LinearMap.ker (adCovariantExtDeriv hβ hA) :=
  LinearMap.range_le_ker_iff.2 (adCovariantExtDeriv_comp_adCovariantDeriv hβ hA hF)

/-! ### Gauge naturality -/

section Gauge

omit [IB.Boundaryless] in
/-- **The covariant derivative is gauge natural**: `Φ_u^* (d_A ξ) = d_(Φ_u^* A) (Φ_u^* ξ)` for a
section `ξ` of the adjoint bundle. -/
theorem gaugePullback_adCovariantDeriv (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG)
    (ξ : adTensorialForms G P IB IG 0) :
    gaugePullback u (adCovariantDeriv hβ hA ξ) =
      adCovariantDeriv hβ (hA.mpullback_gaugeMap u.property) (gaugePullback u ξ) :=
  Subtype.ext <| by
    rw [coe_gaugePullback, coe_adCovariantDeriv, coe_adCovariantDeriv, coe_gaugePullback]
    exact mpullback_gaugeCovariantDeriv β _ _ A ξ

/-- **The covariant exterior derivative is gauge natural**:
`Φ_u^* (d_A b) = d_(Φ_u^* A) (Φ_u^* b)` for a tensorial one-form `b`. -/
theorem gaugePullback_adCovariantExtDeriv (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG)
    (b : adTensorialForms G P IB IG 1) :
    gaugePullback u (adCovariantExtDeriv hβ hA b) =
      adCovariantExtDeriv hβ (hA.mpullback_gaugeMap u.property) (gaugePullback u b) :=
  Subtype.ext <| by
    rw [coe_gaugePullback, coe_adCovariantExtDeriv, coe_adCovariantExtDeriv, coe_gaugePullback]
    exact mpullback_gaugeCovariantExtDeriv β _ _ A b

omit [IB.Boundaryless] in
/-- A gauge transformation maps a parallel section of the adjoint bundle for `A` to a parallel one
for `Φ_u^* A`: if `d_A ξ = 0`, then `d_(Φ_u^* A) (Φ_u^* ξ) = Φ_u^* (d_A ξ) = 0`. -/
theorem gaugePullback_mem_ker_adCovariantDeriv (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) {ξ : adTensorialForms G P IB IG 0}
    (hξ : ξ ∈ LinearMap.ker (adCovariantDeriv hβ hA)) :
    gaugePullback u ξ ∈ LinearMap.ker (adCovariantDeriv hβ (hA.mpullback_gaugeMap u.property)) := by
  rw [LinearMap.mem_ker, ← gaugePullback_adCovariantDeriv hβ hA, LinearMap.mem_ker.1 hξ, map_zero]

/-- A gauge transformation maps a closed tensorial one-form for `A` to a closed one for
`Φ_u^* A`: if `d_A b = 0`, then `d_(Φ_u^* A) (Φ_u^* b) = Φ_u^* (d_A b) = 0`. -/
theorem gaugePullback_mem_ker_adCovariantExtDeriv (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) {b : adTensorialForms G P IB IG 1}
    (hb : b ∈ LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    gaugePullback u b ∈
      LinearMap.ker (adCovariantExtDeriv hβ (hA.mpullback_gaugeMap u.property)) := by
  rw [LinearMap.mem_ker, ← gaugePullback_adCovariantExtDeriv hβ hA, LinearMap.mem_ker.1 hb,
    map_zero]

omit [IB.Boundaryless] in
/-- A gauge transformation maps the parallel sections of the adjoint bundle for `A`, the kernel
of `d_A`, onto those for `Φ_u^* A`. -/
theorem map_gaugePullbackEquiv_ker_adCovariantDeriv (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) :
    (LinearMap.ker (adCovariantDeriv hβ hA)).map
        (gaugePullbackEquiv (k := 0) u : adTensorialForms G P IB IG 0 →ₗ[ℝ] _) =
      LinearMap.ker (adCovariantDeriv hβ (hA.mpullback_gaugeMap u.property)) :=
  LinearEquiv.map_ker_of_intertwine _ (gaugePullbackEquiv u) _ _ fun η ↦ by
    rw [gaugePullbackEquiv_apply, gaugePullbackEquiv_apply, gaugePullback_adCovariantDeriv]

/-- A gauge transformation maps the closed tensorial one-forms for `A`, the kernel of `d_A`, onto
those for `Φ_u^* A`. -/
theorem map_gaugePullbackEquiv_ker_adCovariantExtDeriv (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) :
    (LinearMap.ker (adCovariantExtDeriv hβ hA)).map
        (gaugePullbackEquiv (k := 1) u : adTensorialForms G P IB IG 1 →ₗ[ℝ] _) =
      LinearMap.ker (adCovariantExtDeriv hβ (hA.mpullback_gaugeMap u.property)) :=
  LinearEquiv.map_ker_of_intertwine _ (gaugePullbackEquiv u) _ _ fun η ↦ by
    rw [gaugePullbackEquiv_apply, gaugePullbackEquiv_apply, gaugePullback_adCovariantExtDeriv]

omit [IB.Boundaryless] in
/-- A gauge transformation maps the exact tensorial one-forms for `A`, the image of `d_A`, onto
those for `Φ_u^* A`. -/
theorem map_gaugePullbackEquiv_range_adCovariantDeriv (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) :
    (LinearMap.range (adCovariantDeriv hβ hA)).map
        (gaugePullbackEquiv (k := 1) u : adTensorialForms G P IB IG 1 →ₗ[ℝ] _) =
      LinearMap.range (adCovariantDeriv hβ (hA.mpullback_gaugeMap u.property)) :=
  LinearEquiv.map_range_of_intertwine (gaugePullbackEquiv u) _ _ _ fun ξ ↦ by
    rw [gaugePullbackEquiv_apply, gaugePullbackEquiv_apply, gaugePullback_adCovariantDeriv]

end Gauge

/-! ### The first cohomology -/

/-- The **first cohomology** `H¹_A(B; ad P)` of the deformation complex of a connection form `A`:
the tensorial one-forms `b` with `d_A b = 0` modulo the covariant derivatives `d_A ξ` of
tensorial zero-forms. For a connection with central curvature the second are among the first
(`TauCeti.PrincipalBundle.range_adCovariantDeriv_le_ker_adCovariantExtDeriv`), and this is the
space of first-order deformations of `A` among the connections with the curvature of `A` modulo the
infinitesimal gauge action. -/
abbrev adCohomologyOne (hA : IsConnectionForm A) : Type _ :=
  LinearMap.ker (adCovariantExtDeriv hβ hA) ⧸
    (LinearMap.range (adCovariantDeriv hβ hA)).comap
      (LinearMap.ker (adCovariantExtDeriv hβ hA)).subtype

/-- A closed tensorial one-form `b` lies in the submodule quotiented out by
`TauCeti.PrincipalBundle.adCohomologyOne` exactly when it is the covariant derivative `d_A ξ` of
a section `ξ` of the adjoint bundle. -/
theorem mem_comap_range_adCovariantDeriv_iff (hA : IsConnectionForm A)
    {b : LinearMap.ker (adCovariantExtDeriv hβ hA)} :
    b ∈ (LinearMap.range (adCovariantDeriv hβ hA)).comap
        (LinearMap.ker (adCovariantExtDeriv hβ hA)).subtype ↔
      ∃ ξ, adCovariantDeriv hβ hA ξ = b := by
  rw [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_range]

/-- The additive group structure of `H¹_A(B; ad P)`, the one of a quotient module. Recorded as an
instance because finding it through the quotient of the kernel exhausts the typeclass budget. -/
instance (hA : IsConnectionForm A) : AddCommGroup (adCohomologyOne hβ hA) :=
  Submodule.Quotient.addCommGroup _

/-- The real vector space structure of `H¹_A(B; ad P)`, the one of a quotient module. -/
instance (hA : IsConnectionForm A) : Module ℝ (adCohomologyOne hβ hA) :=
  Submodule.Quotient.module _

namespace adCohomologyOne

/-- The **class** in `H¹_A(B; ad P)` of a tensorial one-form `b` with `d_A b = 0`. -/
def mk (hA : IsConnectionForm A) :
    LinearMap.ker (adCovariantExtDeriv hβ hA) →ₗ[ℝ] adCohomologyOne hβ hA :=
  Submodule.mkQ _

theorem mk_apply (hA : IsConnectionForm A) (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    mk hβ hA b = Submodule.Quotient.mk b :=
  (rfl)

/-- Every class in `H¹_A(B; ad P)` is represented by a closed tensorial one-form. -/
theorem mk_surjective (hA : IsConnectionForm A) : Surjective (mk hβ hA) :=
  Submodule.mkQ_surjective _

/-- A closed tensorial one-form has zero class exactly when it is the covariant derivative `d_A ξ`
of a section `ξ` of the adjoint bundle. -/
@[simp]
theorem mk_eq_zero_iff (hA : IsConnectionForm A) (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    mk hβ hA b = 0 ↔ ∃ ξ, adCovariantDeriv hβ hA ξ = b := by
  rw [mk_apply, Submodule.Quotient.mk_eq_zero, mem_comap_range_adCovariantDeriv_iff]

/-- For a connection with central curvature, in particular for a flat one, the class of a covariant
derivative `d_A ξ` is zero. -/
theorem mk_adCovariantDeriv (hA : IsConnectionForm A)
    (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0) (ξ : adTensorialForms G P IB IG 0) :
    mk hβ hA ⟨adCovariantDeriv hβ hA ξ, adCovariantDeriv_mem_ker_adCovariantExtDeriv hβ hA hF ξ⟩ =
      0 :=
  (mk_eq_zero_iff hβ hA _).2 ⟨ξ, rfl⟩

/-- Two closed tensorial one-forms have the same class exactly when they differ by a covariant
derivative `d_A ξ`. -/
theorem mk_eq_mk_iff (hA : IsConnectionForm A) (a b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    mk hβ hA a = mk hβ hA b ↔
      ∃ ξ, adCovariantDeriv hβ hA ξ = (a : adTensorialForms G P IB IG 1) - b := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, Submodule.coe_sub]

/-- The **isomorphism of first cohomologies induced by a gauge transformation** `u`: pulling back
along `Φ_u` maps `H¹_A(B; ad P)` isomorphically onto `H¹_(Φ_u^* A)(B; ad P)`. -/
def gaugeEquiv (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG) :
    adCohomologyOne hβ hA ≃ₗ[ℝ] adCohomologyOne hβ (hA.mpullback_gaugeMap u.property) :=
  Submodule.Quotient.equiv _ _
    ((gaugePullbackEquiv u).ofSubmodules _ _
      (map_gaugePullbackEquiv_ker_adCovariantExtDeriv hβ hA u)) <| by
      ext ⟨η, hη⟩
      rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_comap,
        Submodule.subtype_apply, Submodule.subtype_apply, LinearEquiv.ofSubmodules_symm_apply,
        ← map_gaugePullbackEquiv_range_adCovariantDeriv hβ hA u, Submodule.mem_map_equiv]

@[simp]
theorem gaugeEquiv_mk (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG)
    (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    gaugeEquiv hβ hA u (mk hβ hA b) =
      mk hβ (hA.mpullback_gaugeMap u.property)
        ⟨gaugePullback u b, gaugePullback_mem_ker_adCovariantExtDeriv hβ hA u b.property⟩ := by
  rw [mk_apply, mk_apply, gaugeEquiv, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  congr 1
  ext1
  simp

end adCohomologyOne

end TauCeti.PrincipalBundle
