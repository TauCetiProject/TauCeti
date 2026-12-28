/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.TrivialCoefficients
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.SecondCohomology.Basic
public import TauCeti.LinearAlgebra.Projection

/-!
# The central part of the cohomology of a connection

Let `P → B` be a smooth principal `K`-bundle whose structure group `K` is a compact Lie group,
possibly disconnected, with Lie algebra `𝔨 = 𝔷 ⊕ 𝔨_ss`, where `𝔷` is the centre and
`𝔨_ss = [𝔨, 𝔨]` the derived algebra, and let `A` be a connection form on `P`, flat or not. The
projection `p_𝔷` onto the centre commutes with the covariant derivatives of `ad P`, and on forms
with central values these are the exterior derivative, for every connection. This file splits the
central part off the cohomology of the deformation sequence
`Ω⁰(B; ad P) → Ω¹(B; ad P) → Ω²(B; ad P)` of `A`, whose maps are the covariant derivatives `d_A`.
This sequence is a complex exactly when the connection induced on `ad P` is flat, for instance when
`F_A` is central, since `d_A ∘ d_A` is the bracket with `F_A`. For every `A`, `H¹_A` is defined as
the kernel of `d_A` on one-forms modulo the image of `d_A` on sections, and `H²_A` as the cokernel
of `d_A : Ω¹(B; ad P) → Ω²(B; ad P)`.

* **The first cohomology splits.** The central part `[b] ↦ [p_𝔷 b]` is a surjective linear map
  `H¹_A(B; ad P) → H¹(B; 𝔷_P)` onto the cohomology of the flat bundle `𝔷_P = P ×_Ad 𝔷`
  (`TauCeti.PrincipalBundle.adCohomologyOne.centerClass`), with section the inclusion of the
  closed central forms (`TauCeti.PrincipalBundle.adCohomologyOne.ofCenter`). Its kernel is the
  space `H¹_A(𝔨_ss, P)` of the classes of the closed one-forms with values in the derived algebra
  (`TauCeti.PrincipalBundle.adDerivedCohomologyOne`,
  `TauCeti.PrincipalBundle.mem_adDerivedCohomologyOne_iff`), so
  `H¹_A(B; ad P) ≃ H¹(B; 𝔷_P) × H¹_A(𝔨_ss, P)`
  (`TauCeti.PrincipalBundle.adCohomologyOneEquivProd`). A one-form with values in the derived
  algebra which is the covariant derivative of a section is the covariant derivative of a section
  with values in the derived algebra
  (`TauCeti.PrincipalBundle.exists_adCovariantDeriv_eq_of_adCenterProjection_eq_zero`). So, for
  every `A`, `H¹_A(𝔨_ss, P)` is the space of the `d_A`-closed one-forms with values in `𝔨_ss`
  modulo the covariant derivatives `d_A ζ` of the sections `ζ` with values in `𝔨_ss`; when the
  sequence is a complex, this is the cohomology of its subcomplex of forms with values in `𝔨_ss`.
* **The central part of the second cohomology.** The central part of `d_A b` is always exact, so
  the inclusion of the closed central two-forms induces an injection
  `H²(B; 𝔷_P) → H²_A(B; ad P)` (`TauCeti.PrincipalBundle.adCohomologyTwo.ofCenter`).

The first summand `H¹(B; 𝔷_P)` does not depend on `A`. It is the space of the first-order
deformations of `A` in the central directions, which stay in the deformation problem unless they
are removed by extra data, such as a fixed determinant connection for `K = U(n)`. The image of
`H²(B; 𝔷_P)` is the part of the cokernel of the linearised curvature which is there for every
connection: if `H²(B; 𝔷_P) ≠ 0`, no connection has a surjective linearised curvature
`d_A : Ω¹(B; ad P) → Ω²(B; ad P)`
(`TauCeti.PrincipalBundle.range_adCovariantExtDeriv_ne_top`). This is why the curvature near a
connection with fixed central curvature is regular only relative to an affine space of central
curvatures.

## Main definitions

* `TauCeti.PrincipalBundle.adCohomologyOne.centerClass`: the central part
  `H¹_A(B; ad P) → H¹(B; 𝔷_P)`.
* `TauCeti.PrincipalBundle.adDerivedCohomologyOne`: the space `H¹_A(𝔨_ss, P)`.
* `TauCeti.PrincipalBundle.adCohomologyOneEquivProd`: the splitting
  `H¹_A(B; ad P) ≃ H¹(B; 𝔷_P) × H¹_A(𝔨_ss, P)`.
* `TauCeti.PrincipalBundle.adCohomologyTwo.ofCenter`: the injection
  `H²(B; 𝔷_P) → H²_A(B; ad P)`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §6 (the splitting `𝔨 = 𝔷 ⊕ [𝔨, 𝔨]` and
  connections with central curvature).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2 (the cohomology
  `H^*_A(Σ; ad P)` of a central connection).
-/

public section

noncomputable section

open Bundle Function Manifold Module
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
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [IB.Boundaryless] [IG.Boundaryless]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)

/-! ### The central part of the first cohomology -/

namespace adCohomologyOne

/-- The class in `H¹(B; 𝔷_P)` of the central part of a one-form `b` with `d_A b = 0`. -/
private def kerCenterClass :
    LinearMap.ker (adCovariantExtDeriv (k := 1) hβ hA) →ₗ[ℝ] adCenterCohomology G P IB IG 1 :=
  adCenterCohomology.mk G P IB IG 1 ∘ₗ (adCenterProjection G P IB IG 1).restrict
    fun _ hb ↦ adCenterProjection_mem_adCenterClosedForms_one_of_mem_ker hβ hA hb

/-- The **central part** `H¹_A(B; ad P) → H¹(B; 𝔷_P)`, `[b] ↦ [p_𝔷 b]`, of the first cohomology of
a connection form `A`. -/
def centerClass : adCohomologyOne hβ hA →ₗ[ℝ] adCenterCohomology G P IB IG 1 :=
  Submodule.liftQ _ (kerCenterClass hβ hA) fun b hb ↦ by
    obtain ⟨ξ, hξ⟩ := (mem_comap_range_adCovariantDeriv_iff hβ hA).1 hb
    refine LinearMap.mem_ker.2 ((adCenterCohomology.mk_eq_zero_iff _).2 ?_)
    exact (mem_adCenterExactForms_iff_adCovariantDeriv hβ hA).2
      ⟨ξ, by rw [← adCenterProjection_adCovariantDeriv, hξ, LinearMap.restrict_apply]⟩

@[simp]
theorem centerClass_mk (b : LinearMap.ker (adCovariantExtDeriv (k := 1) hβ hA)) :
    centerClass hβ hA (mk hβ hA b) =
      adCenterCohomology.mk G P IB IG 1 ⟨adCenterProjection G P IB IG 1 b,
        adCenterProjection_mem_adCenterClosedForms_one_of_mem_ker hβ hA b.property⟩ := by
  rw [centerClass, mk_apply]
  exact Submodule.liftQ_apply _ _ _

/-- The **inclusion of the central part** `H¹(B; 𝔷_P) → H¹_A(B; ad P)`, `[η] ↦ [η]`: a closed
central one-form `η` satisfies `d_A η = 0`, and an exact one is `d_A (p_𝔷 ξ)`. -/
def ofCenter : adCenterCohomology G P IB IG 1 →ₗ[ℝ] adCohomologyOne hβ hA :=
  Submodule.liftQ _ (mk hβ hA ∘ₗ Submodule.inclusion fun _ hη ↦
      ((mem_adCenterClosedForms_one_iff hβ hA).1 hη).1) fun η hη ↦ by
    obtain ⟨ξ, hξ⟩ := (mem_adCenterExactForms_iff_adCovariantDeriv hβ hA).1 hη
    exact LinearMap.mem_ker.2 ((mk_eq_zero_iff hβ hA _).2 ⟨_, hξ⟩)

@[simp]
theorem ofCenter_mk (η : adCenterClosedForms G P IB IG 1) :
    ofCenter hβ hA (adCenterCohomology.mk G P IB IG 1 η) =
      mk hβ hA ⟨η, ((mem_adCenterClosedForms_one_iff hβ hA).1 η.property).1⟩ := by
  rw [ofCenter, adCenterCohomology.mk_apply]
  exact Submodule.liftQ_apply _ _ _

/-- The central part of the class of a closed central one-form is its class. -/
@[simp]
theorem centerClass_ofCenter (c : adCenterCohomology G P IB IG 1) :
    centerClass hβ hA (ofCenter hβ hA c) = c := by
  obtain ⟨η, rfl⟩ := adCenterCohomology.mk_surjective 1 c
  rw [ofCenter_mk, centerClass_mk]
  congr 1
  exact Subtype.ext (mem_adCenterClosedForms.1 η.property).1

/-- Every class in `H¹(B; 𝔷_P)` is the central part of a class in `H¹_A(B; ad P)`. -/
theorem centerClass_surjective : Surjective (centerClass hβ hA) :=
  fun c ↦ ⟨_, centerClass_ofCenter hβ hA c⟩

/-- `H¹(B; 𝔷_P)` embeds in `H¹_A(B; ad P)`. -/
theorem ofCenter_injective : Injective (ofCenter hβ hA) :=
  LeftInverse.injective (centerClass_ofCenter hβ hA)

end adCohomologyOne

/-! ### The splitting of the first cohomology -/

/-- The space `H¹_A(𝔨_ss, P)`: the classes in `H¹_A(B; ad P)` with zero central part. They are the
classes of the one-forms `b` with `d_A b = 0` and with values in the derived algebra
`𝔨_ss = [𝔨, 𝔨]` (`TauCeti.PrincipalBundle.mem_adDerivedCohomologyOne_iff`). -/
def adDerivedCohomologyOne : Submodule ℝ (adCohomologyOne hβ hA) :=
  LinearMap.ker (adCohomologyOne.centerClass hβ hA)

@[simp]
theorem mem_adDerivedCohomologyOne_iff_centerClass_eq_zero {c : adCohomologyOne hβ hA} :
    c ∈ adDerivedCohomologyOne hβ hA ↔ adCohomologyOne.centerClass hβ hA c = 0 :=
  LinearMap.mem_ker

/-- The class of a closed one-form `b` lies in `H¹_A(𝔨_ss, P)` exactly when the central part of `b`
is the covariant derivative of a central section. -/
theorem adCohomologyOne.mk_mem_adDerivedCohomologyOne_iff
    {b : LinearMap.ker (adCovariantExtDeriv hβ hA)} :
    adCohomologyOne.mk hβ hA b ∈ adDerivedCohomologyOne hβ hA ↔
      ∃ ξ, adCovariantDeriv hβ hA (adCenterProjection G P IB IG 0 ξ) =
        adCenterProjection G P IB IG 1 b := by
  rw [mem_adDerivedCohomologyOne_iff_centerClass_eq_zero, adCohomologyOne.centerClass_mk,
    adCenterCohomology.mk_eq_zero_iff, mem_adCenterExactForms_iff_adCovariantDeriv hβ hA]

/-- **`H¹_A(𝔨_ss, P)` consists of the classes of the closed one-forms with values in the derived
algebra**, the one-forms `b` with `d_A b = 0` and `p_𝔷 b = 0`
(`TauCeti.PrincipalBundle.adCenterProjection_eq_zero_iff`). -/
theorem mem_adDerivedCohomologyOne_iff {c : adCohomologyOne hβ hA} :
    c ∈ adDerivedCohomologyOne hβ hA ↔
      ∃ b : LinearMap.ker (adCovariantExtDeriv (k := 1) hβ hA),
        adCenterProjection G P IB IG 1 b = 0 ∧ adCohomologyOne.mk hβ hA b = c := by
  constructor
  · obtain ⟨b, rfl⟩ := adCohomologyOne.mk_surjective hβ hA c
    rw [adCohomologyOne.mk_mem_adDerivedCohomologyOne_iff]
    rintro ⟨ξ, hξ⟩
    -- `p_𝔷 b = d_A (p_𝔷 ξ)`, so `b - p_𝔷 b` represents the class of `b`.
    have hb := ((mem_adCenterClosedForms_one_iff hβ hA).1
      (adCenterProjection_mem_adCenterClosedForms_one_of_mem_ker hβ hA b.property)).1
    refine ⟨b - ⟨_, hb⟩, ?_, ?_⟩
    · rw [Submodule.coe_sub, map_sub, adCenterProjection_adCenterProjection, sub_self]
    · rw [map_sub, sub_eq_self, adCohomologyOne.mk_eq_zero_iff]
      exact ⟨_, hξ⟩
  · rintro ⟨b, hb, rfl⟩
    exact (adCohomologyOne.mk_mem_adDerivedCohomologyOne_iff hβ hA).2
      ⟨0, by rw [map_zero, map_zero, hb]⟩

/-- The **splitting of the first cohomology**
`H¹_A(B; ad P) ≃ H¹(B; 𝔷_P) × H¹_A(𝔨_ss, P)` of a connection form `A` into its central and its
derived part: a class `c` goes to its central part `z` and to `c - z`. The first factor does not
depend on `A`. -/
def adCohomologyOneEquivProd :
    adCohomologyOne hβ hA ≃ₗ[ℝ]
      adCenterCohomology G P IB IG 1 × adDerivedCohomologyOne hβ hA :=
  LinearMap.equivProdKerOfRightInverse _ _ (adCohomologyOne.centerClass_ofCenter hβ hA)

@[simp]
theorem adCohomologyOneEquivProd_apply_fst (c : adCohomologyOne hβ hA) :
    (adCohomologyOneEquivProd hβ hA c).1 = adCohomologyOne.centerClass hβ hA c :=
  LinearMap.equivProdKerOfRightInverse_apply_fst _ _ _ c

@[simp]
theorem coe_adCohomologyOneEquivProd_apply_snd (c : adCohomologyOne hβ hA) :
    ((adCohomologyOneEquivProd hβ hA c).2 : adCohomologyOne hβ hA) =
      c - adCohomologyOne.ofCenter hβ hA (adCohomologyOne.centerClass hβ hA c) :=
  LinearMap.coe_equivProdKerOfRightInverse_apply_snd _ _ _ c

@[simp]
theorem adCohomologyOneEquivProd_symm_apply
    (x : adCenterCohomology G P IB IG 1 × adDerivedCohomologyOne hβ hA) :
    (adCohomologyOneEquivProd hβ hA).symm x = adCohomologyOne.ofCenter hβ hA x.1 + x.2 :=
  LinearMap.equivProdKerOfRightInverse_symm_apply _ _ _ x

/-- **The dimension of the first cohomology splits** when `H¹_A(B; ad P)` is finite-dimensional:
`dim H¹_A(B; ad P) = dim H¹(B; 𝔷_P) + dim H¹_A(𝔨_ss, P)`. -/
theorem finrank_adCohomologyOne_eq_add [FiniteDimensional ℝ (adCohomologyOne hβ hA)] :
    finrank ℝ (adCohomologyOne hβ hA) =
      finrank ℝ (adCenterCohomology G P IB IG 1) + finrank ℝ (adDerivedCohomologyOne hβ hA) := by
  have : FiniteDimensional ℝ (adCenterCohomology G P IB IG 1) :=
    Module.Finite.of_surjective _ (adCohomologyOne.centerClass_surjective hβ hA)
  rw [(adCohomologyOneEquivProd hβ hA).finrank_eq, Module.finrank_prod]

/-- **The dimension of the first cohomology when the adjoint action fixes the centre**, for instance
for a connected structure group
(`TauCeti.Lie.adjointContinuousLinearMap_apply_eq_self_of_mem_center`), and `H¹_A(B; ad P)` is
finite-dimensional: `dim H¹_A(B; ad P) = dim 𝔷 · dim H¹_dR(B) + dim H¹_A(𝔨_ss, P)`. -/
theorem finrank_adCohomologyOne_eq_mul_add
    (hZ : ∀ (g : G), ∀ X ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G),
      Lie.adjointContinuousLinearMap (I := IG) g X = X)
    [FiniteDimensional ℝ (adCohomologyOne hβ hA)] :
    finrank ℝ (adCohomologyOne hβ hA) =
      finrank ℝ (Lie.centerSubmodule IG G) * finrank ℝ (deRhamCohomology IB B 1) +
        finrank ℝ (adDerivedCohomologyOne hβ hA) := by
  rw [finrank_adCohomologyOne_eq_add, finrank_adCenterCohomology P IB hZ 1]

/-! ### The central part of the second cohomology -/

namespace adCohomologyTwo

/-- The **inclusion of the central part** `H²(B; 𝔷_P) → H²_A(B; ad P)`, `[η] ↦ [η]`, in the
cokernel of the linearised curvature of a connection form `A`. -/
def ofCenter : adCenterCohomology G P IB IG 2 →ₗ[ℝ] adCohomologyTwo hβ hA :=
  Submodule.liftQ _ (mk hβ hA ∘ₗ (adCenterClosedForms G P IB IG 2).subtype) fun η hη ↦ by
    obtain ⟨b, hb⟩ := (mem_adCenterExactForms_iff_adCovariantExtDeriv hβ hA).1 hη
    exact LinearMap.mem_ker.2 ((mk_eq_zero_iff hβ hA _).2 ⟨_, hb⟩)

@[simp]
theorem ofCenter_mk (η : adCenterClosedForms G P IB IG 2) :
    ofCenter hβ hA (adCenterCohomology.mk G P IB IG 2 η) = mk hβ hA η := by
  rw [ofCenter, adCenterCohomology.mk_apply]
  exact Submodule.liftQ_apply _ _ _

/-- **`H²(B; 𝔷_P)` embeds in `H²_A(B; ad P)`** for every connection form `A`: if a closed central
two-form is `d_A b`, then it is `d (p_𝔷 b)`. -/
theorem ofCenter_injective : Injective (ofCenter hβ hA) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  obtain ⟨η, rfl⟩ := adCenterCohomology.mk_surjective 2 c
  rw [ofCenter_mk, mk_eq_zero_iff] at hc
  obtain ⟨b, hb⟩ := hc
  rw [adCenterCohomology.mk_eq_zero_iff, mem_adCenterExactForms_iff_adCovariantExtDeriv hβ hA]
  exact ⟨b, by rw [← adCenterProjection_adCovariantExtDeriv, hb,
    (mem_adCenterClosedForms.1 η.property).1]⟩

end adCohomologyTwo

/-- **The linearised curvature is never surjective when `H²(B; 𝔷_P) ≠ 0`**: the derivative
`b ↦ d_A b` of the curvature at a connection form `A` misses the closed central two-forms which
are not exact. -/
theorem range_adCovariantExtDeriv_ne_top [Nontrivial (adCenterCohomology G P IB IG 2)] :
    LinearMap.range (adCovariantExtDeriv (k := 1) hβ hA) ≠ ⊤ := fun h ↦ by
  obtain ⟨c, hc⟩ := exists_ne (0 : adCenterCohomology G P IB IG 2)
  refine hc (adCohomologyTwo.ofCenter_injective hβ hA ?_)
  obtain ⟨η, rfl⟩ := adCenterCohomology.mk_surjective 2 c
  rw [map_zero, adCohomologyTwo.ofCenter_mk, adCohomologyTwo.mk_eq_zero_iff]
  exact LinearMap.range_eq_top.1 h η

/-- **The linearised curvature is never surjective when the adjoint action fixes a nonzero centre
and `H²_dR(B) ≠ 0`**: then `H²(B; 𝔷_P) ≠ 0`
(`TauCeti.PrincipalBundle.nontrivial_adCenterCohomology`). -/
theorem range_adCovariantExtDeriv_ne_top_of_forall_adjoint
    (hZ : ∀ (g : G), ∀ X ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G),
      Lie.adjointContinuousLinearMap (I := IG) g X = X)
    [Nontrivial (Lie.centerSubmodule IG G)] [Nontrivial (deRhamCohomology IB B 2)] :
    LinearMap.range (adCovariantExtDeriv (k := 1) hβ hA) ≠ ⊤ :=
  have := nontrivial_adCenterCohomology P IB hZ 2
  range_adCovariantExtDeriv_ne_top hβ hA

end TauCeti.PrincipalBundle
