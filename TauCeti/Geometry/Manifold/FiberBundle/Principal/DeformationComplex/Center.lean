/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pushforward
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.TrivialCoefficients
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.SecondCohomology.Basic

/-!
# The central part of the cohomology of a connection

Let `P → B` be a smooth principal `K`-bundle whose structure group `K` is a compact Lie group,
possibly disconnected, with Lie algebra `𝔨 = 𝔷 ⊕ 𝔨_ss`, where `𝔷` is the centre and
`𝔨_ss = [𝔨, 𝔨]` the derived algebra, and let `A` be a connection form on `P`, flat or not. The
projection `p_𝔷` onto the centre commutes with the covariant derivatives of `ad P`, and on forms
with central values these are the exterior derivative, for every connection. This file splits the
central part off the cohomology of the deformation complex of `A`.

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
  (`TauCeti.PrincipalBundle.exists_adCovariantDeriv_eq_of_adCenterProjection_eq_zero`), so
  `H¹_A(𝔨_ss, P)` is also the cohomology of the subcomplex of forms with values in `𝔨_ss`.
* **Fixing the central part.** For a homomorphism `φ` whose differential has kernel `𝔨_ss`, such as
  the determinant of `U(n)`, two connection forms have the same pushforward along `φ` exactly when
  their difference has values in `𝔨_ss`
  (`TauCeti.PrincipalBundle.pushforwardForm_eq_iff_adCenterProjection_sub_eq_zero`).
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
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces I*, Duke Math. J. 80
  (1995), 737–756, §1.2 (the cohomology `H^*_A(Σ; ad P)`).
-/

public section

noncomputable section

open Bundle Function Manifold Module
open MulOpposite (op)
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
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

/-! ### Closed and exact central one-forms -/

omit [IB.Boundaryless] in
/-- The exact central one-forms are the covariant derivatives `d_A (p_𝔷 ξ)` of the sections of
`ad P` with central values, for any connection form `A`. -/
theorem mem_adCenterExactForms_iff_adCovariantDeriv {η : adTensorialForms G P IB IG 1} :
    η ∈ adCenterExactForms G P IB IG 1 ↔
      ∃ ξ : adTensorialForms G P IB IG 0,
        adCovariantDeriv hβ hA (adCenterProjection G P IB IG 0 ξ) = η := by
  simp only [mem_adCenterExactForms, Subtype.ext_iff,
    coe_adCovariantDeriv_adCenterProjection hβ hA]

/-- The closed central one-forms are the one-forms `b` with `d_A b = 0` and `p_𝔷 b = b`, for any
connection form `A`. -/
theorem mem_adCenterClosedForms_one_iff {b : adTensorialForms G P IB IG 1} :
    b ∈ adCenterClosedForms G P IB IG 1 ↔
      b ∈ LinearMap.ker (adCovariantExtDeriv hβ hA) ∧ adCenterProjection G P IB IG 1 b = b := by
  rw [mem_adCenterClosedForms, and_comm, LinearMap.mem_ker]
  refine and_congr_left fun hp ↦ ?_
  have h := coe_adCovariantExtDeriv_adCenterProjection hβ hA b
  rw [← coe_adCenterProjection, hp] at h
  rw [← h, ZeroMemClass.coe_eq_zero]

/-- The central part of a one-form `b` with `d_A b = 0` is a closed central one-form. -/
theorem adCenterProjection_mem_adCenterClosedForms_one_of_mem_ker
    {b : adTensorialForms G P IB IG 1} (hb : b ∈ LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    adCenterProjection G P IB IG 1 b ∈ adCenterClosedForms G P IB IG 1 :=
  (mem_adCenterClosedForms_one_iff hβ hA).2
    ⟨by rw [LinearMap.mem_ker, ← adCenterProjection_adCovariantExtDeriv, LinearMap.mem_ker.1 hb,
      map_zero], adCenterProjection_adCenterProjection b⟩

omit [IB.Boundaryless] in
/-- **Derived primitives.** If the covariant derivative `d_A ξ` of a section of `ad P` has values
in the derived algebra, then it is the covariant derivative of the section `ξ - p_𝔷 ξ`, which has
values in the derived algebra. -/
theorem exists_adCovariantDeriv_eq_of_adCenterProjection_eq_zero
    {ξ : adTensorialForms G P IB IG 0}
    (h : adCenterProjection G P IB IG 1 (adCovariantDeriv hβ hA ξ) = 0) :
    ∃ ζ : adTensorialForms G P IB IG 0, adCenterProjection G P IB IG 0 ζ = 0 ∧
      adCovariantDeriv hβ hA ζ = adCovariantDeriv hβ hA ξ :=
  ⟨ξ - adCenterProjection G P IB IG 0 ξ,
    by rw [map_sub, adCenterProjection_adCenterProjection, sub_self],
    by rw [map_sub, ← adCenterProjection_adCovariantDeriv, h, sub_zero]⟩

/-! ### The central part of the first cohomology -/

namespace adCohomologyOne

/-- The class in `H¹(B; 𝔷_P)` of the central part of a one-form `b` with `d_A b = 0`. -/
private def kerCenterClass :
    LinearMap.ker (adCovariantExtDeriv hβ hA) →ₗ[ℝ] adCenterCohomology G P IB IG 1 :=
  adCenterCohomology.mk G P IB IG 1 ∘ₗ (adCenterProjection G P IB IG 1).restrict
    fun _ hb ↦ adCenterProjection_mem_adCenterClosedForms_one_of_mem_ker hβ hA hb

/-- The **central part** `H¹_A(B; ad P) → H¹(B; 𝔷_P)`, `[b] ↦ [p_𝔷 b]`, of the first cohomology of
a connection form `A`. -/
def centerClass : adCohomologyOne hβ hA →ₗ[ℝ] adCenterCohomology G P IB IG 1 :=
  Submodule.liftQ _ (kerCenterClass hβ hA) fun b hb ↦ by
    obtain ⟨ξ, hξ⟩ := (mem_comap_range_adCovariantDeriv_iff hβ hA).1 hb
    refine LinearMap.mem_ker.2 ((adCenterCohomology.mk_eq_zero_iff _).2 ?_)
    exact (mem_adCenterExactForms_iff_adCovariantDeriv hβ hA).2
      ⟨ξ, by rw [← adCenterProjection_adCovariantDeriv, hξ]; rfl⟩

@[simp]
theorem centerClass_mk (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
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

theorem mem_adDerivedCohomologyOne_iff_centerClass_eq_zero {c : adCohomologyOne hβ hA} :
    c ∈ adDerivedCohomologyOne hβ hA ↔ adCohomologyOne.centerClass hβ hA c = 0 :=
  LinearMap.mem_ker

/-- **`H¹_A(𝔨_ss, P)` consists of the classes of the closed one-forms with values in the derived
algebra**, the one-forms `b` with `d_A b = 0` and `p_𝔷 b = 0`
(`TauCeti.PrincipalBundle.adCenterProjection_eq_zero_iff`). -/
theorem mem_adDerivedCohomologyOne_iff {c : adCohomologyOne hβ hA} :
    c ∈ adDerivedCohomologyOne hβ hA ↔
      ∃ b : LinearMap.ker (adCovariantExtDeriv hβ hA),
        adCenterProjection G P IB IG 1 b = 0 ∧ adCohomologyOne.mk hβ hA b = c := by
  rw [mem_adDerivedCohomologyOne_iff_centerClass_eq_zero]
  constructor
  · obtain ⟨b, rfl⟩ := adCohomologyOne.mk_surjective hβ hA c
    rw [adCohomologyOne.centerClass_mk, adCenterCohomology.mk_eq_zero_iff,
      mem_adCenterExactForms_iff_adCovariantDeriv hβ hA]
    rintro ⟨ξ, hξ⟩
    -- `p_𝔷 b = d_A (p_𝔷 ξ)`, so `b - p_𝔷 b` represents the class of `b`.
    have hb := ((mem_adCenterClosedForms_one_iff hβ hA).1
      (adCenterProjection_mem_adCenterClosedForms_one_of_mem_ker hβ hA b.property)).1
    refine ⟨b - ⟨_, hb⟩, ?_, ?_⟩
    · rw [Submodule.coe_sub, map_sub, adCenterProjection_adCenterProjection, sub_self]
    · rw [map_sub, sub_eq_self, adCohomologyOne.mk_eq_zero_iff]
      exact ⟨_, hξ⟩
  · rintro ⟨b, hb, rfl⟩
    rw [adCohomologyOne.centerClass_mk, adCenterCohomology.mk_eq_zero_iff]
    simp [hb]

/-- A linear map `f` with a linear section `s` splits its source as the target times the kernel,
by `x ↦ (f x, x - s (f x))`. Stated for arbitrary modules, so that the typeclass searches in the
proof do not go through the quotient defining the first cohomology. -/
private def prodKerEquiv {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (s : W →ₗ[ℝ] V) (h : ∀ w, f (s w) = w) : V ≃ₗ[ℝ] W × LinearMap.ker f :=
  LinearEquiv.ofLinearMap
    (f.prod ((LinearMap.id - s ∘ₗ f).codRestrict _ fun v ↦ by simp [h]))
    (s.coprod (LinearMap.ker f).subtype)
    (LinearMap.ext fun ⟨w, v, hv⟩ ↦ by
      rw [LinearMap.mem_ker] at hv
      refine Prod.ext ?_ (Subtype.ext ?_) <;> simp [h, hv])
    (LinearMap.ext fun v ↦ by simp)

/-- The **splitting of the first cohomology**
`H¹_A(B; ad P) ≃ H¹(B; 𝔷_P) × H¹_A(𝔨_ss, P)` of a connection form `A` into its central and its
derived part: a class `c` goes to its central part `z` and to `c - z`. The first factor does not
depend on `A`. -/
def adCohomologyOneEquivProd :
    adCohomologyOne hβ hA ≃ₗ[ℝ]
      adCenterCohomology G P IB IG 1 × adDerivedCohomologyOne hβ hA :=
  prodKerEquiv _ _ (adCohomologyOne.centerClass_ofCenter hβ hA)

@[simp]
theorem adCohomologyOneEquivProd_apply_fst (c : adCohomologyOne hβ hA) :
    (adCohomologyOneEquivProd hβ hA c).1 = adCohomologyOne.centerClass hβ hA c :=
  (rfl)

@[simp]
theorem coe_adCohomologyOneEquivProd_apply_snd (c : adCohomologyOne hβ hA) :
    ((adCohomologyOneEquivProd hβ hA c).2 : adCohomologyOne hβ hA) =
      c - adCohomologyOne.ofCenter hβ hA (adCohomologyOne.centerClass hβ hA c) :=
  (rfl)

@[simp]
theorem adCohomologyOneEquivProd_symm_apply
    (x : adCenterCohomology G P IB IG 1 × adDerivedCohomologyOne hβ hA) :
    (adCohomologyOneEquivProd hβ hA).symm x = adCohomologyOne.ofCenter hβ hA x.1 + x.2 :=
  (rfl)

/-- **The dimension of the first cohomology splits**:
`dim H¹_A(B; ad P) = dim H¹(B; 𝔷_P) + dim H¹_A(𝔨_ss, P)`. -/
theorem finrank_adCohomologyOne_eq_add [FiniteDimensional ℝ (adCohomologyOne hβ hA)] :
    finrank ℝ (adCohomologyOne hβ hA) =
      finrank ℝ (adCenterCohomology G P IB IG 1) + finrank ℝ (adDerivedCohomologyOne hβ hA) := by
  have : FiniteDimensional ℝ (adCenterCohomology G P IB IG 1) :=
    Module.Finite.of_surjective _ (adCohomologyOne.centerClass_surjective hβ hA)
  rw [(adCohomologyOneEquivProd hβ hA).finrank_eq, Module.finrank_prod]

/-- **The dimension of the first cohomology when the adjoint action fixes the centre**, for instance
for a connected structure group
(`TauCeti.Lie.adjointContinuousLinearMap_apply_eq_self_of_mem_center`):
`dim H¹_A(B; ad P) = dim 𝔷 · dim H¹_dR(B) + dim H¹_A(𝔨_ss, P)`. -/
theorem finrank_adCohomologyOne_eq_mul_add
    (hZ : ∀ (g : G), ∀ X ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G),
      Lie.adjointContinuousLinearMap (I := IG) g X = X)
    [FiniteDimensional ℝ (adCohomologyOne hβ hA)] :
    finrank ℝ (adCohomologyOne hβ hA) =
      finrank ℝ (Lie.centerSubmodule IG G) * finrank ℝ (deRhamCohomology IB B 1) +
        finrank ℝ (adDerivedCohomologyOne hβ hA) := by
  rw [finrank_adCohomologyOne_eq_add, finrank_adCenterCohomology P IB hZ 1]

/-! ### Fixing the central part of a connection -/

section Pushforward

variable {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace HH H] [LieGroup IH ∞ H]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  [ContMDiffFiberBundle ∞ H Q IB IH]
  [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B] {f : ∀ b, P b → Q b}
  {hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f)}
  {φ : G →* H}

omit [IB.Boundaryless] [IG.Boundaryless] in
/-- **Fixing the pushforward of a connection along a homomorphism which only sees the centre.** Let
`φ : G → H` be a smooth homomorphism whose differential has kernel the derived algebra, such as the
determinant of `U(n)`, and `f : P → Q` a smooth map of principal bundles which is equivariant along
`φ`. Two connection forms `A` and `A'` on `P` have the same pushforward to `Q` exactly when the
tensorial one-form `A - A'` has values in the derived algebra. -/
theorem pushforwardForm_eq_iff_adCenterProjection_sub_eq_zero (hφ : ContMDiff IG IH ∞ φ)
    (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p)
    (hker : ∀ ξ : GroupLieAlgebra IG G,
      φ.groupLieAlgebraMap IG IH ξ = 0 ↔ Lie.centerProjection IG G ξ = 0)
    {A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA' : IsConnectionForm A') :
    pushforwardForm IG IH f hf φ A = pushforwardForm IG IH f hf φ A' ↔
      adCenterProjection G P IB IG 1
        ⟨A - A', mem_adTensorialForms.2 (hA.isAdTensorialForm_sub hA')⟩ = 0 := by
  rw [hA.pushforwardForm_eq_pushforwardForm_iff hφ hfφ hA', ← sub_eq_zero, ← map_sub]
  -- The values of `dφ ∘ (A - A')`, read in the model spaces of the two groups.
  have hval (x : ManifoldTotalSpace G P) (v : Fin 1 → TangentSpace (IB.prod IG) x) :
      (SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) (A - A')).val x v =
        φ.groupLieAlgebraMap IG IH ((A - A').val x v) := by
    rw [SmoothForm.coe_mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH)]
    exact RoughForm.mapCoeff_apply (F := EG) (G := EH) _ _ x v
  simp only [Subtype.ext_iff, funext_iff, ContinuousAlternatingMap.ext_iff,
    adCenterProjection_val_apply]
  refine forall₂_congr fun x v ↦ ?_
  rw [hval]
  exact hker _

end Pushforward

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
    LinearMap.range (adCovariantExtDeriv hβ hA) ≠ ⊤ := fun h ↦ by
  obtain ⟨c, hc⟩ := exists_ne (0 : adCenterCohomology G P IB IG 2)
  refine hc (adCohomologyTwo.ofCenter_injective hβ hA ?_)
  obtain ⟨η, rfl⟩ := adCenterCohomology.mk_surjective 2 c
  rw [map_zero, adCohomologyTwo.ofCenter_mk, adCohomologyTwo.mk_eq_zero_iff]
  exact LinearMap.range_eq_top.1 h η

end TauCeti.PrincipalBundle
