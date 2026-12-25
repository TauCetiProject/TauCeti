/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Components
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Cohomology

/-!
# The cohomology `H^k(B; 𝔷_P)` when the adjoint action fixes the centre

Let `P → B` be a smooth principal `K`-bundle whose structure group `K` is a compact Lie group with
Lie algebra `𝔨`, and suppose that the adjoint action of `K` fixes every vector of the centre `𝔷`
of `𝔨`. This holds for every connected `K`
(`TauCeti.Lie.adjointContinuousLinearMap_apply_eq_self_of_mem_center`), and fails for `O(2)`. The
flat bundle `𝔷_P = P ×_Ad 𝔷` is then the trivial bundle `B × 𝔷`, and its cohomology is de Rham
cohomology with coefficients in `𝔷`.

* **Central forms are forms on the base.** The central part `p_𝔷 ∘ η` of a tensorial `k`-form
  descends to a `k`-form on the base with values in `𝔷`
  (`TauCeti.PrincipalBundle.adCenterDescend`), and every `𝔷`-valued form on the base arises from
  exactly one tensorial form with central values, its pullback
  (`TauCeti.PrincipalBundle.adCenterPullback`). Both maps commute with the exterior derivatives.
* **The cohomology.** For a basis `z` of `𝔷` indexed by `ι`, the coordinates of the central part are
  `Ad`-invariant linear forms on `𝔨`, and their real classes
  (`TauCeti.PrincipalBundle.adCenterCohomology.descendedPairing`) form an isomorphism
  `H^k(B; 𝔷_P) ≃ (ι → H^k_dR(B))` in every degree
  (`TauCeti.PrincipalBundle.adCenterCohomologyEquivPi`). So
  `dim H^k(B; 𝔷_P) = dim 𝔷 · dim H^k_dR(B)`
  (`TauCeti.PrincipalBundle.finrank_adCenterCohomology`).

When some `Ad(g)` moves `𝔷`, the coordinates of the central part are not all `Ad`-invariant, so this
construction does not apply. The flat bundle `𝔷_P` may then be nontrivial, and the dimension formula
can fail.

## Main definitions

* `TauCeti.PrincipalBundle.adCenterDescend`: the form on the base with values in `𝔷` of a tensorial
  form.
* `TauCeti.PrincipalBundle.adCenterPullback`: the tensorial form with central values of a `𝔷`-valued
  form on the base.
* `TauCeti.PrincipalBundle.adCenterCohomologyEquivPi`: `H^k(B; 𝔷_P) ≃ (ι → H^k_dR(B))`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §6 (central curvature and characteristic classes).
-/

public section

noncomputable section

open Bundle Function Manifold Module
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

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

variable (hZ : ∀ (g : G), ∀ X ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G),
  Lie.adjointContinuousLinearMap (I := IG) g X = X)

/-! ### Central tensorial forms and `𝔷`-valued forms on the base -/

variable [IB.Boundaryless] [IG.Boundaryless] {k : ℕ}

variable (P IB k) in
/-- The **form on the base with values in the centre `𝔷`** of a tensorial `k`-form `η`, when the
adjoint action fixes `𝔷`: the form with pullback `p_𝔷 ∘ η` to the total space. -/
def adCenterDescend : adTensorialForms G P IB IG k →ₗ[ℝ]
    SmoothForm IB B (Lie.centerSubmodule IG G) k :=
  descendedPairing (Lie.toCenterSubmodule_adjointContinuousLinearMap hZ)

/-- The form on the base of a tensorial form `η` takes the projections of `(v₁, …, v_k)` to the
central part of `η(v₁, …, v_k)`. -/
@[simp]
theorem adCenterDescend_apply_mfderiv (η : adTensorialForms G P IB IG k)
    (x : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) x) :
    (adCenterDescend P IB hZ k η).val (proj G P x)
        (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)) =
      Lie.toCenterSubmodule IG G ((η : SmoothForm (IB.prod IG) _ EG k).val x v) :=
  descendedPairing_apply_mfderiv (hL := Lie.toCenterSubmodule_adjointContinuousLinearMap hZ) x v

/-- The form on the base of a tensorial form `η` is the unique form with pullback `p_𝔷 ∘ η` to the
total space. -/
theorem eq_adCenterDescend_iff {a : SmoothForm IB B (Lie.centerSubmodule IG G) k}
    {η : adTensorialForms G P IB IG k} :
    a = adCenterDescend P IB hZ k η ↔
      SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) a =
        SmoothForm.mapCoeff (Lie.toCenterSubmodule IG G) (η : SmoothForm (IB.prod IG) _ EG k) :=
  eq_descendedPairing_iff

/-- The form on the base of a tensorial form `η` pulls back to `p_𝔷 ∘ η` on the total space. -/
@[simp]
theorem mpullback_proj_adCenterDescend (η : adTensorialForms G P IB IG k) :
    SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG)
        (adCenterDescend P IB hZ k η) =
      SmoothForm.mapCoeff (Lie.toCenterSubmodule IG G) (η : SmoothForm (IB.prod IG) _ EG k) :=
  (eq_adCenterDescend_iff hZ).1 rfl

/-- If a tensorial form `η` is the exterior derivative `db` of a tensorial form `b` on the total
space, then its form on the base is the exterior derivative of that of `b`. -/
theorem adCenterDescend_eq_mextDerivₗ {b : adTensorialForms G P IB IG k}
    {η : adTensorialForms G P IB IG (k + 1)}
    (h : (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG (k + 1)) =
      mextDerivₗ (IB.prod IG) k (b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k)) :
    adCenterDescend P IB hZ (k + 1) η = mextDerivₗ IB k (adCenterDescend P IB hZ k b) :=
  descendedPairing_eq_mextDerivₗ h

variable (P IB k) in
/-- The **tensorial form with central values** of a `k`-form on the base with values in the centre
`𝔷`, when the adjoint action fixes `𝔷`: the pullback along the bundle projection. -/
def adCenterPullback :
    SmoothForm IB B (Lie.centerSubmodule IG G) k →ₗ[ℝ]
      adTensorialForms G P IB IG k :=
  (SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) ∘ₗ
    SmoothForm.mapCoeff (G := EG) (Lie.centerSubmodule IG G).subtypeL).codRestrict _ fun a ↦
      mem_adTensorialForms.2 <|
      isAdTensorialForm_mpullback_proj_of_forall_adjoint _ fun g x v ↦ hZ g _ <| by
        rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
        exact (Lie.mem_centerSubmodule (E := EG) (I := IG) (G := G)).1
          (Subtype.property (a.val x v : Lie.centerSubmodule IG G))

omit [CompactSpace G] [IB.Boundaryless] [IG.Boundaryless] in
@[simp]
theorem coe_adCenterPullback
    (a : SmoothForm IB B (Lie.centerSubmodule IG G) k) :
    (adCenterPullback P IB hZ k a : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k) =
      SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG)
        (SmoothForm.mapCoeff (G := EG)
          (Lie.centerSubmodule IG G).subtypeL a) :=
  (rfl)

/-- A `𝔷`-valued form on the base is the form on the base of its pullback. -/
@[simp]
theorem adCenterDescend_adCenterPullback
    (a : SmoothForm IB B (Lie.centerSubmodule IG G) k) :
    adCenterDescend P IB hZ k (adCenterPullback P IB hZ k a) = a := by
  refine ((eq_adCenterDescend_iff hZ).2 ?_).symm
  rw [coe_adCenterPullback, ← SmoothForm.mpullback_mapCoeff,
    SmoothForm.mapCoeff_mapCoeff_eq_mapCoeff (L'' := ContinuousLinearMap.id ℝ _)
      Lie.toCenterSubmodule_coe, SmoothForm.mapCoeff_id, LinearMap.id_apply]

/-- The pullback of the form on the base of a tensorial form `η` is its central part `p_𝔷 ∘ η`. -/
@[simp]
theorem adCenterPullback_adCenterDescend (η : adTensorialForms G P IB IG k) :
    adCenterPullback P IB hZ k (adCenterDescend P IB hZ k η) =
      adCenterProjection G P IB IG k η := by
  refine Subtype.ext ?_
  rw [coe_adCenterPullback, SmoothForm.mpullback_mapCoeff, mpullback_proj_adCenterDescend,
    coe_adCenterProjection]
  exact SmoothForm.mapCoeff_mapCoeff_eq_mapCoeff (F := EG) (G' := EG)
    Lie.coe_toCenterSubmodule _

/-- The pullback of a `𝔷`-valued form on the base has central values. -/
@[simp]
theorem adCenterProjection_adCenterPullback
    (a : SmoothForm IB B (Lie.centerSubmodule IG G) k) :
    adCenterProjection G P IB IG k (adCenterPullback P IB hZ k a) =
      adCenterPullback P IB hZ k a := by
  rw [← adCenterPullback_adCenterDescend hZ, adCenterDescend_adCenterPullback]

omit [CompactSpace G] [IB.Boundaryless] [IG.Boundaryless] in
/-- Pulling back `𝔷`-valued forms from the base commutes with the exterior derivative. -/
theorem mextDerivₗ_coe_adCenterPullback
    (a : SmoothForm IB B (Lie.centerSubmodule IG G) k) :
    mextDerivₗ (IB.prod IG) k (adCenterPullback P IB hZ k a :
        SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k) =
      adCenterPullback P IB hZ (k + 1) (mextDerivₗ IB k a) := by
  rw [coe_adCenterPullback, coe_adCenterPullback, SmoothForm.mextDerivₗ_mpullback,
    SmoothForm.mextDerivₗ_mapCoeff]

/-- The form on the base of a closed central form is closed. -/
theorem adCenterDescend_mem_ker_mextDerivₗ {η : adTensorialForms G P IB IG k}
    (hη : η ∈ adCenterClosedForms G P IB IG k) :
    adCenterDescend P IB hZ k η ∈ LinearMap.ker (mextDerivₗ IB k) :=
  LinearMap.mem_ker.2 <| (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 <|
    isClosed_descendedPairing (mem_adCenterClosedForms.1 hη).2

/-- The pullback of a closed `𝔷`-valued form on the base is a closed central form. -/
theorem adCenterPullback_mem_adCenterClosedForms
    {a : SmoothForm IB B (Lie.centerSubmodule IG G) k}
    (ha : a ∈ LinearMap.ker (mextDerivₗ IB k)) :
    adCenterPullback P IB hZ k a ∈ adCenterClosedForms G P IB IG k :=
  mem_adCenterClosedForms.2 ⟨adCenterProjection_adCenterPullback hZ a, by
    rw [mextDerivₗ_coe_adCenterPullback, LinearMap.mem_ker.1 ha, map_zero, Submodule.coe_zero]⟩

/-- In positive degree, a central form is exact as soon as its form on the base is. -/
theorem mem_adCenterExactForms_of_adCenterDescend_mem_range
    {η : adTensorialForms G P IB IG (k + 1)} (hη : adCenterProjection G P IB IG (k + 1) η = η)
    (h : adCenterDescend P IB hZ (k + 1) η ∈ LinearMap.range (mextDerivₗ IB k)) :
    η ∈ adCenterExactForms G P IB IG (k + 1) := by
  obtain ⟨a, ha⟩ := h
  refine mem_adCenterExactForms.2 ⟨adCenterPullback P IB hZ k a, ?_⟩
  rw [adCenterProjection_adCenterPullback, mextDerivₗ_coe_adCenterPullback, ha,
    adCenterPullback_adCenterDescend, hη]

/-! ### The cohomology -/

variable {ι : Type*} [Finite ι] (z : Basis ι ℝ (Lie.centerSubmodule IG G))

omit [Finite ι] in
variable [Fintype ι] in
/-- The descended pairings of a tensorial form with the coordinates of the central part are the
components of its form on the base with values in the centre. -/
theorem descendedPairing_centerCoord (i : ι) (η : adTensorialForms G P IB IG k) :
    descendedPairing (Lie.centerCoord_adjointContinuousLinearMap hZ z i) η =
      SmoothForm.componentsEquiv z (adCenterDescend P IB hZ k η) i := by
  refine (eq_descendedPairing_iff.2 ?_).symm
  rw [SmoothForm.componentsEquiv_apply, SmoothForm.mpullback_mapCoeff,
    mpullback_proj_adCenterDescend, SmoothForm.mapCoeff_mapCoeff, Lie.centerCoord_def]

omit [Finite ι] in
variable [Fintype ι] in
/-- The real classes of the coordinates of a closed central form are the classes of the components
of its form on the base. -/
private theorem pi_descendedPairing_mk (η : adCenterClosedForms G P IB IG k) :
    LinearMap.pi (fun i ↦ adCenterCohomology.descendedPairing (P := P) (IB := IB) (k := k)
        (Lie.centerCoord_adjointContinuousLinearMap hZ z i)) (adCenterCohomology.mk G P IB IG k η) =
      deRhamCohomology.mkComponents IB z k
        ⟨_, adCenterDescend_mem_ker_mextDerivₗ hZ η.property⟩ := by
  funext i
  rw [LinearMap.pi_apply, adCenterCohomology.descendedPairing_mk,
    deRhamCohomology.mkComponents_apply]
  congr 1
  exact Subtype.ext (descendedPairing_centerCoord hZ z i _)

/-- The real classes of the coordinates of the central part determine a class in `H^k(B; 𝔷_P)`. -/
private theorem pi_descendedPairing_injective :
    Injective (LinearMap.pi fun i ↦ adCenterCohomology.descendedPairing (P := P) (IB := IB) (k := k)
      (Lie.centerCoord_adjointContinuousLinearMap hZ z i)) := by
  cases nonempty_fintype ι
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  obtain ⟨η, rfl⟩ := adCenterCohomology.mk_surjective k c
  have hη := (mem_adCenterClosedForms.1 η.property).1
  rw [pi_descendedPairing_mk hZ z] at hc
  rw [adCenterCohomology.mk_eq_zero_iff]
  rcases k with _ | k
  · -- In degree zero the form on the base is zero, and `η` is its pullback.
    have h := congrArg Subtype.val
      ((deRhamCohomology.mkComponents_zero_injective z) (hc.trans (map_zero _).symm))
    rw [adCenterExactForms_zero, Submodule.mem_bot, ← hη, ← adCenterPullback_adCenterDescend hZ]
    exact (congrArg _ h).trans (map_zero _)
  · exact mem_adCenterExactForms_of_adCenterDescend_mem_range hZ hη
      ((deRhamCohomology.mkComponents_eq_zero_iff z _).1 hc)

/-- Every tuple of de Rham classes is the tuple of the real classes of the coordinates of the
central part of a class in `H^k(B; 𝔷_P)`. -/
private theorem pi_descendedPairing_surjective :
    Surjective (LinearMap.pi fun i ↦ adCenterCohomology.descendedPairing (P := P) (IB := IB)
      (k := k) (Lie.centerCoord_adjointContinuousLinearMap hZ z i)) := fun c ↦ by
  cases nonempty_fintype ι
  obtain ⟨a, rfl⟩ := deRhamCohomology.mkComponents_surjective z k c
  refine ⟨adCenterCohomology.mk G P IB IG k
    ⟨_, adCenterPullback_mem_adCenterClosedForms hZ a.property⟩, ?_⟩
  rw [pi_descendedPairing_mk hZ z]
  congr 1
  exact Subtype.ext (adCenterDescend_adCenterPullback hZ _)

variable (P IB k) in
/-- **The cohomology `H^k(B; 𝔷_P)` is `H^k_dR(B)^(dim 𝔷)` when the adjoint action fixes the
centre** `𝔷`, for instance for a connected structure group
(`TauCeti.Lie.adjointContinuousLinearMap_apply_eq_self_of_mem_center`). For a basis `z` of `𝔷`
indexed by `ι`, the `i`-th coordinate of a class is its real class for the `i`-th coordinate of the
central part. -/
def adCenterCohomologyEquivPi :
    adCenterCohomology G P IB IG k ≃ₗ[ℝ] (ι → deRhamCohomology IB B k) :=
  LinearEquiv.ofBijective _
    ⟨pi_descendedPairing_injective hZ z, pi_descendedPairing_surjective hZ z⟩

/-- The `i`-th coordinate of a class in `H^k(B; 𝔷_P)` is its real class for the `i`-th coordinate of
the central part. -/
@[simp]
theorem adCenterCohomologyEquivPi_apply (c : adCenterCohomology G P IB IG k) (i : ι) :
    adCenterCohomologyEquivPi P IB hZ k z c i =
      adCenterCohomology.descendedPairing (Lie.centerCoord_adjointContinuousLinearMap hZ z i) c :=
  (rfl)

/-- The coordinates of the class of a closed central form `η` are the de Rham classes of the
components of its form on the base with values in the centre. Not `@[simp]`: `simp` evaluates the
coordinates with `TauCeti.PrincipalBundle.adCenterCohomologyEquivPi_apply`. -/
theorem adCenterCohomologyEquivPi_mk {κ : Type*} [Fintype κ]
    (z : Basis κ ℝ (Lie.centerSubmodule IG G))
    (η : adCenterClosedForms G P IB IG k) :
    adCenterCohomologyEquivPi P IB hZ k z (adCenterCohomology.mk G P IB IG k η) =
      deRhamCohomology.mkComponents IB z k
        ⟨_, adCenterDescend_mem_ker_mextDerivₗ hZ η.property⟩ :=
  pi_descendedPairing_mk hZ z η

/-- The class in `H^k(B; 𝔷_P)` with coordinates the de Rham classes of the components of a closed
`𝔷`-valued form `a` on the base is the class of the pullback of `a`. -/
@[simp]
theorem adCenterCohomologyEquivPi_symm_mkComponents {κ : Type*} [Fintype κ]
    (z : Basis κ ℝ (Lie.centerSubmodule IG G))
    (a : LinearMap.ker (mextDerivₗ IB k :
      SmoothForm IB B (Lie.centerSubmodule IG G) k →ₗ[ℝ] _)) :
    (adCenterCohomologyEquivPi P IB hZ k z).symm (deRhamCohomology.mkComponents IB z k a) =
      adCenterCohomology.mk G P IB IG k
        ⟨_, adCenterPullback_mem_adCenterClosedForms hZ a.property⟩ := by
  rw [LinearEquiv.symm_apply_eq, adCenterCohomologyEquivPi_mk]
  congr 1
  exact Subtype.ext (adCenterDescend_adCenterPullback hZ _).symm

include hZ in
variable (P IB k) in
/-- **The dimension of `H^k(B; 𝔷_P)`** is `dim 𝔷 · dim H^k_dR(B)` when the adjoint action fixes the
centre `𝔷`. -/
theorem finrank_adCenterCohomology :
    finrank ℝ (adCenterCohomology G P IB IG k) =
      finrank ℝ (Lie.centerSubmodule IG G) * finrank ℝ (deRhamCohomology IB B k) := by
  rw [(adCenterCohomologyEquivPi P IB hZ k (Module.finBasis ℝ _)).finrank_eq, Module.finrank,
    rank_fun_eq_lift_mul, map_mul, Cardinal.toNat_natCast, Cardinal.toNat_lift, Fintype.card_fin,
    ← Module.finrank]

include hZ in
variable (P IB k) in
/-- `H^k(B; 𝔷_P)` is nonzero when the adjoint action fixes the centre `𝔷` and both `𝔷` and
`H^k_dR(B)` are nonzero. -/
theorem nontrivial_adCenterCohomology [Nontrivial (Lie.centerSubmodule IG G)]
    [Nontrivial (deRhamCohomology IB B k)] : Nontrivial (adCenterCohomology G P IB IG k) :=
  have := (Module.finBasis ℝ (Lie.centerSubmodule IG G)).index_nonempty
  (adCenterCohomologyEquivPi P IB hZ k (Module.finBasis ℝ _)).toEquiv.nontrivial

end TauCeti.PrincipalBundle
