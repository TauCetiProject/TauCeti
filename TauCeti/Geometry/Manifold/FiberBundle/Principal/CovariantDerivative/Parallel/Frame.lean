/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Flat
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Pointwise
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Bianchi
import TauCeti.Geometry.Manifold.DifferentialForm.Poincare
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Local parallel frames of the adjoint bundle

Let `A` be a connection form on a smooth principal `G`-bundle `P → B`, with Lie algebra `𝔤`.
A section of the adjoint bundle `ad P` is a tensorial zero-form, an equivariant map
`ξ : P → 𝔤`, `ξ(x · g) = Ad(g⁻¹) ξ(x)`, and it is parallel over an open set `U` of the base when
`d_A ξ = dξ + [A, ξ]` vanishes at every point over `U`. This file constructs local parallel frames
of `ad P` where `A` is flat, proves that local parallel sections are there determined by one value,
and computes `d_A` of the product of a parallel section with a form on the base. Flatness is only
used over a neighbourhood of the point considered, so these results also apply to a connection
which is flat near that point and not everywhere. The parallel frames and the local uniqueness
also hold, near every point, for a connection whose curvature takes values in the centre of `𝔤`,
even where it is nowhere flat.

* **Horizontally constant functions.** A function on the total space that is constant along a
  horizontal local section `s` near `b` has zero derivative on the horizontal vectors at `s b`,
  since such a vector is the image under `ds` of its projection
  (`TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_apply_eq_zero_of_isHorizontalSectionOn`, in
  `TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Section`). A
  section `ξ` of `ad P` whose derivative vanishes on the horizontal vectors at a point is parallel
  there
  (`TauCeti.PrincipalBundle.IsConnectionForm.gaugeCovariantDeriv_val_eq_zero_of_mfderiv_eq_zero`).
* **Parallel frames.** If `A` is flat over a neighbourhood of a point `b₀` of the base, then `b₀`
  has arbitrarily small open neighbourhoods `U` carrying a linear map `v ↦ ζ_v` from `𝔤` to the
  sections of `ad P` whose values are parallel over `U` and form a frame there: over every point
  `x` with base point in `U` there is `g ∈ G` with `ζ_v(x) = Ad(g) v` for every `v`
  (`TauCeti.PrincipalBundle.IsConnectionForm.exists_parallelFrame`). The frame is read off a
  horizontal local section `s` through a point over `b₀`, which exists since `A` is flat there
  (`IsConnectionForm.exists_isHorizontalSectionOn_of_eventually_gaugeCurvature_eq_zero`, in the
  namespace `TauCeti.PrincipalBundle`): the sections `ζ_v` with `ζ_v(s b · g) = Ad(g⁻¹) v` near `b₀`
  (`TauCeti.PrincipalBundle.exists_linearMap_adTensorialForms_zero_apply_op_smul_eq`) are constant
  along each horizontal section `s · g`.
* **Uniqueness.** If `A` is flat near a point `x₀` over an open set `W`, a section of `ad P`
  parallel over `W` and vanishing at `x₀` vanishes over a neighbourhood of the base point of `x₀`
  (`IsConnectionForm.eventually_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero`, in the namespace
  `TauCeti.PrincipalBundle`):
  it is constant along a horizontal local section through that point, over a connected
  neighbourhood, and equivariant.
* **Curvature with central values.** If the curvature of `A` takes values in the centre of `𝔤`, then
  near every point `A + a` is flat for a tensorial one-form `a` with central values
  (`exists_eventually_gaugeCurvature_add_eq_zero_of_apply_gaugeCurvature_eq_zero`, in the
  namespace `TauCeti.PrincipalBundle.IsConnectionForm`). For a disconnected structure group the
  central values need not be fixed by the adjoint action, so `F_A` need not be the pullback of a
  `𝔤`-valued form on the base. The pullback `s^* F_A` along a local section `s` is closed, by the
  Bianchi identity, hence `dψ` for a one-form `ψ` with central values, and `a = -Σ_j (π^* ψ_j) ζ_j`
  for the coordinates `ψ_j` of `ψ` in a basis `e_j` of the centre, where `ζ_j(s b · g)` is
  `Ad(g⁻¹) e_j`. The identity component of `G` acts trivially on the centre, so `ζ_j` is locally
  constant and `da = -F_A`. Such an `a` does not change the covariant derivative of sections of
  `ad P` (`TauCeti.gaugeCovariantDeriv_add_of_apply_eq_zero`), so the parallel frames and the local
  uniqueness of parallel sections hold for `A` as well
  (`exists_parallelFrame_of_apply_gaugeCurvature_eq_zero` and
  `eventually_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero_of_apply_gaugeCurvature_eq_zero`,
  in the namespace `TauCeti.PrincipalBundle.IsConnectionForm`).
* **Products with forms on the base.** If `ζ` is parallel over the support of a real one-form `b`
  on the base, then `d_A ((π^* b) ζ) = (π^* db) ζ`
  (`TauCeti.PrincipalBundle.IsConnectionForm.adCovariantExtDeriv_baseFormSMul`). For a function
  `h` on the base, `d_A ((π^* h) ζ) = (π^* dh) ζ` holds at every point where `ζ` is parallel
  (`TauCeti.PrincipalBundle.gaugeCovariantDeriv_baseFormSMul_apply`).

These frames and products give the local exactness of `d_A` on one-forms, in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Exact`. Over a
surface they reduce Poincaré duality for the deformation complex of a connection whose curvature
takes central values to that of real forms, in
`TauCeti.Geometry.Symplectic.AtiyahBott.TwoFormFunctional`.

## Main results

* `TauCeti.PrincipalBundle.gaugeCovariantDeriv_baseFormSMul_apply`:
  `d_A ((π^* h) ζ) = (π^* dh) ζ` at the points where `ζ` is parallel, for a function `h` on the
  base.

The others are in the namespace `TauCeti.PrincipalBundle.IsConnectionForm`.

* `eventually_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero`: a locally parallel section vanishing
  at one point vanishes near it.
* `adCovariantExtDeriv_baseFormSMul`: `d_A ((π^* b) ζ) = (π^* db) ζ` when `ζ` is parallel over the
  support of `b`.
* `exists_parallelFrame`: local parallel frames of the adjoint bundle of a connection flat near a
  point.
* `exists_eventually_gaugeCurvature_add_eq_zero_of_apply_gaugeCurvature_eq_zero`: a connection
  whose curvature takes central values is flat near every point after adding a one-form with central
  values.
* `exists_parallelFrame_of_apply_gaugeCurvature_eq_zero`,
  `eventually_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero_of_apply_gaugeCurvature_eq_zero`: local
  parallel frames and local uniqueness of parallel sections for such a connection.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §9 (flat connections and their local parallel trivializations).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set Filter
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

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
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The covariant derivative of a product with a function on the base.** At a point `x` where a
section `ζ` of `ad P` is parallel, `d_A ((π^* h) ζ) = (π^* dh) ζ` for a function `h` on the base:
the Leibniz rule `d_A ((π^* h) ζ) = (π^* dh) ζ + (π^* h) d_A ζ` loses its second term. -/
theorem gaugeCovariantDeriv_baseFormSMul_apply (h : SmoothForm IB B ℝ 0)
    (ζ : adTensorialForms G P IB IG 0) {x : ManifoldTotalSpace G P}
    (hζ : (gaugeCovariantDeriv β A
      (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).val x = 0)
    (v : Fin 1 → TangentSpace (IB.prod IG) x) :
    (gaugeCovariantDeriv β A
        (baseFormSMul h ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).val x v =
      (baseFormSMul (mextDerivₗ IB 0 h) ζ :
        SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val x v := by
  have hπ := ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG
  -- `d_A ζ = 0` at `x`, times the value of `h`.
  have hz := gaugeCovariantDeriv_val β A
    (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0) x v
  rw [hζ] at hz
  have hd : mextDeriv (baseFormSMul h ζ :
      SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x v =
      mextDeriv (SmoothForm.mpullback (proj G P) hπ h).val x v •
          (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 +
        (SmoothForm.mpullback (proj G P) hπ h).val x 0 •
          mextDeriv (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x v := by
    rw [coe_baseFormSMul, SmoothForm.coe_wedgeWith]
    refine (SmoothForm.mextDeriv_wedgeWith_apply (k := 0) (l := 0) _ _ _ x v).trans ?_
    rw [pow_zero, one_smul]
    exact congrArg₂ (· + ·) (RoughForm.wedgeWith_apply_zero_right (k := 1) _ _ _ x _)
      (RoughForm.wedgeWith_apply_zero_left (l := 1) _ _ _ x _)
  -- The Leibniz rule: `d_A ((π^* h) ζ) = d(π^* h) ζ + (π^* h) (dζ + [A, ζ])` at `x`.
  rw [gaugeCovariantDeriv_val, hd, coe_baseFormSMul h ζ, SmoothForm.wedgeWith_apply_zero_right,
    ContinuousLinearMap.lsmul_apply, map_smul, add_assoc, ← smul_add]
  -- The term `(π^* h) d_A ζ` vanishes, as `ζ` is parallel at `x`.
  rw [← hz, zero_apply, smul_zero, add_zero]
  -- The remaining term is `(π^* dh) ζ`, as `d` commutes with the pullback by `π`.
  rw [← mextDerivₗ_apply, SmoothForm.mextDerivₗ_mpullback, coe_baseFormSMul,
    SmoothForm.wedgeWith_apply_zero_right, ContinuousLinearMap.lsmul_apply]

/-! ### Local flattening by a one-form with central values -/

section Flattening

variable [FiniteDimensional ℝ EG]

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- **Local primitives of a pulled-back central curvature.** If the curvature `F_A` takes central
values and `s` is a map from the base to the total space, smooth over an open set `U ∋ b₀`, then
there is a one-form `ψ` on the base, supported in `U`, with `dψ = s^* F_A` near `b₀`: the form
`s^* F_A` is closed over `U`, as the bracket term of the Bianchi identity vanishes for central
values. -/
private theorem exists_eventually_mextDerivₗ_eq_mpullback_gaugeCurvature [FiniteDimensional ℝ EB]
    [T2Space B] (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0)
    {s : B → ManifoldTotalSpace G P} {U : Set B} (hU : IsOpen U)
    (hs : ContMDiffOn IB (IB.prod IG) ∞ s U) {b₀ : B} (hb₀ : b₀ ∈ U) :
    ∃ ψ : SmoothForm IB B EG 1, tsupport (α := EB [⋀^Fin 1]→L[ℝ] EG) ψ.val ⊆ U ∧
      ∀ᶠ b in 𝓝 b₀, (mextDerivₗ IB 1 ψ).val b =
        mpullback IB (IB.prod IG) s (gaugeCurvature β A).val b := by
  -- A bump function `χ` at `b₀` supported in `U`, and the smooth form `c = χ s^* F_A`.
  obtain ⟨χ, -, hχU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := IB) b₀).mem_iff.1
    (hU.mem_nhds hb₀)
  set F := gaugeCurvature β A
  set c : RoughForm IB B EG 2 := fun b ↦ χ b • mpullback IB (IB.prod IG) s F.val b
  have hc : IsSmoothForm IB ∞ c := by
    rw [isSmoothForm_def]
    exact χ.contMDiff.contMDiffOn.smul_section_of_tsupport hU hχU fun b hb ↦
      ((F.contMDiff (s b)).mpullback_form (hs.contMDiffAt (hU.mem_nhds hb))
        (by simp)).contMDiffWithinAt
  have hclosed : ∀ᶠ b in 𝓝 b₀, mextDeriv c b = 0 := by
    filter_upwards [χ.eventuallyEq_one.eventually_nhds, hU.mem_nhds hb₀] with b hb hbU
    rw [mextDeriv_congr_of_eventuallyEq (η := mpullback IB (IB.prod IG) s F.val)
      (hb.mono fun y hy ↦ by simp only [c, hy, Pi.one_apply, one_smul]),
      ← mpullback_mextDeriv_at ((hs.contMDiffAt (hU.mem_nhds hbU)).of_le (by simp))
        ((F.contMDiff (s b)).of_le (by simp)),
      ← mextDerivₗ_apply, mextDerivₗ_gaugeCurvature_eq_zero_of_apply_eq_zero β
        (Lie.skew_of_eq_lie hβ) (Lie.leibniz_of_eq_lie hβ) hF]
    exact mpullback_apply_eq_zero rfl
  -- A primitive of `c` near `b₀`, cut off by `χ`.
  obtain ⟨N, hN, ψ, hψ, hdψ⟩ := exists_mextDeriv_eq_nhds (I := IB) (r := ⊤) le_top hc hclosed
  refine ⟨⟨fun b ↦ χ b • ψ b, (hψ.fun_smul χ.contMDiff).mem_smoothBundleForms⟩,
    (tsupport_smul_subset_left _ _).trans hχU, ?_⟩
  filter_upwards [χ.eventuallyEq_one.eventually_nhds, hN] with b hb hbN
  rw [mextDerivₗ_apply, mextDeriv_congr_of_eventuallyEq (η := ψ)
    (hb.mono fun y hy ↦ by simp only [hy, Pi.one_apply, one_smul]), hdψ b hbN]
  simp only [c, hb.self_of_nhds, Pi.one_apply, one_smul]

omit [FiniteDimensional ℝ EG] in
/-- For a linear map `v ↦ ζ_v` to the sections of `ad P`, a projection `p` onto a subspace `W` of
the Lie algebra with basis `e_j`, and a `𝔤`-valued form `φ` on the base with coordinates
`φ_j = e_j^* ∘ p ∘ φ`, the form `Σ_j (π^* φ_j) ζ_{e_j}` takes the value `ζ_w(x)`,
`w = p (φ(dπ v))`, on the vectors `v` at `x`. -/
private theorem sum_baseFormSMul_mapCoeff_apply {k : ℕ} {W : Submodule ℝ EG}
    [FiniteDimensional ℝ W] (p : EG →L[ℝ] W) {ι : Type*} [Fintype ι] (e : Module.Basis ι ℝ W)
    (Z : EG →ₗ[ℝ] adTensorialForms G P IB IG 0) (φ : SmoothForm IB B EG k)
    (x : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) x) :
    ((∑ j, baseFormSMul (SmoothForm.mapCoeff
        ((LinearMap.toContinuousLinearMap (e.coord j)).comp p) φ) (Z (e j)) :
          adTensorialForms G P IB IG k) :
        SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v =
      evalAdTensorialForms IB IG x
        (Z (p (φ.val (proj G P x) fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)))) := by
  set w := p (φ.val (proj G P x) fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)) with hw
  have h := congrArg (evalAdTensorialForms IB IG x ∘ₗ Z ∘ₗ W.subtype) (e.sum_repr w)
  simp only [map_sum, map_smul, LinearMap.comp_apply, Submodule.subtype_apply] at h
  rw [← h]
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, _root_.sum_apply,
    baseFormSMul_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    evalAdTensorialForms_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, ← hw]

/-- **Central one-forms with a prescribed derivative.** Let `ζ_v` be the frame sections of `ad P`
with `ζ_v(s b · g) = Ad(g⁻¹) v` over an open set `U`, for the preferred local section `s` at `b₀`,
and let `p` be a projection onto the centre. For a `𝔤`-valued one-form `ψ` on the base supported
in `U` there is a tensorial one-form `a` with central values whose derivative `da` takes the value
`ζ_w(x)`, `w = p (dψ(dπ v))`, on the vectors `v` at `x`. -/
private theorem exists_adTensorialForms_mextDerivₗ_apply_eq [IG.Boundaryless]
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (b₀ : B) {U : Set B} (hU : IsOpen U)
    (hUb : U ⊆ (trivializationAt G P b₀).baseSet) (Z : EG →ₗ[ℝ] adTensorialForms G P IB IG 0)
    (hZ : ∀ v, ∀ b ∈ U, ∀ g : G,
      (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val
        (op g • preferredSection G P b₀ b) 0 = Lie.adjointContinuousLinearMap (I := IG) g⁻¹ v)
    (p : EG →L[ℝ] LinearMap.ker (β : EG →ₗ[ℝ] EG →L[ℝ] EG))
    (ψ : SmoothForm IB B EG 1) (hψ : tsupport (α := EB [⋀^Fin 1]→L[ℝ] EG) ψ.val ⊆ U) :
    ∃ a : adTensorialForms G P IB IG 1,
      (∀ x v z, β ((a : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val x v) z = 0) ∧
      ∀ x v, (mextDerivₗ (IB.prod IG) 1
          (a : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)).val x v =
        evalAdTensorialForms IB IG x (Z (p ((mextDerivₗ IB 1 ψ).val (proj G P x)
          fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)))) := by
  have hcent {y : EG} (hy : y ∈ LinearMap.ker (β : EG →ₗ[ℝ] EG →L[ℝ] EG)) :
      (y : GroupLieAlgebra IG G) ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G) :=
    (Lie.mem_center_iff_of_eq_lie hβ).2 fun z ↦ DFunLike.congr_fun (LinearMap.mem_ker.1 hy) z
  let e := Module.finBasis ℝ (LinearMap.ker (β : EG →ₗ[ℝ] EG →L[ℝ] EG))
  let c (j) : EG →L[ℝ] ℝ := (LinearMap.toContinuousLinearMap (e.coord j)).comp p
  -- The sections `ζ_{e_j}` are closed over the support of the coordinates of `ψ`.
  have hcl (j) (x : ManifoldTotalSpace G P)
      (hx : proj G P x ∈ tsupport (α := EB [⋀^Fin 1]→L[ℝ] ℝ) (SmoothForm.mapCoeff (c j) ψ).val) :
      mextDeriv (Z (e j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x = 0 := by
    rw [SmoothForm.coe_mapCoeff] at hx
    have hxU : proj G P x ∈ U := hψ (RoughForm.tsupport_mapCoeff_subset _ _ hx)
    have h := mextDeriv_ofFunction_eq_zero_of_eventuallyEq_const (I := IB.prod IG)
      (eventually_apply_eq_of_apply_op_smul_preferredSection b₀ hU hUb
        (hcent (e j).property) (hZ (e j)) hxU)
    rwa [← RoughForm.eq_ofFunction] at h
  -- Over `U` the value `ζ_w(x) = Ad(g⁻¹) w` is central for a central `w`.
  have hcentral {x : ManifoldTotalSpace G P} (hx : proj G P x ∈ U) {w : EG}
      (hw : w ∈ LinearMap.ker (β : EG →ₗ[ℝ] EG →L[ℝ] EG)) (z : EG) :
      β (evalAdTensorialForms IB IG x (Z w)) z = 0 := by
    have hval : evalAdTensorialForms IB IG x (Z w) =
        Lie.tangentAd (I := IG) (ManifoldTotalSpace.fiberCoord G P b₀ x)⁻¹ w := by
      refine Eq.trans ?_ (Lie.tangentAd_apply _ _).symm
      rw [← hZ w _ hx, op_fiberCoord_smul_preferredSection (hUb hx), evalAdTensorialForms_apply]
    rw [hval]
    exact (Lie.mem_center_iff_of_eq_lie hβ).1
      ((LieEquiv.apply_mem_center_iff (Lie.tangentAd _)).2 (hcent hw)) z
  refine ⟨∑ j, baseFormSMul (SmoothForm.mapCoeff (c j) ψ) (Z (e j)), fun x v z ↦ ?_,
    fun x v ↦ ?_⟩
  · rw [sum_baseFormSMul_mapCoeff_apply p e Z ψ x v]
    by_cases hx : proj G P x ∈ U
    · exact hcentral hx (Subtype.property _) z
    · have h0 : ψ.val (proj G P x) = 0 :=
        image_eq_zero_of_notMem_tsupport (α := EB [⋀^Fin 1]→L[ℝ] EG) fun h ↦ hx (hψ h)
      have h0v : ψ.val (proj G P x) (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)) = 0 := by
        rw [h0]
        -- The zero map at `π x` is applied to images of tangent vectors at `x`, through the
        -- identification of both tangent spaces with `EB`, so `zero_apply` does not match.
        rfl
      rw [h0v, map_zero, Submodule.coe_zero, map_zero, map_zero, map_zero, zero_apply]
  · rw [← sum_baseFormSMul_mapCoeff_apply p e Z, AddSubmonoidClass.coe_finsetSum,
      AddSubmonoidClass.coe_finsetSum, map_sum]
    refine congrArg (fun φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2 ↦ φ.val x v)
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [mextDerivₗ_coe_baseFormSMul _ _ (hcl j), SmoothForm.mextDerivₗ_mapCoeff]

end Flattening

namespace IsConnectionForm

variable [FiniteDimensional ℝ EG] [IG.Boundaryless]
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
include hβ hA

variable [IB.Boundaryless] [FiniteDimensional ℝ EB]

omit hβ in
/-- **Local uniqueness of parallel sections.** For a connection form `A` which is flat near a
point `x₀` of the total space, a section `ξ` of `ad P` that is parallel at every point
over an open set `W` of the base and vanishes at the point `x₀` over `W` vanishes at every point
over a neighbourhood of the base point of `x₀`. -/
theorem eventually_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero
    {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0}
    (hξ : IsAdTensorialForm ξ) {W : Set B} (hW : IsOpen W)
    (hd : ∀ x, proj G P x ∈ W → (gaugeCovariantDeriv β A ξ).val x = 0)
    {x₀ : ManifoldTotalSpace G P}
    (hF : ∀ᶠ x in 𝓝 x₀, (gaugeCurvature β A).val x = 0)
    (hx₀ : proj G P x₀ ∈ W) (h0 : ξ.val x₀ 0 = 0) :
    ∀ᶠ b in 𝓝 (proj G P x₀), ∀ x, proj G P x = b → ξ.val x 0 = 0 := by
  have : LocallyConnectedSpace HB := IB.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace B := ChartedSpace.locallyConnectedSpace HB B
  -- A horizontal local section `s` through `x₀`, over an open set `V`.
  obtain ⟨V, hV, hx₀V, s, hs, hsx₀⟩ :=
    hA.exists_isHorizontalSectionOn_of_eventually_gaugeCurvature_eq_zero hF
  set O := connectedComponentIn (V ∩ W) (proj G P x₀)
  have hO : IsOpen O := (hV.inter hW).connectedComponentIn
  have hOVW : O ⊆ V ∩ W := connectedComponentIn_subset _ _
  have hxO : proj G P x₀ ∈ O := mem_connectedComponentIn ⟨hx₀V, hx₀⟩
  have hξd : MDifferentiable (IB.prod IG) 𝓘(ℝ, EG) (fun y ↦ ξ.val y 0) :=
    ξ.contMDiff_apply_zero.mdifferentiable (by simp)
  -- Along `s`, the section `ξ` has zero derivative over `O`, so it is constant there.
  have hzero (b : B) (hb : b ∈ O) :
      mfderiv IB 𝓘(ℝ, EG) (fun b ↦ ξ.val (s b) 0) b = 0 := by
    have hsb := hs.mdifferentiableAt hV (hOVW hb).1
    ext u
    rw [show (fun b ↦ ξ.val (s b) 0) = (fun y ↦ ξ.val y 0) ∘ s from rfl,
      mfderiv_comp_apply b (hξd _) hsb,
      ← gaugeCovariantDeriv_val_eq_mfderiv_of_mem_horizontalDistribution (β := β)
        (hs.mfderiv_mem b (hOVW hb).1 u),
      hd _ (by rw [hs.proj_apply b (hOVW hb).1]; exact (hOVW hb).2)]
    -- Both sides are zero: the zero alternating map applied to `![u]`, and the zero linear map
    -- applied to `u`, with values in the tangent space of `𝔤`, which is `𝔤` itself.
    rfl
  have hconst (b : B) (hb : b ∈ O) : ξ.val (s b) 0 = ξ.val (s (proj G P x₀)) 0 :=
    MDifferentiableOn.apply_eq_of_mfderiv_eq_zero
      (fun b hb ↦ (hξd _).comp_mdifferentiableWithinAt b
        (hs.mdifferentiableAt hV (hOVW hb).1).mdifferentiableWithinAt)
      hO isPreconnected_connectedComponentIn hzero hb hxO
  filter_upwards [hO.mem_nhds hxO] with b hb x hxb
  -- The point `x` is a right translate of `s b`, and `ξ` is equivariant.
  obtain ⟨g, rfl⟩ := ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G
    ((hs.proj_apply b (hOVW hb).1).trans hxb.symm)
  rw [hξ.apply_op_smul_zero, hconst b hb, hsx₀, h0]
  exact (Lie.adjointContinuousLinearMap (I := IG) g⁻¹).map_zero

omit [FiniteDimensional ℝ EB] in
/-- **The covariant derivative of a product with a form on the base.** If a section `ζ` of `ad P`
is parallel at every point over the support of a real one-form `b` on the base, then
`d_A ((π^* b) ζ) = (π^* db) ζ`: the Leibniz rule
`d_A ((π^* b) ζ) = (π^* db) ζ - π^* b ∧ d_A ζ` loses its second term. -/
theorem adCovariantExtDeriv_baseFormSMul (b : SmoothForm IB B ℝ 1)
    (ζ : adTensorialForms G P IB IG 0)
    (hζ : ∀ x, proj G P x ∈ tsupport (α := EB [⋀^Fin 1]→L[ℝ] ℝ) b.val →
      (gaugeCovariantDeriv β A (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).val
        x = 0) :
    adCovariantExtDeriv hβ hA (baseFormSMul b ζ) = baseFormSMul (mextDerivₗ IB 1 b) ζ := by
  have hπ := ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG
  have hdb' : mextDeriv (SmoothForm.mpullback (proj G P) hπ b).val =
      (SmoothForm.mpullback (proj G P) hπ (mextDerivₗ IB 1 b)).val := by
    rw [← mextDerivₗ_apply, SmoothForm.mextDerivₗ_mpullback]
  refine adTensorialForms_ext fun x v ↦ ?_
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hv, coe_adCovariantExtDeriv, gaugeCovariantExtDeriv_val, coe_baseFormSMul, coe_baseFormSMul,
    SmoothForm.coe_wedgeWith, SmoothForm.mextDeriv_wedgeWith_apply_one_zero,
    SmoothForm.coe_wedgeWith, hdb']
  simp only [RoughForm.wedgeWith_apply_zero_right, ContinuousLinearMap.lsmul_apply]
  -- The remaining terms are `-(π^* b)(v) d_A ζ (w) + (π^* b)(w) d_A ζ (v)`, which vanish: either
  -- `ζ` is parallel at `x`, or `π^* b` vanishes at `x`.
  by_cases hx : proj G P x ∈ tsupport (α := EB [⋀^Fin 1]→L[ℝ] ℝ) b.val
  · have h0 (u : TangentSpace (IB.prod IG) x) :
        mextDeriv (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x ![u] =
          -β (A.val x ![u])
            ((ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) := by
      have h := gaugeCovariantDeriv_val β A ζ x ![u]
      rw [hζ x hx] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    rw [h0, h0]
    simp only [map_smul, smul_neg]
    abel
  · have h0 (u : TangentSpace (IB.prod IG) x) :
        (SmoothForm.mpullback (proj G P) hπ b).val x ![u] = 0 := by
      rw [SmoothForm.mpullback_apply, image_eq_zero_of_notMem_tsupport hx]
      -- The zero map at `π x` is applied to images of tangent vectors at `x`, through the
      -- identification of both tangent spaces with `EB`, so `zero_apply` does not match.
      rfl
    rw [h0, h0]
    simp

/-- **Local parallel frames of the adjoint bundle of a locally flat connection.** If `A` is flat
over a neighbourhood of a point `b₀` of the base, then `b₀` has arbitrarily small open
neighbourhoods `U` with a linear map `v ↦ ζ_v` from the Lie algebra to the sections of `ad P` such
that every `ζ_v` is parallel at every point over `U`, and over every point `x` with base point in
`U` there is `g ∈ G` with `ζ_v(x) = Ad(g) v` for every `v`. -/
theorem exists_parallelFrame [T2Space B] {b₀ : B}
    (hF : ∀ᶠ b in 𝓝 b₀, ∀ x, proj G P x = b → (gaugeCurvature β A).val x = 0) {N : Set B}
    (hN : N ∈ 𝓝 b₀) :
    ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧ U ⊆ N ∧
      ∃ Z : EG →ₗ[ℝ] adTensorialForms G P IB IG 0,
        (∀ x, proj G P x ∈ U → ∃ g : G, ∀ v,
          (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
            Lie.adjointContinuousLinearMap (I := IG) g v) ∧
        ∀ v x, proj G P x ∈ U →
          (gaugeCovariantDeriv β A
            (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).val x = 0 := by
  -- A horizontal local section `s` over an open set `V` through a point over `b₀`.
  obtain ⟨x₀, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b₀
  obtain ⟨V, hV, hx₀V, s, hs, -⟩ :=
    hA.exists_isHorizontalSectionOn_of_eventually_gaugeCurvature_eq_zero
      ((((ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).continuous.tendsto x₀).eventually hF).mono
        fun _ hx ↦ hx _ rfl)
  -- Sections `ζ_v` of `ad P` with `ζ_v(s b · g) = Ad(g⁻¹) v` for `b` in an open set `U₀`.
  obtain ⟨U₀, hU₀, hx₀U₀, hU₀V, Z, hZ⟩ :=
    exists_linearMap_adTensorialForms_zero_apply_op_smul_eq hV hs.contMDiffOn hs.proj_apply hx₀V
  refine ⟨U₀ ∩ interior N, hU₀.inter isOpen_interior, ⟨hx₀U₀, mem_interior_iff_mem_nhds.2 hN⟩,
    fun b hb ↦ interior_subset hb.2, Z, fun x hx ↦ ?_, fun v x hx ↦ ?_⟩ <;>
    obtain ⟨g, hg⟩ := ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G
      (hs.proj_apply _ (hU₀V hx.1))
  · exact ⟨g⁻¹, fun v ↦ hg ▸ hZ v _ hx.1 g⟩
  · -- Along the horizontal section `s · g` through `x`, `ζ_v` is the constant `Ad(g⁻¹) v`.
    refine gaugeCovariantDeriv_val_eq_zero_of_mfderiv_eq_zero hβ hA
      (mem_adTensorialForms.1 (Z v).property) ?_
    rw [← hg]
    exact fun w hw ↦ mfderiv_apply_eq_zero_of_isHorizontalSectionOn hA (hs.op_smul hA hV g) hV
      (hU₀V hx.1)
      ((SmoothForm.contMDiff_apply_zero
        (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).mdifferentiable (by simp) _)
      (Filter.eventually_of_mem (hU₀.mem_nhds hx.1) fun b' hb' ↦ hZ v b' hb' g) hw

/-! ### Curvature with central values -/

/-- **Local flattening by a central one-form.** Let the curvature of `A` take central values,
`[F_A(v, w), z] = 0`. Then every point `b₀` of the base has a neighbourhood over which `A + a` is
flat, for a tensorial one-form `a` with central values, `[a(v), z] = 0`. For a local section `s` of
`P` through a point over `b₀`, the form `s^* F_A` is closed near `b₀`, so it is `dψ` there for a
one-form `ψ` on the base with central values. The tensorial form `a` with `s^* a = -ψ` has
`F_(A + a) = F_A + da = 0` near `b₀`. -/
theorem exists_eventually_gaugeCurvature_add_eq_zero_of_apply_gaugeCurvature_eq_zero [T2Space B]
    (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0) (b₀ : B) :
    ∃ a : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1, IsAdTensorialForm a ∧
      (∀ x v z, β (a.val x v) z = 0) ∧
      ∀ᶠ b in 𝓝 b₀, ∀ x, proj G P x = b → (gaugeCurvature β (A + a)).val x = 0 := by
  -- The frame sections `ζ_v` with `ζ_v(s b · g) = Ad(g⁻¹) v` over a neighbourhood `U` of `b₀`.
  have hs := contMDiffOn_preferredSection (n := ∞) (IB := IB) (IG := IG) (G := G) (P := P) b₀
  obtain ⟨U, hU, hb₀U, hUb, Z, hZ⟩ := exists_linearMap_adTensorialForms_zero_apply_op_smul_eq
    (trivializationAt G P b₀).open_baseSet hs (fun b hb ↦ proj_preferredSection hb)
    (mem_baseSet_trivializationAt G P b₀)
  obtain ⟨ψ, hψU, hdψ⟩ := exists_eventually_mextDerivₗ_eq_mpullback_gaugeCurvature hβ hF hU
    (hs.mono hUb) hb₀U
  -- A projection `p` onto the centre, and the form `a` with `s^* a = p ∘ ψ`.
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional
    (LinearMap.ker (β : EG →ₗ[ℝ] EG →L[ℝ] EG))
  obtain ⟨a, hacent, hda⟩ :=
    exists_adTensorialForms_mextDerivₗ_apply_eq hβ b₀ hU hUb Z hZ p ψ hψU
  have hcent (x v z) : β ((-(a : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)).val x v)
      z = 0 := by
    rw [Submodule.coe_neg, Pi.neg_apply, neg_apply, map_neg, neg_apply, hacent, neg_zero]
  refine ⟨-a, mem_adTensorialForms.1 (neg_mem a.property), hcent, ?_⟩
  filter_upwards [hdψ, hU.mem_nhds hb₀U] with b hb hbU x hx
  subst hx
  rw [gaugeCurvature_add_of_apply_eq_zero β (Lie.skew_of_eq_lie hβ) hcent, map_neg,
    ← sub_eq_add_neg, Submodule.coe_sub, Pi.sub_apply, sub_eq_zero]
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [hda x v, hb, mpullback_apply]
  -- Both sides are `Ad(g⁻¹) F_A(ds dπ v)`, for `x = s(π x) · g`.
  set u := fun i ↦ mfderiv IB (IB.prod IG) (preferredSection G P b₀) (proj G P x)
    (mfderiv (IB.prod IG) IB (proj G P) x (v i))
  have hpF : (p ((gaugeCurvature β A).val (preferredSection G P b₀ (proj G P x)) u) : EG) =
      (gaugeCurvature β A).val (preferredSection G P b₀ (proj G P x)) u :=
    congrArg Subtype.val (hp ⟨_, LinearMap.mem_ker.2 (ContinuousLinearMap.ext (hF _ u))⟩)
  have hx := op_fiberCoord_smul_preferredSection (hUb hbU)
  refine ((hA.isAdTensorialForm_gaugeCurvature hβ).apply_eq_adjointContinuousLinearMap_apply _ hx
    u v fun i ↦ (mfderiv_proj_mfderiv_preferredSection (hUb hbU) _).symm).trans ?_
  rw [← hZ _ _ hbU, hx]
  exact (evalAdTensorialForms_apply _ _).symm.trans
    (congrArg (fun y ↦ evalAdTensorialForms IB IG x (Z y)) hpF.symm)

/-- **Local parallel frames for a curvature with central values.** If the curvature of `A` takes
central values, then every point `b₀` of the base has arbitrarily small open neighbourhoods `U`
with a linear map `v ↦ ζ_v` from the Lie algebra to the sections of `ad P` such that every `ζ_v` is
parallel at every point over `U`, and over every point `x` with base point in `U` there is `g ∈ G`
with `ζ_v(x) = Ad(g) v` for every `v`. Near `b₀` the connection `A + a` is flat for a one-form `a`
with central values, and its parallel frames are parallel for `A`. -/
theorem exists_parallelFrame_of_apply_gaugeCurvature_eq_zero [T2Space B]
    (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0) {b₀ : B} {N : Set B}
    (hN : N ∈ 𝓝 b₀) :
    ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧ U ⊆ N ∧
      ∃ Z : EG →ₗ[ℝ] adTensorialForms G P IB IG 0,
        (∀ x, proj G P x ∈ U → ∃ g : G, ∀ v,
          (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
            Lie.adjointContinuousLinearMap (I := IG) g v) ∧
        ∀ v x, proj G P x ∈ U →
          (gaugeCovariantDeriv β A
            (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).val x = 0 := by
  obtain ⟨a, ha, hcent, hflat⟩ :=
    exists_eventually_gaugeCurvature_add_eq_zero_of_apply_gaugeCurvature_eq_zero hβ hA hF b₀
  rw [← gaugeCovariantDeriv_add_of_apply_eq_zero β hcent]
  exact (hA.add_isAdTensorialForm ha).exists_parallelFrame hβ hflat hN

/-- **Local uniqueness of parallel sections for a curvature with central values.** If the
curvature of `A` takes central values, a section `ξ` of `ad P` that is parallel at every point over
an open set `W` of the base and vanishes at a point `x₀` over `W` vanishes at every point over a
neighbourhood of the base point of `x₀`. -/
theorem eventually_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero_of_apply_gaugeCurvature_eq_zero
    [T2Space B] (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0)
    {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0}
    (hξ : IsAdTensorialForm ξ) {W : Set B} (hW : IsOpen W)
    (hd : ∀ x, proj G P x ∈ W → (gaugeCovariantDeriv β A ξ).val x = 0)
    {x₀ : ManifoldTotalSpace G P} (hx₀ : proj G P x₀ ∈ W) (h0 : ξ.val x₀ 0 = 0) :
    ∀ᶠ b in 𝓝 (proj G P x₀), ∀ x, proj G P x = b → ξ.val x 0 = 0 := by
  -- Near `π x₀`, `A + a` is flat for a central `a`, which does not change `d_A ξ`.
  obtain ⟨a, ha, hcent, hflat⟩ :=
    exists_eventually_gaugeCurvature_add_eq_zero_of_apply_gaugeCurvature_eq_zero hβ hA hF
      (proj G P x₀)
  exact (hA.add_isAdTensorialForm ha).eventually_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero hξ
    hW (fun x hx ↦ by rw [gaugeCovariantDeriv_add_of_apply_eq_zero β hcent, hd x hx])
    ((((ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).continuous.tendsto x₀).eventually
      hflat).mono fun _ h ↦ h _ rfl) hx₀ h0

end IsConnectionForm

end TauCeti.PrincipalBundle
