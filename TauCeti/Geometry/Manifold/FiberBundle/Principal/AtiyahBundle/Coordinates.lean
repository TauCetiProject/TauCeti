/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Module
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.FundamentalVectorField
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
public import TauCeti.Geometry.Lie.MaurerCartan.Right

/-!
# Invariant coordinates on the tangent bundle of a principal bundle

Let `π : P → B` be a smooth principal bundle with structure group `G`, a real Lie group with Lie
algebra `𝔤`. The preferred trivialization of `P` at a point `b` of the base gives a fibre
coordinate `g : P → G` over a neighbourhood of `b`, with `g (x · h) = g (x) h`. The **invariant
coordinates** at `b` of a tangent vector `v` at `x`
(`TauCeti.PrincipalBundle.invariantCoord`) are

* the coordinates of `dπ v` in the preferred chart at `b` of the tangent bundle of `B`, and
* the vector `dg v`, moved to the identity of `G` by a right translation.

They do not change when `v` is moved by the right action of `G` on the tangent bundle, and they
determine `v` once its base point is known. So they are the coordinates on the quotient of the
tangent bundle by `G`, from which `TauCeti.AtiyahBundle` is glued. The fundamental vector of `ξ` at
`x` has the coordinates `(0, Ad_g ξ)`.

The inverse construction is along the preferred section `s` of `P` at `b`, where the fibre
coordinate is `1`: the vector at `s y` with coordinates `(u, X)` is `ds u + X♯`
(`TauCeti.PrincipalBundle.invariantLift`).

## Main definitions

* `TauCeti.PrincipalBundle.invariantCoord`: the invariant coordinates of a tangent vector.
* `TauCeti.PrincipalBundle.invariantLift`: the tangent vector at a point of the preferred section
  with given invariant coordinates.

## Main results

* `TauCeti.PrincipalBundle.invariantCoord_mfderiv_op_smul`: invariance under the right action.
* `TauCeti.PrincipalBundle.invariantCoord_rightFundamentalVectorField`: the coordinates of a
  fundamental vector.
* `TauCeti.PrincipalBundle.invariantCoord_injective`: injectivity on each tangent space.
* `TauCeti.PrincipalBundle.contMDiffAt_invariantCoord` and
  `TauCeti.PrincipalBundle.contMDiffAt_invariantLift`: both constructions are smooth.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  Theorem 10.18(1)–(2), pp. 98–99.
-/

public section

noncomputable section

open Bundle Filter Function Manifold MulOpposite Set
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj fiberCoord contMDiffAt_fiberCoord mdifferentiableAt_proj
  eventually_mem_baseSet_trivializationAt)
open TauCeti.Lie (AdjointModule adjointContinuousLinearMap)

namespace TauCeti.PrincipalBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G]

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
variable (IB IG) in
/-- The **invariant coordinates** of a tangent vector `v` at a point `x` of the total space of `P`,
in the preferred charts at `b` of the base and of `P`: the coordinates of `dπ v` in the tangent
bundle of `B`, and the vector `dg v` moved back to the identity by a right translation, where `g`
is the fibre coordinate at `b`. -/
def invariantCoord (b : B) (x : ManifoldTotalSpace G P) :
    TangentSpace (IB.prod IG) x →L[ℝ] EB × AdjointModule IG G :=
  (((trivializationAt EB (TangentSpace IB) b).continuousLinearMapAt ℝ (proj G P x)).comp
    (mfderiv (IB.prod IG) IB (proj G P) x)).prod
  ((AdjointModule.of (I := IG) (G := G)).toContinuousLinearMap.comp
    ((rightMaurerCartanMap IG (fiberCoord G P b x)).comp
      (mfderiv (IB.prod IG) IG (fiberCoord G P b) x)))

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The two components of the invariant coordinates of a tangent vector. -/
theorem invariantCoord_apply (b : B) (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) :
    invariantCoord IB IG b x v =
      ((trivializationAt EB (TangentSpace IB) b).continuousLinearMapAt ℝ (proj G P x)
          (mfderiv (IB.prod IG) IB (proj G P) x v),
        AdjointModule.of (I := IG) (G := G) (rightMaurerCartanMap IG (fiberCoord G P b x)
          (mfderiv (IB.prod IG) IG (fiberCoord G P b) x v))) :=
  (rfl)

variable [ContMDiffFiberBundle ∞ G P IB IG]

/-- **Invariance.** The coordinates do not change under the right action. -/
theorem invariantCoord_mfderiv_op_smul {b : B} {x : ManifoldTotalSpace G P}
    (hx : proj G P x ∈ (trivializationAt G P b).baseSet) (g : G)
    (v : TangentSpace (IB.prod IG) x) :
    invariantCoord IB IG b (op g • x)
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v) =
      invariantCoord IB IG b x v := by
  have : ContMDiffFiberBundle 1 G P IB IG := .of_le (n := ∞) (by simp)
  rw [invariantCoord_apply, invariantCoord_apply, mfderiv_proj_mfderiv_op_smul,
    ManifoldTotalSpace.proj_smul, mfderiv_fiberCoord_mfderiv_op_smul hx, fiberCoord_op_smul hx,
    rightMaurerCartanMap_mfderiv_mul_right]

/-- The invariant coordinates of the fundamental vector of `ξ` at `x` are `(0, g • ξ)`, where `g` is
the fibre coordinate of `x`. -/
theorem invariantCoord_rightFundamentalVectorField {b : B} {x : ManifoldTotalSpace G P}
    (hx : proj G P x ∈ (trivializationAt G P b).baseSet) (ξ : GroupLieAlgebra IG G) :
    invariantCoord IB IG b x (rightFundamentalVectorField (IB.prod IG) ξ x) =
      (0, fiberCoord G P b x • AdjointModule.of ξ) := by
  have : ContMDiffFiberBundle 1 G P IB IG := .of_le (n := ∞) (by simp)
  rw [invariantCoord_apply, mfderiv_proj_rightFundamentalVectorField,
    mfderiv_fiberCoord_rightFundamentalVectorField hx,
    rightMaurerCartanMap_mulInvariantVectorField, map_zero, AdjointModule.smul_of]

/-- Over the domain of the charts at `b` a tangent vector at a given point is determined by its
invariant coordinates. -/
theorem invariantCoord_injective {b : B} {x : ManifoldTotalSpace G P}
    (hx : proj G P x ∈ (trivializationAt G P b).baseSet)
    (hx' : proj G P x ∈ (chartAt HB b).source) :
    Injective (invariantCoord IB IG b x) := by
  have : ContMDiffFiberBundle 1 G P IB IG := .of_le (n := ∞) (by simp)
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have h₁ : mfderiv (IB.prod IG) IB (proj G P) x v = 0 := by
    have h := congrArg Prod.fst hv
    rw [invariantCoord_apply] at h
    have h' := congrArg ((trivializationAt EB (TangentSpace IB) b).symmL ℝ (proj G P x)) h
    rwa [Bundle.Trivialization.symmL_continuousLinearMapAt _ (by simpa using hx'),
      Prod.fst_zero, map_zero] at h'
  have h₂ : v ∈ LinearMap.range (rightFundamentalLinearMap IB IG x) := by
    rw [range_rightFundamentalLinearMap_eq_ker_mfderiv_proj]
    exact h₁
  obtain ⟨ξ, rfl⟩ := h₂
  rw [rightFundamentalLinearMap_apply, invariantCoord_rightFundamentalVectorField hx] at hv
  have h := congrArg Prod.snd hv
  rw [Prod.snd_zero, smul_eq_zero_iff_eq, map_eq_zero_iff _ AdjointModule.of.injective] at h
  rw [rightFundamentalLinearMap_apply, h, rightFundamentalVectorField_zero, Pi.zero_apply]

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The invariant coordinates are smooth functions on the tangent bundle of the total space, over
the domain of the charts at `b`. -/
theorem contMDiffAt_invariantCoord {b : B} {v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)}
    (hv : proj G P v.proj ∈ (trivializationAt G P b).baseSet)
    (hv' : proj G P v.proj ∈ (chartAt HB b).source) :
    ContMDiffAt (IB.prod IG).tangent 𝓘(ℝ, EB × AdjointModule IG G) ∞
      (fun w : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        invariantCoord IB IG b w.proj w.snd) v := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  refine ContMDiffAt.prodMk ?_ ?_
  · have h₁ := (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).contMDiff_tangentMap (m := ∞)
      (by simp)
    have hmem : tangentMap (IB.prod IG) IB (proj G P) v ∈
        (trivializationAt EB (TangentSpace IB) b).source := by
      rw [Trivialization.mem_source]
      simpa using hv'
    have h₂ := (((trivializationAt EB (TangentSpace IB) b).contMDiffOn (IB := IB) (n := ∞)
      ).contMDiffAt ((trivializationAt EB (TangentSpace IB) b).open_source.mem_nhds hmem)).snd
    refine (h₂.comp v (h₁ v)).congr_of_eventuallyEq ?_
    have hU : ∀ᶠ w in 𝓝 v, proj G P w.proj ∈ (chartAt HB b).source :=
      (h₁.continuous.continuousAt.eventually
        (((chartAt HB b).open_source.preimage
          (FiberBundle.continuous_proj EB (TangentSpace IB))).mem_nhds hv'))
    filter_upwards [hU] with w hw
    exact Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
      (e := trivializationAt EB (TangentSpace IB) b) (by simpa using hw) _
  · have h₁ : ContMDiffAt (IB.prod IG).tangent IG.tangent ∞
        (tangentMap (IB.prod IG) IG (fiberCoord G P b)) v :=
      (contMDiffAt_fiberCoord (n := ∞) hv).contMDiffAt_tangentMap (by simp)
    -- The Lie algebra is the model space `EG` by definition.
    exact (show EG →L[ℝ] AdjointModule IG G from
      (AdjointModule.of (I := IG) (G := G)).toContinuousLinearMap).contMDiff.contMDiffAt.comp v
      ((contMDiff_rightMaurerCartanMap (I := IG) (G := G)).contMDiffAt.comp v h₁)

/-! ### Tangent vectors with given invariant coordinates -/

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [PrincipalBundle G P] in
variable (IB IG G P) in
/-- The tangent vector with invariant coordinates `(u, X)` at the point over `y` of the preferred
section `s` at `b`: the sum of the image under `ds` of the vector of `T_y B` with coordinates `u`
and of the fundamental vector of `X`. -/
def invariantLift (b y : B) :
    EB × AdjointModule IG G →L[ℝ] TangentSpace (IB.prod IG) (preferredSection G P b y) :=
  ((mfderiv IB (IB.prod IG) (preferredSection G P b) y).comp
    ((trivializationAt EB (TangentSpace IB) b).symmL ℝ y)).coprod
  ((mfderiv IG (IB.prod IG) (fun g : G ↦ op g • preferredSection G P b y) 1).comp
    (AdjointModule.of (I := IG) (G := G)).symm.toContinuousLinearMap)

omit [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P] in
/-- The vector with coordinates `c` is the sum of a vector tangent to the preferred section and of a
fundamental vector. -/
theorem invariantLift_apply (b y : B) (c : EB × AdjointModule IG G) :
    invariantLift IB IG G P b y c =
      mfderiv IB (IB.prod IG) (preferredSection G P b) y
          ((trivializationAt EB (TangentSpace IB) b).symmL ℝ y c.1) +
        rightFundamentalVectorField (IB.prod IG) (AdjointModule.of.symm c.2)
          (preferredSection G P b y) := by
  rw [rightFundamentalVectorField_apply]
  -- What remains is the definition of `invariantLift`, applied to `c`.
  rfl

/-- `invariantLift` has the prescribed invariant coordinates. -/
theorem invariantCoord_invariantLift {b y : B} (hy : y ∈ (trivializationAt G P b).baseSet)
    (hy' : y ∈ (chartAt HB b).source) (c : EB × AdjointModule IG G) :
    invariantCoord IB IG b (preferredSection G P b y) (invariantLift IB IG G P b y c) = c := by
  have : ContMDiffFiberBundle 1 G P IB IG := .of_le (n := ∞) (by simp)
  have hs : proj G P (preferredSection G P b y) = y := proj_preferredSection hy
  have hsmem : proj G P (preferredSection G P b y) ∈ (trivializationAt G P b).baseSet := by
    rwa [hs]
  rw [invariantLift_apply, map_add, invariantCoord_rightFundamentalVectorField hsmem,
    fiberCoord_preferredSection hy, one_smul, ContinuousLinearEquiv.apply_symm_apply]
  -- The fibre coordinate is constant along the preferred section.
  have hconst : fiberCoord G P b ∘ preferredSection G P b =ᶠ[𝓝 y] fun _ ↦ 1 := by
    filter_upwards [(trivializationAt G P b).open_baseSet.mem_nhds hy] with z hz
    exact fiberCoord_preferredSection hz
  have hd : mfderiv (IB.prod IG) IG (fiberCoord G P b) (preferredSection G P b y)
      (mfderiv IB (IB.prod IG) (preferredSection G P b) y
        ((trivializationAt EB (TangentSpace IB) b).symmL ℝ y c.1)) = 0 := by
    have h := mfderiv_comp_apply y ((contMDiffAt_fiberCoord (n := 1) (IB := IB) (IF := IG)
      hsmem).mdifferentiableAt one_ne_zero)
      (((contMDiffOn_preferredSection (n := 1) (IB := IB) (IG := IG) b).contMDiffAt
        ((trivializationAt G P b).open_baseSet.mem_nhds hy)).mdifferentiableAt one_ne_zero)
      ((trivializationAt EB (TangentSpace IB) b).symmL ℝ y c.1)
    rw [hconst.mfderiv_eq, mfderiv_const] at h
    exact h.symm
  rw [invariantCoord_apply, mfderiv_proj_mfderiv_preferredSection hy, hd, map_zero, map_zero, hs,
    Trivialization.continuousLinearMapAt_symmL _ (by simpa using hy')]
  simp

/-- `invariantLift` inverts the invariant coordinates along the preferred section. -/
theorem invariantLift_invariantCoord {b y : B} (hy : y ∈ (trivializationAt G P b).baseSet)
    (hy' : y ∈ (chartAt HB b).source)
    (v : TangentSpace (IB.prod IG) (preferredSection G P b y)) :
    invariantLift IB IG G P b y (invariantCoord IB IG b (preferredSection G P b y) v) = v :=
  invariantCoord_injective (by rwa [proj_preferredSection hy]) (by rwa [proj_preferredSection hy])
    (invariantCoord_invariantLift hy hy' _)

omit [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G] in
/-- The tangent vector with coordinates `u` in the preferred chart at `b` depends smoothly on its
base point and on `u`. -/
private theorem contMDiffAt_mk_symmL {b y : B} (hy : y ∈ (chartAt HB b).source) (u : EB) :
    ContMDiffAt (IB.prod 𝓘(ℝ, EB)) IB.tangent ∞
      (fun q : B × EB ↦ (⟨q.1, (trivializationAt EB (TangentSpace IB) b).symmL ℝ q.1 q.2⟩ :
        TangentBundle IB B)) (y, u) := by
  set e := trivializationAt EB (TangentSpace IB) b
  have hmem : (y, u) ∈ e.target := e.mem_target.2 (by simpa [e] using hy)
  refine ((e.contMDiffOn_symm (IB := IB) (n := ∞)).contMDiffAt
    (e.open_target.mem_nhds hmem)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    ((chartAt HB b).open_source.mem_nhds hy)] with q hq
  have hqe : q.1 ∈ e.baseSet := by simpa [e] using hq
  rw [← e.mk_symm hqe, Trivialization.symmL_apply _ hqe]

/-- The inclusion of the tangent space at the identity of `G` in the tangent bundle is smooth. -/
private theorem contMDiff_mk_one :
    ContMDiff 𝓘(ℝ, EG) IG.tangent ∞ (fun X : EG ↦ (⟨(1 : G), X⟩ : TangentBundle IG G)) := by
  intro X
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_const, ((show EG →L[ℝ] EG from ((trivializationAt EG (TangentSpace IG)
    (1 : G)).continuousLinearMapAt ℝ 1)).contMDiff.contMDiffAt).congr_of_eventuallyEq
      (.of_forall fun Y ↦ ?_)⟩
  exact (Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
    (e := trivializationAt EG (TangentSpace IG) (1 : G))
      (mem_baseSet_trivializationAt EG (TangentSpace IG) 1) _).symm

/-- The tangent vector with given invariant coordinates depends smoothly on the base point and on
the coordinates. -/
theorem contMDiffAt_invariantLift {b y : B} (hy : y ∈ (trivializationAt G P b).baseSet)
    (hy' : y ∈ (chartAt HB b).source) (c : EB × AdjointModule IG G) :
    ContMDiffAt (IB.prod 𝓘(ℝ, EB × AdjointModule IG G)) (IB.prod IG).tangent ∞
      (fun q : B × (EB × AdjointModule IG G) ↦
        (⟨preferredSection G P b q.1, invariantLift IB IG G P b q.1 q.2⟩ :
          TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) (y, c) := by
  -- The vector is the image of `(u, X)` under the derivative of `Ψ (z, g) = s z · g` at `(z, 1)`.
  set Ψ : B × G → ManifoldTotalSpace G P := fun q ↦ op q.2 • preferredSection G P b q.1
  have hΨ {z : B} (hz : z ∈ (trivializationAt G P b).baseSet) (g : G) :
      ContMDiffAt (IB.prod IG) (IB.prod IG) ∞ Ψ (z, g) :=
    (contMDiff_op_smul (n := ∞) (IB := IB) (IG := IG)).contMDiffAt.comp (z, g)
      ((((contMDiffOn_preferredSection (n := ∞) (IB := IB) (IG := IG) b).contMDiffAt
        ((trivializationAt G P b).open_baseSet.mem_nhds hz)).comp (z, g)
          contMDiffAt_fst).prodMk contMDiffAt_snd)
  have hbase : ContMDiffAt (IB.prod 𝓘(ℝ, EB × AdjointModule IG G)) IB.tangent ∞
      (fun q : B × (EB × AdjointModule IG G) ↦
        (⟨q.1, (trivializationAt EB (TangentSpace IB) b).symmL ℝ q.1 q.2.1⟩ :
          TangentBundle IB B)) (y, c) :=
    (contMDiffAt_mk_symmL hy' c.1).comp (y, c) (contMDiffAt_fst.prodMk
      ((ContinuousLinearMap.fst ℝ EB (AdjointModule IG G)).contMDiff.contMDiffAt.comp (y, c)
        contMDiffAt_snd))
  have hgroup : ContMDiffAt (IB.prod 𝓘(ℝ, EB × AdjointModule IG G)) IG.tangent ∞
      (fun q : B × (EB × AdjointModule IG G) ↦
        (⟨1, (AdjointModule.of (I := IG) (G := G)).symm q.2.2⟩ : TangentBundle IG G)) (y, c) :=
    (contMDiff_mk_one (IG := IG) (G := G)).contMDiffAt.comp (y, c)
      -- The Lie algebra is the model space `EG` by definition.
      (((show AdjointModule IG G →L[ℝ] EG from
        (AdjointModule.of (I := IG) (G := G)).symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.snd ℝ EB (AdjointModule IG G))).contMDiff.contMDiffAt.comp (y, c)
            contMDiffAt_snd)
  have h := ((hΨ hy 1).contMDiffAt_tangentMap (m := ∞) (X := (⟨(y, 1),
      ((trivializationAt EB (TangentSpace IB) b).symmL ℝ y c.1, AdjointModule.of.symm c.2)⟩ :
        TangentBundle (IB.prod IG) (B × G))) (by simp)).comp (y, c)
    ((contMDiff_equivTangentBundleProd_symm (n := ∞)).contMDiffAt.comp (y, c)
      (hbase.prodMk hgroup))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    ((trivializationAt G P b).open_baseSet.mem_nhds hy)] with q hq
  set w : TangentSpace (IB.prod IG) (q.1, (1 : G)) :=
    ((trivializationAt EB (TangentSpace IB) b).symmL ℝ q.1 q.2.1, AdjointModule.of.symm q.2.2)
  have hadd := mfderiv_prod_eq_add_apply (v := w) ((hΨ hq 1).mdifferentiableAt (by simp))
  -- The curve `z ↦ Ψ (z, 1)` is the preferred section; the derivatives are compared in the model
  -- space, since the tangent spaces in which they lie depend on the map.
  have hΨ₁ (f : B → ManifoldTotalSpace G P) (hf : preferredSection G P b = f) (u : EB) :
      (show EB × EG from mfderiv IB (IB.prod IG) (preferredSection G P b) q.1 u) =
        (show EB × EG from mfderiv IB (IB.prod IG) f q.1 u) := by
    subst hf
    rfl
  refine TotalSpace.ext (by simp [Ψ, tangentMap]) (@heq_of_eq (EB × EG) _ _ ?_)
  rw [invariantLift_apply, rightFundamentalVectorField_apply]
  exact (congrArg₂ (HAdd.hAdd (α := EB × EG) (β := EB × EG))
    (hΨ₁ (fun z ↦ Ψ (z, 1)) (funext fun z ↦ by simp [Ψ]) _) rfl).trans hadd.symm

end TauCeti.PrincipalBundle
