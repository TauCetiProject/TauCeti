/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.FlatModuli
public import TauCeti.Geometry.Manifold.Sobolev.Map.PullbackForm
import TauCeti.Geometry.Manifold.ContMDiff.TangentMap
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.WeakWhitney
import TauCeti.Geometry.Manifold.MFDeriv.Convergence
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Sobolev.Map.ChainRule
import TauCeti.Geometry.Manifold.Sobolev.Map.Prod
import TauCeti.Geometry.Manifold.Sobolev.Map.Regularity
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic
import TauCeti.Topology.ContinuousOn.JointLimit

/-!
# Regularity of gauge functions between smooth connections

Let `P → B` be a smooth principal `G`-bundle with finite-dimensional models, and let `A` be a smooth
connection form and `A'` a smooth `𝔤`-valued one-form on the total space. Let `u : P → G` satisfy
`u (x · g) = g⁻¹ u(x) g` and set `Φ_u(x) = x · u(x)` (`TauCeti.PrincipalBundle.gaugeMap`). If
`Φ_u^* A = A'`, then the transformation law `Φ_u^* A = Ad(u⁻¹) A + u^* θ` determines the
differential of `u`,

`θ (du_x v) = A'_x v - Ad(u(x)⁻¹) (A_x v)`,

where `θ` is the left Maurer–Cartan form. This is a total differential equation for `u` whose right
side depends smoothly on `x`, `v` and `u(x)`, so every solution gains one derivative over itself
and is smooth. Hence `u` belongs to the gauge group `TauCeti.PrincipalBundle.gaugeGroup`, and `A'`
is the gauge transform `u⁻¹ • A`. No compactness of `B` or `G` is used.

The equation `Φ_u^* A = A'` is taken in two forms.

* Classically, for a differentiable `u`, at every point
  (`TauCeti.PrincipalBundle.IsConnectionForm.mem_gaugeGroup_of_mpullback_gaugeMap_eq`).
* Weakly, for a continuous `u` which has a weak differential, almost everywhere, the pullback
  `Φ_u^♯ A` being taken along a weak differential of `Φ_u`
  (`TauCeti.PrincipalBundle.IsConnectionForm.mem_gaugeGroup_of_hasWeakMFDerivMap`). Every `u` in
  `W^{1,p}_loc(P, G)` has a weak differential when `P` is second countable, which gives
  `TauCeti.PrincipalBundle.IsConnectionForm.mem_gaugeGroup_of_isSobolevMap`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_apply_eq_iff`: the
  first-order gauge equation above, at a point where `u` is differentiable, and
  `TauCeti.PrincipalBundle.IsConnectionForm.ae_apply_eq_of_ae_pullbackAlong_gaugeMap_eq`: its weak
  form, almost everywhere for a weak differential of `u`.
* `TauCeti.HasWeakMFDerivMap.gaugeMap`: a weak differential of `Φ_u`, for `u` with a weak
  differential, and `TauCeti.IsSobolevMap.gaugeMap`: `Φ_u` is in `W^{1,p}_loc(P, P)` for `u` in
  `W^{1,p}_loc(P, G)`.
* `TauCeti.PrincipalBundle.IsConnectionForm.mem_gaugeGroup_of_hasWeakMFDerivMap`,
  `TauCeti.PrincipalBundle.IsConnectionForm.mem_gaugeGroup_of_isSobolevMap`: weak gauge functions
  between smooth connections are smooth, and
  `TauCeti.PrincipalBundle.IsConnectionForm.mdifferentiable_and_mpullback_gaugeMap_eq`: the
  equation then holds at every point.
* `TauCeti.PrincipalBundle.IsConnectionForm.mdifferentiable_and_mpullback_gaugeMap_eq_of_tendsto`,
  `TauCeti.PrincipalBundle.IsConnectionForm.mem_gaugeGroup_and_mpullback_gaugeMap_eq_of_tendsto`:
  the equation passes to locally uniform limits of gauge functions `u i` and of the pullbacks
  `Φ_{u i}^* A`. The equation expresses the differentials of the `u i` through these data, so
  their convergence is a conclusion, not a hypothesis.
* `TauCeti.PrincipalBundle.IsConnectionForm.mem_orbit_of_mpullback_gaugeMap_eq`,
  `TauCeti.PrincipalBundle.IsConnectionForm.mem_orbit_of_hasWeakMFDerivMap`,
  `TauCeti.PrincipalBundle.IsConnectionForm.mem_orbit_of_isSobolevMap`: smooth connection forms
  related by a differentiable or weak gauge function are in the same orbit of the smooth gauge
  group. In particular flat connection forms related in this way define the same point of the
  moduli space (`TauCeti.PrincipalBundle.flatModuli_mk_eq_mk_of_mpullback_gaugeMap_eq`,
  `TauCeti.PrincipalBundle.flatModuli_mk_eq_mk_of_hasWeakMFDerivMap`,
  `TauCeti.PrincipalBundle.flatModuli_mk_eq_mk_of_isSobolevMap`).

## References

* S. K. Donaldson, P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §2.3 (the first-order equation `du = u A' - A u` of a gauge transformation relating two
  connections, and the resulting bootstrapping).
-/

public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory MulOpposite
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

variable {B G : Type*} [Group G] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [TopologicalSpace B] [TopologicalSpace G] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  [PrincipalBundle G P] [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

namespace PrincipalBundle

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {u : ManifoldTotalSpace G P → G}

/-- The right side `v ↦ d(L_g) (A'_x v - Ad(g⁻¹) (A_x v))` of the equation satisfied by the gauge
functions `u` with `Φ_u^* A = A'`, at the point `x` of the total space and the value `g` of `u`. -/
private def gaugeEquationMap (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (A' : RoughForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (x : ManifoldTotalSpace G P) (g : G) : TangentSpace (IB.prod IG) x →L[ℝ] TangentSpace IG g :=
  -- The forms take values in the model space `EG`, which is the Lie algebra by definition.
  let a : TangentSpace (IB.prod IG) x →L[ℝ] GroupLieAlgebra IG G := SmoothForm.degreeOneEquiv A x
  let a' : TangentSpace (IB.prod IG) x →L[ℝ] GroupLieAlgebra IG G :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (IB.prod IG) x) EG (0 : Fin 1)).symm
      (A' x)
  (mulInvariantVectorFieldEquiv IG g : GroupLieAlgebra IG G →L[ℝ] TangentSpace IG g) ∘L
    (a' - Lie.adjointContinuousLinearMap (I := IG) g⁻¹ ∘L a)

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The value of `gaugeEquationMap` is that of the left-invariant vector field generated by
`A'_x v - Ad(g⁻¹) (A_x v)`. -/
private theorem gaugeEquationMap_apply
    {A' : RoughForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (x : ManifoldTotalSpace G P) (g : G)
    (v : TangentSpace (IB.prod IG) x) :
    gaugeEquationMap A A' x g v = mulInvariantVectorField (I := IG) (G := G)
      (HSub.hSub (α := GroupLieAlgebra IG G) (β := GroupLieAlgebra IG G) (A' x ![v])
        (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (A.val x ![v]))) g := by
  have hA' : A' x ![v] = (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (IB.prod IG) x) EG
      (0 : Fin 1)).symm (A' x) v := by
    rw [ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply, Matrix.vec_single_eq_const]
  rw [hA', ← SmoothForm.degreeOneEquiv_apply_apply_vec, ← mulInvariantVectorFieldEquiv_apply]
  simp only [gaugeEquationMap, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  exact congrArg (mulInvariantVectorFieldEquiv IG g) (sub_apply _ _ v)

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The left-invariant vector field generated by `a - Ad(g⁻¹) (A_x v)`, at `g`, is smooth in
`a ∈ 𝔤`, the tangent vector `v` at `x` and `g`. -/
private theorem contMDiff_mulInvariantVectorField_sub_adjoint :
    ContMDiff (𝓘(ℝ, EG).prod ((IB.prod IG).tangent.prod IG)) IG.tangent ∞
      (fun q : EG × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) × G ↦
        (⟨q.2.2, mulInvariantVectorField (I := IG) (G := G)
          (HSub.hSub (α := GroupLieAlgebra IG G) (β := GroupLieAlgebra IG G) q.1
            (Lie.adjointContinuousLinearMap (I := IG) q.2.2⁻¹
              (A.val q.2.1.proj ![q.2.1.snd]))) q.2.2⟩ : TangentBundle IG G)) := by
  have hv := contMDiff_fst.comp (contMDiff_snd (I := 𝓘(ℝ, EG)) (M := EG) (n := ∞)
    (J := (IB.prod IG).tangent.prod IG)
    (N := TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) × G))
  have hg := contMDiff_snd.comp (contMDiff_snd (I := 𝓘(ℝ, EG)) (M := EG) (n := ∞)
    (J := (IB.prod IG).tangent.prod IG)
    (N := TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) × G))
  have hAd : ContMDiff (𝓘(ℝ, EG).prod ((IB.prod IG).tangent.prod IG)) 𝓘(ℝ, EG →L[ℝ] EG) ∞
      fun q : EG × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) × G ↦
        show EG →L[ℝ] EG from Lie.adjointContinuousLinearMap (I := IG) q.2.2⁻¹ :=
    (Lie.contMDiff_adjointContinuousLinearMap (I := IG) (G := G)).comp
      ((contMDiff_inv IG ∞).comp hg)
  refine ((contMDiff_mulInvariantVectorField_modelSpace (I := IG) (G := G) (m := ∞) (n := ∞)
    (by simp)).comp ((contMDiff_fst.sub (hAd.clm_apply
      (A.tangentBundleMap.contMDiff.comp hv))).prodMk hg)).congr fun q ↦ ?_
  simp only [comp_apply, SmoothForm.tangentBundleMap_apply]
  -- The two sides differ only in reading the values of the forms in `EG` or in
  -- `GroupLieAlgebra IG G`, which is `EG` by definition.
  rfl

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The right side of the gauge equation is smooth in all variables. -/
private theorem contMDiff_gaugeEquationMap
    {A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} :
    ContMDiff ((IB.prod IG).tangent.prod IG) IG.tangent ∞
      (fun p : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) × G ↦
        (⟨p.2, gaugeEquationMap A A'.val p.1.proj p.2 p.1.snd⟩ : TangentBundle IG G)) := by
  refine ((contMDiff_mulInvariantVectorField_sub_adjoint (A := A)).comp
    ((A'.tangentBundleMap.contMDiff.comp contMDiff_fst).prodMk contMDiff_id)).congr fun p ↦ ?_
  rw [gaugeEquationMap_apply]
  simp only [comp_apply, SmoothForm.tangentBundleMap_apply, id_eq]

/-- **The gauge equation, pointwise.** Let `A` be a connection form, `y = x · g`, `v` a tangent
vector at `x` and `w` one at `g`. The value of `A` on the derivative at `(x, g)` of the action
`(z, h) ↦ z · h` in the direction `(v, w)` is `A'_x v` exactly when
`w = d(L_g) (A'_x v - Ad(g⁻¹) (A_x v))`. -/
private theorem IsConnectionForm.apply_mfderiv_op_smul_prod_eq_iff (hA : IsConnectionForm A)
    {A' : RoughForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {x y : ManifoldTotalSpace G P} {g : G} (hy : y = op g • x) {v : TangentSpace (IB.prod IG) x}
    {w : TangentSpace IG g} :
    A.val y ![mfderiv ((IB.prod IG).prod IG) (IB.prod IG)
      (fun p : ManifoldTotalSpace G P × G ↦ op p.2 • p.1) (x, g) (v, w)] = A' x ![v] ↔
    w = gaugeEquationMap A A' x g v := by
  subst hy
  let z : TangentSpace ((IB.prod IG).prod IG) (x, g) := (v, w)
  have key := hA.mpullback_op_smul_apply_sub_mpullback_apply (IM := (IB.prod IG).prod IG)
    (s := Prod.fst) (g := Prod.snd) (x := (x, g)) mdifferentiableAt_fst mdifferentiableAt_snd z
  have h₁ : mfderiv ((IB.prod IG).prod IG) (IB.prod IG) Prod.fst (x, g) z = v :=
    mfderiv_fst_apply (x, g) z
  have h₂ : mfderiv ((IB.prod IG).prod IG) IG Prod.snd (x, g) z = w :=
    mfderiv_snd_apply (x, g) z
  rw [mpullback_apply_one, mpullback_apply_one, mpullback_apply_one, h₁, h₂,
    leftMaurerCartanForm_apply] at key
  rw [gaugeEquationMap_apply, ← mulInvariantVectorFieldEquiv_apply,
    ← ContinuousLinearEquiv.symm_apply_eq, mulInvariantVectorFieldEquiv_symm_apply]
  -- By `key`, the value of `A` is `Ad(g⁻¹) (A_x v) + θ_g w`.
  exact ⟨fun h ↦ by rw [← h]; exact (sub_eq_iff_eq_add'.2 (sub_eq_iff_eq_add.1 key)).symm,
    fun h ↦ (sub_eq_iff_eq_add'.1 key).trans (eq_sub_iff_add_eq.1 h)⟩

/-- **The gauge equation.** Let `A` be a connection form, `A'` a `𝔤`-valued one-form on the total
space with no regularity assumed, and let `u : P → G` be differentiable at `x`. The pullback of `A`
along `Φ_u(x) = x · u(x)` agrees with `A'` at `x` exactly when, for every `v`, `du_x v` is the value
at `u(x)` of the left-invariant vector field generated by `A'_x v - Ad(u(x)⁻¹) (A_x v)`. That is,
`θ (du_x v) = A'_x v - Ad(u(x)⁻¹) (A_x v)` for the left Maurer–Cartan form `θ`. -/
theorem IsConnectionForm.mpullback_gaugeMap_apply_eq_iff
    (hA : IsConnectionForm A) {A' : RoughForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {x : ManifoldTotalSpace G P} (hu : MDifferentiableAt (IB.prod IG) IG u x) :
    TauCeti.mpullback (F := EG) (IB.prod IG) (IB.prod IG) (gaugeMap u) A.val x = A' x ↔
      ∀ v : TangentSpace (IB.prod IG) x,
        mfderiv (IB.prod IG) IG u x v = mulInvariantVectorField (I := IG) (G := G)
          (HSub.hSub (α := GroupLieAlgebra IG G) (β := GroupLieAlgebra IG G) (A' x ![v])
            (Lie.adjointContinuousLinearMap (I := IG) (u x)⁻¹ (A.val x ![v]))) (u x) := by
  have key (v : TangentSpace (IB.prod IG) x) :
      TauCeti.mpullback (F := EG) (IB.prod IG) (IB.prod IG) (gaugeMap u) A.val x ![v] =
        A' x ![v] ↔ mfderiv (IB.prod IG) IG u x v = gaugeEquationMap A A' x (u x) v := by
    rw [TauCeti.mpullback_apply_one, mfderiv_gaugeMap_eq_mfderiv_op_smul hu]
    exact hA.apply_mfderiv_op_smul_prod_eq_iff (gaugeMap_apply u x)
  simp only [← gaugeEquationMap_apply, ← key]
  refine ⟨fun h v ↦ h ▸ rfl, fun h ↦ ContinuousAlternatingMap.ext fun w ↦ ?_⟩
  rw [show w = ![w 0] from (FinVec.etaExpand_eq w).symm]
  exact h (w 0)

variable [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]
  {A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

namespace IsConnectionForm

/-- **Differentiable gauge functions between smooth connections are smooth.** Let `A` be a smooth
connection form and `A'` a smooth `𝔤`-valued one-form on the total space, and let `u : P → G` be
differentiable. If the pullback of `A` along `Φ_u(x) = x · u(x)` is `A'`, then `u` is smooth. -/
theorem contMDiff_of_mpullback_gaugeMap_eq (hA : IsConnectionForm A)
    (hu : MDifferentiable (IB.prod IG) IG u)
    (h : TauCeti.mpullback (F := EG) (IB.prod IG) (IB.prod IG) (gaugeMap u) A.val = A'.val) :
    ContMDiff (IB.prod IG) IG ∞ u := by
  refine contMDiff_succ_of_forall_hasMFDerivAt (n := ⊤) (Ψ := gaugeEquationMap A A'.val)
    contMDiff_gaugeEquationMap fun x ↦ ?_
  have heq : mfderiv (IB.prod IG) IG u x = gaugeEquationMap A A'.val x (u x) :=
    ContinuousLinearMap.ext fun v ↦
      ((hA.mpullback_gaugeMap_apply_eq_iff (hu x)).1 (congrFun h x) v).trans
        (gaugeEquationMap_apply x (u x) v).symm
  exact heq ▸ (hu x).hasMFDerivAt

/-- **Gauge functions.** A differentiable map `u : P → G` with `u (x · g) = g⁻¹ u(x) g`, such that
the pullback of the smooth connection form `A` along `Φ_u` is a smooth form, belongs to the gauge
group. -/
theorem mem_gaugeGroup_of_mpullback_gaugeMap_eq (hA : IsConnectionForm A)
    (hu : MDifferentiable (IB.prod IG) IG u) (hequiv : ∀ (g : G) x, u (op g • x) = g⁻¹ * u x * g)
    (h : TauCeti.mpullback (F := EG) (IB.prod IG) (IB.prod IG) (gaugeMap u) A.val = A'.val) :
    u ∈ gaugeGroup G P IB IG :=
  mem_gaugeGroup_iff.2 ⟨hA.contMDiff_of_mpullback_gaugeMap_eq hu h, hequiv⟩

/-- **Differentiable gauge equivalence of smooth connections is smooth gauge equivalence.** If a
differentiable map `u : P → G` with `u (x · g) = g⁻¹ u(x) g` pulls the smooth connection form `A`
back along `Φ_u` to the smooth form `A'`, then `A'` is in the orbit of `A` under the group of
smooth gauge functions. -/
theorem mem_orbit_of_mpullback_gaugeMap_eq (hA : IsConnectionForm A)
    (hu : MDifferentiable (IB.prod IG) IG u) (hequiv : ∀ (g : G) x, u (op g • x) = g⁻¹ * u x * g)
    (h : TauCeti.mpullback (F := EG) (IB.prod IG) (IB.prod IG) (gaugeMap u) A.val = A'.val) :
    A' ∈ MulAction.orbit (gaugeGroup G P IB IG) A := by
  refine ⟨(⟨u, hA.mem_gaugeGroup_of_mpullback_gaugeMap_eq hu hequiv h⟩ : gaugeGroup G P IB IG)⁻¹,
    ?_⟩
  refine (inv_smul_eq_mpullback _ A).trans (Subtype.ext ?_)
  rw [SmoothForm.coe_mpullback]
  exact h

section Limit

variable [IB.Boundaryless] [IG.Boundaryless] {ι : Type*} {l : Filter ι} [l.NeBot]
  {u : ι → ManifoldTotalSpace G P → G} {w : ManifoldTotalSpace G P → G}

/-- **Limits of gauge functions solve the gauge equation.** Let `A` be a smooth connection form and
let `u i : P → G` be differentiable functions which converge locally uniformly to `w`. If the
pullbacks of `A` along `Φ_{u i}(x) = x · u i (x)` converge locally uniformly to a `𝔤`-valued
one-form `A'`, then `w` is differentiable and the pullback of `A` along `Φ_w` is `A'`. The
derivatives of the `u i` are not assumed to converge. Both convergences are stated as joint limits
in `i` and the point, for the forms at each tangent vector. -/
theorem mdifferentiable_and_mpullback_gaugeMap_eq_of_tendsto (hA : IsConnectionForm A)
    {A' : RoughForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hu : ∀ᶠ i in l, MDifferentiable (IB.prod IG) IG (u i))
    (hw : ∀ x, Tendsto (fun p : ι × ManifoldTotalSpace G P ↦ u p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (w x)))
    (h : ∀ v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P), Tendsto
      (fun p : ι × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        TauCeti.mpullback (F := EG) (IB.prod IG) (IB.prod IG) (gaugeMap (u p.1)) A.val
          p.2.proj ![p.2.snd]) (l ×ˢ 𝓝 v) (𝓝 (A' v.proj ![v.snd]))) :
    MDifferentiable (IB.prod IG) IG w ∧
      TauCeti.mpullback (F := EG) (IB.prod IG) (IB.prod IG) (gaugeMap w) A.val = A' := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  have hlim (v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) : Tendsto
      (fun p : ι × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        tangentMap (IB.prod IG) IG (u p.1) p.2) (l ×ˢ 𝓝 v)
      (𝓝 ⟨w v.proj, gaugeEquationMap A A' v.proj (w v.proj) v.snd⟩) := by
    have hproj : Tendsto (fun p : ι × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        u p.1 p.2.proj) (l ×ˢ 𝓝 v) (𝓝 (w v.proj)) :=
      (hw v.proj).comp (tendsto_id.prodMap ((FiberBundle.continuous_proj _ _).tendsto v))
    rw [gaugeEquationMap_apply]
    refine (((contMDiff_mulInvariantVectorField_sub_adjoint (A := A)).continuous.tendsto
      (A' v.proj ![v.snd], v, w v.proj)).comp ((h v).prodMk_nhds
        ((tendsto_snd (f := l) (g := 𝓝 v)).prodMk_nhds hproj))).congr' ?_
    filter_upwards [tendsto_fst.eventually hu] with p hp
    exact congrArg (TotalSpace.mk (u p.1 p.2.proj))
      (((hA.mpullback_gaugeMap_apply_eq_iff (hp _)).1 rfl p.2.snd).symm)
  have hcont : Continuous w := continuousOn_univ.1 <|
    continuousOn_of_tendsto_prod fun x _ ↦ by simpa only [nhdsWithin_univ] using hw x
  have hd (x : ManifoldTotalSpace G P) :
      HasMFDerivAt (IB.prod IG) IG w x (gaugeEquationMap A A' x (w x)) :=
    hasMFDerivAt_of_tendsto_tangentMap
      ((tendsto_fst.eventually hu).mono fun p hp ↦ hp p.2) hcont.continuousAt
      (.of_forall fun y ↦ (hw y).comp (tendsto_id.prodMk tendsto_const_nhds)) fun v ↦ hlim ⟨x, v⟩
  refine ⟨fun x ↦ (hd x).mdifferentiableAt, funext fun x ↦
    (hA.mpullback_gaugeMap_apply_eq_iff (hd x).mdifferentiableAt).2 fun v ↦ ?_⟩
  rw [(hd x).mfderiv, gaugeEquationMap_apply]

/-- **The gauge group is closed under limits relating smooth connections.** Let elements `u i` of
the gauge group converge locally uniformly to `w`, and let the pullbacks of the smooth connection
form `A` along `Φ_{u i}` converge locally uniformly to a smooth form `A'`. Then `w` belongs to the
gauge group and the pullback of `A` along `Φ_w` is `A'`. -/
theorem mem_gaugeGroup_and_mpullback_gaugeMap_eq_of_tendsto (hA : IsConnectionForm A)
    (hu : ∀ᶠ i in l, u i ∈ gaugeGroup G P IB IG)
    (hw : ∀ x, Tendsto (fun p : ι × ManifoldTotalSpace G P ↦ u p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (w x)))
    (h : ∀ v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P), Tendsto
      (fun p : ι × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        TauCeti.mpullback (F := EG) (IB.prod IG) (IB.prod IG) (gaugeMap (u p.1)) A.val
          p.2.proj ![p.2.snd]) (l ×ˢ 𝓝 v) (𝓝 (A'.val v.proj ![v.snd]))) :
    w ∈ gaugeGroup G P IB IG ∧
      TauCeti.mpullback (F := EG) (IB.prod IG) (IB.prod IG) (gaugeMap w) A.val = A'.val := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  obtain ⟨hd, heq⟩ := hA.mdifferentiable_and_mpullback_gaugeMap_eq_of_tendsto
    (hu.mono fun i hi ↦ (mem_gaugeGroup_iff.1 hi).1.mdifferentiable (by simp)) hw h
  have hpt (x : ManifoldTotalSpace G P) : Tendsto (fun i ↦ u i x) l (𝓝 (w x)) :=
    (hw x).comp (tendsto_id.prodMk tendsto_const_nhds)
  refine ⟨hA.mem_gaugeGroup_of_mpullback_gaugeMap_eq hd (fun g x ↦ ?_) heq, heq⟩
  refine tendsto_nhds_unique (hpt (op g • x))
    ((((hpt x).const_mul g⁻¹).mul_const g).congr' (hu.mono fun i hi ↦ ?_))
  exact ((mem_gaugeGroup_iff.1 hi).2 g x).symm

end Limit

end IsConnectionForm

/-- **Differentiably gauge equivalent flat connections define the same point of the moduli
space.** If a differentiable map `u : P → G` with `u (x · g) = g⁻¹ u(x) g` pulls the smooth flat
connection form `A` back along `Φ_u` to the smooth flat connection form `A'`, then `A` and `A'` have
the same class in `TauCeti.PrincipalBundle.flatModuli`. -/
theorem flatModuli_mk_eq_mk_of_mpullback_gaugeMap_eq [IB.Boundaryless] [IG.Boundaryless]
    {β : EG →L[ℝ] EG →L[ℝ] EG} {hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆}
    {A A' : flatConnectionForms G P IB IG hβ}
    (hu : MDifferentiable (IB.prod IG) IG u) (hequiv : ∀ (g : G) x, u (op g • x) = g⁻¹ * u x * g)
    (h : TauCeti.mpullback (F := EG) (IB.prod IG) (IB.prod IG) (gaugeMap u) A.val.val =
      A'.val.val) :
    (Quotient.mk'' A : flatModuli G P IB IG hβ) = Quotient.mk'' A' := by
  obtain ⟨w, hw⟩ :=
    ((mem_flatConnectionForms_iff hβ).1 A.property).1.mem_orbit_of_mpullback_gaugeMap_eq hu hequiv h
  have hrel : (MulAction.orbitRel (gaugeGroup G P IB IG) _).r A' A := ⟨w, Subtype.ext hw⟩
  exact (Quotient.eq''.2 hrel).symm

end PrincipalBundle

open PrincipalBundle

variable [FiniteDimensional ℝ EB] [MeasureSpace EB] [BorelSpace EB]
  [(volume : Measure EB).IsAddHaarMeasure] [IB.Boundaryless]
  [FiniteDimensional ℝ EG] [MeasureSpace EG] [BorelSpace EG]
  [(volume : Measure EG).IsAddHaarMeasure] [IG.Boundaryless]
  {u : ManifoldTotalSpace G P → G}
  {Du : (x : ManifoldTotalSpace G P) → TangentSpace (IB.prod IG) x →L[ℝ] TangentSpace IG (u x)}

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- **The weak differential of `Φ_u`.** If `Du` is a weak differential of the continuous map
`u : P → G`, then the derivative of the action `(y, h) ↦ y · h` at `(x, u x)`, applied to
`(v, Du x v)`, is a weak differential of `Φ_u(x) = x · u(x)`. Only `C¹` structures are used. -/
theorem HasWeakMFDerivMap.gaugeMap [IsManifold IB 1 B] [ContMDiffMul IG 1 G]
    [ContMDiffFiberBundle 1 G P IB IG] (h : HasWeakMFDerivMap (IB.prod IG) IG u Du)
    (hu : Continuous u) :
    HasWeakMFDerivMap (IB.prod IG) (IB.prod IG) (gaugeMap u) fun x ↦
      (mfderiv ((IB.prod IG).prod IG) (IB.prod IG)
        (fun p : ManifoldTotalSpace G P × G ↦ op p.2 • p.1) (x, u x)).comp
          ((ContinuousLinearMap.id ℝ (TangentSpace (IB.prod IG) x)).prod (Du x)) := by
  have hpair := (hasWeakMFDerivMap_id (I := IB.prod IG) (M := ManifoldTotalSpace G P)).prodMk h
  -- The two differential families differ only in `id x` versus `x`, and in the base point of the
  -- target tangent space, which is the model space by definition.
  exact (hpair.contMDiff_comp (continuous_id.prodMk hu) (contMDiff_op_smul (n := 1))
    le_rfl).congr_of_eq (gaugeMap_def u).symm fun _ _ ↦ rfl

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- If `u` is in `W^{1,p}_loc(P, G)`, then so is `Φ_u(x) = x · u(x)` in `W^{1,p}_loc(P, P)`. Only
`C¹` structures are used. -/
theorem IsSobolevMap.gaugeMap [IsManifold IB 1 B] [ContMDiffMul IG 1 G]
    [ContMDiffFiberBundle 1 G P IB IG] {p : ℝ≥0∞} (hu : IsSobolevMap (IB.prod IG) IG p u) :
    IsSobolevMap (IB.prod IG) (IB.prod IG) p (gaugeMap u) := by
  rw [gaugeMap_def]
  exact (isSobolevMap_id.prodMk hu).contMDiff_comp (contMDiff_op_smul (n := 1)) le_rfl

namespace PrincipalBundle

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {DΦ : (x : ManifoldTotalSpace G P) →
    TangentSpace (IB.prod IG) x →L[ℝ] TangentSpace (IB.prod IG) (gaugeMap u x)}

/-- **The weak gauge equation.** Let `A` be a connection form, `A'` a `𝔤`-valued one-form on the
total space with no regularity assumed, and let `u : P → G` be continuous with a weak differential
`Du`. If the pullback of `A` along a weak differential `DΦ` of `Φ_u(x) = x · u(x)` is almost
everywhere `A'`, then for almost every `x` and every `v`, `Du x v` is the value at `u(x)` of the
left-invariant vector field generated by `A'_x v - Ad(u(x)⁻¹) (A_x v)`. -/
theorem ae_apply_eq_of_ae_pullbackAlong_gaugeMap_eq (hA : IsConnectionForm A)
    {A' : RoughForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hu : Continuous u)
    (hDu : HasWeakMFDerivMap (IB.prod IG) IG u Du)
    (hDΦ : HasWeakMFDerivMap (IB.prod IG) (IB.prod IG) (gaugeMap u) DΦ)
    (h : ∀ᶠ x in Manifold.ae (IB.prod IG) (ManifoldTotalSpace G P),
      RoughForm.pullbackAlong (gaugeMap u) DΦ A.val x = A' x) :
    ∀ᶠ x in Manifold.ae (IB.prod IG) (ManifoldTotalSpace G P), ∀ v : TangentSpace (IB.prod IG) x,
      Du x v = mulInvariantVectorField (I := IG) (G := G)
        (HSub.hSub (α := GroupLieAlgebra IG G) (β := GroupLieAlgebra IG G) (A' x ![v])
          (Lie.adjointContinuousLinearMap (I := IG) (u x)⁻¹ (A.val x ![v]))) (u x) := by
  have hc : Continuous (gaugeMap u) := by
    rw [gaugeMap_def]
    exact (contMDiff_op_smul (IB := IB) (IG := IG) (n := 1)).continuous.comp
      (continuous_id.prodMk hu)
  filter_upwards [h, hDΦ.ae_eq hc (hDu.gaugeMap hu)] with x hx hD v
  refine ((hA.apply_mfderiv_op_smul_prod_eq_iff (gaugeMap_apply u x)).1 ?_).trans
    (gaugeEquationMap_apply x (u x) v)
  have hv := congrArg (fun η ↦ η ![v]) hx
  rw [RoughForm.pullbackAlong_apply, hD] at hv
  exact (congrArg (A.val (gaugeMap u x)) (funext fun i ↦ by
    rw [Subsingleton.elim i 0, Matrix.cons_val_zero]
    -- `(id.prod (Du x)) v = (v, Du x v)`, read in the tangent space of the product, which is the
    -- product of the tangent spaces by definition.
    rfl)).trans hv

variable {A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **Weak gauge functions satisfy the gauge equation classically.** Let `A` be a smooth connection
form and `A'` a smooth `𝔤`-valued one-form on the total space, and let `u : P → G` be continuous
with a weak differential. If the pullback of `A` along a weak differential `DΦ` of
`Φ_u(x) = x · u(x)` is almost everywhere `A'`, then `u` is differentiable and the pullback of `A`
along `Φ_u` is `A'` at every point. -/
theorem mdifferentiable_and_mpullback_gaugeMap_eq (hA : IsConnectionForm A) (hu : Continuous u)
    (hDu : HasWeakMFDerivMap (IB.prod IG) IG u Du)
    (hDΦ : HasWeakMFDerivMap (IB.prod IG) (IB.prod IG) (gaugeMap u) DΦ)
    (h : ∀ᶠ x in Manifold.ae (IB.prod IG) (ManifoldTotalSpace G P),
      RoughForm.pullbackAlong (gaugeMap u) DΦ A.val x = A'.val x) :
    MDifferentiable (IB.prod IG) IG u ∧
      TauCeti.mpullback (F := EG) (IB.prod IG) (IB.prod IG) (gaugeMap u) A.val = A'.val := by
  have hae : ∀ᶠ x in Manifold.ae (IB.prod IG) (ManifoldTotalSpace G P),
      Du x = gaugeEquationMap A A'.val x (u x) := by
    filter_upwards [hA.ae_apply_eq_of_ae_pullbackAlong_gaugeMap_eq hu hDu hDΦ h] with x hx
    exact ContinuousLinearMap.ext fun v ↦ (hx v).trans (gaugeEquationMap_apply x (u x) v).symm
  have hd := hDu.hasMFDerivAt_of_ae_eq hu contMDiff_gaugeEquationMap.continuous hae
  refine ⟨fun x ↦ (hd x).mdifferentiableAt, funext fun x ↦
    (hA.mpullback_gaugeMap_apply_eq_iff (hd x).mdifferentiableAt).2 fun v ↦ ?_⟩
  rw [(hd x).mfderiv, gaugeEquationMap_apply]

/-- **Weak gauge functions between smooth connections are smooth.** Let `A` be a smooth connection
form and `A'` a smooth `𝔤`-valued one-form on the total space, and let `u : P → G` be continuous
with a weak differential and satisfy `u (x · g) = g⁻¹ u(x) g`. If the pullback of `A` along a weak
differential of `Φ_u(x) = x · u(x)` is almost everywhere `A'`, then `u` belongs to the gauge
group. -/
theorem mem_gaugeGroup_of_hasWeakMFDerivMap (hA : IsConnectionForm A) (hu : Continuous u)
    (hequiv : ∀ (g : G) x, u (op g • x) = g⁻¹ * u x * g)
    (hDu : HasWeakMFDerivMap (IB.prod IG) IG u Du)
    (hDΦ : HasWeakMFDerivMap (IB.prod IG) (IB.prod IG) (gaugeMap u) DΦ)
    (h : ∀ᶠ x in Manifold.ae (IB.prod IG) (ManifoldTotalSpace G P),
      RoughForm.pullbackAlong (gaugeMap u) DΦ A.val x = A'.val x) :
    u ∈ gaugeGroup G P IB IG :=
  have h' := hA.mdifferentiable_and_mpullback_gaugeMap_eq hu hDu hDΦ h
  hA.mem_gaugeGroup_of_mpullback_gaugeMap_eq h'.1 hequiv h'.2

/-- **Weak gauge equivalence of smooth connections is smooth gauge equivalence.** Let `u : P → G` be
continuous with a weak differential and satisfy `u (x · g) = g⁻¹ u(x) g`. If the pullback of the
smooth connection form `A` along a weak differential of `Φ_u(x) = x · u(x)` is almost everywhere the
smooth form `A'`, then `A'` is in the orbit of `A` under the group of smooth gauge functions. -/
theorem mem_orbit_of_hasWeakMFDerivMap (hA : IsConnectionForm A) (hu : Continuous u)
    (hequiv : ∀ (g : G) x, u (op g • x) = g⁻¹ * u x * g)
    (hDu : HasWeakMFDerivMap (IB.prod IG) IG u Du)
    (hDΦ : HasWeakMFDerivMap (IB.prod IG) (IB.prod IG) (gaugeMap u) DΦ)
    (h : ∀ᶠ x in Manifold.ae (IB.prod IG) (ManifoldTotalSpace G P),
      RoughForm.pullbackAlong (gaugeMap u) DΦ A.val x = A'.val x) :
    A' ∈ MulAction.orbit (gaugeGroup G P IB IG) A :=
  have h' := hA.mdifferentiable_and_mpullback_gaugeMap_eq hu hDu hDΦ h
  hA.mem_orbit_of_mpullback_gaugeMap_eq h'.1 hequiv h'.2

section Sobolev

variable [SecondCountableTopology (ManifoldTotalSpace G P)] {p : ℝ≥0∞}

/-- **Sobolev gauge functions between smooth connections are smooth.** On a second-countable total
space, let `u` in `W^{1,p}_loc(P, G)` satisfy `u (x · g) = g⁻¹ u(x) g`. If the pullback of a smooth
connection form `A` along a weak differential of `Φ_u(x) = x · u(x)` is almost everywhere a smooth
form `A'`, then `u` belongs to the gauge group. -/
theorem mem_gaugeGroup_of_isSobolevMap (hA : IsConnectionForm A)
    (hu : IsSobolevMap (IB.prod IG) IG p u) (hequiv : ∀ (g : G) x, u (op g • x) = g⁻¹ * u x * g)
    (hDΦ : HasWeakMFDerivMap (IB.prod IG) (IB.prod IG) (gaugeMap u) DΦ)
    (h : ∀ᶠ x in Manifold.ae (IB.prod IG) (ManifoldTotalSpace G P),
      RoughForm.pullbackAlong (gaugeMap u) DΦ A.val x = A'.val x) :
    u ∈ gaugeGroup G P IB IG := by
  obtain ⟨Du, hDu⟩ := hu.exists_hasWeakMFDerivMap
  exact hA.mem_gaugeGroup_of_hasWeakMFDerivMap hu.continuous hequiv hDu hDΦ h

/-- **Weak gauge equivalence of smooth connections is smooth gauge equivalence.** If a gauge
function `u` in `W^{1,p}_loc(P, G)` pulls the smooth connection form `A` back to the smooth form
`A'` almost everywhere, then `A'` is in the orbit of `A` under the group of smooth gauge
functions. -/
theorem mem_orbit_of_isSobolevMap (hA : IsConnectionForm A)
    (hu : IsSobolevMap (IB.prod IG) IG p u) (hequiv : ∀ (g : G) x, u (op g • x) = g⁻¹ * u x * g)
    (hDΦ : HasWeakMFDerivMap (IB.prod IG) (IB.prod IG) (gaugeMap u) DΦ)
    (h : ∀ᶠ x in Manifold.ae (IB.prod IG) (ManifoldTotalSpace G P),
      RoughForm.pullbackAlong (gaugeMap u) DΦ A.val x = A'.val x) :
    A' ∈ MulAction.orbit (gaugeGroup G P IB IG) A := by
  obtain ⟨Du, hDu⟩ := hu.exists_hasWeakMFDerivMap
  exact hA.mem_orbit_of_hasWeakMFDerivMap hu.continuous hequiv hDu hDΦ h

end Sobolev

end IsConnectionForm

/-- **Weakly gauge equivalent flat connections define the same point of the moduli space.** Let
`u : P → G` be continuous with a weak differential and satisfy `u (x · g) = g⁻¹ u(x) g`. If the
pullback of the smooth flat connection form `A` along a weak differential of `Φ_u(x) = x · u(x)` is
almost everywhere the smooth flat connection form `A'`, then `A` and `A'` have the same class in
`TauCeti.PrincipalBundle.flatModuli`. -/
theorem flatModuli_mk_eq_mk_of_hasWeakMFDerivMap {β : EG →L[ℝ] EG →L[ℝ] EG}
    {hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆} {A A' : flatConnectionForms G P IB IG hβ}
    {DΦ : (x : ManifoldTotalSpace G P) →
      TangentSpace (IB.prod IG) x →L[ℝ] TangentSpace (IB.prod IG) (gaugeMap u x)}
    (hu : Continuous u) (hequiv : ∀ (g : G) x, u (op g • x) = g⁻¹ * u x * g)
    (hDu : HasWeakMFDerivMap (IB.prod IG) IG u Du)
    (hDΦ : HasWeakMFDerivMap (IB.prod IG) (IB.prod IG) (gaugeMap u) DΦ)
    (h : ∀ᶠ x in Manifold.ae (IB.prod IG) (ManifoldTotalSpace G P),
      RoughForm.pullbackAlong (gaugeMap u) DΦ A.val.val x = A'.val.val x) :
    (Quotient.mk'' A : flatModuli G P IB IG hβ) = Quotient.mk'' A' :=
  have h' := IsConnectionForm.mdifferentiable_and_mpullback_gaugeMap_eq
    ((mem_flatConnectionForms_iff hβ).1 A.property).1 hu hDu hDΦ h
  flatModuli_mk_eq_mk_of_mpullback_gaugeMap_eq h'.1 hequiv h'.2

/-- **Sobolev gauge equivalent flat connections define the same point of the moduli space.** If a
gauge function `u` in `W^{1,p}_loc(P, G)` pulls the smooth flat connection form `A` back to the
smooth flat connection form `A'` almost everywhere, then `A` and `A'` have the same class in
`TauCeti.PrincipalBundle.flatModuli`. -/
theorem flatModuli_mk_eq_mk_of_isSobolevMap [SecondCountableTopology (ManifoldTotalSpace G P)]
    {p : ℝ≥0∞} {β : EG →L[ℝ] EG →L[ℝ] EG} {hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆}
    {A A' : flatConnectionForms G P IB IG hβ}
    {DΦ : (x : ManifoldTotalSpace G P) →
      TangentSpace (IB.prod IG) x →L[ℝ] TangentSpace (IB.prod IG) (gaugeMap u x)}
    (hu : IsSobolevMap (IB.prod IG) IG p u) (hequiv : ∀ (g : G) x, u (op g • x) = g⁻¹ * u x * g)
    (hDΦ : HasWeakMFDerivMap (IB.prod IG) (IB.prod IG) (gaugeMap u) DΦ)
    (h : ∀ᶠ x in Manifold.ae (IB.prod IG) (ManifoldTotalSpace G P),
      RoughForm.pullbackAlong (gaugeMap u) DΦ A.val.val x = A'.val.val x) :
    (Quotient.mk'' A : flatModuli G P IB IG hβ) = Quotient.mk'' A' := by
  obtain ⟨Du, hDu⟩ := hu.exists_hasWeakMFDerivMap
  exact flatModuli_mk_eq_mk_of_hasWeakMFDerivMap hu.continuous hequiv hDu hDΦ h

end PrincipalBundle

end TauCeti
