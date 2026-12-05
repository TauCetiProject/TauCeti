/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
public import TauCeti.Analysis.PDE.Incompressible.EulerHsSolution
public import TauCeti.Analysis.PDE.Incompressible.Vorticity
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.PDE.Incompressible.Annihilator
import TauCeti.Analysis.Sobolev.BesselPotential.LineDeriv
import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp
import TauCeti.Analysis.Sobolev.WeakDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Conservation of helicity for `Hˢ` solutions of the Euler equations

Let `u` be a velocity field on `ℝ³` with vorticity vector `ω = curl u`, so that the vorticity
tensor `∇u - (∇u)†` is the cross product `h ↦ ω × h`. The **helicity** of `u` is `∫ ⟪u, ω⟫`. This
file proves that the helicity of an `Hˢ` solution of the Euler equations,
`s > 3 / 2 + 1`, is constant in time
(`TauCeti.IsEulerHsSolution.integral_inner_eq_of_vorticity_eq`).

The curl `∑ⱼ eⱼ × ∂ⱼ` is symmetric for the `L²` inner product, since `∂ⱼ` and `h ↦ eⱼ × h` are both
skew-adjoint. Hence `d/dt ∫ ⟪u, ω⟫ = 2 ∫ ⟪∂ₜu, ω⟫`, and by the momentum equation
`∂ₜu = -(u·∇)u - ∇p = -ω × u - ∇(p + ‖u‖² / 2)`. The first term is orthogonal to `ω` pointwise,
and the second is a square integrable gradient, orthogonal to the vorticity because the
vorticity of a `C¹` field is solenoidal (`TauCeti.isSolenoidalOn_of_vorticity_apply_eq`). The
time derivative is taken in `L²` of the `H^{s-1}`-valued path of the solution, on which the curl
is a bounded operator into `L²`.

## Main declarations

* `TauCeti.eq_sum_euclideanCrossProduct_single_fderiv_of_vorticity_apply_eq`: the vorticity vector
  is the curl `∑ⱼ eⱼ × ∂ⱼu`.
* `TauCeti.isSolenoidalOn_of_vorticity_apply_eq`: the vorticity vector of a `C¹` field on `ℝ³` is
  weakly divergence-free, `div curl = 0`.
* `TauCeti.IsEulerHsSolution.integral_inner_eq_of_vorticity_eq`: **conservation of helicity**,
  `∫ ⟪u t, ω t⟫ = ∫ ⟪u a, ω a⟫` for an `Hˢ` solution on `[a, b]`.

## References

* H. K. Moffatt, *The degree of knottedness of tangled vortex lines*, J. Fluid Mech. 35 (1969),
  117–129.
* V. I. Arnold, B. A. Khesin, *Topological Methods in Hydrodynamics*, Applied Mathematical
  Sciences 125, Springer, 1998, Chapter III, §1.
-/

public section

noncomputable section

open MeasureTheory Module Set WithLp
open scoped BesselPotentialSpace Gradient InnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ³" => WithLp 2 (TauCeti.Complexification (EuclideanSpace ℝ (Fin 3)))

namespace TauCeti

/-! ### The vorticity is solenoidal -/

/-- **The vorticity vector is the curl.** If the vorticity tensor of `u` at `x` is the cross
product with `ω`, then `ω = ∑ⱼ eⱼ × ∂ⱼu(x)`. -/
theorem eq_sum_euclideanCrossProduct_single_fderiv_of_vorticity_apply_eq {u : ℝ³ → ℝ³} {x ω : ℝ³}
    (hω : ∀ h, vorticity u x h = euclideanCrossProduct ω h) :
    ω = ∑ j, euclideanCrossProduct (EuclideanSpace.single j 1)
      (fderiv ℝ u x (EuclideanSpace.single j 1)) :=
  eq_sum_euclideanCrossProduct_single_of_sub_adjoint_apply_eq fun v ↦ by
    rw [← vorticity_eq_fderiv_sub_adjoint, hω]

/-- Integration by parts of `Dφ(v × ∂ᵥu)` against the test function `φ`. -/
private theorem integral_fderiv_apply_euclideanCrossProduct_eq_neg {μ : Measure ℝ³}
    [μ.IsAddHaarMeasure] {u : ℝ³ → ℝ³} (hu : ContDiff ℝ 1 u) {φ : ℝ³ → ℝ}
    (hφ : ContDiff ℝ 1 (fderiv ℝ φ)) (hφc : HasCompactSupport (fderiv ℝ φ)) (v : ℝ³) :
    ∫ x, fderiv ℝ φ x (euclideanCrossProduct v (fderiv ℝ u x v)) ∂μ =
      -∫ x, fderiv ℝ (fderiv ℝ φ) x v (euclideanCrossProduct v (u x)) ∂μ := by
  set X : ℝ³ →L[ℝ] ℝ³ := LinearMap.toContinuousLinearMap (euclideanCrossProduct v)
  have hw : HasWeakLineDerivOn μ ⊤ u (fun x ↦ fderiv ℝ u x v) v :=
    hasWeakLineDerivOn_of_hasLineDerivAt (hu.continuous.locallyIntegrable.locallyIntegrableOn _)
      (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).locallyIntegrable
        |>.locallyIntegrableOn _)
      fun x _ ↦ (hu.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt _
  have h := hw.integral_bilin_fderiv_eq_neg ((ContinuousLinearMap.compL ℝ ℝ³ ℝ³ ℝ).flip X) hφ hφc
    (by simp)
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, X, LinearMap.coe_toContinuousLinearMap'] at h
  linarith

/-- **The vorticity vector is solenoidal.** If `u` is a `C¹` field on `ℝ³` whose vorticity tensor
is the cross product with `ω`, that is, `ω = curl u`, then `ω` is weakly divergence-free on `ℝ³`
for every additive Haar measure. -/
theorem isSolenoidalOn_of_vorticity_apply_eq {μ : Measure ℝ³} [μ.IsAddHaarMeasure]
    {u ω : ℝ³ → ℝ³} (hu : ContDiff ℝ 1 u)
    (hω : ∀ x h, vorticity u x h = euclideanCrossProduct (ω x) h) :
    IsSolenoidalOn μ ⊤ ω := by
  set e : Fin 3 → ℝ³ := fun j ↦ EuclideanSpace.single j 1
  have hωx (x : ℝ³) : ω x = ∑ j, euclideanCrossProduct (e j) (fderiv ℝ u x (e j)) :=
    eq_sum_euclideanCrossProduct_single_fderiv_of_vorticity_apply_eq (hω x)
  have hX (j : Fin 3) : Continuous (euclideanCrossProduct (e j)) :=
    LinearMap.continuous_of_finiteDimensional _
  have hDu : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hcont : Continuous ω := by
    rw [funext hωx]
    exact continuous_finsetSum _ fun j _ ↦ (hX j).comp (hDu.clm_apply continuous_const)
  refine isSolenoidalOn_iff.2 ⟨hcont.locallyIntegrable.locallyIntegrableOn _, fun φ ↦ ?_⟩
  have hφ := φ.contDiff
  have hDφ : ContDiff ℝ 1 (fderiv ℝ (φ : ℝ³ → ℝ)) := hφ.fderiv_right (by simp)
  have hD2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (φ : ℝ³ → ℝ))) :=
    (hφ.fderiv_right (m := 2) (by simp)).fderiv_right (by norm_num)
  have hDφc : HasCompactSupport (fderiv ℝ (φ : ℝ³ → ℝ)) := φ.hasCompactSupport.fderiv ℝ
  have hint (j : Fin 3) : Integrable
      (fun x ↦ fderiv ℝ (φ : ℝ³ → ℝ) x (euclideanCrossProduct (e j) (fderiv ℝ u x (e j)))) μ :=
    (hDφ.continuous.clm_apply ((hX j).comp (hDu.clm_apply continuous_const)))
      |>.integrable_of_hasCompactSupport (hDφc.mono fun x hx ↦ by
        contrapose hx; simp [Function.notMem_support.1 hx])
  have hint' (j : Fin 3) : Integrable
      (fun x ↦ fderiv ℝ (fderiv ℝ (φ : ℝ³ → ℝ)) x (e j) (euclideanCrossProduct (e j) (u x))) μ :=
    ((hD2.continuous.clm_apply continuous_const).clm_apply ((hX j).comp hu.continuous))
      |>.integrable_of_hasCompactSupport ((hDφc.fderiv ℝ).mono fun x hx ↦ by
        contrapose hx; simp [Function.notMem_support.1 hx])
  -- After integrating by parts, the Hessian of `φ` is paired with `eⱼ × u`, which gives zero.
  calc ∫ x, ⟪ω x, ∇ (φ : ℝ³ → ℝ) x⟫_ℝ ∂μ
      = ∫ x, ∑ j, fderiv ℝ (φ : ℝ³ → ℝ) x (euclideanCrossProduct (e j) (fderiv ℝ u x (e j))) ∂μ :=
        integral_congr_ae (.of_forall fun x ↦ by
          simp only [real_inner_comm, inner_gradient_left, hωx, map_sum])
    _ = 0 := by
        rw [integral_finsetSum _ fun j _ ↦ hint j]
        simp only [integral_fderiv_apply_euclideanCrossProduct_eq_neg (μ := μ) hu hDφ hDφc]
        rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun j _ ↦ hint' j, neg_eq_zero]
        exact integral_eq_zero_of_ae (.of_forall fun x ↦
          sum_apply_single_euclideanCrossProduct_eq_zero _
            (fun a b ↦ hφ.contDiffAt.isSymmSndFDerivAt (by simp) a b) (u x))

/-! ### The curl on `H^{r+1}` -/

/-- The cross product with the `j`-th standard basis vector of `ℝ³`, as a bounded operator. -/
private def crossSingle (j : Fin 3) : ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.toContinuousLinearMap (euclideanCrossProduct (EuclideanSpace.single j 1))

private theorem crossSingle_apply (j : Fin 3) (v : ℝ³) :
    crossSingle j v = euclideanCrossProduct (EuclideanSpace.single j 1) v :=
  (rfl)

/-- The complexified cross product is skew-adjoint. -/
private theorem inner_complexifyL2_crossSingle_left (j : Fin 3) (z z' : ℂ³) :
    ⟪(crossSingle j).complexifyL2 z, z'⟫_ℂ = -⟪z, (crossSingle j).complexifyL2 z'⟫_ℂ := by
  have hadj : ContinuousLinearMap.adjoint (crossSingle j) = -crossSingle j :=
    ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ by
      rw [neg_apply, inner_neg_left, crossSingle_apply, crossSingle_apply,
        inner_euclideanCrossProduct_left, neg_neg]).symm
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_complexifyL2, hadj,
    ← neg_one_smul ℝ (crossSingle j), ContinuousLinearMap.complexifyL2_smul,
    _root_.smul_apply, neg_one_smul, inner_neg_right]

/-- **The curl of a complexified field.** If `v ∈ H^{r+1}(ℝ³; ℂ³)` is the complexification of a
`C¹` field `U` whose vorticity tensor is the cross product with `ω`, then `∑ⱼ eⱼ × ∂ⱼ v` is,
almost everywhere, the complexification of `ω`. -/
private theorem coeFn_sum_compLp_inclusionLp_lineDerivCLM {r : ℝ} (hr : 0 ≤ r)
    {v : H^{r + 1}(ℝ³, ℂ³)} {U ω : ℝ³ → ℝ³} (hU : ContDiff ℝ 1 U)
    (hv : ⇑(BesselPotentialSpace.inclusionLp (by linarith) v) =ᵐ[volume]
      fun x ↦ complexificationOfRealₗᵢ ℝ³ (U x))
    (hω : ∀ x h, vorticity U x h = euclideanCrossProduct (ω x) h) :
    ⇑(∑ j, (crossSingle j).complexifyL2.compLp (BesselPotentialSpace.inclusionLp hr
        (BesselPotentialSpace.lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top
          (EuclideanSpace.single j 1) v))) =ᵐ[volume]
      fun x ↦ complexificationOfRealₗᵢ ℝ³ (ω x) := by
  set L := (complexificationOfRealₗᵢ ℝ³).toContinuousLinearMap
  set D : Fin 3 → Lp ℂ³ 2 (volume : Measure ℝ³) := fun j ↦ BesselPotentialSpace.inclusionLp hr
    (BesselPotentialSpace.lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top
      (EuclideanSpace.single j 1) v)
  have hD (j : Fin 3) := BesselPotentialSpace.coeFn_inclusionLp_lineDerivCLM_ae_eq_fderiv
    ENNReal.one_lt_two ENNReal.ofNat_ne_top hr (L.contDiff.comp hU) hv (EuclideanSpace.single j 1)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun j ↦ (crossSingle j).complexifyL2.compLp (D j),
    ae_all_iff.2 fun j ↦ (crossSingle j).complexifyL2.coeFn_compLp' (D j),
    ae_all_iff.2 hD] with x hsum hC hDx
  rw [hsum, Finset.sum_apply, eq_sum_euclideanCrossProduct_single_fderiv_of_vorticity_apply_eq
    (hω x), map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hC, hDx, (L.hasFDerivAt.comp x (hU.differentiable one_ne_zero x).hasFDerivAt).fderiv]
  simp [L, complexificationOfRealₗᵢ_apply, crossSingle_apply]

/-- **The pairing with the curl.** In the situation of
`TauCeti.coeFn_sum_compLp_inclusionLp_lineDerivCLM`, for `Z ∈ L²` the complexification of a real
field `Y`, `∑ⱼ ⟪Z, eⱼ × ∂ⱼ v⟫ = ∫ ⟪Y, ω⟫`. -/
private theorem sum_inner_compLp_inclusionLp_lineDerivCLM {r : ℝ} (hr : 0 ≤ r)
    {v : H^{r + 1}(ℝ³, ℂ³)} {U ω Y : ℝ³ → ℝ³} (hU : ContDiff ℝ 1 U)
    (hv : ⇑(BesselPotentialSpace.inclusionLp (by linarith) v) =ᵐ[volume]
      fun x ↦ complexificationOfRealₗᵢ ℝ³ (U x))
    (hω : ∀ x h, vorticity U x h = euclideanCrossProduct (ω x) h)
    {Z : Lp ℂ³ 2 (volume : Measure ℝ³)}
    (hZ : ⇑Z =ᵐ[volume] fun x ↦ complexificationOfRealₗᵢ ℝ³ (Y x)) :
    ∑ j, ⟪Z, (crossSingle j).complexifyL2.compLp (BesselPotentialSpace.inclusionLp hr
        (BesselPotentialSpace.lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top
          (EuclideanSpace.single j 1) v))⟫_ℂ = ((∫ x, ⟪Y x, ω x⟫_ℝ : ℝ) : ℂ) := by
  rw [← inner_sum, L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hZ, coeFn_sum_compLp_inclusionLp_lineDerivCLM hr hU hv hω] with x h₁ h₂
  rw [h₁, h₂, inner_complexificationOfRealₗᵢ]

/-- `∂ⱼ` and the cross product with `eⱼ` are both skew-adjoint, so `eⱼ × ∂ⱼ` is symmetric on
`H^{r+1}(ℝ³; ℂ³)` for the `L²` inner product. -/
private theorem inner_compLp_inclusionLp_lineDerivCLM_comm {r : ℝ} (hr : 0 ≤ r) (j : Fin 3)
    (f g : H^{r + 1}(ℝ³, ℂ³)) :
    ⟪BesselPotentialSpace.inclusionLp (by linarith) f,
      (crossSingle j).complexifyL2.compLp (BesselPotentialSpace.inclusionLp hr
        (BesselPotentialSpace.lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top
          (EuclideanSpace.single j 1) g))⟫_ℂ =
      ⟪(crossSingle j).complexifyL2.compLp (BesselPotentialSpace.inclusionLp hr
        (BesselPotentialSpace.lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top
          (EuclideanSpace.single j 1) f)),
        BesselPotentialSpace.inclusionLp (by linarith) g⟫_ℂ := by
  set C := (crossSingle j).complexifyL2
  have hskew (X Y : Lp ℂ³ 2 (volume : Measure ℝ³)) :
      ⟪X, C.compLp Y⟫_ℂ = -⟪C.compLp X, Y⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [C.coeFn_compLp' X, C.coeFn_compLp' Y] with x hX hY
    rw [hX, hY, inner_complexifyL2_crossSingle_left, neg_neg]
  rw [hskew, ← BesselPotentialSpace.inclusionLp_postcomp,
    BesselPotentialSpace.inner_inclusionLp_lineDerivCLM_right_eq_neg_left hr, neg_neg,
    BesselPotentialSpace.lineDerivCLM_postcomp, BesselPotentialSpace.inclusionLp_postcomp]

/-! ### The time derivative of the helicity -/

/-- **The Euler nonlinearity is orthogonal to the vorticity.** Let `U` be a bounded `C¹` field on
`ℝ³` whose vorticity tensor is the cross product with a square integrable `ω`, and `q` a
differentiable scalar with `(U·∇)U + ∇q` continuous and square integrable. Then
`∫ ⟪(U·∇)U + ∇q, ω⟫ = 0`: since `(U·∇)U = ω × U + ∇(‖U‖² / 2)`, the integrand is
`⟪∇(q + ‖U‖² / 2), ω⟫`, and the vorticity is solenoidal. -/
private theorem integral_inner_fderiv_apply_add_gradient_eq_zero {U ω : ℝ³ → ℝ³} {q : ℝ³ → ℝ}
    {M : ℝ} (hU : ContDiff ℝ 1 U) (hUM : ∀ x, ‖U x‖ ≤ M) (hq : Differentiable ℝ q)
    (hA : MemLp (fun x ↦ fderiv ℝ U x (U x) + ∇ q x) 2 volume)
    (hAc : Continuous fun x ↦ fderiv ℝ U x (U x) + ∇ q x)
    (hω : ∀ x h, vorticity U x h = euclideanCrossProduct (ω x) h) (hω₂ : MemLp ω 2 volume) :
    ∫ x, ⟪fderiv ℝ U x (U x) + ∇ q x, ω x⟫_ℝ = 0 := by
  have hDU : Continuous (fderiv ℝ U) := hU.continuous_fderiv one_ne_zero
  have hΩU : Continuous fun x ↦ vorticity U x (U x) := by
    simp only [vorticity_eq_fderiv_sub_adjoint]
    exact (hDU.sub (ContinuousLinearMap.adjoint.continuous.comp hDU)).clm_apply hU.continuous
  -- `G = (U·∇)U + ∇q - Ω U = (∇U)† U + ∇q` is the gradient of `Q = q + ‖U‖² / 2`.
  set G : ℝ³ → ℝ³ := fun x ↦ fderiv ℝ U x (U x) + ∇ q x - vorticity U x (U x)
  have hG₂ : MemLp G 2 volume := by
    refine hA.sub (hω₂.of_le_mul (c := M) hΩU.aestronglyMeasurable (.of_forall fun x ↦ ?_))
    calc ‖vorticity U x (U x)‖ = ‖euclideanCrossProduct (ω x) (U x)‖ := by rw [hω]
      _ ≤ ‖ω x‖ * ‖U x‖ := norm_euclideanCrossProduct_le _ _
      _ ≤ M * ‖ω x‖ := by rw [mul_comm]; gcongr; exact hUM x
  set Q : ℝ³ → ℝ := fun x ↦ q x + 2⁻¹ * ‖U x‖ ^ 2
  have hQd (x : ℝ³) : HasFDerivAt Q (innerSL ℝ (G x)) x := by
    have h₁ := (hq x).hasFDerivAt.add
      (HasFDerivAt.const_mul (hU.differentiable one_ne_zero x).hasFDerivAt.norm_sq 2⁻¹)
    refine h₁.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    simp only [G, vorticity_eq_fderiv_sub_adjoint, innerSL_apply_apply, sub_apply,
      add_sub_sub_cancel, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      inner_gradient_left, add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      smul_eq_mul]
    ring
  have hfd : fderiv ℝ Q = fun x ↦ innerSL ℝ (G x) := funext fun x ↦ (hQd x).fderiv
  have hQ1 : ContDiff ℝ 1 Q := contDiff_one_iff_fderiv.2
    ⟨fun x ↦ (hQd x).differentiableAt, hfd ▸ (innerSL ℝ).continuous.comp (hAc.sub hΩU)⟩
  have h0 := (isSolenoidalOn_of_vorticity_apply_eq (μ := volume) hU hω)
    |>.integral_inner_eq_zero_of_hasWeakFDerivOn (p := 2) (q := 2) ENNReal.ofNat_ne_top
      ENNReal.ofNat_ne_top hω₂ (hfd ▸ hQ1.contDiffOn.hasWeakFDerivOn_fderiv) hG₂
  rw [← h0]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hsplit : fderiv ℝ U x (U x) + ∇ q x = G x + euclideanCrossProduct (ω x) (U x) := by
    simp [G, hω]
  dsimp only
  rw [hsplit, inner_add_left, real_inner_comm (ω x) (euclideanCrossProduct _ _),
    inner_self_euclideanCrossProduct, real_inner_comm, add_zero]

open BesselPotentialSpace in
/-- **The time derivative of the helicity vanishes.** Let `w ∈ Hˢ` and `w' ∈ H^{s-1}`,
`s > 3 / 2 + 1`, represent a real field `U` with vorticity vector `ω` and the field
`-((U·∇)U + ∇q)`. Then `∑ⱼ ⟪w', eⱼ × ∂ⱼ w⟫ = 0` in `L²`, where `w` and `w'` are regarded in
`H^{s-1}`. -/
private theorem sum_inner_compLp_inclusionLp_lineDerivCLM_eq_zero {s : ℝ}
    (hs : (finrank ℝ ℝ³ : ℝ) / 2 + 1 < s) (hr : 0 ≤ s - 2) {w : H^{s}(ℝ³, ℂ³)}
    {w' : H^{s - 1}(ℝ³, ℂ³)} {U ω : ℝ³ → ℝ³} {q : ℝ³ → ℝ}
    (hw : ∀ x, toZeroAtInfty (by linarith) w x = complexificationOfRealₗᵢ ℝ³ (U x))
    (hw' : ∀ x, toZeroAtInfty (by linarith) w' x =
      complexificationOfRealₗᵢ ℝ³ (-(fderiv ℝ U x (U x) + ∇ q x)))
    (hq : Differentiable ℝ q) (hω : ∀ x h, vorticity U x h = euclideanCrossProduct (ω x) h) :
    ∑ j, ⟪inclusionLp (by linarith) (inclusion (by linarith : s - 2 + 1 ≤ s - 1) w'),
      (crossSingle j).complexifyL2.compLp (inclusionLp hr
        (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (EuclideanSpace.single j 1)
          (inclusion (by linarith : s - 2 + 1 ≤ s) w)))⟫_ℂ = 0 := by
  have hs₀ : (finrank ℝ ℝ³ : ℝ) < 2 * s := by linarith
  have hs₁ : (finrank ℝ ℝ³ : ℝ) < 2 * (s - 1) := by linarith
  have hU : ContDiff ℝ 1 U :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs₀ (by push_cast; linarith) hw
  have hv : ⇑(inclusionLp (by linarith) (inclusion (by linarith : s - 2 + 1 ≤ s) w)) =ᵐ[volume]
      fun x ↦ complexificationOfRealₗᵢ ℝ³ (U x) := by
    simpa only [inclusionLp_inclusion] using
      coeFn_inclusionLp_ae_eq_complexificationOfReal hs₀ hw
  have hUM (x : ℝ³) : ‖U x‖ ≤ ‖toZeroAtInfty hs₀ w‖ := by
    simpa [hw] using ZeroAtInftyContinuousMap.norm_coe_le_norm (toZeroAtInfty hs₀ w) x
  have hA : (fun x ↦ fderiv ℝ U x (U x) + ∇ q x) =
      fun x ↦ -complexificationReCLM ℝ³ (toZeroAtInfty hs₁ w' x) := by
    ext1 x
    rw [hw', complexificationReCLM_complexificationOfRealₗᵢ, neg_neg]
  have hA₂ : MemLp (fun x ↦ fderiv ℝ U x (U x) + ∇ q x) 2 volume :=
    (memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs₁ hw').neg.ae_eq
      (.of_forall fun x ↦ by simp only [Pi.neg_apply, neg_neg])
  have hω₂ : MemLp ω 2 volume := by
    simpa [Function.comp_def, complexificationReCLM_complexificationOfRealₗᵢ] using
      (complexificationReCLM ℝ³).comp_memLp'
        ((Lp.memLp _).ae_eq (coeFn_sum_compLp_inclusionLp_lineDerivCLM hr hU hv hω))
  rw [sum_inner_compLp_inclusionLp_lineDerivCLM hr hU hv hω (by
    simpa only [inclusionLp_inclusion] using
      coeFn_inclusionLp_ae_eq_complexificationOfReal hs₁ hw')]
  simp only [inner_neg_left, integral_neg, integral_inner_fderiv_apply_add_gradient_eq_zero hU hUM
    hq hA₂ (hA ▸ by fun_prop) hω hω₂, neg_zero, Complex.ofReal_zero]

/-! ### Conservation of helicity -/

namespace IsEulerHsSolution

variable {s : ℝ} {hs : (finrank ℝ ℝ³ : ℝ) / 2 + 1 < s} {a b : ℝ} {u : ℝ → ℝ³ → ℝ³}
  {p : ℝ → ℝ³ → ℝ}

open BesselPotentialSpace in
/-- **Conservation of helicity.** Let `(u, p)` be an `Hˢ` solution of the Euler equations on
`[a, b]` in `ℝ³`, and `ω t` its vorticity vector, so that the vorticity tensor of `u t` is the
cross product with `ω t`. Then the helicity `∫ ⟪u t, ω t⟫` is constant on `[a, b]`. -/
theorem integral_inner_eq_of_vorticity_eq (h : IsEulerHsSolution hs a b u p)
    {ω : ℝ → ℝ³ → ℝ³}
    (hω : ∀ t ∈ Icc a b, ∀ x v, vorticity (u t) x v = euclideanCrossProduct (ω t x) v)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ x, ⟪u t x, ω t x⟫_ℝ = ∫ x, ⟪u a x, ω a x⟫_ℝ := by
  obtain ⟨w, w', -, -, hd, hu, heq⟩ := h.exists_hasDerivWithinAt
  have hs₃ : (3 : ℝ) / 2 + 1 < s := by
    simpa only [finrank_euclideanSpace_fin, Nat.cast_ofNat] using hs
  have hr : 0 ≤ s - 2 := by linarith
  have hrs : s - 2 + 1 ≤ s := by linarith
  have hrs' : s - 2 + 1 ≤ s - 1 := by linarith
  -- The pairing `Φ τ = ∑ⱼ ⟪W τ, eⱼ × ∂ⱼ W τ⟫` along the path `W` in `H^{s-1}`.
  set D : Fin 3 → H^{s - 2 + 1}(ℝ³, ℂ³) →L[ℂ] Lp ℂ³ 2 (volume : Measure ℝ³) := fun j ↦
    ((crossSingle j).complexifyL2.compLpL 2 volume).comp ((inclusionLp hr).comp
      (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (EuclideanSpace.single j 1)))
  set I : H^{s - 2 + 1}(ℝ³, ℂ³) →L[ℂ] Lp ℂ³ 2 (volume : Measure ℝ³) := inclusionLp (by linarith)
  set W : ℝ → H^{s - 2 + 1}(ℝ³, ℂ³) := fun τ ↦ inclusion hrs (w τ)
  set W' : ℝ → H^{s - 2 + 1}(ℝ³, ℂ³) := fun τ ↦ inclusion hrs' (w' τ)
  have hW (τ : ℝ) (hτ : τ ∈ Icc a b) : HasDerivWithinAt W (W' τ) (Icc a b) τ := by
    have := ((inclusion hrs' : H^{s - 1}(ℝ³, ℂ³) →L[ℂ] _).restrictScalars ℝ).hasFDerivAt
      |>.comp_hasDerivWithinAt τ (hd τ hτ)
    simpa [Function.comp_def, W, W', inclusion_inclusion] using this
  have hΦ (τ : ℝ) (hτ : τ ∈ Icc a b) :
      HasDerivWithinAt (fun σ ↦ ∑ j, ⟪I (W σ), D j (W σ)⟫_ℂ) 0 (Icc a b) τ := by
    have hI := (I.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt τ (hW τ hτ)
    have h' := HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦ hI.inner ℂ
      (((D j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt τ (hW τ hτ))
    simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars'] at h'
    convert h' using 1
    have hzero : ∑ j, ⟪I (W' τ), D j (W τ)⟫_ℂ = 0 := by
      simpa only [I, D, W, W', ContinuousLinearMap.comp_apply, ContinuousLinearMap.compLpL_apply]
        using sum_inner_compLp_inclusionLp_lineDerivCLM_eq_zero hs hr (hu τ hτ) (heq τ hτ)
          (h.differentiable τ hτ) (hω τ hτ)
    have hcomm (j : Fin 3) : ⟪I (W τ), D j (W' τ)⟫_ℂ = ⟪D j (W τ), I (W' τ)⟫_ℂ := by
      simpa only [I, D, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compLpL_apply] using
        inner_compLp_inclusionLp_lineDerivCLM_comm hr j (W τ) (W' τ)
    rw [Finset.sum_add_distrib, hzero, add_zero]
    simp only [hcomm]
    rw [← sum_inner, ← inner_conj_symm, inner_sum, hzero, map_zero]
  -- Hence the pairing is constant; at each time it is the helicity `∫ ⟪u, ω⟫`.
  have hconst := constant_of_has_deriv_right_zero (fun τ hτ ↦ (hΦ τ hτ).continuousWithinAt)
    (fun τ hτ ↦ (hΦ τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hτ)) t ht
  have hval (τ : ℝ) (hτ : τ ∈ Icc a b) :
      ∑ j, ⟪I (W τ), D j (W τ)⟫_ℂ = ((∫ x, ⟪u τ x, ω τ x⟫_ℝ : ℝ) : ℂ) := by
    have hv : ⇑(I (W τ)) =ᵐ[volume] fun x ↦ complexificationOfRealₗᵢ ℝ³ (u τ x) := by
      simpa only [I, W, inclusionLp_inclusion] using
        coeFn_inclusionLp_ae_eq_complexificationOfReal (by linarith) (hu τ hτ)
    simpa only [D, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compLpL_apply] using
      sum_inner_compLp_inclusionLp_lineDerivCLM hr (h.contDiff (k := 1)
        (by push_cast; linarith) hτ) hv (hω τ hτ) hv
  rw [hval t ht, hval a (left_mem_Icc.2 (ht.1.trans ht.2))] at hconst
  exact_mod_cast hconst

end IsEulerHsSolution

end TauCeti
