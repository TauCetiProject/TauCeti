/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Algebra.Jordan.Quadratic.Inverse
public import TauCeti.Analysis.Jordan.Exponential
public import TauCeti.Analysis.Jordan.PositiveCone
import TauCeti.Algebra.Jordan.Frame.Peirce
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.InnerProductSpace.PairingSpace
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Derivative of Jordan inversion, `exp(L_u)` and cone preservation

For every finite-dimensional normed space `E` linearly equivalent to a real commutative Jordan
ring `J` via `e : J ≃ₗ[ℝ] E`, the transported quadratic map `quadraticCLM e` is differentiable
with derivative `quadraticCLMDeriv e` (`hasFDerivAt_quadraticCLM`, `continuous_quadraticCLM`),
even when `J` has no unit.

When `J` is unital, Jordan and formally real, `Ring.inverse (quadraticCLM e x)` equals
`quadraticCLM e (e (jordanInv ℝ (e.symm x)))` (`ringInverse_quadraticCLM`), Jordan inversion
transferred along `e` has Fréchet derivative `-e ∘ P(z)⁻¹ ∘ e⁻¹` at every invertible `z`
(`hasFDerivAt_jordanInv`), and the Jordan exponential satisfies
`e ∘ P(exp(u / 2)) ∘ e⁻¹ = exp(e ∘ L_u ∘ e⁻¹)` (`quadratic_jordanExp_half`),
`exp(e ∘ L_u ∘ e⁻¹) (e 1) = e (exp u)` (`exp_mulLeft_apply_one`), and
`e ((exp(e ∘ L_u ∘ e⁻¹) (e z))⁻¹) = exp(-e ∘ L_u ∘ e⁻¹) (e z⁻¹)` (`jordanInv_exp_mulLeft`).
Finally, `P(x)` preserves `posCone ℝ J` for invertible `x` and `squareCone J` for every `x`
(`quadratic_mem_posCone_of_invertible`, `quadratic_mem_squareCone`).

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Sections II.3, III.2, III.3 and III.4.
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti.Jordan

attribute [local instance] IsScalarTower.of_commMagma

/-! ## Derivative and continuity of the transported quadratic map -/

section QuadDeriv

variable {J E : Type*} [NonUnitalNonAssocCommRing J] [Module ℝ J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]

private def conjCLM (e : J ≃ₗ[ℝ] E) : Module.End ℝ J ≃ₐ[ℝ] (E →L[ℝ] E) :=
  (e.conjAlgEquiv ℝ).trans (Module.End.toContinuousLinearMap E)

private theorem conjCLM_apply (e : J ≃ₗ[ℝ] E) (f : Module.End ℝ J) (x : E) :
    conjCLM e f x = e (f (e.symm x)) := (rfl)

variable [SMulCommClass ℝ J J]

private def mulCLM (e : J ≃ₗ[ℝ] E) : E →L[ℝ] E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    ((conjCLM e).toLinearMap ∘ₗ LinearMap.mul ℝ J ∘ₗ e.symm.toLinearMap)

private theorem mulCLM_apply (e : J ≃ₗ[ℝ] E) (x y : E) :
    mulCLM e x y = e (e.symm x * e.symm y) := (rfl)

/-- The quadratic representation transferred along `e : J ≃ₗ[ℝ] E` as a continuous linear operator
on `E`. -/
def quadraticCLM (e : J ≃ₗ[ℝ] E) (x : E) : E →L[ℝ] E :=
  conjCLM e (quadratic ℝ (e.symm x))

/-- Evaluation of the transferred quadratic operator. -/
@[simp]
theorem quadraticCLM_apply (e : J ≃ₗ[ℝ] E) (x y : E) :
    quadraticCLM e x y = e (quadratic ℝ (e.symm x) (e.symm y)) := (rfl)

private def quadraticBilin (e : J ≃ₗ[ℝ] E) : E →L[ℝ] E →L[ℝ] (E →L[ℝ] E) :=
  (2 : ℝ) • (ContinuousLinearMap.compL ℝ E E E).bilinearComp (mulCLM e) (mulCLM e) -
    (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] E) (mulCLM e)).comp (mulCLM e)

private theorem quadraticCLM_eq_bilin (e : J ≃ₗ[ℝ] E) (x : E) :
    quadraticCLM e x = quadraticBilin e x x := by
  ext y
  simp [quadraticCLM_apply, quadraticBilin, mulCLM_apply, quadratic_apply]

/-- The Fréchet derivative of `quadraticCLM e` at `z`, obtained by polarizing the underlying
bilinear map. -/
def quadraticCLMDeriv (e : J ≃ₗ[ℝ] E) (z : E) : E →L[ℝ] (E →L[ℝ] E) :=
  (quadraticBilin e).flip z + quadraticBilin e z

/-- Evaluation of the Fréchet derivative of `quadraticCLM e` at `z` in direction `h` on `w`. -/
theorem quadraticCLMDeriv_apply (e : J ≃ₗ[ℝ] E) (z h w : E) :
    quadraticCLMDeriv e z h w =
      e ((2 : ℝ) • (e.symm h * (e.symm z * e.symm w) + e.symm z * (e.symm h * e.symm w) -
        e.symm z * e.symm h * e.symm w)) := by
  simp [quadraticCLMDeriv, quadraticBilin, mulCLM_apply, mul_comm (e.symm h) (e.symm z)]
  module

/-- The transferred quadratic map `quadraticCLM e` is differentiable at every point `z`, with
Fréchet derivative `quadraticCLMDeriv e z`. -/
theorem hasFDerivAt_quadraticCLM (e : J ≃ₗ[ℝ] E) (z : E) :
    HasFDerivAt (quadraticCLM e) (quadraticCLMDeriv e z) z := by
  have hfun : quadraticCLM e = fun x ↦ quadraticBilin e x x := funext (quadraticCLM_eq_bilin e)
  rw [hfun]
  exact (quadraticBilin e).hasFDerivAt_apply_self z

/-- The transferred quadratic map `quadraticCLM e` is continuous. -/
theorem continuous_quadraticCLM (e : J ≃ₗ[ℝ] E) : Continuous (quadraticCLM e) :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasFDerivAt_quadraticCLM e z).continuousAt

end QuadDeriv

/-! ## The derivative of Jordan inversion -/

section InvDeriv

variable {J E : Type*} [NonAssocCommRing J] [Module ℝ J] [SMulCommClass ℝ J J]
  [IsCommJordan J] [IsFormallyReal J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]

private theorem isUnit_quadraticCLM (e : J ≃ₗ[ℝ] E) {x : E}
    (hx : (0 : ℝ) ∉ spectralEigenvalues ℝ (e.symm x)) : IsUnit (quadraticCLM e x) := by
  have : Module.Finite ℝ J := Module.Finite.equiv e.symm
  exact ((isUnit_quadratic_iff (K := ℝ) (e.symm x)).mpr hx).map (conjCLM e)

/-- At an invertible element, the operator inverse of `quadraticCLM e x` is
`quadraticCLM e (e (jordanInv ℝ (e.symm x)))`. -/
theorem ringInverse_quadraticCLM (e : J ≃ₗ[ℝ] E) {x : E}
    (hx : (0 : ℝ) ∉ spectralEigenvalues ℝ (e.symm x)) :
    Ring.inverse (quadraticCLM e x) = quadraticCLM e (e (jordanInv ℝ (e.symm x))) := by
  have : Module.Finite ℝ J := Module.Finite.equiv e.symm
  change Ring.inverse (conjCLM e (quadratic ℝ (e.symm x))) =
    conjCLM e (quadratic ℝ (e.symm (e (jordanInv ℝ (e.symm x)))))
  rw [← map_ringInverse, ringInverse_quadratic hx, e.symm_apply_apply]

/-- Applying `Ring.inverse (quadraticCLM e x)` to `x` recovers the transferred Jordan inverse. -/
theorem ringInverse_quadraticCLM_apply (e : J ≃ₗ[ℝ] E) {x : E}
    (hx : (0 : ℝ) ∉ spectralEigenvalues ℝ (e.symm x)) :
    Ring.inverse (quadraticCLM e x) x = e (jordanInv ℝ (e.symm x)) := by
  have : Module.Finite ℝ J := Module.Finite.equiv e.symm
  rw [ringInverse_quadraticCLM e hx, quadraticCLM_apply, e.symm_apply_apply,
    quadratic_jordanInv_apply_self]

private theorem quadraticCLMDeriv_apply_jordanInv (e : J ≃ₗ[ℝ] E) {z : J}
    (hz : (0 : ℝ) ∉ spectralEigenvalues ℝ z) (h : E) :
    quadraticCLMDeriv e (e z) h (e (jordanInv ℝ z)) = (2 : ℝ) • h := by
  have : Module.Finite ℝ J := Module.Finite.equiv e.symm
  have h1 : z * jordanInv ℝ z = 1 := mul_jordanInv_eq_one hz
  have hcomm : z * (e.symm h * jordanInv ℝ z) = (z * e.symm h) * jordanInv ℝ z := by
    have hc := LinearMap.congr_fun (commute_mulLeft_jordanInv (K := ℝ) z).eq (e.symm h)
    simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply] at hc
    rw [mul_comm (e.symm h) (jordanInv ℝ z), ← hc, mul_comm (jordanInv ℝ z)]
  rw [quadraticCLMDeriv_apply, e.symm_apply_apply, e.symm_apply_apply, h1, mul_one, hcomm]
  simp only [add_sub_cancel_right, map_smul, e.apply_symm_apply]

/-- At an invertible `z`, Jordan inversion transferred along `e : J ≃ₗ[ℝ] E` has Fréchet
derivative `-e ∘ P(z)⁻¹ ∘ e⁻¹` in every finite-dimensional normed space `E`. -/
theorem hasFDerivAt_jordanInv (e : J ≃ₗ[ℝ] E) {z : J} (hz : (0 : ℝ) ∉ spectralEigenvalues ℝ z) :
    HasFDerivAt (fun x : E ↦ e (jordanInv ℝ (e.symm x)))
      (-LinearMap.toContinuousLinearMap (e.conj (quadratic ℝ (jordanInv ℝ z)))) (e z) := by
  have : Module.Finite ℝ J := Module.Finite.equiv e.symm
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hz' : (0 : ℝ) ∉ spectralEigenvalues ℝ (e.symm (e z)) := by simpa using hz
  -- Differentiate `x⁻¹ = P(x)⁻¹ x`, which holds near `e z`.
  have hinv := (hasFDerivAt_quadraticCLM e (e z)).ringInverse (isUnit_quadraticCLM e hz')
  have happly := hinv.clm_apply (hasFDerivAt_id (e z))
  have hopen : IsOpen {x : E | (0 : ℝ) ∉ spectralEigenvalues ℝ (e.symm x)} := by
    let : TopologicalSpace J := moduleTopology ℝ J
    have : ContinuousAdd J := ModuleTopology.continuousAdd ℝ J
    have : ContinuousSMul ℝ J := ModuleTopology.continuousSMul ℝ J
    have : ContinuousNeg J := ContinuousNeg.of_continuousConstSMul ℝ J
    have : IsTopologicalAddGroup J := {}
    have : T2Space J := t2Space_moduleTopology
    exact isOpen_setOf_zero_notMem_spectralEigenvalues.preimage
      e.symm.toLinearMap.continuous_of_finiteDimensional
  have heq : (fun x : E ↦ e (jordanInv ℝ (e.symm x))) =ᶠ[𝓝 (e z)]
      (fun x ↦ Ring.inverse (quadraticCLM e x) x) := by
    filter_upwards [hopen.mem_nhds hz'] with x hx
    exact (ringInverse_quadraticCLM_apply e hx).symm
  refine (happly.congr_of_eventuallyEq heq).congr_fderiv ?_
  ext h
  simp [ContinuousLinearMap.mul_def, ringInverse_quadraticCLM e hz', e.symm_apply_apply,
    quadraticCLM_apply, quadratic_jordanInv_apply_self, quadraticCLMDeriv_apply_jordanInv e hz]
  module

end InvDeriv

/-! ## `exp(L_u)` and the Jordan exponential -/

section ExpMulLeft

variable {J E : Type*} [NonAssocCommRing J] [Module ℝ J] [SMulCommClass ℝ J J]
  [IsCommJordan J] [IsFormallyReal J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]

/-- `e ∘ P(exp(u / 2)) ∘ e⁻¹ = exp(e ∘ L_u ∘ e⁻¹)` in every finite-dimensional normed space `E`. -/
theorem quadratic_jordanExp_half (e : J ≃ₗ[ℝ] E) (u : J) :
    LinearMap.toContinuousLinearMap (e.conj (quadratic ℝ (jordanExp ((2 : ℝ)⁻¹ • u)))) =
      NormedSpace.exp (LinearMap.toContinuousLinearMap (e.conj (LinearMap.mulLeft ℝ u))) := by
  classical
  have : Module.Finite ℝ J := Module.Finite.equiv e.symm
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution ℝ u
  have hu2 : (2 : ℝ)⁻¹ • u = ∑ k, ((2 : ℝ)⁻¹ * a k) • p k := by
    simp_rw [hrep, Finset.smul_sum, smul_smul]
  change conjCLM e (quadratic ℝ (jordanExp ((2 : ℝ)⁻¹ • u))) =
    NormedSpace.exp (conjCLM e (LinearMap.mulLeft ℝ u))
  rw [← AlgEquiv.eq_symm_apply]
  -- Both sides act on the `(i, j)` Peirce block of `u` as the scalar `exp((a i + a j) / 2)`.
  refine hp.linearMap_ext_peirceBlock fun i j y hy ↦ ?_
  have hLu : conjCLM e (LinearMap.mulLeft ℝ u) (e y) = ((a i + a j) * ⅟(2 : ℝ)) • e y := by
    simp only [conjCLM_apply, LinearEquiv.symm_apply_apply, LinearMap.mulLeft_apply, hrep,
      sum_smul_mul_of_mem_peirceBlock hp a hy, map_smul]
  have hexp := ContinuousLinearMap.exp_apply_of_apply_eq_smul _ hLu
  rw [← Real.exp_eq_exp_ℝ] at hexp
  have hsymm (T : E →L[ℝ] E) : e ((conjCLM e).symm T y) = T (e y) := by
    simpa only [conjCLM_apply, e.symm_apply_apply] using
      congrArg (fun f : E →L[ℝ] E ↦ f (e y)) ((conjCLM e).apply_symm_apply T)
  apply e.injective
  rw [hsymm, hexp, jordanExp_eq_sum_of_isCompleteSystem hp hu2,
    quadratic_sum_smul_of_mem_peirceBlock hp _ hy, ← Real.exp_add, map_smul, invOf_eq_inv]
  congr 2
  ring

/-- `exp(e ∘ L_u ∘ e⁻¹) (e 1) = e (exp u)`. Replace `u` by `t • u` for the flow through `1`. -/
theorem exp_mulLeft_apply_one (e : J ≃ₗ[ℝ] E) (u : J) :
    NormedSpace.exp (LinearMap.toContinuousLinearMap (e.conj (LinearMap.mulLeft ℝ u))) (e 1) =
      e (jordanExp u) := by
  have : Module.Finite ℝ J := Module.Finite.equiv e.symm
  rw [← quadratic_jordanExp_half]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply, quadratic_apply_one]
  congr 1
  rw [jordanExp_def, jordanExp_def, spectralMap_apply_smul, ← spectralMap_mul]
  exact spectralMap_eq_iff.mpr fun t _ ↦ by
    simp only [Pi.mul_apply, ← Real.exp_add]
    congr 1
    ring

/-- `(exp(e ∘ L_u ∘ e⁻¹) (e z))⁻¹ = exp(-e ∘ L_u ∘ e⁻¹) (e z⁻¹)` for invertible `z`. Replace `u`
by `t • u` for the flow of `L_u` through `z`. -/
theorem jordanInv_exp_mulLeft (e : J ≃ₗ[ℝ] E) (u : J) {z : J}
    (hz : (0 : ℝ) ∉ spectralEigenvalues ℝ z) :
    e (jordanInv ℝ (e.symm
        (NormedSpace.exp
          (LinearMap.toContinuousLinearMap (e.conj (LinearMap.mulLeft ℝ u))) (e z)))) =
      NormedSpace.exp (-LinearMap.toContinuousLinearMap (e.conj (LinearMap.mulLeft ℝ u)))
        (e (jordanInv ℝ z)) := by
  have : Module.Finite ℝ J := Module.Finite.equiv e.symm
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hv : (0 : ℝ) ∉ spectralEigenvalues ℝ (jordanExp ((2 : ℝ)⁻¹ • u)) :=
    fun h0 ↦ (mem_posCone.mp (jordanExp_mem_posCone _) 0 h0).false
  rw [← ContinuousLinearMap.expEquiv_symm_apply, ContinuousLinearEquiv.eq_symm_apply,
    ContinuousLinearMap.expEquiv_apply, ← quadratic_jordanExp_half]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply, jordanInv_quadratic hv hz]
  exact congrArg e (LinearMap.congr_fun (quadratic_comp_quadratic_jordanInv hv) (jordanInv ℝ z))

end ExpMulLeft

/-! ## The quadratic representation preserves the cones -/

section ConePreservation

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J] [SMulCommClass ℝ J J]
  [IsCommJordan J] [Module.Finite ℝ J] [IsFormallyReal J]

private theorem isPosDef_traceForm : (traceForm ℝ (A := J)).IsPosDef where
  isSymm := LinearMap.isSymm_def.2 (traceForm_comm ℝ)
  re_apply_self_pos x hx := by
    simpa only [RCLike.re_to_real, LinearMap.BilinMap.toQuadraticMap_apply] using
      posDef_traceForm ℝ x hx

/-- For invertible `x`, `P(x)` maps the positive cone into itself. -/
theorem quadratic_mem_posCone_of_invertible {x y : J} (hx : (0 : ℝ) ∉ spectralEigenvalues ℝ x)
    (hy : y ∈ posCone ℝ J) : quadratic ℝ x y ∈ posCone ℝ J := by
  let : TopologicalSpace J := moduleTopology ℝ J
  have : ContinuousAdd J := ModuleTopology.continuousAdd ℝ J
  have : ContinuousSMul ℝ J := ModuleTopology.continuousSMul ℝ J
  have : ContinuousNeg J := ContinuousNeg.of_continuousConstSMul ℝ J
  have : IsTopologicalAddGroup J := {}
  have : T2Space J := t2Space_moduleTopology
  -- The image of the cone under `P(x)` is connected, contains `x * x` and consists of invertible
  -- elements, so it stays in the open cone and never meets the open complement of the squares.
  have hsub : quadratic ℝ x '' posCone ℝ J ⊆ posCone ℝ J := by
    refine (isPreconnected_posCone.image _
      (quadratic ℝ x).continuous_of_finiteDimensional.continuousOn).subset_left_of_subset_union
      isOpen_posCone isClosed_squareCone.isOpen_compl
      (Set.disjoint_left.mpr fun z hz hz' ↦ hz' (mem_squareCone_of_mem_posCone hz)) ?_
      ⟨_, ⟨1, one_mem_posCone ℝ J, rfl⟩, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      simp only [Set.mem_union, Set.mem_compl_iff]
      refine or_iff_not_imp_right.mpr fun h ↦
        mem_posCone_iff_mem_squareCone_and_zero_notMem.mpr ⟨not_not.mp h, ?_⟩
      exact (zero_notMem_spectralEigenvalues_quadratic_iff x z).mpr
        ⟨hx, fun h0 ↦ (mem_posCone.mp hz 0 h0).false⟩
    · simpa using (mul_self_mem_posCone_iff (K := ℝ)).mpr hx
  exact hsub ⟨y, hy, rfl⟩

private theorem eventually_zero_notMem_spectralEigenvalues (x : J) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) ∉ spectralEigenvalues ℝ (x + t • (1 : J)) := by
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution ℝ x
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, a i + t ≠ 0 := by
    refine eventually_all.mpr fun i ↦ ?_
    filter_upwards [(nhdsGT_le_nhdsNE (0 : ℝ)).trans (nhdsNE_le_cofinite 0)
      (Filter.eventually_cofinite_ne (-a i))] with t ht h
    exact ht (add_eq_zero_iff_neg_eq.mp h).symm
  filter_upwards [hev] with t ht
  rw [mem_spectralEigenvalues_iff_of_isCompleteSystem hp (hrep ▸ hp.sum_smul_add_smul_one a t)]
  exact fun ⟨i, hi⟩ ↦ ht i hi

/-- `P(x)` maps the cone of squares into itself, also for singular `x`. -/
theorem quadratic_mem_squareCone (x : J) {y : J} (hy : y ∈ squareCone J) :
    quadratic ℝ x y ∈ squareCone J := by
  let : (traceForm ℝ (A := J)).IsPosDef := isPosDef_traceForm
  let e := LinearMap.PairingSpace.equiv (traceForm ℝ (A := J))
  have : Module.Finite ℝ (LinearMap.PairingSpace (traceForm ℝ (A := J))) := Module.Finite.equiv e
  let : TopologicalSpace J := moduleTopology ℝ J
  have : ContinuousAdd J := ModuleTopology.continuousAdd ℝ J
  have : ContinuousSMul ℝ J := ModuleTopology.continuousSMul ℝ J
  have : ContinuousNeg J := ContinuousNeg.of_continuousConstSMul ℝ J
  have : IsTopologicalAddGroup J := {}
  have : T2Space J := t2Space_moduleTopology
  -- Approximate `x` and `y` by `x + t` and `y + t` for small `t > 0`.
  let f : ℝ → J := fun t ↦
    e.symm (quadraticCLM e (e x + t • e 1) (e y + t • e 1))
  have hf : Continuous f :=
    e.symm.toLinearMap.continuous_of_finiteDimensional.comp
      (((continuous_quadraticCLM e).comp (by fun_prop)).clm_apply (by fun_prop))
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ squareCone J := by
    filter_upwards [eventually_zero_notMem_spectralEigenvalues x, self_mem_nhdsWithin] with t hx ht
    have hfx : f t = quadratic ℝ (x + t • (1 : J)) (y + t • (1 : J)) := by
      simp [f, quadraticCLM_apply]
    rw [hfx]
    exact mem_squareCone_of_mem_posCone
      (quadratic_mem_posCone_of_invertible hx (add_smul_one_mem_posCone hy ht))
  have hlim := isClosed_squareCone.mem_of_tendsto
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hmem
  simpa [f, quadraticCLM_apply] using hlim

end ConePreservation

end TauCeti.Jordan
