/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Algebra.Jordan.Inversion
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Jordan.Euclidean
import TauCeti.Algebra.Jordan.Frame.Peirce
import TauCeti.Analysis.InnerProductSpace.PairingSpace
import TauCeti.Analysis.LocallyConvex.Normable
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Topology of the cones, derivative of Jordan inversion and the Jordan exponential

In a finite-dimensional formally real unital commutative Jordan algebra `J` over `ℝ`, the positive
cone and the set of invertible elements are open and the cone of squares is closed in every
Hausdorff real vector space topology. For every normed space `E` linearly equivalent to `J` via
`e : J ≃ₗ[ℝ] E`, Jordan inversion transferred along `e` is differentiable at every invertible `z`
with Fréchet derivative `-e ∘ P(z)⁻¹ ∘ e⁻¹`, and the Jordan exponential satisfies
`e ∘ P(exp(u / 2)) ∘ e⁻¹ = exp(e ∘ L_u ∘ e⁻¹)` and
`e ((exp(e ∘ L_u ∘ e⁻¹) (e z))⁻¹) = exp(-e ∘ L_u ∘ e⁻¹) (e z⁻¹)`. Finally, `P(x)` preserves the
positive cone for invertible `x` and preserves the cone of squares for every `x`.

The inner product `LinearMap.PairingSpace (traceForm ℝ)` is used privately to obtain open balls
inside `posCone ℝ J`; all public statements are independent of the choice of norm or topology.

## Main definitions

* `TauCeti.Jordan.jordanExp`: the Jordan exponential `spectralMap ℝ Real.exp`.

## Main results

* `TauCeti.Jordan.isOpen_posCone`, `TauCeti.Jordan.isClosed_squareCone`, and
  `TauCeti.Jordan.isOpen_setOf_zero_notMem_spectralEigenvalues`: openness of the positive cone and
  of invertible elements, and closedness of the cone of squares.
* `TauCeti.Jordan.hasFDerivAt_jordanInv`: at an invertible `z`, Jordan inversion has Fréchet
  derivative `-P(z)⁻¹`.
* `TauCeti.Jordan.range_jordanExp`: the exponential maps `J` onto the positive cone.
* `TauCeti.Jordan.quadratic_jordanExp_half`, `TauCeti.Jordan.exp_mulLeft_apply_one`, and
  `TauCeti.Jordan.jordanInv_exp_mulLeft`: `P(exp(u / 2)) = exp(L_u)`, `exp(L_u) 1 = exp(u)`, and
  `(exp(L_u) z)⁻¹ = exp(-L_u) z⁻¹`.
* `TauCeti.Jordan.quadratic_mem_posCone_of_invertible` and
  `TauCeti.Jordan.quadratic_mem_squareCone`: `P(x)` preserves `posCone ℝ J` for invertible `x` and
  `squareCone J` for every `x`.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Sections II.3, III.2, III.3 and III.4.
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti.Jordan

attribute [local instance] IsScalarTower.of_commMagma

private theorem sum_smul_add_smul_one {ι : Type*} [Fintype ι] {J : Type*} [NonAssocCommRing J]
    [Module ℝ J] {p : ι → J} (hp : IsCompleteSystem p) (a : ι → ℝ) (t : ℝ) :
    ∑ i, a i • p i + t • (1 : J) = ∑ i, (a i + t) • p i := by
  simp_rw [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hp.sum_eq_one]

private theorem linearMap_ext_peirceBlock {ι J : Type*} [Fintype ι] [DecidableEq ι]
    [NonAssocCommRing J] [Module ℝ J] [SMulCommClass ℝ J J] [IsCommJordan J] {p : ι → J}
    (hp : IsCompleteSystem p) {f g : J →ₗ[ℝ] J}
    (hfg : ∀ i j : ι, ∀ y ∈ peirceBlock ℝ p s(i, j), f y = g y) : f = g := by
  rw [← LinearMap.eqLocus_eq_top, eq_top_iff, ← iSup_peirceBlock_eq_top (R := ℝ) hp]
  refine iSup_le fun s ↦ ?_
  induction s using Sym2.ind with
  | _ i j => exact hfg i j

/-! ## Topology of the two cones -/

section ConeTopology

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J] [SMulCommClass ℝ J J]
  [IsCommJordan J] [Module.Finite ℝ J] [IsFormallyReal J]

private theorem isPosDef_traceForm : (traceForm ℝ (A := J)).IsPosDef where
  isSymm := LinearMap.isSymm_def.2 (traceForm_comm ℝ)
  re_apply_self_pos x hx := by
    simpa only [RCLike.re_to_real, LinearMap.BilinMap.toQuadraticMap_apply] using
      posDef_traceForm ℝ x hx

private theorem mem_posCone_of_ball [(traceForm ℝ (A := J)).IsPosDef]
    {x y : LinearMap.PairingSpace (traceForm ℝ (A := J))} {ε : ℝ}
    (hx : (LinearMap.PairingSpace.equiv (traceForm ℝ (A := J))).symm x - ε • (1 : J) ∈
      squareCone J)
    (hxy : ‖y - x‖ < ε) :
    (LinearMap.PairingSpace.equiv (traceForm ℝ (A := J))).symm y ∈ posCone ℝ J := by
  let e := LinearMap.PairingSpace.equiv (traceForm ℝ (A := J))
  obtain ⟨m, q, b, hq, -, hyrep⟩ := spectralResolution ℝ (e.symm y)
  refine (mem_posCone_iff_pos_of_spectral hq hyrep).mpr fun j ↦ ?_
  have hμ : 1 ≤ mulTrace ℝ (q j) :=
    one_le_mulTrace_of_isIdempotentElem ℝ (hq.isIdempotentElem j) (hq.nonzero j)
  have hx' := associativeForm_nonneg_of_mem_squareCone (traceForm_assoc ℝ)
    (posDef_traceForm ℝ).nonneg (hq.isIdempotentElem j).mem_squareCone hx
  rw [map_sub, map_smul, traceForm_apply ℝ (q j) 1, mul_one, smul_eq_mul] at hx'
  have hq_norm : ‖e (q j)‖ ≤ mulTrace ℝ (q j) := by
    rw [norm_eq_sqrt_real_inner, LinearMap.PairingSpace.inner_def, traceForm_apply,
      (hq.isIdempotentElem j).eq]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hdiff : |traceForm ℝ (q j) (e.symm (y - x))| < mulTrace ℝ (q j) * ε := by
    have hin := abs_real_inner_le_norm (e (q j)) (y - x)
    have hinner : inner ℝ (e (q j)) (y - x) = traceForm ℝ (q j) (e.symm (y - x)) := by
      conv_lhs => rw [← e.apply_symm_apply (y - x)]
      exact LinearMap.PairingSpace.inner_def (traceForm ℝ (A := J)) (q j) (e.symm (y - x))
    rw [hinner] at hin
    calc _ ≤ ‖e (q j)‖ * ‖y - x‖ := hin
      _ ≤ mulTrace ℝ (q j) * ‖y - x‖ := by gcongr
      _ < mulTrace ℝ (q j) * ε := by gcongr
  have hy : traceForm ℝ (q j) (e.symm y) = b j * mulTrace ℝ (q j) := by
    rw [hyrep, traceForm_apply, hq.mul_sum_smul, map_smul, smul_eq_mul]
  rw [map_sub, map_sub, hy] at hdiff
  have hpos : 0 < b j * mulTrace ℝ (q j) := by linarith [(abs_lt.mp hdiff).1]
  exact pos_of_mul_pos_left hpos (by linarith)

/-- The positive cone is open in every Hausdorff real vector space topology. -/
theorem isOpen_posCone [TopologicalSpace J] [ContinuousAdd J] [ContinuousSMul ℝ J] [T0Space J] :
    IsOpen (posCone ℝ J) := by
  let : (traceForm ℝ (A := J)).IsPosDef := isPosDef_traceForm
  let e := LinearMap.PairingSpace.equiv (traceForm ℝ (A := J))
  have : ContinuousNeg J := ContinuousNeg.of_continuousConstSMul ℝ J
  have : IsTopologicalAddGroup J := {}
  have hopen : IsOpen (e.symm ⁻¹' posCone ℝ J) := by
    refine Metric.isOpen_iff.mpr fun x hx ↦ ?_
    obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution ℝ (e.symm x)
    -- The smallest eigenvalue of `x` is the radius of a ball in the cone.
    obtain ⟨ε, hε, hle⟩ : ∃ ε > 0, ∀ i, ε ≤ a i := by
      have ha := (mem_posCone_iff_pos_of_spectral hp hrep).mp hx
      rcases isEmpty_or_nonempty (Fin n) with h | h
      · exact ⟨1, one_pos, isEmptyElim⟩
      · obtain ⟨i, hi⟩ := Finite.exists_min a
        exact ⟨a i, ha i, hi⟩
    refine ⟨ε, hε, fun y hy ↦ mem_posCone_of_ball ?_ (mem_ball_iff_norm.mp hy)⟩
    rw [hrep, sub_eq_add_neg, ← neg_smul, sum_smul_add_smul_one hp]
    exact (hp.sum_smul_mem_squareCone_iff _).mpr fun i ↦ by linarith [hle i]
  have hpre : posCone ℝ J = e ⁻¹' (e.symm ⁻¹' posCone ℝ J) := by ext x; simp
  rw [hpre]
  exact hopen.preimage e.toLinearMap.continuous_of_finiteDimensional

/-- The cone of squares is closed in every Hausdorff real vector space topology. -/
theorem isClosed_squareCone [TopologicalSpace J] [ContinuousAdd J] [ContinuousSMul ℝ J]
    [T0Space J] : IsClosed (squareCone J) := by
  have : ContinuousNeg J := ContinuousNeg.of_continuousConstSMul ℝ J
  have : IsTopologicalAddGroup J := {}
  have hEq : squareCone J = ⋂ z ∈ squareCone J, {x : J | 0 ≤ traceForm ℝ z x} := by
    ext x
    simpa using mem_squareCone_iff_forall_form_nonneg (traceForm_assoc ℝ (J := J))
      (posDef_traceForm ℝ)
  rw [hEq]
  exact isClosed_biInter fun z _ ↦
    isClosed_le continuous_const (traceForm ℝ z).continuous_of_finiteDimensional

/-- The set of invertible elements is open in every Hausdorff real vector space topology. -/
theorem isOpen_setOf_zero_notMem_spectralEigenvalues [TopologicalSpace J] [ContinuousAdd J]
    [ContinuousSMul ℝ J] [T0Space J] :
    IsOpen {x : J | (0 : ℝ) ∉ spectralEigenvalues ℝ x} := by
  have : ContinuousNeg J := ContinuousNeg.of_continuousConstSMul ℝ J
  have : IsTopologicalAddGroup J := {}
  have : IsNormableSpace ℝ J := isNormableSpace_of_finiteDimensional
  let : NormedAddCommGroup J := IsNormableSpace.toNormedAddCommGroup ℝ J
  let : NormedSpace ℝ J := IsNormableSpace.toNormedSpace ℝ J
  let mulCLM : J →L[ℝ] J →L[ℝ] J :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.mul ℝ J)
  have hEq : {x : J | (0 : ℝ) ∉ spectralEigenvalues ℝ x} =
      (fun x : J ↦ mulCLM x x) ⁻¹' posCone ℝ J := by
    ext x
    simpa [mulCLM] using (mul_self_mem_posCone_iff (K := ℝ) (y := x)).symm
  rw [hEq]
  exact isOpen_posCone.preimage (by fun_prop)

end ConeTopology

/-! ## The derivative of Jordan inversion -/

section InvDeriv

variable {J E : Type*} [NonAssocCommRing J] [Module ℝ J]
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

private def quadCLM (e : J ≃ₗ[ℝ] E) (x : E) : E →L[ℝ] E :=
  conjCLM e (quadratic ℝ (e.symm x))

private theorem quadCLM_apply (e : J ≃ₗ[ℝ] E) (x y : E) :
    quadCLM e x y = e (quadratic ℝ (e.symm x) (e.symm y)) := (rfl)

private theorem quadCLM_eq (e : J ≃ₗ[ℝ] E) (x : E) :
    quadCLM e x = (2 : ℝ) • (mulCLM e x * mulCLM e x) - mulCLM e (mulCLM e x x) := by
  ext y
  simp [quadCLM_apply, mulCLM_apply, quadratic_apply, ContinuousLinearMap.mul_def]

private def quadDeriv (e : J ≃ₗ[ℝ] E) (z : E) : E →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦
        (2 : ℝ) • (mulCLM e h * mulCLM e z + mulCLM e z * mulCLM e h) -
          (2 : ℝ) • mulCLM e (mulCLM e z h)
      map_add' := fun h₁ h₂ ↦ by
        ext w
        simp [mulCLM_apply, ContinuousLinearMap.mul_def, add_mul, mul_add]
        abel
      map_smul' := fun r h ↦ by
        ext w
        simp [mulCLM_apply, ContinuousLinearMap.mul_def]
        module }

private theorem hasFDerivAt_quadCLM (e : J ≃ₗ[ℝ] E) (z : E) :
    HasFDerivAt (quadCLM e) (quadDeriv e z) z := by
  have h1 : HasFDerivAt (mulCLM e) (mulCLM e) z := (mulCLM e).hasFDerivAt
  have hcompB := (ContinuousLinearMap.compL ℝ E E E).isBoundedBilinearMap.hasFDerivAt
    (mulCLM e z, mulCLM e z)
  have hsq := hcompB.comp z (h1.prodMk h1)
  have hxx := h1.clm_apply (hasFDerivAt_id z)
  have hcomp := (mulCLM e).hasFDerivAt.comp z hxx
  have hfn : (fun x : E ↦ quadCLM e x) =ᶠ[𝓝 z]
      (fun x ↦ (2 : ℝ) • ((ContinuousLinearMap.compL ℝ E E E) (mulCLM e x) (mulCLM e x)) -
        mulCLM e (mulCLM e x x)) :=
    .of_forall fun x ↦ by
      dsimp only
      rw [quadCLM_eq e x, ContinuousLinearMap.mul_def, ContinuousLinearMap.compL_apply]
  refine (((hsq.const_smul (2 : ℝ)).sub hcomp).congr_fderiv ?_).congr_of_eventuallyEq hfn
  ext h w
  simp [quadDeriv, mulCLM_apply, ContinuousLinearMap.mul_def, mul_comm (e.symm h) (e.symm z),
    two_smul]
  abel

private theorem continuous_quadCLM (e : J ≃ₗ[ℝ] E) : Continuous (quadCLM e) :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasFDerivAt_quadCLM e z).continuousAt

variable [IsCommJordan J] [IsFormallyReal J]

private theorem quadDeriv_apply_jordanInv (e : J ≃ₗ[ℝ] E) {z : J}
    (hz : (0 : ℝ) ∉ spectralEigenvalues ℝ z) (h : E) :
    quadDeriv e (e z) h (e (jordanInv ℝ z)) = (2 : ℝ) • h := by
  have : Module.Finite ℝ J := Module.Finite.equiv e.symm
  apply e.symm.injective
  have h1 : z * jordanInv ℝ z = 1 := mul_jordanInv_eq_one hz
  have hcomm : z * (e.symm h * jordanInv ℝ z) = (z * e.symm h) * jordanInv ℝ z := by
    have hc := LinearMap.congr_fun (commute_mulLeft_jordanInv (K := ℝ) z).eq (e.symm h)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
      LinearMap.mulLeft_apply, LinearMap.mulLeft_apply] at hc
    rw [mul_comm (e.symm h) (jordanInv ℝ z), ← hc, mul_comm (jordanInv ℝ z)]
  have hsimp : e.symm (quadDeriv e (e z) h (e (jordanInv ℝ z))) =
      (2 : ℝ) • ((e.symm h * (z * jordanInv ℝ z)) + (z * (e.symm h * jordanInv ℝ z))) -
        (2 : ℝ) • ((z * e.symm h) * jordanInv ℝ z) := by
    simp [quadDeriv, mulCLM_apply, ContinuousLinearMap.mul_def]
  rw [hsimp, h1, mul_one, hcomm, map_smul]
  module

private def quadUnit (e : J ≃ₗ[ℝ] E) {x : E}
    (hx : (0 : ℝ) ∉ spectralEigenvalues ℝ (e.symm x)) : (E →L[ℝ] E)ˣ :=
  letI : Module.Finite ℝ J := Module.Finite.equiv e.symm
  ⟨quadCLM e x, quadCLM e (e (jordanInv ℝ (e.symm x))),
    by
      ext y
      simpa [ContinuousLinearMap.mul_def, quadCLM_apply] using
        congrArg e (LinearMap.congr_fun (quadratic_comp_quadratic_jordanInv hx) (e.symm y)),
    by
      ext y
      simpa [ContinuousLinearMap.mul_def, quadCLM_apply] using
        congrArg e (LinearMap.congr_fun (quadratic_jordanInv_comp_quadratic hx) (e.symm y))⟩

private theorem ringInverse_quadCLM_apply (e : J ≃ₗ[ℝ] E) {x : E}
    (hx : (0 : ℝ) ∉ spectralEigenvalues ℝ (e.symm x)) :
    Ring.inverse (quadCLM e x) x = e (jordanInv ℝ (e.symm x)) := by
  have : Module.Finite ℝ J := Module.Finite.equiv e.symm
  have h : Ring.inverse (quadCLM e x) = conjCLM e (quadratic ℝ (jordanInv ℝ (e.symm x))) := by
    simpa [quadUnit, quadCLM] using Ring.inverse_unit (quadUnit e hx)
  rw [h, conjCLM_apply, quadratic_jordanInv_apply_self]

/-- At an invertible `z`, Jordan inversion transferred along `e : J ≃ₗ[ℝ] E` has Fréchet
derivative `-e ∘ P(z)⁻¹ ∘ e⁻¹` in every finite-dimensional normed space `E`. -/
theorem hasFDerivAt_jordanInv (e : J ≃ₗ[ℝ] E) {z : J} (hz : (0 : ℝ) ∉ spectralEigenvalues ℝ z) :
    HasFDerivAt (fun x : E ↦ e (jordanInv ℝ (e.symm x)))
      (-LinearMap.toContinuousLinearMap (e.conj (quadratic ℝ (jordanInv ℝ z)))) (e z) := by
  have : Module.Finite ℝ J := Module.Finite.equiv e.symm
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hz' : (0 : ℝ) ∉ spectralEigenvalues ℝ (e.symm (e z)) := by simpa using hz
  let u := quadUnit e hz'
  -- Differentiate `x⁻¹ = P(x)⁻¹ x`, which holds near `e z`.
  have hinv := (hasFDerivAt_ringInverse u).comp (e z) (hasFDerivAt_quadCLM e (e z))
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
      (fun x ↦ Ring.inverse (quadCLM e x) x) := by
    filter_upwards [hopen.mem_nhds hz'] with x hx
    exact (ringInverse_quadCLM_apply e hx).symm
  refine (happly.congr_of_eventuallyEq heq).congr_fderiv ?_
  ext h
  have huinv : (↑u⁻¹ : E →L[ℝ] E) = conjCLM e (quadratic ℝ (jordanInv ℝ z)) := by
    simp [u, quadUnit, quadCLM]
  have hrinv : Ring.inverse (quadCLM e (e z)) = conjCLM e (quadratic ℝ (jordanInv ℝ z)) :=
    (Ring.inverse_unit u).trans huinv
  have hlhs :
      ((Ring.inverse ∘ quadCLM e) (e z) ∘SL ContinuousLinearMap.id ℝ E +
        ((-((ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)) ↑u⁻¹) ↑u⁻¹) ∘SL
          quadDeriv e (e z)).flip (id (e z))) h =
      conjCLM e (quadratic ℝ (jordanInv ℝ z)) h +
        -((2 : ℝ) • conjCLM e (quadratic ℝ (jordanInv ℝ z)) h) := by
    simp [ContinuousLinearMap.mul_def, hrinv, huinv, conjCLM_apply,
      quadDeriv_apply_jordanInv e hz]
  rw [hlhs, neg_apply]
  change conjCLM e (quadratic ℝ (jordanInv ℝ z)) h +
      -((2 : ℝ) • conjCLM e (quadratic ℝ (jordanInv ℝ z)) h) =
    -conjCLM e (quadratic ℝ (jordanInv ℝ z)) h
  module

end InvDeriv

/-! ## The Jordan exponential -/

section JordanExp

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J] [SMulCommClass ℝ J J] [IsCommJordan J]

/-- The Jordan exponential `spectralMap ℝ Real.exp`. -/
def jordanExp (u : J) : J := spectralMap ℝ Real.exp u

/-- Definition of the Jordan exponential in terms of the functional calculus. -/
theorem jordanExp_def (u : J) : jordanExp u = spectralMap ℝ Real.exp u := (rfl)

/-- The Jordan exponential of zero is the unit. -/
@[simp]
theorem jordanExp_zero : jordanExp (0 : J) = 1 := by simp [jordanExp_def]

/-- The Jordan exponential acts componentwise on a complete system. -/
theorem jordanExp_eq_sum_of_isCompleteSystem {ι : Type*} [Fintype ι] {p : ι → J} {a : ι → ℝ}
    (hp : IsCompleteSystem p) {u : J} (hu : u = ∑ i, a i • p i) :
    jordanExp u = ∑ i, Real.exp (a i) • p i :=
  spectralMap_eq_sum_of_isCompleteSystem hp hu Real.exp

section Finite

variable [Module.Finite ℝ J] [IsFormallyReal J]

/-- The exponential takes values in the positive cone. -/
theorem jordanExp_mem_posCone (u : J) : jordanExp u ∈ posCone ℝ J := by
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution ℝ u
  exact (mem_posCone_iff_pos_of_spectral hp (jordanExp_eq_sum_of_isCompleteSystem hp hrep)).mpr
    fun i ↦ Real.exp_pos (a i)

/-- The exponential maps onto the positive cone. -/
theorem range_jordanExp : Set.range (jordanExp (J := J)) = posCone ℝ J := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr jordanExp_mem_posCone) fun x hx ↦ ?_
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution ℝ x
  have ha := (mem_posCone_iff_pos_of_spectral hp hrep).mp hx
  refine ⟨∑ i, Real.log (a i) • p i, ?_⟩
  rw [jordanExp_eq_sum_of_isCompleteSystem hp rfl, hrep]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.exp_log (ha i)]

end Finite

section Normed

variable [IsFormallyReal J] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]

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
  refine linearMap_ext_peirceBlock hp fun i j y hy ↦ ?_
  have hLu : conjCLM e (LinearMap.mulLeft ℝ u) (e y) = ((a i + a j) * ⅟(2 : ℝ)) • e y := by
    rw [conjCLM_apply, LinearEquiv.symm_apply_apply, LinearMap.mulLeft_apply, hrep,
      sum_smul_mul_of_mem_peirceBlock hp a hy, map_smul]
  have hexp := ContinuousLinearMap.exp_apply_of_apply_eq_smul _ hLu
  rw [← Real.exp_eq_exp_ℝ] at hexp
  rw [jordanExp_eq_sum_of_isCompleteSystem hp hu2, quadratic_sum_smul_of_mem_peirceBlock hp _ hy,
    ← Real.exp_add]
  apply e.injective
  have hsymm (T : E →L[ℝ] E) : e ((conjCLM e).symm T y) = T (e y) := by
    conv_lhs => rw [← e.symm_apply_apply y]
    rw [← conjCLM_apply, (conjCLM e).apply_symm_apply]
  rw [hsymm, hexp, map_smul, invOf_eq_inv]
  congr 2
  ring

/-- `exp(e ∘ L_u ∘ e⁻¹) (e 1) = e (exp u)`. Replace `u` by `t • u` for the flow through `1`. -/
theorem exp_mulLeft_apply_one (e : J ≃ₗ[ℝ] E) (u : J) :
    NormedSpace.exp (LinearMap.toContinuousLinearMap (e.conj (LinearMap.mulLeft ℝ u))) (e 1) =
      e (jordanExp u) := by
  have : Module.Finite ℝ J := Module.Finite.equiv e.symm
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution ℝ u
  have hu2 : (2 : ℝ)⁻¹ • u = ∑ k, ((2 : ℝ)⁻¹ * a k) • p k := by
    simp_rw [hrep, Finset.smul_sum, smul_smul]
  rw [← quadratic_jordanExp_half, LinearMap.coe_toContinuousLinearMap',
    LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, quadratic_apply_one,
    jordanExp_eq_sum_of_isCompleteSystem hp hu2, hp.sum_smul_mul_sum_smul,
    jordanExp_eq_sum_of_isCompleteSystem hp hrep]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Real.exp_add]
  congr 2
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

end Normed

end JordanExp

/-! ## The quadratic representation preserves the cones -/

section ConePreservation

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J] [SMulCommClass ℝ J J]
  [IsCommJordan J] [Module.Finite ℝ J] [IsFormallyReal J]

private theorem isPreconnected_posCone [TopologicalSpace J] [ContinuousAdd J]
    [ContinuousSMul ℝ J] : IsPreconnected (posCone ℝ J) := by
  suffices h : StarConvex ℝ (1 : J) (posCone ℝ J) from
    (h.isPathConnected (one_mem_posCone ℝ J)).isConnected.isPreconnected
  intro y hy a b ha hb hab
  obtain ⟨n, p, c, hp, -, hrep⟩ := spectralResolution ℝ y
  have hc := (mem_posCone_iff_pos_of_spectral hp hrep).mp hy
  have hsum : a • (1 : J) + b • y = ∑ i, (b * c i + a) • p i := by
    rw [← sum_smul_add_smul_one hp]
    simp [hrep, Finset.smul_sum, smul_smul, add_comm]
  refine (mem_posCone_iff_pos_of_spectral hp hsum).mpr fun i ↦ ?_
  rcases hb.eq_or_lt with rfl | hb
  · linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos hb (hc i)) ha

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
    rcases eq_or_ne (a i) 0 with h | h
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [h, zero_add]
      exact ht.ne'
    · refine nhdsWithin_le_nhds (ContinuousAt.eventually_ne (by fun_prop) ?_)
      simpa using h
  filter_upwards [hev] with t ht
  rw [mem_spectralEigenvalues_iff_of_isCompleteSystem hp (hrep ▸ sum_smul_add_smul_one hp a t)]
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
    e.symm (quadCLM e (e x + t • e 1) (e y + t • e 1))
  have hf : Continuous f :=
    e.symm.toLinearMap.continuous_of_finiteDimensional.comp
      (((continuous_quadCLM e).comp (by fun_prop)).clm_apply (by fun_prop))
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ squareCone J := by
    filter_upwards [eventually_zero_notMem_spectralEigenvalues x, self_mem_nhdsWithin] with t hx ht
    have hfx : f t = quadratic ℝ (x + t • (1 : J)) (y + t • (1 : J)) := by
      simp [f, quadCLM_apply]
    rw [hfx]
    exact mem_squareCone_of_mem_posCone
      (quadratic_mem_posCone_of_invertible hx (add_smul_one_mem_posCone hy ht))
  have hlim := isClosed_squareCone.mem_of_tendsto
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hmem
  simpa [f, quadCLM_apply] using hlim

end ConePreservation

end TauCeti.Jordan
