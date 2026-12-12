/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.ConstantFundamental
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.EllipticQuotient
public import TauCeti.Analysis.SpecialFunctions.MultiplicativeTheta
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Meromorphic fundamental solutions of constant q-difference systems

For `‖q‖ < 1` in `ℂˣ`, the multiplicative theta function `Θ_q`, `q`-characters `e_c`, and
`q`-logarithm `ℓ_q` lift to `MeromorphicFunction ℂˣ`, satisfying `rescale q e_c = c * e_c` and
`rescale q ℓ_q = ℓ_q + 1`. Via `TauCeti.constantFundamental`, every `C : GL ι ℂ` yields a
meromorphic fundamental solution `qFundamentalSolution q hq C : GL ι (MeromorphicFunction ℂˣ)` of
`σ_q E_C = C E_C`, with Jordan-factor characterizations, conjugacy and block-diagonal comparisons,
and uniqueness up to `GL ι (MeromorphicFunction (ℂˣ ⧸ q^ℤ))`.

## References

* J. Sauloy, *Systèmes aux q-différences singuliers réguliers : classification, matrice de
  connexion et monodromie*, Ann. Inst. Fourier **50** (2000), §1.1.2.
* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. ÉNS **36** (2003), §1.2.
-/

public noncomputable section

open Filter Topology
open scoped Matrix

namespace TauCeti.RiemannSurface.MeromorphicFunction

private theorem eventually_mulLeft_nhdsNE (c x : ℂˣ) {p : ℂˣ → Prop}
    (hp : ∀ᶠ y in 𝓝[≠] (c * x), p y) : ∀ᶠ y in 𝓝[≠] x, p (c * y) :=
  (tendsto_nhdsWithin_iff.mpr
    ⟨(continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hy ↦ (mul_right_injective c).ne hy⟩).eventually hp

/-- Lift `Θ_q` to `MeromorphicFunction ℂˣ`. -/
def multThetaMeromorphic (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) : MeromorphicFunction ℂˣ :=
  ofMeromorphic fun z : ℂˣ ↦
    meromorphicAt_units_iff.mpr (analyticOnNhd_multTheta hq (z : ℂ) z.ne_zero).meromorphicAt

/-- Pointwise evaluation of `multThetaMeromorphic`. -/
@[simp] theorem multThetaMeromorphic_apply (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) (z : ℂˣ) :
    multThetaMeromorphic q hq z = ((multTheta (q : ℂ) (z : ℂ) : ℂ) : OnePoint ℂ) :=
  ofMeromorphic_apply_of_continuousAt _
    ((analyticOnNhd_multTheta hq (z : ℂ) z.ne_zero).continuousAt.comp
      Units.continuous_val.continuousAt)

/-- For `‖q‖ < 1`, `multThetaMeromorphic q hq ≠ 0`. -/
theorem multThetaMeromorphic_ne_zero (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) :
    multThetaMeromorphic q hq ≠ 0 :=
  fun h0 ↦ multTheta_one_ne_zero hq <| OnePoint.coe_injective <| by
    simpa only [multThetaMeromorphic_apply, Units.val_one, coe_zero] using
      congrFun (congrArg DFunLike.coe h0) (1 : ℂˣ)

private theorem eventually_multTheta_ne_zero (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) (x : ℂˣ) :
    ∀ᶠ y : ℂˣ in 𝓝[≠] x, multTheta (q : ℂ) (y : ℂ) ≠ 0 := by
  filter_upwards [(multThetaMeromorphic q hq).eventually_finitePart_ne_zero
    (multThetaMeromorphic_ne_zero q hq) x] with y hy
  rwa [finitePart_of_eq_coe (multThetaMeromorphic_apply q hq y)] at hy

/-- The `q`-character `e_c(z) = Θ_q(z) / Θ_q(c z)` as a unit of `MeromorphicFunction ℂˣ`. -/
def qCharMeromorphic (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) (c : ℂˣ) : (MeromorphicFunction ℂˣ)ˣ :=
  Units.mk0 (multThetaMeromorphic q hq / rescale c (multThetaMeromorphic q hq)) <|
    div_ne_zero (multThetaMeromorphic_ne_zero q hq) <|
      (map_ne_zero_iff (rescale c) (rescale c).injective).mpr (multThetaMeromorphic_ne_zero q hq)

/-- Underlying meromorphic function of `qCharMeromorphic q hq c`. -/
@[simp] theorem coe_qCharMeromorphic (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) (c : ℂˣ) :
    (qCharMeromorphic q hq c : MeromorphicFunction ℂˣ) =
      multThetaMeromorphic q hq / rescale c (multThetaMeromorphic q hq) :=
  Units.val_mk0 _

/-- Away from the zeros of `Θ_q(c z)`, `qCharMeromorphic q hq c` evaluates to `qChar q c z`. -/
theorem qCharMeromorphic_apply_of_ne_zero (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) (c z : ℂˣ)
    (hcz : multTheta (q : ℂ) ((c : ℂ) * (z : ℂ)) ≠ 0) :
    (qCharMeromorphic q hq c : MeromorphicFunction ℂˣ) z =
      ((qChar (q : ℂ) (c : ℂ) (z : ℂ) : ℂ) : OnePoint ℂ) := by
  rw [coe_qCharMeromorphic, div_eq_mul_inv,
    mul_apply_of_eq_coe (multThetaMeromorphic_apply q hq z)
      (inv_apply_of_eq_coe (by rw [rescale_apply, multThetaMeromorphic_apply, Units.val_mul]) hcz),
    ← div_eq_mul_inv, qChar_def]

/-- At `c = 1`, `qCharMeromorphic q hq 1 = 1`. -/
@[simp] theorem qCharMeromorphic_one (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) :
    qCharMeromorphic q hq 1 = 1 :=
  Units.ext <| by
    rw [coe_qCharMeromorphic, Units.val_one, map_one, AlgEquiv.one_apply,
      div_self (multThetaMeromorphic_ne_zero q hq)]

/-- Shift equation in `MeromorphicFunction ℂˣ`: `rescale q e_c = c * e_c`. -/
theorem rescale_qCharMeromorphic (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) (c : ℂˣ) :
    rescale q (qCharMeromorphic q hq c : MeromorphicFunction ℂˣ) =
      algebraMap ℂ (MeromorphicFunction ℂˣ) c *
        (qCharMeromorphic q hq c : MeromorphicFunction ℂˣ) := by
  refine eq_of_forall_apply_eq
    (p := fun z : ℂˣ ↦ multTheta (q : ℂ) ((c : ℂ) * (z : ℂ)) ≠ 0) (fun x ↦
      eventually_mulLeft_nhdsNE c x <| by
        simpa [Units.val_mul] using eventually_multTheta_ne_zero q hq (c * x)) fun z hcz ↦ ?_
  have hqcz : multTheta (q : ℂ) ((c : ℂ) * ((q * z : ℂˣ) : ℂ)) ≠ 0 := by
    rw [Units.val_mul, mul_left_comm,
      multTheta_mul_left q.ne_zero (mul_ne_zero c.ne_zero z.ne_zero)]
    exact mul_ne_zero (inv_ne_zero (mul_ne_zero c.ne_zero z.ne_zero)) hcz
  rw [rescale_apply, qCharMeromorphic_apply_of_ne_zero q hq c (q * z) hqcz,
    mul_apply_of_eq_coe (by rw [coe_algebraMap] :
        algebraMap ℂ (MeromorphicFunction ℂˣ) (c : ℂ) z = ((c : ℂ) : OnePoint ℂ))
      (qCharMeromorphic_apply_of_ne_zero q hq c z hcz),
    Units.val_mul, qChar_mul_left q.ne_zero c.ne_zero z.ne_zero]

/-- Lift `qLog` to `MeromorphicFunction ℂˣ`. -/
def qLogMeromorphic (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) : MeromorphicFunction ℂˣ :=
  ofMeromorphic fun z : ℂˣ ↦ meromorphicAt_units_iff.mpr (meromorphicOn_qLog hq (z : ℂ) z.ne_zero)

/-- Away from zeros of `Θ_q`, `qLogMeromorphic q hq z = qLog q z`. -/
theorem qLogMeromorphic_apply_of_ne_zero (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) {z : ℂˣ}
    (hθ : multTheta (q : ℂ) (z : ℂ) ≠ 0) :
    qLogMeromorphic q hq z = (qLog (q : ℂ) (z : ℂ) : OnePoint ℂ) :=
  ofMeromorphic_apply_of_continuousAt _
    ((analyticAt_qLog hq z.ne_zero hθ).continuousAt.comp Units.continuous_val.continuousAt)

/-- Shift equation in `MeromorphicFunction ℂˣ`: `rescale q ℓ_q = ℓ_q + 1`. -/
theorem rescale_qLogMeromorphic (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) :
    rescale q (qLogMeromorphic q hq) = qLogMeromorphic q hq + 1 :=
  eq_of_forall_apply_eq (p := fun z : ℂˣ ↦ multTheta (q : ℂ) (z : ℂ) ≠ 0)
    (eventually_multTheta_ne_zero q hq) fun z hθ ↦ by
    have hθq : multTheta (q : ℂ) ((q * z : ℂˣ) : ℂ) ≠ 0 := by
      rw [Units.val_mul, multTheta_mul_left q.ne_zero z.ne_zero]
      exact mul_ne_zero (inv_ne_zero z.ne_zero) hθ
    rw [rescale_apply, qLogMeromorphic_apply_of_ne_zero q hq hθq,
      add_apply_of_eq_coe (qLogMeromorphic_apply_of_ne_zero q hq hθ) (congrFun coe_one z),
      Units.val_mul, qLog_mul_left hq q.ne_zero z.ne_zero hθ]

section FundamentalSolution

local instance : CharZero (MeromorphicFunction ℂˣ) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (MeromorphicFunction ℂˣ)).injective

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical fundamental solution `E_C ∈ GL ι (MeromorphicFunction ℂˣ)` of `σ_q Y = C Y`. -/
def qFundamentalSolution (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) (C : GL ι ℂ) :
    GL ι (MeromorphicFunction ℂˣ) :=
  TauCeti.constantFundamental (qCharMeromorphic q hq) (qLogMeromorphic q hq) C

/-- **Difference equation for `qFundamentalSolution`**: `σ_q E_C = C E_C`. -/
theorem map_rescale_qFundamentalSolution (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) (C : GL ι ℂ) :
    Matrix.GeneralLinearGroup.map (rescale q).toRingHom (qFundamentalSolution q hq C) =
      Matrix.GeneralLinearGroup.map (algebraMap ℂ (MeromorphicFunction ℂˣ)) C *
        qFundamentalSolution q hq C := by
  simpa only [qFundamentalSolution, AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
    AlgEquiv.toRingHom_toAlgHom] using TauCeti.map_constantFundamental (rescale q).toAlgHom
      (fun c _ ↦ rescale_qCharMeromorphic q hq c) (fun _ ↦ rescale_qLogMeromorphic q hq)

/-- On a `c`-eigenvector of `C.semisimplePart`,
`TauCeti.semisimpleFundamental (qCharMeromorphic q hq) C` acts by `e_c`. -/
theorem semisimpleFundamental_qCharMeromorphic_mulVec_of_mem_eigenspace
    (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) (C : GL ι ℂ) (c : ℂˣ) {v : ι → ℂ}
    (hv : v ∈ Module.End.eigenspace
      (Matrix.GeneralLinearGroup.toLin C.semisimplePart : Module.End ℂ (ι → ℂ)) (c : ℂ)) :
    (TauCeti.semisimpleFundamental (qCharMeromorphic q hq) C :
        Matrix ι ι (MeromorphicFunction ℂˣ)) *ᵥ (algebraMap ℂ (MeromorphicFunction ℂˣ) ∘ v) =
      (qCharMeromorphic q hq c : MeromorphicFunction ℂˣ) •
        (algebraMap ℂ (MeromorphicFunction ℂˣ) ∘ v) :=
  TauCeti.semisimpleFundamental_mulVec_of_mem_eigenspace (qCharMeromorphic q hq) C c hv

/-- For a semisimple matrix `C`, `qFundamentalSolution` reduces to its semisimple part. -/
theorem qFundamentalSolution_of_isSemisimple (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) {C : GL ι ℂ}
    (hC : LinearMap.GeneralLinearGroup.IsSemisimple (Matrix.GeneralLinearGroup.toLin C)) :
    qFundamentalSolution q hq C = TauCeti.semisimpleFundamental (qCharMeromorphic q hq) C :=
  TauCeti.constantFundamental_of_isSemisimple (qCharMeromorphic q hq) (qLogMeromorphic q hq) hC

/-- For a unipotent matrix `C`, `qFundamentalSolution q hq C = exp (ℓ_q • log C)`. -/
theorem qFundamentalSolution_of_isUnipotent (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) {C : GL ι ℂ}
    (hC : LinearMap.GeneralLinearGroup.IsUnipotent (Matrix.GeneralLinearGroup.toLin C)) :
    qFundamentalSolution q hq C = TauCeti.unipotentFundamental (qLogMeromorphic q hq) C :=
  TauCeti.constantFundamental_of_isUnipotent (qCharMeromorphic_one q hq) (qLogMeromorphic q hq) hC

/-- The fundamental solution of the identity system is the identity matrix. -/
@[simp] theorem qFundamentalSolution_one (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) :
    qFundamentalSolution q hq (1 : GL ι ℂ) = 1 :=
  TauCeti.constantFundamental_one (qCharMeromorphic_one q hq) (qLogMeromorphic q hq)

/-- Conjugating a constant system conjugates its meromorphic fundamental solution. -/
theorem qFundamentalSolution_conj (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) (P C : GL ι ℂ) :
    qFundamentalSolution q hq (P * C * P⁻¹) =
      Matrix.GeneralLinearGroup.map (algebraMap ℂ (MeromorphicFunction ℂˣ)) P *
        qFundamentalSolution q hq C *
        (Matrix.GeneralLinearGroup.map (algebraMap ℂ (MeromorphicFunction ℂˣ)) P)⁻¹ :=
  TauCeti.constantFundamental_conj (qCharMeromorphic q hq) (qLogMeromorphic q hq) P C

/-- The meromorphic fundamental solution of a block diagonal system is block diagonal. -/
theorem qFundamentalSolution_fromBlocksGL [Fintype κ] [DecidableEq κ] (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
    (C : GL ι ℂ) (D : GL κ ℂ) :
    qFundamentalSolution q hq (TauCeti.fromBlocksGL (C, D)) =
      TauCeti.fromBlocksGL (qFundamentalSolution q hq C, qFundamentalSolution q hq D) :=
  TauCeti.constantFundamental_fromBlocksGL (qCharMeromorphic q hq) (qLogMeromorphic q hq) C D

/-- An invertible meromorphic matrix `Y` is a fundamental solution of `σ_q Y = C Y` if and only
if `Y = E_C U` for a unique invertible matrix `U` on `ℂˣ ⧸ q^ℤ`. -/
theorem existsUnique_eq_qFundamentalSolution_mul_comapQuotientZPowers
    (q : ℂˣ) [Fact (‖(q : ℂ)‖ < 1)] (C : GL ι ℂ) (Y : GL ι (MeromorphicFunction ℂˣ)) :
    Matrix.GeneralLinearGroup.map (rescale q).toRingHom Y =
        Matrix.GeneralLinearGroup.map (algebraMap ℂ (MeromorphicFunction ℂˣ)) C * Y ↔
      ∃! U : GL ι (MeromorphicFunction (ℂˣ ⧸ Subgroup.zpowers q)),
        Y = qFundamentalSolution q Fact.out C *
          Matrix.GeneralLinearGroup.map (comapQuotientZPowers q).toRingHom U := by
  refine ⟨fun hY ↦ ?_, fun ⟨U, hU, _⟩ ↦ ?_⟩
  · have hinv := TauCeti.map_inv_mul_eq_self_of_map_eq_mul (rescale q).toAlgHom
      (by simpa only [AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
        AlgEquiv.toRingHom_toAlgHom] using map_rescale_qFundamentalSolution q Fact.out C)
      (by simpa only [AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
        AlgEquiv.toRingHom_toAlgHom] using hY)
    simp only [AlgHom.toRingHom_eq_coe, AlgEquiv.toAlgHom_toRingHom] at hinv
    obtain ⟨U, hU⟩ := Matrix.GeneralLinearGroup.mem_range_map_iff
        (f := (comapQuotientZPowers q).toRingHom)
        (g := (qFundamentalSolution q Fact.out C)⁻¹ * Y).mpr fun i j ↦ by
      have h := congrArg (fun M : GL ι (MeromorphicFunction ℂˣ) ↦
        (M : Matrix ι ι (MeromorphicFunction ℂˣ)) i j) hinv
      rw [Matrix.GeneralLinearGroup.map_apply] at h
      simp only [RingHom.mem_range, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ← AlgHom.mem_fieldRange, fieldRange_comapQuotientZPowers,
        IntermediateField.mem_fixedField_zpowers_iff]
      exact h
    refine ⟨U, eq_mul_of_inv_mul_eq hU.symm, fun V hV ↦ ?_⟩; subst hV
    exact (Matrix.GeneralLinearGroup.map_injective (comapQuotientZPowers q).injective
      (hU.trans (inv_mul_cancel_left (qFundamentalSolution q Fact.out C) _))).symm
  · subst hU
    have hres : Matrix.GeneralLinearGroup.map (rescale q).toRingHom
        (Matrix.GeneralLinearGroup.map (comapQuotientZPowers q).toRingHom U) =
        Matrix.GeneralLinearGroup.map (comapQuotientZPowers q).toRingHom U := by
      ext i j; simp [Matrix.GeneralLinearGroup.map_apply, rescale_comapQuotientZPowers]
    rw [map_mul, map_rescale_qFundamentalSolution, hres, mul_assoc]

end FundamentalSolution

end TauCeti.RiemannSurface.MeromorphicFunction
