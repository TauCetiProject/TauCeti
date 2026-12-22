/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.ExponentialPartition
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.KDecomposition
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.KMethod
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.PowerFunctional
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Swap

/-!
# The second mean and the `K`-method norm for all exponents

Let `(X₀, X₁)` be a compatible couple of Banach spaces, `0 < θ < 1`, `1 ≤ p₀, p₁ ≤ ∞` and
`1 / p = (1 - θ) / p₀ + θ / p₁`. The Lions–Peetre second mean `M(x)` with representation
exponents `p₀`, `p₁` and the `K`-method norm `K(x) = ‖x‖_{θ,p}` satisfy

`M(x) ≤ 12 K(x)` and `K(x) ≤ 4 max(1 / θ, 1 / (1 - θ)) M(x)`

for every `x` in the sum space (`TauCeti.CompatibleCouple.secondMean_le_twelve_mul_kMethodENorm`,
`TauCeti.CompatibleCouple.kMethodENorm_le_four_mul_max_inv_mul_secondMean`; Hytönen, van Neerven,
Veraar and Weis, Theorem C.3.14). Hence the domain of the second mean is the real interpolation
space `(X₀, X₁)_{θ,p}` (`TauCeti.CompatibleCouple.secondMeanDomain_eq_kMethod`), and the identity of
the sum space is a continuous linear isomorphism between the second mean space and `(X₀, X₁)_{θ,p}`
(`TauCeti.CompatibleCouple.MeanSpace.equivKMethodSpace`).

The cases were proved separately. For finite exponents, `M ≤ 12 K` is
`TauCeti.CompatibleCouple.secondMean_le_twelve_mul_kMethodENorm_of_ne_top`, and
`K ≤ 4 max(1 / θ, 1 / (1 - θ)) M` is `TauCeti.CompatibleCouple.kMethodENorm_le_secondMean_of_le`
when `p₀ ≤ p₁`. For `p₁ = ∞` the sharper bounds `M ≤ 4 e K`
(`TauCeti.CompatibleCouple.secondMean_top_le_four_mul_exp_one_mul_kMethodENorm`) and
`K ≤ 2 max(1 / θ, 1 / (1 - θ)) M` (`TauCeti.CompatibleCouple.kMethodENorm_le_secondMean_top`)
hold. The remaining cases, `p₀ = ∞` with finite `p₁` and `p₁ < p₀`, follow by exchanging the
endpoints: this replaces `θ` by `1 - θ` and exchanges the exponents, and it preserves both the
second mean (`TauCeti.CompatibleCouple.secondMean_swap`) and the `K`-method norm
(`TauCeti.CompatibleCouple.kMethodENorm_swap`), while the two constants are unchanged.

For `p₀ = p₁` the equivalence has the sharper bounds `1 / θ + 1 / (1 - θ)`
(`TauCeti.CompatibleCouple.MeanSpace.norm_equivKMethodSpace_le_inv_add_inv`) and `1 + e`
(`TauCeti.CompatibleCouple.MeanSpace.norm_equivKMethodSpace_symm_le_one_add_exp_one`).

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Appendix C.3 (Theorem C.3.14).
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple 𝕜 X₀ X₁ V} {θ : ℝ} {p₀ p₁ p : ℝ≥0∞}

/-- Exchanging the endpoints replaces `θ` by `1 - θ` and exchanges the two exponents in the
relation `1 / p = (1 - θ) / p₀ + θ / p₁`. -/
private theorem inv_eq_swap (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    p⁻¹ = ENNReal.ofReal (1 - (1 - θ)) * p₁⁻¹ + ENNReal.ofReal (1 - θ) * p₀⁻¹ := by
  rw [sub_sub_cancel, add_comm, hp]

/-- **The second mean is dominated by the `K`-method norm** (Lions–Peetre; Hytönen, van Neerven,
Veraar and Weis, Theorem C.3.14). For a compatible couple with complete sum space, `0 < θ < 1`,
exponents `1 ≤ p₀, p₁ ≤ ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`, every element `x` of the sum
space satisfies `secondMean θ p₀ p₁ x ≤ 12 ‖x‖_{θ,p}`; the right side is infinite unless
`x ∈ (X₀, X₁)_{θ,p}`. -/
theorem secondMean_le_twelve_mul_kMethodENorm [CompleteSpace C.SumSpace] (hθ : θ ∈ Ioo 0 1)
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (x : C.SumSpace) :
    C.secondMean θ p₀ p₁ x ≤ 12 * C.kMethodENorm θ p x := by
  have h4e : ENNReal.ofReal (4 * Real.exp 1) ≤ 12 :=
    (ENNReal.ofReal_le_ofReal (by linarith [Real.exp_one_lt_three])).trans_eq
      (ENNReal.ofReal_ofNat 12)
  rcases eq_or_ne p₁ ∞ with rfl | hp₁_top
  · rw [ENNReal.inv_top, mul_zero, add_zero] at hp
    exact (secondMean_top_le_four_mul_exp_one_mul_kMethodENorm hθ hp₀ hp x).trans
      (by gcongr)
  rcases eq_or_ne p₀ ∞ with rfl | hp₀_top
  · -- exchange the endpoints, which makes the infinite exponent the second one
    have : CompleteSpace C.swap.SumSpace := C.sumSwap.symm.toIsometryEquiv.completeSpace
    have hp' := inv_eq_swap hp
    rw [ENNReal.inv_top, mul_zero, add_zero] at hp'
    rw [← secondMean_swap, ← kMethodENorm_swap]
    exact (secondMean_top_le_four_mul_exp_one_mul_kMethodENorm
      ⟨sub_pos.2 hθ.2, sub_lt_self 1 hθ.1⟩ hp₁ hp' _).trans (by gcongr)
  exact secondMean_le_twelve_mul_kMethodENorm_of_ne_top hθ hp₀ hp₁ hp₀_top hp₁_top hp x

variable [CompleteSpace X₀] [CompleteSpace X₁]

/-- The comparison `kMethodENorm_le_four_mul_max_inv_mul_secondMean` for ordered exponents
`p₀ ≤ p₁`. -/
private theorem kMethodENorm_le_four_mul_max_inv_mul_secondMean_of_le (hθ : θ ∈ Ioo 0 1)
    (hp₀ : 1 ≤ p₀) (hle : p₀ ≤ p₁)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (x : C.SumSpace) :
    C.kMethodENorm θ p x ≤ ENNReal.ofReal (4 * max θ⁻¹ (1 - θ)⁻¹) * C.secondMean θ p₀ p₁ x := by
  rcases eq_or_ne p₁ ∞ with rfl | hp₁_top
  · rw [ENNReal.inv_top, mul_zero, add_zero] at hp
    have hp' : (p⁻¹).toReal = (1 - θ) * (p₀⁻¹).toReal := by
      rw [hp, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_pos.2 hθ.2).le]
    have hm : 0 ≤ max θ⁻¹ (1 - θ)⁻¹ := le_max_of_le_left (inv_pos.2 hθ.1).le
    exact (kMethodENorm_le_secondMean_top hθ hp₀ hp' x).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)
  exact kMethodENorm_le_secondMean_of_le hθ hp₀ hle hp₁_top hp x

/-- **The `K`-method norm is dominated by the second mean** (Lions–Peetre; Hytönen, van Neerven,
Veraar and Weis, Theorem C.3.14). For a compatible couple of Banach spaces, `0 < θ < 1`,
exponents `1 ≤ p₀, p₁ ≤ ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`, every element `x` of the sum
space satisfies `‖x‖_{θ,p} ≤ 4 max(1 / θ, 1 / (1 - θ)) secondMean θ p₀ p₁ x`. -/
theorem kMethodENorm_le_four_mul_max_inv_mul_secondMean (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀)
    (hp₁ : 1 ≤ p₁)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (x : C.SumSpace) :
    C.kMethodENorm θ p x ≤ ENNReal.ofReal (4 * max θ⁻¹ (1 - θ)⁻¹) * C.secondMean θ p₀ p₁ x := by
  rcases le_total p₀ p₁ with hle | hle
  · exact kMethodENorm_le_four_mul_max_inv_mul_secondMean_of_le hθ hp₀ hle hp x
  -- exchange the endpoints, which orders the exponents
  rw [← secondMean_swap, ← kMethodENorm_swap]
  simpa only [sub_sub_cancel, max_comm] using kMethodENorm_le_four_mul_max_inv_mul_secondMean_of_le
    ⟨sub_pos.2 hθ.2, sub_lt_self 1 hθ.1⟩ hp₁ hle (inv_eq_swap hp) (C.sumSwap x)

/-- For a compatible couple of Banach spaces, `0 < θ < 1`, exponents `1 ≤ p₀, p₁ ≤ ∞` and
`1 / p = (1 - θ) / p₀ + θ / p₁`, an element of the sum space has finite second mean exactly when
it lies in the real interpolation space `(X₀, X₁)_{θ,p}`. -/
theorem secondMean_lt_top_iff_mem_kMethod (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {x : C.SumSpace} :
    C.secondMean θ p₀ p₁ x < ∞ ↔ x ∈ C.kMethod θ p := by
  rw [mem_kMethod_iff]
  refine ⟨fun hx ↦ (kMethodENorm_le_four_mul_max_inv_mul_secondMean hθ hp₀ hp₁ hp x).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx), fun hx ↦ ?_⟩
  exact (secondMean_le_twelve_mul_kMethodENorm hθ hp₀ hp₁ hp x).trans_lt
    (ENNReal.mul_lt_top (by norm_num) hx)

variable (C) in
/-- For a compatible couple of Banach spaces, `0 < θ < 1`, exponents `1 ≤ p₀, p₁ ≤ ∞` and
`1 / p = (1 - θ) / p₀ + θ / p₁`, the domain of the second mean with representation exponents
`p₀`, `p₁` is the real interpolation space `(X₀, X₁)_{θ,p}`. -/
theorem secondMeanDomain_eq_kMethod (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    C.secondMeanDomain θ p₀ p₁ = C.kMethod θ p :=
  Submodule.ext fun _ ↦
    mem_secondMeanDomain_iff.trans (secondMean_lt_top_iff_mem_kMethod hθ hp₀ hp₁ hp)

namespace MeanSpace

variable [hp₀ : Fact (1 ≤ p₀)] [hp₁ : Fact (1 ≤ p₁)] [Fact (1 ≤ p)] [hθ : Fact (θ ∈ Ioo 0 1)]
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)

omit [Fact (1 ≤ p)] in
include hp in
/-- The bound `‖y‖_{θ,p} ≤ 4 max(1 / θ, 1 / (1 - θ)) ‖y‖` on the second mean space. -/
private theorem toReal_kMethodENorm_toSumₗ_le (y : C.MeanSpace θ p₀ p₁) :
    (C.kMethodENorm θ p (toSumₗ y)).toReal ≤ 4 * max θ⁻¹ (1 - θ)⁻¹ * ‖y‖ := by
  rw [norm_def, ← ENNReal.toReal_ofReal
    (mul_nonneg zero_le_four (le_max_of_le_left (inv_pos.2 hθ.out.1).le)), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (mem_secondMeanDomain_iff.1 (toSumₗ_mem y)).ne)
    (kMethodENorm_le_four_mul_max_inv_mul_secondMean hθ.out hp₀.out hp₁.out hp _)

include hp in
/-- The bound `secondMean θ p₀ p₁ z ≤ 12 ‖z‖_{θ,p}` on the real interpolation space. -/
private theorem toReal_secondMean_toSumₗ_le (z : C.KMethodSpace θ p) :
    (C.secondMean θ p₀ p₁ (KMethodSpace.toSumₗ z)).toReal ≤ 12 * ‖z‖ := by
  rw [KMethodSpace.norm_def, ← ENNReal.toReal_ofNat, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num)
    (mem_kMethod_iff.1 (KMethodSpace.toSumₗ_mem z)).ne)
    (secondMean_le_twelve_mul_kMethodENorm hθ.out hp₀.out hp₁.out hp _)

variable (C θ) in
/-- The second mean space `MeanSpace θ p₀ p₁` and the real interpolation space `(X₀, X₁)_{θ,p}`,
`1 / p = (1 - θ) / p₀ + θ / p₁`, are the same subspace of the sum space, with equivalent norms:
the identity of the sum space is a continuous linear isomorphism between them, of norm at most
`4 max(1 / θ, 1 / (1 - θ))` (`norm_equivKMethodSpace_le`) with inverse of norm at most
`12` (`norm_equivKMethodSpace_symm_le`). -/
def equivKMethodSpace : C.MeanSpace θ p₀ p₁ ≃L[𝕜] C.KMethodSpace θ p :=
  have hdom := secondMeanDomain_eq_kMethod C hθ.out hp₀.out hp₁.out hp
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun y := KMethodSpace.mk (toSumₗ y) (hdom ▸ toSumₗ_mem y)
      invFun z := mk (KMethodSpace.toSumₗ z) (hdom ▸ KMethodSpace.toSumₗ_mem z)
      map_add' y z := KMethodSpace.ext (by simp [KMethodSpace.toSumₗ_mk])
      map_smul' c y := KMethodSpace.ext (by simp [KMethodSpace.toSumₗ_mk])
      left_inv y := ext (by simp [KMethodSpace.toSumₗ_mk])
      right_inv z := KMethodSpace.ext (by simp [toSumₗ_mk]) }
    (4 * max θ⁻¹ (1 - θ)⁻¹) 12
    (fun y ↦ (KMethodSpace.norm_mk _ _).trans_le (toReal_kMethodENorm_toSumₗ_le hp y))
    (fun z ↦ (norm_mk _ _).trans_le (toReal_secondMean_toSumₗ_le hp z))

@[simp]
theorem toSumₗ_equivKMethodSpace (y : C.MeanSpace θ p₀ p₁) :
    KMethodSpace.toSumₗ (equivKMethodSpace C θ hp y) = toSumₗ y :=
  KMethodSpace.toSumₗ_mk (toSumₗ y) _

@[simp]
theorem toSumₗ_equivKMethodSpace_symm (z : C.KMethodSpace θ p) :
    toSumₗ ((equivKMethodSpace C θ hp).symm z) = KMethodSpace.toSumₗ z :=
  toSumₗ_mk (KMethodSpace.toSumₗ z) _

/-- The norm of `(X₀, X₁)_{θ,p}` is at most `4 max(1 / θ, 1 / (1 - θ))` times the second mean. -/
theorem norm_equivKMethodSpace_le (y : C.MeanSpace θ p₀ p₁) :
    ‖equivKMethodSpace C θ hp y‖ ≤ 4 * max θ⁻¹ (1 - θ)⁻¹ * ‖y‖ := by
  rw [KMethodSpace.norm_def, toSumₗ_equivKMethodSpace]
  exact toReal_kMethodENorm_toSumₗ_le hp y

/-- The second mean is at most `12` times the norm of `(X₀, X₁)_{θ,p}`. -/
theorem norm_equivKMethodSpace_symm_le (z : C.KMethodSpace θ p) :
    ‖(equivKMethodSpace C θ hp).symm z‖ ≤ 12 * ‖z‖ := by
  rw [norm_def, toSumₗ_equivKMethodSpace_symm]
  exact toReal_secondMean_toSumₗ_le hp z

/-- The inverse of the isomorphism between the second mean space and `(X₀, X₁)_{θ,p}` is
antilipschitz with constant `4 max(1 / θ, 1 / (1 - θ))`. -/
theorem antilipschitz_equivKMethodSpace_symm :
    AntilipschitzWith (4 * (max θ⁻¹ (1 - θ)⁻¹).toNNReal) (equivKMethodSpace C θ hp).symm := by
  have hM : 0 ≤ max θ⁻¹ (1 - θ)⁻¹ := le_max_of_le_left (inv_pos.2 hθ.out.1).le
  refine ContinuousLinearMap.antilipschitz_of_bound
    ((equivKMethodSpace C θ hp).symm : C.KMethodSpace θ p →L[𝕜] C.MeanSpace θ p₀ p₁) fun z ↦ ?_
  have h := norm_equivKMethodSpace_le hp ((equivKMethodSpace C θ hp).symm z)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  simpa [Real.coe_toNNReal _ hM] using h

omit [hp₀ : Fact (1 ≤ p₀)] [hp₁ : Fact (1 ≤ p₁)] in
/-- On the diagonal `p₀ = p₁ = p`, the norm of `(X₀, X₁)_{θ,p}` is at most `1 / θ + 1 / (1 - θ)`
times the second mean. -/
theorem norm_equivKMethodSpace_le_inv_add_inv
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p⁻¹ + ENNReal.ofReal θ * p⁻¹) (y : C.MeanSpace θ p p) :
    ‖equivKMethodSpace C θ hp y‖ ≤ (θ⁻¹ + (1 - θ)⁻¹) * ‖y‖ := by
  have hc : 0 ≤ θ⁻¹ + (1 - θ)⁻¹ :=
    add_nonneg (inv_nonneg.2 hθ.out.1.le) (inv_nonneg.2 (sub_pos.2 hθ.out.2).le)
  rw [KMethodSpace.norm_def, toSumₗ_equivKMethodSpace, norm_def,
    ← ENNReal.toReal_ofReal hc, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (mem_secondMeanDomain_iff.1 (toSumₗ_mem y)).ne)
    (kMethodENorm_le_secondMean hθ.out Fact.out _)

omit [hp₀ : Fact (1 ≤ p₀)] [hp₁ : Fact (1 ≤ p₁)] in
/-- On the diagonal `p₀ = p₁ = p`, the second mean is at most `1 + e` times the norm of
`(X₀, X₁)_{θ,p}`. -/
theorem norm_equivKMethodSpace_symm_le_one_add_exp_one
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p⁻¹ + ENNReal.ofReal θ * p⁻¹) (z : C.KMethodSpace θ p) :
    ‖(equivKMethodSpace C θ hp).symm z‖ ≤ (1 + Real.exp 1) * ‖z‖ := by
  rw [norm_def, toSumₗ_equivKMethodSpace_symm, KMethodSpace.norm_def,
    ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 + Real.exp 1), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mem_kMethod_iff.1 (KMethodSpace.toSumₗ_mem z)).ne)
    (secondMean_le_one_add_exp_one_mul_kMethodENorm hθ.out Fact.out _)

end MeanSpace

end TauCeti.CompatibleCouple
