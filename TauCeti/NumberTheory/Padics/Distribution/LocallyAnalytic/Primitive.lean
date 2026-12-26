/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.LocallyAnalytic.Polynomial
import TauCeti.Algebra.Regular.NatCast
import TauCeti.Algebra.Ring.Divisibility
import TauCeti.Order.Filter.Cofinite.Basic

/-!
# Primitives of locally analytic functions

A function analytic on the discs `a + pʰℤ_p` need not have a primitive analytic on the same discs:
the primitive of `∑ₙ c(a, n) wⁿ` in the disc coordinate `w = (x - a) / pʰ` is
`∑ₙ c(a, n) wⁿ⁺¹ / (n + 1)`, whose coefficients need not tend to zero, as `‖1 / (n + 1)‖` is
unbounded. It does have one on the smaller discs of level `h + 1`. Re-expanded about the natural
centre `b` of such a disc, `∑ₙ c(a, n) wⁿ = ∑ⱼ u(a', j) (w - b)ʲ`, and in the coordinate
`v = (w - b) / p` of level `h + 1` its coefficients are `pʲ u(a', j)`. Since `n + 1` divides `pⁿ`
in `ℤ_p` (`TauCeti.natCast_add_one_dvd_pow`), the primitive in `v`, normalised to vanish at the
centre `b`,

`∑ⱼ (pʲ / (j + 1)) u(a', j) vʲ⁺¹`,

has coefficients in `ℤ_p` times `u(a', j)`, which tend to zero. Up to the factor `pʰ⁺¹` relating
`d/dv` and `d/dx`, this is `TauCeti.AnalyticStage.primitive S : LA_h(E) →L[S] LA_{h+1}(E)`, a
primitive with a radius loss of one level: its derivative in the disc coordinate is
`pʰ⁺¹` times the re-expansion of `c` (`TauCeti.AnalyticStage.discDerivative_primitive`), and its
norm is at most `‖p‖ʰ⁺¹ ‖c‖`. It is defined for every complete ultrametric `ℤ_p`-module `E` with
contractive action, without inverting `p`.

When `p` is invertible in a field `𝕜` acting on `E`, the derivative `d/dx` of
`TauCeti.NumberTheory.Padics.Distribution.LocallyAnalytic.Derivative` is defined, and the stage
primitives show that it is surjective on the locally analytic functions `LA(ℤ_p, E)`
(`TauCeti.LocallyAnalytic.derivative_surjective`). Its kernel is the locally polynomial functions
of degree `0` (`TauCeti.LocallyAnalytic.ker_derivative`), that is, the locally analytic functions
that are locally constant (`TauCeti.LocallyAnalytic.derivative_eq_zero_iff_isLocallyConstant`).
Thus a primitive of a locally analytic function is unique up to a locally constant function, and
the stage primitives, normalised to vanish at the centres of the discs of level `h + 1`, depend on
the level at which the function is represented.

## Main definitions

* `TauCeti.AnalyticStage.primitive S`: the primitive `LA_h(E) → LA_{h+1}(E)` vanishing at the
  centres of the discs of level `h + 1`.

## Main results

* `TauCeti.AnalyticStage.derivative_primitive`: the stage primitive is a primitive of the
  re-expansion of `c`.
* `TauCeti.AnalyticStage.norm_primitive_le`: it has norm at most `‖p‖ʰ⁺¹ ‖c‖`.
* `TauCeti.LocallyAnalytic.derivative_surjective`: every locally analytic function has a locally
  analytic primitive.
* `TauCeti.LocallyAnalytic.ker_derivative` and
  `TauCeti.LocallyAnalytic.derivative_eq_zero_iff_isLocallyConstant`: the kernel of `d/dx` is the
  locally constant functions.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §I.5, Proposition I.5.16.
* J. Kohlhaase, *The cohomology of locally analytic representations*, J. reine angew. Math. 651
  (2011), §4, Corollary 4.3.
-/

public section

open Filter Topology
open scoped ZeroAtInfty

namespace TauCeti

variable {p : ℕ} [hp : Fact p.Prime]

namespace AnalyticStage

variable {h : ℕ} {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

/-! ### Re-expansion about the centres of the smaller discs -/

/-- `j + 1` divides `pʲ` in `ℤ_p`. -/
private theorem natCast_add_one_dvd_p_pow (p : ℕ) [Fact p.Prime] (j : ℕ) :
    ((j + 1 : ℕ) : ℤ_[p]) ∣ (p : ℤ_[p]) ^ j := by
  push_cast
  exact TauCeti.natCast_add_one_dvd_pow Fact.out
    (dvd_pow_self _ (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt))
    (fun _ ↦ PadicInt.isUnit_natCast_of_coprime) j

/-- An element `pʲ / (j + 1)` of `ℤ_p`. -/
private noncomputable def primitiveScalar (p : ℕ) [Fact p.Prime] (j : ℕ) : ℤ_[p] :=
  (natCast_add_one_dvd_p_pow p j).choose

private theorem pow_eq_natCast_mul_primitiveScalar (j : ℕ) :
    (p : ℤ_[p]) ^ j = ((j + 1 : ℕ) : ℤ_[p]) * primitiveScalar p j :=
  (natCast_add_one_dvd_p_pow p j).choose_spec

/-- The re-expansion of the series of level `h` about the natural centre `b` of each disc of level
`h + 1`, in the coordinate `w - b`, where `w` is the disc coordinate of level `h`. -/
private noncomputable def recentre : AnalyticStage p h E →L[S] AnalyticStage p (h + 1) E :=
  reexpandMap S (fun a' ↦ (a'.val : ZMod (p ^ h))) (fun a' ↦ ((a'.val / p ^ h : ℕ) : ℤ_[p]))
    fun _ ↦ 1

/-- In the coordinate `v = (w - b) / p` of level `h + 1`, the coefficient of degree `j` gains the
factor `pʲ`. -/
private theorem transition_apply_eq_pow_smul_recentre (c : AnalyticStage p h E)
    (a' : ZMod (p ^ (h + 1))) (j : ℕ) :
    transition S c (a', j) = (p : ℤ_[p]) ^ j • recentre S c (a', j) := by
  rw [transition_apply, recentre, reexpandMap_apply, reexpand_def, reexpand_def,
    ← (summable_smul_apply c _ _).tsum_const_smul]
  refine tsum_congr fun n ↦ ?_
  rw [smul_smul, reexpandScalar_def, reexpandScalar_def, one_pow, mul_one, mul_comm]

/-! ### The primitive -/

/-- The coefficients of the primitive in the coordinate of level `h + 1`, from the re-expanded
coefficients `d`: the coefficient of degree `j + 1` is `pʰ⁺¹ (pʲ / (j + 1)) d(a', j)`, and the
constant coefficient is `0`. -/
private noncomputable def primitiveCoeff (d : AnalyticStage p (h + 1) E) :
    ZMod (p ^ (h + 1)) × ℕ → E
  | (_, 0) => 0
  | (a, j + 1) => ((p : ℤ_[p]) ^ (h + 1) * primitiveScalar p j) • d (a, j)

omit [IsUltrametricDist E] [CompleteSpace E] in
private theorem norm_primitiveCoeff_le (d : AnalyticStage p (h + 1) E)
    (i : ZMod (p ^ (h + 1)) × ℕ) : ‖primitiveCoeff d i‖ ≤ ‖d (i.1, i.2 - 1)‖ := by
  obtain ⟨a, _ | j⟩ := i
  · simp [primitiveCoeff]
  · exact PadicInt.norm_smul_le_norm _ _

omit [IsUltrametricDist E] [CompleteSpace E] in
private theorem tendsto_primitiveCoeff (d : AnalyticStage p (h + 1) E) :
    Tendsto (primitiveCoeff d) cofinite (𝓝 0) := by
  -- Lowering the degree by one is finite-to-one.
  have hshift : Tendsto (Prod.map id (· - 1) : ZMod (p ^ (h + 1)) × ℕ → _) cofinite cofinite := by
    rw [← coprod_cofinite]
    exact tendsto_id.prodMap_coprod (tendsto_tsub_const_cofinite 1)
  exact squeeze_zero_norm (norm_primitiveCoeff_le d)
    ((tendsto_zero_iff_norm_tendsto_zero.mp d.tendsto_cofinite).comp hshift)

/-- The coefficient operator of the primitive on `LA_{h+1}(E)`. -/
private noncomputable def primitiveShift :
    AnalyticStage p (h + 1) E →L[S] AnalyticStage p (h + 1) E :=
  let L : AnalyticStage p (h + 1) E →ₗ[S] AnalyticStage p (h + 1) E :=
    { toFun d := ZeroAtInftyContinuousMap.mkOfDiscrete (primitiveCoeff d)
        (tendsto_primitiveCoeff d)
      map_add' d e := by
        ext ⟨a, _ | j⟩ <;>
          simp [primitiveCoeff, ZeroAtInftyContinuousMap.coe_mkOfDiscrete, smul_add]
      map_smul' s d := by
        ext ⟨a, _ | j⟩ <;>
          simp [primitiveCoeff, ZeroAtInftyContinuousMap.coe_mkOfDiscrete, smul_comm _ s] }
  { L with
    cont := AddMonoidHomClass.continuous_of_bound L 1 fun d ↦ by
      rw [one_mul]
      refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg d)).mpr fun i ↦ ?_
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      exact (norm_primitiveCoeff_le d i).trans (d.norm_coe_le_norm _) }

omit [CompleteSpace E] in
private theorem primitiveShift_apply (d : AnalyticStage p (h + 1) E)
    (i : ZMod (p ^ (h + 1)) × ℕ) : primitiveShift S d i = primitiveCoeff d i :=
  congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ (tendsto_primitiveCoeff d)) i

/-- **The primitive with a radius loss.** For `c ∈ LA_h(E)`, the vector of `LA_{h+1}(E)` whose
series on each disc `a' + pʰ⁺¹ℤ_p` of level `h + 1` is the primitive in `x` of the series of `c`,
normalised to vanish at the natural centre `a'.val` of the disc.

It is a primitive of `c` (`TauCeti.AnalyticStage.discDerivative_primitive`, and
`TauCeti.AnalyticStage.derivative_primitive` when `p` is invertible), and it vanishes at the
centres (`TauCeti.AnalyticStage.primitive_apply_zero`,
`TauCeti.AnalyticStage.eval_primitive_natCast_val`). -/
noncomputable def primitive : AnalyticStage p h E →L[S] AnalyticStage p (h + 1) E :=
  primitiveShift S ∘L recentre S

private theorem primitive_apply_succ (c : AnalyticStage p h E) (a' : ZMod (p ^ (h + 1)))
    (j : ℕ) :
    primitive S c (a', j + 1) =
      ((p : ℤ_[p]) ^ (h + 1) * primitiveScalar p j) • recentre S c (a', j) := by
  rw [primitive, ContinuousLinearMap.comp_apply, primitiveShift_apply, primitiveCoeff]

/-- The constant coefficients of the primitive vanish: it vanishes at the centres of the discs of
level `h + 1`. -/
@[simp]
theorem primitive_apply_zero (c : AnalyticStage p h E) (a' : ZMod (p ^ (h + 1))) :
    primitive S c (a', 0) = 0 := by
  rw [primitive, ContinuousLinearMap.comp_apply, primitiveShift_apply, primitiveCoeff]

/-- **The primitive differentiates to the re-expansion.** In the disc coordinate `v` of level
`h + 1`, the derivative of the primitive of `c` is `pʰ⁺¹` times the re-expansion of `c`, since
`d/dv = pʰ⁺¹ d/dx`. -/
@[simp]
theorem discDerivative_primitive (c : AnalyticStage p h E) :
    discDerivative S (primitive S c) = (p : ℤ_[p]) ^ (h + 1) • transition S c := by
  ext ⟨a', j⟩
  rw [discDerivative_apply, primitive_apply_succ, smul_apply,
    transition_apply_eq_pow_smul_recentre, ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_smul, smul_smul,
    mul_left_comm, ← pow_eq_natCast_mul_primitiveScalar]

/-- The primitive has norm at most `‖p‖ʰ⁺¹ ‖c‖`. -/
theorem norm_primitive_le (c : AnalyticStage p h E) :
    ‖primitive S c‖ ≤ ‖(p : ℤ_[p])‖ ^ (h + 1) * ‖c‖ := by
  refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr ?_
  rintro ⟨a', _ | j⟩
  · rw [primitive_apply_zero, norm_zero]
    positivity
  · rw [primitive_apply_succ]
    refine (norm_smul_le _ _).trans ?_
    rw [norm_mul, norm_pow]
    gcongr
    · exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
    · exact ((recentre S c).norm_coe_le_norm _).trans (norm_reexpandMap_le S _ _ _ c)

/-- The primitive vanishes at the natural centre of each disc of level `h + 1`. -/
theorem eval_primitive_natCast_val (c : AnalyticStage p h E) (a' : ZMod (p ^ (h + 1))) :
    eval S (primitive S c) (a'.val : ℤ_[p]) = 0 := by
  have hcentre : (a'.val : ℤ_[p]) = (a'.val : ℤ_[p]) + (p : ℤ_[p]) ^ (h + 1) * 0 := by simp
  rw [hcentre, eval_natCast_val_add_mul, tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]
  simp

/-- **The stage primitive is a primitive.** When `p` is invertible in a field `𝕜` acting on `E`,
the derivative `d/dx` of the primitive of `c ∈ LA_h(E)` is the re-expansion of `c` to level
`h + 1`. -/
@[simp]
theorem derivative_primitive (𝕜 : Type*) [Field 𝕜] [NeZero (p : 𝕜)] [Module 𝕜 E]
    [ContinuousConstSMul 𝕜 E] [SMulCommClass ℤ_[p] 𝕜 E] (c : AnalyticStage p h E) :
    derivative 𝕜 (primitive 𝕜 c) = transition 𝕜 c := by
  -- The powers of `p` in `ℤ_p` and in `𝕜` act in the same way.
  have hpow : (p : ℤ_[p]) ^ (h + 1) • transition 𝕜 c = (p : 𝕜) ^ (h + 1) • transition 𝕜 c := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  rw [derivative_def, discDerivative_primitive, hpow,
    inv_smul_smul₀ (pow_ne_zero _ (NeZero.ne (p : 𝕜)))]

end AnalyticStage

namespace LocallyAnalytic

open AnalyticStage

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]

variable (𝕜 : Type*) [Field 𝕜] [NeZero (p : 𝕜)] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E]
  [SMulCommClass ℤ_[p] 𝕜 E]

/-- A stage vector is the derivative of the class of its primitive. -/
theorem derivative_ofStage_primitive (h : ℕ) (c : AnalyticStage p h E) :
    derivative 𝕜 (ofStage 𝕜 (h + 1) (AnalyticStage.primitive 𝕜 c)) = ofStage 𝕜 h c := by
  rw [derivative_ofStage, derivative_primitive, ofStage_transition]

/-- **Every locally analytic function has a locally analytic primitive.** -/
theorem derivative_surjective : Function.Surjective (derivative (p := p) (E := E) 𝕜) := by
  intro f
  obtain ⟨h, c, rfl⟩ := exists_ofStage 𝕜 f
  exact ⟨_, derivative_ofStage_primitive 𝕜 h c⟩

/-- **The kernel of the derivative is the locally polynomial functions of degree `0`.** -/
theorem ker_derivative :
    LinearMap.ker (derivative (p := p) (E := E) 𝕜) = locallyPolynomial p E 𝕜 0 := by
  have hpE := PadicInt.isSMulRegular_natCast_p_of_module (p := p) 𝕜 (M := E)
  refine le_antisymm (fun f hf ↦ ?_) fun f hf ↦ ?_
  · obtain ⟨h, c, rfl⟩ := exists_ofStage 𝕜 f
    rw [LinearMap.mem_ker, derivative_ofStage, ← map_zero (ofStage 𝕜 h)] at hf
    have hc := ofStage_injective 𝕜 hpE h hf
    refine ofStage_mem_locallyPolynomial le_rfl ((mem_polynomialSubmodule 𝕜 c).mpr ?_)
    intro a n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    -- The coefficient of degree `j` of the derivative is `p⁻ʰ (j + 1) c(a, j + 1)`.
    have hj := DFunLike.congr_fun hc (a, j)
    rw [AnalyticStage.derivative_apply, zero_apply,
      smul_eq_zero_iff_right (inv_ne_zero (pow_ne_zero _ (NeZero.ne _))),
      ← Nat.cast_smul_eq_nsmul ℤ_[p]] at hj
    exact hpE.natCast_of_coprime_isUnit (fun _ ↦ PadicInt.isUnit_natCast_of_coprime)
      j.succ_ne_zero (hj.trans (smul_zero _).symm)
  · rw [LinearMap.mem_ker]
    simpa using iterate_derivative_apply_eq_zero (n := 1) (by simp) hf

/-- **The kernel of the derivative is the locally constant functions.** A locally analytic
function has derivative zero exactly when it is locally constant. -/
theorem derivative_eq_zero_iff_isLocallyConstant {f : LocallyAnalytic p 𝕜 E} :
    derivative 𝕜 f = 0 ↔ IsLocallyConstant (eval 𝕜 f) := by
  rw [← LinearMap.mem_ker, ker_derivative,
    mem_locallyPolynomial_zero_iff (PadicInt.isSMulRegular_natCast_p_of_module 𝕜)]

end LocallyAnalytic

end TauCeti
