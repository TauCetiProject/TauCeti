/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.PowerSeries.Holonomic.Integral
public import TauCeti.NumberTheory.ModularForms.ModularLambda.Kummer
public import TauCeti.NumberTheory.ModularForms.UnboundedDenominators.BoundedDenominatorSpan
import TauCeti.Algebra.Polynomial.Bivariate.Evaluation
import TauCeti.Analysis.Complex.PowerSeries.Holonomic.Algebraic
import TauCeti.NumberTheory.ModularForms.WeakForm.IntegralOverJ
import TauCeti.NumberTheory.ModularForms.WeakForm.SplittingOverJ
import TauCeti.RingTheory.LaurentSeries.Substitution.Coordinate

/-!
# The bounded-denominator span lies in a span of integral holonomic series

For `N ≥ 1` put `t = exp (2 π i τ / (2 N))`. The bounded-denominator span `R₂N`
(`TauCeti.ModularForm.boundedDenominatorSpan`) is spanned over the field `ℚ(λ)` by the expansions
in `t` of the modular functions, on finite-index subgroups whose cusp widths divide `2 N`, that
have rational coefficients with bounded denominators. The Kummer coordinate `x_N (t) = t + ⋯` is the
`N`-th root of `λ / 16`. This file proves that in the variable `u = x_N (t)` these functions satisfy
linear differential equations whose solutions are meromorphic on `U_N = {u | 16 u ^ N ≠ 1}`.

More precisely, let `H (U_N, x_N, ℤ)` be the ring `TauCeti.integralHolonomicSeries` of the series
`F (u)` over `ℚ` that are holonomic on `U_N` and for which `F (x_N (t))` has integer coefficients.
Every generator of `R₂N` lies in it after multiplication by a nonzero integer, which clears the
denominators, and by a power of `u ^ N = λ / 16`, which clears the pole at the cusp. Both factors
lie in `ℚ(λ)`, so `R₂N` is contained in the span of `H (U_N, x_N, ℤ)` over `ℚ(λ)`. Bounds for the
dimension of such a span therefore apply to `R₂N`.

## The proof

A weak form `g` of weight `0` is a root of a polynomial `P (j, Y)`, the product of `Y - h` over the
translates `h` of `g` under `SL₂(ℤ)`. In the coordinate `u`, `λ = 16 u ^ N` and
`j = 256 (1 - λ + λ²)³ / (λ² (1 - λ)²)`. By `PowerSeries.IsHolonomicOn.of_splits` it is enough that
`P (j, Y)` splits over the meromorphic germs at every point `α` of `U_N`.

* If `α ≠ 0`, then `λ ≠ 0, 1` at `α`, so `j` is there a cube times a unit and `j - 1728` is a
  square. Its ramification is therefore divisible by that of `j` on the upper half-plane, and the
  splitting is transported from there (`TauCeti.ModularForm.splits_map_aeval_mk_of_dvd`).
* If `α = 0`, then the substitution `u = x_N (t)` reduces the splitting to one over the Laurent
  series in `t`. It holds because the cusp widths divide `2 N`, so that all the translates of `g`
  are meromorphic at `i∞` in the variable `t`.

The subgroup of `g` need not be contained in `Γ(2)`: the translates are taken under `SL₂(ℤ)`, and
their polynomial has coefficients in `ℂ[j]`.

## Main results

* `TauCeti.IsWeakForm.isHolonomicOn_of_coe_subst_eq`: weak forms of weight `0` are holonomic on
  `U_N` in the Kummer coordinate.
* `TauCeti.ModularForm.IsBoundedDenominatorGenerator.exists_mem_integralHolonomicSeries`: the
  statement for a generator of `R₂N`.
* `TauCeti.ModularForm.boundedDenominatorSpan_le_span_integralHolonomicSeries`: `R₂N` is contained
  in the span of the integral holonomic series.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), 627–702, Definition 2.0.4, pp. 635–636, and the proof of
  Proposition 3.0.1, pp. 650–651. There the span is taken over `ℚ(u)`; the proof gives the span over
  the smaller field `ℚ(λ) = ℚ(u ^ N)`.
-/

public section

open Filter Polynomial Topology UpperHalfPlane
open scoped LaurentSeries MatrixGroups Polynomial.Bivariate

namespace TauCeti.ModularForm

/-! ### The modular invariant in the Kummer coordinate -/

/-- The numerator `256 (1 - λ + λ²)³`, `λ = 16 u ^ N`, of `j` in the Kummer coordinate `u`. -/
private noncomputable def jNum (N : ℕ) : ℂ[X] :=
  C 256 * (1 - C 16 * X ^ N + (C 16 * X ^ N) ^ 2) ^ 3

/-- The denominator `λ² (1 - λ)²`, `λ = 16 u ^ N`, of `j` in the Kummer coordinate `u`. -/
private noncomputable def jDen (N : ℕ) : ℂ[X] :=
  (C 16 * X ^ N) ^ 2 * (1 - C 16 * X ^ N) ^ 2

private theorem eval_jDen_ne_zero {N : ℕ} {α : ℂ} (h₀ : α ≠ 0) (h₁ : 16 * α ^ N ≠ 1) :
    (jDen N).eval α ≠ 0 := by
  simp [jDen, h₀, sub_eq_zero, h₁.symm]

/-- Clearing the denominators of the polynomial `P (A / B, Y)`. -/
private theorem exists_map_eq_C_mul_map_aeval (P : ℂ[X][Y]) (A B : ℂ[X]) :
    ∃ (b : ℂ[X]) (Q : ℂ[X][Y]), b ≠ 0 ∧ ∀ {F : Type} [Field F] [Algebra ℂ F] (φ : ℂ[X] →ₐ[ℂ] F),
      Function.Injective φ →
        Q.map (φ : ℂ[X] →+* F) = C (φ b) * P.map (aeval (φ A / φ B)).toRingHom := by
  let J : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) A / algebraMap ℂ[X] (RatFunc ℂ) B
  obtain ⟨b, hb, hQ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X])
    (P.map (aeval J).toRingHom)
  refine ⟨b, IsLocalization.integerNormalization (nonZeroDivisors ℂ[X])
    (P.map (aeval J).toRingHom), nonZeroDivisors.ne_zero hb, fun {F} _ _ φ hφ ↦ ?_⟩
  let ψ : RatFunc ℂ →ₐ[ℂ] F := IsFractionRing.liftAlgHom (g := φ) hφ
  have hψ (p : ℂ[X]) : ψ (algebraMap ℂ[X] (RatFunc ℂ) p) = φ p :=
    IsFractionRing.lift_algebraMap hφ p
  have hcomp : (φ : ℂ[X] →+* F) = (ψ : RatFunc ℂ →+* F).comp (algebraMap ℂ[X] (RatFunc ℂ)) :=
    RingHom.ext fun p ↦ (hψ p).symm
  rw [hcomp, ← Polynomial.map_map, hQ, Algebra.smul_def, Polynomial.algebraMap_apply,
    Polynomial.map_mul, map_C, map_map_aeval_algHom]
  simp [J, hψ]

variable {N : ℕ+}

/-- **The ramification of `j` in the Kummer coordinate.** Away from the branch points of the Kummer
coordinate, `j` is a cube times a unit and `j - 1728` is a square, as functions of `λ`. -/
private theorem dvd_analyticOrderAt_jNum_div_jDen {α : ℂ} (h₀ : α ≠ 0) (h₁ : 16 * α ^ (N : ℕ) ≠ 1) :
    AnalyticAt ℂ (fun u ↦ (jNum N).eval u / (jDen N).eval u) α ∧
      3 ∣ analyticOrderAt (fun u ↦ (jNum N).eval u / (jDen N).eval u) α ∧
        2 ∣ analyticOrderAt (fun u ↦ (jNum N).eval u / (jDen N).eval u - 1728) α := by
  let l : ℂ → ℂ := fun u ↦ 16 * u ^ (N : ℕ)
  have hl : AnalyticAt ℂ l α := by fun_prop
  have hl₀ : l α ≠ 0 := by simp [l, h₀]
  have hl₁ : 1 - l α ≠ 0 := sub_ne_zero.mpr h₁.symm
  let c : ℂ → ℂ := fun u ↦ 1 - l u + l u ^ 2
  let v : ℂ → ℂ := fun u ↦ 256 / (l u ^ 2 * (1 - l u) ^ 2)
  let s : ℂ → ℂ := fun u ↦ 8 * (l u + 1) * (l u - 2) * (2 * l u - 1) / (l u * (1 - l u))
  have hc : AnalyticAt ℂ c α := by fun_prop
  have hvd : l α ^ 2 * (1 - l α) ^ 2 ≠ 0 := by positivity
  have hv : AnalyticAt ℂ v α := by fun_prop (disch := assumption)
  have hs : AnalyticAt ℂ s α := by
    have : l α * (1 - l α) ≠ 0 := mul_ne_zero hl₀ hl₁
    fun_prop (disch := assumption)
  have hJ : (fun u ↦ (jNum N).eval u / (jDen N).eval u) = c ^ 3 * v := by
    ext u
    simp [jNum, jDen, c, v, l]
    ring
  have hJ' : (fun u ↦ (jNum N).eval u / (jDen N).eval u - 1728) =ᶠ[𝓝 α] s ^ 2 := by
    filter_upwards [hl.continuousAt.eventually_ne hl₀,
      (hl.continuousAt.const_sub 1).eventually_ne hl₁] with u hu₀ hu₁
    have key {x : ℂ} (hx₀ : x ≠ 0) (hx₁ : 1 - x ≠ 0) :
        256 * (1 - x + x ^ 2) ^ 3 / (x ^ 2 * (1 - x) ^ 2) - 1728 =
          (8 * (x + 1) * (x - 2) * (2 * x - 1) / (x * (1 - x))) ^ 2 := by
      field_simp
      ring
    simpa [jNum, jDen] using key hu₀ hu₁
  rw [hJ, analyticOrderAt_congr hJ', analyticOrderAt_mul (hc.pow 3) hv, analyticOrderAt_pow hc,
    analyticOrderAt_pow hs, hv.analyticOrderAt_eq_zero.mpr (by simp [v, hvd]), add_zero]
  exact ⟨(hc.pow 3).mul hv, ⟨_, nsmul_eq_mul _ _⟩, ⟨_, nsmul_eq_mul _ _⟩⟩

/-! ### The Kummer coordinate as a formal coordinate -/

/-- The Kummer coordinate `x_N(t) = t + ⋯` as a formal coordinate over `ℚ`. -/
private noncomputable def kummerFormalCoordinate (N : ℕ+) : FormalCoordinate ℚ where
  toPowerSeries := modularLambdaKummerCoordinate N
  constantCoeff_toPowerSeries := constantCoeff_modularLambdaKummerCoordinate N
  isUnit_coeff_one := by simp

/-- Substitution of the Kummer coordinate in the Laurent series over `ℂ`. -/
private noncomputable def kummerSubst (N : ℕ+) : ℂ⸨X⸩ ≃+* ℂ⸨X⸩ :=
  (LaurentSeries.substAlgEquiv ((kummerFormalCoordinate N).map (algebraMap ℚ ℂ))).toRingEquiv

private theorem kummerSubst_coe_map (F : PowerSeries ℚ) :
    kummerSubst N (PowerSeries.map (algebraMap ℚ ℂ) F : ℂ⸨X⸩) =
      (PowerSeries.map (algebraMap ℚ ℂ) (F.subst (modularLambdaKummerCoordinate N)) : ℂ⸨X⸩) := by
  rw [kummerSubst, AlgEquiv.coe_toRingEquiv, LaurentSeries.substAlgEquiv_coe,
    ← FormalCoordinate.map_substAlgEquiv, FormalCoordinate.substAlgEquiv_apply,
    kummerFormalCoordinate]

/-- `λ = 16 x_N ^ N` on expansions. -/
private theorem laurentQExpansion_modularLambda_eq :
    TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ)) (fun τ : ℍ ↦ modularLambda τ) =
      16 * (PowerSeries.map (algebraMap ℚ ℂ) (modularLambdaKummerCoordinate N) : ℂ⸨X⸩) ^
        (N : ℕ) := by
  rw [laurentQExpansion_modularLambda, LaurentSeries.expand_coe, ← PowerSeries.coe_pow, ← map_pow,
    modularLambdaKummerCoordinate_pow, PowerSeries.map_expand, ← RingHom.comp_apply,
    ← PowerSeries.map_comp]
  congr

/-- Substitution of the Kummer coordinate in polynomials. -/
private noncomputable def kummerEval (N : ℕ+) : ℂ[X] →ₐ[ℂ] ℂ⸨X⸩ :=
  { (kummerSubst N : ℂ⸨X⸩ →+* ℂ⸨X⸩).comp (algebraMap ℂ[X] ℂ⸨X⸩) with
    commutes' := fun c ↦ by
      simp [kummerSubst, LaurentSeries.algebraMap_apply, HahnSeries.C_apply] }

private theorem kummerEval_apply (p : ℂ[X]) :
    kummerEval N p = kummerSubst N (algebraMap ℂ[X] ℂ⸨X⸩ p) :=
  rfl

private theorem kummerEval_injective : Function.Injective (kummerEval N) := fun p q h ↦ by
  rw [kummerEval_apply, kummerEval_apply] at h
  exact FaithfulSMul.algebraMap_injective ℂ[X] ℂ⸨X⸩ ((kummerSubst N).injective h)

private theorem sixteen_mul_kummerEval_X_pow :
    16 * kummerEval N X ^ (N : ℕ) =
      TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ)) fun τ : ℍ ↦ modularLambda τ := by
  have h := kummerSubst_coe_map (N := N) PowerSeries.X
  rw [PowerSeries.map_X, PowerSeries.subst_X (hasSubst_modularLambdaKummerCoordinate N)] at h
  rw [laurentQExpansion_modularLambda_eq, ← h, kummerEval_apply]
  simp

private theorem kummerEval_jNum_div_jDen :
    kummerEval N (jNum N) / kummerEval N (jDen N) =
      TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ)) j := by
  rw [laurentQExpansion_j_eq_aeval_div_aeval, ← sixteen_mul_kummerEval_X_pow]
  have h₁₆ : kummerEval N (C 16) = 16 := by rw [map_ofNat C, map_ofNat]
  have h₂₅₆ : kummerEval N (C 256) = 256 := by rw [map_ofNat C, map_ofNat]
  simp [jNum, jDen, h₁₆, h₂₅₆]

/-! ### Holonomy -/

/-- If the polynomial `Q (x_N (t), Y)` has the root `F (x_N (t))`, then `Q (u, Y)` has the root
`F (u)`. -/
private theorem aeval_eq_zero_of_eval_map_kummerEval {Q : ℂ[X][Y]} {F : PowerSeries ℚ}
    (h : (Q.map (kummerEval N : ℂ[X] →+* ℂ⸨X⸩)).eval
      (PowerSeries.map (algebraMap ℚ ℂ) (F.subst (modularLambdaKummerCoordinate N)) : ℂ⸨X⸩) = 0) :
    aeval (PowerSeries.map (algebraMap ℚ ℂ) F) Q = 0 := by
  refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) ((kummerSubst N).injective ?_)
  have hcomp : (kummerSubst N : ℂ⸨X⸩ →+* ℂ⸨X⸩).comp (algebraMap ℂ[X] ℂ⸨X⸩) = kummerEval N :=
    RingHom.ext fun p ↦ (kummerEval_apply p).symm
  rw [PowerSeries.coe_aeval_polynomial_powerSeries, map_zero, map_zero, aeval_def, ← h, eval_map,
    ← hcomp, ← kummerSubst_coe_map]
  exact hom_eval₂ Q _ (kummerSubst N : ℂ⸨X⸩ →+* ℂ⸨X⸩) _

/-- If `Q (x_N (t), Y)` splits over the Laurent series in `t`, then `Q (u, Y)` splits over the
meromorphic germs at `u = 0`. -/
private theorem splits_map_ofPolynomial_zero {Q : ℂ[X][Y]}
    (h : (Q.map (kummerEval N : ℂ[X] →+* ℂ⸨X⸩)).Splits) :
    (Q.map (meromorphicGerms.ofPolynomial ℂ (0 : ℂ))).Splits := by
  refine meromorphicGerms.splits_of_splits_map_laurentSeries ?_
  have hcomp : (meromorphicGerms.laurentSeries (𝕜 := ℂ) 0).toRingHom.comp
      (meromorphicGerms.ofPolynomial ℂ 0) =
        ((kummerSubst N).symm : ℂ⸨X⸩ →+* ℂ⸨X⸩).comp (kummerEval N : ℂ[X] →+* ℂ⸨X⸩) := by
    have hX : (meromorphicGerms.mk id (.id 0) : meromorphicGerms ℂ 0) =
        meromorphicGerms.coordinate 0 := by
      simp [meromorphicGerms.coordinate_eq_mk, Function.id_def]
    refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_ <;>
      simp [kummerEval_apply, hX, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  rw [Polynomial.map_map, hcomp, ← Polynomial.map_map]
  exact h.map _

/-- **Weak forms are holonomic in the Kummer coordinate.** Let `g` be a weak form of weight `0` on a
finite-index subgroup whose cusp widths divide `2 N`, and suppose that its expansion in
`t = exp (2 π i τ / (2 N))` is `F (x_N (t))` for a power series `F` over `ℚ`. Then `F` is holonomic
on `U_N = {u | 16 u ^ N ≠ 1}`. -/
theorem _root_.TauCeti.IsWeakForm.isHolonomicOn_of_coe_subst_eq {H : Subgroup SL(2, ℤ)}
    [H.FiniteIndex] {g : ℍ → ℂ} (hg : IsWeakForm H 0 g) (hH : H.strictLevel ∣ 2 * N)
    {F : PowerSeries ℚ}
    (hF : (PowerSeries.map (algebraMap ℚ ℂ) (F.subst (modularLambdaKummerCoordinate N)) : ℂ⸨X⸩) =
      TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ)) g) :
    F.IsHolonomicOn ℚ {u : ℂ | 16 * u ^ (N : ℕ) ≠ 1} := by
  obtain ⟨S, P, hS, hSH, hP, hPS⟩ := hg.exists_monic_map_aeval_j_eq_prod
  have hmer {K : Subgroup SL(2, ℤ)} [K.FiniteIndex] (hK : K.strictLevel ∣ 2 * N) {f : ℍ → ℂ}
      (hf : IsWeakForm K 0 f) : MeromorphicAt (cuspFunction (2 * (N : ℕ)) f) 0 :=
    hf.meromorphicAt_cuspFunction (mod_cast hf.periodic_of_strictLevel_dvd hK)
  obtain ⟨b, Q, hb, hQ⟩ := exists_map_eq_C_mul_map_aeval P (jNum N) (jDen N)
  have hQt := hQ (kummerEval N) kummerEval_injective
  rw [kummerEval_jNum_div_jDen] at hQt
  have hQ₀ : Q ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (C_ne_zero.mpr ((map_ne_zero_iff _ kummerEval_injective).mpr hb))
      (hP.map (aeval _).toRingHom).ne_zero (hQt.symm.trans (Polynomial.map_zero _))
  refine .of_splits (L := ℂ) hQ₀ (aeval_eq_zero_of_eval_map_kummerEval (N := N) ?_) fun α hα ↦ ?_
  · rw [hQt, hF, eval_mul, eval_map]
    exact mul_eq_zero_of_right _ <| (aevalAeval_eq_eval₂ ..).symm.trans <|
      aevalAeval_laurentQExpansion_j_eq_zero (hmer (by simp) isWeakForm_j) (hmer hH hg)
        ((hS g).mpr ⟨1, SlashAction.slash_one _ _⟩) hPS
  rcases eq_or_ne α 0 with rfl | hα₀
  · refine splits_map_ofPolynomial_zero (N := N) (hQt ▸ (Splits.C _).mul ?_)
    simpa using splits_map_aeval_laurentQExpansion_j (n := 2 * N) (fun f hf ↦ by
      simpa using hmer (by rwa [Subgroup.strictLevel_normalCore]) (hSH f hf)) hPS
  · obtain ⟨hJ, hJ₀, hJ₁⟩ := dvd_analyticOrderAt_jNum_div_jDen hα₀ hα
    let φ : ℂ[X] →ₐ[ℂ] meromorphicGerms ℂ α :=
      { meromorphicGerms.ofPolynomial ℂ α with commutes' := fun c ↦ by simp }
    have hφ : φ (jNum N) / φ (jDen N) = meromorphicGerms.mk _ hJ.meromorphicAt := by
      simp only [φ, AlgHom.coe_mk, meromorphicGerms.ofPolynomial_eq_mk, coe_aeval_eq_eval]
      rw [div_eq_mul_inv, ← meromorphicGerms.mk_inv, ← meromorphicGerms.mk_mul]
      -- both sides are the germ of the pointwise quotient
      rfl
    exact (hφ ▸ hQ φ (meromorphicGerms.ofPolynomial_injective α)) ▸ (Splits.C _).mul
      (splits_map_aeval_mk_of_dvd (fun f hf ↦ (hSH f hf).mdifferentiable) hPS hJ (fun _ ↦ hJ₀)
        fun _ ↦ hJ₁)

/-- **Generators of `R₂N` are integral holonomic series in the Kummer coordinate.** For a generator
`f` of the bounded-denominator span there are an integer `D ≠ 0` and `m` such that
`D x_N ^ (N m) f`, read as a power series in `u = x_N (t)`, lies in the ring `H (U_N, x_N, ℤ)` of
integral holonomic series on `U_N = {u | 16 u ^ N ≠ 1}`. The factor `x_N ^ (N m)` is the `m`-th
power of `p (u) = u ^ N = λ / 16`. -/
theorem IsBoundedDenominatorGenerator.exists_mem_integralHolonomicSeries {f : ℍ → ℂ}
    (hf : IsBoundedDenominatorGenerator N f) :
    ∃ (D : ℤ) (m : ℕ), D ≠ 0 ∧ ∃ F ∈ integralHolonomicSeries {u : ℂ | 16 * u ^ (N : ℕ) ≠ 1}
      (hasSubst_modularLambdaKummerCoordinate N),
        (PowerSeries.map (algebraMap ℚ ℂ) (F.subst (modularLambdaKummerCoordinate N)) : ℂ⸨X⸩) =
          D * (PowerSeries.map (algebraMap ℚ ℂ) (modularLambdaKummerCoordinate N) : ℂ⸨X⸩) ^
            ((N : ℕ) * m) * TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ)) f := by
  obtain ⟨m, hg, hord⟩ := hf.exists_modularLambda_pow_mul
  set g : ℍ → ℂ := (fun τ : ℍ ↦ modularLambda τ) ^ m * f
  have hgf : TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ)) g =
      16 ^ m * (PowerSeries.map (algebraMap ℚ ℂ) (modularLambdaKummerCoordinate N) : ℂ⸨X⸩) ^
        ((N : ℕ) * m) * TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℝ)) f := by
    have := hf.laurentQExpansion_aeval_modularLambda_mul (X ^ m)
    rw [map_pow, map_pow, aeval_X, aeval_X, laurentQExpansion_modularLambda_eq, mul_pow,
      ← pow_mul] at this
    exact this
  obtain ⟨H, hHfin, hH, hHN, hgH, hbd⟩ := isBoundedDenominatorGenerator_iff.mp hg
  obtain ⟨d, hd, hint⟩ := HahnSeries.hasBoundedDenominators_iff.mp hbd
  choose a ha using hint
  -- the integral series `d g`, as a series in the Kummer coordinate
  let G : PowerSeries ℚ := PowerSeries.mk fun n ↦ (a n : ℚ)
  let F : PowerSeries ℚ := (kummerFormalCoordinate N).substAlgEquiv.symm G
  have hF : F.subst (modularLambdaKummerCoordinate N) = G :=
    ((kummerFormalCoordinate N).substAlgEquiv_apply F).symm.trans (AlgEquiv.apply_symm_apply _ G)
  have hG : (PowerSeries.map (algebraMap ℚ ℂ) G : ℂ⸨X⸩) =
      d * TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ)) g := by
    rw [← zsmul_eq_mul]
    ext n
    rw [HahnSeries.coeff_smul, ← ha n, PowerSeries.coeff_coe]
    split_ifs with hn
    · have h0 := ha n
      rw [HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (mod_cast hn) hord),
        smul_zero] at h0
      exact h0.symm
    · simp [G, abs_of_nonneg (not_lt.mp hn)]
  refine ⟨d * 16 ^ m, m, mul_ne_zero (nonZeroDivisors.ne_zero hd) (by positivity), F,
    mem_integralHolonomicSeries_of_isHolonomicOn ?_ ?_, ?_⟩
  · rw [Subgroup.geometricLevel_eq_strictLevel_of_neg_one_mem hH] at hHN
    have hdg : TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ)) ((fun _ ↦ (d : ℂ)) * g) =
        d * TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ)) g := by
      rw [TauCeti.UpperHalfPlane.laurentQExpansion_mul
        (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const _) hg.meromorphicAt_cuspFunction,
        TauCeti.UpperHalfPlane.laurentQExpansion_const, map_intCast]
    refine IsWeakForm.isHolonomicOn_of_coe_subst_eq (g := (fun _ ↦ (d : ℂ)) * g)
      (by simpa using (isWeakForm_const (Γ := H) (d : ℂ)).mul hgH) hHN ?_
    rw [hF, hG, hdg]
  · rw [hF, integralSeries_int_iff]
    exact fun n ↦ ⟨a n, by simp [G]⟩
  · rw [hF, hG, hgf]
    push_cast
    ring

/-- **The bounded-denominator span lies in the span of integral holonomic series.** Over the field
`ℚ(λ) = ℚ (p)`, `p (u) = u ^ N`, the space `R₂N` is contained in the span of the ring
`H (U_N, x_N, ℤ)`, `U_N = {u | 16 u ^ N ≠ 1}`, whose elements are read in `t` through
`u = x_N (t)`. -/
theorem boundedDenominatorSpan_le_span_integralHolonomicSeries (N : ℕ+) :
    boundedDenominatorSpan N ≤ Submodule.span (lambdaField N)
      ((fun F : PowerSeries ℚ ↦ (PowerSeries.map (algebraMap ℚ ℂ)
          (F.subst (modularLambdaKummerCoordinate N)) : ℂ⸨X⸩)) ''
        integralHolonomicSeries {u : ℂ | 16 * u ^ (N : ℕ) ≠ 1}
          (hasSubst_modularLambdaKummerCoordinate N)) := by
  refine boundedDenominatorSpan_le_iff.mpr fun f hf ↦ ?_
  obtain ⟨D, m, hD, F, hF, hFf⟩ := hf.exists_mem_integralHolonomicSeries
  let χ : ℂ⸨X⸩ := (PowerSeries.map (algebraMap ℚ ℂ) (modularLambdaKummerCoordinate N) : ℂ⸨X⸩)
  have : CharZero ℂ⸨X⸩ :=
    charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  have hχ : χ ^ (N : ℕ) ∈ lambdaField N := by
    have h := laurentQExpansion_modularLambda_mem_lambdaField N
    rw [laurentQExpansion_modularLambda_eq] at h
    simpa only [inv_mul_cancel_left₀ (OfNat.ofNat_ne_zero 16 : (16 : ℂ⸨X⸩) ≠ 0)] using
      mul_mem (inv_mem (ofNat_mem (lambdaField N) 16)) h
  have hχ₀ : χ ≠ 0 := by
    have h : modularLambdaKummerCoordinate N ≠ 0 := fun h ↦ by
      simpa [h] using coeff_one_modularLambdaKummerCoordinate N
    exact (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr
      ((map_ne_zero_iff _ (PowerSeries.map_injective _ (algebraMap ℚ ℂ).injective)).mpr h)
  let c : lambdaField N := ⟨D * χ ^ ((N : ℕ) * m),
    mul_mem (intCast_mem _ D) (pow_mul χ N m ▸ pow_mem hχ m)⟩
  have hc : c ≠ 0 := fun h ↦ mul_ne_zero (Int.cast_ne_zero.mpr hD) (pow_ne_zero _ hχ₀)
    (congrArg Subtype.val h)
  rw [← inv_smul_smul₀ hc (TauCeti.UpperHalfPlane.laurentQExpansion (2 * (N : ℕ)) f)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F, hF, hFf⟩)

end TauCeti.ModularForm
