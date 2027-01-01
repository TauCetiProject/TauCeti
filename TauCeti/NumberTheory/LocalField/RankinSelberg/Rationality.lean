/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Haar.TorusFinite
public import TauCeti.NumberTheory.LocalField.RankinSelberg.Convergence
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.Pi.FunLeft.Aeval
import TauCeti.LinearAlgebra.Pi.Iterate
import TauCeti.MeasureTheory.Integral.Bochner.LocallyConstant
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.NumberTheory.LocalField.CoordinateBox
import TauCeti.NumberTheory.LocalField.RankinSelberg.Support
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Whittaker.Jacquet
import TauCeti.RepresentationTheory.Whittaker.LocalField
import TauCeti.RingTheory.Valuation.ValuativeRel.ResidueCard
import TauCeti.Topology.Algebra.AddChar
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Stable
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Rationality of the local Rankin–Selberg integrals

Let `F` be a nonarchimedean local field with residue field of order `q`, and `ρ` and `ρ'` finitely
generated admissible representations of `GLₙ(F)` and `GLₘ(F)`, for instance irreducible ones. This
file proves that the local Rankin–Selberg integrals `Ψ_j(s, W, W')` for `m < n`, and
`Ψ(s, W, W', Φ)` for `m = n`, of Whittaker functions of `ρ` and `ρ'` for a unitary character `ψ ≠ 1`
of `F` and for `ψ⁻¹` are rational functions of `q ^ (-s)` with a common denominator: there is a
polynomial `P` with `P(0) = 1`, depending only on `ρ`, `ρ'` and the invariant measure, such that the
product of every integral with `P(q ^ (-s))` is a Laurent polynomial in `q ^ (-s)`, on a half-plane
on which the integral converges absolutely. These rational functions are the meromorphic
continuations of the integrals. In the theorem of Jacquet, Piatetski-Shapiro and Shalika that the
integrals span a fractional ideal of `ℂ[q ^ s, q ^ (-s)]`, whose generator defines `L(s, ρ × ρ')`,
this is the boundedness of the denominators.

By the theory of Jacquet modules, a monic polynomial in `diag(π, …, π, 1, …, 1)` maps a Whittaker
function to one that vanishes far out in the corresponding direction of the torus
(`Representation.exists_monic_forall_exists_whittakerMap_aeval_minusculeDiag_eq_zero`). Products of
such functions have the same property, with a polynomial that depends only on those of the factors
(`Polynomial.exists_monic_forall_eventually_aeval_funLeft_mul_eq_zero`). So the integrals are of the
type treated in `TauCeti.NumberTheory.LocalField.Haar.TorusFinite`. For `m < n` the integral over
the auxiliary variable `x` only replaces `W` by another Whittaker function of `ρ`.

## Main results

* `TauCeti.RankinSelberg.exists_forall_equalRankIntegral_mul_eval_eq`: rationality for `m = n`.
* `TauCeti.RankinSelberg.exists_forall_unequalRankIntegral_mul_eval_eq`: rationality for `m < n`.
* `TauCeti.RankinSelberg.exists_forall_integral_whittakerMap_blockEmbedding_eq`: the integral over
  the auxiliary variable.
* `TauCeti.RankinSelberg.exists_monic_forall_eventually_aeval_whittakerMap_stabilizeGL_eq_zero`:
  Whittaker functions are finite under the torus.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 6,
  Propositions 6.2 and 6.3.
* H. Jacquet, I. I. Piatetski-Shapiro, J. A. Shalika, *Rankin–Selberg convolutions*, Amer. J. Math.
  105 (1983), 367–464, Theorem 2.7.
-/

public section

open Filter HeckeRing.GLn Matrix GeneralLinearGroup MeasureTheory Measure Polynomial Representation
  ValuativeRel
open scoped MonoidAlgebra Topology

namespace TauCeti.RankinSelberg

open UpperUnitriangularQuotient

variable {F V V' : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup V] [AddCommGroup V'] {m n : ℕ}

/-! ### Whittaker functions on `GLₘ₊₁ ⊆ GLₙ₊₁` -/

section Whittaker

/-- The orders of consecutive diagonal entries of `diag(π ^ e, I)` differ by `iwasawaGap e k`. -/
private theorem toAdd_normalizedValuation_dite_eq_iwasawaGap_add {π : Fˣ} (hπ : IsUniformizer F π)
    (e : Fin (m + 1) → ℤ) (i : Fin n) (k : Fin (m + 1)) (hk : (i : ℕ) = k) :
    (normalizedValuation F
      (if h : (i.castSucc : ℕ) < m + 1 then π ^ e ⟨i.castSucc, h⟩ else 1)).toAdd =
      iwasawaGap e k + (normalizedValuation F
        (if h : (i.succ : ℕ) < m + 1 then π ^ e ⟨i.succ, h⟩ else 1)).toAdd := by
  have hord (x : ℤ) : (normalizedValuation F (π ^ x)).toAdd = x := by
    rw [normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def π).1 hπ), toAdd_ofAdd]
  simp only [Fin.val_castSucc, Fin.val_succ, hk, k.isLt, dite_true, Fin.eta, iwasawaGap_def, hord]
  split_ifs
  · rw [hord, sub_add_cancel]
  · simp

variable {K : Type*} [CommRing K] [Module K V] {ρ : Representation K (GL (Fin (n + 1)) F) V}

/-- **Support.** On `GLₘ₊₁(F) ⊆ GLₙ₊₁(F)`, a Whittaker function for `ψ ≠ 1` vanishes at
`diag(π ^ e) κ`, for `κ ∈ GLₘ₊₁(𝒪[F])`, if `eₖ - eₖ₊₁` is small. For `k = m`, where the difference
is `eₘ`, this needs `m < n`. -/
theorem eventually_iwasawaGapFilter_atBot_whittakerMap_stabilizeGL_eq_zero [NoZeroDivisors K]
    [IsSmooth ρ] (h : m + 1 ≤ n + 1) {ψ : AddChar F Kˣ} (hψ : ψ ≠ 1) {π : Fˣ}
    (hπ : IsUniformizer F π) {k : Fin (m + 1)} (hk : (k : ℕ) < n)
    (ℓ : ρ.whittakerFunctionals ψ) (v : V) :
    ∀ᶠ g in iwasawaGapFilter π k atBot,
      (whittakerMap ℓ v).val (stabilizeGL F h g) = 0 := by
  obtain ⟨c, hc⟩ :=
    exists_add_toAdd_normalizedValuation_le_of_whittakerMap_diagonal_mul_ne_zero ρ hψ
    ((isCompact_integralGL_integer F (Fin (m + 1))).image
      (continuous_stabilizeGL h)) v
  refine eventually_iwasawaGapFilter_atBot_iff.2 ⟨c - 1, fun e he κ hκ ↦ ?_⟩
  by_contra hne
  rw [map_mul, stabilizeGL_diagonal] at hne
  have := hc ℓ _ _ ⟨κ, hκ, rfl⟩ hne ⟨k, hk⟩
  rw [toAdd_normalizedValuation_dite_eq_iwasawaGap_add hπ e ⟨k, hk⟩ k rfl] at this
  lia

/-- **Finiteness under the torus.** For a finitely generated admissible representation of `GLₙ₊₁(F)`
over a field in which the order of the residue field is not zero, and for `k ≤ m`, there is a monic
polynomial `P` with the following property. In the left translation by
`diag(π, …, π, 1, …, 1) ∈ GLₘ₊₁(F)`, with `k + 1` entries `π`, it maps the restriction to
`GLₘ₊₁(F)` of every Whittaker function to a function that vanishes at `diag(π ^ e) κ`, for
`κ ∈ GLₘ₊₁(𝒪[F])`, if `eₖ - eₖ₊₁` is large. -/
theorem exists_monic_forall_eventually_aeval_whittakerMap_stabilizeGL_eq_zero {K : Type*}
    [Field K] [Module K V] {ρ : Representation K (GL (Fin (n + 1)) F) V} [IsAdmissible ρ]
    [Module.Finite K[GL (Fin (n + 1)) F] ρ.asModule] (hK : (Nat.card 𝓀[F] : K) ≠ 0)
    (h : m + 1 ≤ n + 1) {π : Fˣ} (hπ : IsUniformizer F π) (k : Fin (m + 1)) :
    ∃ P : K[X], P.Monic ∧ ∀ {ψ : AddChar F Kˣ} (ℓ : ρ.whittakerFunctionals ψ) (v : V),
      ∀ᶠ g in iwasawaGapFilter π k atTop,
        aeval (LinearMap.funLeft K K (minusculeDiag π (m + 1) (k + 1) * ·)) P
          (fun g ↦ (whittakerMap ℓ v).val (stabilizeGL F h g)) g = 0 := by
  obtain ⟨P, hP, H⟩ := exists_monic_forall_exists_whittakerMap_aeval_minusculeDiag_eq_zero ρ
    hK π (k.castLE h)
  refine ⟨P, hP, fun {ψ} ℓ v ↦ ?_⟩
  choose c hc using fun v ↦ H v ψ
  -- The vectors `ρ κ v`, for `κ ∈ GLₘ₊₁(𝒪[F])`, are finite in number.
  obtain ⟨c₀, hc₀⟩ := ((((ρ.isLocallyConstant_orbit v).comp_continuous
    (continuous_stabilizeGL h)).comp c).finite_image_of_isCompact
      (isCompact_integralGL_integer F (Fin (m + 1)))).bddAbove
  refine eventually_iwasawaGapFilter_atTop_iff.2 ⟨c₀, fun e he κ hκ ↦ ?_⟩
  have ha : stabilizeGL F h (minusculeDiag π (m + 1) (k + 1)) =
      minusculeDiag π (n + 1) (k.castLE h + 1) := stabilizeGL_minusculeDiag π h k.isLt
  set A := ρ (stabilizeGL F h (minusculeDiag π (m + 1) (k + 1))) with hA
  have hcomm := LinearMap.congr_fun <| Module.End.aeval_comp_of_comp_eq (p := P) (g := A) (g₂ := A)
    (f := ρ (stabilizeGL F h (GeneralLinearGroup.diagonal fun i ↦ π ^ e i))) (by
      rw [hA, minusculeDiag_def, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
      exact ((((Commute.all _ _).map _).map _).map ρ).eq)
  simp only [LinearMap.comp_apply] at hcomm
  have key := aeval_funLeft_comp_apply (k := K) (A := A)
    (T := (minusculeDiag π (m + 1) (k + 1) * ·)) (u := fun g ↦ ρ (stabilizeGL F h g) v)
    (fun g ↦ by simp [hA]) (ℓ : Module.Dual K V) P
      (GeneralLinearGroup.diagonal (fun i ↦ π ^ e i) * κ)
  simp only [whittakerMap_apply_apply]
  rw [key, map_mul, map_mul, mul_apply_eq_comp, hcomm]
  have := hc (ρ (stabilizeGL F h κ) v) ℓ
    (fun i ↦ if hi : (i : ℕ) < m + 1 then π ^ e ⟨i, hi⟩ else 1) fun i hi ↦ ?_
  · rwa [whittakerMap_apply_apply, ← ha, ← hA, ← stabilizeGL_diagonal h fun i ↦ π ^ e i] at this
  · have h₀ : c (ρ (stabilizeGL F h κ) v) ≤ c₀ := hc₀ ⟨κ, hκ, rfl⟩
    rw [toAdd_normalizedValuation_dite_eq_iwasawaGap_add hπ e i k (congrArg Fin.val hi)]
    lia

end Whittaker

/-! ### The function `Φ` -/

section Test

/-- **The function `Φ(eₙ g)`.** If `Φ` is constant near `0`, for instance locally constant,
left translation by `diag(π, …, π, 1, …, 1)` does not change `g ↦ Φ(eₙ g)` at `diag(π ^ e) κ`, for
`κ ∈ GLₙ₊₁(𝒪[F])`, if `eₖ - eₖ₊₁` is large. For `k < n` it does not change the last row of `g`, and
for `k = n` both values are `Φ(0)`. -/
theorem eventually_iwasawaGapFilter_atTop_aeval_row_last_eq_zero (K : Type*) {M : Type*}
    [CommRing K] [AddCommGroup M] [Module K M] {π : Fˣ} (hπ : IsUniformizer F π)
    {Φ : (Fin (n + 1) → F) → M} (hΦ : ∀ᶠ x in 𝓝 0, Φ x = Φ 0) (k : Fin (n + 1)) :
    ∀ᶠ g in iwasawaGapFilter π k atTop,
      aeval (LinearMap.funLeft K M (minusculeDiag π (n + 1) (k + 1) * ·)) (X - 1 : K[X])
        (fun g ↦ Φ ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) F).row (Fin.last n))) g = 0 := by
  have hrow (t : Fin (n + 1) → Fˣ) (g : GL (Fin (n + 1)) F) :
      ((GeneralLinearGroup.diagonal t * g : GL (Fin (n + 1)) F) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) F).row (Fin.last n) =
          fun j ↦ (t (Fin.last n) : F) * g (Fin.last n) j := by
    ext j
    rw [row_apply, Units.val_mul, GeneralLinearGroup.coe_diagonal_apply, diagonal_mul]
  simp only [map_sub, aeval_X, map_one, LinearMap.sub_apply, Pi.sub_apply, LinearMap.funLeft_apply,
    one_apply_eq_self, sub_eq_zero, minusculeDiag_def]
  rcases Fin.eq_castSucc_or_eq_last k with ⟨k, rfl⟩ | rfl
  · refine .of_forall fun g ↦ congrArg Φ ?_
    rw [hrow, ite_eq_right (by simp)]
    ext j
    simp only [Units.val_one, one_mul, row_apply]
  · obtain ⟨d, -, hd⟩ := (hasBasis_nhds_zero_valuationBox F (Fin (n + 1))).mem_iff.1 hΦ
    refine eventually_iwasawaGapFilter_atTop_iff.2 ⟨d, fun e he κ hκ ↦ ?_⟩
    rw [iwasawaGap_last] at he
    have hmem (x : Fˣ) (hx : d ≤ (normalizedValuation F x).toAdd) :
        Φ (fun j ↦ x * κ (Fin.last n) j) = Φ 0 := hd <| mem_valuationBox.2 fun j ↦ by
      rw [map_mul]
      exact (mul_le_of_le_one_right' ((Valuation.mem_integer_iff _ _).1
        ((mem_integralGL_integer_iff.1 hκ).1 (Fin.last n) j))).trans
          ((valuation_le_uniformizer_zpow_iff x d).2 hx)
    have hord (x : ℤ) : (normalizedValuation F (π ^ x)).toAdd = x := by
      rw [normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def π).1 hπ), toAdd_ofAdd]
    rw [← mul_assoc, ← map_mul, hrow, hrow, hmem _ ?_, hmem _ (by rwa [hord])]
    rw [Pi.mul_apply, ite_eq_left (by simp), ← _root_.zpow_one_add, hord]
    lia

end Test

/-! ### Rationality -/

section Rationality

variable [Module ℂ V] [Module ℂ V']

variable {ρ : Representation ℂ (GL (Fin (n + 1)) F) V} [IsAdmissible ρ]
  [Module.Finite ℂ[GL (Fin (n + 1)) F] ρ.asModule]
  {ρ' : Representation ℂ (GL (Fin (m + 1)) F) V'} [IsAdmissible ρ']
  [Module.Finite ℂ[GL (Fin (m + 1)) F] ρ'.asModule]

variable (ρ ρ') in
/-- The products `W W'` on `GLₘ₊₁(F)` of Whittaker functions are finite under the torus, with the
same polynomials for all `W` and `W'`. -/
private theorem exists_monic_forall_eventually_aeval_mul_eq_zero (h : m + 1 ≤ n + 1) {π : Fˣ}
    (hπ : IsUniformizer F π) (k : Fin (m + 1)) :
    ∃ Q : ℂ[X], Q.Monic ∧ ∀ {ψ ψ' : AddChar F ℂˣ} (ℓ : ρ.whittakerFunctionals ψ)
      (ℓ' : ρ'.whittakerFunctionals ψ') (v : V) (v' : V'),
      ∀ᶠ g in iwasawaGapFilter π k atTop,
        aeval (LinearMap.funLeft ℂ ℂ (minusculeDiag π (m + 1) (k + 1) * ·)) Q
          ((fun g ↦ (whittakerMap ℓ v).val (stabilizeGL F h g)) * (whittakerMap ℓ' v').val) g =
            0 := by
  have hq : (Nat.card 𝓀[F] : ℂ) ≠ 0 := natCard_residueField_ne_zero F
  obtain ⟨P, hP, H⟩ :=
    exists_monic_forall_eventually_aeval_whittakerMap_stabilizeGL_eq_zero (ρ := ρ) hq h hπ k
  obtain ⟨P', hP', H'⟩ :=
    exists_monic_forall_eventually_aeval_whittakerMap_stabilizeGL_eq_zero (ρ := ρ') hq le_rfl hπ k
  obtain ⟨Q, hQ, hmul⟩ := exists_monic_forall_eventually_aeval_funLeft_mul_eq_zero hP hP'
  refine ⟨Q, hQ, fun ℓ ℓ' v v' ↦ hmul (tendsto_minusculeDiag_mul_iwasawaGapFilter π k k
    (tendsto_atTop_add_const_right _ _ tendsto_id)) (H ℓ v) ?_⟩
  simpa only [stabilizeGL_refl, MonoidHom.id_apply] using H' ℓ' v'

section EqualRank

variable {ρ' : Representation ℂ (GL (Fin (n + 1)) F) V'} [IsAdmissible ρ']
  [Module.Finite ℂ[GL (Fin (n + 1)) F] ρ'.asModule]
  [MeasurableSpace (GL (Fin (n + 1)) F)] [BorelSpace (GL (Fin (n + 1)) F)]

variable (ρ ρ') in
/-- **Rationality of the local Rankin–Selberg integrals for `m = n`, with a uniform denominator.**
Let `ρ` and `ρ'` be finitely generated admissible representations of `GLₙ₊₁(F)`, `q` the order of
the residue field and `ν` an invariant measure on `N \ GLₙ₊₁(F)`. There is a polynomial `P` with
constant term `1` such that `P(q ^ (-s)) Ψ(s, W, W', Φ)` is a Laurent polynomial in `q ^ (-s)`, on a
half-plane on which the integral converges absolutely, for every unitary character `ψ ≠ 1`, all
Whittaker functions `W` of `ρ` for `ψ` and `W'` of `ρ'` for `ψ⁻¹`, and every locally constant `Φ`
with compact support. The polynomial `P` depends only on `ρ`, `ρ'` and `ν`, and the half-plane can
be chosen independently of `Φ` and of the vectors that give `W` and `W'`. -/
theorem exists_forall_equalRankIntegral_mul_eval_eq
    (ν : Measure (UpperUnitriangularQuotient (Fin (n + 1)) F)) [IsFiniteMeasureOnCompacts ν]
    [SMulInvariantMeasure (GL (Fin (n + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (n + 1)) F) ν] :
    ∃ P : ℂ[X], P.eval 0 = 1 ∧ ∀ {ψ : AddChar F Circle}, ψ ≠ 1 →
      ∀ (ℓ : ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ))
        (ℓ' : ρ'.whittakerFunctionals (Circle.toUnits.compAddChar ψ⁻¹)),
      ∃ α : ℝ, ∀ (v : V) (v' : V') {Φ : (Fin (n + 1) → F) → ℂ}, IsLocallyConstant Φ →
        HasCompactSupport Φ →
        (∀ s : ℂ, α < s.re → Integrable (fun q : UpperUnitriangularQuotient (Fin (n + 1)) F ↦
          equalRankIntegrand (whittakerMap ℓ v).val (whittakerMap ℓ' v').val Φ s q.out) ν) ∧
        ∃ (R : ℂ[X]) (N : ℕ), ∀ s : ℂ, α < s.re →
          equalRankIntegral ν (whittakerMap ℓ v).val (whittakerMap ℓ' v').val Φ s *
            P.eval ((Nat.card 𝓀[F] : ℂ) ^ (-s)) * ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ N =
              R.eval ((Nat.card 𝓀[F] : ℂ) ^ (-s)) := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer F
  choose Q₀ hQ₀ H₀ using exists_monic_forall_eventually_aeval_mul_eq_zero ρ ρ' le_rfl hπ
  choose Q hQ hmul using fun k ↦
    exists_monic_forall_eventually_aeval_funLeft_mul_eq_zero (hQ₀ k) (monic_X_sub_C (1 : ℂ))
  obtain ⟨P, hP, H⟩ := exists_forall_integral_mul_absDet_cpow_mul_eval_eq hπ ν hQ
  refine ⟨P, hP, fun {ψ} hψ ℓ ℓ' ↦ ?_⟩
  obtain ⟨α, hα⟩ := exists_forall_integrable_equalRankIntegrand hψ ℓ ℓ' ν
  refine ⟨α, fun v v' Φ hΦ hΦc ↦ ⟨fun s hs ↦ hα v v' hΦ.continuous hΦc hs, ?_⟩⟩
  have hinv := equalRankIntegrand_coe_mul (isWhittakerFunction_whittakerMap ℓ v)
    (isWhittakerFunction_inv_whittakerMap ℓ' v') Φ 0
  simp only [equalRankIntegrand_def, Complex.cpow_zero, mul_one] at hinv
  refine (H (fun g ↦ (whittakerMap ℓ v).val g * (whittakerMap ℓ' v').val g *
    Φ ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) F).row (Fin.last n))) hinv (fun k ↦ ?_)
      fun k ↦ ?_).imp fun R ⟨N, hR⟩ ↦ ⟨N, fun s hs ↦ ?_⟩
  · rcases Fin.eq_castSucc_or_eq_last k with ⟨k, rfl⟩ | rfl
    · filter_upwards [eventually_iwasawaGapFilter_atBot_whittakerMap_stabilizeGL_eq_zero le_rfl
        (mt AddChar.circleToUnits_compAddChar_eq_one_iff.1 hψ) hπ (k := k.castSucc) k.isLt ℓ v]
        with g hg
      rw [stabilizeGL_refl, MonoidHom.id_apply] at hg
      rw [hg, zero_mul, zero_mul]
    · obtain ⟨c, hc⟩ := exists_forall_le_toAdd_normalizedValuation_of_row_mem (Fin.last n) hΦc
      refine eventually_iwasawaGapFilter_atBot_iff.2 ⟨c - 1, fun e he κ hκ ↦ ?_⟩
      by_contra hne
      have := hc _ κ hκ (subset_tsupport _ (right_ne_zero_of_mul hne))
      rw [normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def π).1 hπ),
        toAdd_ofAdd] at this
      rw [iwasawaGap_last] at he
      lia
  · have h₁ := H₀ k ℓ ℓ' v v'
    simp only [stabilizeGL_refl, MonoidHom.id_apply] at h₁
    have h₂ := eventually_iwasawaGapFilter_atTop_aeval_row_last_eq_zero ℂ hπ (hΦ.eventually_eq 0) k
    exact hmul k (tendsto_minusculeDiag_mul_iwasawaGapFilter π k k
      (tendsto_atTop_add_const_right _ _ tendsto_id)) h₁ (by simpa only [map_one] using h₂)
  · have := hR s (by simpa only [equalRankIntegrand_def] using hα v v' hΦ.continuous hΦc hs)
    simpa only [equalRankIntegral_def, equalRankIntegrand_def] using this

end EqualRank

section UnequalRank

variable (ρ) in
omit [IsAdmissible ρ] [Module.Finite ℂ[GL (Fin (n + 1)) F] ρ.asModule] in
/-- **The inner integral of `Ψ_j`.** Let `ψ ≠ 1`, `v` a vector of a smooth representation of
`GLₙ₊₁(F)` and `μ` a measure on the `j × (m + 1)` matrices that is finite on compact sets. There is
a vector `w` such that integrating `W_v([[g, 0, 0], [x, I_j, 0], [0, 0, I]])` over `x` gives
`W_w(diag(g, I))`, for every `g` and every Whittaker functional for `ψ`. So the integrals `Ψ_j` are
integrals `Ψ_0`. -/
theorem exists_forall_integral_whittakerMap_blockEmbedding_eq [IsSmooth ρ] {j : ℕ}
    (h : m + 1 + j < n + 1) {ψ : AddChar F ℂˣ} (hψ : ψ ≠ 1)
    [MeasurableSpace (Matrix (Fin j) (Fin (m + 1)) F)]
    [BorelSpace (Matrix (Fin j) (Fin (m + 1)) F)] (μ : Measure (Matrix (Fin j) (Fin (m + 1)) F))
    [IsFiniteMeasureOnCompacts μ] (v : V) :
    ∃ w : V, ∀ (ℓ : ρ.whittakerFunctionals ψ) (g : GL (Fin (m + 1)) F),
      ∫ x, (whittakerMap ℓ v).val (blockEmbedding h.le g x) ∂μ =
        (whittakerMap ℓ w).val (stabilizeGL F ((Nat.le_add_right _ j).trans h.le) g) := by
  obtain ⟨γ, hγ⟩ := exists_forall_valuation_le_of_whittakerMap_blockEmbedding_ne_zero ρ h hψ v
  have hD : IsCompact {x : Matrix (Fin j) (Fin (m + 1)) F | ∀ i a, valuation F (x i a) ≤ γ} := by
    simpa only [Set.matrix, SetLike.mem_coe, Valuation.mem_leAddSubgroup_iff] using
      (isCompact_leAddSubgroup F γ).matrix (m := Fin j) (n := Fin (m + 1))
  have hφ := (ρ.isLocallyConstant_orbit v).comp_continuous
    ((continuous_blockEmbedding h.le).comp (Continuous.prodMk_right 1))
  obtain ⟨w, hw⟩ := hφ.exists_forall_setIntegral_apply_eq hD μ
  refine ⟨w, fun ℓ g ↦ ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x (hx : x ∉ {x | _}) ↦ by
    by_contra hne
    exact hx (hγ ℓ g x hne), whittakerMap_apply_apply]
  have hL := hw (((ℓ : Module.Dual ℂ V) ∘ₗ
    ρ (stabilizeGL F ((Nat.le_add_right _ j).trans h.le) g)).restrictScalars ℝ)
  simp only [LinearMap.restrictScalars_apply, LinearMap.comp_apply] at hL
  rw [← hL]
  refine setIntegral_congr_fun hD.measurableSet fun x _ ↦ ?_
  have : blockEmbedding h.le g x =
      stabilizeGL F ((Nat.le_add_right _ j).trans h.le) g * blockEmbedding h.le 1 x := by
    rw [stabilizeGL_mul_blockEmbedding, mul_one]
  simp [whittakerMap_apply_apply, this]

variable [MeasurableSpace (GL (Fin (m + 1)) F)] [BorelSpace (GL (Fin (m + 1)) F)]

variable (ρ ρ') in
/-- **Rationality of the local Rankin–Selberg integrals for `m < n`, with a uniform denominator.**
Let `ρ` and `ρ'` be finitely generated admissible representations of `GLₙ₊₁(F)` and `GLₘ₊₁(F)`, `q`
the order of the residue field and `ν` an invariant measure on `N \ GLₘ₊₁(F)`. There is a polynomial
`P` with constant term `1` such that `P(q ^ (-s)) Ψ_j(s, W, W')` is a Laurent polynomial in
`q ^ (-s)`, on a half-plane on which the integral converges absolutely, for every `j`, every unitary
character `ψ ≠ 1`, and all Whittaker functions `W` of `ρ` for `ψ` and `W'` of `ρ'` for `ψ⁻¹`. The
polynomial `P` depends only on `ρ`, `ρ'` and `ν`, and the half-plane can be chosen independently of
`j` and of the vectors that give `W` and `W'`. -/
theorem exists_forall_unequalRankIntegral_mul_eval_eq
    (ν : Measure (UpperUnitriangularQuotient (Fin (m + 1)) F)) [IsFiniteMeasureOnCompacts ν]
    [SMulInvariantMeasure (GL (Fin (m + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (m + 1)) F) ν] :
    ∃ P : ℂ[X], P.eval 0 = 1 ∧ ∀ {ψ : AddChar F Circle}, ψ ≠ 1 →
      ∀ (ℓ : ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ))
        (ℓ' : ρ'.whittakerFunctionals (Circle.toUnits.compAddChar ψ⁻¹)),
      ∃ α : ℝ, ∀ {j : ℕ} (h : m + 1 + j < n + 1) [MeasurableSpace (Matrix (Fin j) (Fin (m + 1)) F)]
        [BorelSpace (Matrix (Fin j) (Fin (m + 1)) F)]
        (μ : Measure (Matrix (Fin j) (Fin (m + 1)) F)) [IsFiniteMeasureOnCompacts μ]
        (v : V) (v' : V'),
        (∀ s : ℂ, α < s.re → Integrable (fun p : UpperUnitriangularQuotient (Fin (m + 1)) F ×
          Matrix (Fin j) (Fin (m + 1)) F ↦ unequalRankIntegrand h (whittakerMap ℓ v).val
            (whittakerMap ℓ' v').val s p.1.out p.2) (ν.prod μ)) ∧
        ∃ (R : ℂ[X]) (N : ℕ), ∀ s : ℂ, α < s.re →
          unequalRankIntegral h ν μ (whittakerMap ℓ v).val (whittakerMap ℓ' v').val s *
            P.eval ((Nat.card 𝓀[F] : ℂ) ^ (-s)) * ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ N =
              R.eval ((Nat.card 𝓀[F] : ℂ) ^ (-s)) := by
  rcases lt_or_ge m n with hmn | hmn
  swap
  · exact ⟨1, eval_one, fun _ _ _ ↦ ⟨0, fun h ↦ absurd h (by lia)⟩⟩
  have hle : m + 1 ≤ n + 1 := by lia
  obtain ⟨π, hπ⟩ := exists_isUniformizer F
  choose Q hQ hQ' using exists_monic_forall_eventually_aeval_mul_eq_zero ρ ρ' hle hπ
  obtain ⟨P, hP, H⟩ := exists_forall_integral_mul_absDet_cpow_mul_eval_eq hπ ν hQ
  -- The exponent of `|det g|` is `s - (n - m) / 2`, so rescale the variable of the polynomials.
  let d : ℂ := (((n + 1 : ℕ) : ℂ) - (m + 1 : ℕ)) / 2
  let b : ℂ := (Nat.card 𝓀[F] : ℂ) ^ d
  have hb : b ≠ 0 := Complex.cpow_ne_zero_iff.2 (.inl (natCard_residueField_ne_zero F))
  have hbs (s : ℂ) : (Nat.card 𝓀[F] : ℂ) ^ (-(s - d)) = b * (Nat.card 𝓀[F] : ℂ) ^ (-s) := by
    rw [← Complex.cpow_add _ _ (natCard_residueField_ne_zero F)]
    congr 1
    ring
  refine ⟨P.comp (C b * X), by simp [hP], fun {ψ} hψ ℓ ℓ' ↦ ?_⟩
  obtain ⟨α, hα⟩ := exists_forall_integrable_unequalRankIntegrand hψ ℓ ℓ' ν
  refine ⟨α, fun {j} h _ _ μ _ v v' ↦ ⟨fun s hs ↦ hα h μ v v' hs, ?_⟩⟩
  have hψ' := mt AddChar.circleToUnits_compAddChar_eq_one_iff.1 hψ
  obtain ⟨w, hw⟩ := exists_forall_integral_whittakerMap_blockEmbedding_eq ρ h hψ' μ v
  have hinv (u : upperUnitriangularGroup (Fin (m + 1)) F) (g : GL (Fin (m + 1)) F) :=
    (isWhittakerFunction_whittakerMap ℓ w).mul_apply_mul
      (isWhittakerFunction_inv_whittakerMap ℓ' v') hle u (stabilizeGL F hle g) g
  simp only [← map_mul] at hinv
  have hbot (k : Fin (m + 1)) : ∀ᶠ g in iwasawaGapFilter π k atBot,
      (whittakerMap ℓ w).val (stabilizeGL F hle g) * (whittakerMap ℓ' v').val g = 0 := by
    filter_upwards [eventually_iwasawaGapFilter_atBot_whittakerMap_stabilizeGL_eq_zero hle hψ' hπ
      (k := k) (by lia) ℓ w] with g hg
    rw [hg, zero_mul]
  obtain ⟨R, N, hR⟩ := H (fun g ↦ (whittakerMap ℓ w).val (stabilizeGL F hle g) *
    (whittakerMap ℓ' v').val g) hinv hbot fun k ↦ hQ' k ℓ ℓ' w v'
  refine ⟨C (b ^ N)⁻¹ * R.comp (C b * X), N, fun s hs ↦ ?_⟩
  have hint (g : GL (Fin (m + 1)) F) : ∫ x, unequalRankIntegrand h (whittakerMap ℓ v).val
      (whittakerMap ℓ' v').val s g x ∂μ =
      (whittakerMap ℓ w).val (stabilizeGL F hle g) * (whittakerMap ℓ' v').val g *
        ((absDet g : ℝ) : ℂ) ^ (s - d) := by
    simp only [unequalRankIntegrand_def, integral_mul_const, hw, d]
  have h₁ := (hα h μ v v' hs).integral_prod_left
  simp only [hint] at h₁
  have h₂ := hR _ h₁
  rw [hbs] at h₂
  simp only [unequalRankIntegral_def, hint, eval_mul, eval_comp, eval_C, eval_X, ← h₂, mul_pow]
  field_simp

end UnequalRank

end Rationality

end TauCeti.RankinSelberg
