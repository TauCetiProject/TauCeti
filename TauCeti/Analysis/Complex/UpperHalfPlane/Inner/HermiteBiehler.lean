/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.HermiteBiehler
public import TauCeti.Analysis.Complex.UpperHalfPlane.Inner.Meromorphic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Complex.IsolatedZero
import TauCeti.Analysis.Complex.PrescribedZeros
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Meromorphic.Conj

/-!
# Meromorphic inner functions and Hermite–Biehler functions

For a Hermite–Biehler function `H` with reflection `H#(z) = conj (H (conj z))`, the quotient
`H# / H` is meromorphic inner (`TauCeti.IsHermiteBiehler.isMeromorphicInner`). Its zeros in the
upper half-plane are the conjugates of the zeros of `H`, with the same multiplicities
(`TauCeti.IsHermiteBiehler.meromorphicOrderAt_conj_div`). No hypothesis on the real zeros of `H` is
needed, since they are isolated.

Conversely every nonconstant meromorphic inner function is `H# / H` on the upper half-plane for a
Hermite–Biehler function `H` without real zeros
(`TauCeti.IsMeromorphicInner.exists_isHermiteBiehler`). To construct `H`, take an entire function
`P` whose zeros are the poles of `θ`, with multiplicity. The entire functions `θ P` and `P#` have
the same zeros, so `θ P = e^g P#` with `g` entire. On `ℝ` both `θ P` and `P#` have modulus `|P|`,
so `Re g = 0` there, hence `g# = -g`, and `H = P e^{-g/2}` satisfies `H# / H = e^g P# / P = θ`.

## References

* L. de Branges, *Hilbert spaces of entire functions*, Prentice–Hall, 1968.
* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

namespace TauCeti

variable {H θ : ℂ → ℂ}

namespace IsHermiteBiehler

/-- **The quotient `H# / H` of a Hermite–Biehler function is meromorphic inner.** -/
theorem isMeromorphicInner (hH : IsHermiteBiehler H) :
    IsMeromorphicInner fun z ↦ conj (H (conj z)) / H z := by
  have hd := hH.differentiable
  have hd' : Differentiable ℂ fun z ↦ conj (H (conj z)) := fun z ↦
    differentiableAt_conj_conj_iff.2 (hd (conj z))
  refine IsUpperHalfPlaneInner.isMeromorphicInner ?_ fun z ↦
    (hd'.analyticAt z).meromorphicAt.div (hd.analyticAt z).meromorphicAt
  refine isUpperHalfPlaneInner_of_ae_continuousWithinAt (S := 1)
    (hd'.differentiableOn.div hd.differentiableOn fun z hz ↦ hH.ne_zero hz)
    (fun z hz ↦ (hH.norm_div_lt_one hz).le) ?_
  filter_upwards [hd.ae_ofReal_ne_zero hH.ne_zero_fun] with x hx
  exact ⟨(hd'.continuous.continuousAt.div hd.continuous.continuousAt hx).continuousWithinAt,
    by simp [hx]⟩

/-- The zeros of `H# / H` in the upper half-plane are the conjugates of the zeros of `H`. -/
theorem conj_div_eq_zero_iff (hH : IsHermiteBiehler H) {z : ℂ} (hz : 0 < z.im) :
    conj (H (conj z)) / H z = 0 ↔ H (conj z) = 0 := by
  simp [hH.ne_zero hz]

/-- The order of `H# / H` at a point `z` of the upper half-plane is the order of `H` at `conj z`:
the zeros of `H# / H` are the conjugates of those of `H`, with the same multiplicities. -/
theorem meromorphicOrderAt_conj_div (hH : IsHermiteBiehler H) {z : ℂ} (hz : 0 < z.im) :
    meromorphicOrderAt (fun w ↦ conj (H (conj w)) / H w) z = meromorphicOrderAt H (conj z) := by
  have ha := hH.differentiable.analyticAt z
  have h := meromorphicOrderAt_mul_of_ne_zero (f := conj ∘ H ∘ conj) (ha.inv (hH.ne_zero hz))
    (inv_ne_zero (hH.ne_zero hz))
  rw [meromorphicOrderAt_conj_conj] at h
  rw [← h]
  congr 1
  ext w
  simp [div_eq_inv_mul]

end IsHermiteBiehler

/-- The function `z - conj λ` is Hermite–Biehler exactly when `λ` lies in the upper half-plane.
Its quotient `H# / H` is the Blaschke factor `(z - λ) / (z - conj λ)`. -/
theorem isHermiteBiehler_sub_conj_iff {l : ℂ} :
    (IsHermiteBiehler fun z ↦ z - conj l) ↔ 0 < l.im := by
  have key (z : ℂ) : ‖conj z - conj l‖ < ‖z - conj l‖ ↔ 0 < z.im * l.im := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
      normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, conj_re, conj_im]
    constructor <;> intro h <;> nlinarith
  constructor
  · intro h
    simpa using (key I).1 (h.norm_lt (z := I) (by simp))
  · exact fun h ↦ isHermiteBiehler_iff.2
      ⟨differentiable_id.sub_const _, fun z hz ↦ (key z).2 (mul_pos hz h)⟩

/-- For `λ` in the closed upper half-plane the Blaschke factor `(z - λ) / (z - conj λ)` is
meromorphic inner. For real `λ` it is the constant `1` on the upper half-plane. -/
theorem isMeromorphicInner_sub_div_sub_conj {l : ℂ} (hl : 0 ≤ l.im) :
    IsMeromorphicInner fun z ↦ (z - l) / (z - conj l) := by
  rcases hl.eq_or_lt with hl | hl
  · refine (isMeromorphicInner_congr (φ := 1) fun z hz ↦ ?_).2 isMeromorphicInner_one
    rw [conj_eq_iff_im.2 hl.symm]
    exact div_self (sub_ne_zero.2 fun h ↦ (ne_of_gt hz) (h ▸ hl.symm))
  · simpa using (isHermiteBiehler_sub_conj_iff.2 hl).isMeromorphicInner

/-! ### Every nonconstant meromorphic inner function comes from a Hermite–Biehler function -/

/-- For an inner `θ` in meromorphic normal form on `ℂ` there is an entire `P`, without zeros in the
closed upper half-plane, such that `θ P` has a representative `Q` that is entire and has the same
divisor as the reflection of `P`. The zeros of `P` are the poles of `θ`. -/
private theorem exists_clear_poles (hθ : IsUpperHalfPlaneInner θ) (hm : MeromorphicNFOn θ univ) :
    ∃ P Q : ℂ → ℂ, Differentiable ℂ P ∧ Differentiable ℂ Q ∧
      (∀ z : ℂ, 0 ≤ z.im → P z ≠ 0 ∧ Q z = θ z * P z) ∧
      MeromorphicOn.divisor Q univ = MeromorphicOn.divisor (conj ∘ P ∘ conj) univ := by
  set D := MeromorphicOn.divisor θ univ
  have hDz (z : ℂ) : D z = (meromorphicOrderAt θ z).untop₀ :=
    MeromorphicOn.divisor_apply hm.meromorphicOn (mem_univ z)
  have hDconj (z : ℂ) : D (conj z) = -D z := by
    rw [hDz, hDz, hθ.meromorphicOrderAt_conj hm]
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (hθ.meromorphicOrderAt_ne_top hm z)
    rw [← hn]
    rfl
  obtain ⟨P, hP, hord⟩ := exists_holomorphic_with_zero_orders isOpen_univ
    ((-D).mapRange Int.toNat rfl)
  replace hP : Differentiable ℂ P := differentiableOn_univ.1 hP
  replace hord (z : ℂ) : analyticOrderAt P z = ((-D z).toNat : ℕ∞) := by
    simpa using hord z (mem_univ z)
  have hordP (z : ℂ) : meromorphicOrderAt P z = ((-D z).toNat : ℤ) := by
    rw [(hP.analyticAt z).meromorphicOrderAt_eq, hord z]
    rfl
  have hmP : MeromorphicOn P univ := fun z _ ↦ (hP.analyticAt z).meromorphicAt
  have hmQ : MeromorphicOn (θ * P) univ := hm.meromorphicOn.mul hmP
  -- The order of `θ P` is the positive part of the order of `θ`.
  have hordQ (z : ℂ) : meromorphicOrderAt (θ * P) z = ((D z).toNat : ℤ) := by
    rw [meromorphicOrderAt_mul (hm.meromorphicOn z (mem_univ z)) (hmP z (mem_univ z)), hordP z,
      hDz]
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (hθ.meromorphicOrderAt_ne_top hm z)
    rw [← hn, WithTop.untop₀_coe]
    norm_cast
    omega
  set Q := toMeromorphicNFOn (θ * P) univ with hQ
  have hNF := meromorphicNFOn_toMeromorphicNFOn (θ * P) univ
  have hQa (z : ℂ) : AnalyticAt ℂ Q z := by
    rw [← (hNF (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_toMeromorphicNFOn hmQ (mem_univ z), hordQ]
    exact_mod_cast Int.natCast_nonneg _
  refine ⟨P, Q, hP, fun z ↦ (hQa z).differentiableAt, fun z hz ↦ ?_, ?_⟩
  · have ha := hθ.analyticAt hm hz
    have h0 : 0 ≤ D z := by
      simpa [hDz] using ha.meromorphicOrderAt_nonneg
    refine ⟨(hP.analyticAt z).analyticOrderAt_eq_zero.1 ?_, ?_⟩
    · rw [hord z, Int.toNat_of_nonpos (by omega), Nat.cast_zero]
    · rw [hQ, toMeromorphicNFOn_eq_toMeromorphicNFAt hmQ (mem_univ z),
        toMeromorphicNFAt_eq_self.2 (ha.mul (hP.analyticAt z)).meromorphicNFAt, Pi.mul_apply]
  · ext z
    rw [MeromorphicOn.divisor_apply (fun z _ ↦ (hQa z).meromorphicAt) (mem_univ z),
      MeromorphicOn.divisor_apply (meromorphicOn_conj_conj_iff.2 fun w _ ↦ hmP w (mem_univ w))
        (mem_univ z), meromorphicOrderAt_conj_conj, hordP, hDconj, neg_neg,
      meromorphicOrderAt_toMeromorphicNFOn hmQ (mem_univ z), hordQ]

/-- An entire function `g` with `Re g = 0` on `ℝ` satisfies `conj (g (conj z)) = -g z`. -/
private theorem conj_apply_conj_eq_neg {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h : ∀ x : ℝ, (g x).re = 0) (z : ℂ) : conj (g (conj z)) = -g z := by
  have hg' : Differentiable ℂ fun z ↦ conj (g (conj z)) := fun z ↦
    differentiableAt_conj_conj_iff.2 (hg (conj z))
  exact congrFun (hg'.eq_of_ofReal_eq hg.neg fun x ↦ by apply Complex.ext <;> simp [h x]) z

/-- **Every nonconstant meromorphic inner function is the quotient `H# / H` of a Hermite–Biehler
function**, which can be chosen without real zeros. -/
theorem IsMeromorphicInner.exists_isHermiteBiehler (hθ : IsMeromorphicInner θ)
    (hc : ¬ ∃ c : ℂ, EqOn θ (fun _ ↦ c) upperHalfPlaneSet) :
    ∃ H : ℂ → ℂ, IsHermiteBiehler H ∧ (∀ x : ℝ, H x ≠ 0) ∧
      EqOn θ (fun z ↦ conj (H (conj z)) / H z) upperHalfPlaneSet := by
  obtain ⟨Θ, ⟨hΘ, hθΘ⟩, -⟩ := hθ.existsUnique_meromorphicNFOn
  have hi : IsUpperHalfPlaneInner Θ :=
    (isUpperHalfPlaneInner_congr hθΘ).1 hθ.isUpperHalfPlaneInner
  obtain ⟨P, Q, hP, hQ, hPQ, hdiv⟩ := exists_clear_poles hi hΘ
  have hP' : Differentiable ℂ (conj ∘ P ∘ conj) := fun z ↦
    differentiableAt_conj_conj_iff.2 (hP (conj z))
  have hP0 (x : ℝ) : P x ≠ 0 := (hPQ x (by simp)).1
  have hQn (x : ℝ) : ‖Q x‖ = ‖P x‖ := by
    rw [(hPQ x (by simp)).2, norm_mul, hi.norm_ofReal_eq_one hΘ, one_mul]
  obtain ⟨g, hg, hQg, -⟩ := hQ.exists_differentiable_eq_exp_mul_of_divisor_eq hP'
    ⟨(0 : ℝ), norm_ne_zero_iff.1 (by rw [hQn]; exact norm_ne_zero_iff.2 (hP0 0))⟩
    ⟨(0 : ℝ), by simpa using hP0 0⟩ hdiv
  -- The exponent is purely imaginary on `ℝ`, hence odd under reflection.
  have hre (x : ℝ) : (g x).re = 0 := by
    have h := congrArg norm (hQg x)
    rw [hQn, norm_mul, norm_exp, Function.comp_apply, Function.comp_apply, conj_ofReal,
      RCLike.norm_conj, eq_comm, mul_eq_right₀ (norm_ne_zero_iff.2 (hP0 x))] at h
    exact Real.exp_eq_one_iff _ |>.1 h
  have hgc := conj_apply_conj_eq_neg hg hre
  have hH0 (z : ℂ) (hz : 0 ≤ z.im) : P z * cexp (-g z / 2) ≠ 0 :=
    mul_ne_zero (hPQ z hz).1 (exp_ne_zero _)
  have hquot (z : ℂ) (hz : 0 < z.im) :
      Θ z = conj (P (conj z) * cexp (-g (conj z) / 2)) / (P z * cexp (-g z / 2)) := by
    have hexp : conj (cexp (-g (conj z) / 2)) = cexp (g z) * cexp (-g z / 2) := by
      rw [← exp_conj, ← exp_add]
      congr 1
      simp only [map_div₀, map_neg, hgc, map_ofNat]
      ring
    rw [eq_div_iff (hH0 z hz.le), map_mul, hexp, ← mul_assoc, ← (hPQ z hz.le).2, hQg z]
    simp only [Function.comp_apply]
    ring
  refine ⟨fun z ↦ P z * cexp (-g z / 2), isHermiteBiehler_iff.2 ⟨?_, fun z hz ↦ ?_⟩,
    fun x ↦ hH0 x (by simp), fun z hz ↦ (hθΘ hz).trans (hquot z hz)⟩
  · exact hP.mul ((hg.neg.div_const 2).cexp)
  · have h1 := (hθ.isUpperHalfPlaneInner.exists_eqOn_const_or_forall_norm_lt_one.resolve_left
      fun ⟨c, _, h⟩ ↦ hc ⟨c, h⟩) z hz
    rwa [hθΘ hz, hquot z hz, norm_div, RCLike.norm_conj,
      div_lt_one (norm_pos_iff.2 (hH0 z hz.le))] at h1

/-- The nonconstant meromorphic inner functions are exactly the quotients `H# / H` of the
Hermite–Biehler functions `H` without real zeros. -/
theorem isMeromorphicInner_and_not_const_iff :
    (IsMeromorphicInner θ ∧ ¬ ∃ c : ℂ, EqOn θ (fun _ ↦ c) upperHalfPlaneSet) ↔
      ∃ H : ℂ → ℂ, IsHermiteBiehler H ∧ (∀ x : ℝ, H x ≠ 0) ∧
        EqOn θ (fun z ↦ conj (H (conj z)) / H z) upperHalfPlaneSet := by
  refine ⟨fun h ↦ h.1.exists_isHermiteBiehler h.2, fun ⟨H, hH, _, hθH⟩ ↦ ?_⟩
  have hθ := (isMeromorphicInner_congr hθH).2 hH.isMeromorphicInner
  refine ⟨hθ, fun ⟨c, hc⟩ ↦ ?_⟩
  have h1 : ‖c‖ = 1 := isMeromorphicInner_const_iff.1 ((isMeromorphicInner_congr hc).1 hθ)
  refine (hH.norm_div_lt_one (z := I) (by simp)).ne ?_
  exact (congrArg norm ((hθH (x := I) (by simp)).symm.trans (hc (by simp)))).trans h1

end TauCeti
