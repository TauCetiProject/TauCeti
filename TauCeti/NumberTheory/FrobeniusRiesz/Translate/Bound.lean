/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Primitive.CyclicFamily.Basic
public import TauCeti.NumberTheory.FrobeniusRiesz.CharacterAverage
import Mathlib.Basic.Complex.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.GroupTheory.FiniteAbelian.Duality
import TauCeti.NumberTheory.DirichletCharacter.Primitive.Riesz.ScaleBounds
import TauCeti.NumberTheory.FrobeniusRiesz.Top.Comparison
import TauCeti.NumberTheory.FrobeniusRiesz.Translate.Average
import TauCeti.NumberTheory.MulChar.Lemmas

/-!
# The error bracket from Frobenius Riesz sums on translates

Replace the thick caps by a common cap and average over the translate subgroup. The remaining
characters descend to the quotient of the top subgroup. Its `4 : 3` coset profile gives the
positive weights of the cyclic family, after charging the norms of the other survivors.

This is the translate comparison of Levent Alpöge's `Deduction.CharacterBalanceMoves.core`
and `Deduction.CharacterBalanceMoves.one_char` in `ChCore.lean` of the
[published formalization][alpoege].

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005
-/

public section

open Finset TauCeti
open scoped BigOperators ComplexConjugate

namespace MonoidHom

variable {N : ℕ} [NeZero N] {G κ : Type*} [CommGroup G]

open scoped Classical in
/-- The compensated Frobenius Riesz sums at the translates are the real parts of the character
averages, so the bound `Err` at every translate bounds their average. -/
private theorem re_expect_sum_frobeniusRieszCharAverage_le {ι : Type*} [Fintype ι] [Nonempty ι]
    [Fintype G] (f : (ZMod N)ˣ →* G) (hf : Function.Surjective f) (q : G →* ℂˣ) (hq : q * q = 1)
    {c : G} (hc : q c ≠ 1) (S : Finset G) (steps : Finset κ) (a : G → ℝ)
    (w : ι → G → κ → G → ℝ) {Err : ℝ} (hS : ∀ t ∈ S, t ∈ q.ker)
    (hw : ∀ u t, t ∈ S → ∀ j ∈ steps, ∀ h ∈ q.ker, 0 < w u t j h)
    (hErr : ∀ u, ∑ t ∈ S, ∑ j ∈ steps,
      (2 * f.frobeniusRieszSum (univ.filter fun g ↦ q g ≠ 1)
          (fun g ↦ w u t j (c * t * g)) (a t) - (f.frobeniusRieszMainTerm q (w u t j) (a t)).re)
        ≤ Err) :
    (𝔼 u, ∑ t ∈ S, ∑ j ∈ steps,
      f.frobeniusRieszCharAverage q (c * t) (w u t j) (a t)).re ≤ Err := by
  simp only [Complex.re_expect, Complex.re_sum]
  refine expect_le univ_nonempty fun u _ ↦ (le_of_eq ?_).trans (hErr u)
  refine sum_congr rfl fun t ht ↦ sum_congr rfl fun j hj ↦ ?_
  rw [← f.two_mul_frobeniusRieszSum_sub_frobeniusRieszMainTerm hf q hq
    (by simpa [map_mul, mem_ker.mp (hS t ht)] using hc) (hw u t ht j hj) (a t)]
  simp only [Complex.sub_re, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]

open scoped Classical in
private theorem translate_projection [Fintype G] (f : (ZMod N)ˣ →* G) (hf : Function.Surjective f)
    (q : G →* ℂˣ) (hq : q * q = 1) {c σ : G} (hc : q c ≠ 1) (hσ : q σ ≠ 1)
    (H : Subgroup G) (hH : H ≤ q.ker)
    (S : Finset G) (T : Finset H) (steps : Finset κ) (a : G → ℝ)
    (w : H → G → κ → G → ℝ) {x b b' D X E Err : ℝ}
    (hx : 3 ≤ x) (hb : 0 < b) (hD : 0 ≤ D) (hX : b' * X ≤ x * b)
    (hS : ∀ t ∈ S, t ∈ q.ker) (ha : ∀ t ∈ S, |a t / b - x| ≤ 1)
    (hw : ∀ u t, t ∈ S → ∀ j ∈ steps, ∀ h ∈ q.ker, 0 < w u t j h)
    (hthick : ∀ (u : H) t, t ∈ S → ∀ j ∈ steps, ∀ s ∈ T,
      w u t j (c * σ * u * s) ∈ Set.Icc b (b + D))
    (hthin : ∀ (u : H) t, t ∈ S → ∀ j ∈ steps, ∀ g, q g ≠ 1 →
      (∀ s ∈ T, σ * u * s * t⁻¹ ≠ g) → w u t j (c * t * g) ∈ Set.Icc 0 (2 * b'))
    (hthinSave : ∀ χ : G →* ℂˣ, ∀ y ≥ X / 3,
      ‖(PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (χ.comp f))).rieszRemainder y‖ ≤ E * y)
    (hthickCost : (Fintype.card (G →* ℂˣ) : ℝ) * (3 * (x + 1) * D) ≤ b / x)
    (hthinCost : (Fintype.card (G →* ℂˣ) : ℝ) * ((x + 1) * b * E) ≤ b / x)
    (hErr : ∀ u : H, ∑ t ∈ S, ∑ j ∈ steps,
      (2 * f.frobeniusRieszSum (univ.filter fun g ↦ q g ≠ 1)
          (fun g ↦ w u t j (c * t * g)) (a t) - (f.frobeniusRieszMainTerm q (w u t j) (a t)).re)
        ≤ Err) :
    let F (χ : G →* ℂˣ) := PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (χ.comp f))
    ((steps.card : ℝ) * b * T.card / ((univ.filter fun g ↦ q g ≠ 1).card : ℝ)) *
      (∑ χ ∈ univ.filter (fun χ : G →* ℂˣ ↦ H ≤ χ.ker),
        (conj (χ σ : ℂ) * ∑ t ∈ S, (χ t : ℂ) * (F χ).rieszRemainder (a t / b)).re) ≤
      Err + S.card * steps.card * (b / x) := by
  let : Fintype H := Fintype.ofFinite H
  let J := univ.filter fun g ↦ q g ≠ 1
  let W (u : H) (t : G) (j : κ) (g : G) := w u t j (c * t * g)
  let R (χ : G →* ℂˣ) :=
    (PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (χ.comp f))).rieszRemainder
  let χ₀ (χ : G →* ℂˣ) := (Units.coeHom ℂ).comp χ
  have hJ (u : H) (t : G) (ht : t ∈ S) (s : H) (_hs : s ∈ T) :
      σ * u * s * t⁻¹ ∈ J := by
    simp [J, map_mul, map_inv, mem_ker.mp (hH u.property), mem_ker.mp (hH s.property),
      mem_ker.mp (hS t ht), hσ]
  have he := H.norm_expect_sum_scaledRemainder_sub_card_mul_sum_filter_le J S T steps univ χ₀ σ
    R a W hJ hx hD hX ha ?_ (fun u t ht j hj g hg hn ↦ hthin u t ht j hj g (mem_filter.mp hg).2 hn)
    (fun χ _ ↦ hthinSave χ) ?_ (by simpa using hthickCost) (by simpa using hthinCost)
  · have hchar (χ : G →* ℂˣ) : (χ₀ χ).comp H.subtype = 1 ↔ H ≤ χ.ker := by
      dsimp only [χ₀]
      rw [← range_le_ker_iff, H.range_subtype,
        ker_comp_of_injective χ (Units.coeHom ℂ) Units.val_injective]
    have heq : (𝔼 u : H, ∑ t ∈ S, ∑ j ∈ steps, 𝔼 g ∈ J,
        ∑ χ, conj (χ₀ χ g) * ((W u t j g : ℂ) * R χ (a t / W u t j g))) =
        𝔼 u : H, ∑ t ∈ S, ∑ j ∈ steps, f.frobeniusRieszCharAverage q (c * t) (w u t j) (a t) := by
      simp only [f.frobeniusRieszCharAverage_def, W, R, χ₀, MonoidHom.comp_apply,
        Units.coeHom_apply, J]
    rw [heq] at he
    have hlower := (Complex.abs_re_le_norm _).trans he
    simp only [hchar, χ₀, MonoidHom.comp_apply, Units.coeHom_apply, Complex.sub_re,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.re_ofReal_mul,
      Complex.re_sum] at hlower
    have hupper := re_expect_sum_frobeniusRieszCharAverage_le f hf q hq hc S steps a w hS hw hErr
    have hlo := (neg_le_abs _).trans hlower
    dsimp only [J, R] at hlo ⊢
    linarith only [hlo, hupper]
  · intro u t ht j hj s hs
    have heval : c * t * (σ * u * s * t⁻¹) = c * σ * u * s := by
      calc
        _ = (c * σ * u * s) * (t * t⁻¹) := by ac_rfl
        _ = _ := by simp
    simpa only [W, heval] using hthick u t ht j hj s hs
  · intro t ht χ _ v hv
    have haz : 0 ≤ a t := by
      have := (abs_le.mp (ha t ht)).1
      simpa only [zero_mul] using (le_div_iff₀ hb).mp (by linarith : 0 ≤ a t / b)
    let η := PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (χ.comp f))
    simpa only [R, min_eq_right hv.1, abs_of_nonneg (sub_nonneg.mpr hv.1)] using
      η.norm_mul_rieszRemainder_div_sub_le haz (hb.trans_le hv.1) hb

open scoped Classical in
private theorem sum_kept_riesz_eq [Finite G] (f : (ZMod N)ˣ →* G) (hf : Function.Surjective f)
    (ψ : G →* ℂˣ) (ψ₀ : PrimitiveDirichletCharacter) (x : ℝ) (keepTrivial : (G →* ℂˣ) → Prop) :
    let F (χ : G →* ℂˣ) := PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (χ.comp f))
    let K := univ.filter fun χ : G →* ℂˣ ↦ χ ∈ Subgroup.zpowers ψ
    let U := ψ₀.cyclicFamily
    F ψ = ψ₀ → (∀ χ ∈ K, keepTrivial χ ↔ F χ = 1) →
    (∑ χ ∈ K, (if keepTrivial χ then 1 else (3 * (U.card : ℝ) + 1)⁻¹) *
      ((F χ).rieszRemainder x).re) =
    ∑ η ∈ U, (if η = 1 then 1 else (3 * (U.card : ℝ) + 1)⁻¹) * (η.rieszRemainder x).re := by
  intro F K U hψ htriv
  have himage : K.image F = U := by
    ext η
    constructor
    · intro hη
      obtain ⟨χ, hχ, rfl⟩ := mem_image.mp hη
      dsimp only [U]
      rw [← hψ]
      exact (PrimitiveDirichletCharacter.of_ofUnitHom_comp_mem_cyclicFamily_iff f hf ψ χ).mpr
        (mem_filter.mp hχ).2
    · intro hη
      have hη' : η ∈ (F ψ).cyclicFamily := by rwa [hψ]
      obtain ⟨n, hn⟩ := PrimitiveDirichletCharacter.mem_cyclicFamily_iff_exists_zpow.mp hη'
      have hcomp : (ψ ^ n).comp f = (ψ.comp f) ^ n := MonoidHom.ext fun g ↦ by simp
      have he : F (ψ ^ n) = η := by
        simpa only [F, PrimitiveDirichletCharacter.of_zpow,
          PrimitiveDirichletCharacter.of_character, hcomp, MulChar.ofUnitHom_zpow] using hn
      exact mem_image.mpr ⟨ψ ^ n, mem_filter.mpr ⟨mem_univ _, Subgroup.zpow_mem_zpowers _ _⟩, he⟩
  have hinj : Function.Injective F := PrimitiveDirichletCharacter.of_injective.comp
    (MulChar.ofUnitHom_comp_injective hf)
  nth_rw 2 [← himage]
  rw [sum_image hinj.injOn]
  exact sum_congr rfl fun χ hχ ↦ by rw [htriv χ hχ]

open scoped Classical in
private theorem exists_top_characters [Finite G] (f : (ZMod N)ˣ →* G) (hf : Function.Surjective f)
    (ψ : G →* ℂˣ) (A H : Subgroup G) (hHψ : H ≤ ψ.ker)
    (hdetect : ∀ g : G, ∃ t : A, ψ t = ψ g) :
    let Q := A ⧸ H.comap A.subtype
    let I := univ.filter fun χ : G →* ℂˣ ↦ H ≤ χ.ker
    let K := univ.filter fun χ : G →* ℂˣ ↦ χ ∈ Subgroup.zpowers ψ
    K ⊆ I ∧ ∃ L : (G →* ℂˣ) → Q →* ℂ,
      (∀ χ ∈ I, ∀ t : A, L χ (QuotientGroup.mk' _ t) = (χ t : ℂ)) ∧
      (∀ χ ∈ K, L χ = 1 ↔ PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (χ.comp f)) = 1) := by
  intro Q I K
  have hKI : K ⊆ I := by
    intro χ hχ
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (mem_filter.mp hχ).2
    exact mem_filter.mpr ⟨mem_univ _, fun g hg ↦ by simp [mem_ker, mem_ker.mp (hHψ hg)]⟩
  let L (χ : G →* ℂˣ) : Q →* ℂ := if hχ : χ ∈ I then
    QuotientGroup.lift _ ((Units.coeHom ℂ).comp (χ.comp A.subtype)) (fun t ht ↦ by
      simpa using congrArg Units.val (mem_ker.mp ((mem_filter.mp hχ).2 ht))) else 1
  have hL (χ : G →* ℂˣ) (hχ : χ ∈ I) (t : A) : L χ (QuotientGroup.mk' _ t) = (χ t : ℂ) := by
    simp only [L, dite_eq_left hχ]
    exact QuotientGroup.lift_mk _ _ t
  refine ⟨hKI, L, hL, fun χ hχ ↦ ?_⟩
  rw [PrimitiveDirichletCharacter.of_ofUnitHom_comp_eq_one_iff hf]
  constructor
  · intro he
    ext g : 1
    obtain ⟨t, ht⟩ := hdetect g
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (mem_filter.mp hχ).2
    have ht₁ := (hL _ (hKI hχ) t).symm.trans (DFunLike.congr_fun he _)
    exact Units.ext (by simpa only [zpow_apply, ht, one_apply, Units.val_one] using ht₁)
  · intro he
    apply MonoidHom.ext
    intro y
    obtain ⟨t, ht⟩ := QuotientGroup.mk'_surjective (H.comap A.subtype) y
    rw [← ht, hL _ (hKI hχ), he, one_apply, Units.val_one, one_apply]

open scoped Classical in
private theorem cyclic_top_bound (ψ₀ : PrimitiveDirichletCharacter) {C ε : ℝ}
    (hε : -(1 / 2) < ε) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x ≥ x₀, ∀ {N : ℕ} [NeZero N] {G : Type*} [CommGroup G] [Fintype G]
      (f : (ZMod N)ˣ →* G) (ψ : G →* ℂˣ),
      let F (χ : G →* ℂˣ) := PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (χ.comp f))
      F ψ = ψ₀ → Function.Surjective f → ∀ (A H : Subgroup G) (σ : G), H ≤ ψ.ker → ψ σ = 1 →
      (∀ g : G, ∃ t : A, ψ t = ψ g) →
      Nat.card (A ⧸ H.comap A.subtype) = ψ₀.cyclicFamily.card →
      Nat.card (G ⧸ H) ≤ 4 * ψ₀.cyclicFamily.card →
      ∀ (S : Finset G), (∀ t ∈ S, t ∈ A) → ∀ a : G → ℝ,
      let o := ψ₀.cyclicFamily.card
      let Q := A ⧸ H.comap A.subtype
      let p (t : G) : Q := if ht : t ∈ A then QuotientGroup.mk' _ ⟨t, ht⟩ else 1
      (∀ r : Q, |((S.filter fun t ↦ p t = r).card : ℝ) -
        ((if r = 1 then 4 else 3) / (3 * (o : ℝ) + 1)) * S.card| ≤
          x ^ (-1 + ε) * S.card) →
      (∀ t ∈ S, |a t - x| ≤ 1) →
      (∀ χ : G →* ℂˣ, H ≤ χ.ker → χ ∉ Subgroup.zpowers ψ →
        ‖logDeriv (F χ).character.LFunction 1‖ ≤ C * Real.log x) →
      (S.card : ℝ) * ((∑ η ∈ ψ₀.cyclicFamily,
        (if η = 1 then 1 else (3 * (o : ℝ) + 1)⁻¹) * (η.rieszRemainder x).re) -
        (∑ χ ∈ univ.filter (fun χ : G →* ℂˣ ↦ H ≤ χ.ker ∧ χ ∉ Subgroup.zpowers ψ),
          ‖(F χ).rieszRemainder x‖) - 4 * x ^ (1 / 2 + ε)) ≤
      ∑ χ ∈ univ.filter (fun χ : G →* ℂˣ ↦ H ≤ χ.ker),
        (conj (χ σ : ℂ) * ∑ t ∈ S, (χ t : ℂ) * (F χ).rieszRemainder (a t)).re := by
  let U := ψ₀.cyclicFamily
  obtain ⟨D, hD, hR⟩ :=
    PrimitiveDirichletCharacter.exists_norm_rieszRemainder_sub_le_mul_log_and_norm_le U C
  -- Choose the comparison threshold before the host and the top arguments are fixed.
  obtain ⟨x₀, hx₀, hcmp⟩ := exists_forall_ge_card_mul_le_sum_re_weighted_characters U.card D hε
  refine ⟨x₀, hx₀, ?_⟩
  intro x hx N _ G _ _ f ψ F hψ hf A H σ hHψ hσψ hdetect hQ hidx S hS a
  dsimp only
  intro hprofile hclose hlog
  let Q := A ⧸ H.comap A.subtype
  let p (t : G) : Q := if ht : t ∈ A then QuotientGroup.mk' _ ⟨t, ht⟩ else 1
  let I := univ.filter fun χ : G →* ℂˣ ↦ H ≤ χ.ker
  let K := univ.filter fun χ : G →* ℂˣ ↦ χ ∈ Subgroup.zpowers ψ
  have hK (χ : G →* ℂˣ) : χ ∈ K ↔ F χ ∈ U := by
    have he := (PrimitiveDirichletCharacter.of_ofUnitHom_comp_mem_cyclicFamily_iff f hf ψ χ).symm
    simpa only [U, ← hψ, K, mem_filter, mem_univ, true_and] using he
  have hcard : Fintype.card Q = U.card := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨hKI, L, hL, htriv⟩ := exists_top_characters f hf ψ A H hHψ hdetect
  have hI : I.card ≤ 4 * U.card := by
    rwa [← CommGroup.card_monoidHom_le_ker ℂ H, Nat.card_eq_fintype_card, Fintype.card_subtype]
      at hidx
  have herr (χ : G →* ℂˣ) (hχ : χ ∈ I) {y : ℝ} (hy : |y - x| ≤ 1) :=
    hR (F χ) (by linarith) hy (fun hnot _ ↦
      hlog χ (mem_filter.mp hχ).2 (fun hpow ↦ hnot ((hK χ).mp (mem_filter.mpr ⟨mem_univ _, hpow⟩))))
  have hphase (χ : G →* ℂˣ) (hχ : χ ∈ K) : conj (χ σ : ℂ) = 1 := by
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (mem_filter.mp hχ).2
    simp [hσψ]
  have h := hcmp x hx (Q := Q) hcard.le S p I K hKI hI L
    (fun χ ↦ conj (χ σ : ℂ)) (fun χ ↦ (F χ).rieszRemainder x)
    (fun χ t ↦ (F χ).rieszRemainder (a t))
    (fun r ↦ by
      -- The two profiles differ only in the `Decidable` instances for equality in `Q`;
      -- `convert` identifies those instances.
      rw [hcard]
      convert hprofile r using 6)
    (fun χ _ ↦ by rw [Complex.norm_conj]; exact
      (((Units.coeHom ℂ).comp χ).isOfFinOrder (isOfFinOrder_of_finite σ)).norm_eq_one.le)
    hphase (fun χ hχ t ht ↦ by simpa only [abs_of_pos hD] using (herr χ hχ (hclose t ht)).1)
    (fun χ hχ ↦ by simpa only [abs_of_pos hD] using (herr χ (hKI hχ) (by simp : |x - x| ≤ 1)).2)
  have hdiff : I \ K = univ.filter (fun χ : G →* ℂˣ ↦ H ≤ χ.ker ∧ χ ∉ Subgroup.zpowers ψ) := by
    ext χ
    simp [I, K]
  rw [hcard, sum_kept_riesz_eq f hf ψ ψ₀ x (fun χ ↦ L χ = 1) hψ htriv, hdiff] at h
  refine h.trans_eq (sum_congr rfl fun χ hχ ↦ ?_)
  congr 2
  exact sum_congr rfl fun t ht ↦ by
    have hp : p t = QuotientGroup.mk' _ ⟨t, hS t ht⟩ := dite_eq_left (hS t ht)
    rw [hp, hL χ hχ]

end MonoidHom

namespace TauCeti.PrimitiveDirichletCharacter

open scoped Classical in
/-- An upper bound `Err` for the compensated Frobenius Riesz sum at every translate gives a
lower bound on `Err` in terms of the weighted cyclic-family remainder, less the norms of the
discarded remainders and a power error. Here `S` is the set of tops, `T` the thick set, `b` the
common thick cap, `D` the cap width, and `X / 3` the starting point for the thin-cap saving `E`.
The threshold is uniform in the finite cyclotomic quotient, the cap functions and the chain
length. The normalization divides by the full nonidentity coset of the quadratic kernel,
not just the thick points of the translate. -/
theorem exists_forall_ge_frobeniusRiesz_translate_error_bracket
    (ψ₀ : PrimitiveDirichletCharacter) (C : ℝ) {ε : ℝ} (hε : -(1 / 2) < ε) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x ≥ x₀,
      ∀ {N : ℕ} [NeZero N] {G κ : Type*} [CommGroup G] [Fintype G]
      (f : (ZMod N)ˣ →* G) (ψ q : G →* ℂˣ) (A H : Subgroup G) (c σ : G)
      (S : Finset G) (T : Finset H) (steps : Finset κ) (a : G → ℝ) (w : H → G → κ → G → ℝ)
      {b b' D X E Err : ℝ},
      let F (χ : G →* ℂˣ) := PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (χ.comp f))
      let U := ψ₀.cyclicFamily
      let Q := A ⧸ H.comap A.subtype
      let p (t : G) : Q := if ht : t ∈ A then QuotientGroup.mk' _ ⟨t, ht⟩ else 1
      F ψ = ψ₀ → Function.Surjective f → q * q = 1 → q c ≠ 1 → q σ ≠ 1 →
      H ≤ A → A ≤ q.ker → H ≤ ψ.ker → ψ σ = 1 → (∀ g : G, ∃ t : A, ψ t = ψ g) →
      Nat.card Q = U.card → Nat.card (G ⧸ H) ≤ 4 * U.card →
      (∀ t ∈ S, t ∈ A) →
      (∀ r : Q, |((S.filter fun t ↦ p t = r).card : ℝ) -
        ((if r = 1 then 4 else 3) / (3 * (U.card : ℝ) + 1)) * S.card| ≤
          x ^ (-1 + ε) * S.card) →
      0 < b → 0 ≤ D → b' * X ≤ x * b → (∀ t ∈ S, |a t / b - x| ≤ 1) →
      (∀ u t, t ∈ S → ∀ j ∈ steps, ∀ h ∈ q.ker, 0 < w u t j h) →
      (∀ (u : H) t, t ∈ S → ∀ j ∈ steps, ∀ s ∈ T,
        w u t j (c * σ * u * s) ∈ Set.Icc b (b + D)) →
      (∀ (u : H) t, t ∈ S → ∀ j ∈ steps, ∀ g, q g ≠ 1 →
        (∀ s ∈ T, σ * u * s * t⁻¹ ≠ g) → w u t j (c * t * g) ∈ Set.Icc 0 (2 * b')) →
      (∀ χ : G →* ℂˣ, ∀ y ≥ X / 3, ‖(F χ).rieszRemainder y‖ ≤ E * y) →
      (Fintype.card (G →* ℂˣ) : ℝ) * (3 * (x + 1) * D) ≤ b / x →
      (Fintype.card (G →* ℂˣ) : ℝ) * ((x + 1) * b * E) ≤ b / x →
      (∀ χ : G →* ℂˣ, H ≤ χ.ker → χ ∉ Subgroup.zpowers ψ →
        ‖logDeriv (F χ).character.LFunction 1‖ ≤ C * Real.log x) →
      (∀ u : H, ∑ t ∈ S, ∑ j ∈ steps,
        (2 * f.frobeniusRieszSum (univ.filter fun g ↦ q g ≠ 1)
          (fun g ↦ w u t j (c * t * g)) (a t) - (f.frobeniusRieszMainTerm q (w u t j) (a t)).re)
          ≤ Err) →
      ((steps.card : ℝ) * b * T.card / ((univ.filter fun g ↦ q g ≠ 1).card : ℝ)) *
        S.card * ((∑ η ∈ U, (if η = 1 then 1 else (3 * (U.card : ℝ) + 1)⁻¹) *
          (η.rieszRemainder x).re) -
          (∑ χ ∈ univ.filter (fun χ : G →* ℂˣ ↦ H ≤ χ.ker ∧ χ ∉ Subgroup.zpowers ψ),
            ‖(F χ).rieszRemainder x‖) - 4 * x ^ (1 / 2 + ε)) ≤
        Err + S.card * steps.card * (b / x) := by
  obtain ⟨x₀, hx₀, htop⟩ := MonoidHom.cyclic_top_bound ψ₀ (C := C) hε
  refine ⟨x₀, hx₀, ?_⟩
  intro x hx N _ G κ _ _ f ψ q A H c σ S T steps a w b b' D X E Err
  dsimp only
  intro hψ hf hq hc hσ hHA hA hHψ hσψ hdetect hQ hidx hSA hprofile hb hD hX ha hw
    hthick hthin hsave hthickCost hthinCost hlog hErr
  have hproj := MonoidHom.translate_projection f hf q hq hc hσ H (hHA.trans hA) S T steps a w
    (hx₀.trans hx) hb hD hX (fun t ht ↦ hA (hSA t ht)) ha hw hthick hthin hsave
    hthickCost hthinCost hErr
  have htop' := htop x hx f ψ hψ hf A H σ hHψ hσψ hdetect hQ hidx S hSA (fun t ↦ a t / b)
    hprofile ha hlog
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left htop' (by positivity)).trans hproj

end TauCeti.PrimitiveDirichletCharacter
