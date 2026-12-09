/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt
public import TauCeti.NumberTheory.NumberField.TotallyPositive
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.SumTwoSquares
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.SelmerGroup

/-!
# The Hasse principle for representing `1` by a hermitian form

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity, and
`K` a hermitian matrix over `E`, not necessarily invertible. If `K` represents `1` over the adeles
of `E`, that is `z* K z = 1` for a vector `z` over `𝔸_∞ × 𝔸_f`, then `K` represents `1` over `E`.

The proof follows Landherr's argument for a binary form. Strong approximation gives a vector `u`
over `E` whose value `p = u* K u` is totally positive, and then a vector `v` whose value
`q = v* K v` is a unit at every finite place where `p` is not. At each finite place of the maximal
totally real subfield `E⁺`, one of `p` and `q` is then a unit, hence a sum of two squares, and the
binary hermitian form `⟨p, u* K v; v* K u, q⟩` represents `1` over `E`.

## Main results

* `NumberField.IsCMField.isTotallyPositive_of_forall_re_pos`: an element of `E⁺` of positive real
  part at every infinite place of `E` is totally positive.
* `NumberField.IsCMField.exists_star_dotProduct_mulVec_eq_one`: the Hasse principle for
  representing `1`.

## Provenance

Adapted from `New.Core.exists_form_eq_one` in
[grh-lean’s Landherr file at `72fead1`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Landherr.lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC). The strong approximation step and the
sum-of-two-squares step are main's
`NumberField.IsCMField.CompletionsAt.exists_re_pos_and_valuation_eq_one` and
`IsPrimitiveRoot.exists_hermitian_eq_one`.

## References

* W. Landherr, *Äquivalenz Hermitescher Formen über einem beliebigen algebraischen Zahlkörper*,
  Abh. Math. Sem. Univ. Hamburg 11 (1936), 245–248.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField
open NumberField.InfinitePlace
open scoped NumberField.AdeleRing

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

local notation3 "E⁺" => maximalRealSubfield E

/-- An element of `E⁺` whose image has positive real part at every infinite place of `E` is
totally positive. -/
theorem isTotallyPositive_of_forall_re_pos {x : E⁺}
    (hx : ∀ v : InfinitePlace E, 0 < (v.embedding (x : E)).re) : IsTotallyPositive x := by
  refine isTotallyPositive_iff.2 fun w hw ↦ ?_
  -- The unique place of `E` above `w` restricts to the real embedding of `w`.
  have hv : ((equivInfinitePlace E).symm w).comap (algebraMap E⁺ E) = w :=
    (equivInfinitePlace E).apply_symm_apply w
  have h := comap_embedding_of_isReal (algebraMap E⁺ E) (hv ▸ hw)
  rw [hv] at h
  rw [← Complex.ofReal_re (embedding_of_isReal hw x), embedding_of_isReal_apply, h]
  exact hx _

/-- **The Hasse principle for representing `1`.** Let `E` be a CM field containing a primitive
fourth and a primitive seventh root of unity, and `K` a hermitian matrix over `E`, not necessarily
invertible. If `z* K z = 1` for a vector `z` over the adeles `𝔸_∞ × 𝔸_f` of `E`, then `u* K u = 1`
for a vector `u` over `E`. -/
theorem exists_star_dotProduct_mulVec_eq_one {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {n : Type*} [Fintype n] {K : Matrix n n E} (hK : K.IsHermitian)
    {z : n → InfiniteAdeleRing E × 𝔸ᶠ[E]} (hz : star z ⬝ᵥ K.map (algebraMap E _) *ᵥ z = 1) :
    ∃ u : n → E, star u ⬝ᵥ K *ᵥ u = 1 := by
  -- Restricting `z` to `E_∞ × E_T` keeps the value `1`.
  have hzS (S : Finset (HeightOneSpectrum (𝓞 E))) : ∃ y : n → InfiniteAdeleRing E ×
      CompletionsAt E S, star y ⬝ᵥ K.map (algebraMap E _) *ᵥ y = 1 := by
    let r : InfiniteAdeleRing E × 𝔸ᶠ[E] →+* InfiniteAdeleRing E × CompletionsAt E S :=
      (RingHom.id _).prodMap (CompletionsAt.restrict S)
    have hr_star (a : InfiniteAdeleRing E × 𝔸ᶠ[E]) : r (star a) = star (r a) :=
      Prod.ext rfl (CompletionsAt.restrict_star a.2)
    have hr_alg (x : E) : r (algebraMap E _ x) = algebraMap E _ x := Prod.ext rfl rfl
    refine ⟨fun i ↦ r (z i), ?_⟩
    simpa only [dotProduct, mulVec, map_sum, map_mul, Matrix.map_apply, Pi.star_apply, hr_star,
      hr_alg, map_one] using congrArg r hz
  let f (x y : n → E) : E := star x ⬝ᵥ K *ᵥ y
  have hf_star (x y : n → E) : star (f x y) = f y x := by
    simp only [f, dotProduct, mulVec, star_sum, star_mul', Pi.star_apply, star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hK.apply i j]
    ring
  have hreal (x : n → E) : f x x ∈ E⁺ :=
    (complexConj_eq_self_iff E (f x x)).1 (by rw [← star_eq_complexConj, hf_star])
  -- A value `p` of `K` over `E` that is totally positive.
  obtain ⟨y₀, hy₀⟩ := hzS ∅
  obtain ⟨u, hu_pos, -⟩ := CompletionsAt.exists_re_pos_and_valuation_eq_one ∅ K hy₀
  let p : E⁺ := ⟨f u u, hreal u⟩
  have hp : IsTotallyPositive p := isTotallyPositive_of_forall_re_pos hu_pos
  have hp0 : f u u ≠ 0 := fun h ↦ by
    simpa [f, h] using hu_pos (Classical.arbitrary _)
  -- A value `q` of `K` over `E` that is a unit wherever `p` is not.
  let S : Finset (HeightOneSpectrum (𝓞 E)) := (finite_setOfPred_valuation_ne_one hp0).toFinset
  obtain ⟨y₁, hy₁⟩ := hzS S
  obtain ⟨v, -, hv⟩ := CompletionsAt.exists_re_pos_and_valuation_eq_one S K hy₁
  let q : E⁺ := ⟨f v v, hreal v⟩
  have hpq (P : HeightOneSpectrum (𝓞 E⁺)) : P.valuation E⁺ p = 1 ∨ P.valuation E⁺ q = 1 := by
    obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) P.asIdeal
    let w : HeightOneSpectrum (𝓞 E) :=
      ⟨Q, hQ.isPrime, Ideal.ne_bot_of_mem_primesOver P.ne_bot ⟨hQ.isPrime, hQP⟩⟩
    have : w.asIdeal.LiesOver P.asIdeal := hQP
    by_cases hw : w.valuation E (f u u) = 1
    · exact .inl ((valuation_algebraMap_eq_one_iff_of_liesOver P w p).1 hw)
    · refine .inr ((valuation_algebraMap_eq_one_iff_of_liesOver P w q).1 (hv w (.inl ?_)))
      simpa [S] using hw
  -- The binary form `⟨p, f u v; f v u, q⟩` represents `1`.
  obtain ⟨x, y, hxy⟩ :=
    h₄.exists_hermitian_eq_one (f u v) hp (exists_sq_add_sq_or_of_isPrimitiveRoot h₄ h₇ hpq)
  refine ⟨x • u + y • v, ?_⟩
  have hexp : f (x • u + y • v) (x • u + y • v) = star x * x * f u u + star x * y * f u v +
      star y * x * star (f u v) + star y * y * f v v := by
    rw [hf_star]
    simp only [f, star_add, star_smul, add_dotProduct, dotProduct_add, mulVec_add, mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  simp only [star_eq_complexConj] at hexp
  exact hexp.trans hxy

end NumberField.IsCMField
