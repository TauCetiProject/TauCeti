/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt
public import TauCeti.NumberTheory.NumberField.TotallyPositive
import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.Quadratic
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.GaloisAction
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisDescent
import TauCeti.NumberTheory.QuadraticForm.Global.QuinaryIsotropy

/-!
# The Hasse principle for representing `1` by a hermitian form over a CM field

Let `E` be a CM field and `K` a hermitian matrix over `E`, not necessarily invertible.
If `K` represents `1` over the adeles of `E`, that is `z* K z = 1` for a vector `z` over
`𝔸_∞ × 𝔸_f`, then `K` represents `1` over `E`
(`NumberField.IsCMField.exists_star_dotProduct_mulVec_eq_one`). No root of unity in `E` is
assumed.

The proof takes a vector `u` over `E` whose value `p = u* K u` is totally positive
(`NumberField.IsCMField.CompletionsAt.exists_re_pos_and_valuation_eq_one_of_adele`). If the
orthogonal complement of `u` carries a vector `v` with `q = v* K v ≠ 0`, the binary form
`⟨p, q⟩` represents `1`: writing `E = E⁺ ⊕ E⁺ θ` with `conj θ = -θ`, the quinary form
`⟨-1, p, p δ, q, q δ⟩` over `E⁺`, `δ = -θ²`, is isotropic by the Hasse–Minkowski theorem
(`QuadraticForm.not_anisotropic_weightedSumSquares_neg_one_five_of_isTotallyPositive`), so
`⟨p, p δ, q, q δ⟩` represents `1` (`TauCeti.not_anisotropic_presentedForm_succ_iff`). Otherwise
`p K = (K u)(K u)*` (`Matrix.smul_eq_vecMulVec_of_forall`), so `z` gives a finite adele `t` with
`conj t * t = p`. The finite adeles `a = (t + conj t) / 2` and `b = (t - conj t) / (2θ)` are fixed
by conjugation, so they come from finite adeles of `E⁺`
(`TauCeti.GlobalNumberFields.mem_range_finiteAdeleExtension_iff`), and `p = a² - θ² b²`. The
quadratic Hasse norm theorem over `E⁺`
(`TauCeti.ClassFieldTheory.exists_sq_sub_mul_sq_iff_forall_completion`) then makes `p` a norm
`z₀ conj z₀` from `E`, and `z₀⁻¹ u` has value `1`.

## Main results

* `NumberField.IsCMField.exists_mul_complexConj_add_mul_complexConj_eq_one`: over a CM field `E`,
  for `p` totally positive and `q ≠ 0` in `E⁺`, `p * conj x * x + q * conj y * y = 1` has a
  solution in `E`.
* `NumberField.IsCMField.exists_star_dotProduct_mulVec_eq_one`: **the Hasse principle for
  representing `1`** by a hermitian matrix over a CM field.

## Provenance

The statement of `NumberField.IsCMField.exists_star_dotProduct_mulVec_eq_one` is that of
`New.Core.exists_form_eq_one` in
[grh-lean’s Landherr file at `72fead1`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Landherr.lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC), where the field contains a primitive `5040`-th root
of unity. The totally positive value and the overall shape of the proof follow the proof there; the
steps through the Hasse–Minkowski theorem and the Hasse norm theorem are new.

## References

* W. Landherr, *Äquivalenz Hermitescher Formen über einem beliebigen algebraischen Zahlkörper*,
  Abh. Math. Sem. Univ. Hamburg 11 (1936), 245–248.
-/

public section

open IsDedekindDomain Matrix NumberField
open scoped NumberField.AdeleRing

namespace NumberField

namespace IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

local notation3 "E⁺" => maximalRealSubfield E

/-- **A binary diagonal hermitian form with a totally positive coefficient represents `1`.** Let
`E` be a CM field, `p` totally positive and `q ≠ 0` in `E⁺`. Then
`p * conj x * x + q * conj y * y = 1` for some `x, y ∈ E`. -/
theorem exists_mul_complexConj_add_mul_complexConj_eq_one {p q : E⁺} (hp : IsTotallyPositive p)
    (hq : q ≠ 0) :
    ∃ x y : E, (p : E) * (complexConj E x * x) + q * (complexConj E y * y) = 1 := by
  obtain ⟨θ, hθ0, hθ⟩ := TauCeti.NumberField.IsCMField.exists_ne_zero_complexConj_eq_neg (K := E)
  let δ : E⁺ := ⟨-θ ^ 2, by rw [← complexConj_eq_self_iff]; simp [hθ]⟩
  have hδ : δ ≠ 0 := fun h ↦ hθ0 (by simpa [δ] using congrArg ((↑) : E⁺ → E) h)
  have hp0 : p ≠ 0 := IsTotallyPositive.ne_zero hp
  -- `⟨-1, p, p δ, q, q δ⟩` is isotropic, so `⟨p, p δ, q, q δ⟩` represents `1`.
  let w : Fin 5 → E⁺ˣ := ![-1, Units.mk0 p hp0, Units.mk0 (p * δ) (mul_ne_zero hp0 hδ),
    Units.mk0 q hq, Units.mk0 (q * δ) (mul_ne_zero hq hδ)]
  have hw : TauCeti.presentedForm ⟨5, w⟩ =
      QuadraticMap.weightedSumSquares E⁺ ![-1, p, p * δ, q, q * δ] := by
    ext x
    rw [TauCeti.presentedForm_apply]
    simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_five, w]
  have : Invertible (2 : E⁺) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := (QuadraticMap.represents_iff _ _).1 (QuadraticMap.mem_unitValueSet.1
    ((TauCeti.not_anisotropic_presentedForm_succ_iff w).1
      (hw ▸ QuadraticForm.not_anisotropic_weightedSumSquares_neg_one_five_of_isTotallyPositive hp
        (p * δ) q (q * δ))))
  rw [TauCeti.presentedForm_apply] at hv
  simp only [Units.mk0_mul, cons_val_succ, Fin.sum_univ_four, Fin.isValue, cons_val_zero,
    Units.val_mk0, cons_val_one, Units.val_mul, cons_val, neg_neg, Units.val_one, w] at hv
  -- `x = v₀ + v₁ θ` and `y = v₂ + v₃ θ` have `conj x * x = v₀² + δ v₁²` and
  -- `conj y * y = v₂² + δ v₃²`.
  refine ⟨v 0 + v 1 * θ, v 2 + v 3 * θ, ?_⟩
  have := congrArg ((↑) : E⁺ → E) hv
  simp only [Subfield.coe_add, Subfield.coe_mul, Subfield.coe_one] at this
  simp only [map_add, map_mul, hθ, (complexConj_eq_self_iff E _).2 (Subtype.prop _)]
  linear_combination this

section Hermitian

variable {n : Type*} [Fintype n]

/-- **The binary case.** Let `E` be a CM field and `K` a hermitian matrix over `E`. If
`u* K u = p` is totally positive, `u* K v = 0` and `v* K v ≠ 0`, then `K` represents `1` on the
span of `u` and `v`: `(x u + y v)* K (x u + y v) = 1` for some `x, y ∈ E`. -/
private theorem exists_star_smul_add_smul_dotProduct_mulVec_eq_one {K : Matrix n n E}
    (hK : K.IsHermitian) {p : E⁺} (hp : IsTotallyPositive p) {u v : n → E}
    (hu : star u ⬝ᵥ K *ᵥ u = p)
    (huv : star u ⬝ᵥ K *ᵥ v = 0) (hv : star v ⬝ᵥ K *ᵥ v ≠ 0) :
    ∃ x y : E, star (x • u + y • v) ⬝ᵥ K *ᵥ (x • u + y • v) = 1 := by
  have hvu : star v ⬝ᵥ K *ᵥ u = 0 := by
    rw [← hK.star_dotProduct_mulVec_comm, huv, star_zero]
  let q : E⁺ := ⟨star v ⬝ᵥ K *ᵥ v, (complexConj_eq_self_iff E _).1
    (by rw [← star_eq_complexConj, hK.star_dotProduct_mulVec_comm])⟩
  obtain ⟨x, y, hxy⟩ := exists_mul_complexConj_add_mul_complexConj_eq_one hp (q := q)
    fun h0 ↦ hv (congrArg Subtype.val h0)
  refine ⟨x, y, ?_⟩
  rw [K.star_add_smul_dotProduct_mulVec_add_smul]
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, star_smul, smul_eq_mul, hu, huv, hvu,
    star_eq_complexConj]
  linear_combination hxy

end Hermitian

end IsCMField

namespace IsCMField

open TauCeti.GlobalNumberFields

section Adelic

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]

local notation3 "E⁺" => maximalRealSubfield E

/-- At a finite place `v` of `E⁺`, an element `p = conj t * t` of `E⁺`, for a finite adele `t` of
`E`, is a value of `x² - θ² y²` over the completion `E⁺_v`, where `conj θ = -θ ≠ 0`: the finite
adeles `(t + conj t) / 2` and `(t - conj t) / (2θ)` are fixed by conjugation, so they come from
finite adeles of `E⁺`. -/
private theorem exists_eq_sq_sub_mul_sq_adicCompletion {θ : E} (hθ : complexConj E θ = -θ)
    (hθ0 : θ ≠ 0) {p d : E⁺} (hd : (d : E) = θ ^ 2) {t : 𝔸ᶠ[E]}
    (ht : algebraMap E 𝔸ᶠ[E] p = star t * t) (v : HeightOneSpectrum (𝓞 E⁺)) :
    ∃ x y : v.adicCompletion E⁺, algebraMap E⁺ (v.adicCompletion E⁺) p =
      x ^ 2 - algebraMap E⁺ (v.adicCompletion E⁺) d * y ^ 2 := by
  set A := algebraMap E 𝔸ᶠ[E] 2⁻¹
  set C := algebraMap E 𝔸ᶠ[E] (2 * θ)⁻¹
  have hA : star A = A := by
    rw [← FiniteAdeleRing.algebraMap_complexConj]
    simp [A, map_ofNat]
  have hC : star C = -C := by
    rw [← FiniteAdeleRing.algebraMap_complexConj, ← map_neg]
    simp [hθ, map_ofNat]
  have hdesc (x : 𝔸ᶠ[E]) (hx : star x = x) :
      ∃ y, finiteAdeleExtension (𝓞 E⁺) E⁺ (𝓞 E) E y = x :=
    (mem_range_finiteAdeleExtension_iff E⁺ E).2 fun σ ↦ by
      rcases eq_one_or_eq_complexConj σ with rfl | rfl
      · simp
      · simpa using hx
  obtain ⟨a, ha⟩ := hdesc (A * (t + star t)) (by simp [hA, add_comm])
  obtain ⟨b, hb⟩ := hdesc (C * (t - star t)) (by simp [hC]; ring)
  -- `p = a² - d b²` over the finite adeles of `E⁺`, as `conj t * t = A² (t + conj t)² - A² (t -
  -- conj t)²` and `θ² C² = A²`.
  have hab : algebraMap E⁺ 𝔸ᶠ[E⁺] p = a ^ 2 - algebraMap E⁺ 𝔸ᶠ[E⁺] d * b ^ 2 := by
    apply finiteAdeleExtension_injective E⁺ E
    rw [map_sub, map_mul, map_pow, map_pow, ha, hb, finiteAdeleExtension_algebraMap,
      finiteAdeleExtension_algebraMap, Algebra.algebraMap_ofSubsemiring_apply,
      Algebra.algebraMap_ofSubsemiring_apply, ht, hd]
    have hc : algebraMap E 𝔸ᶠ[E] (θ ^ 2) * C ^ 2 = A ^ 2 := by
      simp only [A, C, ← map_pow, ← map_mul]
      congr 1
      field_simp
    have h2 : A * 2 = 1 := by
      rw [← map_ofNat (algebraMap E 𝔸ᶠ[E]) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
    linear_combination (t - star t) ^ 2 * hc - t * star t * (A * 2 + 1) * h2
  -- Evaluation at `v` is a ring homomorphism, and the component at `v` of
  -- `algebraMap E⁺ 𝔸ᶠ[E⁺] x` is `algebraMap E⁺ E⁺_v x` by definition
  -- (`FiniteAdeleRing.algebraMap_apply`).
  exact ⟨a v, b v, congrArg (fun x : 𝔸ᶠ[E⁺] ↦ x v) hab⟩

/-- **A norm from the finite adeles is a norm from `E`.** Let `p ∈ E⁺` be totally positive. If
`p = conj t * t` for a finite adele `t` of `E`, then `p = z₀ * conj z₀` for some `z₀ ∈ E`. Writing
`E = E⁺(θ)` with `conj θ = -θ`, this is the quadratic Hasse norm theorem for `x² - θ² y²` over
`E⁺`, whose conditions at the infinite places hold by total positivity. -/
private theorem exists_mul_complexConj_eq_of_star_mul_self {p : E⁺} (hp : IsTotallyPositive p)
    {t : 𝔸ᶠ[E]} (ht : algebraMap E 𝔸ᶠ[E] p = star t * t) :
    ∃ z₀ : E, z₀ * complexConj E z₀ = p := by
  obtain ⟨θ, hθ0, hθ⟩ := TauCeti.NumberField.IsCMField.exists_ne_zero_complexConj_eq_neg (K := E)
  let d : E⁺ := ⟨θ ^ 2, by rw [← complexConj_eq_self_iff]; simp [hθ]⟩
  -- `d = θ²` is not a square in `E⁺`, as `θ ∉ E⁺`.
  have hd : ¬ IsSquare d := by
    rintro ⟨r, hr⟩
    have hr' : complexConj E (r : E) = r := (complexConj_eq_self_iff E _).2 r.property
    have h : θ ^ 2 = r * r := by simpa [d] using congrArg ((↑) : E⁺ → E) hr
    have h0 : (θ - r) * (θ + r) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h0 with h1 | h1
    · have h2 := congrArg (complexConj E) h1
      rw [map_sub, hθ, hr', map_zero] at h2
      exact hθ0 (by linear_combination (h1 - h2) / 2)
    · have h2 := congrArg (complexConj E) h1
      rw [map_add, hθ, hr', map_zero] at h2
      exact hθ0 (by linear_combination (h1 - h2) / 2)
  -- A solution of `p = x² - d y²` over `E⁺` gives `z₀ = x + y θ`.
  suffices ∃ x y : E⁺, (p : E⁺) = x ^ 2 - d * y ^ 2 by
    obtain ⟨x, y, hxy⟩ := this
    refine ⟨x + y * θ, ?_⟩
    have h := congrArg ((↑) : E⁺ → E) hxy
    simp only [d] at h
    push_cast at h
    simp only [map_add, map_mul, hθ, (complexConj_eq_self_iff E _).2 (Subtype.prop _)]
    linear_combination -h
  refine (TauCeti.ClassFieldTheory.exists_sq_sub_mul_sq_iff_forall_completion hd
    (Units.mk0 p hp.ne_zero)).2 ⟨exists_eq_sq_sub_mul_sq_adicCompletion hθ hθ0 rfl ht, fun w ↦ ?_⟩
  -- At a real place `p` is positive, hence a square; at a complex place every element is one.
  rcases w.isReal_or_isComplex with hw | hw
  · set e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
    have hpos : 0 < e (algebraMap E⁺ w.Completion p) := by
      rw [InfinitePlace.Completion.ringEquivRealOfIsReal_apply,
        InfinitePlace.Completion.extensionEmbeddingOfIsReal_algebraMap]
      exact isTotallyPositive_iff.mp hp w hw
    refine ⟨e.symm (Real.sqrt (e (algebraMap E⁺ w.Completion p))), 0, e.injective ?_⟩
    simp [Real.sq_sqrt hpos.le]
  · set e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (e (algebraMap E⁺ w.Completion p)) two_pos
    exact ⟨e.symm z, 0, e.injective (by simp [hz])⟩

/-- **The rank-one case.** Let `E` be a CM field, `p ∈ E⁺` totally positive, `r` a row vector and
`K` a matrix over `E` with `p K = r* r`. If `K` represents `1` over the adeles `𝔸_∞ × 𝔸_f` of `E`,
then `p` is a norm from `E`: `p = z₀ * conj z₀` for some `z₀ ∈ E`. -/
private theorem exists_mul_complexConj_eq_of_smul_eq_vecMulVec {p : E⁺}
    (hp : IsTotallyPositive p)
    {r : n → E} {K : Matrix n n E} (hK : (p : E) • K = vecMulVec (star r) r)
    {z : n → InfiniteAdeleRing E × 𝔸ᶠ[E]} (hz : star z ⬝ᵥ K.map (algebraMap E _) *ᵥ z = 1) :
    ∃ z₀ : E, z₀ * complexConj E z₀ = p := by
  -- `t = r z` has `conj t * t = p` over the adeles.
  set t := (fun i ↦ algebraMap E (InfiniteAdeleRing E × 𝔸ᶠ[E]) (r i)) ⬝ᵥ z
  have ht : algebraMap E (InfiniteAdeleRing E × 𝔸ᶠ[E]) p = star t * t := by
    rw [← mul_one (algebraMap E (InfiniteAdeleRing E × 𝔸ᶠ[E]) p), ← hz]
    simp only [t, dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, Finset.sum_mul, star_sum,
      star_mul', Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have h := congrArg (algebraMap E (InfiniteAdeleRing E × 𝔸ᶠ[E])) (congrFun₂ hK j i)
    simp only [Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, map_mul, Pi.star_apply,
      algebraMap_star_comm] at h
    linear_combination (star (z j) * z i) * h
  -- So its finite component `t₂` has `conj t₂ * t₂ = p`.
  have ht₂ : algebraMap E 𝔸ᶠ[E] p = star t.2 * t.2 := by
    simpa [Prod.algebraMap_apply] using congrArg Prod.snd ht
  exact exists_mul_complexConj_eq_of_star_mul_self hp ht₂

/-- **The rank-one case.** Let `E` be a CM field and `K` a square matrix over `E` with
`p (v* K v) = conj (u* K v) (u* K v)` for all `v`, where `p = u* K u` is totally positive. If `K`
represents `1` over the adeles of `E`, then `K` represents `1` on the line of `u`:
`(c u)* K (c u) = 1` for some `c ∈ E`. -/
private theorem exists_star_smul_dotProduct_mulVec_eq_one {K : Matrix n n E} {p : E⁺}
    (hp : IsTotallyPositive p) {u : n → E} (hu : star u ⬝ᵥ K *ᵥ u = p)
    (h : ∀ v, (p : E) * (star v ⬝ᵥ K *ᵥ v) =
      star (star u ⬝ᵥ K *ᵥ v) * (star u ⬝ᵥ K *ᵥ v))
    {z : n → InfiniteAdeleRing E × 𝔸ᶠ[E]} (hz : star z ⬝ᵥ K.map (algebraMap E _) *ᵥ z = 1) :
    ∃ c : E, star (c • u) ⬝ᵥ K *ᵥ (c • u) = 1 := by
  have hK' : (p : E) • K = vecMulVec (star (star u ᵥ* K)) (star u ᵥ* K) :=
    smul_eq_vecMulVec_of_forall (TauCeti.NumberField.IsCMField.exists_star_ne_self E) fun v ↦ by
      simpa [dotProduct_mulVec] using h v
  obtain ⟨z₀, hz₀⟩ := exists_mul_complexConj_eq_of_smul_eq_vecMulVec hp hK' hz
  have hz₀0 : z₀ ≠ 0 := by
    rintro rfl
    exact IsTotallyPositive.ne_zero hp (Subtype.ext (by simpa using hz₀.symm))
  refine ⟨z₀⁻¹, ?_⟩
  have : complexConj E z₀ ≠ 0 := by simpa using hz₀0
  simp only [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hu, ← hz₀,
    star_eq_complexConj, map_inv₀]
  field_simp

/-- **The Hasse principle for representing `1`.** Let `E` be a CM field and `K` a hermitian matrix
over `E`, not necessarily invertible. If `z* K z = 1` for a vector `z` over the adeles
`𝔸_∞ × 𝔸_f` of `E`, then `u* K u = 1` for a vector `u` over `E`. -/
theorem exists_star_dotProduct_mulVec_eq_one {K : Matrix n n E} (hK : K.IsHermitian)
    {z : n → InfiniteAdeleRing E × 𝔸ᶠ[E]} (hz : star z ⬝ᵥ K.map (algebraMap E _) *ᵥ z = 1) :
    ∃ u : n → E, star u ⬝ᵥ K *ᵥ u = 1 := by
  let f (x y : n → E) : E := star x ⬝ᵥ K *ᵥ y
  -- A value `p = f u u` of `K` over `E` that is totally positive.
  obtain ⟨u, hu_pos, -⟩ := CompletionsAt.exists_re_pos_and_valuation_eq_one_of_adele ∅ K hz
  let p : E⁺ := ⟨f u u, (complexConj_eq_self_iff E _).1
    (by rw [← star_eq_complexConj, hK.star_dotProduct_mulVec_comm])⟩
  have hp : IsTotallyPositive p := IsTotallyPositive.of_forall_re_pos (L := E) hu_pos
  have hp0 : f u u ≠ 0 := fun h0 ↦ IsTotallyPositive.ne_zero hp (Subtype.ext h0)
  -- The projection `w v = v - c v • u`, `c v = f u v / f u u`, of `v` to `u⊥`.
  have hperp (v : n → E) : f u (v - (f u v / f u u) • u) = 0 := by
    simp only [f, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    exact sub_eq_zero.2 (div_mul_cancel₀ _ hp0).symm
  by_cases h : ∃ v, f (v - (f u v / f u u) • u) (v - (f u v / f u u) • u) ≠ 0
  · obtain ⟨v, hv⟩ := h
    obtain ⟨x, y, hxy⟩ := exists_star_smul_add_smul_dotProduct_mulVec_eq_one hK hp rfl (hperp v) hv
    exact ⟨_, hxy⟩
  -- Otherwise `f v v = f (c v • u) (c v • u)` for every `v`.
  suffices hall : ∀ v, star u ⬝ᵥ K *ᵥ u * (star v ⬝ᵥ K *ᵥ v) =
      star (star u ⬝ᵥ K *ᵥ v) * (star u ⬝ᵥ K *ᵥ v) by
    obtain ⟨c, hc⟩ := exists_star_smul_dotProduct_mulVec_eq_one hp rfl hall hz
    exact ⟨_, hc⟩
  intro v
  simp only [not_exists, not_not] at h
  have hpu : star (star u ⬝ᵥ K *ᵥ u) = star u ⬝ᵥ K *ᵥ u := hK.star_dotProduct_mulVec_comm u u
  have hp0' : star u ⬝ᵥ K *ᵥ u ≠ 0 := hp0
  have h₁ := hperp v
  have h₂ := congrArg star h₁
  have h₃ := h v
  have e := K.star_add_smul_dotProduct_mulVec_add_smul (v - (f u v / f u u) • u) u (f u v / f u u)
  simp only [f, sub_add_cancel, star_zero, hK.star_dotProduct_mulVec_comm] at h₁ h₂ h₃ e ⊢
  rw [e, h₁, h₂, h₃, star_div₀, hpu]
  field_simp
  rw [hK.star_dotProduct_mulVec_comm]
  ring

end Adelic

end IsCMField

end NumberField
