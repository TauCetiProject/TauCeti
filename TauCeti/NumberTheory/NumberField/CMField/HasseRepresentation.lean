/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt
public import TauCeti.NumberTheory.NumberField.TotallyPositive
import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.FiniteIdele
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.LinearAlgebra.SesquilinearForm.Basic
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisDescent
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.LocalNorm
import TauCeti.NumberTheory.QuadraticForm.Global.AnisotropicPlaces
import TauCeti.NumberTheory.QuadraticForm.Global.Isotropy
import TauCeti.NumberTheory.QuadraticForm.Global.Signature

/-!
# The Hasse principle for representing `1` by a hermitian form over a CM field

Let `E` be a CM field and `K` a hermitian matrix over `E`, not necessarily invertible. If `K`
represents `1` over the adeles of `E`, that is `z* K z = 1` for a vector `z` over `𝔸_∞ × 𝔸_f`,
then `K` represents `1` over `E`
(`NumberField.IsCMField.exists_star_dotProduct_mulVec_eq_one_of_adele`).
No root of unity in `E` is assumed.

The proof takes a vector `u` over `E` whose value `p = u* K u` is totally positive
(`NumberField.IsCMField.CompletionsAt.exists_re_pos_and_valuation_eq_one_of_adele`). If the
orthogonal complement of `u` carries a vector `v` with `q = v* K v ≠ 0`, the binary form
`⟨p, q⟩` represents `1`: writing `E = E⁺ ⊕ E⁺ θ` with `conj θ = -θ`, the quinary form
`⟨-1, p, p δ, q, q δ⟩` over `E⁺`, `δ = -θ²`, is isotropic by the Hasse–Minkowski theorem, as it
is isotropic at every finite place by its rank and at every real place because `-1 < 0 < p`
(`NumberField.not_anisotropic_weightedSumSquares_five`), so `⟨p, p δ, q, q δ⟩` represents `1`
(`TauCeti.not_anisotropic_presentedForm_succ_iff`). Otherwise `p K = (K u)(K u)*`, so `z`
gives a finite idele `t` with `conj t * t = p`, and the cyclic Hasse norm theorem makes `p` a norm
`z₀ conj z₀` from `E`; then `z₀⁻¹ u` has value `1`.

`NumberField.IsCMField.exists_star_dotProduct_mulVec_eq_one` proves the same statement
for CM fields containing primitive fourth and seventh roots of unity, writing norms from `E` as
sums of two squares; here no root of unity is assumed. The field `E` lies in `Type`, as the
cyclic Hasse norm theorem
(`TauCeti.ClassFieldTheory.exists_norm_eq_and_isUnit_div_mul_finiteAdeleEquiv_eq`) is stated
there.

## Main results

* `Matrix.star_add_smul_dotProduct_mulVec_add_smul`: the expansion of `(x + b y)* K (x + b y)`.
* `NumberField.not_anisotropic_weightedSumSquares_five`: over a number field, the form
  `⟨-1, p, a, b, c⟩` with `p` totally positive is isotropic.
* `NumberField.IsCMField.exists_mul_complexConj_add_mul_complexConj_eq_one`: over a CM field `E`,
  for `p` totally positive and `q ≠ 0` in `E⁺`, `p * conj x * x + q * conj y * y = 1` has a
  solution in `E`.
* `NumberField.IsCMField.smul_eq_vecMulVec_of_forall`: a hermitian matrix whose values are those
  of a rank-one form is that form.
* `NumberField.IsCMField.exists_mul_complexConj_eq_of_smul_eq_vecMulVec`: if `p K = r* r` and `K`
  represents `1` over the adeles, then `p` is a norm from `E`.
* `NumberField.IsCMField.exists_star_dotProduct_mulVec_eq_one_of_adele`: **the Hasse principle for
  representing `1`** by a hermitian matrix over a CM field.

## References

* AdelicUnitaryGroupsAndAlgebraicModularForms §3.3 (b) of the ShortGRH roadmap.
* W. Landherr, *Äquivalenz Hermitescher Formen über einem beliebigen algebraischen Zahlkörper*,
  Abh. Math. Sem. Univ. Hamburg 11 (1936), 245–248.
-/

public section

open IsDedekindDomain Matrix NumberField
open scoped NumberField.AdeleRing

namespace Matrix

variable {R n : Type*} [CommRing R] [StarRing R] [Fintype n]

/-- The value of the sesquilinear form `v ↦ v* K v` at `x + b y`. -/
theorem star_add_smul_dotProduct_mulVec_add_smul (K : Matrix n n R) (x y : n → R) (b : R) :
    star (x + b • y) ⬝ᵥ K *ᵥ (x + b • y) = star x ⬝ᵥ K *ᵥ x + b * (star x ⬝ᵥ K *ᵥ y) +
      star b * (star y ⬝ᵥ K *ᵥ x) + star b * b * (star y ⬝ᵥ K *ᵥ y) := by
  simp only [star_add, star_smul, add_dotProduct, dotProduct_add, mulVec_add, mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

end Matrix

namespace NumberField

variable {F : Type*} [Field F] [NumberField F]

/-- **An isotropic quinary form.** Over a number field, the diagonal form `⟨-1, p, a, b, c⟩` with
`p` totally positive is isotropic: it has rank five, so it is isotropic at every finite place, and
at every real place it has the coefficients `-1 < 0` and `p > 0`. -/
theorem not_anisotropic_weightedSumSquares_five {p : F} (hp : IsTotallyPositive p) (a b c : F) :
    ¬ (QuadraticMap.weightedSumSquares F ![-1, p, a, b, c]).Anisotropic := by
  rw [QuadraticForm.not_anisotropic_iff_isLocallyIsotropic, QuadraticForm.isLocallyIsotropic_iff]
  refine ⟨fun v ↦ QuadraticForm.not_anisotropic_atFinitePlace_of_five_le_finrank _ (by simp) v,
    fun w ↦ ?_⟩
  rw [QuadraticForm.anisotropic_atRealPlace_weightedSumSquares_iff]
  rintro (h | h)
  · exact absurd (by simpa using h 0 : (1 : ℝ) < 0) (by norm_num)
  · exact ((isTotallyPositive_iff.1 hp) w.val w.property).not_gt (by simpa using h 1)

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
      (hw ▸ not_anisotropic_weightedSumSquares_five hp (p * δ) q (q * δ))))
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

/-- **Polarization.** Let `E` be a CM field, `K` a hermitian matrix over `E`, `c ∈ E` and `r` a
row vector over `E`. If `c (v* K v) = conj (r v) (r v)` for every vector `v`, then
`c K = r* r`. -/
theorem smul_eq_vecMulVec_of_forall {K : Matrix n n E} {c : E} {r : n → E}
    (h : ∀ v : n → E, c * (star v ⬝ᵥ K *ᵥ v) = star (r ⬝ᵥ v) * (r ⬝ᵥ v)) :
    c • K = vecMulVec (star r) r := by
  classical
  set M := c • K - vecMulVec (star r) r
  -- `g v w = v* M w` vanishes on the diagonal.
  have hdiag (v : n → E) : star v ⬝ᵥ M *ᵥ v = 0 := by
    have := h v
    simp only [M, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
      vecMulVec_mulVec, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at this ⊢
    rw [this, star_dotProduct, star_star, sub_self]
  -- so the sesquilinear form of `M` is zero, as conjugation is not the identity.
  obtain ⟨z, hz⟩ := TauCeti.NumberField.IsCMField.exists_star_ne_self E
  have hB := LinearMap.eq_zero_of_forall_apply_self_eq_zero (σ := starRingEnd E)
    (B := Matrix.toLinearMapₛₗ₂' E (starRingEnd E) (RingHom.id E) M)
    (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.2 (Ne.symm hz))) fun v ↦ by
      rw [Matrix.toLinearMapₛₗ₂'_apply', TauCeti.starRingEnd_comp_eq_star]
      exact hdiag v
  rw [← sub_eq_zero]
  exact (Matrix.toLinearMapₛₗ₂' E (starRingEnd E) (RingHom.id E)).injective (by rw [hB, map_zero])

end Hermitian


end IsCMField

namespace IsCMField

open TauCeti.GlobalNumberFields

section Adelic

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]

local notation3 "E⁺" => maximalRealSubfield E

/-- **The rank-one case.** Let `E` be a CM field, `p ∈ E⁺` totally positive, `r` a row vector and
`K` a matrix over `E` with `p K = r* r`. If `K` represents `1` over the adeles `𝔸_∞ × 𝔸_f` of `E`,
then `p` is a norm from `E`: `p = z₀ * conj z₀` for some `z₀ ∈ E`. -/
theorem exists_mul_complexConj_eq_of_smul_eq_vecMulVec {p : E⁺} (hp : IsTotallyPositive p)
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
  -- Its finite component `t₂` is a finite idele with norm `p`.
  set t₂ := t.2
  have ht₂ : algebraMap E 𝔸ᶠ[E] p = star t₂ * t₂ := by
    simpa [Prod.algebraMap_apply] using congrArg Prod.snd ht
  have hp0 : (p : E) ≠ 0 := by simpa using IsTotallyPositive.ne_zero hp
  have hu : IsUnit t₂ := IsUnit.of_mul_eq_one (star t₂ * algebraMap E 𝔸ᶠ[E] (p : E)⁻¹) (by
    rw [← mul_assoc, mul_comm t₂, ← ht₂, ← map_mul, mul_inv_cancel₀ hp0, map_one])
  have hk_fin : finiteAdeleNorm E⁺ E (hu.unit : 𝔸ᶠ[E]) = algebraMap E⁺ (𝔸ᶠ[E⁺]) p := by
    apply finiteAdeleExtension_injective E⁺ E
    rw [IsUnit.unit_spec, finiteAdeleExtension_finiteAdeleNorm_eq_mul_star,
      finiteAdeleExtension_algebraMap, mul_comm, ← ht₂]
    rfl
  obtain ⟨z₀, -, hz₀, -⟩ :=
    TauCeti.ClassFieldTheory.exists_norm_eq_and_isUnit_div_mul_finiteAdeleEquiv_eq
      (g := complexConj E) (fun σ ↦ by rw [zpowers_complexConj_eq_top]; trivial)
      (k := Units.mk0 p (by simpa using hp0)) hk_fin
      (isInfiniteLocalNorm_of_isTotallyPositive (L := E) (by simpa using hp))
  refine ⟨z₀, ?_⟩
  rw [← algebraMap_norm_eq_mul_complexConj, hz₀]
  rfl

/-- **The binary case.** Let `E` be a CM field and `K` a hermitian matrix over `E`. If
`u* K u = p` is totally positive, `u* K v = 0` and `v* K v ≠ 0`, then `K` represents `1` on the
span of `u` and `v`: `(x u + y v)* K (x u + y v) = 1` for some `x, y ∈ E`. -/
theorem exists_star_dotProduct_mulVec_eq_one_of_ne_zero {K : Matrix n n E} (hK : K.IsHermitian)
    {p : E⁺} (hp : IsTotallyPositive p) {u v : n → E} (hu : star u ⬝ᵥ K *ᵥ u = p)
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

/-- **The rank-one case.** Let `E` be a CM field and `K` a hermitian matrix over `E` with
`p (v* K v) = conj (u* K v) (u* K v)` for all `v`, where `p = u* K u` is totally positive. If `K`
represents `1` over the adeles of `E`, then `K` represents `1` on the line of `u`:
`(c u)* K (c u) = 1` for some `c ∈ E`. -/
theorem exists_star_dotProduct_mulVec_eq_one_of_forall {K : Matrix n n E} {p : E⁺}
    (hp : IsTotallyPositive p) {u : n → E} (hu : star u ⬝ᵥ K *ᵥ u = p)
    (h : ∀ v, (p : E) * (star v ⬝ᵥ K *ᵥ v) =
      star (star u ⬝ᵥ K *ᵥ v) * (star u ⬝ᵥ K *ᵥ v))
    {z : n → InfiniteAdeleRing E × 𝔸ᶠ[E]} (hz : star z ⬝ᵥ K.map (algebraMap E _) *ᵥ z = 1) :
    ∃ c : E, star (c • u) ⬝ᵥ K *ᵥ (c • u) = 1 := by
  have hK' : (p : E) • K = vecMulVec (star (star u ᵥ* K)) (star u ᵥ* K) :=
    smul_eq_vecMulVec_of_forall fun v ↦ by simpa [dotProduct_mulVec] using h v
  obtain ⟨z₀, hz₀⟩ := exists_mul_complexConj_eq_of_smul_eq_vecMulVec hp hK' hz
  have hz₀0 : z₀ ≠ 0 := by
    rintro rfl
    exact IsTotallyPositive.ne_zero hp (Subtype.ext (by simpa using hz₀.symm))
  refine ⟨z₀⁻¹, ?_⟩
  have : complexConj E z₀ ≠ 0 := by simpa using hz₀0
  simp only [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hu, ← hz₀,
    star_eq_complexConj, map_inv₀]
  field_simp

/-- **The Hasse principle for representing `1`.** Let `E` be a CM field and `K` a hermitian
matrix over `E`, not necessarily invertible. If `z* K z = 1` for a vector `z` over the adeles
`𝔸_∞ × 𝔸_f` of `E`, then `u* K u = 1` for a vector `u` over `E`. -/
theorem exists_star_dotProduct_mulVec_eq_one_of_adele {K : Matrix n n E} (hK : K.IsHermitian)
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
    obtain ⟨x, y, hxy⟩ := exists_star_dotProduct_mulVec_eq_one_of_ne_zero hK hp rfl (hperp v) hv
    exact ⟨_, hxy⟩
  -- Otherwise `f v v = f (c v • u) (c v • u)` for every `v`.
  suffices hall : ∀ v, star u ⬝ᵥ K *ᵥ u * (star v ⬝ᵥ K *ᵥ v) =
      star (star u ⬝ᵥ K *ᵥ v) * (star u ⬝ᵥ K *ᵥ v) by
    obtain ⟨c, hc⟩ := exists_star_dotProduct_mulVec_eq_one_of_forall hp rfl hall hz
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
