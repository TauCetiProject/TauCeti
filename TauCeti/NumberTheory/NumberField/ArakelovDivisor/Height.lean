/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.Projectivization
public import TauCeti.NumberTheory.Height.Arakelov.Basic
public import TauCeti.NumberTheory.NumberField.ArakelovDivisor.Basic
public import TauCeti.RingTheory.ClassGroup.ProjectiveLine

import TauCeti.NumberTheory.Height.Affine
import TauCeti.NumberTheory.Height.NumberField

/-!
# The Arakelov divisor of a point of projective space and its height

Let `x = (x_i)_i` be a nonzero tuple over a number field `K`, with point `[x]` of projective space,
and let `𝔟` be the fractional ideal of `𝓞 K` spanned by its coordinates. Pulling back `O(1)` along
`[x] : Spec 𝓞 K → ℙ` gives the invertible module `𝔟`, on which the linear form `ℓ` has norm
`|ℓ(x)|_v / max_i |x_i|_v` for the sup metric. This hermitian line is `O(D_x)` for the Arakelov
divisor
`D_x = (𝔟⁻¹, v ↦ mult(v) log max_i |x_i|_v)`
(`TauCeti.ArakelovDivisor.ofTuple`), and with the Fubini–Study metric
`|ℓ(x)|_v / (Σ_i |x_i|_v²)^{1/2}` it is `O(D_x^{FS})` for
`D_x^{FS} = (𝔟⁻¹, v ↦ (mult(v) / 2) log Σ_i |x_i|_v²)`
(`TauCeti.ArakelovDivisor.ofTupleFubiniStudy`). This identification with the pullback of `O(1)` is
informal motivation and is not formalized here: the results below are about `D_x` and `D_x^{FS}`.

Their Arakelov degrees are the two relative heights of the tuple: `deg^(D_x)` is Mathlib's
logarithmic height `Height.logHeight x` and `deg^(D_x^{FS})` is the Euclidean height
`TauCeti.arakelovLogHeight x`. The finite places contribute `log N(𝔟⁻¹)` to both heights
(`NumberField.absNorm_spanFinset_mul_finprod_finitePlace_eq_one`). Rescaling the tuple by
`c ∈ Kˣ` subtracts the principal divisor `(c)`, so the class of `D_x` in the compactified Picard
group depends only on the point `[x]` (`Projectivization.arakelovClass`). Its degree is the height
`Projectivization.logHeight [x]`, and its ideal class is the inverse of the ideal class `[𝔟]` of
the point (`Projectivization.idealClass`).

## Main definitions

* `TauCeti.ArakelovDivisor.ofTuple`: the Arakelov divisor `D_x` of a nonzero tuple, for the sup
  metric.
* `TauCeti.ArakelovDivisor.ofTupleFubiniStudy`: the Arakelov divisor `D_x^{FS}` of a nonzero
  tuple, for the Fubini–Study metric.
* `Projectivization.arakelovClass`: the class of `D_x` in the compactified Picard group, as a
  function of the point `[x]`.

## Main results

* `TauCeti.ArakelovDivisor.ofTuple_smul`: `D_{c x} = D_x - (c)`.
* `TauCeti.ArakelovDivisor.degree_ofTuple`: `deg^(D_x) = Height.logHeight x`.
* `TauCeti.ArakelovDivisor.degree_ofTupleFubiniStudy`: `deg^(D_x^{FS}) = arakelovLogHeight x`.
* `Projectivization.degree_arakelovClass`: the degree of the class of `[x]` is the logarithmic
  height of `[x]`.
* `Projectivization.toClassGroup_arakelovClass`: the ideal class of the class of `[x]` is the
  inverse of the ideal class of `[x]`.

## References

* G. Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Invent. Math. 73
  (1983), §3, Lemma 3 and its proof.
* P. Deligne, *Preuves des conjectures de Tate et de Shafarevitch*, Séminaire Bourbaki 616
  (1983/84), §1.7.
* L. Szpiro, *Degrés, intersections, hauteurs*, Astérisque 127 (1985), §1.2, Corollaire.
-/

public noncomputable section

open NumberField NumberField.InfinitePlace FractionalIdeal
open scoped nonZeroDivisors

namespace TauCeti.ArakelovDivisor

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

/-- The **Arakelov divisor of a nonzero tuple** `x` for the sup metric:
`D_x = (𝔟⁻¹, v ↦ mult(v) log max_i |x_i|_v)`, where `𝔟` is the fractional ideal spanned by the
coordinates of `x`. Its line `O(D_x)` is `𝔟` with the norms `|t|_v / max_i |x_i|_v`; informally,
this models `[x]^* O(1)` with the sup metric under `ℓ ↦ ℓ(x)`, an identification not formalized
here. -/
def ofTuple (x : ι → K) (hx : x ≠ 0) : ArakelovDivisor K where
  finitePart := (Units.mk0 (spanFinset (𝓞 K) Finset.univ x) (spanFinset_univ_ne_zero hx))⁻¹
  infinitePart v := v.mult * Real.log (⨆ i, v (x i))

/-- The **Arakelov divisor of a nonzero tuple** `x` for the Fubini–Study metric:
`D_x^{FS} = (𝔟⁻¹, v ↦ (mult(v) / 2) log Σ_i |x_i|_v²)`, where `𝔟` is the fractional ideal spanned
by the coordinates of `x`. Its line `O(D_x^{FS})` is `𝔟` with the norms
`|t|_v / (Σ_i |x_i|_v²)^{1/2}`; informally, this models `[x]^* O(1)` with the Fubini–Study
metric under `ℓ ↦ ℓ(x)`, an identification not formalized here. -/
def ofTupleFubiniStudy (x : ι → K) (hx : x ≠ 0) : ArakelovDivisor K where
  finitePart := (Units.mk0 (spanFinset (𝓞 K) Finset.univ x) (spanFinset_univ_ne_zero hx))⁻¹
  infinitePart v := v.mult / 2 * Real.log (∑ i, ‖v.embedding (x i)‖ ^ 2)

@[simp] theorem finitePart_ofTuple (x : ι → K) (hx : x ≠ 0) :
    (ofTuple x hx).finitePart =
      (Units.mk0 (spanFinset (𝓞 K) Finset.univ x) (spanFinset_univ_ne_zero hx))⁻¹ := (rfl)

@[simp] theorem infinitePart_ofTuple (x : ι → K) (hx : x ≠ 0) (v : InfinitePlace K) :
    (ofTuple x hx).infinitePart v = v.mult * Real.log (⨆ i, v (x i)) := (rfl)

@[simp] theorem finitePart_ofTupleFubiniStudy (x : ι → K) (hx : x ≠ 0) :
    (ofTupleFubiniStudy x hx).finitePart =
      (Units.mk0 (spanFinset (𝓞 K) Finset.univ x) (spanFinset_univ_ne_zero hx))⁻¹ := (rfl)

@[simp] theorem infinitePart_ofTupleFubiniStudy (x : ι → K) (hx : x ≠ 0) (v : InfinitePlace K) :
    (ofTupleFubiniStudy x hx).infinitePart v =
      v.mult / 2 * Real.log (∑ i, ‖v.embedding (x i)‖ ^ 2) := (rfl)

/-- The finite parts of `D_x^{FS}` and `D_x` agree: both are `𝔟⁻¹`. -/
theorem finitePart_ofTupleFubiniStudy_eq_finitePart_ofTuple (x : ι → K) (hx : x ≠ 0) :
    (ofTupleFubiniStudy x hx).finitePart = (ofTuple x hx).finitePart := (rfl)

/-- The norm of the finite part `𝔟⁻¹` of `D_x` is the finite part `∏_{v finite} max_i |x_i|_v` of
the height of `x`. -/
theorem absNorm_finitePart_ofTuple (x : ι → K) (hx : x ≠ 0) :
    (absNorm ((ofTuple x hx).finitePart : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) := by
  rw [finitePart_ofTuple, Units.val_inv_eq_inv_val, Units.val_mk0, map_inv₀, Rat.cast_inv,
    inv_eq_of_mul_eq_one_right (absNorm_spanFinset_mul_finprod_finitePlace_eq_one hx)]

omit [Fintype ι] in
private theorem finprod_finitePlace_iSup_ne_zero [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) ≠ 0 :=
  have := Fintype.ofFinite ι
  right_ne_zero_of_mul_eq_one (absNorm_spanFinset_mul_finprod_finitePlace_eq_one hx)

omit [NumberField K] in
private theorem sum_norm_embedding_sq_pos {x : ι → K} (hx : x ≠ 0) (v : InfinitePlace K) :
    0 < ∑ i, ‖v.embedding (x i)‖ ^ 2 :=
  Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) <| by
    simpa [sq_pos_iff, norm_pos_iff] using Function.ne_iff.mp hx

/-- **Rescaling a tuple subtracts a principal divisor**: `D_{c x} = D_x - (c)` for `c ∈ Kˣ`. -/
theorem ofTuple_smul (x : ι → K) (hx : x ≠ 0) (c : Kˣ) (hcx : (c : K) • x ≠ 0) :
    ofTuple ((c : K) • x) hcx = ofTuple x hx - principal K (Additive.ofMul c) := by
  ext1
  · rw [finitePart_ofTuple, finitePart_sub, finitePart_ofTuple, finitePart_principal, toMul_ofMul,
      div_eq_mul_inv, ← mul_inv, inv_inj]
    ext1
    simp [spanFinset_smul, mul_comm]
  · ext v
    have hc : 0 < v c := pos_iff.mpr c.ne_zero
    simp only [infinitePart_ofTuple, Pi.smul_apply, smul_eq_mul, map_mul, infinitePart_sub,
      Pi.sub_apply, infinitePart_principal, toMul_ofMul, ← Real.mul_iSup_of_nonneg hc.le,
      Real.log_mul hc.ne' (Height.iSup_apply_pos_iff.mpr hx).ne']
    ring

/-- **Rescaling a tuple subtracts a principal divisor**, for the Fubini–Study metric:
`D_{c x}^{FS} = D_x^{FS} - (c)` for `c ∈ Kˣ`. -/
theorem ofTupleFubiniStudy_smul (x : ι → K) (hx : x ≠ 0) (c : Kˣ) (hcx : (c : K) • x ≠ 0) :
    ofTupleFubiniStudy ((c : K) • x) hcx =
      ofTupleFubiniStudy x hx - principal K (Additive.ofMul c) := by
  ext1
  · simpa only [finitePart_sub, finitePart_ofTupleFubiniStudy_eq_finitePart_ofTuple] using
      congrArg finitePart (ofTuple_smul x hx c hcx)
  · ext v
    have hc : 0 < v c := pos_iff.mpr c.ne_zero
    have hsum : ∑ i, ‖v.embedding (((c : K) • x) i)‖ ^ 2 =
        v c ^ 2 * ∑ i, ‖v.embedding (x i)‖ ^ 2 := by
      simp [Finset.mul_sum, mul_pow, norm_embedding_eq]
    rw [infinitePart_ofTupleFubiniStudy, hsum,
      Real.log_mul (pow_pos hc 2).ne' (sum_norm_embedding_sq_pos hx v).ne', Real.log_pow]
    simp only [infinitePart_sub, Pi.sub_apply, infinitePart_ofTupleFubiniStudy,
      infinitePart_principal, toMul_ofMul]
    ring

/-- **The Arakelov degree of `D_x` is the height of `x`**:
`deg^(D_x) = Height.logHeight x`, the logarithm of Mathlib's relative multiplicative height. -/
@[simp]
theorem degree_ofTuple (x : ι → K) (hx : x ≠ 0) :
    degree K (ofTuple x hx) = Height.logHeight x := by
  rw [degree_apply, absNorm_finitePart_ofTuple, Height.logHeight_eq_log_mulHeight,
    mulHeight_eq hx]
  have hpos (v : InfinitePlace K) : (⨆ i, v (x i)) ^ v.mult ≠ 0 :=
    pow_ne_zero _ (Height.iSup_apply_pos_iff.mpr hx).ne'
  simp [Real.log_mul, Real.log_prod, Finset.prod_ne_zero_iff, hpos,
    finprod_finitePlace_iSup_ne_zero hx, add_comm]

/-- **The Arakelov degree of `D_x^{FS}` is the Euclidean height of `x`**:
`deg^(D_x^{FS}) = TauCeti.arakelovLogHeight x`. -/
@[simp]
theorem degree_ofTupleFubiniStudy (x : ι → K) (hx : x ≠ 0) :
    degree K (ofTupleFubiniStudy x hx) = arakelovLogHeight x := by
  -- `arakelovMulHeight_eq` sums over the `Fintype` instance `Fintype.ofFinite ι`.
  rw [degree_apply, finitePart_ofTupleFubiniStudy_eq_finitePart_ofTuple,
    absNorm_finitePart_ofTuple, arakelovLogHeight_eq_log_arakelovMulHeight,
    arakelovMulHeight_eq hx, Subsingleton.elim (Fintype.ofFinite ι) ‹_›]
  have hpos (v : InfinitePlace K) := sum_norm_embedding_sq_pos hx v
  have hne (v : InfinitePlace K) : (∑ i, ‖v.embedding (x i)‖ ^ 2) ^ ((v.mult : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (hpos v) _).ne'
  simp [Real.log_mul, Real.log_prod, Real.log_rpow, Finset.prod_ne_zero_iff, hpos, hne,
    finprod_finitePlace_iSup_ne_zero hx, add_comm]

end TauCeti.ArakelovDivisor

namespace Projectivization

open TauCeti
open scoped LinearAlgebra.Projectivization

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

/-- **The class of a point of projective space in the compactified Picard group**: the class of
the Arakelov divisor `D_x` of any representative `x` of the point, which does not depend on `x`
since `D_{c x} = D_x - (c)`. Informally, `D_x` models the pullback of `O(1)` with the sup metric;
that identification is not formalized here. -/
def arakelovClass (p : ℙ K (ι → K)) : ArakelovPicardGroup K :=
  p.lift (fun x ↦ ArakelovPicardGroup.mk K (ArakelovDivisor.ofTuple x.val x.property)) <| by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ t (rfl : x = t • y)
    have ht : t ≠ 0 := by
      rintro rfl
      exact hx (zero_smul K y)
    simpa using congrArg (ArakelovPicardGroup.mk K)
      (ArakelovDivisor.ofTuple_smul y hy (Units.mk0 t ht) hx)

/-- The class of the point `[x]` is the class of the Arakelov divisor `D_x`. -/
@[simp]
theorem arakelovClass_mk {x : ι → K} (hx : x ≠ 0) :
    (mk K x hx).arakelovClass = ArakelovPicardGroup.mk K (ArakelovDivisor.ofTuple x hx) :=
  Projectivization.lift_mk _ _ x hx

/-- **The degree of the class of a point is its height**: `deg^([D_x]) = h([x])`, the
logarithmic height `Projectivization.logHeight` of the point. -/
@[simp]
theorem degree_arakelovClass (p : ℙ K (ι → K)) :
    ArakelovPicardGroup.degree K p.arakelovClass = p.logHeight := by
  induction p with
  | h x hx => rw [arakelovClass_mk, ArakelovPicardGroup.degree_mk,
      ArakelovDivisor.degree_ofTuple, logHeight_mk]

/-- The ideal class of the class of a point `[x]` is the inverse of the ideal class `[𝔟]` of the
point, `𝔟` being the fractional ideal spanned by the coordinates of `x`. -/
@[simp]
theorem toClassGroup_arakelovClass (p : ℙ K (ι → K)) :
    ArakelovPicardGroup.toClassGroup K p.arakelovClass =
      Additive.ofMul (p.idealClass (𝓞 K))⁻¹ := by
  induction p with
  | h x hx => simp

end Projectivization
