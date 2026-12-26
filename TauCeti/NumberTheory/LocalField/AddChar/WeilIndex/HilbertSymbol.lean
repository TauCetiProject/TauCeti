/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HilbertSymbol.Basic
public import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex.Inv
public import TauCeti.NumberTheory.LocalField.QuadraticForm.Hasse
import TauCeti.Algebra.BigOperators.Finset.Pairs.MapProd
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.QuadraticForm.Matrix
import TauCeti.NumberTheory.HilbertSymbol.Binary
import TauCeti.NumberTheory.HilbertSymbol.Pfister
import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex.AnisotropicQuaternary
import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex.Diagonal
import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex.Scaling
import TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity

/-!
# The Weil index and the Hilbert symbol over a nonarchimedean local field

Let `K` be a nonarchimedean local field with `2 ≠ 0`, dyadic fields included, and `ψ` a nontrivial
continuous additive character of `K`. The **normalized Weil index** is
`γ(a, ψ) = γ_ψ(a x²) / γ_ψ(x²)` for `a ∈ Kˣ` (`AddChar.normalizedWeilIndex`). It fails to be a
character of `Kˣ` exactly by the Hilbert symbol: `γ(ab, ψ) = (a, b) γ(a, ψ) γ(b, ψ)`.

This identity says that the Weil index of `⟨1, -a, -b, ab⟩`, the norm form of the quaternion
algebra `ℍ[K,a,b]`, is `(a, b)`. If `(a, b) = 1` then `⟨1, -a⟩` is isometric to `⟨b, -ab⟩`, and the
two pairs of indices cancel. If `(a, b) = -1` the norm form is anisotropic, and its index is `-1`
by `AddChar.weilIndex_eq_neg_one_of_anisotropic`.

The other identities follow: `γ(a, ψ_b) = (a, b) γ(a, ψ)` for `ψ_b(x) = ψ(b x)`,
`γ(a, ψ)² = (-1, a)` and `γ(a, ψ)⁴ = 1`. For a nondegenerate form `Q` of dimension `d`,
discriminant `D` and local Hasse invariant `s(Q)`, `γ_ψ(Q) = γ(D, ψ) γ_ψ(x²)^d s(Q)`. Here `D` is
the product of the coefficients of a diagonalization, not the determinant of the full polar form.

The character here is the one that enters the index: in terms of the convention `η = ψ/2` of the
reference, `γ(a, η)` is `η.normalizedWeilIndex a`. The corresponding identities over `ℝ` are in
`TauCeti/Analysis/Fourier/WeilIndex/HilbertSymbol.lean`.

## Main definitions

* `AddChar.normalizedWeilIndex ψ a`: the normalized Weil index `γ(a, ψ)`.

## Main results

* `AddChar.normalizedWeilIndex_mul`: `γ(ab, ψ) = (a, b) γ(a, ψ) γ(b, ψ)`.
* `AddChar.normalizedWeilIndex_mulShift`: `γ(a, ψ_b) = (a, b) γ(a, ψ)`.
* `AddChar.normalizedWeilIndex_sq`, `AddChar.normalizedWeilIndex_pow_four`: `γ(a, ψ)² = (-1, a)`
  and `γ(a, ψ)⁴ = 1`.
* `AddChar.weilIndex_weightedSumSquares_eq_normalizedWeilIndex`: the determinant–Hasse formula for
  a diagonal form.
* `AddChar.weilIndex_eq_normalizedWeilIndex_mul_localHasse`: the same formula for any
  nondegenerate form, in terms of its discriminant and local Hasse invariant.

## References

* S. Kudla, *Notes on the local theta correspondence* (1996), I.4, Lemmas 4.1–4.2, pp. 17–18.
* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211,
  II.§§25–28.
-/

public section

open TauCeti

namespace AddChar

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- The **normalized Weil index** `γ(a, ψ) = γ_ψ(a x²) / γ_ψ(x²)` of `a ∈ Kˣ`. -/
noncomputable def normalizedWeilIndex (ψ : AddChar K Circle) (a : Kˣ) : ℂ :=
  ψ.weilIndex ((a : K) • QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0) /
    ψ.weilIndex (QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0)

/-- The normalized index is the quotient of the two unnormalized indices. -/
theorem normalizedWeilIndex_def (ψ : AddChar K Circle) (a : Kˣ) :
    ψ.normalizedWeilIndex a =
      ψ.weilIndex ((a : K) • QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0) /
        ψ.weilIndex (QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0) :=
  (rfl)

variable {ψ : AddChar K Circle}

/-- The one-dimensional indices `γ_ψ(a x²)`, `a ≠ 0`, have absolute value one. -/
private theorem norm_weilIndex_smul_proj (hψ : Continuous ψ) (h1 : ψ ≠ 1) (h2 : (2 : K) ≠ 0)
    {a : K} (ha : a ≠ 0) :
    ‖ψ.weilIndex (a • QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0)‖ = 1 := by
  refine norm_weilIndex hψ h1
    (LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mpr ?_)
  rw [QuadraticMap.det_toMatrix'_polarBilin_smul_proj_zero_zero]
  exact mul_ne_zero h2 ha

private theorem weilIndex_smul_proj_ne_zero (hψ : Continuous ψ) (h1 : ψ ≠ 1) (h2 : (2 : K) ≠ 0)
    {a : K} (ha : a ≠ 0) :
    ψ.weilIndex (a • QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0) ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_weilIndex_smul_proj hψ h1 h2 ha).symm ▸ one_ne_zero)

/-- Negating the coefficient inverts a one-dimensional index. -/
private theorem weilIndex_neg_smul_proj (hψ : Continuous ψ) (h1 : ψ ≠ 1) (a : K) :
    ψ.weilIndex (-a • QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0) =
      (ψ.weilIndex (a • QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0))⁻¹ := by
  rw [← weilIndex_neg_eq_inv hψ h1]
  congr 1
  ext x
  simp

/-- The index `γ_ψ(x²)` normalizing `AddChar.normalizedWeilIndex` is nonzero. -/
theorem weilIndex_proj_zero_zero_ne_zero (hψ : Continuous ψ) (h1 : ψ ≠ 1) (h2 : (2 : K) ≠ 0) :
    ψ.weilIndex (QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0) ≠ 0 := by
  simpa using weilIndex_smul_proj_ne_zero hψ h1 h2 one_ne_zero

/-- Multiplying the normalized index by its denominator recovers the unnormalized index. -/
theorem normalizedWeilIndex_mul_weilIndex (hψ : Continuous ψ) (h1 : ψ ≠ 1) (h2 : (2 : K) ≠ 0)
    (a : Kˣ) :
    ψ.normalizedWeilIndex a * ψ.weilIndex (QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0) =
      ψ.weilIndex ((a : K) • QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0) := by
  rw [normalizedWeilIndex_def, div_mul_cancel₀ _ (weilIndex_proj_zero_zero_ne_zero hψ h1 h2)]

/-- The normalized index of `1` is `1`. -/
@[simp]
theorem normalizedWeilIndex_one (hψ : Continuous ψ) (h1 : ψ ≠ 1) (h2 : (2 : K) ≠ 0) :
    ψ.normalizedWeilIndex 1 = 1 := by
  rw [normalizedWeilIndex_def, Units.val_one, one_smul,
    div_self (weilIndex_proj_zero_zero_ne_zero hψ h1 h2)]

/-- The normalized Weil index has absolute value one. -/
@[simp]
theorem norm_normalizedWeilIndex (hψ : Continuous ψ) (h1 : ψ ≠ 1) (h2 : (2 : K) ≠ 0) (a : Kˣ) :
    ‖ψ.normalizedWeilIndex a‖ = 1 := by
  have h := norm_weilIndex_smul_proj hψ h1 h2 (one_ne_zero (α := K))
  rw [one_smul] at h
  rw [normalizedWeilIndex_def, norm_div, norm_weilIndex_smul_proj hψ h1 h2 a.ne_zero, h, div_one]

/-- **The Weil index of a quaternion norm form is the Hilbert symbol**:
`γ_ψ(⟨1, -a, -b, ab⟩) = (a, b)`. -/
theorem weilIndex_weightedSumSquares_one_neg_neg_mul (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (h2 : (2 : K) ≠ 0) (a b : Kˣ) :
    ψ.weilIndex (QuadraticMap.weightedSumSquares K ![1, -(a : K), -(b : K), (a * b : K)]) =
      ((hilbertSymbol a b : ℤ) : ℂ) := by
  have : Invertible (2 : K) := invertibleOfNonzero h2
  rcases Int.units_eq_one_or (hilbertSymbol a b) with hab | hab
  · -- `⟨1, -a⟩ ≃ ⟨b, -ab⟩`, so the four indices cancel in pairs.
    obtain ⟨e⟩ := (equivalent_binary_one_neg_iff_hilbertSymbol_eq_one b a).mpr hab
    have h := weilIndex_eq_of_isometryEquiv hψ h1 e
    simp only [weilIndex_weightedSumSquares hψ h1, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, weilIndex_neg_smul_proj hψ h1] at h
    have hb := weilIndex_smul_proj_ne_zero hψ h1 h2 b.ne_zero
    have hba := weilIndex_smul_proj_ne_zero hψ h1 h2 (mul_ne_zero b.ne_zero a.ne_zero)
    rw [weilIndex_weightedSumSquares hψ h1, Fin.prod_univ_four, hab]
    simp only [Matrix.cons_val, weilIndex_neg_smul_proj hψ h1, mul_comm (a : K) b]
    rw [h]
    field_simp
    simp
  · -- The norm form of a division algebra is anisotropic.
    have h := (anisotropic_pfisterFormClass_two_iff_hilbertSymbol_eq_neg_one a b).mpr hab
    rw [pfisterFormClass_two, RegularFormClass.anisotropic_mk,
      presentedForm_eq_weightedSumSquares_coe] at h
    have hw : (fun i ↦ ((![1, -a, -b, a * b] : Fin 4 → Kˣ) i : K)) =
        ![1, -(a : K), -(b : K), (a * b : K)] := by
      ext i
      fin_cases i <;> simp
    rw [hw] at h
    rw [weilIndex_eq_neg_one_of_anisotropic hψ h1 h2 (Fintype.card_fin 4) h, hab]
    simp

/-- **Hilbert-symbol multiplication law** for the normalized Weil index:
`γ(ab, ψ) = (a, b) γ(a, ψ) γ(b, ψ)`. -/
theorem normalizedWeilIndex_mul (hψ : Continuous ψ) (h1 : ψ ≠ 1) (h2 : (2 : K) ≠ 0) (a b : Kˣ) :
    ψ.normalizedWeilIndex (a * b) =
      ((hilbertSymbol a b : ℤ) : ℂ) * ψ.normalizedWeilIndex a * ψ.normalizedWeilIndex b := by
  have h := weilIndex_weightedSumSquares_one_neg_neg_mul hψ h1 h2 a b
  have ha := weilIndex_smul_proj_ne_zero hψ h1 h2 a.ne_zero
  have hb := weilIndex_smul_proj_ne_zero hψ h1 h2 b.ne_zero
  have h0 := weilIndex_proj_zero_zero_ne_zero hψ h1 h2
  rw [weilIndex_weightedSumSquares hψ h1, Fin.prod_univ_four] at h
  simp only [Matrix.cons_val, one_smul, weilIndex_neg_smul_proj hψ h1] at h
  rw [normalizedWeilIndex_def, normalizedWeilIndex_def, normalizedWeilIndex_def, ← h, Units.val_mul]
  field_simp

/-- **Change of character**: replacing `ψ` by `x ↦ ψ (b x)` multiplies the normalized index of `a`
by `(a, b)`. -/
theorem normalizedWeilIndex_mulShift (hψ : Continuous ψ) (h1 : ψ ≠ 1) (h2 : (2 : K) ≠ 0)
    (a b : Kˣ) :
    (ψ.mulShift (b : K)).normalizedWeilIndex a =
      ((hilbertSymbol a b : ℤ) : ℂ) * ψ.normalizedWeilIndex a := by
  have hb := weilIndex_smul_proj_ne_zero hψ h1 h2 b.ne_zero
  have h0 := weilIndex_proj_zero_zero_ne_zero hψ h1 h2
  have h := normalizedWeilIndex_mul hψ h1 h2 a b
  rw [normalizedWeilIndex_def ψ (a * b), normalizedWeilIndex_def ψ b, Units.val_mul,
    mul_comm (a : K)] at h
  rw [normalizedWeilIndex_def (ψ.mulShift (b : K)), weilIndex_mulShift hψ h1,
    weilIndex_mulShift hψ h1, smul_smul]
  field_simp at h ⊢
  linear_combination h

/-- The normalized index depends only on the square class of its argument. -/
@[simp]
theorem normalizedWeilIndex_mul_sq (hψ : Continuous ψ) (h1 : ψ ≠ 1) (a b : Kˣ) :
    ψ.normalizedWeilIndex (a * b ^ 2) = ψ.normalizedWeilIndex a := by
  rw [normalizedWeilIndex_def, normalizedWeilIndex_def]
  congr 1
  rw [← weilIndex_comp_linearEquiv
    (Q := (a : K) • QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0)
    hψ h1 (LinearEquiv.smulOfUnit b)]
  congr 1
  ext x
  simp [LinearEquiv.smulOfUnit_apply]
  ring

/-- The square of the normalized index is the Hilbert symbol `(-1, a)`. -/
@[simp]
theorem normalizedWeilIndex_sq (hψ : Continuous ψ) (h1 : ψ ≠ 1) (h2 : (2 : K) ≠ 0) (a : Kˣ) :
    ψ.normalizedWeilIndex a ^ 2 = ((hilbertSymbol (-1) a : ℤ) : ℂ) := by
  have : Invertible (2 : K) := invertibleOfNonzero h2
  have h := normalizedWeilIndex_mul hψ h1 h2 a a
  have h' := normalizedWeilIndex_mul_sq hψ h1 1 a
  rw [one_mul, sq, normalizedWeilIndex_one hψ h1 h2] at h'
  rw [h', hilbertSymbol_self, hilbertSymbol_comm] at h
  rcases Int.units_eq_one_or (hilbertSymbol (-1) a) with hs | hs <;> rw [hs] at h ⊢ <;>
    push_cast at h ⊢
  · linear_combination -h
  · linear_combination h

/-- The normalized Weil index is a fourth root of unity. -/
@[simp]
theorem normalizedWeilIndex_pow_four (hψ : Continuous ψ) (h1 : ψ ≠ 1) (h2 : (2 : K) ≠ 0)
    (a : Kˣ) : ψ.normalizedWeilIndex a ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, normalizedWeilIndex_sq hψ h1 h2]
  rcases Int.units_eq_one_or (hilbertSymbol (-1) a) with hs | hs <;> simp [hs]

/-- **The determinant–Hasse formula** for a diagonal form: the index of `∑ aᵢ xᵢ²` is the
normalized index of `∏ aᵢ`, times the `dimension`-th power of `γ_ψ(x²)`, times the Hasse product
`∏ᵢ<ⱼ (aᵢ, aⱼ)`. The determinant here is the product of the coefficients, rather than that of the
full polar form. -/
theorem weilIndex_weightedSumSquares_eq_normalizedWeilIndex (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (h2 : (2 : K) ≠ 0) {ι : Type*} [Fintype ι] [LinearOrder ι] (a : ι → Kˣ) :
    ψ.weilIndex (QuadraticMap.weightedSumSquares K fun i ↦ (a i : K)) =
      ψ.normalizedWeilIndex (∏ i, a i) *
        ψ.weilIndex (QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0) ^ Fintype.card ι *
        ∏ i, ∏ j with i < j, ((hilbertSymbol (a i) (a j) : ℤ) : ℂ) := by
  have : Invertible (2 : K) := invertibleOfNonzero h2
  have h := Finset.map_prod_eq_prod_mul_prod_prod_lt (f := ψ.normalizedWeilIndex)
    (σ := fun a b ↦ ((hilbertSymbol a b : ℤ) : ℂ)) (normalizedWeilIndex_one hψ h1 h2)
    (normalizedWeilIndex_mul hψ h1 h2) (fun b ↦ by simp)
    (fun a a' b ↦ by simp [hilbertSymbol_mul_left h2]) Finset.univ a
  -- The Hasse product is a sign, so its square is `1`.
  have hsign : (∏ i, ∏ j with i < j, ((hilbertSymbol (a i) (a j) : ℤ) : ℂ)) ^ 2 = 1 := by
    simp_rw [← Finset.prod_pow, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]
    simp
  rw [h, weilIndex_weightedSumSquares hψ h1]
  simp_rw [← normalizedWeilIndex_mul_weilIndex hψ h1 h2]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  linear_combination -(∏ i, ψ.normalizedWeilIndex (a i)) *
    ψ.weilIndex (QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0) ^ Fintype.card ι * hsign

/-- **The determinant–Hasse formula**: a nondegenerate quadratic form `Q` of dimension `d` over `K`
whose discriminant is the square class of `D` has Weil index `γ(D, ψ) γ_ψ(x²)^d s(Q)`, for `s(Q)`
its local Hasse invariant. -/
theorem weilIndex_eq_normalizedWeilIndex_mul_localHasse [Invertible (2 : K)] (hψ : Continuous ψ)
    (h1 : ψ ≠ 1) {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : QuadraticForm K (ι → K)}
    (hQ : Q.Nondegenerate) {D : Kˣ}
    (hD : squareClass D = RegularFormClass.discr (formClass Q hQ)) :
    ψ.weilIndex Q = ψ.normalizedWeilIndex D *
      ψ.weilIndex (QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0) ^ Fintype.card ι *
      ((RegularFormClass.localHasse (formClass Q hQ) : ℤ) : ℂ) := by
  obtain ⟨⟨n, w⟩, hp⟩ := exists_presentedForm_equivalent Q hQ
  rw [presentedForm_eq_weightedSumSquares_coe] at hp
  have hs := RegularFormClass.localHasse_formClass Q hQ w hp
  have hdisc := discr_formClass Q hQ ⟨n, w⟩ (by rwa [presentedForm_eq_weightedSumSquares_coe])
  -- The discriminant determines the product of the coefficients up to a square.
  rw [hdisc, squareClass_eq_iff_isSquare_mul] at hD
  obtain ⟨r, hr : D * ∏ i, w i = r * r⟩ := hD
  have hDw : D = (∏ i, w i) * (r * (∏ i, w i)⁻¹) ^ 2 := by
    rw [mul_pow, sq r, ← hr]
    generalize ∏ i, w i = p
    ext
    push_cast
    field_simp
  obtain ⟨e⟩ := hp
  have hcard : Fintype.card ι = n := by simpa using e.toLinearEquiv.finrank_eq
  rw [weilIndex_eq_of_isometryEquiv hψ h1 e,
    weilIndex_weightedSumSquares_eq_normalizedWeilIndex hψ h1 (Invertible.ne_zero 2), hs, hDw,
    normalizedWeilIndex_mul_sq hψ h1, Fintype.card_fin, hcard]
  push_cast
  simp [Finset.filter_lt_eq_Ioi]

end AddChar
