/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic

import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.OperatorJensen
import TauCeti.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.StarProjection

/-!
# Operator monotone and operator concave functions on a half-line

On an upper set `I` of `ℝ`, that is a half-line `[a, ∞)` or `(a, ∞)` (or `ℝ` itself),
operator monotonicity and operator concavity of a real function are tied together. A continuous
operator monotone function lowers under compression by an isometry, hence is operator concave by
Davis's criterion; conversely an operator concave function that is bounded below on `I` is
operator monotone. For continuous nonnegative functions on `[0, ∞)` the two notions coincide.
This is the bridge between the monotone and the convex theory used for the Bendat–Sherman
criterion, the operator monotone powers and the Kubo–Ando means.

Both directions need `I` to be an upper set: on `(-∞, 0)` the function `t ↦ -t⁻¹` is operator
monotone but strictly convex, and on `(-∞, 0]` the function `t ↦ -t` is operator concave and
nonnegative but decreasing. The converse also needs the lower bound: `t ↦ -t` is operator concave
on `[0, ∞)` but decreasing.

## Main results

* `TauCeti.IsOperatorMonotoneOn.conjTranspose_mul_cfc_mul_le`: if `f` is operator monotone and
  continuous on `I`, then `Vᴴ * cfc f A * V ≤ cfc f (Vᴴ * A * V)` for every isometry `V` and
  Hermitian `A` with spectrum in `I`.
* `TauCeti.IsOperatorMonotoneOn.isOperatorConcaveOn`: such an `f` is operator concave on `I`.
* `TauCeti.IsOperatorMonotoneOn.conjTranspose_mul_cfc_mul_le_of_conjTranspose_mul_self_le_one`:
  if moreover `0 ∈ I` and `0 ≤ f 0`, the compression inequality holds for every contraction.
* `TauCeti.IsOperatorConcaveOn.isOperatorMonotoneOn`: an operator concave function that is
  bounded below on `I` is operator monotone on `I`.
* `TauCeti.isOperatorMonotoneOn_iff_isOperatorConcaveOn`: for `f` continuous and bounded below on
  `I`, operator monotonicity and operator concavity on `I` are equivalent.

## The argument

Let `P = V * Vᴴ` be the range projection of the isometry `V`, let `c ≤ A ≤ d` with `c` the least
point of the spectrum of `A`, and let `X = Vᴴ * A * V`. For `ε > 0` the weighted pinching
inequality `A - c ≤ (1 + ε) • P (A - c) P + (1 + ε⁻¹) • (1 - P) (A - c) (1 - P)` bounds `A` by a
Hermitian `M` that acts on the range of `V` as `Z = X + ε • (X - c)` and on its orthogonal
complement as a scalar. Then `cfc f A ≤ cfc f M` by monotonicity, and compressing by `V` gives
`Vᴴ * cfc f A * V ≤ cfc f Z`, since `M * V = V * Z`. As `ε → 0`, `Z` decreases to `X` and
`cfc f Z → cfc f X` by continuity of `f`. Davis's criterion
`TauCeti.isOperatorConvexOn_iff_forall_cfc_conjTranspose_mul_mul_le`, applied to `-f`, turns the
compression inequality into operator concavity, and the Hansen–Pedersen inequality gives the
contraction form. This replaces the unitary dilation of a contraction in Bhatia's proof by the
range projection of an isometry.

For the converse, let `A ≤ B` and `0 < t ≤ 1`. Then `B = (1 - t) • A + t • D` with
`D = A + t⁻¹ • (B - A) ≥ A`, so concavity and the lower bound `b ≤ f` on `I` give
`(1 - t) • cfc f A + t • b ≤ cfc f B`; let `t → 0`.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997),
  Theorem V.2.5, p. 120.
* B. Simon, *Loewner's Theorem on Monotone Matrix Functions*, Grundlehren der mathematischen
  Wissenschaften 354, Springer (2019), Theorem 10.2, p. 108, and Theorem 10.8, p. 110.
* F. Hansen, G. K. Pedersen, *Jensen's inequality for operators and Löwner's theorem*, Math. Ann.
  **258** (1982), 229–241.
-/

public section

open Filter Matrix Set Topology
open scoped MatrixOrder ComplexOrder

namespace TauCeti

variable {f : ℝ → ℝ} {I : Set ℝ}
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A Hermitian matrix over a nonempty index type dominates a scalar from every set containing its
spectrum, namely its least eigenvalue. -/
private theorem exists_mem_algebraMap_le [Nonempty m] {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (hAI : spectrum ℝ A ⊆ I) : ∃ c ∈ I, algebraMap ℝ (Matrix m m ℂ) c ≤ A := by
  obtain ⟨c, hc, hmin⟩ := Set.exists_min_image _ id A.finite_real_spectrum
    (ContinuousFunctionalCalculus.spectrum_nonempty A hA.isSelfAdjoint)
  exact ⟨c, hAI hc, algebraMap_le_of_le_spectrum hmin hA.isSelfAdjoint⟩

/-- A Hermitian matrix dominating a scalar of an upper set `I` has its spectrum in `I`. -/
private theorem spectrum_subset_of_algebraMap_le (hI : IsUpperSet I) {c : ℝ} (hc : c ∈ I)
    {B : Matrix m m ℂ} (hB : B.IsHermitian) (h : algebraMap ℝ (Matrix m m ℂ) c ≤ B) :
    spectrum ℝ B ⊆ I := fun x hx ↦
  hI ((algebraMap_le_iff_le_spectrum hB.isSelfAdjoint).1 h x hx) hc

/-- The weighted pinching bound: for `0 ≤ A`, a Hermitian `P` and `ε > 0`,
`A ≤ (1 + ε) • (P * A * P) + (1 + ε⁻¹) • ((1 - P) * A * (1 - P))`. -/
private theorem le_smul_mul_mul_add_smul_mul_mul {A P : Matrix m m ℂ} (hA : 0 ≤ A)
    (hP : Pᴴ = P) {ε : ℝ} (hε : 0 < ε) :
    A ≤ (1 + ε) • (P * A * P) + (1 + ε⁻¹) • ((1 - P) * A * (1 - P)) := by
  set R : Matrix m m ℂ := ε • P - (1 - P) with hR_def
  have hR : Rᴴ = R := by
    simp [hR_def, conjTranspose_sub, conjTranspose_smul, hP]
  have h0 : 0 ≤ ε⁻¹ • (Rᴴ * A * R) := by
    refine smul_nonneg (inv_nonneg.2 hε.le) ?_
    simpa using R.conjTranspose_mul_mul_le_conjTranspose_mul_mul hA
  rw [← sub_nonneg]
  convert h0 using 1
  rw [hR, hR_def]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_sub, smul_smul]
  match_scalars <;> field_simp <;> ring

/-- The block bound behind the compression inequality. For an isometry `V` with range projection
`P = V * Vᴴ`, a Hermitian `A` with `c ≤ A ≤ d`, its compression `X = Vᴴ * A * V` and `ε > 0`,
`A ≤ V * (X + ε • (X - c)) * Vᴴ + (c + (1 + ε⁻¹) * (d - c)) • (1 - P)`. -/
private theorem le_mul_mul_conjTranspose_add_smul_one_sub {A : Matrix m m ℂ} {V : Matrix m n ℂ}
    (hV : Vᴴ * V = 1) {c d : ℝ} (hcA : algebraMap ℝ (Matrix m m ℂ) c ≤ A)
    (hAd : A ≤ algebraMap ℝ (Matrix m m ℂ) d) {ε : ℝ} (hε : 0 < ε) :
    A ≤ V * (Vᴴ * A * V + ε • (Vᴴ * A * V - algebraMap ℝ (Matrix n n ℂ) c)) * Vᴴ +
      (c + (1 + ε⁻¹) * (d - c)) • (1 - V * Vᴴ) := by
  have hP := V.isStarProjection_mul_conjTranspose_of_conjTranspose_mul_self_eq_one hV
  have hPh : (V * Vᴴ)ᴴ = V * Vᴴ := hP.isSelfAdjoint.star_eq
  have hQ : (1 - V * Vᴴ) * (1 - V * Vᴴ) = 1 - V * Vᴴ := hP.one_sub.isIdempotentElem.eq
  have hQh : (1 - V * Vᴴ)ᴴ = 1 - V * Vᴴ := hP.one_sub.isSelfAdjoint.star_eq
  have hA' : 0 ≤ A - algebraMap ℝ (Matrix m m ℂ) c := sub_nonneg.2 hcA
  -- the compression of `A - c` to the range of `1 - P` is at most `(d - c) • (1 - P)`
  have h2 : (1 - V * Vᴴ) * (A - algebraMap ℝ (Matrix m m ℂ) c) * (1 - V * Vᴴ) ≤
      (d - c) • (1 - V * Vᴴ) := by
    have h := (1 - V * Vᴴ).conjTranspose_mul_mul_le_conjTranspose_mul_mul
      (sub_le_sub_right hAd (algebraMap ℝ (Matrix m m ℂ) c))
    rwa [hQh, ← map_sub, Algebra.algebraMap_eq_smul_one (d - c), Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hQ] at h
  have h1 := le_smul_mul_mul_add_smul_mul_mul hA' hPh hε
  have h4 : (1 + ε⁻¹) • ((1 - V * Vᴴ) * (A - algebraMap ℝ (Matrix m m ℂ) c) * (1 - V * Vᴴ)) ≤
      (1 + ε⁻¹) • ((d - c) • (1 - V * Vᴴ)) :=
    smul_le_smul_of_nonneg_left h2 (by positivity)
  have h3 := h1.trans (add_le_add le_rfl h4)
  have hV' (Y : Matrix n m ℂ) : Vᴴ * (V * Y) = Y := by rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  calc A = (A - algebraMap ℝ (Matrix m m ℂ) c) + algebraMap ℝ (Matrix m m ℂ) c := by abel
    _ ≤ _ := add_le_add h3 le_rfl
    _ = _ := by
      simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.mul_assoc, hV']
      match_scalars <;> field_simp <;> ring

/-- The compression inequality up to a perturbation. Let `f` be operator monotone on an upper
set `I`, let `c ≤ A ≤ d` with `c ∈ I`, let `V` be an isometry and `ε > 0`. For the compression
`X = Vᴴ * A * V`, `Vᴴ * cfc f A * V ≤ cfc f (X + ε • (X - c))`. -/
private theorem IsOperatorMonotoneOn.conjTranspose_mul_cfc_mul_le_cfc_add_smul
    (hf : IsOperatorMonotoneOn f I) (hI : IsUpperSet I) {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (hAI : spectrum ℝ A ⊆ I) {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) {c d : ℝ} (hcI : c ∈ I)
    (hcA : algebraMap ℝ (Matrix m m ℂ) c ≤ A) (hAd : A ≤ algebraMap ℝ (Matrix m m ℂ) d)
    {ε : ℝ} (hε : 0 < ε) :
    Vᴴ * cfc f A * V ≤
      cfc f (Vᴴ * A * V + ε • (Vᴴ * A * V - algebraMap ℝ (Matrix n n ℂ) c)) := by
  have hX : (Vᴴ * A * V).IsHermitian := isHermitian_conjTranspose_mul_mul V hA
  set Z := Vᴴ * A * V + ε • (Vᴴ * A * V - algebraMap ℝ (Matrix n n ℂ) c)
  have hZ : Z.IsHermitian :=
    hX.add ((hX.sub (IsSelfAdjoint.algebraMap _ (.all c)).isHermitian).smul (.all ε))
  -- `A ≤ M`, where `M` acts as `Z` on the range of `V` and as a large scalar on its complement
  set M := V * Z * Vᴴ + (c + (1 + ε⁻¹) * (d - c)) • (1 - V * Vᴴ) with hM_def
  have hAM : A ≤ M := le_mul_mul_conjTranspose_add_smul_one_sub hV hcA hAd hε
  have hM : M.IsHermitian :=
    (isHermitian_mul_mul_conjTranspose V hZ).add
      ((isHermitian_one.sub (isHermitian_mul_conjTranspose_self V)).smul (.all _))
  have hMV : M * V = V * Z := by
    simp [hM_def, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, hV]
  calc Vᴴ * cfc f A * V ≤ Vᴴ * cfc f M * V :=
        V.conjTranspose_mul_mul_le_conjTranspose_mul_mul (hf.cfc_le_cfc hAI
          (spectrum_subset_of_algebraMap_le hI hcI hM (hcA.trans hAM)) hAM)
    _ = cfc f Z := by
      rw [Matrix.mul_assoc, hM.cfc_mul_eq_mul_cfc hZ hMV f, ← Matrix.mul_assoc, hV,
        Matrix.one_mul]

/-- **Compression by an isometry lowers an operator monotone function.** Let `f` be operator
monotone and continuous on an upper set `I`, such as `[a, ∞)` or `(a, ∞)`. For a Hermitian `A`
with spectrum in `I` and an isometry `V`, that is `Vᴴ * V = 1`,
`Vᴴ * cfc f A * V ≤ cfc f (Vᴴ * A * V)`. -/
theorem IsOperatorMonotoneOn.conjTranspose_mul_cfc_mul_le
    (hf : IsOperatorMonotoneOn f I) (hI : IsUpperSet I) (hc : ContinuousOn f I)
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (hAI : spectrum ℝ A ⊆ I) {V : Matrix m n ℂ}
    (hV : Vᴴ * V = 1) :
    Vᴴ * cfc f A * V ≤ cfc f (Vᴴ * A * V) := by
  cases isEmpty_or_nonempty n
  · exact le_of_eq (Subsingleton.elim _ _)
  -- an isometry out of a nonempty index type has a nonempty target
  have : Nonempty m := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 : (1 : Matrix n n ℂ) = 0 := by
      rw [← hV]
      ext i j
      simp [Matrix.mul_apply]
    exact one_ne_zero h1
  obtain ⟨c, hcI, hcA⟩ := exists_mem_algebraMap_le hA hAI
  obtain ⟨d, hd⟩ := A.finite_real_spectrum.bddAbove
  have hAd : A ≤ algebraMap ℝ (Matrix m m ℂ) d := le_algebraMap_of_spectrum_le hd hA.isSelfAdjoint
  set X := Vᴴ * A * V
  have hX : X.IsHermitian := isHermitian_conjTranspose_mul_mul V hA
  have hcX : algebraMap ℝ (Matrix n n ℂ) c ≤ X := by
    have h := V.conjTranspose_mul_mul_le_conjTranspose_mul_mul hcA
    simpa [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, hV] using h
  -- the perturbations `X + ε • (X - c)` are functions of `X` that decrease to `X` as `ε → 0`
  have hZ (ε : ℝ) : cfc (fun x ↦ f (x + ε * (x - c))) X =
      cfc f (X + ε • (X - algebraMap ℝ (Matrix n n ℂ) c)) := by
    rw [cfc_comp' f (fun x ↦ x + ε * (x - c)) X ((X.finite_real_spectrum.image _).continuousOn _),
      cfc_add .., cfc_id' .., cfc_const_mul .., cfc_sub .., cfc_id' .., cfc_const ..]
  have hlim : Tendsto (fun ε ↦ cfc (fun x ↦ f (x + ε * (x - c))) X) (𝓝[>] 0)
      (𝓝 (cfc f X)) := by
    refine tendsto_cfc_fun_of_finite_spectrum X.finite_real_spectrum fun x hx ↦ ?_
    have hxI := spectrum_subset_of_algebraMap_le hI hcI hX hcX hx
    have hcx : c ≤ x := (algebraMap_le_iff_le_spectrum hX.isSelfAdjoint).1 hcX x hx
    have hcont : Tendsto (fun ε : ℝ ↦ x + ε * (x - c)) (𝓝 0) (𝓝 x) := by
      simpa using ((continuous_id.mul continuous_const).const_add x).tendsto (0 : ℝ)
    refine (hc x hxI).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hcont.mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun ε hε ↦ hI ?_ hxI⟩)
    exact le_add_of_nonneg_right (mul_nonneg (le_of_lt hε) (sub_nonneg.2 hcx))
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
  rw [hZ]
  exact hf.conjTranspose_mul_cfc_mul_le_cfc_add_smul hI hA hAI hV hcI hcA hAd hε

/-- **Operator monotone functions on a half-line are operator concave.** A continuous function
that is operator monotone on an upper set `I` of `ℝ`, such as `[a, ∞)` or `(a, ∞)`, is operator
concave on `I`. -/
theorem IsOperatorMonotoneOn.isOperatorConcaveOn (hf : IsOperatorMonotoneOn f I)
    (hI : IsUpperSet I) (hc : ContinuousOn f I) : IsOperatorConcaveOn f I :=
  isOperatorConcaveOn_iff.2 <| isOperatorConvexOn_iff_forall_cfc_conjTranspose_mul_mul_le.2
    fun hA hAI _ hV ↦ by
      rw [cfc_neg .., cfc_neg .., Matrix.mul_neg, Matrix.neg_mul, neg_le_neg_iff]
      exact hf.conjTranspose_mul_cfc_mul_le hI hc hA hAI hV

/-- **Compression by a contraction lowers a nonnegative operator monotone function.** Let `f` be
operator monotone and continuous on an upper set `I` containing `0`, with `0 ≤ f 0`. For a
Hermitian `A` with spectrum in `I` and a contraction `K`, that is `Kᴴ * K ≤ 1`,
`Kᴴ * cfc f A * K ≤ cfc f (Kᴴ * A * K)`. -/
theorem IsOperatorMonotoneOn.conjTranspose_mul_cfc_mul_le_of_conjTranspose_mul_self_le_one
    (hf : IsOperatorMonotoneOn f I) (hI : IsUpperSet I) (hc : ContinuousOn f I) (h0 : 0 ∈ I)
    (hf0 : 0 ≤ f 0) {A : Matrix m m ℂ} (hA : A.IsHermitian) (hAI : spectrum ℝ A ⊆ I)
    {K : Matrix m n ℂ} (hK : Kᴴ * K ≤ 1) :
    Kᴴ * cfc f A * K ≤ cfc f (Kᴴ * A * K) := by
  have h := IsOperatorConvexOn.cfc_conjTranspose_mul_mul_le_of_conjTranspose_mul_self_le_one
    (isOperatorConcaveOn_iff.1 (hf.isOperatorConcaveOn hI hc)) h0 (neg_nonpos.2 hf0) hA hAI hK
  rwa [cfc_neg .., cfc_neg .., Matrix.mul_neg, Matrix.neg_mul, neg_le_neg_iff] at h

/-- **Operator concave functions bounded below on a half-line are operator monotone.** A function
that is operator concave on an upper set `I` of `ℝ` and bounded below on `I` is operator monotone
on `I`. -/
theorem IsOperatorConcaveOn.isOperatorMonotoneOn (hf : IsOperatorConcaveOn f I)
    (hI : IsUpperSet I) (hb : BddBelow (f '' I)) : IsOperatorMonotoneOn f I := by
  obtain ⟨b, hb⟩ := hb
  refine isOperatorMonotoneOn_iff.2 fun k ↦ isMatrixMonotoneOn_iff.2 fun A B hA hB hAI _ hAB ↦ ?_
  cases isEmpty_or_nonempty (Fin k)
  · exact le_of_eq (Subsingleton.elim _ _)
  obtain ⟨c, hcI, hcA⟩ := exists_mem_algebraMap_le hA hAI
  -- for `t ∈ (0, 1]`, `B = (1 - t) • A + t • D` with `D = A + t⁻¹ • (B - A) ≥ A`
  have key : ∀ t ∈ Ioc (0 : ℝ) 1,
      (1 - t) • cfc f A + t • algebraMap ℝ (Matrix (Fin k) (Fin k) ℂ) b ≤ cfc f B := by
    intro t ht
    set D := A + t⁻¹ • (B - A) with hD_def
    have hD : D.IsHermitian := hA.add ((hB.sub hA).smul (.all _))
    have hAD : A ≤ D :=
      le_add_of_nonneg_right (smul_nonneg (inv_nonneg.2 ht.1.le) (sub_nonneg.2 hAB))
    have hDI : spectrum ℝ D ⊆ I := spectrum_subset_of_algebraMap_le hI hcI hD (hcA.trans hAD)
    have hBD : (1 - t) • A + t • D = B := by
      rw [hD_def, smul_add, smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul]
      module
    have hconc := isOperatorConcaveOn_iff_forall_le_cfc.1 hf k hA hD hAI hDI ⟨ht.1.le, ht.2⟩
    rw [hBD] at hconc
    have hDb : algebraMap ℝ (Matrix (Fin k) (Fin k) ℂ) b ≤ cfc f D :=
      (algebraMap_le_cfc_iff f b D (D.finite_real_spectrum.continuousOn _) hD.isSelfAdjoint).2
        fun x hx ↦ hb (mem_image_of_mem f (hDI hx))
    exact (add_le_add le_rfl (smul_le_smul_of_nonneg_left hDb ht.1.le)).trans hconc
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) • cfc f A + t • algebraMap ℝ
      (Matrix (Fin k) (Fin k) ℂ) b) (𝓝[>] 0) (𝓝 (cfc f A)) := by
    have hcont : Continuous fun t : ℝ ↦
        (1 - t) • cfc f A + t • algebraMap ℝ (Matrix (Fin k) (Fin k) ℂ) b := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT one_pos) fun t ht ↦
    key t (Ioo_subset_Ioc_self ht))

/-- **Operator monotone equals operator concave on a half-line.** For a function `f` that is
continuous and bounded below on an upper set `I` of `ℝ`, such as `[0, ∞)` with `f ≥ 0`, operator
monotonicity and operator concavity on `I` are equivalent. -/
theorem isOperatorMonotoneOn_iff_isOperatorConcaveOn (hI : IsUpperSet I) (hc : ContinuousOn f I)
    (hb : BddBelow (f '' I)) : IsOperatorMonotoneOn f I ↔ IsOperatorConcaveOn f I :=
  ⟨fun hf ↦ hf.isOperatorConcaveOn hI hc, fun hf ↦ hf.isOperatorMonotoneOn hI hb⟩

end TauCeti
