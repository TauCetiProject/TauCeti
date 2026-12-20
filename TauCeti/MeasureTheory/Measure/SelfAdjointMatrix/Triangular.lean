/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralizedPower
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Triangular coordinates on the cone of positive definite matrices

Let `𝕜` be `ℝ` or `ℂ`, of real dimension `d`. Every positive definite `m × m` matrix over `𝕜` is
`T * Tᴴ` for exactly one lower triangular `T` with positive diagonal. With `T` coded by the
self-adjoint matrix `A` that has the same entries on and below the diagonal, so that
`T = lowerPart A`, this file proves the change of variables `X = T * Tᴴ`,

`dX = 2 ^ m * ∏ i, (t i i) ^ (1 + d * (m - 1 - i)) dA`, with `i` counted from `0`,

for every additive Haar measure on the self-adjoint matrices, the same one on both sides; the
trace-form `volume` is one of them.

## Main definitions

* `TauCeti.SelfAdjointMatrix.lowerGramPolar`: the symmetric bilinear map
  `(A, B) ↦ T * Sᴴ + S * Tᴴ` for `T = lowerPart A` and `S = lowerPart B`, which is the derivative
  at `A` of `lowerGram`, applied to `B`.
* `TauCeti.SelfAdjointMatrix.lowerJacobian`: the Jacobian
  `2 ^ m * ∏ i, (t i i) ^ (1 + d * (m - 1 - i))`.

## Main results

* `TauCeti.SelfAdjointMatrix.hasFDerivAt_lowerGram`: the derivative of `lowerGram`.
* `TauCeti.SelfAdjointMatrix.det_lowerGramPolar`,
  `TauCeti.SelfAdjointMatrix.det_fderiv_lowerGram`: its determinant is `lowerJacobian`, at every
  self-adjoint matrix.
* `TauCeti.SelfAdjointMatrix.bijOn_lowerGram`: `lowerGram` is a bijection from the codes with
  positive diagonal to the positive definite matrices.
* `TauCeti.SelfAdjointMatrix.lintegral_posCone_eq_lowerChart`: the change of variables.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, Theorem 2.1.9, p. 60.
* A. M. Mathai, S. B. Provost and H. J. Haubold, *Multivariate Statistical Analysis in the Real and
  Complex Domains*, Springer, 2022, Theorems 1.6.7 and 1.6a.7, p. 47.
* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Oxford University Press, 1994,
  Theorem VI.3.9, p. 114.
-/

public section

noncomputable section

open Matrix MeasureTheory Module
open scoped ComplexOrder ENNReal TauCeti.SelfAdjointMatrix

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-! ### The derivative of the Gram map -/

private theorem isSelfAdjoint_mul_conjTranspose_add (S T : Matrix (Fin m) (Fin m) 𝕜) :
    IsSelfAdjoint (S * Tᴴ + T * Sᴴ) := by
  simpa [star_eq_conjTranspose] using IsSelfAdjoint.add_star_self (S * Tᴴ)

/-- The symmetric bilinear map `(A, B) ↦ T * Sᴴ + S * Tᴴ` on self-adjoint matrices, where
`T = lowerPart A` and `S = lowerPart B`. It is the polar form of the quadratic map `lowerGram`. -/
def lowerGramPolar :
    selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) →L[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) →L[ℝ]
        selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) :=
  (LinearMap.mk₂ ℝ
    (fun A B ↦ ⟨lowerPart A * (lowerPart B)ᴴ + lowerPart B * (lowerPart A)ᴴ,
      isSelfAdjoint_mul_conjTranspose_add _ _⟩)
    (fun A B C ↦ Subtype.ext (by
      simp only [lowerPart_add, conjTranspose_add, add_mul, mul_add, Submodule.coe_add]; abel))
    (fun c A B ↦ Subtype.ext (by simp [lowerPart_smul]))
    (fun A B C ↦ Subtype.ext (by
      simp only [lowerPart_add, conjTranspose_add, add_mul, mul_add, Submodule.coe_add]; abel))
    (fun c A B ↦ Subtype.ext (by simp [lowerPart_smul]))).toContinuousBilinearMap

/-- The underlying matrix of `lowerGramPolar A B`. -/
@[simp]
theorem coe_lowerGramPolar_apply (A B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    (lowerGramPolar A B : Matrix (Fin m) (Fin m) 𝕜) =
      lowerPart A * (lowerPart B)ᴴ + lowerPart B * (lowerPart A)ᴴ := by
  simp [lowerGramPolar]

/-- `lowerGramPolar` is symmetric. -/
theorem lowerGramPolar_comm (A B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    lowerGramPolar A B = lowerGramPolar B A := by
  ext1
  rw [coe_lowerGramPolar_apply, coe_lowerGramPolar_apply, add_comm]

/-- On the diagonal, `lowerGramPolar` is twice `lowerGram`. -/
theorem lowerGramPolar_self (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    lowerGramPolar A A = (2 : ℝ) • lowerGram A := by
  ext1
  rw [coe_lowerGramPolar_apply, Submodule.coe_smul, coe_lowerGram, two_smul]

/-- **The derivative of the Gram map.** At `A` the map `lowerGram`, which sends the code of a
triangular matrix `T` to `T * Tᴴ`, has the derivative `lowerGramPolar A`. -/
theorem hasFDerivAt_lowerGram (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    HasFDerivAt lowerGram (lowerGramPolar A) A := by
  have h := lowerGramPolar.hasFDerivAt_of_bilinear (hasFDerivAt_id A) (hasFDerivAt_id A)
  convert! h.const_smul (2⁻¹ : ℝ) using 1
  · ext1 B
    simp [lowerGramPolar_self]
  · ext1 B
    simp [lowerGramPolar_comm B A, ← two_smul ℝ]

/-- The Fréchet derivative of `lowerGram` at `A` is `lowerGramPolar A`. -/
@[simp]
theorem fderiv_lowerGram (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    fderiv ℝ lowerGram A = lowerGramPolar A :=
  (hasFDerivAt_lowerGram A).fderiv

/-! ### The determinant of the derivative -/

/-- The Jacobian `2 ^ m * ∏ i, (a i i) ^ (1 + d * (m - 1 - i))` of `lowerGram` at `A`, where the
`a i i` are the diagonal entries of `A`, `d` is the real dimension of `𝕜` and `i` is counted
from `0`. -/
def lowerJacobian (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : ℝ :=
  2 ^ m * ∏ i : Fin m, RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) i i) ^
    (1 + finrank ℝ 𝕜 * (m - 1 - (i : ℕ)))

/-- The defining formula of `lowerJacobian`. -/
theorem lowerJacobian_def (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    lowerJacobian A = 2 ^ m * ∏ i : Fin m, RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) i i) ^
      (1 + finrank ℝ 𝕜 * (m - 1 - (i : ℕ))) :=
  (rfl)

/-- The Jacobian is positive at the codes with positive diagonal. -/
theorem lowerJacobian_pos {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hA : A ∈ lowerChart 𝕜 m) : 0 < lowerJacobian A := by
  rw [lowerJacobian_def]
  exact mul_pos (by positivity) (Finset.prod_pos fun i _ ↦ pow_pos (mem_lowerChart.1 hA i) _)

/-- The indices of the real coordinates of a self-adjoint matrix: the diagonal positions, and the
positions above the diagonal paired with the members of a basis of `𝕜` over `ℝ`. -/
private abbrev CoordIndex (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) :=
  Fin m ⊕ (Σ _ : FinStrictUpper m, Fin (finrank ℝ 𝕜))

/-- The basis of the self-adjoint matrices dual to the real coordinates. -/
private def coordBasis : Basis (CoordIndex 𝕜 m) ℝ
    (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :=
  ((Pi.basisFun ℝ (Fin m)).prod (Pi.basis fun _ ↦ finBasis ℝ 𝕜)).map
    selfAdjointCoordinates.symm.toLinearEquiv

/-- The matrix position `(i, j)`, with `i ≤ j`, of a real coordinate. -/
private def position : CoordIndex 𝕜 m → Fin m × Fin m
  | .inl i => (i, i)
  | .inr s => s.1.val

/-- The rank of a real coordinate: positions in lexicographic order, then the members of the basis
of `𝕜`. -/
private def coordKey (r : CoordIndex 𝕜 m) : Fin m ×ₗ Fin m ×ₗ ℕ :=
  toLex ((position r).1, toLex ((position r).2, r.elim (fun _ ↦ 0) fun s ↦ s.2))

private theorem position_le (r : CoordIndex 𝕜 m) : (position r).1 ≤ (position r).2 := by
  rcases r with i | s
  · exact le_rfl
  · exact s.1.property.le

private theorem coordKey_injective : Function.Injective (coordKey (𝕜 := 𝕜) (m := m)) := by
  rintro (i | ⟨⟨⟨i, j⟩, hij⟩, c⟩) (k | ⟨⟨⟨k, l⟩, hkl⟩, e⟩) h <;>
    simp only [coordKey, position, Sum.elim_inl, Sum.elim_inr, toLex_inj, Prod.mk.injEq] at h
  · rw [h.1]
  · exact absurd (h.1.symm.trans h.2.1) hkl.ne
  · exact absurd (h.1.trans h.2.1.symm) hij.ne
  · obtain ⟨rfl, rfl, h⟩ := h
    rw [Fin.ext h]

/-- A real coordinate only depends on the entry at its position. -/
private theorem coordBasis_repr_eq_mul {X Y : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    {a : ℝ} {r : CoordIndex 𝕜 m}
    (h : (X : Matrix (Fin m) (Fin m) 𝕜) (position r).1 (position r).2 =
      a • (Y : Matrix (Fin m) (Fin m) 𝕜) (position r).1 (position r).2) :
    coordBasis.repr X r = a * coordBasis.repr Y r := by
  rcases r with i | s
  · simpa [coordBasis, position, selfAdjointCoordinates_apply, RCLike.smul_re] using
      congrArg RCLike.re h
  · simpa [coordBasis, position, selfAdjointCoordinates_apply] using
      congrArg (fun z ↦ (finBasis ℝ 𝕜).repr z s.2) h

/-- On and above the diagonal, a basis vector vanishes outside its position. -/
private theorem coordBasis_apply_eq_zero {s : CoordIndex 𝕜 m} {i j : Fin m} (hij : i ≤ j)
    (h : position s ≠ (i, j)) :
    (coordBasis s : Matrix (Fin m) (Fin m) 𝕜) i j = 0 := by
  rcases hij.eq_or_lt with rfl | hlt
  · rcases s with k | s
    · have hk : i ≠ k := fun hk ↦ h (by rw [position, hk])
      simp [coordBasis, hk]
    · simp [coordBasis]
  · rcases s with k | s
    · simp [coordBasis, hlt]
    · have hs : s.1 ≠ ⟨(i, j), hlt⟩ := fun hs ↦ h (by rw [position, hs])
      simp [coordBasis, hlt, Pi.basis_apply, Pi.single_eq_of_ne' hs]

/-- If the entries of `B` at the positions before that of the coordinate `r` vanish, then the entry
of `lowerGramPolar A B` at the position of `r` is a real multiple of that of `B`. -/
private theorem lowerGramPolar_apply_of_eq_zero
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))
    {B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)} (r : CoordIndex 𝕜 m)
    (hrow : ∀ k < (position r).1, ∀ l, k ≤ l → (B : Matrix (Fin m) (Fin m) 𝕜) k l = 0)
    (hdiag : (position r).1 < (position r).2 →
      (B : Matrix (Fin m) (Fin m) 𝕜) (position r).1 (position r).1 = 0) :
    (lowerGramPolar A B : Matrix (Fin m) (Fin m) 𝕜) (position r).1 (position r).2 =
      ((if (position r).1 = (position r).2 then 2 else 1) *
        RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) (position r).1 (position r).1)) •
        (B : Matrix (Fin m) (Fin m) 𝕜) (position r).1 (position r).2 := by
  have hij := position_le r
  generalize (position r).1 = i at *
  generalize (position r).2 = j at *
  have hB (k l : Fin m) (hk : k < i) (hkl : k ≤ l) : lowerPart B l k = 0 := by
    rw [lowerPart_apply, ite_eq_left hkl, ← selfAdjoint.conj_coe_apply, hrow k hk l hkl, map_zero]
  have hBj : star (lowerPart B j i) = (B : Matrix (Fin m) (Fin m) 𝕜) i j := by
    rw [lowerPart_apply, ite_eq_left hij]
    exact selfAdjoint.conj_coe_apply B i j
  have hA (k : Fin m) (hk : i < k) : lowerPart A i k = 0 := by
    rw [lowerPart_apply, ite_eq_right hk.not_ge]
  have hBi (k : Fin m) (hk : i < k) : lowerPart B i k = 0 := by
    rw [lowerPart_apply, ite_eq_right hk.not_ge]
  -- Only the column `i` contributes to the two matrix products.
  rw [coe_lowerGramPolar_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single i, Finset.sum_eq_single i, conjTranspose_apply, conjTranspose_apply, hBj,
    lowerPart_apply_self A]
  · rcases hij.eq_or_lt with rfl | hlt
    · rw [ite_eq_left rfl, lowerPart_apply_self, lowerPart_apply_self, RCLike.star_def,
        RCLike.conj_ofReal, ← RCLike.conj_eq_iff_re.1 (selfAdjoint.conj_coe_apply B i i),
        RCLike.real_smul_eq_coe_mul]
      push_cast
      ring
    · rw [ite_eq_right hlt.ne, lowerPart_apply, ite_eq_left le_rfl, hdiag hlt, zero_mul, add_zero,
        one_mul, RCLike.real_smul_eq_coe_mul]
  · intro k _ hk
    rcases hk.lt_or_gt with hk | hk
    · rw [hB k i hk hk.le, zero_mul]
    · rw [hBi k hk, zero_mul]
  · simp
  · intro k _ hk
    rcases hk.lt_or_gt with hk | hk
    · rw [conjTranspose_apply, hB k j hk (hk.le.trans hij), star_zero, mul_zero]
    · rw [hA k hk, zero_mul]
  · simp

/-- The matrix of `lowerGramPolar A` in the basis of real coordinates, on and above the diagonal
for the order by rank. -/
private theorem toMatrix_lowerGramPolar_apply
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) {r s : CoordIndex 𝕜 m}
    (h : coordKey r ≤ coordKey s) :
    LinearMap.toMatrix coordBasis coordBasis (lowerGramPolar A).toLinearMap r s =
      if r = s then (if (position r).1 = (position r).2 then 2 else 1) *
        RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) (position r).1 (position r).1) else 0 := by
  have hpos : (position r).1 < (position s).1 ∨
      (position r).1 = (position s).1 ∧ (position r).2 ≤ (position s).2 := by
    rw [coordKey, coordKey, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex] at h
    exact h.imp_right fun h ↦ ⟨h.1, h.2.elim le_of_lt fun h ↦ h.1.le⟩
  have hrow : ∀ k < (position r).1, ∀ l, k ≤ l →
      (coordBasis s : Matrix (Fin m) (Fin m) 𝕜) k l = 0 := fun k hk l hkl ↦
    coordBasis_apply_eq_zero hkl fun hs ↦ by
      rw [hs] at hpos
      exact hpos.elim hk.not_gt fun h ↦ hk.ne' h.1
  have hdiag : (position r).1 < (position r).2 →
      (coordBasis s : Matrix (Fin m) (Fin m) 𝕜) (position r).1 (position r).1 = 0 := fun hr ↦
    coordBasis_apply_eq_zero le_rfl fun hs ↦ by
      rw [hs] at hpos
      exact hpos.elim (lt_irrefl _) fun h ↦ hr.not_ge h.2
  rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    coordBasis_repr_eq_mul (lowerGramPolar_apply_of_eq_zero A r hrow hdiag),
    Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero]

/-- The determinant of `lowerGramPolar A` is `lowerJacobian A`. -/
theorem det_lowerGramPolar (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    (lowerGramPolar A).det = lowerJacobian A := by
  have htri : (LinearMap.toMatrix coordBasis coordBasis
      (lowerGramPolar A).toLinearMap).BlockTriangular (OrderDual.toDual ∘ coordKey) := by
    intro r s h
    rw [Function.comp_apply, Function.comp_apply, OrderDual.toDual_lt_toDual] at h
    rw [toMatrix_lowerGramPolar_apply A h.le, ite_eq_right (ne_of_apply_ne coordKey h.ne)]
  -- A row of index `i` has `m - 1 - i` positions strictly above the diagonal.
  have hupper : ∏ p : FinStrictUpper m,
      RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) p.val.1 p.val.1) ^ finrank ℝ 𝕜 =
      ∏ i : Fin m, RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) i i) ^
        (finrank ℝ 𝕜 * (m - 1 - (i : ℕ))) := by
    rw [← Finset.prod_subtype (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2) (by simp)
      (fun p ↦ RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) p.1 p.1) ^ finrank ℝ 𝕜),
      Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [← Finset.prod_filter, Finset.filter_lt_eq_Ioi, Finset.prod_const, Fin.card_Ioi, pow_mul]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix coordBasis,
    htri.det_eq_prod_diag (OrderDual.toDual.injective.comp coordKey_injective),
    Finset.prod_congr rfl fun r _ ↦ toMatrix_lowerGramPolar_apply A (le_refl (coordKey r)),
    Fintype.prod_sum_type, Fintype.prod_sigma, lowerJacobian_def]
  have hne (p : FinStrictUpper m) : p.val.1 ≠ p.val.2 := p.property.ne
  simp only [position, ite_true, hne, ite_false, one_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_mul_distrib, pow_add, pow_one, hupper]
  ring

/-- **The Jacobian determinant of the Gram map.** At every self-adjoint `A` the derivative of
`lowerGram` has the determinant `2 ^ m * ∏ i, (a i i) ^ (1 + d * (m - 1 - i))`, with `d` the real
dimension of `𝕜` and `i` counted from `0`. -/
theorem det_fderiv_lowerGram (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    (fderiv ℝ lowerGram A).det = lowerJacobian A := by
  rw [fderiv_lowerGram, det_lowerGramPolar]

/-! ### The change of variables -/

variable (𝕜 m) in
/-- The codes with positive diagonal form an open set. -/
theorem isOpen_lowerChart : IsOpen (lowerChart 𝕜 m) := by
  have h : lowerChart 𝕜 m = ⋂ i, {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) |
      0 < RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) i i)} := by
    ext A
    simp
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (RCLike.continuous_re.comp (continuous_subtypeVal.matrix_elem i i))

variable (𝕜 m) in
/-- `lowerGram` is a bijection from the codes with positive diagonal to the positive definite
matrices. -/
theorem bijOn_lowerGram : Set.BijOn lowerGram (lowerChart 𝕜 m)
    {X | (X : Matrix (Fin m) (Fin m) 𝕜).PosDef} := by
  have hmaps : Set.MapsTo lowerGram (lowerChart 𝕜 m)
      {X | (X : Matrix (Fin m) (Fin m) 𝕜).PosDef} :=
    fun A hA ↦ posDef_lowerGram fun i ↦ (mem_lowerChart.1 hA i).ne'
  refine ⟨hmaps, fun A hA B hB h ↦ ?_, fun X hX ↦ (existsUnique_lowerGram hX).exists⟩
  exact (existsUnique_lowerGram (hmaps hA)).unique ⟨hA, rfl⟩ ⟨hB, h.symm⟩

/-- **The triangular change of variables.** On the cone of positive definite `m × m` matrices,
under `X = T * Tᴴ` with `T` lower triangular of positive diagonal,
`dX = 2 ^ m * ∏ i, (t i i) ^ (1 + d * (m - 1 - i)) dT`, with `d` the real dimension of `𝕜` and `i`
counted from `0`. Here `dX` is an additive Haar measure `μ` on the self-adjoint matrices, and `dT`
is the same measure read on the self-adjoint `A` with `T = lowerPart A`. The integrand need not
be measurable. -/
theorem lintegral_posCone_eq_lowerChart [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))) [μ.IsAddHaarMeasure]
    (f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞) :
    ∫⁻ X in {X | (X : Matrix (Fin m) (Fin m) 𝕜).PosDef}, f X ∂μ =
      ∫⁻ A in lowerChart 𝕜 m, ENNReal.ofReal (lowerJacobian A) * f (lowerGram A) ∂μ := by
  have hmeas := (isOpen_lowerChart 𝕜 m).measurableSet
  rw [← (bijOn_lowerGram 𝕜 m).image_eq, lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hmeas
    (fun A _ ↦ (hasFDerivAt_lowerGram A).hasFDerivWithinAt) (bijOn_lowerGram 𝕜 m).injOn]
  refine setLIntegral_congr_fun hmeas fun A hA ↦ ?_
  simp only [det_lowerGramPolar, abs_of_pos (lowerJacobian_pos hA)]

end TauCeti.SelfAdjointMatrix
