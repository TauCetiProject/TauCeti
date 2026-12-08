/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
import TauCeti.Algebra.Star.Unitary.Basic
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.ValuationPair
import TauCeti.NumberTheory.NumberField.CMField.ResidueField
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Profinite
import TauCeti.RingTheory.Hilbert90.Unitary

/-!
# Witt's theorem over the integral finite adeles of a CM field

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity (for
instance a primitive `5040`-th root of unity), and let `Ô` be its integral finite adeles, with the
conjugation inherited from the finite adeles. This file proves Witt's extension theorem for the
standard hermitian form over `Ô`: two `n × k` matrices `X`, `Y` over `Ô` that have left inverses
over `Ô` and the same Gram matrix `Xᴴ * X = Yᴴ * Y` satisfy `g * X = Y` for a unitary matrix `g`
over `Ô`, that is for an element `g` of the integral subgroup `K₀` of the finite adelic unitary
group. The Gram matrix may be degenerate.

## Main results

* `NumberField.IsCMField.exists_isUnit_sub_star_integralAdeles`: some `c ∈ Ô` has `c - conj c`
  invertible.
* `Matrix.IsHermitian.exists_eq_one_add_mul_sub_one_conjTranspose_mul_mul_eq_one`: an invertible
  hermitian matrix `b` over `Ô` satisfies `gᴴ * b * g = 1` for some `g = 1 + W * (b - 1)`.
* `isUnit_add_one_sub_mul_mul_mul_one_sub_mul`: in a ring, `a + (1 - a * x) * (p * e * q) *
  (1 - y * a)` with `a = p * d * q` is invertible when `p`, `q`, `d + e` are invertible and the
  idempotent `e` has `d * e = e * d = 0`.
* `IsDedekindDomain.FiniteAdeleRing.isUnit_of_forall_isUnit_mapMatrix_residue`: a square matrix
  over `Ô` is invertible if its reduction at every finite place is invertible.
* `IsDedekindDomain.FiniteAdeleRing.exists_isUnit_add_mul_mul`: for square matrices `a`, `x`, `y`
  over `Ô`, some `a + (1 - a * x) * c * (1 - y * a)` is invertible.
* `NumberField.IsCMField.exists_mem_unitaryGroup_mul_eq`: Witt's theorem over `Ô`.
* `TauCeti.exists_mem_integralAdelicUnitaryGroup_mul_eq`: the same, with `g ∈ K₀` acting on the
  finite adelic matrices.
* `TauCeti.exists_mem_integralAdelicUnitaryGroup_mul_eq_of_conjTranspose_mul_self_eq_one`: the case
  of orthonormal frames.

## Method

Some `a₀` over `Ô` has `a₀ * X = Y` and `a₀ᴴ * Y = X`. Adding to it a term `(1 - a₀ * x) * c *
(1 - y * a₀)` that kills `X` and whose adjoint kills `Y` makes it invertible: diagonalize `a₀`
over the valuation pair `Ô`, and take `c` to be the idempotent diagonal matrix that is `1`
exactly where the diagonal entry vanishes modulo the place. Then `aᴴ * a` is an invertible
hermitian matrix fixing `X`, its orthonormal frame `T = 1 + W * (aᴴ * a - 1)` also fixes `X`, and
`a * T` is unitary and sends `X` to `Y`. The orthonormal frame is the case of the trivial
automorphism of Hilbert's Theorem 90 for unitary groups over the profinite ring `Ô`
(`TauCeti.TameHilbert90.exists_fixed_orthonormal_frame`), which needs some `c ∈ Ô` with
`c - conj c` invertible: `c = i * α` for a fourth root of unity `i` and the Gauss period
`α = -(η + η ^ 2 + η ^ 4)` of a seventh root of unity `η`, with `α + conj α = 1`.

## References

* U. First, *An 8-periodic exact sequence of Witt groups of Azumaya algebras with involution*,
  Corollary 4.9, for Witt's extension theorem over semiperfect rings.
* Ported from `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`
  (Apache 2.0; it descends from `lsernau/grh-lean`), files
  `src/Lib/Adelic/Witt/WittTheorem.lean` (`New.IsPrimitiveMatrix.exists_map_subtype_eq`,
  `New.isUnit_of_forall_isUnit_reduceAt`, `New.exists_isUnit_add_Ô`,
  `New.exists_isUnit_mul_eq_and_conjTranspose_mul_eq`, `New.witt_Ô`, `New.witt_Ô_of_orthonormal`)
  and `src/Lib/GaloisRep/Hilbert90/UnitaryGroups.lean` (`New.exists_isUnit_sub_star_Ô`,
  `New.exists_orthonormal_frame_Ô`).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

/-! ### Invertibility over `Ô` place by place -/

/-- Let `d`, `e` be elements of a ring with `d * e = 0`, `e * d = 0`, `e` idempotent and `d + e`
invertible. Then for invertible `p`, `q` and any `x`, `y`, the element
`a + (1 - a * x) * (p * e * q) * (1 - y * a)` with `a = p * d * q` is invertible. -/
theorem isUnit_add_one_sub_mul_mul_mul_one_sub_mul {S : Type*} [Ring S] {p q d e : S}
    (hp : IsUnit p) (hq : IsUnit q) (hde : d * e = 0) (hed : e * d = 0) (he : IsIdempotentElem e)
    (hu : IsUnit (d + e)) (x y : S) :
    IsUnit (p * d * q + (1 - p * d * q * x) * (p * e * q) * (1 - y * (p * d * q))) := by
  -- the element is `p * ((1 - n) * (d + e) * (1 - n')) * q` for the square-zero elements
  -- `n = d * q * x * p * e` and `n' = e * q * y * p * d`
  have hn : IsUnit (1 - d * q * x * p * e) := IsNilpotent.isUnit_one_sub ⟨2, by
    simp only [pow_two, mul_assoc, ← mul_assoc e d, hed, zero_mul, mul_zero]⟩
  have hn' : IsUnit (1 - e * q * y * p * d) := IsNilpotent.isUnit_one_sub ⟨2, by
    simp only [pow_two, mul_assoc, ← mul_assoc d e, hde, zero_mul, mul_zero]⟩
  have h : p * d * q + (1 - p * d * q * x) * (p * e * q) * (1 - y * (p * d * q)) =
      p * ((1 - d * q * x * p * e) * (d + e) * (1 - e * q * y * p * d)) * q := by
    have hee : e * e = e := he
    have h₁ : d * q * x * p * e * d = 0 := by rw [mul_assoc _ e d, hed, mul_zero]
    have h₂ : d * (e * q * y * p * d) = 0 := by simp only [← mul_assoc, hde, zero_mul]
    have h₃ : e * (e * q * y * p * d) = e * q * y * p * d := by simp only [← mul_assoc, hee]
    have h₄ : d * q * x * p * e * e = d * q * x * p * e := by rw [mul_assoc _ e e, hee]
    have h₅ : d * q * x * p * e * (e * q * y * p * d) = d * q * x * p * (e * q * y * p * d) := by
      rw [mul_assoc (d * q * x * p) e, h₃]
    calc _ = p * (d + e - d * q * x * p * e * d - d * q * x * p * e * e - d * (e * q * y * p * d) -
          e * (e * q * y * p * d) + d * q * x * p * e * d * (e * q * y * p * d) +
          d * q * x * p * e * e * (e * q * y * p * d)) * q := by
          rw [h₁, h₂, h₃, h₄, h₅, zero_mul]
          noncomm_ring
      _ = _ := by noncomm_ring
  rw [h]
  exact ((hp.mul ((hn.mul hu).mul hn')).mul hq)

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A square matrix over the integral finite adeles `Ô` is invertible if, at every finite place
`v`, its reduction to the residue field of the local integers `O_v` is invertible. -/
theorem isUnit_of_forall_isUnit_mapMatrix_residue {M : Matrix ι ι (integralAdeles R K)}
    (hM : ∀ v : HeightOneSpectrum R, IsUnit
      (((IsLocalRing.residue (v.adicCompletionIntegers K)).comp (integralProj K v)).mapMatrix M)) :
    IsUnit M := by
  rw [isUnit_iff_isUnit_det, ← isUnit_map_iff (integralAdelesEquivPi K), Pi.isUnit_iff]
  intro v
  rw [integralAdelesEquivPi_apply, ← IsLocalRing.residue_ne_zero_iff_isUnit, ← RingHom.comp_apply,
    RingHom.map_det]
  exact ((isUnit_iff_isUnit_det _).1 (hM v)).ne_zero

/-- For square matrices `a`, `x`, `y` over the integral finite adeles `Ô`, there is a matrix `c`
over `Ô` such that `a + (1 - a * x) * c * (1 - y * a)` is invertible. -/
theorem exists_isUnit_add_mul_mul (a x y : Matrix ι ι (integralAdeles R K)) :
    ∃ c : Matrix ι ι (integralAdeles R K), IsUnit (a + (1 - a * x) * c * (1 - y * a)) := by
  classical
  -- Write `a = P * D * Q` with `D` diagonal and `P`, `Q` invertible, and take `c = P * e * Q`,
  -- where the diagonal idempotent `e` is `1` at the places where the entry of `D` vanishes
  -- modulo the place, and `0` at the others.
  obtain ⟨p, q, d, ha⟩ :=
    (isValuationPair_integralAdeles (R := R) (K := K)).top_subring.exists_eq_mul_diagonal_mul a
  set P : Matrix ι ι (integralAdeles R K) := (GeneralLinearGroup.map (⊤ : Subring _).subtype p).val
  set Q : Matrix ι ι (integralAdeles R K) := (GeneralLinearGroup.map (⊤ : Subring _).subtype q).val
  set D : Matrix ι ι (integralAdeles R K) := diagonal d
  let e : Matrix ι ι (integralAdeles R K) := diagonal fun i ↦ (integralAdelesEquivPi K).symm
    fun v ↦ if IsLocalRing.residue _ (integralProj K v (d i)) = 0 then 1 else 0
  refine ⟨P * e * Q, isUnit_of_forall_isUnit_mapMatrix_residue fun v ↦ ?_⟩
  set f := (IsLocalRing.residue (v.adicCompletionIntegers K)).comp (integralProj K v)
  -- modulo `v`, in each diagonal position exactly one of `D` and `e` is nonzero
  have hD : f.mapMatrix D = diagonal fun i ↦ f (d i) := by
    simp [D, RingHom.mapMatrix_apply, diagonal_map (map_zero f)]
  have he : f.mapMatrix e = diagonal fun i ↦ if f (d i) = 0 then 1 else 0 := by
    simp [e, f, RingHom.mapMatrix_apply, apply_ite]
  have hDe : f.mapMatrix D * f.mapMatrix e = 0 := by
    rw [hD, he, diagonal_mul_diagonal, ← diagonal_zero]
    congr 1
    ext i
    split_ifs with h <;> simp [h]
  have heD : f.mapMatrix e * f.mapMatrix D = 0 := by
    rw [hD, he, diagonal_mul_diagonal, ← diagonal_zero]
    congr 1
    ext i
    split_ifs with h <;> simp [h]
  have hee : f.mapMatrix e * f.mapMatrix e = f.mapMatrix e := by
    rw [he, diagonal_mul_diagonal]
    congr 1
    ext i
    split_ifs <;> simp
  have hDe_unit : IsUnit (f.mapMatrix D + f.mapMatrix e) := by
    rw [hD, he, diagonal_add, isUnit_diagonal, Pi.isUnit_iff]
    intro i
    refine isUnit_iff_ne_zero.2 ?_
    split_ifs with h <;> simp [h]
  rw [ha]
  simp only [map_add, map_mul, map_sub, map_one]
  exact isUnit_add_one_sub_mul_mul_mul_one_sub_mul ((Units.isUnit _).map _) ((Units.isUnit _).map _)
    hDe heD hee hDe_unit _ _

end IsDedekindDomain.FiniteAdeleRing

/-! ### Orthonormal frames over `Ô` -/

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- If the CM field `E` contains a primitive fourth and a primitive seventh root of unity, some
integral finite adele `c` has `c - conj c` invertible in the integral finite adeles `Ô`. -/
theorem exists_isUnit_sub_star_integralAdeles {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) : ∃ c : integralAdeles (𝓞 E) E, IsUnit (c - star c) := by
  -- the roots of unity lie in `𝓞 E`
  obtain ⟨i, rfl⟩ : ∃ i : 𝓞 E, (i : E) = ζ₄ := ⟨⟨ζ₄, h₄.isIntegral (by norm_num)⟩, rfl⟩
  obtain ⟨η, rfl⟩ : ∃ η : 𝓞 E, (η : E) = ζ₇ := ⟨⟨ζ₇, h₇.isIntegral (by norm_num)⟩, rfl⟩
  replace h₄ := h₄.of_map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 E) E)
  replace h₇ := h₇.of_map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 E) E)
  have hi : i ^ 2 = -1 := (h₄.pow (by norm_num) (by norm_num : 4 = 2 * 2)).eq_neg_one_of_two_right
  -- `y = i * α` for the Gauss period `α`, with `α + conj α = 1`, has `y - conj y = i`
  set α := -(η + η ^ 2 + η ^ 4)
  have hadd := (add_eq_one_and_mul_eq_two_of_isPrimitiveRoot_seven h₇).1
  have hsub : i * α - ringOfIntegersComplexConj E (i * α) = i := by
    rw [map_mul, ringOfIntegersComplexConj_eq_neg_of_sq_eq_neg_one hi]
    linear_combination i * hadd
  have hunit : IsUnit (i * α - ringOfIntegersComplexConj E (i * α)) := by
    rw [hsub]
    exact .of_mul_eq_one (-i) (by linear_combination -hi)
  refine ⟨algebraMap (𝓞 E) (integralAdeles (𝓞 E) E) (i * α), ?_⟩
  have hstar (y : 𝓞 E) : star (algebraMap (𝓞 E) (integralAdeles (𝓞 E) E) y) =
      algebraMap (𝓞 E) (integralAdeles (𝓞 E) E) (ringOfIntegersComplexConj E y) := by
    apply Subtype.ext
    have h (z : 𝓞 E) : algebraMap (𝓞 E) 𝔸ᶠ[E] z = algebraMap E 𝔸ᶠ[E] z :=
      IsScalarTower.algebraMap_apply (𝓞 E) E 𝔸ᶠ[E] z
    rw [coe_star_integralAdeles, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap]
    -- the algebra structure of `𝔸ᶠ[E]` over `𝓞 E` seen through `Ô` agrees with the one through `E`
    -- only after unfolding instances
    erw [h, h]
    rw [← algebraMap_complexConj]
    exact congrArg _ (coe_ringOfIntegersComplexConj (K := E) y).symm
  simpa only [hstar, map_sub] using hunit.map (algebraMap (𝓞 E) (integralAdeles (𝓞 E) E))

end NumberField.IsCMField

namespace Matrix.IsHermitian

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- **Orthonormal frames congruent to `1` modulo `b - 1`.** If the CM field `E` contains a
primitive fourth and a primitive seventh root of unity, every hermitian matrix `b` over the
integral finite adeles `Ô` whose determinant is a unit of `Ô` satisfies `gᴴ * b * g = 1` for a
matrix `g = 1 + W * (b - 1)` over `Ô`. -/
theorem exists_eq_one_add_mul_sub_one_conjTranspose_mul_mul_eq_one
    {b : Matrix ι ι (integralAdeles (𝓞 E) E)} (hb : b.IsHermitian) {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) (hdet : IsUnit b.det) :
    ∃ g W : Matrix ι ι (integralAdeles (𝓞 E) E), g = 1 + W * (b - 1) ∧ gᴴ * b * g = 1 := by
  -- the case `τ = id` of the orthonormal frames of Hilbert's Theorem 90 for unitary groups
  obtain ⟨c, hc⟩ := exists_isUnit_sub_star_integralAdeles h₄ h₇
  obtain ⟨g, ⟨W, hg⟩, -, hframe⟩ := TauCeti.TameHilbert90.exists_fixed_orthonormal_frame
    (τ := RingHom.id _) (p := 1) (pow_one _) (e := 1) (by simp) (fun _ ↦ rfl) rfl hc
    ((isUnit_iff_isUnit_det b).2 hdet) hb (by simp)
  exact ⟨g, W, hg, hframe⟩

end Matrix.IsHermitian

/-! ### Witt's theorem over `Ô` -/

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Finite κ] [DecidableEq κ]

/-- Let `X`, `Y` be matrices over the integral finite adeles `Ô` with left inverses over `Ô` and
`Xᴴ * X = Yᴴ * Y`. Then some invertible matrix `a` over `Ô` sends `X` to `Y`, and its conjugate
transpose sends `Y` to `X`. -/
theorem exists_isUnit_mul_eq_and_conjTranspose_mul_eq {X Y : Matrix ι κ (integralAdeles (𝓞 E) E)}
    {L M : Matrix κ ι (integralAdeles (𝓞 E) E)} (hL : L * X = 1) (hM : M * Y = 1)
    (h_gram : Xᴴ * X = Yᴴ * Y) :
    ∃ a : Matrix ι ι (integralAdeles (𝓞 E) E), IsUnit a ∧ a * X = Y ∧ aᴴ * Y = X := by
  have := Fintype.ofFinite κ
  -- `a₀` has both properties; it is corrected to a unit by a term that kills `X` and whose
  -- adjoint kills `Y`
  set a₀ : Matrix ι ι (integralAdeles (𝓞 E) E) := Y * L + Mᴴ * Xᴴ * (1 - X * L)
  have ha₀_X : a₀ * X = Y := by
    simp [a₀, hL, Matrix.mul_assoc, Matrix.sub_mul, Matrix.add_mul]
  have ha₀_Y : a₀ᴴ * Y = X := by
    simp [a₀, hM, h_gram, Matrix.mul_assoc, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub]
  obtain ⟨c, hc⟩ := exists_isUnit_add_mul_mul a₀ (Lᴴ * Yᴴ) (X * M)
  refine ⟨a₀ + (1 - a₀ * (Lᴴ * Yᴴ)) * c * (1 - X * M * a₀), hc, ?_, ?_⟩
  · simp [ha₀_X, hM, Matrix.mul_assoc, Matrix.sub_mul, Matrix.add_mul]
  · simp [ha₀_Y, hL, Matrix.mul_assoc, Matrix.sub_mul, Matrix.add_mul]

/-- **Witt's theorem over the integral finite adeles.** Let the CM field `E` contain a primitive
fourth and a primitive seventh root of unity. If `X`, `Y` are matrices over the integral finite
adeles `Ô` with left inverses over `Ô` and the same Gram matrix `Xᴴ * X = Yᴴ * Y`, then
`g * X = Y` for a unitary matrix `g` over `Ô`. -/
theorem exists_mem_unitaryGroup_mul_eq {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {X Y : Matrix ι κ (integralAdeles (𝓞 E) E)}
    {L M : Matrix κ ι (integralAdeles (𝓞 E) E)} (hL : L * X = 1) (hM : M * Y = 1)
    (h_gram : Xᴴ * X = Yᴴ * Y) :
    ∃ g ∈ Matrix.unitaryGroup ι (integralAdeles (𝓞 E) E), g * X = Y := by
  -- `aᴴ * a` fixes `X`, so does its orthonormal frame `T`, and `a * T` is unitary
  obtain ⟨a, ha, ha_X, ha_Y⟩ := exists_isUnit_mul_eq_and_conjTranspose_mul_eq hL hM h_gram
  have hdet : IsUnit (aᴴ * a).det := by
    have h := (isUnit_iff_isUnit_det a).1 ha
    rw [det_mul, det_conjTranspose]
    exact h.star.mul h
  obtain ⟨T, W, hT, hframe⟩ := (isHermitian_conjTranspose_mul_self a)
    |>.exists_eq_one_add_mul_sub_one_conjTranspose_mul_mul_eq_one h₄ h₇ hdet
  have hT_X : T * X = X := by
    simp [hT, ha_X, ha_Y, Matrix.mul_assoc, Matrix.sub_mul, Matrix.add_mul]
  refine ⟨a * T, ?_, by rw [Matrix.mul_assoc, hT_X, ha_X]⟩
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using hframe

end NumberField.IsCMField

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Finite κ] [DecidableEq κ]

/-- **Witt's theorem over the integral finite adeles, in `K₀`.** Let the CM field `E` contain a
primitive fourth and a primitive seventh root of unity. If `X`, `Y` are matrices over the
integral finite adeles `Ô` with left inverses over `Ô` and the same Gram matrix
`Xᴴ * X = Yᴴ * Y`, then some `g` in the integral subgroup `K₀` of the finite adelic unitary group
sends `X` to `Y`, as matrices over the finite adeles. -/
theorem exists_mem_integralAdelicUnitaryGroup_mul_eq {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {X Y : Matrix ι κ (integralAdeles (𝓞 E) E)}
    {L M : Matrix κ ι (integralAdeles (𝓞 E) E)} (hL : L * X = 1) (hM : M * Y = 1)
    (h_gram : Xᴴ * X = Yᴴ * Y) :
    ∃ g ∈ integralAdelicUnitaryGroup E ι,
      (((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *
        X.map Subtype.val = Y.map Subtype.val := by
  obtain ⟨g, hg, hgX⟩ := exists_mem_unitaryGroup_mul_eq h₄ h₇ hL hM h_gram
  refine ⟨integralAdelicUnitaryGroupEquiv E ι (unitarySubgroupUnitsEquiv.symm ⟨g, hg⟩),
    SetLike.coe_mem _, ?_⟩
  rw [coe_integralAdelicUnitaryGroupEquiv, TauCeti.coe_unitarySubgroupUnitsEquiv_symm_apply, ← hgX]
  ext i j
  simp [Matrix.mul_apply, FiniteAdeleRing.integralGL_apply]

/-- **Witt's theorem for orthonormal frames over the integral finite adeles.** Let the CM field
`E` contain a primitive fourth and a primitive seventh root of unity. If `X`, `Y` are matrices
over the integral finite adeles `Ô` with `Xᴴ * X = 1` and `Yᴴ * Y = 1`, then some `g` in the
integral subgroup `K₀` of the finite adelic unitary group sends `X` to `Y`. -/
theorem exists_mem_integralAdelicUnitaryGroup_mul_eq_of_conjTranspose_mul_self_eq_one
    {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    {X Y : Matrix ι κ (integralAdeles (𝓞 E) E)} (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) :
    ∃ g ∈ integralAdelicUnitaryGroup E ι,
      (((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *
        X.map Subtype.val = Y.map Subtype.val :=
  exists_mem_integralAdelicUnitaryGroup_mul_eq h₄ h₇ hX hY (hX.trans hY.symm)

end TauCeti
