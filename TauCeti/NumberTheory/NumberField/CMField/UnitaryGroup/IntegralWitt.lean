/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
import TauCeti.Algebra.Star.Unitary.Basic
import TauCeti.Data.Matrix.Block
import TauCeti.NumberTheory.NumberField.CMField.UnimodularHermitian
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Matrix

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

* `NumberField.IsCMField.exists_isUnit_mul_eq_and_conjTranspose_mul_eq`: an invertible `a` over
  `Ô` with `a * X = Y` and `aᴴ * Y = X`.
* `NumberField.IsCMField.exists_mem_unitaryGroup_mul_eq`: Witt's theorem over `Ô`.
* `TauCeti.exists_mem_integralAdelicUnitaryGroup_mul_eq`: the same, with `g ∈ K₀` acting on the
  finite adelic matrices.
* `TauCeti.exists_mem_integralAdelicUnitaryGroup_mul_eq_of_conjTranspose_mul_self_eq_one`: the case
  of orthonormal frames.
* `TauCeti.exists_mem_integralAdelicUnitaryGroup_mul_eq_of_forall_mem`: the same for matrices over
  the finite adeles with entries in `Ô`.
* `TauCeti.exists_mem_integralAdelicUnitaryGroup_smul_single_eq`: `K₀` moves a standard basis
  vector to every integral vector of norm one.
* `TauCeti.exists_mem_integralAdelicUnitaryGroup_submatrix_eq`: orthonormal integral columns are
  columns of an element of `K₀`, at any prescribed positions. The cases of the first and of the last
  columns are `TauCeti.exists_mem_integralAdelicUnitaryGroup_toCols₁_eq` and
  `TauCeti.exists_mem_integralAdelicUnitaryGroup_toCols₂_eq`.

## Method

Some `a₀` over `Ô` has `a₀ * X = Y` and `a₀ᴴ * Y = X`. Adding to it a term `(1 - a₀ * x) * c *
(1 - y * a₀)` that kills `X` and whose adjoint kills `Y` makes it invertible
(`IsDedekindDomain.FiniteAdeleRing.exists_isUnit_add_mul_mul`). Then `aᴴ * a` is an invertible
hermitian matrix fixing `X`, its orthonormal frame `T = 1 + W * (aᴴ * a - 1)`
(`Matrix.IsHermitian.exists_eq_one_add_mul_sub_one_conjTranspose_mul_mul_eq_one`) also fixes
`X`, and `a * T` is unitary and sends `X` to `Y`.

## References

* U. A. First, *Witt's extension theorem for quadratic spaces over semiperfect rings*, J. Pure
  Appl. Algebra 219 (2015), Corollary 4.9.
* Ported from `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`
  (Apache 2.0; it descends from `lsernau/grh-lean`), file
  `src/Lib/Adelic/Witt/WittTheorem.lean` (`New.IsPrimitiveMatrix.exists_map_subtype_eq`,
  `New.exists_isUnit_mul_eq_and_conjTranspose_mul_eq`, `New.witt_Ô`, `New.witt_Ô_of_orthonormal`).
  The ported auxiliary results live in `TauCeti.Algebra.Ring.Idempotent.Units`,
  `TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Matrix`,
  `TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm` and
  `TauCeti.NumberTheory.NumberField.CMField.UnimodularHermitian`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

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

/-- **Witt's theorem over the integral finite adeles, for finite adelic matrices.** Let the CM
field `E` contain a primitive fourth and a primitive seventh root of unity. If `X`, `Y` are
matrices over the finite adeles with entries in `Ô`, with left inverses with entries in `Ô`, and
with the same Gram matrix `Xᴴ * X = Yᴴ * Y`, then some `g` in the integral subgroup `K₀` of the
finite adelic unitary group sends `X` to `Y`. -/
theorem exists_mem_integralAdelicUnitaryGroup_mul_eq_of_forall_mem {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {X Y : Matrix ι κ 𝔸ᶠ[E]}
    {L M : Matrix κ ι 𝔸ᶠ[E]} (hX : ∀ i j, X i j ∈ integralAdeles (𝓞 E) E)
    (hY : ∀ i j, Y i j ∈ integralAdeles (𝓞 E) E) (hL : ∀ j i, L j i ∈ integralAdeles (𝓞 E) E)
    (hM : ∀ j i, M j i ∈ integralAdeles (𝓞 E) E) (hLX : L * X = 1) (hMY : M * Y = 1)
    (h_gram : Xᴴ * X = Yᴴ * Y) :
    ∃ g ∈ integralAdelicUnitaryGroup E ι,
      (((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) * X = Y := by
  -- Read the four matrices over `Ô`; the three identities hold there entrywise.
  refine exists_mem_integralAdelicUnitaryGroup_mul_eq h₄ h₇
    (X := of fun i j ↦ ⟨X i j, hX i j⟩) (Y := of fun i j ↦ ⟨Y i j, hY i j⟩)
    (L := of fun j i ↦ ⟨L j i, hL j i⟩) (M := of fun j i ↦ ⟨M j i, hM j i⟩) ?_ ?_ ?_
  all_goals refine Matrix.ext fun j j' ↦ Subtype.ext ?_
  · simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using congrArg (· j j') hLX
  · simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using congrArg (· j j') hMY
  · simpa [Matrix.mul_apply] using congrArg (· j j') h_gram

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

/-- **Witt's theorem over the integral finite adeles for one vector.** Let the CM field `E`
contain a primitive fourth and a primitive seventh root of unity. Every vector `z` of norm one
with integral entries is `k e` for a standard basis vector `e` and some `k ∈ K₀`. -/
theorem exists_mem_integralAdelicUnitaryGroup_smul_single_eq {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) (i₀ : ι) {z : ι → 𝔸ᶠ[E]}
    (hz : ∀ i, z i ∈ integralAdeles (𝓞 E) E) (hzz : star z ⬝ᵥ z = 1) :
    ∃ k : integralAdelicUnitaryGroup E ι, k • (Pi.single i₀ 1 : ι → 𝔸ᶠ[E]) = z := by
  let X : Matrix ι Unit (integralAdeles (𝓞 E) E) := Matrix.of fun i _ ↦
    (Pi.single i₀ 1 : ι → integralAdeles (𝓞 E) E) i
  let Y : Matrix ι Unit (integralAdeles (𝓞 E) E) := Matrix.of fun i _ ↦ ⟨z i, hz i⟩
  have hX : Xᴴ * X = 1 := by
    refine Matrix.ext fun a b ↦ Subtype.ext ?_
    simp [X, Matrix.mul_apply, Pi.single_apply, apply_ite]
  have hY : Yᴴ * Y = 1 := by
    refine Matrix.ext fun a b ↦ Subtype.ext ?_
    have hYY : ((Yᴴ * Y) a b : 𝔸ᶠ[E]) = star z ⬝ᵥ z := by simp [Y, Matrix.mul_apply, dotProduct]
    rw [hYY, hzz]
    simp
  obtain ⟨k, hk, hkXY⟩ :=
    exists_mem_integralAdelicUnitaryGroup_mul_eq_of_conjTranspose_mul_self_eq_one h₄ h₇ hX hY
  have hXe : X.map Subtype.val = Matrix.of fun i _ ↦ (Pi.single i₀ 1 : ι → 𝔸ᶠ[E]) i := by
    ext i _
    by_cases hi : i = i₀ <;> simp [X, hi]
  rw [hXe] at hkXY
  exact ⟨⟨k, hk⟩, funext fun i ↦ congrFun (congrFun hkXY i) ()⟩

/-- **Orthonormal integral columns are columns of `K₀`.** Let the CM field `E` contain a primitive
fourth and a primitive seventh root of unity. If `Z` is a matrix over the finite adeles with entries
in `Ô` and `Zᴴ * Z = 1`, and `f` is an injective map from its columns to the indices of its rows,
then some `k` in the integral subgroup `K₀` of the finite adelic unitary group has the column `j` of
`Z` as its column `f j`, for all `j`. -/
theorem exists_mem_integralAdelicUnitaryGroup_submatrix_eq {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {f : κ → ι} (hf : Function.Injective f)
    {Z : Matrix ι κ 𝔸ᶠ[E]} (hZ : ∀ i j, Z i j ∈ integralAdeles (𝓞 E) E) (hZZ : Zᴴ * Z = 1) :
    ∃ k ∈ integralAdelicUnitaryGroup E ι,
      (((k : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).submatrix id f =
        Z := by
  set X : Matrix ι κ 𝔸ᶠ[E] := (1 : Matrix ι ι 𝔸ᶠ[E]).submatrix id f with hX_def
  have hX (i : ι) (j : κ) : X i j ∈ integralAdeles (𝓞 E) E := by
    rw [hX_def, submatrix_apply, Matrix.one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  have hXX : Xᴴ * X = 1 := by
    rw [hX_def, conjTranspose_submatrix, conjTranspose_one]
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, hf.eq_iff]
  obtain ⟨k, hk, hkZ⟩ := exists_mem_integralAdelicUnitaryGroup_mul_eq_of_forall_mem h₄ h₇ hX hZ
    (fun j i ↦ star_mem_integralAdeles_iff.2 (hX i j))
    (fun j i ↦ star_mem_integralAdeles_iff.2 (hZ i j)) hXX hZZ (hXX.trans hZZ.symm)
  refine ⟨k, hk, ?_⟩
  rw [← hkZ]
  ext i j
  simp [hX_def, Matrix.mul_apply, Matrix.one_apply]

omit [Finite κ] in
/-- **Orthonormal integral columns are first columns of `K₀`.** Let the CM field `E` contain a
primitive fourth and a primitive seventh root of unity. If `Z` is a matrix of `m` columns over the
finite adeles with entries in `Ô` and `Zᴴ * Z = 1`, then some `k` in the integral subgroup `K₀` of
the finite adelic unitary group of rank `m + n` has `Z` as its first block of columns. -/
theorem exists_mem_integralAdelicUnitaryGroup_toCols₁_eq [Fintype κ] {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {Z : Matrix (ι ⊕ κ) ι 𝔸ᶠ[E]}
    (hZ : ∀ i j, Z i j ∈ integralAdeles (𝓞 E) E) (hZZ : Zᴴ * Z = 1) :
    ∃ k ∈ integralAdelicUnitaryGroup E (ι ⊕ κ),
      (((k : finiteAdelicUnitaryGroup E (ι ⊕ κ)) : GL (ι ⊕ κ) 𝔸ᶠ[E]) :
        Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]).toCols₁ = Z := by
  obtain ⟨k, hk, hkZ⟩ :=
    exists_mem_integralAdelicUnitaryGroup_submatrix_eq h₄ h₇ Sum.inl_injective hZ hZZ
  exact ⟨k, hk, by ext i j; simp [← hkZ]⟩

omit [Finite κ] in
/-- **Orthonormal integral columns are last columns of `K₀`.** This is
`TauCeti.exists_mem_integralAdelicUnitaryGroup_toCols₁_eq` for the last block of columns: a matrix
`Z` of `n` columns with entries in `Ô` and `Zᴴ * Z = 1` is the last block of columns of some `k` in
the integral subgroup `K₀` of rank `m + n`. -/
theorem exists_mem_integralAdelicUnitaryGroup_toCols₂_eq [Fintype κ] {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {Z : Matrix (ι ⊕ κ) κ 𝔸ᶠ[E]}
    (hZ : ∀ i j, Z i j ∈ integralAdeles (𝓞 E) E) (hZZ : Zᴴ * Z = 1) :
    ∃ k ∈ integralAdelicUnitaryGroup E (ι ⊕ κ),
      (((k : finiteAdelicUnitaryGroup E (ι ⊕ κ)) : GL (ι ⊕ κ) 𝔸ᶠ[E]) :
        Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]).toCols₂ = Z := by
  obtain ⟨k, hk, hkZ⟩ :=
    exists_mem_integralAdelicUnitaryGroup_submatrix_eq h₄ h₇ Sum.inr_injective hZ hZZ
  exact ⟨k, hk, by ext i j; simp [← hkZ]⟩

end TauCeti
