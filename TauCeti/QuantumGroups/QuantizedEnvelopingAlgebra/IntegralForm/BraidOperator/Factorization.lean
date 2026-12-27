/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.BraidOperator.Piece
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.SimpleRootDecomposition
import TauCeti.Algebra.DirectSum.Submodule
import TauCeti.Algebra.Module.Submodule.Map

/-!
# Graded factorization of the integral form at a simple root

Let `A = ℤ[v, v⁻¹]`, let `U_A^+` and `U_A^-` be the halves of the integral form of the quantized
enveloping algebra of a Cartan datum, and let `Tᵢ` be Lusztig's braid operator, for `v` with every
`vⱼ = v^(dⱼ)` generic. Every element of `U_A^+` is uniquely `∑ sₙ Eᵢ^(n)` with
`sₙ ∈ U_A^+ ∩ Tᵢ(U_A^+)`, and uniquely `∑ Eᵢ^(n) sₙ` with `sₙ ∈ U_A^+ ∩ Tᵢ⁻¹(U_A^+)`. This file
proves both statements for each degree `β` in the root lattice, and the same for `U_A^-` and the
`Fᵢ^(n)`.

The first statement is the decomposition of `U_A^+` with coefficients in the kernel of the right
skew derivative, which is `U_A^+ ∩ Tᵢ(U_A^+)`, taken degree by degree. The other three follow by the
anti-involution `reverse` and the Chevalley involution.

## Main definitions and results

* `integralFormPositiveRemoveRightKer_eq_inf_map_braidOperator`: the kernel of the right skew
  derivative on `U_A^+` is `U_A^+ ∩ Tᵢ(U_A^+)`.
* `integralFormPositivePieceEquiv`, `integralFormPositivePieceEquivLeft`: the part of degree `β` of
  `U_A^+` is the direct sum over `n` of the parts of degree `β - n αᵢ` of `U_A^+ ∩ Tᵢ(U_A^+)`, and
  of those of `U_A^+ ∩ Tᵢ⁻¹(U_A^+)`.
* `integralFormNegativePieceEquiv`, `integralFormNegativePieceEquivLeft`: the part of degree `β` of
  `U_A^-` is the direct sum over `n` of the parts of degree `β + n αᵢ` of `U_A^- ∩ Tᵢ(U_A^-)`, and
  of those of `U_A^- ∩ Tᵢ⁻¹(U_A^-)`.
* `coe_integralFormPositivePieceEquiv_symm_apply` and its three variants: the inverses as sums
  `∑ cₙ Eᵢ^(n)`, `∑ Eᵢ^(n) cₙ`, `∑ cₙ Fᵢ^(n)` and `∑ Fᵢ^(n) cₙ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapters 38 and 41.
-/

public section

noncomputable section

open DirectSum LaurentPolynomial Finset

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y} {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]

local notation "v" => laurentParameter K
local notation "U" => QuantizedEnvelopingAlgebra D (laurentParameter K)
local notation "E^(" i ", " n ")" => quantumDividedPower (laurentParameter K ^ D.symmetrizer i)
  (e D (laurentParameter K) i) n

variable (hgen : ∀ i, IsGenericQuantumParameter (laurentParameter K ^ D.symmetrizer i))

/-! ### The factorization with `Eᵢ^(n)` on the right -/

/-- The elements of `U_A^+` killed by the right skew derivative `Rᵢ` are those of
`U_A^+ ∩ Tᵢ(U_A^+)`. -/
theorem integralFormPositiveRemoveRightKer_eq_inf_map_braidOperator (i : ι) :
    integralFormPositiveRemoveRightKer D K i = integralFormPositive D K ⊓
      (integralFormPositive D K).map
        ((braidOperator hgen i).toAlgHom.restrictScalars ℤ[T;T⁻¹]) := by
  rw [integralFormPositive_inf_map_braidOperator]
  ext x
  rw [mem_integralFormPositiveRemoveRightKer, Algebra.mem_inf, Subalgebra.mem_restrictScalars,
    Subalgebra.mem_map]
  simp only [mem_halfRemoveRightKer]

/-- An element of `U_A^+` is killed by the right skew derivative `Rᵢ` exactly when `Tᵢ⁻¹` maps it
into `U_A^+`. -/
theorem mem_integralFormPositiveRemoveRightKer_iff_braidOperator_symm {i : ι} {x : U} :
    x ∈ integralFormPositiveRemoveRightKer D K i ↔
      x ∈ integralFormPositive D K ∧ (braidOperator hgen i).symm x ∈ integralFormPositive D K := by
  rw [integralFormPositiveRemoveRightKer_eq_inf_map_braidOperator hgen, Algebra.mem_inf,
    Subalgebra.mem_map]
  -- on elements, the algebra map of `Tᵢ` over `A` is `Tᵢ` by definition
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨_, h, (braidOperator hgen i).apply_symm_apply x⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact ((braidOperator hgen i).symm_apply_apply y).symm ▸ hy

private theorem mul_quantumDividedPower_mem {i : ι} {β : ι →₀ ℤ} {n : ℕ} {s : U}
    (hs : s ∈ integralFormPositiveBraidPiece hgen i (β - n • Finsupp.single i 1)) :
    s * E^(i, n) ∈ integralFormPositivePiece D K β := by
  obtain ⟨h1, h2⟩ := mem_integralFormPositivePiece.1
    ((mem_integralFormPositiveBraidPiece hgen).1 hs).1
  refine mem_integralFormPositivePiece.2
    ⟨mul_mem h1 (quantumDividedPower_e_mem_integralFormPositive i n), ?_⟩
  simpa using SetLike.mul_mem_graded h2
    (quantumDividedPower_e_mem_gradedPiece (D := D) (q := v) i n)

/-- The map `(sₙ) ↦ ∑ sₙ Eᵢ^(n)`. -/
private def braidPieceSum (i : ι) (β : ι →₀ ℤ) :
    (⨁ n : ℕ, integralFormPositiveBraidPiece hgen i (β - n • Finsupp.single i 1)) →ₗ[ℤ[T;T⁻¹]]
      integralFormPositivePiece D K β :=
  toModule _ ℕ _ fun n => ((LinearMap.mulRight ℤ[T;T⁻¹] (E^(i, n))).comp
    (Submodule.subtype _)).codRestrict _ fun s => mul_quantumDividedPower_mem hgen s.property

private theorem coe_braidPieceSum_lof (i : ι) (β : ι →₀ ℤ) (n : ℕ)
    (s : integralFormPositiveBraidPiece hgen i (β - n • Finsupp.single i 1)) :
    (braidPieceSum hgen i β (lof ℤ[T;T⁻¹] ℕ _ n s) : U) = s * E^(i, n) := by
  rw [braidPieceSum, toModule_lof]
  -- the restricted map is `mulRight` after the inclusion, which is `s ↦ s * Eᵢ^(n)` by definition
  exact LinearMap.codRestrict_apply _ _ _

private theorem coe_braidPieceSum {i : ι} {β : ι →₀ ℤ}
    [∀ (n : ℕ) (x : integralFormPositiveBraidPiece hgen i (β - n • Finsupp.single i 1)),
      Decidable (x ≠ 0)]
    (c : ⨁ n : ℕ, integralFormPositiveBraidPiece hgen i (β - n • Finsupp.single i 1)) :
    (braidPieceSum hgen i β c : U) = ∑ n ∈ DFinsupp.support c, (c n : U) * E^(i, n) := by
  rw [DirectSum.linearMap_apply_eq_sum_support, AddSubmonoidClass.coe_finsetSum]
  exact sum_congr rfl fun n _ => coe_braidPieceSum_lof hgen i β n (c n)

private theorem braidPieceSum_injective (i : ι) (β : ι →₀ ℤ) :
    Function.Injective (braidPieceSum hgen i β) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro c hc
  -- `c` as a sequence in the kernel of the skew derivative
  let s : ℕ →₀ integralFormPositiveRemoveRightKer D K i := Finsupp.onFinset (DFinsupp.support c)
    (fun n => ⟨c n, (mem_integralFormPositiveRemoveRightKer_iff_braidOperator_symm hgen).2
      (((mem_integralFormPositiveBraidPiece hgen).1 (c n).property).imp_left
        fun h => (mem_integralFormPositivePiece.1 h).1)⟩)
    fun n hn => DFinsupp.mem_support_iff.2 fun h => hn (Subtype.ext (by simp [h]))
  have hs : integralFormPositiveDecomposition D K i (hgen i) s = 0 := Subtype.ext <| by
    rw [coe_integralFormPositiveDecomposition_apply, Finsupp.onFinset_sum _ fun _ => by simp]
    rw [ZeroMemClass.coe_zero, ← ZeroMemClass.coe_zero (integralFormPositivePiece D K β), ← hc,
      coe_braidPieceSum]
  rw [LinearEquiv.map_eq_zero_iff] at hs
  refine DFinsupp.ext fun n => Subtype.ext ?_
  have h : (s n : U) = 0 := by simp [hs]
  simpa [s] using h

private theorem braidPieceSum_surjective (i : ι) (β : ι →₀ ℤ) :
    Function.Surjective (braidPieceSum hgen i β) := by
  rintro ⟨x, hx⟩
  obtain ⟨hxA, hxβ⟩ := mem_integralFormPositivePiece.1 hx
  let s := (integralFormPositiveDecomposition D K i (hgen i)).symm ⟨x, hxA⟩
  have hsum : ∑ n ∈ s.support, (s n : U) * E^(i, n) = x := by
    have h := coe_integralFormPositiveDecomposition_apply (hgen i) s
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  have ht (n : ℕ) : (decompose (gradedPiece D v) (s n : U) (β - n • Finsupp.single i 1) : U) ∈
      integralFormPositiveBraidPiece hgen i (β - n • Finsupp.single i 1) :=
    have h := (mem_integralFormPositiveRemoveRightKer_iff_braidOperator_symm hgen).1 (s n).property
    decompose_mem_integralFormPositiveBraidPiece hgen h.1 h.2 _
  refine ⟨∑ n ∈ s.support, lof ℤ[T;T⁻¹] ℕ _ n ⟨_, ht n⟩, Subtype.ext ?_⟩
  rw [map_sum, AddSubmonoidClass.coe_finsetSum]
  simp only [coe_braidPieceSum_lof]
  conv_rhs => rw [← decompose_of_mem_same _ hxβ, ← hsum, decompose_sum, DirectSum.sum_apply,
    AddSubmonoidClass.coe_finsetSum]
  refine sum_congr rfl fun n _ => ?_
  rw [← coe_decompose_mul_add_of_right_mem (gradedPiece D v)
    (quantumDividedPower_e_mem_gradedPiece (D := D) (q := v) i n), sub_add_cancel]

/-- **Integral factorization of `U_A^+` at a simple root, right form.** The part of degree `β` of
`U_A^+` is the direct sum over `n` of the parts of degree `β - n αᵢ` of `U_A^+ ∩ Tᵢ(U_A^+)`. The
inverse maps `(sₙ)` to `∑ sₙ Eᵢ^(n)`. -/
def integralFormPositivePieceEquiv (i : ι) (β : ι →₀ ℤ) :
    integralFormPositivePiece D K β ≃ₗ[ℤ[T;T⁻¹]]
      ⨁ n : ℕ, integralFormPositiveBraidPiece hgen i (β - n • Finsupp.single i 1) :=
  (LinearEquiv.ofBijective (braidPieceSum hgen i β)
    ⟨braidPieceSum_injective hgen i β, braidPieceSum_surjective hgen i β⟩).symm

@[simp]
theorem coe_integralFormPositivePieceEquiv_symm_lof (i : ι) (β : ι →₀ ℤ) (n : ℕ)
    (s : integralFormPositiveBraidPiece hgen i (β - n • Finsupp.single i 1)) :
    ((integralFormPositivePieceEquiv hgen i β).symm (lof ℤ[T;T⁻¹] ℕ _ n s) : U) = s * E^(i, n) := by
  rw [integralFormPositivePieceEquiv, LinearEquiv.symm_symm]
  exact (congrArg Subtype.val (LinearEquiv.ofBijective_apply _ _)).trans
    (coe_braidPieceSum_lof hgen i β n s)

/-- The inverse of `integralFormPositivePieceEquiv` maps `(cₙ)` to `∑ cₙ Eᵢ^(n)`. -/
theorem coe_integralFormPositivePieceEquiv_symm_apply {i : ι} {β : ι →₀ ℤ}
    [∀ (n : ℕ) (x : integralFormPositiveBraidPiece hgen i (β - n • Finsupp.single i 1)),
      Decidable (x ≠ 0)]
    (c : ⨁ n : ℕ, integralFormPositiveBraidPiece hgen i (β - n • Finsupp.single i 1)) :
    ((integralFormPositivePieceEquiv hgen i β).symm c : U) =
      ∑ n ∈ DFinsupp.support c, (c n : U) * E^(i, n) := by
  rw [integralFormPositivePieceEquiv, LinearEquiv.symm_symm]
  exact (congrArg Subtype.val (LinearEquiv.ofBijective_apply _ _)).trans
    (coe_braidPieceSum hgen c)

/-! ### The other three factorizations -/

variable (D K) in
/-- The anti-involution `reverse` as an `A`-linear map. -/
private abbrev reverseA : U ≃ₗ[ℤ[T;T⁻¹]] U := (reverse D v).restrictScalars ℤ[T;T⁻¹]

variable (D K) in
/-- The Chevalley involution as an `A`-linear map. -/
private abbrev chevalleyA : U ≃ₗ[ℤ[T;T⁻¹]] U :=
  (chevalleyInvolution D v).toLinearEquiv.restrictScalars ℤ[T;T⁻¹]

/-- **Integral factorization of `U_A^+` at a simple root, left form.** The part of degree `β` of
`U_A^+` is the direct sum over `n` of the parts of degree `β - n αᵢ` of `U_A^+ ∩ Tᵢ⁻¹(U_A^+)`. The
inverse maps `(sₙ)` to `∑ Eᵢ^(n) sₙ`. -/
def integralFormPositivePieceEquivLeft (i : ι) (β : ι →₀ ℤ) :
    integralFormPositivePiece D K β ≃ₗ[ℤ[T;T⁻¹]]
      ⨁ n : ℕ, integralFormPositiveBraidSymmPiece hgen i (β - n • Finsupp.single i 1) :=
  DirectSum.congrSubmodules (reverseA D K)
    (Submodule.map_equiv_eq_iff.2 fun x =>
      ⟨fun h => reverse_reverse D v x ▸ reverse_mem_integralFormPositivePiece h,
        reverse_mem_integralFormPositivePiece⟩)
    (fun _ => Submodule.map_equiv_eq_iff.2 fun _ =>
      reverse_mem_integralFormPositiveBraidSymmPiece_iff hgen)
    (integralFormPositivePieceEquiv hgen i β)

@[simp]
theorem coe_integralFormPositivePieceEquivLeft_symm_lof (i : ι) (β : ι →₀ ℤ) (n : ℕ)
    (s : integralFormPositiveBraidSymmPiece hgen i (β - n • Finsupp.single i 1)) :
    ((integralFormPositivePieceEquivLeft hgen i β).symm (lof ℤ[T;T⁻¹] ℕ _ n s) : U) =
      E^(i, n) * s := by
  rw [integralFormPositivePieceEquivLeft]
  refine (DirectSum.coe_congrSubmodules_symm_lof (reverseA D K)
    (S' := fun n => integralFormPositiveBraidSymmPiece hgen i (β - n • Finsupp.single i 1))
    _ _ _ n s).trans <|
    (congrArg (reverseA D K)
      (coe_integralFormPositivePieceEquiv_symm_lof hgen i β n _)).trans ?_
  simp

/-- The inverse of `integralFormPositivePieceEquivLeft` maps `(cₙ)` to `∑ Eᵢ^(n) cₙ`. -/
theorem coe_integralFormPositivePieceEquivLeft_symm_apply {i : ι} {β : ι →₀ ℤ}
    [∀ (n : ℕ) (x : integralFormPositiveBraidSymmPiece hgen i (β - n • Finsupp.single i 1)),
      Decidable (x ≠ 0)]
    (c : ⨁ n : ℕ, integralFormPositiveBraidSymmPiece hgen i (β - n • Finsupp.single i 1)) :
    ((integralFormPositivePieceEquivLeft hgen i β).symm c : U) =
      ∑ n ∈ DFinsupp.support c, E^(i, n) * (c n : U) := by
  refine (DirectSum.linearMap_apply_eq_sum_support ((Submodule.subtype _).comp
    (integralFormPositivePieceEquivLeft hgen i β).symm.toLinearMap) c).trans <|
    sum_congr rfl fun n _ => coe_integralFormPositivePieceEquivLeft_symm_lof hgen i β n (c n)

local notation "F^(" i ", " n ")" => quantumDividedPower (laurentParameter K ^ D.symmetrizer i)
  (f D (laurentParameter K) i) n

/-- **Integral factorization of `U_A^-` at a simple root, right form.** The part of degree `β` of
`U_A^-` is the direct sum over `n` of the parts of degree `β + n αᵢ` of `U_A^- ∩ Tᵢ(U_A^-)`. The
inverse maps `(sₙ)` to `∑ sₙ Fᵢ^(n)`. -/
def integralFormNegativePieceEquiv (i : ι) (β : ι →₀ ℤ) :
    integralFormNegativePiece D K β ≃ₗ[ℤ[T;T⁻¹]]
      ⨁ n : ℕ, integralFormNegativeBraidPiece hgen i (β + n • Finsupp.single i 1) :=
  DirectSum.congrSubmodules (chevalleyA D K)
    (Submodule.map_equiv_eq_iff.2 fun _ => chevalleyInvolution_mem_integralFormNegativePiece_iff)
    (fun _ => Submodule.map_equiv_eq_iff.2 fun _ =>
      (chevalleyInvolution_mem_integralFormNegativeBraidPiece_iff hgen).trans <| by rw [neg_add'])
    (integralFormPositivePieceEquiv hgen i (-β))

@[simp]
theorem coe_integralFormNegativePieceEquiv_symm_lof (i : ι) (β : ι →₀ ℤ) (n : ℕ)
    (s : integralFormNegativeBraidPiece hgen i (β + n • Finsupp.single i 1)) :
    ((integralFormNegativePieceEquiv hgen i β).symm (lof ℤ[T;T⁻¹] ℕ _ n s) : U) = s * F^(i, n) := by
  rw [integralFormNegativePieceEquiv]
  refine (DirectSum.coe_congrSubmodules_symm_lof (chevalleyA D K)
    (S' := fun n => integralFormNegativeBraidPiece hgen i (β + n • Finsupp.single i 1))
    _ _ _ n s).trans <|
    (congrArg (chevalleyA D K)
      (coe_integralFormPositivePieceEquiv_symm_lof hgen i (-β) n _)).trans ?_
  simp

/-- The inverse of `integralFormNegativePieceEquiv` maps `(cₙ)` to `∑ cₙ Fᵢ^(n)`. -/
theorem coe_integralFormNegativePieceEquiv_symm_apply {i : ι} {β : ι →₀ ℤ}
    [∀ (n : ℕ) (x : integralFormNegativeBraidPiece hgen i (β + n • Finsupp.single i 1)),
      Decidable (x ≠ 0)]
    (c : ⨁ n : ℕ, integralFormNegativeBraidPiece hgen i (β + n • Finsupp.single i 1)) :
    ((integralFormNegativePieceEquiv hgen i β).symm c : U) =
      ∑ n ∈ DFinsupp.support c, (c n : U) * F^(i, n) := by
  refine (DirectSum.linearMap_apply_eq_sum_support ((Submodule.subtype _).comp
    (integralFormNegativePieceEquiv hgen i β).symm.toLinearMap) c).trans <|
    sum_congr rfl fun n _ => coe_integralFormNegativePieceEquiv_symm_lof hgen i β n (c n)

/-- **Integral factorization of `U_A^-` at a simple root, left form.** The part of degree `β` of
`U_A^-` is the direct sum over `n` of the parts of degree `β + n αᵢ` of `U_A^- ∩ Tᵢ⁻¹(U_A^-)`. The
inverse maps `(sₙ)` to `∑ Fᵢ^(n) sₙ`. -/
def integralFormNegativePieceEquivLeft (i : ι) (β : ι →₀ ℤ) :
    integralFormNegativePiece D K β ≃ₗ[ℤ[T;T⁻¹]]
      ⨁ n : ℕ, integralFormNegativeBraidSymmPiece hgen i (β + n • Finsupp.single i 1) :=
  DirectSum.congrSubmodules (chevalleyA D K)
    (Submodule.map_equiv_eq_iff.2 fun _ => chevalleyInvolution_mem_integralFormNegativePiece_iff)
    (fun _ => Submodule.map_equiv_eq_iff.2 fun _ =>
      (chevalleyInvolution_mem_integralFormNegativeBraidSymmPiece_iff hgen).trans <| by
        rw [neg_add'])
    (integralFormPositivePieceEquivLeft hgen i (-β))

@[simp]
theorem coe_integralFormNegativePieceEquivLeft_symm_lof (i : ι) (β : ι →₀ ℤ) (n : ℕ)
    (s : integralFormNegativeBraidSymmPiece hgen i (β + n • Finsupp.single i 1)) :
    ((integralFormNegativePieceEquivLeft hgen i β).symm (lof ℤ[T;T⁻¹] ℕ _ n s) : U) =
      F^(i, n) * s := by
  rw [integralFormNegativePieceEquivLeft]
  refine (DirectSum.coe_congrSubmodules_symm_lof (chevalleyA D K)
    (S' := fun n => integralFormNegativeBraidSymmPiece hgen i (β + n • Finsupp.single i 1))
    _ _ _ n s).trans <|
    (congrArg (chevalleyA D K)
      (coe_integralFormPositivePieceEquivLeft_symm_lof hgen i (-β) n _)).trans ?_
  simp

/-- The inverse of `integralFormNegativePieceEquivLeft` maps `(cₙ)` to `∑ Fᵢ^(n) cₙ`. -/
theorem coe_integralFormNegativePieceEquivLeft_symm_apply {i : ι} {β : ι →₀ ℤ}
    [∀ (n : ℕ) (x : integralFormNegativeBraidSymmPiece hgen i (β + n • Finsupp.single i 1)),
      Decidable (x ≠ 0)]
    (c : ⨁ n : ℕ, integralFormNegativeBraidSymmPiece hgen i (β + n • Finsupp.single i 1)) :
    ((integralFormNegativePieceEquivLeft hgen i β).symm c : U) =
      ∑ n ∈ DFinsupp.support c, F^(i, n) * (c n : U) := by
  refine (DirectSum.linearMap_apply_eq_sum_support ((Submodule.subtype _).comp
    (integralFormNegativePieceEquivLeft hgen i β).symm.toLinearMap) c).trans <|
    sum_congr rfl fun n _ => coe_integralFormNegativePieceEquivLeft_symm_lof hgen i β n (c n)

end TauCeti.QuantizedEnvelopingAlgebra
