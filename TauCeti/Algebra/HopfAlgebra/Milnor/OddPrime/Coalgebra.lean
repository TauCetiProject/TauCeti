/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AddChar.Int
public import TauCeti.Algebra.HopfAlgebra.Milnor.OddPrime.Basic
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Hopf
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import TauCeti.RingTheory.GradedAlgebra.Generators
import TauCeti.RingTheory.TensorProduct.SquareZero

/-!
# The coproduct of the odd-primary Milnor Hopf algebra

Let `R` be a commutative ring of exponential characteristic `p`, for example `𝔽_p`. Milnor's
coproduct on `C = Λ(τ₀, τ₁, …) ⊗ R[ξ₁, ξ₂, …]` is given by

* `Δ ξₙ = ∑_{i + j = n} ξᵢ ^ p ^ j ⊗ ξⱼ`,
* `Δ τₙ = τₙ ⊗ 1 + ∑_{i + j = n} ξᵢ ^ p ^ j ⊗ τⱼ`,

where `ξ₀ = 1`. It is multiplicative for the Koszul-signed product
`(a ⊗ b) (c ⊗ d) = (-1) ^ (|b| |c|) (a c ⊗ b d)` on `C ⊗ C`, and, unless `2 = 0` in `R`, not for
the ordinary product: for the latter `Δ τₙ` would not square to zero. The signs disappear from the
coalgebra axioms, which only concern the underlying modules. So `C` is a coalgebra in the usual
sense, and its linear dual is an associative algebra under convolution. The conjugation of `C` is
not constructed here.

## Main definitions

* `TauCeti.OddPrimeMilnorHopfAlgebra.gradedComul`: the coproduct, as a homomorphism of graded
  algebras to the signed tensor square.
* `TauCeti.OddPrimeMilnorHopfAlgebra.instCoalgebra`: the coalgebra structure.
* `TauCeti.OddPrimeMilnorHopfAlgebra.toMilnorCoalgHom`: the projection to `R[ξ₁, ξ₂, …]` which
  annihilates the `τₙ`, as a homomorphism of coalgebras.

## Main results

* `TauCeti.OddPrimeMilnorHopfAlgebra.comul_tau`, `TauCeti.OddPrimeMilnorHopfAlgebra.comul_ofMilnor`:
  the coproduct of `τₙ`, and of the elements of `R[ξ₁, ξ₂, …]`.
* `TauCeti.OddPrimeMilnorHopfAlgebra.comul_tau_mul`: the coproduct of `τₙ x`, on ordinary tensors.

## References

* J. Milnor, *The Steenrod algebra and its dual*, Ann. of Math. (2) 67 (1958), 150–171, §5.
-/

public section

open Finset
open scoped TensorProduct

namespace TauCeti

namespace OddPrimeMilnorHopfAlgebra

open MilnorHopfAlgebra (xi)

universe u
variable {R : Type u} [CommRing R] {p : ℕ}

local notation "𝒞" => grading R p
local notation "χ" => koszulBichar R (ι := ℤ)

variable (R p) in
/-- The tensor square with the Koszul-signed product. -/
private abbrev BraidedSquare : Type u := BraidedTensorProduct R 𝒞 𝒞 χ

local infixl:100 " ⊠ " => BraidedTensorProduct.tmul 𝒞 𝒞 χ

private theorem ofMilnor_basis_mem (c : ℕ →₀ ℕ) :
    ofMilnor R p (MilnorHopfAlgebra.monomialBasis R p c) ∈
      𝒞 (2 * c.sum fun s k ↦ k * ((p : ℤ) ^ (s + 1) - 1)) := by
  have := basis_mem_grading (R := R) (p := p) (∅, c)
  convert this using 1
  · simp [degree_def, Finsupp.mul_sum, mul_left_comm]
  · simp [basis_apply]

/-- Elements of `R[ξ₁, ξ₂, …]` in the second factor have even degree, and so give no sign. -/
private theorem tmul_ofMilnor_mul_tmul (s : MilnorHopfAlgebra R p)
    (a c d : OddPrimeMilnorHopfAlgebra R p) :
    a ⊠ ofMilnor R p s * c ⊠ d = (a * c) ⊠ (ofMilnor R p s * d) := by
  induction (MilnorHopfAlgebra.monomialBasis R p).mem_span s using Submodule.span_induction with
  | zero => simp
  | add s t _ _ hs ht => simp only [map_add, BraidedTensorProduct.tmul_add, add_mul, hs, ht]
  | smul r s _ hs => simp only [map_smul, BraidedTensorProduct.tmul_smul, smul_mul_assoc, hs]
  | mem s hs =>
    obtain ⟨e, rfl⟩ := hs
    rw [BraidedTensorProduct.tmul_mul_tmul_of_mem_left 𝒞 𝒞 χ _ (ofMilnor_basis_mem e),
      koszulBichar_two_mul, map_one, GradedAlgHom.coe_one, id_eq]

/-- Elements of `R[ξ₁, ξ₂, …]` in the first factor have even degree, and so give no sign. -/
private theorem tmul_mul_ofMilnor_tmul (s : MilnorHopfAlgebra R p)
    (a b d : OddPrimeMilnorHopfAlgebra R p) :
    a ⊠ b * ofMilnor R p s ⊠ d = (a * ofMilnor R p s) ⊠ (b * d) := by
  induction (MilnorHopfAlgebra.monomialBasis R p).mem_span s using Submodule.span_induction with
  | zero => simp
  | add s t _ _ hs ht => simp only [map_add, BraidedTensorProduct.add_tmul, mul_add, hs, ht]
  | smul r s _ hs => simp only [map_smul, BraidedTensorProduct.smul_tmul, mul_smul_comm, hs]
  | mem s hs =>
    obtain ⟨e, rfl⟩ := hs
    rw [BraidedTensorProduct.tmul_mul_tmul_of_mem_right 𝒞 𝒞 χ _ _ (ofMilnor_basis_mem e),
      show BraidedTensorProduct.rightRescaleChar χ _ = 1 from AddChar.ext _ _ fun j ↦ by
        rw [BraidedTensorProduct.rightRescaleChar_apply, koszulBichar_comm,
          koszulBichar_two_mul, one_apply], map_one, GradedAlgHom.coe_one, id_eq]

/-- The two terms `τₙ ⊗ 1` and `s ⊗ τₖ` of the coproducts of the exterior generators anticommute. -/
private theorem tau_cross (n k : ℕ) (s : MilnorHopfAlgebra R p) :
    tau n ⊠ 1 * ofMilnor R p s ⊠ tau k + ofMilnor R p s ⊠ tau k * tau n ⊠ 1 = 0 := by
  have h : Odd ((2 * (p : ℤ) ^ k - 1) * (2 * (p : ℤ) ^ n - 1)) :=
    .mul (by simp) (by simp)
  rw [BraidedTensorProduct.tmul_one_mul_tmul, BraidedTensorProduct.tmul_mul_tmul_of_mem 𝒞 𝒞 χ _
    (tau_mem_grading k) (tau_mem_grading n), koszulBichar_apply, h.neg_one_zpow, mul_one,
    (commute_ofMilnor s (tau n)).eq]
  simp

variable (R p) in
/-- The homomorphism `s ⊗ x ↦ s ⊗ x` from `R[ξ₁, ξ₂, …] ⊗ C`, which has no signs because the degrees
in the first factor are even. -/
private noncomputable def milnorTensor :
    MilnorHopfAlgebra R p ⊗[R] OddPrimeMilnorHopfAlgebra R p →ₐ[R] BraidedSquare R p :=
  Algebra.TensorProduct.lift
    ((BraidedTensorProduct.includeLeft 𝒞 𝒞 χ).comp (ofMilnor R p))
    (BraidedTensorProduct.includeRight 𝒞 𝒞 χ) fun s x ↦ (commute_iff_eq _ _).2 <| by
      simp [tmul_mul_ofMilnor_tmul]

@[simp]
private theorem milnorTensor_tmul (s : MilnorHopfAlgebra R p) (x : OddPrimeMilnorHopfAlgebra R p) :
    milnorTensor R p (s ⊗ₜ x) = ofMilnor R p s ⊠ x := by
  simp [milnorTensor]

variable (R p) in
/-- Milnor's coproduct on `R[ξ₁, ξ₂, …]`, with values in the signed tensor square. -/
private noncomputable def comulMilnor : MilnorHopfAlgebra R p →ₐ[R] BraidedSquare R p :=
  (milnorTensor R p).comp <| (Algebra.TensorProduct.map (.id R _) (ofMilnor R p)).comp
    (MilnorHopfAlgebra.comulAlgHom R p)

private theorem comulMilnor_xi (n : ℕ) : comulMilnor R p (xi n) = ∑ q ∈ antidiagonal n,
    ofMilnor R p (xi q.1 ^ p ^ q.2) ⊠ ofMilnor R p (xi q.2) := by
  simp [comulMilnor]

private theorem commute_comulMilnor (s : MilnorHopfAlgebra R p) (z : BraidedSquare R p) :
    Commute (comulMilnor R p s) z := by
  rw [comulMilnor, AlgHom.comp_apply, AlgHom.comp_apply]
  induction MilnorHopfAlgebra.comulAlgHom R p s with
  | add x y hx hy => simpa only [map_add] using hx.add_left hy
  | tmul x y =>
    induction z using BraidedTensorProduct.inductionOn with
    | add z w hz hw => exact hz.add_right hw
    | tmul a b =>
      simp [Commute, SemiconjBy, tmul_mul_ofMilnor_tmul, tmul_ofMilnor_mul_tmul,
        (commute_ofMilnor _ _).eq]

variable (R p) in
/-- The linear map `m ⊗ s ↦ s ⊗ m`, for linear combinations `m` of the `τₙ`. -/
private noncomputable def mixed : (ℕ →₀ R) ⊗[R] MilnorHopfAlgebra R p →ₗ[R] BraidedSquare R p :=
  ((milnorTensor R p).comp (Algebra.TensorProduct.comm R _ _).toAlgHom).toLinearMap ∘ₗ
    ((ofExterior R p).toLinearMap ∘ₗ ExteriorAlgebra.ι R).rTensor _

private theorem mixed_tmul (m : ℕ →₀ R) (s : MilnorHopfAlgebra R p) :
    mixed R p (m ⊗ₜ s) = ofMilnor R p s ⊠ (ofExterior R p (ExteriorAlgebra.ι R m)) := by
  simp [mixed]

private theorem mixed_mul_self (z : (ℕ →₀ R) ⊗[R] MilnorHopfAlgebra R p) :
    mixed R p z * mixed R p z = 0 := by
  rw [mixed, LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← map_mul,
    rTensor_mul_self_eq_zero (fun m ↦ ?_), map_zero]
  simp [← map_mul]

private theorem tmul_one_mul_mixed_add (m : ℕ →₀ R) (z : (ℕ →₀ R) ⊗[R] MilnorHopfAlgebra R p) :
    (ofExterior R p (ExteriorAlgebra.ι R m)) ⊠ 1 * mixed R p z +
      mixed R p z * (ofExterior R p (ExteriorAlgebra.ι R m)) ⊠ 1 = 0 := by
  let f : (ℕ →₀ R) →ₗ[R] BraidedSquare R p :=
    (BraidedTensorProduct.includeLeft 𝒞 𝒞 χ).toLinearMap ∘ₗ (ofExterior R p).toLinearMap ∘ₗ
      ExteriorAlgebra.ι R
  have h : (LinearMap.mul R _).compl₁₂ f (mixed R p) +
      (LinearMap.mul R _).flip.compl₁₂ f (mixed R p) = 0 := by
    ext i j s : 6
    simpa [f, mixed_tmul, ofExterior_ι_single] using tau_cross i j s
  simpa [f] using LinearMap.congr_fun₂ h m z

variable (R p) in
/-- Milnor's coproduct on the linear combinations of the `τₙ`. -/
private noncomputable def comulExterior : (ℕ →₀ R) →ₗ[R] BraidedSquare R p :=
  (BraidedTensorProduct.includeLeft 𝒞 𝒞 χ).toLinearMap ∘ₗ (ofExterior R p).toLinearMap ∘ₗ
      ExteriorAlgebra.ι R +
    mixed R p ∘ₗ Finsupp.linearCombination R fun n ↦
      ∑ q ∈ antidiagonal n, Finsupp.single q.2 1 ⊗ₜ (xi q.1 ^ p ^ q.2)

private theorem comulExterior_single (n : ℕ) : comulExterior R p (Finsupp.single n 1) = tau n ⊠ 1 +
    ∑ q ∈ antidiagonal n, ofMilnor R p (xi q.1 ^ p ^ q.2) ⊠ tau q.2 := by
  simp [comulExterior, mixed_tmul, ofExterior_ι_single]

private theorem comulExterior_mul_self (m : ℕ →₀ R) :
    comulExterior R p m * comulExterior R p m = 0 := by
  have h := tmul_one_mul_mixed_add (p := p) m (Finsupp.linearCombination R (fun n ↦
      ∑ q ∈ antidiagonal n, Finsupp.single q.2 1 ⊗ₜ (xi q.1 ^ p ^ q.2)) m)
  simp only [comulExterior, LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    BraidedTensorProduct.includeLeft_apply, mul_add, add_mul, mixed_mul_self,
    BraidedTensorProduct.tmul_one_mul_tmul, ← map_mul, ExteriorAlgebra.ι_sq_zero, map_zero,
    BraidedTensorProduct.zero_tmul, zero_add, add_zero]
  rw [add_comm]
  exact h

variable (R p) in
/-- Milnor's coproduct, with values in the signed tensor square. -/
private noncomputable def comulAlgHom : OddPrimeMilnorHopfAlgebra R p →ₐ[R] BraidedSquare R p :=
  lift (comulMilnor R p) (comulExterior R p) comulExterior_mul_self
    fun _ _ ↦ (commute_comulMilnor _ _).symm

private theorem comulAlgHom_tau (n : ℕ) : comulAlgHom R p (tau n) = tau n ⊠ 1 +
    ∑ q ∈ antidiagonal n, ofMilnor R p (xi q.1 ^ p ^ q.2) ⊠ tau q.2 := by
  rw [comulAlgHom, lift_tau, comulExterior_single]

private theorem comulAlgHom_ofMilnor (s : MilnorHopfAlgebra R p) :
    comulAlgHom R p (ofMilnor R p s) = comulMilnor R p s := by
  rw [comulAlgHom, lift_ofMilnor]

private theorem comulAlgHom_xi (n : ℕ) : comulAlgHom R p (ofMilnor R p (xi n)) =
    ∑ q ∈ antidiagonal n, ofMilnor R p (xi q.1 ^ p ^ q.2) ⊠ ofMilnor R p (xi q.2) := by
  rw [comulAlgHom_ofMilnor, comulMilnor_xi]

/-! ### The coproduct preserves degrees -/

/-- The generators `τₙ` and `ξₙ₊₁`. -/
private noncomputable def generator : ℕ ⊕ ℕ → OddPrimeMilnorHopfAlgebra R p :=
  Sum.elim tau fun n ↦ ofMilnor R p (xi (n + 1))

/-- The degrees of the generators `τₙ` and `ξₙ₊₁`. -/
private def generatorDegree (p : ℕ) : ℕ ⊕ ℕ → ℤ :=
  Sum.elim (fun n ↦ 2 * (p : ℤ) ^ n - 1) fun n ↦ 2 * ((p : ℤ) ^ (n + 1) - 1)

private theorem generator_mem_grading :
    ∀ i, generator (R := R) (p := p) i ∈ 𝒞 (generatorDegree p i) :=
  Sum.rec tau_mem_grading fun n ↦ ofMilnor_xi_mem_grading (n + 1)

private theorem adjoin_range_generator :
    Algebra.adjoin R (Set.range (generator (R := R) (p := p))) = ⊤ := by
  have hξ : (ofMilnor R p).range ≤ Algebra.adjoin R (Set.range generator) := by
    have h : MilnorHopfAlgebra.lift (fun n ↦ (xi (n + 1) : MilnorHopfAlgebra R p)) = .id R _ :=
      MilnorHopfAlgebra.algHom_ext (by simp)
    rw [← Algebra.map_top, ← Algebra.range_id, ← h, MilnorHopfAlgebra.range_lift,
      AlgHom.map_adjoin, ← Set.range_comp]
    exact Algebra.adjoin_mono (Set.range_subset_iff.2 fun n ↦ ⟨.inr n, rfl⟩)
  refine Algebra.eq_top_iff.2 fun x ↦ ?_
  induction x using induction with
  | ofMilnor s => exact hξ ⟨s, rfl⟩
  | tau_mul n x hx => exact mul_mem (Algebra.subset_adjoin ⟨.inl n, rfl⟩) hx
  | add x y hx hy => exact add_mem hx hy

private theorem ofMilnor_xi_pow_mem_grading (q : ℕ × ℕ) : ofMilnor R p (xi q.1 ^ p ^ q.2) ∈
    𝒞 (2 * (p ^ (q.1 + q.2) - p ^ q.2)) := by
  rw [map_pow]
  convert SetLike.pow_mem_graded (p ^ q.2) (ofMilnor_xi_mem_grading (R := R) (p := p) q.1) using 1
  rw [nsmul_eq_mul]
  push_cast
  ring_nf

/-- The sums `∑_{i + j = n} ξᵢ ^ p ^ j ⊗ xⱼ` are homogeneous if `xⱼ` has degree `2 p ^ j + d`. -/
private theorem sum_xi_tmul_mem_grading (n : ℕ) {x : ℕ → OddPrimeMilnorHopfAlgebra R p} {d : ℤ}
    (hx : ∀ k, x k ∈ 𝒞 (2 * p ^ k + d)) :
    ∑ q ∈ antidiagonal n, ofMilnor R p (xi q.1 ^ p ^ q.2) ⊠ x q.2 ∈
      BraidedTensorProduct.grading 𝒞 𝒞 χ (2 * p ^ n + d) := by
  refine sum_mem fun q hq ↦ ?_
  convert BraidedTensorProduct.tmul_mem_grading 𝒞 𝒞 χ
    (ofMilnor_xi_pow_mem_grading q) (hx q.2) using 1
  rw [mem_antidiagonal.1 hq]
  ring_nf

private theorem comulAlgHom_generator_mem_grading : ∀ i, comulAlgHom R p (generator i) ∈
    BraidedTensorProduct.grading 𝒞 𝒞 χ (generatorDegree p i)
  | .inl n => by
    have h := sum_xi_tmul_mem_grading n (d := -1) fun k ↦
      sub_eq_add_neg (2 * (p : ℤ) ^ k) 1 ▸ tau_mem_grading (R := R) k
    have hτ := BraidedTensorProduct.tmul_mem_grading 𝒞 𝒞 χ
      (tau_mem_grading (R := R) (p := p) n) (SetLike.one_mem_graded 𝒞)
    rw [← sub_eq_add_neg] at h
    rw [add_zero] at hτ
    simpa only [generator, generatorDegree, Sum.elim_inl, comulAlgHom_tau] using add_mem hτ h
  | .inr n => by
    have e (k : ℕ) : 2 * ((p : ℤ) ^ k - 1) = 2 * p ^ k + -2 := by ring
    have h := sum_xi_tmul_mem_grading (n + 1) fun k ↦ e k ▸ ofMilnor_xi_mem_grading (R := R) k
    rw [← e] at h
    simpa only [generator, generatorDegree, Sum.elim_inr, comulAlgHom_xi] using h

variable (R p) in
/-- **Milnor's coproduct** `ξₙ ↦ ∑_{i + j = n} ξᵢ ^ p ^ j ⊗ ξⱼ`,
`τₙ ↦ τₙ ⊗ 1 + ∑_{i + j = n} ξᵢ ^ p ^ j ⊗ τⱼ`, as a homomorphism of graded algebras to the tensor
square with the Koszul-signed product. -/
noncomputable def gradedComul : 𝒞 →ₐᵍ[R] BraidedTensorProduct.grading 𝒞 𝒞 χ :=
  .ofAdjoinRangeEqTop (comulAlgHom R p) adjoin_range_generator generator_mem_grading
    comulAlgHom_generator_mem_grading

private theorem gradedComul_apply (x : OddPrimeMilnorHopfAlgebra R p) :
    gradedComul R p x = comulAlgHom R p x := by
  rw [gradedComul, GradedAlgHom.coe_ofAdjoinRangeEqTop]

/-- **Milnor's coproduct** `Δ τₙ = τₙ ⊗ 1 + ∑_{i + j = n} ξᵢ ^ p ^ j ⊗ τⱼ`, in the signed tensor
square. -/
@[simp]
theorem gradedComul_tau (n : ℕ) : gradedComul R p (tau n) = tau n ⊠ 1 +
    ∑ q ∈ antidiagonal n, ofMilnor R p (xi q.1 ^ p ^ q.2) ⊠ tau q.2 := by
  rw [gradedComul_apply, comulAlgHom_tau]

/-- **Milnor's coproduct** `Δ ξₙ = ∑_{i + j = n} ξᵢ ^ p ^ j ⊗ ξⱼ`, in the signed tensor square. -/
@[simp]
theorem gradedComul_ofMilnor_xi (n : ℕ) : gradedComul R p (ofMilnor R p (xi n)) =
    ∑ q ∈ antidiagonal n, ofMilnor R p (xi q.1 ^ p ^ q.2) ⊠ ofMilnor R p (xi q.2) := by
  rw [gradedComul_apply, comulAlgHom_xi]

/-! ### The counit -/

variable (R p) in
/-- The counit, which annihilates the generators. -/
private noncomputable def counitAlgHom : OddPrimeMilnorHopfAlgebra R p →ₐ[R] R :=
  (MilnorHopfAlgebra.counitAlgHom R p).comp (toMilnor R p)

private theorem counitAlgHom_apply (x : OddPrimeMilnorHopfAlgebra R p) :
    counitAlgHom R p x = MilnorHopfAlgebra.counitAlgHom R p (toMilnor R p x) := by
  simp [counitAlgHom]

private theorem counitAlgHom_eq_zero_of_mem ⦃n : ℤ⦄ ⦃x : OddPrimeMilnorHopfAlgebra R p⦄
    (hn : n ≠ 0) (hx : x ∈ 𝒞 n) : counitAlgHom R p x = 0 := by
  rw [GradedAlgebra.grade_eq_wordSpan 𝒞 _ _ adjoin_range_generator generator_mem_grading] at hx
  refine (counitAlgHom R p).eq_zero_of_mem_wordSpan (Sum.rec (fun n ↦ ?_) fun n ↦ ?_) hn hx <;>
    simp [counitAlgHom_apply, generator]

private theorem augmentRight_comp_comul :
    (BraidedTensorProduct.augmentRight 𝒞 𝒞 χ (counitAlgHom R p) counitAlgHom_eq_zero_of_mem).comp
      (gradedComul R p).toAlgHom = .id R _ := by
  refine algHom_ext (fun n ↦ ?_) (MilnorHopfAlgebra.algHom_ext fun n ↦ ?_)
  · simp [counitAlgHom_apply]
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, GradedAlgHom.coe_toAlgHom,
      gradedComul_ofMilnor_xi, map_sum,
      sum_eq_single_of_mem (n + 1, 0) (by simp) fun q hq hne ↦ ?_]
    · simp
    · have hq2 : q.2 ≠ 0 := fun h ↦ hne (Prod.ext (by simpa [h] using mem_antidiagonal.mp hq) h)
      simp [counitAlgHom_apply, hq2]

/-- Moving an element of odd degree `m` past `x` gives the sign involution. -/
private theorem rescale_eq_koszulTwistAlgEquiv {m : ℤ} (hm : Odd m)
    (x : OddPrimeMilnorHopfAlgebra R p) :
    GradedAlgebra.rescale 𝒞 (χ m) x = InternalGrading.koszulTwistAlgEquiv 𝒞 1 x := by
  induction x using DirectSum.Decomposition.inductionOn 𝒞 with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous i x =>
    rw [GradedAlgebra.rescale_coe, InternalGrading.koszulTwistAlgEquiv_apply_of_mem 𝒞 1 x.property,
      koszulBichar_apply, Int.cast_smul_eq_zsmul, ← Units.smul_def, one_mul, zpow_mul,
      hm.neg_one_zpow, Int.negOnePow_def]

/-! ### The coalgebra structure -/

variable [ExpChar R p]

/-- The coproduct of the powers `ξₙ ^ p ^ k`. -/
private theorem comulAlgHom_xi_pow (n k : ℕ) : comulAlgHom R p (ofMilnor R p (xi n ^ p ^ k)) =
    ∑ q ∈ antidiagonal n,
      (ofMilnor R p (xi q.1 ^ p ^ (q.2 + k))) ⊠ (ofMilnor R p (xi q.2 ^ p ^ k)) := by
  rw [comulAlgHom_ofMilnor, comulMilnor, AlgHom.comp_apply, AlgHom.comp_apply,
    ← AlgHom.toLinearMap_apply (MilnorHopfAlgebra.comulAlgHom R p),
    MilnorHopfAlgebra.comulAlgHom_toLinearMap, MilnorHopfAlgebra.comul_xi_pow]
  simp only [map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, milnorTensor_tmul]

/-- The coassociativity law for the sum `∑_{i + j = n} ξᵢ ^ p ^ j ⊗ xⱼ`: both sides are sums over
`i + j + k = n` of `ξᵢ ^ p ^ (j + k) ⊗ ξⱼ ^ p ^ k ⊗ xₖ`. -/
private theorem coassoc_aux (n : ℕ) (x : ℕ → OddPrimeMilnorHopfAlgebra R p) :
    BraidedTensorProduct.assocGraded 𝒞 𝒞 𝒞 χ (∑ q ∈ antidiagonal n,
      BraidedTensorProduct.tmul _ _ χ (comulAlgHom R p (ofMilnor R p (xi q.1 ^ p ^ q.2))) (x q.2)) =
    ∑ q ∈ antidiagonal n, BraidedTensorProduct.tmul 𝒞 (BraidedTensorProduct.grading 𝒞 𝒞 χ) χ
      (ofMilnor R p (xi q.1 ^ p ^ q.2))
      (∑ q ∈ antidiagonal q.2, ofMilnor R p (xi q.1 ^ p ^ q.2) ⊠ x q.2) := by
  simp only [comulAlgHom_xi_pow, BraidedTensorProduct.tmul_sum, BraidedTensorProduct.sum_tmul,
    map_sum, BraidedTensorProduct.assocGraded_tmul_tmul]
  rw [Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst n fun i j k ↦
    BraidedTensorProduct.tmul 𝒞 (BraidedTensorProduct.grading 𝒞 𝒞 χ) χ
      (ofMilnor R p (xi i ^ p ^ (j + k))) ((ofMilnor R p (xi j ^ p ^ k)) ⊠ (x k))]
  refine sum_congr rfl fun P _ ↦ sum_congr rfl fun Q hQ ↦ ?_
  rw [mem_antidiagonal.1 hQ]

private theorem gradedComul_coassoc :
    ((BraidedTensorProduct.assocGraded 𝒞 𝒞 𝒞 χ).comp
      (BraidedTensorProduct.mapGraded χ (gradedComul R p) (.id R 𝒞))).comp (gradedComul R p) =
    (BraidedTensorProduct.mapGraded χ (.id R 𝒞) (gradedComul R p)).comp (gradedComul R p) := by
  refine GradedAlgHom.coe_toAlgHom_injective (algHom_ext (fun n ↦ ?_)
    (MilnorHopfAlgebra.algHom_ext fun n ↦ ?_))
  · simpa [gradedComul_apply, comulAlgHom_tau, BraidedTensorProduct.tmul_sum, sum_add_distrib,
      add_assoc, BraidedTensorProduct.assocGraded_tmul_one] using
      coassoc_aux (R := R) (p := p) n tau
  · simpa [gradedComul_apply, comulAlgHom_xi] using
      coassoc_aux (n + 1) fun n ↦ ofMilnor R p (xi n)

private theorem sum_counit (n : ℕ) (x : ℕ → OddPrimeMilnorHopfAlgebra R p) :
    ∑ q ∈ antidiagonal n, counitAlgHom R p (ofMilnor R p (xi q.1 ^ p ^ q.2)) • x q.2 = x n := by
  rw [sum_eq_single_of_mem (0, n) (by simp) fun q hq hne ↦ ?_]
  · simp
  · have hq1 : q.1 ≠ 0 := fun h ↦ hne (Prod.ext h (by simpa [h] using mem_antidiagonal.mp hq))
    simp [counitAlgHom_apply, hq1, (expChar_pos R p).ne']

private theorem augmentLeft_comp_comul :
    (BraidedTensorProduct.augmentLeft 𝒞 𝒞 χ (counitAlgHom R p) counitAlgHom_eq_zero_of_mem).comp
      (gradedComul R p).toAlgHom = .id R _ := by
  refine algHom_ext (fun n ↦ ?_) (MilnorHopfAlgebra.algHom_ext fun n ↦ ?_)
  · simpa [counitAlgHom_apply] using sum_counit (R := R) (p := p) n tau
  · simpa [counitAlgHom_apply] using sum_counit (n + 1) fun n ↦ ofMilnor R p (xi n)

/-- **The coalgebra structure of the odd-primary Milnor Hopf algebra.** The comultiplication is
`TauCeti.OddPrimeMilnorHopfAlgebra.gradedComul` on underlying tensors, and the counit annihilates
the generators. -/
@[no_expose]
noncomputable instance instCoalgebra : Coalgebra R (OddPrimeMilnorHopfAlgebra R p) :=
  BraidedTensorProduct.coalgebraOfCoassoc (gradedComul R p) (counitAlgHom R p)
    counitAlgHom_eq_zero_of_mem gradedComul_coassoc augmentLeft_comp_comul augmentRight_comp_comul

/-- The comultiplication is the graded coproduct on underlying tensors. -/
theorem toTensorProduct_gradedComul (x : OddPrimeMilnorHopfAlgebra R p) :
    (gradedComul R p x).toTensorProduct = Coalgebra.comul (R := R) x :=
  (BraidedTensorProduct.coalgebraOfCoassoc_comul _ _ _ _ _ _ x).symm

/-- The counit is that of `R[ξ₁, ξ₂, …]` after the projection. -/
theorem counit_eq_counit_toMilnor (x : OddPrimeMilnorHopfAlgebra R p) :
    Coalgebra.counit (R := R) x = Coalgebra.counit (R := R) (toMilnor R p x) :=
  (BraidedTensorProduct.coalgebraOfCoassoc_counit _ _ _ _ _ _ x).trans (counitAlgHom_apply x)

/-- The counit sends `1` to `1`. -/
@[simp]
theorem counit_one : Coalgebra.counit (R := R) (1 : OddPrimeMilnorHopfAlgebra R p) = 1 := by
  simp [counit_eq_counit_toMilnor]

/-- The counit is multiplicative. -/
@[simp]
theorem counit_mul (x y : OddPrimeMilnorHopfAlgebra R p) : Coalgebra.counit (R := R) (x * y) =
    Coalgebra.counit (R := R) x * Coalgebra.counit (R := R) y := by
  simp [counit_eq_counit_toMilnor]

/-- The counit annihilates the exterior generators. -/
@[simp]
theorem counit_tau (n : ℕ) :
    Coalgebra.counit (R := R) (tau n : OddPrimeMilnorHopfAlgebra R p) = 0 := by
  simp [counit_eq_counit_toMilnor]

/-- The counit extends that of `R[ξ₁, ξ₂, …]`. -/
@[simp]
theorem counit_ofMilnor (s : MilnorHopfAlgebra R p) :
    Coalgebra.counit (R := R) (ofMilnor R p s) = Coalgebra.counit (R := R) s := by
  simp [counit_eq_counit_toMilnor]

/-- The counit is the coordinate functional of the monomial `1`. -/
theorem counit_basis (a : Finset ℕ × (ℕ →₀ ℕ)) :
    Coalgebra.counit (R := R) (basis R p a) = if a = (∅, 0) then 1 else 0 := by
  rw [counit_eq_counit_toMilnor, toMilnor_basis]
  by_cases h : a.1 = ∅
  · rw [ite_eq_left h, MilnorHopfAlgebra.counit_eq_coeff_zero,
      ← MilnorHopfAlgebra.monomialBasis_repr, Module.Basis.repr_self, Finsupp.single_apply]
    simp [h, Prod.ext_iff, eq_comm]
  · simp [h, Prod.ext_iff]

/-- The coproduct sends `1` to `1 ⊗ 1`. -/
@[simp]
theorem comul_one :
    Coalgebra.comul (R := R) (1 : OddPrimeMilnorHopfAlgebra R p) = 1 ⊗ₜ 1 := by
  rw [← toTensorProduct_gradedComul, map_one, BraidedTensorProduct.one_def,
    BraidedTensorProduct.toTensorProduct_tmul]

/-- **Milnor's coproduct** `Δ τₙ = τₙ ⊗ 1 + ∑_{i + j = n} ξᵢ ^ p ^ j ⊗ τⱼ`. -/
@[simp]
theorem comul_tau (n : ℕ) : Coalgebra.comul (R := R) (tau n : OddPrimeMilnorHopfAlgebra R p) =
    tau n ⊗ₜ 1 + ∑ q ∈ antidiagonal n, ofMilnor R p (xi q.1 ^ p ^ q.2) ⊗ₜ tau q.2 := by
  rw [← toTensorProduct_gradedComul, gradedComul_tau]
  simp only [BraidedTensorProduct.toTensorProduct_add, BraidedTensorProduct.toTensorProduct_sum,
    BraidedTensorProduct.toTensorProduct_tmul]

/-- The coproduct extends that of `R[ξ₁, ξ₂, …]`. -/
@[simp]
theorem comul_ofMilnor (s : MilnorHopfAlgebra R p) :
    Coalgebra.comul (R := R) (ofMilnor R p s) =
      TensorProduct.map (ofMilnor R p).toLinearMap (ofMilnor R p).toLinearMap
        (Coalgebra.comul (R := R) s) := by
  rw [← toTensorProduct_gradedComul, gradedComul_apply, comulAlgHom_ofMilnor, comulMilnor,
    AlgHom.comp_apply, AlgHom.comp_apply, ← AlgHom.toLinearMap_apply (MilnorHopfAlgebra.comulAlgHom
    R p), MilnorHopfAlgebra.comulAlgHom_toLinearMap]
  induction Coalgebra.comul (R := R) s with
  | add x y hx hy => simp only [map_add, BraidedTensorProduct.toTensorProduct_add, hx, hy]
  | tmul x y => simp

/-- The coproduct of `τₙ x` on ordinary tensors: moving `τⱼ` past the first factor of `Δ x` gives
the signs of the involution `InternalGrading.koszulTwistAlgEquiv (grading R p) 1`. -/
theorem comul_tau_mul (n : ℕ) (x : OddPrimeMilnorHopfAlgebra R p) :
    Coalgebra.comul (R := R) (tau n * x) =
      (LinearMap.mulLeft R (tau n)).rTensor _ (Coalgebra.comul (R := R) x) +
        ∑ q ∈ antidiagonal n, TensorProduct.map
          (LinearMap.mulLeft R (ofMilnor R p (xi q.1 ^ p ^ q.2)) ∘ₗ
            (InternalGrading.koszulTwistAlgEquiv 𝒞 1).toLinearMap)
          (LinearMap.mulLeft R (tau q.2)) (Coalgebra.comul (R := R) x) := by
  rw [← toTensorProduct_gradedComul, map_mul, ← toTensorProduct_gradedComul x,
    gradedComul_tau, add_mul, sum_mul]
  simp only [BraidedTensorProduct.toTensorProduct_add, BraidedTensorProduct.toTensorProduct_sum,
    BraidedTensorProduct.toTensorProduct_tmul_one_mul]
  congr 1
  refine sum_congr rfl fun q _ ↦ ?_
  induction gradedComul R p x using BraidedTensorProduct.inductionOn with
  | add y z hy hz => simp only [mul_add, BraidedTensorProduct.toTensorProduct_add, map_add, hy, hz]
  | tmul a b =>
    rw [BraidedTensorProduct.tmul_mul_tmul_of_mem_left 𝒞 𝒞 χ _ (tau_mem_grading q.2),
      rescale_eq_koszulTwistAlgEquiv (by simp)]
    simp

section Convolution

variable {A : Type*} [Semiring A] [Algebra R A]

/-- The convolution product of two linear maps at an element of `R[ξ₁, ξ₂, …]` is the convolution
product of their restrictions. -/
theorem convMul_ofMilnor (φ ψ : WithConv (OddPrimeMilnorHopfAlgebra R p →ₗ[R] A))
    (s : MilnorHopfAlgebra R p) : (φ * ψ).ofConv (ofMilnor R p s) =
      (WithConv.toConv (φ.ofConv ∘ₗ (ofMilnor R p).toLinearMap) *
        WithConv.toConv (ψ.ofConv ∘ₗ (ofMilnor R p).toLinearMap)).ofConv s := by
  rw [LinearMap.convMul_apply, LinearMap.convMul_apply, comul_ofMilnor, WithConv.ofConv_toConv,
    WithConv.ofConv_toConv, TensorProduct.map_comp, LinearMap.comp_apply]

/-- The convolution product of two linear maps at `τₙ x`, as a sum of convolution products of linear
maps at `x`. -/
theorem convMul_tau_mul (φ ψ : WithConv (OddPrimeMilnorHopfAlgebra R p →ₗ[R] A)) (n : ℕ)
    (x : OddPrimeMilnorHopfAlgebra R p) : (φ * ψ).ofConv (tau n * x) =
      (WithConv.toConv (φ.ofConv ∘ₗ LinearMap.mulLeft R (tau n)) * ψ).ofConv x +
        ∑ q ∈ antidiagonal n, (WithConv.toConv (φ.ofConv ∘ₗ
          LinearMap.mulLeft R (ofMilnor R p (xi q.1 ^ p ^ q.2)) ∘ₗ
            (InternalGrading.koszulTwistAlgEquiv 𝒞 1).toLinearMap) *
            WithConv.toConv (ψ.ofConv ∘ₗ LinearMap.mulLeft R (tau q.2))).ofConv x := by
  simp only [LinearMap.convMul_apply, comul_tau_mul, map_add, map_sum,
    LinearMap.rTensor, TensorProduct.map_map, LinearMap.comp_id]

end Convolution

/-! ### The comparison with the polynomial Hopf algebra -/

variable (R p) in
/-- The projection to `R[ξ₁, ξ₂, …]` is a homomorphism of coalgebras. -/
noncomputable def toMilnorCoalgHom :
    OddPrimeMilnorHopfAlgebra R p →ₗc[R] MilnorHopfAlgebra R p where
  __ := (toMilnor R p).toLinearMap
  counit_comp := LinearMap.ext fun x ↦ (counit_eq_counit_toMilnor x).symm
  map_comp_comul := by
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    induction x using induction with
    | ofMilnor s =>
      rw [comul_ofMilnor, toMilnor_ofMilnor]
      induction Coalgebra.comul (R := R) s with
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tau_mul n x _ =>
      rw [comul_tau_mul, map_mul, toMilnor_tau, zero_mul, map_zero]
      induction Coalgebra.comul (R := R) x with
      | add y z hy hz =>
        simp only [map_add, map_sum, sum_add_distrib] at hy hz ⊢
        rw [add_add_add_comm, hy, hz, add_zero]
      | tmul a b => simp

@[simp]
theorem toMilnorCoalgHom_apply (x : OddPrimeMilnorHopfAlgebra R p) :
    toMilnorCoalgHom R p x = toMilnor R p x := (rfl)

end OddPrimeMilnorHopfAlgebra

end TauCeti
