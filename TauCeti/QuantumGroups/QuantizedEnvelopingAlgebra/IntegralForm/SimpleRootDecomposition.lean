/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative.Kernel
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm
public import TauCeti.QuantumGroups.QuantumInteger.Basic
import TauCeti.Algebra.Algebra.Subalgebra.MulAdjoin
import TauCeti.QuantumGroups.HalfAlgebra.Serre.Decomposition
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.SkewDerivative
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Decomposition

/-!
# The halves of the integral form at a simple root

Let `A = ℤ[v, v⁻¹]`, let `U_A^+` be the positive part of Lusztig's integral form, and let `U'_A` be
the subalgebra of the elements of `U_A^+` that are killed by the skew derivative `Rᵢ`. If the
parameter `vᵢ` is not a root of unity, every element of `U_A^+` is a sum `∑ sₙ Eᵢ^(n)` for unique
`sₙ ∈ U'_A`. So `U_A^+` is the direct sum of the `U'_A Eᵢ^(n)`, and right multiplication by `Eᵢ^(n)`
is injective on `U'_A`. The same holds for the negative part `U_A^-` and the `Fᵢ^(n)`. No basis of
`U'_A` over `A` is used, so the decomposition passes to every `A`-algebra by base change; this is
stated for `U_A^-`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.integralFormPositiveKer`: the subalgebra `U'_A`.
* `TauCeti.QuantizedEnvelopingAlgebra.integralFormPositiveDecomposition`: the linear equivalence
  `⨁ₙ U'_A ≃ U_A^+`, `(sₙ) ↦ ∑ sₙ Eᵢ^(n)`.
* `TauCeti.QuantizedEnvelopingAlgebra.integralFormNegativeKer`,
  `TauCeti.QuantizedEnvelopingAlgebra.integralFormNegativeDecomposition`: the same for `U_A^-` and
  the `Fᵢ^(n)`.
* `TauCeti.QuantizedEnvelopingAlgebra.integralFormNegativeDecompositionBaseChange`: the
  decomposition of `R ⊗ U_A^-` for an `A`-algebra `R`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §38.1.
-/

public section

open Finset LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  (D : CartanDatum ι X Y) (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K]

local notation "v" => laurentParameter K
local notation "χ" => cartanBraiding D (laurentParameter K)
local notation "hχ" => cartanBraiding_symm D (laurentParameter K)
local notation "H" => Half (cartanBraiding D (laurentParameter K))
  (cartanBraiding_symm D (laurentParameter K))
local notation "φ" => positiveHalf D (laurentParameter K)
local notation "E^(" i ", " n ")" => quantumDividedPower (laurentParameter K ^ D.symmetrizer i)
  (e D (laurentParameter K) i) n

/-- The elements of `U_A^+` that are killed by the skew derivative `Rᵢ`. -/
noncomputable def integralFormPositiveKer (i : ι) :
    Subalgebra ℤ[T;T⁻¹] (QuantizedEnvelopingAlgebra D (laurentParameter K)) :=
  integralFormPositive D K ⊓ ((halfRemoveRightKer χ hχ i).map φ).restrictScalars ℤ[T;T⁻¹]

variable {D K}

theorem mem_integralFormPositiveKer {i : ι}
    {x : QuantizedEnvelopingAlgebra D (laurentParameter K)} :
    x ∈ integralFormPositiveKer D K i ↔
      x ∈ integralFormPositive D K ∧ ∃ h : H, halfRemoveRight χ hχ i h = 0 ∧ φ h = x := by
  rw [integralFormPositiveKer, Algebra.mem_inf, Subalgebra.mem_restrictScalars, Subalgebra.mem_map]
  simp only [mem_halfRemoveRightKer]

variable (D K) in
theorem integralFormPositiveKer_le (i : ι) :
    integralFormPositiveKer D K i ≤ integralFormPositive D K :=
  inf_le_left

/-- The coefficients of `∑ sₙ Eᵢ^(n)` are unique. -/
private theorem eq_zero_of_sum_eq_zero {i : ι}
    (hi : IsGenericQuantumParameter (v ^ D.symmetrizer i)) {N : ℕ} {s : ℕ → H}
    (hs : ∀ n, halfRemoveRight χ hχ i (s n) = 0)
    (h : ∑ n ∈ range N, φ (s n) * E^(i, n) = 0) {n : ℕ} (hn : n < N) : s n = 0 := by
  have h0 : ∑ n ∈ range N, ((quantumFactorial (v ^ D.symmetrizer i) n)⁻¹ • s n) *
      halfGenerator χ hχ i ^ n = 0 := by
    refine positiveHalf_injective (D := D) (laurentParameter_ne_zero K) ?_
    rw [map_zero, ← h, map_sum]
    refine sum_congr rfl fun n _ => ?_
    simp [quantumDividedPower_def]
  have h1 := eq_zero_of_sum_mul_halfGenerator_pow_eq_zero
    (fun n => (IsRegular.of_ne_zero (geom_sum_cartanBraiding_self_ne_zero hi n)).left)
    (fun n => by rw [map_smul, hs n, smul_zero]) h0 hn
  exact (smul_eq_zero.1 h1).resolve_left (inv_ne_zero (quantumFactorial_ne_zero hi n))

/-- Every element of `U_A^+` is a sum `∑ sₙ Eᵢ^(n)` with `sₙ` in `U'_A`. -/
private theorem exists_sum_eq {i : ι} (hi : IsGenericQuantumParameter (v ^ D.symmetrizer i))
    {x : QuantizedEnvelopingAlgebra D (laurentParameter K)} (hx : x ∈ integralFormPositive D K) :
    ∃ (N : ℕ) (s : ℕ → H), (∀ n, halfRemoveRight χ hχ i (s n) = 0) ∧
      (∀ n < N, φ (s n) ∈ integralFormPositive D K) ∧ ∑ n ∈ range N, φ (s n) * E^(i, n) = x := by
  obtain ⟨h, rfl⟩ : x ∈ (φ).range := by
    rw [range_positiveHalf]
    exact integralFormPositive_le_adjoin_e D K hx
  obtain ⟨c, hc⟩ := Submodule.exists_sum_mul_pow_eq
    ((halfRemoveRightKer_mul_adjoin_halfGenerator_eq_top χ hχ i).ge (Submodule.mem_top (x := h)))
  let s (n : ℕ) : H := quantumFactorial (v ^ D.symmetrizer i) n • (c n : H)
  have hs (n : ℕ) : halfRemoveRight χ hχ i (s n) = 0 := by
    rw [map_smul, mem_halfRemoveRightKer.1 (c n).property, smul_zero]
  have hsum : ∑ n ∈ range (c.support.sup id + 1), s n *
      quantumDividedPower (v ^ D.symmetrizer i) (halfGenerator χ hχ i) n = h := by
    rw [← hc, Finsupp.sum_of_support_subset c (subset_range_sup_succ _) _ (by simp)]
    refine sum_congr rfl fun n _ => ?_
    rw [quantumDividedPower_def, smul_mul_smul_comm,
      mul_inv_cancel₀ (quantumFactorial_ne_zero hi n), one_smul]
  refine ⟨c.support.sup id + 1, s, hs, fun n hn =>
    positiveHalf_mem_integralFormPositive_of_sum_mul_mem i (quantumFactorial_ne_zero hi _)
      (fun n _ => hs n) (hsum.symm ▸ hx) hn, ?_⟩
  conv_rhs => rw [← hsum]
  simp [map_sum]

variable (D K) in
/-- The map `(sₙ) ↦ ∑ sₙ Eᵢ^(n)`. -/
private noncomputable def decompositionMap (i : ι) :
    (ℕ →₀ integralFormPositiveKer D K i) →ₗ[ℤ[T;T⁻¹]] integralFormPositive D K :=
  Finsupp.lsum ℕ fun n =>
    LinearMap.mulRight ℤ[T;T⁻¹]
      (⟨E^(i, n), quantumDividedPower_e_mem_integralFormPositive i n⟩ : integralFormPositive D K) ∘ₗ
        (Subalgebra.inclusion (integralFormPositiveKer_le D K i)).toLinearMap

private theorem coe_decompositionMap (i : ι) (s : ℕ →₀ integralFormPositiveKer D K i) :
    (decompositionMap D K i s : QuantizedEnvelopingAlgebra D (laurentParameter K)) =
      s.sum fun n x => (x : QuantizedEnvelopingAlgebra D (laurentParameter K)) * E^(i, n) := by
  rw [decompositionMap, Finsupp.lsum_apply, Finsupp.sum, Finsupp.sum,
    AddSubmonoidClass.coe_finsetSum]
  rfl

private theorem decompositionMap_bijective {i : ι}
    (hi : IsGenericQuantumParameter (v ^ D.symmetrizer i)) :
    Function.Bijective (decompositionMap D K i) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro s hs
    choose a ha has using fun n => (mem_integralFormPositiveKer.1 (s n).property).2
    have h0 := congrArg Subtype.val hs
    rw [coe_decompositionMap, Finsupp.sum_of_support_subset s (subset_range_sup_succ _) _ (by simp)]
      at h0
    simp only [← has] at h0
    ext n
    by_cases hn : n ∈ s.support
    · have h1 : a n = 0 := eq_zero_of_sum_eq_zero hi ha h0 (Nat.lt_succ_of_le (le_sup (f := id) hn))
      rw [← has, h1, map_zero]
      rfl
    · rw [Finsupp.notMem_support_iff.1 hn]
      rfl
  · rintro ⟨x, hx⟩
    obtain ⟨N, s, hs, hsi, hsx⟩ := exists_sum_eq hi hx
    refine ⟨∑ n ∈ (range N).attach, Finsupp.single (n : ℕ) ⟨φ (s n),
      mem_integralFormPositiveKer.2 ⟨hsi n (mem_range.1 n.property), s n, hs n, rfl⟩⟩,
        Subtype.ext ?_⟩
    change _ = x
    rw [map_sum, AddSubmonoidClass.coe_finsetSum, ← hsx, ← sum_attach (range N)]
    refine sum_congr rfl fun n _ => ?_
    rw [coe_decompositionMap, Finsupp.sum_single_index (by simp)]

variable (D K) in
/-- **Decomposition of `U_A^+` at a simple root.** If `vᵢ` is not a root of unity, then
`(sₙ) ↦ ∑ sₙ Eᵢ^(n)` is an isomorphism from the finitely supported sequences in `U'_A`, the elements
of `U_A^+` killed by `Rᵢ`, onto `U_A^+`. -/
noncomputable def integralFormPositiveDecomposition (i : ι)
    (hi : IsGenericQuantumParameter (v ^ D.symmetrizer i)) :
    (ℕ →₀ integralFormPositiveKer D K i) ≃ₗ[ℤ[T;T⁻¹]] integralFormPositive D K :=
  LinearEquiv.ofBijective (decompositionMap D K i) (decompositionMap_bijective hi)

theorem coe_integralFormPositiveDecomposition_apply {i : ι}
    (hi : IsGenericQuantumParameter (v ^ D.symmetrizer i))
    (s : ℕ →₀ integralFormPositiveKer D K i) :
    (integralFormPositiveDecomposition D K i hi s :
        QuantizedEnvelopingAlgebra D (laurentParameter K)) =
      s.sum fun n x => (x : QuantizedEnvelopingAlgebra D (laurentParameter K)) * E^(i, n) :=
  coe_decompositionMap i s

/-! ### The negative part -/

local notation "φ⁻" => negativeHalf D (laurentParameter K)
local notation "F^(" i ", " n ")" => quantumDividedPower (laurentParameter K ^ D.symmetrizer i)
  (f D (laurentParameter K) i) n

variable (D K) in
/-- The elements of `U_A^-` that are killed by the skew derivative `Rᵢ`. -/
noncomputable def integralFormNegativeKer (i : ι) :
    Subalgebra ℤ[T;T⁻¹] (QuantizedEnvelopingAlgebra D (laurentParameter K)) :=
  integralFormNegative D K ⊓ ((halfRemoveRightKer χ hχ i).map φ⁻).restrictScalars ℤ[T;T⁻¹]

theorem mem_integralFormNegativeKer {i : ι}
    {x : QuantizedEnvelopingAlgebra D (laurentParameter K)} :
    x ∈ integralFormNegativeKer D K i ↔
      x ∈ integralFormNegative D K ∧ ∃ h : H, halfRemoveRight χ hχ i h = 0 ∧ φ⁻ h = x := by
  rw [integralFormNegativeKer, Algebra.mem_inf, Subalgebra.mem_restrictScalars, Subalgebra.mem_map]
  simp only [mem_halfRemoveRightKer]

variable (D K) in
theorem integralFormNegativeKer_le (i : ι) :
    integralFormNegativeKer D K i ≤ integralFormNegative D K :=
  inf_le_left

variable (D K) in
/-- The Chevalley involution over `A`. -/
private noncomputable def chevalleyA :
    QuantizedEnvelopingAlgebra D (laurentParameter K) ≃ₐ[ℤ[T;T⁻¹]]
      QuantizedEnvelopingAlgebra D (laurentParameter K) :=
  (chevalleyInvolution D (laurentParameter K)).restrictScalars ℤ[T;T⁻¹]

private theorem chevalleyA_apply (x : QuantizedEnvelopingAlgebra D (laurentParameter K)) :
    chevalleyA D K x = chevalleyInvolution D (laurentParameter K) x := rfl

private theorem map_chevalleyA_ker (i : ι) :
    (integralFormPositiveKer D K i).map (chevalleyA D K : _ →ₐ[ℤ[T;T⁻¹]] _) =
      integralFormNegativeKer D K i := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hy', h, hh, rfl⟩ := mem_integralFormPositiveKer.1 hy
    have he : chevalleyA D K (φ h) = φ⁻ h := chevalleyInvolution_positiveHalf _ _ h
    exact mem_integralFormNegativeKer.2
      ⟨he.symm ▸ negativeHalf_mem_integralFormNegative_iff.2 hy', h, hh, he.symm⟩
  · intro hx
    obtain ⟨hx', h, hh, rfl⟩ := mem_integralFormNegativeKer.1 hx
    exact ⟨φ h, mem_integralFormPositiveKer.2
      ⟨negativeHalf_mem_integralFormNegative_iff.1 hx', h, hh, rfl⟩,
        chevalleyInvolution_positiveHalf _ _ h⟩

variable (D K) in
private noncomputable def chevalleyKer (i : ι) :
    integralFormPositiveKer D K i ≃ₐ[ℤ[T;T⁻¹]] integralFormNegativeKer D K i :=
  ((chevalleyA D K).subalgebraMap _).trans (Subalgebra.equivOfEq _ _ (map_chevalleyA_ker i))

variable (D K) in
private noncomputable def chevalleyHalf :
    integralFormPositive D K ≃ₐ[ℤ[T;T⁻¹]] integralFormNegative D K :=
  ((chevalleyA D K).subalgebraMap _).trans
    (Subalgebra.equivOfEq _ _ (map_chevalleyInvolution_integralFormPositive D K))

variable (D K) in
/-- **Decomposition of `U_A^-` at a simple root.** If `vᵢ` is not a root of unity, then
`(sₙ) ↦ ∑ sₙ Fᵢ^(n)` is an isomorphism from the finitely supported sequences of elements of `U_A^-`
killed by `Rᵢ` onto `U_A^-`. -/
noncomputable def integralFormNegativeDecomposition (i : ι)
    (hi : IsGenericQuantumParameter (v ^ D.symmetrizer i)) :
    (ℕ →₀ integralFormNegativeKer D K i) ≃ₗ[ℤ[T;T⁻¹]] integralFormNegative D K :=
  (Finsupp.mapRange.linearEquiv (chevalleyKer D K i).symm.toLinearEquiv).trans
    ((integralFormPositiveDecomposition D K i hi).trans (chevalleyHalf D K).toLinearEquiv)

theorem coe_integralFormNegativeDecomposition_apply {i : ι}
    (hi : IsGenericQuantumParameter (v ^ D.symmetrizer i))
    (s : ℕ →₀ integralFormNegativeKer D K i) :
    (integralFormNegativeDecomposition D K i hi s :
        QuantizedEnvelopingAlgebra D (laurentParameter K)) =
      s.sum fun n x => (x : QuantizedEnvelopingAlgebra D (laurentParameter K)) * F^(i, n) := by
  have h1 : (integralFormNegativeDecomposition D K i hi s :
      QuantizedEnvelopingAlgebra D (laurentParameter K)) =
        chevalleyInvolution D v (integralFormPositiveDecomposition D K i hi
          (Finsupp.mapRange.linearEquiv (chevalleyKer D K i).symm.toLinearEquiv s)) := rfl
  have h2 (x : integralFormNegativeKer D K i) : chevalleyInvolution D v
      ((chevalleyKer D K i).symm x : QuantizedEnvelopingAlgebra D (laurentParameter K)) = x :=
    congrArg Subtype.val ((chevalleyKer D K i).apply_symm_apply x)
  rw [h1, coe_integralFormPositiveDecomposition_apply, Finsupp.mapRange.linearEquiv_apply,
    Finsupp.sum_mapRange_index (by simp), map_finsuppSum]
  refine Finsupp.sum_congr fun n _ => ?_
  rw [map_mul, map_quantumDividedPower, chevalleyInvolution_e]
  exact congrArg (· * _) (h2 _)

/-! ### Base change -/

section BaseChange

open scoped TensorProduct

variable (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

variable (D K) in
/-- The decomposition of `R ⊗ U_A^-` at a simple root, for every `A`-algebra `R`. -/
noncomputable def integralFormNegativeDecompositionBaseChange (i : ι)
    (hi : IsGenericQuantumParameter (v ^ D.symmetrizer i)) :
    (ℕ →₀ R ⊗[ℤ[T;T⁻¹]] integralFormNegativeKer D K i) ≃ₗ[R]
      R ⊗[ℤ[T;T⁻¹]] integralFormNegative D K :=
  (TensorProduct.finsuppRight ℤ[T;T⁻¹] R R (integralFormNegativeKer D K i) ℕ).symm.trans
    ((integralFormNegativeDecomposition D K i hi).baseChange ℤ[T;T⁻¹] R _ _)

/-- Every element of `R ⊗ U_A^-` is `∑ xₙ Fᵢ^(n)` for a unique finitely supported sequence `(xₙ)` in
`R ⊗ ker Rᵢ`. -/
theorem integralFormNegativeDecompositionBaseChange_apply {i : ι}
    (hi : IsGenericQuantumParameter (v ^ D.symmetrizer i))
    (s : ℕ →₀ R ⊗[ℤ[T;T⁻¹]] integralFormNegativeKer D K i) :
    integralFormNegativeDecompositionBaseChange D K R i hi s =
      s.sum fun n x => Algebra.TensorProduct.map (AlgHom.id R R)
        (Subalgebra.inclusion (integralFormNegativeKer_le D K i)) x *
          (1 ⊗ₜ ⟨F^(i, n), quantumDividedPower_f_mem_integralFormNegative i n⟩) := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht =>
    rw [map_add, hs, ht, Finsupp.sum_add_index' (by simp) (by simp [add_mul])]
  | single n x =>
    rw [Finsupp.sum_single_index (by simp)]
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [Finsupp.single_add, map_add, hx, hy, map_add, add_mul]
    | tmul r x =>
      have h1 : (TensorProduct.finsuppRight ℤ[T;T⁻¹] R R (integralFormNegativeKer D K i) ℕ).symm
          (Finsupp.single n (r ⊗ₜ x)) = r ⊗ₜ Finsupp.single n x := by
        rw [LinearEquiv.symm_apply_eq, TensorProduct.finsuppRight_apply_tmul,
          Finsupp.sum_single_index (by simp)]
      rw [integralFormNegativeDecompositionBaseChange, LinearEquiv.trans_apply, h1,
        LinearEquiv.baseChange_tmul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, AlgHom.id_apply]
      congr 1
      refine Subtype.ext ?_
      rw [coe_integralFormNegativeDecomposition_apply, Finsupp.sum_single_index (by simp)]
      rfl

end BaseChange

end QuantizedEnvelopingAlgebra

end TauCeti
