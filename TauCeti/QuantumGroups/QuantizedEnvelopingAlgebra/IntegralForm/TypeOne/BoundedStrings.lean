/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization.ShortStrings
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.TensorProduct
import TauCeti.Algebra.Bialgebra.Module.TensorProduct.Bilinear
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.HighestComponent
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Torus
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Spanning

/-!
# Tensor products of highest-weight modules with bounded strings

Let `U_k` be the specialized integral form over a field `k` for which it is a Hopf algebra, at an
arbitrary `q ∈ kˣ`, and let `M` and `N` be type-1 modules. Let `bᵢ` be natural numbers that are at
most the string bounds: `[r]ᵢ ≠ 0` in `k` for `0 < r < bᵢ`. Suppose that `M` has a highest-weight
vector `m` of weight `λ` with strings shorter than `bᵢ`, which means that `Fᵢ^(r) m = 0` for
`r ≥ bᵢ`, `r > 0`, and that the `Eᵢ` and `Fᵢ` with `bᵢ ≥ 2` act by `0` on `N`.

If `M` and `N` are simple and `N` has a highest-weight vector, this file proves that `M ⊗ N` is
simple. At a root of unity one can take for `bᵢ` the orders of `q^(2 dᵢ)`. If `q = 1` and `k` has
characteristic `p > 0` one can take `bᵢ = p`.

## The proof

* `m ⊗ n` generates `M ⊗ N` if `m` generates `M` and the weight vector `n` generates `N`. Let `P` be
  a submodule that contains `m ⊗ n`. Then the `y` with `m ⊗ y ∈ P` form a subspace stable under the
  `Eᵢ^(r)` and the `Fᵢ^(r)`, which is `N`. For the `Fᵢ^(r)` this holds because in `Fᵢ^(r) (m ⊗ y)`
  the terms `Fᵢ^(a) m ⊗ Fᵢ^(r - a) y'` with `a > 0` vanish if `Fᵢ^(r) y ≠ 0`. Then the `x` with
  `x ⊗ N ⊆ P` form a subspace stable under the `Fᵢ^(r)`, which is `M`.
* A vector `z` killed by the `Eᵢ^(r)`, `r > 0`, is `m ⊗ y` for such a vector `y`. Here `y` is the
  highest component of `z`. By `SatisfiesWeightLaws.injOn_contractFst_lineCoord_primitive` it is
  enough that the `Eᵢ^(r)` kill `y`. By the coproduct, `Eᵢ^(r) y` is, up to a nonzero scalar and
  sign, a sum of the highest components of the terms with `Eᵢ^(a)`, `0 < a ≤ r`, on the first
  factor. For `a < bᵢ` such a term is zero because `Eᵢ^(a)` is a multiple of `Eᵢ^a` and `Eᵢ ⊗ 1`
  kills `z`. For `a ≥ bᵢ` it is zero because `λ - a αᵢ` is not a weight of `M`.

## Main results

In the namespace `TauCeti.QuantizedEnvelopingAlgebra`:

* `IsHighestWeightVector.span_tmul_eq_top`: `m ⊗ n` generates `M ⊗ N`.
* `IsHighestWeightVector.forall_dividedE_smul_eq_zero_iff_exists_eq_tmul`: the vectors of `M ⊗ N`
  killed by the `Eᵢ^(r)`, `r > 0`, are the `m ⊗ y` with `y` killed by the `Eᵢ^(r)`, `r > 0`.
* `IsHighestWeightVector.isSimpleModule_tensor_of_le_stringBound`: `M ⊗ N` is simple.
-/

public section

open LaurentPolynomial Finset

namespace TauCeti.QuantizedEnvelopingAlgebra

open BialgebraModule

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y} {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  [IsIntegralFormTensorSeparated D k]
  {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M]
  {N : Type*} [AddCommGroup N] [Module k N] [Module (IntegralFormBaseChange D k) N]
  [IsScalarTower k (IntegralFormBaseChange D k) N]

local notation "𝒰" => IntegralFormBaseChange D k

/-! ### Generation -/

section Generation

variable {w : X → Submodule k M} {w' : X → Submodule k N} {lam mu : X} {m : M} {n : N}

/-- Let `P` be a `U_k`-submodule of `M ⊗ N` that contains `m ⊗ y`, and let `b` be at most the string
bound. If `Fᵢ^(r) m = 0` for `r ≥ b`, `r > 0`, and `Fᵢ` kills `N` in case `b ≥ 2`, then `P` contains
every `m ⊗ Fᵢ^(r) y`. The vectors `m` and `y` need not have a weight. -/
theorem tmul_specializedDividedF_smul_mem_of_le_stringBound
    {P : Submodule 𝒰 (Tensor k 𝒰 M N)} {m : M} {i : ι} {b : ℕ} (hb : b ≤ stringBound D k i)
    (hFm : ∀ r, b ≤ r + 1 → specializedDividedF D k i (r + 1) • m = 0)
    (hF : 2 ≤ b → ∀ y : N, specializedDividedF D k i 1 • y = 0) {y : N}
    (hy : tmul k 𝒰 m y ∈ P) (r : ℕ) : tmul k 𝒰 m (specializedDividedF D k i r • y) ∈ P := by
  by_cases h0 : specializedDividedF D k i r • y = 0
  · rw [h0, tmul_zero]
    exact zero_mem _
  have h1 := P.smul_mem (specializedDividedF D k i r) hy
  rw [specializedDividedF_smul_tmul, sum_range_succ', sum_eq_zero fun a ha => ?_, zero_add] at h1
  · simpa only [zero_mul, mul_zero, Nat.sub_zero, Nat.cast_zero, T_zero, map_one, one_smul,
      pow_zero, specializedDividedF_zero] using h1
  rw [mem_range] at ha
  obtain hle | hlt := le_or_gt b (a + 1)
  · rw [hFm a hle, zero_tmul, smul_zero]
  have hF' := hF (by omega)
  -- `Fᵢ^(r) y ≠ 0`, so the string bound `s` is finite and divides `r`. It does not divide `a + 1`.
  obtain ⟨s, hs, hsr⟩ : ∃ s : ℕ, stringBound D k i = s ∧ s ∣ r := by
    by_contra! h2
    exact h0 (specializedDividedF_smul_eq_zero_of_not_dvd (hF' y) (by omega) h2)
  have hsa : ¬ s ∣ r - (a + 1) := fun h2 => by
    have h3 := Nat.dvd_sub hsr h2
    rw [Nat.sub_sub_self ha] at h3
    exact Nat.not_dvd_of_pos_of_lt a.succ_pos (hlt.trans_le (Nat.cast_le.1 (hs ▸ hb))) h3
  have h3 (x : N) : specializedDividedF D k i (r - (a + 1)) • x = 0 :=
    specializedDividedF_smul_eq_zero_of_not_dvd (hF' x)
      (fun h2 => hsa (by rw [h2]; exact dvd_zero s))
      fun t ht => Nat.cast_injective (R := ℕ∞) (hs.symm.trans ht) ▸ hsa
  rw [h3, tmul_zero, smul_zero]

/-- **`m ⊗ n` generates `M ⊗ N`** if the highest-weight vector `m` generates `M`, the weight vector
`n` generates `N`, and there are numbers `bᵢ`, at most the string bounds, such that `Fᵢ^(r)` kills
`m` for `r ≥ bᵢ`, `r > 0`, and `Fᵢ` kills `N` if `bᵢ ≥ 2`. -/
theorem IsHighestWeightVector.span_tmul_eq_top (hm : IsHighestWeightVector D w lam m)
    (h : SatisfiesWeightLaws D M w) (hgen : Submodule.span 𝒰 {m} = ⊤)
    (h' : SatisfiesWeightLaws D N w') (hn : n ∈ w' mu) (hgen' : Submodule.span 𝒰 {n} = ⊤)
    {b : ι → ℕ} (hb : ∀ i, b i ≤ stringBound D k i)
    (hFm : ∀ i r, b i ≤ r + 1 → specializedDividedF D k i (r + 1) • m = 0)
    (hF : ∀ i, 2 ≤ b i → ∀ y : N, specializedDividedF D k i 1 • y = 0) :
    Submodule.span 𝒰 {BialgebraModule.tmul k 𝒰 m n} = ⊤ := by
  set P := Submodule.span 𝒰 {BialgebraModule.tmul k 𝒰 m n}
  let B := Tensor.mk k 𝒰 M N
  let S : Submodule k N := (P.restrictScalars k).comap (B m)
  have hS {y : N} : y ∈ S ↔ BialgebraModule.tmul k 𝒰 m y ∈ P := by
    simp only [S, B, Submodule.mem_comap, Tensor.mk_apply, Submodule.restrictScalars_mem]
  have h1 (y : N) : BialgebraModule.tmul k 𝒰 m y ∈ P := by
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1 (hgen' ▸ Submodule.mem_top : y ∈ _)
    refine hS.1 (smul_mem_of_dividedPower_smul_mem (fun i r y hy => hS.2 ?_)
      (fun i r y hy => hS.2 (tmul_specializedDividedF_smul_mem_of_le_stringBound (hb i) (hFm i)
        (hF i) (hS.1 hy) (r + 1))) (h'.le_toralWeightSpace mu hn)
      (hS.2 (Submodule.mem_span_singleton_self _)) u)
    have h2 := P.smul_mem (specializedDividedE D k i (r + 1)) (hS.1 hy)
    rw [hm.dividedE_smul_tmul h] at h2
    exact ((P.restrictScalars k).smul_mem_iff
      (pow_ne_zero _ (zpow_ne_zero _ (laurentParameter_ne_zero k)))).1 h2
  let S' : Submodule k M := ⨅ y, (P.restrictScalars k).comap (B.flip y)
  have hS' {x : M} : x ∈ S' ↔ ∀ y, BialgebraModule.tmul k 𝒰 x y ∈ P := by
    simp only [S', B, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.flip_apply,
      Tensor.mk_apply, Submodule.restrictScalars_mem]
  refine eq_top_iff.2 fun z _ => ?_
  induction z using Tensor.inductionOn with
  | htmul x y =>
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1 (hgen ▸ Submodule.mem_top : x ∈ _)
    exact hS'.1 (hm.smul_mem_of_dividedF_smul_mem h (hS'.2 h1) (fun i r x hx =>
      hS'.2 (tmul_specializedDividedF_smul_mem_of_forall (hS'.1 hx) i (r + 1))) u) y
  | hadd z z' hz hz' => exact add_mem (hz trivial) (hz' trivial)

end Generation

/-! ### The vectors killed by the `Eᵢ^(r)` -/

variable [DecidableEq X] {G : InternalGrading k M X} {lam : X} {m : M}

/-- **The vectors of `M ⊗ N` killed by every `Eᵢ^(r)`, `r > 0`, are the `m ⊗ y` with `y` killed by
every `Eᵢ^(r)`, `r > 0`**, if `m` is a highest-weight vector of weight `λ` with `M_λ = k m`, every
primitive vector of `M` is a multiple of `m`, and there are numbers `bᵢ`, at most the string bounds,
such that `λ - r αᵢ` is not a weight of `M` for `r ≥ bᵢ`, `r > 0`, and `Eᵢ` kills `N` if `bᵢ ≥ 2`.
The module `M` need not be generated by `m`, and `N` needs no grading. -/
theorem IsHighestWeightVector.forall_dividedE_smul_eq_zero_iff_exists_eq_tmul
    (hm : IsHighestWeightVector D G.piece lam m) (h : SatisfiesWeightLaws D M G.piece)
    (hline : G.piece lam = k ∙ m) (hprim : ∀ μ, primitiveVectors D G μ ≤ k ∙ m)
    {b : ι → ℕ} (hb : ∀ i, b i ≤ stringBound D k i)
    (hbot : ∀ i r, b i ≤ r + 1 → G.piece (lam - (r + 1) • D.root i) = ⊥)
    (hE : ∀ i, 2 ≤ b i → ∀ y : N, specializedDividedE D k i 1 • y = 0) {z : Tensor k 𝒰 M N} :
    (∀ i r, specializedDividedE D k i (r + 1) • z = 0) ↔
      ∃ y : N, (∀ i r, specializedDividedE D k i (r + 1) • y = 0) ∧
        z = BialgebraModule.tmul k 𝒰 m y := by
  have hmul {y : N} (hy : ∀ i r, specializedDividedE D k i (r + 1) • y = 0) (i : ι) (r : ℕ) :
      specializedDividedE D k i (r + 1) • BialgebraModule.tmul k 𝒰 m y = 0 := by
    rw [hm.dividedE_smul_tmul h, hy, tmul_zero, smul_zero]
  refine ⟨fun hz => ?_, fun ⟨y, hy, hzy⟩ => hzy ▸ hmul hy⟩
  let ξ := G.lineCoord hline hm.ne_zero
  -- The terms with `Eᵢ^(a)`, `a > 0`, on the first factor do not contribute.
  have h0 (i : ι) {a : ℕ} (ha : a ≠ 0) (s : ℕ) (η : Module.Dual k N) :
      ξ (specializedDividedE D k i a • specializedK D k (D.simpleTorus i) ^ s •
        contractSnd 𝒰 η z) = 0 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
    rw [h.lineCoord_specializedDividedE_smul_k_pow_smul hline hm.ne_zero]
    refine mul_eq_zero_of_right _ ?_
    obtain hlt | hle := lt_or_ge (a + 1) (b i)
    · rw [specializedDividedE_smul_eq_zero_of_lt (specializedDividedE_one_smul_contractSnd_eq_zero
        (fun y => by rw [hE i (by omega), map_zero]) (hz i 0)) a.succ_ne_zero
        ((Nat.cast_lt.2 hlt).trans_le (hb i)), map_zero]
    · exact h.lineCoord_specializedDividedE_smul_eq_zero hline hm.ne_zero (hbot i a hle) _
  have hy (i : ι) (r : ℕ) : specializedDividedE D k i (r + 1) • contractFst 𝒰 ξ z = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun η => ?_
    have h1 := congrArg ξ (contractSnd_specializedDividedE_smul η i (r + 1) z)
    rw [hz, map_zero, map_zero, map_sum, sum_eq_single_of_mem 0 (by simp)
      fun a _ ha => by rw [map_smul, h0 i ha, smul_zero]] at h1
    -- The term with `a = 0` is a nonzero multiple of `η (Eᵢ^(r + 1) y)`.
    have h2 := h.lineCoord_specializedDividedE_smul_k_pow_smul hline hm.ne_zero i 0 (r + 1)
      (D.simpleTorus i)
      (contractSnd 𝒰 (η ∘ₗ Algebra.lsmul k k N (specializedDividedE D k i (r + 1))) z)
    simp only [specializedDividedE_zero, one_smul] at h2
    simp only [zero_mul, mul_zero, Nat.cast_zero, Nat.sub_zero, T_zero, map_one, one_smul,
      specializedDividedE_zero] at h1
    rw [h2, apply_contractSnd] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left
      (pow_ne_zero _ (zpow_ne_zero _ (laurentParameter_ne_zero k)))
  refine ⟨_, hy, h.injOn_contractFst_lineCoord_primitive hline hm.ne_zero hprim hz (hmul hy) ?_⟩
  rw [contractFst_tmul, G.lineCoord_self, one_smul]

/-! ### Simplicity -/

/-- **`M ⊗ N` is simple** if `M` and `N` are simple type-1 modules with highest-weight vectors `m`
and `n`, and there are numbers `bᵢ`, at most the string bounds, such that `Fᵢ^(r)` kills `m` for
`r ≥ bᵢ`, `r > 0`, and `Eᵢ` and `Fᵢ` kill `N` if `bᵢ ≥ 2`. -/
theorem IsHighestWeightVector.isSimpleModule_tensor_of_le_stringBound
    {H : InternalGrading k N X} {mu : X} {n : N}
    [IsSimpleModule (IntegralFormBaseChange D k) M] [IsSimpleModule (IntegralFormBaseChange D k) N]
    (hm : IsHighestWeightVector D G.piece lam m) (h : SatisfiesWeightLaws D M G.piece)
    (hn : IsHighestWeightVector D H.piece mu n) (h' : SatisfiesWeightLaws D N H.piece)
    {b : ι → ℕ} (hb : ∀ i, b i ≤ stringBound D k i)
    (hFm : ∀ i r, b i ≤ r + 1 → specializedDividedF D k i (r + 1) • m = 0)
    (hE : ∀ i, 2 ≤ b i → ∀ y : N, specializedDividedE D k i 1 • y = 0)
    (hF : ∀ i, 2 ≤ b i → ∀ y : N, specializedDividedF D k i 1 • y = 0) :
    IsSimpleModule 𝒰 (Tensor k 𝒰 M N) := by
  refine (hm.tmul hn).isSimpleModule_of_primitiveVectors_le_span (h.tensorProduct h')
    (hm.span_tmul_eq_top h hm.span_eq_top h' hn.mem hn.span_eq_top hb hFm hF) fun ν z hz => ?_
  obtain ⟨y, hy, rfl⟩ := (hm.forall_dividedE_smul_eq_zero_iff_exists_eq_tmul h
    (hm.piece_eq_span h hm.span_eq_top) (hm.primitiveVectors_le_span h) hb
    (fun i r hr => by rw [hm.piece_sub_nsmul_root h hm.span_eq_top, hFm i r hr,
      Submodule.span_zero_singleton]) hE).1 (mem_primitiveVectors.1 hz).2
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1
    (h'.mem_of_forall_dividedE_smul_eq_zero (hn.primitiveVectors_le_span h') hy)
  rw [tmul_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end TauCeti.QuantizedEnvelopingAlgebra
