/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.LocallyNilpotent
public import TauCeti.LinearAlgebra.End.TensorProduct

/-!
# Operations on word kernels of commuting families of endomorphisms

For a family `f : ι → Module.End R M` of endomorphisms, `Module.End.wordKer f d` is the submodule
of vectors killed by all composites of length `d` in `f`. This file proves the closure of
`wordKer` under:

* products (`Module.End.wordKer_prodMap`): `(f i).prodMap (g i)` has word kernel
  `(wordKer f d).prod (wordKer g d)`;
* sums of commuting families (`Module.End.wordKer_inf_wordKer_le_wordKer_add_of_commute`): if
  every `f i` commutes with every `g j`, then for `m, n ≥ 1`,
  `wordKer f m ⊓ wordKer g n ≤ wordKer (fun i ↦ f i + g i) (m + n - 1)`;
* tensor sums (`Module.End.tmul_mem_wordKer_rTensor_add_lTensor`,
  `Module.End.wordKer_rTensor_add_lTensor_eq_top`): if `wordKer f m = ⊤` and `wordKer g n = ⊤`
  with `m, n ≥ 1`, then `wordKer (fun i ↦ (f i).rTensor N + (g i).lTensor M) (m + n - 1) = ⊤`.

In particular, these are the algebraic bounds showing that nilpotent `p`-curvature connections
`Nilp^ν` are closed under finite direct sums and satisfy
`Nilp^{ν₁} ⊗ Nilp^{ν₂} ⊆ Nilp^{ν₁ + ν₂ - 1}` (Katz, Proposition 5.7).

## Main results

* `Module.End.wordKer_prodMap`: word kernel of a product family `f i × g i`.
* `Module.End.wordKer_inf_wordKer_le_wordKer_add_of_commute`: word kernel of a commuting sum.
* `Module.End.wordKer_add_eq_top_of_commute`: nilpotence exponent bound for a commuting sum.
* `Module.End.tmul_mem_wordKer_rTensor_add_lTensor` and
  `Module.End.wordKer_rTensor_add_lTensor_eq_top`: nilpotence exponent bound for
  `f i ⊗ 1 + 1 ⊗ g i` on `M ⊗[R] N`.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39** (1970),
  Proposition 5.7.
-/

public section

open scoped TensorProduct

namespace Module.End

section Prod

variable {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The word kernel of the product family `i ↦ (f i).prodMap (g i)` is the product of the word
kernels of `f` and `g`. -/
theorem wordKer_prodMap (f : ι → Module.End R M) (g : ι → Module.End R N) (d : ℕ) :
    wordKer (fun i ↦ (f i).prodMap (g i)) d = (wordKer f d).prod (wordKer g d) := by
  induction d with
  | zero => simp [wordKer_zero]
  | succ d ih =>
    ext ⟨x, y⟩
    simp only [mem_wordKer_succ, ih, Submodule.mem_prod, LinearMap.prodMap_apply, forall_and]

/-- A product of two nilpotent families of exponent `d` is nilpotent of exponent `d`. -/
theorem wordKer_prodMap_eq_top {f : ι → Module.End R M} {g : ι → Module.End R N} {d : ℕ}
    (hf : wordKer f d = ⊤) (hg : wordKer g d = ⊤) :
    wordKer (fun i ↦ (f i).prodMap (g i)) d = ⊤ := by
  rw [wordKer_prodMap, hf, hg, Submodule.prod_top]

end Prod

section CommuteAdd

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- If every `g j` commutes with every `f i`, then each `g j` preserves `wordKer f d`. -/
theorem map_wordKer_le_of_commute {f g : ι → Module.End R M}
    (hcomm : ∀ i j, Commute (f i) (g j)) (j : ι) (d : ℕ) :
    (wordKer f d).map (g j) ≤ wordKer f d :=
  map_wordKer_le (fun i ↦ by
    simpa only [Module.End.mul_eq_comp] using (hcomm i j).symm.eq) d

/-- Auxiliary form of the commuting-sum bound indexed by `m + 1` and `n + 1`:
`wordKer f (m + 1) ⊓ wordKer g (n + 1) ≤ wordKer (fun i ↦ f i + g i) (m + n + 1)`. -/
private theorem wordKer_succ_inf_wordKer_succ_le_add {f g : ι → Module.End R M}
    (hcomm : ∀ i j, Commute (f i) (g j)) :
    ∀ m n : ℕ, wordKer f (m + 1) ⊓ wordKer g (n + 1) ≤
      wordKer (fun i ↦ f i + g i) (m + n + 1)
  | 0, 0 => by
    intro x ⟨hfx, hgx⟩
    rw [SetLike.mem_coe, mem_wordKer_succ] at hfx hgx
    rw [mem_wordKer_succ]
    intro i
    have hf0 : f i x = 0 := by simpa [wordKer_zero] using hfx i
    have hg0 : g i x = 0 := by simpa [wordKer_zero] using hgx i
    simp [wordKer_zero, hf0, hg0]
  | m + 1, 0 => by
    intro x ⟨hfx, hgx⟩
    rw [SetLike.mem_coe, mem_wordKer_succ] at hfx hgx
    rw [mem_wordKer_succ]
    intro i
    have hg0 : g i x = 0 := by simpa [wordKer_zero] using hgx i
    have hfg : f i x ∈ wordKer g 1 :=
      map_wordKer_le_of_commute (fun a b ↦ (hcomm b a).symm) i 1
        (Submodule.mem_map_of_mem ((mem_wordKer_succ g).mpr hgx))
    rw [LinearMap.add_apply, hg0, add_zero]
    exact wordKer_succ_inf_wordKer_succ_le_add hcomm m 0 ⟨hfx i, hfg⟩
  | 0, n + 1 => by
    intro x ⟨hfx, hgx⟩
    rw [SetLike.mem_coe, mem_wordKer_succ] at hfx hgx
    rw [mem_wordKer_succ]
    intro i
    have hf0 : f i x = 0 := by simpa [wordKer_zero] using hfx i
    have hgf : g i x ∈ wordKer f 1 :=
      map_wordKer_le_of_commute hcomm i 1
        (Submodule.mem_map_of_mem ((mem_wordKer_succ f).mpr hfx))
    rw [LinearMap.add_apply, hf0, zero_add]
    simpa only [zero_add] using wordKer_succ_inf_wordKer_succ_le_add hcomm 0 n ⟨hgf, hgx i⟩
  | m + 1, n + 1 => by
    intro x ⟨hfx, hgx⟩
    rw [mem_wordKer_succ]
    intro i
    rw [LinearMap.add_apply]
    have h1 : f i x ∈ wordKer (fun k ↦ f k + g k) (m + (n + 1) + 1) := by
      refine wordKer_succ_inf_wordKer_succ_le_add hcomm m (n + 1)
        ⟨(mem_wordKer_succ f).mp hfx i, ?_⟩
      exact map_wordKer_le_of_commute (fun a b ↦ (hcomm b a).symm) i (n + 2)
        (Submodule.mem_map_of_mem hgx)
    have h2 : g i x ∈ wordKer (fun k ↦ f k + g k) ((m + 1) + n + 1) := by
      refine wordKer_succ_inf_wordKer_succ_le_add hcomm (m + 1) n
        ⟨?_, (mem_wordKer_succ g).mp hgx i⟩
      exact map_wordKer_le_of_commute hcomm i (m + 2) (Submodule.mem_map_of_mem hfx)
    have heq : m + (n + 1) + 1 = (m + 1) + n + 1 := by omega
    rw [show (m + 1) + (n + 1) = (m + 1) + n + 1 by omega]
    exact add_mem (heq ▸ h1) h2

/-- **Commuting sum bound for `wordKer`.** If every `f i` commutes with every `g j` and
`m, n ≥ 1`, then `wordKer f m ⊓ wordKer g n ≤ wordKer (fun i ↦ f i + g i) (m + n - 1)`. -/
theorem wordKer_inf_wordKer_le_wordKer_add_of_commute {f g : ι → Module.End R M}
    (hcomm : ∀ i j, Commute (f i) (g j)) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    wordKer f m ⊓ wordKer g n ≤ wordKer (fun i ↦ f i + g i) (m + n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa only [show m + 1 + (n + 1) - 1 = m + n + 1 by omega] using
    wordKer_succ_inf_wordKer_succ_le_add hcomm m n

/-- If `f` and `g` are pairwise commuting families of endomorphisms with `wordKer f m = ⊤` and
`wordKer g n = ⊤` (`m, n ≥ 1`), then `wordKer (fun i ↦ f i + g i) (m + n - 1) = ⊤`. -/
theorem wordKer_add_eq_top_of_commute {f g : ι → Module.End R M}
    (hcomm : ∀ i j, Commute (f i) (g j)) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hf : wordKer f m = ⊤) (hg : wordKer g n = ⊤) :
    wordKer (fun i ↦ f i + g i) (m + n - 1) = ⊤ :=
  top_le_iff.mp <| by
    calc (⊤ : Submodule R M) = wordKer f m ⊓ wordKer g n := by rw [hf, hg, inf_top_eq]
      _ ≤ wordKer (fun i ↦ f i + g i) (m + n - 1) :=
        wordKer_inf_wordKer_le_wordKer_add_of_commute hcomm hm hn

end CommuteAdd

section TensorProduct

variable {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- If `x` is killed by all composites of length `d` in `f`, then `x ⊗ₜ y` is killed by all
composites of length `d` in `f i ⊗ 1`. -/
theorem tmul_mem_wordKer_rTensor {f : ι → Module.End R M} {d : ℕ} {x : M}
    (hx : x ∈ wordKer f d) (y : N) :
    x ⊗ₜ[R] y ∈ wordKer (fun i ↦ (f i).rTensor N) d := by
  induction d generalizing x with
  | zero =>
    rw [wordKer_zero, Submodule.mem_bot] at hx ⊢
    rw [hx, TensorProduct.zero_tmul]
  | succ d ih =>
    rw [mem_wordKer_succ] at hx ⊢
    exact fun i ↦ by simpa only [LinearMap.rTensor_tmul] using ih (hx i)

/-- **Tensor-product nilpotence bound on pure tensors.** If `x ∈ wordKer f m` and
`y ∈ wordKer g n` with `m, n ≥ 1`, then `x ⊗ₜ y` lies in the `(m + n - 1)`-th word kernel of
`i ↦ (f i).rTensor N + (g i).lTensor M`. -/
theorem tmul_mem_wordKer_rTensor_add_lTensor {f : ι → Module.End R M} {g : ι → Module.End R N}
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {x : M} {y : N}
    (hx : x ∈ wordKer f m) (hy : y ∈ wordKer g n) :
    x ⊗ₜ[R] y ∈ wordKer (fun i ↦ (f i).rTensor N + (g i).lTensor M) (m + n - 1) :=
  wordKer_inf_wordKer_le_wordKer_add_of_commute
    (fun i j ↦ commute_rTensor_lTensor (f i) (g j)) hm hn
    ⟨tmul_mem_wordKer_rTensor hx y, tmul_mem_wordKer_lTensor M hy x⟩

/-- **Tensor-product nilpotence bound.** If `wordKer f m = ⊤` and `wordKer g n = ⊤` with
`m, n ≥ 1`, then `wordKer (fun i ↦ (f i).rTensor N + (g i).lTensor M) (m + n - 1) = ⊤`. -/
theorem wordKer_rTensor_add_lTensor_eq_top {f : ι → Module.End R M} {g : ι → Module.End R N}
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hf : wordKer f m = ⊤) (hg : wordKer g n = ⊤) :
    wordKer (fun i ↦ (f i).rTensor N + (g i).lTensor M) (m + n - 1) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    exact tmul_mem_wordKer_rTensor_add_lTensor hm hn
      (hf ▸ Submodule.mem_top) (hg ▸ Submodule.mem_top)
  | add u v hu hv => exact add_mem hu hv

end TensorProduct

end Module.End
