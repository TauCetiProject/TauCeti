/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.TensorProduct
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Hopf
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight

/-!
# Tensor products of integrable modules over the quantized enveloping algebra

Let `M` and `N` be modules over `U = QuantizedEnvelopingAlgebra D q`. The coproduct of `U` makes
`M ⊗ N` a `U`-module, `BialgebraModule.Tensor K U M N`, on which

`Eᵢ (m ⊗ n) = Eᵢ m ⊗ n + Kᵢ m ⊗ Eᵢ n`, `Fᵢ (m ⊗ n) = Fᵢ m ⊗ Kᵢ⁻¹ n + m ⊗ Fᵢ n`,
`K_y (m ⊗ n) = K_y m ⊗ K_y n`.

This file shows that type-1 weight modules, integrable modules and modules in `O_int` are closed
under tensor products. The parameter `q` is arbitrary: nilpotence is proved by induction from the
formulas above and not from the quantum binomial formula, so no quantum factorial has to be
invertible.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.e_smul_tmul`,
  `TauCeti.QuantizedEnvelopingAlgebra.f_smul_tmul`,
  `TauCeti.QuantizedEnvelopingAlgebra.k_smul_tmul`: the action of the generators.
* `TauCeti.QuantizedEnvelopingAlgebra.tmul_mem_weightSpace`: `M_λ ⊗ N_μ ⊆ (M ⊗ N)_(λ+μ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.tensor`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.tensor`,
  `TauCeti.QuantizedEnvelopingAlgebra.InOint.tensor`: closure under tensor products.
* `TauCeti.QuantizedEnvelopingAlgebra.e_pow_add_smul_tmul_eq_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.f_pow_add_smul_tmul_eq_zero`: if `Eᵢʳ m = 0` and
  `Eᵢˢ n = 0`, then `Eᵢ^(r + s) (m ⊗ n) = 0`, and likewise for `Fᵢ`; the versions for words are
  `list_prod_e_smul_tmul_eq_zero` and `list_prod_f_smul_tmul_eq_zero`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 3.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapters 3 and 5.
-/

public section

open TauCeti.BialgebraModule

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {N : Type*} [AddCommGroup N] [Module K N] [Module (QuantizedEnvelopingAlgebra D q) N]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]

local notation "U" => QuantizedEnvelopingAlgebra D q

/-! ### The action of the generators -/

/-- `Eᵢ (m ⊗ n) = Eᵢ m ⊗ n + Kᵢ m ⊗ Eᵢ n`. -/
@[simp] theorem e_smul_tmul (i : ι) (m : M) (n : N) :
    e D q i • tmul K U m n =
      tmul K U (e D q i • m) n + tmul K U (simpleK D q i • m) (e D q i • n) :=
  (tensorEquiv K U M N).injective (by simp [tensorAction_apply])

/-- `Fᵢ (m ⊗ n) = Fᵢ m ⊗ Kᵢ⁻¹ n + m ⊗ Fᵢ n`. -/
@[simp] theorem f_smul_tmul (i : ι) (m : M) (n : N) :
    f D q i • tmul K U m n =
      tmul K U (f D q i • m) (simpleKInv D q i • n) + tmul K U m (f D q i • n) :=
  (tensorEquiv K U M N).injective (by simp [tensorAction_apply])

/-- `K_y (m ⊗ n) = K_y m ⊗ K_y n`. -/
@[simp] theorem k_smul_tmul (y : Y) (m : M) (n : N) :
    k D q y • tmul K U m n = tmul K U (k D q y • m) (k D q y • n) :=
  (tensorEquiv K U M N).injective (by simp [tensorAction_apply])

/-! ### Weights -/

/-- `M_λ ⊗ N_μ ⊆ (M ⊗ N)_(λ+μ)`. -/
theorem tmul_mem_weightSpace {lam mu : X} {m : M} {n : N} (hm : m ∈ weightSpace D q M lam)
    (hn : n ∈ weightSpace D q N mu) :
    tmul K U m n ∈ weightSpace D q (Tensor K U M N) (lam + mu) := by
  rw [mem_weightSpace] at hm hn ⊢
  intro y
  rw [k_smul_tmul, hm y, hn y, tmul_smul, ← smul_tmul', smul_smul, map_add, LinearMap.add_apply]
  rcases eq_or_ne q 0 with rfl | hq
  · -- `K_y` is invertible, so a nonzero vector has weight pairing to `0` with `y`
    rcases eq_or_ne (D.pairing lam y) 0 with h | h
    · simp [h]
    · have h0 : m = 0 := by
        have := congrArg (k D (0 : K) (-y) • ·) (hm y)
        simpa [zero_zpow _ h, ← mul_smul, ← k_add] using this
      simp [h0]
  · rw [zpow_add₀ hq, mul_comm]

/-- **The tensor product of two type-1 weight modules is a type-1 weight module.** -/
theorem IsTypeOneWeightModule.tensor (hM : IsTypeOneWeightModule D q M)
    (hN : IsTypeOneWeightModule D q N) : IsTypeOneWeightModule D q (Tensor K U M N) := by
  rw [isTypeOneWeightModule_iff, eq_top_iff]
  rintro x -
  induction x using Tensor.inductionOn with
  | hadd x y hx hy => exact add_mem hx hy
  | htmul m n =>
    have hm : m ∈ ⨆ lam, weightSpace D q M lam := isTypeOneWeightModule_iff.mp hM ▸ trivial
    have hn : n ∈ ⨆ lam, weightSpace D q N lam := isTypeOneWeightModule_iff.mp hN ▸ trivial
    induction hm using Submodule.iSup_induction' with
    | zero => simp
    | add m m' _ _ h h' => rw [add_tmul]; exact add_mem h h'
    | mem lam m hm =>
      induction hn using Submodule.iSup_induction' with
      | zero => simp
      | add n n' _ _ h h' => rw [tmul_add]; exact add_mem h h'
      | mem mu n hn =>
        exact Submodule.mem_iSup_of_mem (lam + mu) (tmul_mem_weightSpace hm hn)

/-! ### Nilpotence -/

/-- If `g i K_y` is a multiple of `K_y g i` for every `i`, then a vector killed by a word in the
`g i` stays killed after `K_y` is applied. -/
private theorem list_prod_smul_k_smul_eq_zero {g : ι → U}
    (hk : ∀ i y, ∃ c : K, g i * k D q y = c • (k D q y * g i)) (y : Y) (w : List ι) {m : M}
    (hm : (w.map g).prod • m = 0) : (w.map g).prod • k D q y • m = 0 := by
  have h : ∃ c : K, (w.map g).prod * k D q y = c • (k D q y * (w.map g).prod) := by
    clear hm
    induction w with
    | nil => exact ⟨1, by simp⟩
    | cons i w ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨d, hd⟩ := hk i y
      refine ⟨c * d, ?_⟩
      rw [List.map_cons, List.prod_cons, mul_assoc, hc, mul_smul_comm, ← mul_assoc, hd,
        smul_mul_assoc, smul_smul, mul_assoc]
  obtain ⟨c, hc⟩ := h
  rw [← mul_smul, hc, smul_assoc, mul_smul, hm, smul_zero, smul_zero]

omit [DecidableEq ι] in
/-- If all words of length `t + 1` in the `g i`, `i ∈ S`, kill `x`, then all those of length `t`
kill `g i x`. -/
private theorem list_prod_smul_smul_eq_zero {A P : Type*} [Ring A] [AddCommGroup P] [Module A P]
    {g : ι → A} {S : Set ι} {i : ι} (hi : i ∈ S) {x : P} {t : ℕ}
    (hx : ∀ w : List ι, (∀ i ∈ w, i ∈ S) → w.length = t + 1 → (w.map g).prod • x = 0)
    (v : List ι) (hv : ∀ j ∈ v, j ∈ S) (hvt : v.length = t) : (v.map g).prod • g i • x = 0 := by
  have h := hx (v ++ [i]) (by simpa [or_imp, forall_and] using ⟨hv, hi⟩) (by simp [hvt])
  simpa [mul_smul] using h

/-- Suppose that `g i (m ⊗ n) = g i m ⊗ K n + K' m ⊗ g i n` for torus elements `K`, `K'`. If all
words of length `r` in the `g i`, `i ∈ S`, kill `m`, and all those of length `s` kill `n`, then all
those of length `r + s` kill `m ⊗ n`. -/
private theorem list_prod_smul_tmul_eq_zero {g : ι → U} {a b : ι → Y}
    (hg : ∀ i (m : M) (n : N), g i • tmul K U m n =
      tmul K U (g i • m) (k D q (b i) • n) + tmul K U (k D q (a i) • m) (g i • n))
    (hk : ∀ i y, ∃ c : K, g i * k D q y = c • (k D q y * g i)) {S : Set ι} (w : List ι)
    (hS : ∀ i ∈ w, i ∈ S) {r s : ℕ} (hw : w.length = r + s) {m : M} {n : N}
    (hm : ∀ w : List ι, (∀ i ∈ w, i ∈ S) → w.length = r → (w.map g).prod • m = 0)
    (hn : ∀ w : List ι, (∀ i ∈ w, i ∈ S) → w.length = s → (w.map g).prod • n = 0) :
    (w.map g).prod • tmul K U m n = 0 := by
  induction w using List.reverseRecOn generalizing r s m n with
  | nil =>
    obtain rfl : r = 0 := by simp at hw; omega
    have h0 : m = 0 := by simpa using hm [] (by simp) rfl
    simp [h0]
  | append_singleton w i ih =>
    have hi : i ∈ S := hS i (by simp)
    have hSw : ∀ j ∈ w, j ∈ S := fun j hj => hS j (by simp [hj])
    rw [List.length_append, List.length_singleton] at hw
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_smul, hg,
      smul_add]
    have h1 : (w.map g).prod • tmul K U (g i • m) (k D q (b i) • n) = 0 := by
      rcases r with _ | r
      · have h0 : m = 0 := by simpa using hm [] (by simp) rfl
        simp [h0]
      · exact ih hSw (r := r) (s := s) (by omega)
          (list_prod_smul_smul_eq_zero hi hm) fun v hv hvs =>
          list_prod_smul_k_smul_eq_zero hk _ v (hn v hv hvs)
    have h2 : (w.map g).prod • tmul K U (k D q (a i) • m) (g i • n) = 0 := by
      rcases s with _ | s
      · have h0 : n = 0 := by simpa using hn [] (by simp) rfl
        simp [h0]
      · exact ih hSw (r := r) (s := s) (by omega) (fun v hv hvr =>
          list_prod_smul_k_smul_eq_zero hk _ v (hm v hv hvr)) (list_prod_smul_smul_eq_zero hi hn)
    rw [h1, h2, add_zero]

/-- If all words of length `r` in the `Eᵢ`, `i ∈ S`, kill `m`, and all those of length `s` kill
`n`, then all those of length `r + s` kill `m ⊗ n`. -/
theorem list_prod_e_smul_tmul_eq_zero {S : Set ι} {r s : ℕ} {m : M} {n : N}
    (hm : ∀ w : List ι, (∀ i ∈ w, i ∈ S) → w.length = r → (w.map (e D q)).prod • m = 0)
    (hn : ∀ w : List ι, (∀ i ∈ w, i ∈ S) → w.length = s → (w.map (e D q)).prod • n = 0)
    (w : List ι) (hS : ∀ i ∈ w, i ∈ S) (hw : w.length = r + s) :
    (w.map (e D q)).prod • tmul K U m n = 0 :=
  list_prod_smul_tmul_eq_zero (a := D.simpleTorus) (b := 0)
    (fun i m n => by simp [simpleK_def]) (fun i y => ⟨_, e_mul_k D q y i⟩) w hS hw hm hn

/-- If all words of length `r` in the `Fᵢ`, `i ∈ S`, kill `m`, and all those of length `s` kill
`n`, then all those of length `r + s` kill `m ⊗ n`. -/
theorem list_prod_f_smul_tmul_eq_zero {S : Set ι} {r s : ℕ} {m : M} {n : N}
    (hm : ∀ w : List ι, (∀ i ∈ w, i ∈ S) → w.length = r → (w.map (f D q)).prod • m = 0)
    (hn : ∀ w : List ι, (∀ i ∈ w, i ∈ S) → w.length = s → (w.map (f D q)).prod • n = 0)
    (w : List ι) (hS : ∀ i ∈ w, i ∈ S) (hw : w.length = r + s) :
    (w.map (f D q)).prod • tmul K U m n = 0 :=
  list_prod_smul_tmul_eq_zero (a := 0) (b := fun i => -D.simpleTorus i)
    (fun i m n => by simp [simpleKInv_def]) (fun i y => ⟨_, f_mul_k D q y i⟩) w hS hw hm hn

omit [DecidableEq ι] in
/-- The words of length `r` in the single letter `i` are the power `(g i)ʳ`. -/
private theorem forall_list_prod_smul_eq_zero {A P : Type*} [Ring A] [AddCommGroup P] [Module A P]
    {g : ι → A} {i : ι} {r : ℕ} {x : P} (hx : g i ^ r • x = 0) (w : List ι)
    (hw : ∀ j ∈ w, j ∈ ({i} : Set ι)) (hr : w.length = r) : (w.map g).prod • x = 0 := by
  rw [List.eq_replicate_iff.mpr ⟨hr, hw⟩]
  simpa using hx

/-- If `Eᵢʳ m = 0` and `Eᵢˢ n = 0`, then `Eᵢ^(r + s) (m ⊗ n) = 0`. -/
theorem e_pow_add_smul_tmul_eq_zero {i : ι} {r s : ℕ} {m : M} {n : N}
    (hm : e D q i ^ r • m = 0) (hn : e D q i ^ s • n = 0) :
    e D q i ^ (r + s) • tmul K U m n = 0 := by
  simpa using list_prod_e_smul_tmul_eq_zero (forall_list_prod_smul_eq_zero hm)
    (forall_list_prod_smul_eq_zero hn) (List.replicate (r + s) i) (by simp) (by simp)

/-- If `Fᵢʳ m = 0` and `Fᵢˢ n = 0`, then `Fᵢ^(r + s) (m ⊗ n) = 0`. -/
theorem f_pow_add_smul_tmul_eq_zero {i : ι} {r s : ℕ} {m : M} {n : N}
    (hm : f D q i ^ r • m = 0) (hn : f D q i ^ s • n = 0) :
    f D q i ^ (r + s) • tmul K U m n = 0 := by
  simpa using list_prod_f_smul_tmul_eq_zero (forall_list_prod_smul_eq_zero hm)
    (forall_list_prod_smul_eq_zero hn) (List.replicate (r + s) i) (by simp) (by simp)

/-- If the powers of `x` act locally nilpotently on pure tensors, they do so on all tensors. -/
private theorem exists_pow_smul_eq_zero_of_tmul {x : U}
    (h : ∀ (m : M) (n : N), ∃ r : ℕ, x ^ r • tmul K U m n = 0) (t : Tensor K U M N) :
    ∃ r : ℕ, x ^ r • t = 0 := by
  induction t using Tensor.inductionOn with
  | htmul m n => exact h m n
  | hadd t t' ht ht' =>
    obtain ⟨r, hr⟩ := ht
    obtain ⟨s, hs⟩ := ht'
    exact ⟨r + s, by rw [smul_add, pow_add, mul_smul, mul_smul, hs, smul_zero, ← mul_smul,
      ← pow_add, add_comm r s, pow_add, mul_smul, hr, smul_zero, add_zero]⟩

/-- **The tensor product of two integrable modules is integrable.** -/
theorem IsIntegrable.tensor (hM : IsIntegrable D q M) (hN : IsIntegrable D q N) :
    IsIntegrable D q (Tensor K U M N) := by
  refine .mk (hM.isTypeOneWeightModule.tensor hN.isTypeOneWeightModule)
    (fun i => exists_pow_smul_eq_zero_of_tmul fun m n => ?_)
    fun i => exists_pow_smul_eq_zero_of_tmul fun m n => ?_
  · obtain ⟨r, hr⟩ := hM.exists_pow_e_smul_eq_zero i m
    obtain ⟨s, hs⟩ := hN.exists_pow_e_smul_eq_zero i n
    exact ⟨r + s, e_pow_add_smul_tmul_eq_zero hr hs⟩
  · obtain ⟨r, hr⟩ := hM.exists_pow_f_smul_eq_zero i m
    obtain ⟨s, hs⟩ := hN.exists_pow_f_smul_eq_zero i n
    exact ⟨r + s, f_pow_add_smul_tmul_eq_zero hr hs⟩

/-- **`O_int` is closed under tensor products.** -/
theorem InOint.tensor (hM : InOint D q M) (hN : InOint D q N) :
    InOint D q (Tensor K U M N) := by
  refine .mk (hM.isIntegrable.tensor hN.isIntegrable) fun t => ?_
  induction t using Tensor.inductionOn with
  | htmul m n =>
    obtain ⟨r, hr⟩ := hM.exists_list_prod_e_smul_eq_zero m
    obtain ⟨s, hs⟩ := hN.exists_list_prod_e_smul_eq_zero n
    exact ⟨r + s, fun w hw => list_prod_e_smul_tmul_eq_zero (S := Set.univ)
      (fun v _ hv => hr v hv) (fun v _ hv => hs v hv) w (by simp) hw⟩
  | hadd t t' ht ht' =>
    obtain ⟨r, hr⟩ := ht
    obtain ⟨s, hs⟩ := ht'
    refine ⟨r + s, fun w hw => ?_⟩
    -- the last `r` letters kill `t` and the last `s` letters kill `t'`
    have key {l : ℕ} (hl : l ≤ w.length) {x : Tensor K U M N}
        (hx : ∀ v : List ι, v.length = l → (v.map (e D q)).prod • x = 0) :
        (w.map (e D q)).prod • x = 0 := by
      rw [← List.take_append_drop (w.length - l) w, List.map_append, List.prod_append, mul_smul,
        hx _ (by rw [List.length_drop]; omega), smul_zero]
    rw [smul_add, key (by omega) hr, key (by omega) hs, add_zero]

end TauCeti.QuantizedEnvelopingAlgebra
