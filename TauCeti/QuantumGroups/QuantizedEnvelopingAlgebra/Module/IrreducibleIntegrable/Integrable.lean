/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.LocallyNilpotent

/-!
# `V(λ)` is integrable and lies in `O_int`

Let `U = QuantizedEnvelopingAlgebra D q` and let `V(λ) = IrreducibleIntegrable D q λ`, with highest
vector `u_λ`. For `q ≠ 0`, `V(λ)` is spanned by the `F`-words `Fᵢ₁ ⋯ Fᵢₙ u_λ`.

* Each `Eᵢ` sends an `F`-word of length `n` on `u_λ` into the span of the `F`-words of length less
  than `n`: it commutes past `Fⱼ` for `j ≠ i`, it meets `Fᵢ` in the scalar `[⟨μ, hᵢ⟩]ᵢ` on a weight
  vector of weight `μ`, and `Eᵢ u_λ = 0`. So every word of length `n + 1` in the `Eᵢ` kills the
  `F`-words of length at most `n`, and every vector of `V(λ)` is killed by all `E`-words of some
  fixed length.
* `Fᵢ^(max(⟨λ, hᵢ⟩, 0) + 1) u_λ = 0`. If `[1 - aᵢⱼ]_(qᵢ)! ≠ 0` for every `j ≠ i`, for instance for
  generic `q`, every element of `U` preserves the vectors killed by a power of `Fᵢ`
  (`exists_f_pow_smul_smul_eq_zero`). Since `u_λ` generates `V(λ)`, every vector is
  killed by a power of `Fᵢ`.

Together with `isTypeOneWeightModule_irreducibleIntegrable`, `V(λ)` is integrable and in Kashiwara's
category `O_int`, for generic `q` (Kashiwara, *On crystal bases*; Lusztig, *Introduction to Quantum
Groups*, Chapter 3). The weight `λ` is arbitrary. If `⟨λ, hᵢ⟩ < 0` for some `i`, then `Fᵢ u_λ = 0`,
so `[⟨λ, hᵢ⟩]ᵢ u_λ = 0`, and `V(λ) = 0` for generic `q`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.exists_list_prod_e_smul_irreducibleIntegrable_eq_zero`: for
  `q ≠ 0`, every vector of `V(λ)` is killed by all `E`-words of some length.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_f_pow_smul_irreducibleIntegrable_eq_zero`: if
  `[1 - aᵢⱼ]_(qᵢ)! ≠ 0` for every `j ≠ i`, `Fᵢ` acts locally nilpotently on `V(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.isIntegrable_irreducibleIntegrable`,
  `TauCeti.QuantizedEnvelopingAlgebra.inOint_irreducibleIntegrable`: for generic `q`, `V(λ)` is
  integrable and lies in `O_int`.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), 155–197.
* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, Chapter 3.
-/

public section

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {lam : X}

/-- The span of the `F`-words of length less than `n` on `u_λ`. -/
private noncomputable abbrev shortWords (D : CartanDatum ι X Y) (q : K) (lam : X) (n : ℕ) :
    Submodule K (IrreducibleIntegrable D q lam) :=
  Submodule.span K
    {v | ∃ w : List ι, w.length < n ∧ (w.map (f D q)).prod • highestVector D q lam = v}

private theorem shortWords_mono {m n : ℕ} (h : m ≤ n) :
    shortWords D q lam m ≤ shortWords D q lam n :=
  Submodule.span_mono fun _ ⟨w, hw, hv⟩ => ⟨w, hw.trans_le h, hv⟩

/-- `Fⱼ` maps the span of the `F`-words of length less than `n` into that of length less than
`n + 1`. -/
private theorem f_smul_mem_shortWords (j : ι) {n : ℕ} {v : IrreducibleIntegrable D q lam}
    (hv : v ∈ shortWords D q lam n) : f D q j • v ∈ shortWords D q lam (n + 1) := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w, hw, rfl⟩ := h
    refine Submodule.subset_span ⟨j :: w, by simpa using hw, ?_⟩
    rw [List.map_cons, List.prod_cons, mul_smul]
  | zero => simp
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_comm]; exact Submodule.smul_mem _ c ha

/-- `Eᵢ` sends an `F`-word of length `n` on `u_λ` into the span of the shorter ones. -/
private theorem e_smul_list_prod_f_smul_mem_shortWords (i : ι) (w : List ι) :
    e D q i • (w.map (f D q)).prod • highestVector D q lam ∈ shortWords D q lam w.length := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, mul_smul, List.length_cons]
    rcases eq_or_ne i j with rfl | hij
    · have h := e_smul_f_pow_succ_smul
        (list_prod_f_smul_mem_weightSpace (highestVector_mem_weightSpace (D := D) (q := q)
          (lam := lam)) w) i 0
      rw [zero_add, pow_one, pow_zero, one_smul] at h
      rw [h]
      exact add_mem (f_smul_mem_shortWords i ih)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, by simp, rfl⟩))
    · rw [← mul_smul, (commute_e_f D q hij).eq, mul_smul]
      exact f_smul_mem_shortWords j ih

private theorem e_smul_mem_shortWords (i : ι) {n : ℕ} {v : IrreducibleIntegrable D q lam}
    (hv : v ∈ shortWords D q lam (n + 1)) : e D q i • v ∈ shortWords D q lam n := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w, hw, rfl⟩ := h
    exact shortWords_mono (by omega) (e_smul_list_prod_f_smul_mem_shortWords i w)
  | zero => simp
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_comm]; exact Submodule.smul_mem _ c ha

/-- Every word of length `n` in the `Eᵢ` kills the `F`-words of length less than `n` on `u_λ`. -/
private theorem list_prod_e_smul_eq_zero_of_mem_shortWords (w : List ι)
    {v : IrreducibleIntegrable D q lam} (hv : v ∈ shortWords D q lam w.length) :
    (w.map (e D q)).prod • v = 0 := by
  induction w using List.reverseRecOn generalizing v with
  | nil =>
    have : shortWords D q lam 0 = ⊥ :=
      Submodule.span_eq_bot.mpr fun _ ⟨w, hw, _⟩ => absurd hw (Nat.not_lt_zero _)
    simpa [this] using hv
  | append_singleton w i ih =>
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_smul]
    exact ih (e_smul_mem_shortWords i (by simpa using hv))

private theorem exists_mem_shortWords (hq : q ≠ 0) (v : IrreducibleIntegrable D q lam) :
    ∃ n, v ∈ shortWords D q lam n := by
  have hv : v ∈ Submodule.span K (Set.range fun w : List ι =>
      (w.map (f D q)).prod • highestVector D q lam) := by
    rw [span_list_prod_f_smul_highestVector_eq_top hq]
    exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w, rfl⟩ := h
    exact ⟨w.length + 1, Submodule.subset_span ⟨w, by omega, rfl⟩⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    exact ⟨max m n, add_mem (shortWords_mono (le_max_left m n) hm)
      (shortWords_mono (le_max_right m n) hn)⟩
  | smul c a _ ha =>
    obtain ⟨n, hn⟩ := ha
    exact ⟨n, Submodule.smul_mem _ c hn⟩

/-- For `q ≠ 0`, every vector of `V(λ)` is killed by all words of some length in the `Eᵢ`. -/
theorem exists_list_prod_e_smul_irreducibleIntegrable_eq_zero (hq : q ≠ 0)
    (v : IrreducibleIntegrable D q lam) :
    ∃ l : ℕ, ∀ w : List ι, w.length = l → (w.map (e D q)).prod • v = 0 := by
  obtain ⟨n, hn⟩ := exists_mem_shortWords hq v
  exact ⟨n, fun w hw => list_prod_e_smul_eq_zero_of_mem_shortWords w (hw ▸ hn)⟩

/-- If `[1 - aᵢⱼ]_(qᵢ)! ≠ 0` for every `j ≠ i` (for instance if `q` is generic), then `Fᵢ` acts
locally nilpotently on `V(λ)`. -/
theorem exists_f_pow_smul_irreducibleIntegrable_eq_zero {i : ι}
    (hfac : ∀ j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)
    (v : IrreducibleIntegrable D q lam) : ∃ n : ℕ, f D q i ^ n • v = 0 := by
  obtain ⟨u, rfl⟩ := exists_smul_highestVector_eq v
  exact exists_f_pow_smul_smul_eq_zero hfac u ⟨_, f_pow_toNat_succ_smul_highestVector_eq_zero i⟩

/-- For generic `q`, `V(λ)` is an integrable module, for every weight `λ`. It is zero if `λ` is not
dominant. -/
theorem isIntegrable_irreducibleIntegrable (hq : IsGenericQuantumParameter q) :
    IsIntegrable D q (IrreducibleIntegrable D q lam) := by
  refine IsIntegrable.mk (isTypeOneWeightModule_irreducibleIntegrable hq.ne_zero)
    (fun i v => ?_) fun i => exists_f_pow_smul_irreducibleIntegrable_eq_zero fun _ _ =>
      quantumFactorial_ne_zero (hq.pow (D.symmetrizer_pos i)) _
  obtain ⟨l, hl⟩ := exists_list_prod_e_smul_irreducibleIntegrable_eq_zero hq.ne_zero v
  exact ⟨l, by simpa using hl (List.replicate l i) (by simp)⟩

/-- For generic `q`, `V(λ)` lies in Kashiwara's category `O_int`, for every weight `λ`. -/
theorem inOint_irreducibleIntegrable (hq : IsGenericQuantumParameter q) :
    InOint D q (IrreducibleIntegrable D q lam) :=
  InOint.mk (isIntegrable_irreducibleIntegrable hq)
    (exists_list_prod_e_smul_irreducibleIntegrable_eq_zero hq.ne_zero)

end QuantizedEnvelopingAlgebra

end TauCeti
