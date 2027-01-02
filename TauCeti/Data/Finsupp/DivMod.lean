/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Order.Preorder.Finsupp
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Data.Nat.Cast.Basic
import TauCeti.Data.Nat.ModEq

/-!
# Entrywise division with remainder of exponents

Dividing every entry of an exponent `α : σ →₀ ℕ` by `p` with remainder writes `α` as
`p • μ + ν` with `ν i < p` for all `i`, where `μ` and `ν` are the entrywise quotients and
remainders. For `0 < p` the pair of remainders, valued in `Fin p`, and quotients determines `α`.

More generally, for exponents `s : σ → ℕ` with `s i ≠ 0` chosen per entry, acting on `σ →₀ ℕ` by
the pointwise product `(s • μ) i = s i * μ i`, dividing each entry `α i` by `s i` with remainder
writes `α` as `s • μ + ν` with `ν i < s i`.

## Main definitions

* `Finsupp.modDivEquiv`: for `0 < p`, the equivalence `α ↦ (α % p, α / p)` between `σ →₀ ℕ` and
  `(σ →₀ Fin p) × (σ →₀ ℕ)`.
* `Finsupp.pointwiseSMulAddEquiv`: for `s i ≠ 0`, the equivalence `(μ, ν) ↦ s • μ + ν` onto
  `σ →₀ ℕ`, where `ν i < s i`.

## Main results

* `Finsupp.equivFunOnFinite_symm_sub_one_lt`, `Finsupp.mapRange_finVal_le_sub_one`: the constant
  exponent vector at `p - 1` is below `p` and bounds all residue exponent vectors.
* `Finsupp.nsmul_mapRange_div_add_mapRange_mod`: `p • (α / p) + α % p = α` entrywise.
* `Finsupp.exists_pointwise_smul_add_eq`: every exponent is `s • μ + ν` with `ν i < s i`.
* `Finsupp.exists_pointwise_smul_eq_of_forall_dvd`: an exponent whose entries are divisible by
  the entries of `s` is `s • μ`.
* `Finsupp.modDivEquiv_nsmul_add`: adding `p • γ` keeps the remainders and adds `γ` to the
  quotients.
* `Finsupp.nsmul_add_eq_nsmul_add_iff`: `p • μ + ν` determines `μ` and `ν` when the entries of `ν`
  are below `p`.
* `Finsupp.bijective_add_sumElim_nsmul`: for every `n`, each exponent on `σ ⊕ σ` is uniquely
  `k + (n • u, u)` with `k (inl i) < n` or `k (inr i) = 0` for each `i`.
* `Finsupp.nsmul_add_injective`: for `p ≠ 0`, `μ ↦ p • μ + ν` is injective.
-/

public section

namespace Finsupp

variable {σ : Type*} (p : ℕ)

/-- Each coordinate of the constant exponent vector at `n - 1` is below the positive modulus. -/
theorem equivFunOnFinite_symm_sub_one_lt {n : ℕ} [Finite σ] (hn : n ≠ 0) (i : σ) :
    (equivFunOnFinite.symm fun _ : σ ↦ n - 1) i < n := by
  simpa using Nat.sub_one_lt hn

/-- A residue exponent vector is coordinatewise at most the constant vector at `n - 1`. -/
theorem mapRange_finVal_le_sub_one {n : ℕ} [NeZero n] [Finite σ] (β : σ →₀ Fin n) :
    β.mapRange Fin.val (Fin.val_zero n) ≤ (equivFunOnFinite.symm fun _ : σ ↦ n - 1) :=
  fun i ↦ by simpa using Nat.le_sub_one_of_lt (β i).isLt

/-- Every exponent is `p • μ + ν` for its entrywise quotients `μ` and remainders `ν` by `p`. -/
theorem nsmul_mapRange_div_add_mapRange_mod (α : σ →₀ ℕ) :
    p • α.mapRange (· / p) (Nat.zero_div p) + α.mapRange (· % p) (Nat.zero_mod p) = α := by
  ext i
  simp [Nat.div_add_mod]

/-- An exponent `p • μ + ν` whose entries of `ν` are all below `p` determines its entrywise
quotient `μ` and remainder `ν` by `p`. -/
theorem nsmul_add_eq_nsmul_add_iff {μ μ' ν ν' : σ →₀ ℕ} (hν : ∀ i, ν i < p) (hν' : ∀ i, ν' i < p) :
    p • μ + ν = p • μ' + ν' ↔ μ = μ' ∧ ν = ν' := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h.1, h.2]⟩
  have hi (i : σ) := (Nat.mul_add_eq_mul_add_iff_of_lt (hν i) (hν' i)).1
    (by simpa using DFunLike.congr_fun h i)
  exact ⟨Finsupp.ext fun i ↦ (hi i).1, Finsupp.ext fun i ↦ (hi i).2⟩

section PointwiseSMul

variable {s : σ → ℕ}

/-- The exponent `i ↦ f (α i) (s i)` for an operation `f` with `f 0 n = 0`, such as the entrywise
quotient or remainder of `α` by `s`; it is supported in the support of `α`. -/
private noncomputable def entrywise (f : ℕ → ℕ → ℕ) (hf : ∀ n, f 0 n = 0) (s : σ → ℕ) (α : σ →₀ ℕ) :
    σ →₀ ℕ :=
  onFinset α.support (fun i ↦ f (α i) (s i)) fun i h ↦
    mem_support_iff.mpr fun h0 ↦ h (by simp [h0, hf])

/-- An exponent `α` with `s i ∣ α i` for all `i` is `s • μ` for its entrywise quotients `μ`. -/
theorem exists_pointwise_smul_eq_of_forall_dvd {α : σ →₀ ℕ} (h : ∀ i, s i ∣ α i) :
    ∃ μ : σ →₀ ℕ, s • μ = α :=
  ⟨entrywise (· / ·) Nat.zero_div s α,
    Finsupp.ext fun i ↦ by simp [entrywise, Nat.mul_div_cancel' (h i)]⟩

/-- For `s i ≠ 0`, every exponent is `s • μ + ν` for a unique exponent `μ` and a unique `ν` with
`ν i < s i` for all `i`: the entrywise quotients and remainders by `s`. -/
noncomputable def pointwiseSMulAddEquiv (hs : ∀ i, s i ≠ 0) :
    (σ →₀ ℕ) × {ν : σ →₀ ℕ // ∀ i, ν i < s i} ≃ (σ →₀ ℕ) where
  toFun μν := s • μν.1 + μν.2
  invFun α := (entrywise (· / ·) Nat.zero_div s α, ⟨entrywise (· % ·) Nat.zero_mod s α,
    fun i ↦ by simpa [entrywise] using Nat.mod_lt _ (Nat.pos_of_ne_zero (hs i))⟩)
  left_inv μν := by
    ext i
    · simp [entrywise, Nat.mul_add_div (Nat.pos_of_ne_zero (hs i)),
        Nat.div_eq_of_lt (μν.2.property i)]
    · simp [entrywise, Nat.mod_eq_of_lt (μν.2.property i)]
  right_inv α := by
    ext i
    simp [entrywise, Nat.div_add_mod]

@[simp]
theorem pointwiseSMulAddEquiv_apply (hs : ∀ i, s i ≠ 0)
    (μν : (σ →₀ ℕ) × {ν : σ →₀ ℕ // ∀ i, ν i < s i}) :
    pointwiseSMulAddEquiv hs μν = s • μν.1 + μν.2 := (rfl)

/-- The first component of `(pointwiseSMulAddEquiv hs).symm α` is the vector of quotients of `α` by
`s`. -/
@[simp]
theorem pointwiseSMulAddEquiv_symm_apply_fst (hs : ∀ i, s i ≠ 0) (α : σ →₀ ℕ) (i : σ) :
    ((pointwiseSMulAddEquiv hs).symm α).1 i = α i / s i := (rfl)

/-- The second component of `(pointwiseSMulAddEquiv hs).symm α` is the vector of remainders of `α`
by `s`. -/
@[simp]
theorem pointwiseSMulAddEquiv_symm_apply_snd (hs : ∀ i, s i ≠ 0) (α : σ →₀ ℕ) (i : σ) :
    ((pointwiseSMulAddEquiv hs).symm α).2.val i = α i % s i := (rfl)

/-- Every exponent `α` is `s • μ + ν` with `ν i < s i` for all `i`, for the entrywise quotients
`μ i = α i / s i` and remainders `ν i = α i % s i`. -/
theorem exists_pointwise_smul_add_eq (hs : ∀ i, s i ≠ 0) (α : σ →₀ ℕ) :
    ∃ μ ν : σ →₀ ℕ, (∀ i, ν i < s i) ∧ s • μ + ν = α :=
  ⟨((pointwiseSMulAddEquiv hs).symm α).1, ((pointwiseSMulAddEquiv hs).symm α).2,
    ((pointwiseSMulAddEquiv hs).symm α).2.property,
    by rw [← pointwiseSMulAddEquiv_apply hs, Equiv.apply_symm_apply]⟩

end PointwiseSMul

section SumElim

/-- Every exponent `v` on `σ ⊕ σ` is uniquely of the form `k + (n • u, u)`, where at each `i` either
the first coordinate of `k` is below `n` or the second one is zero. -/
theorem bijective_add_sumElim_nsmul (n : ℕ) :
    Function.Bijective fun x : (σ →₀ ℕ) ×
        {k : σ ⊕ σ →₀ ℕ // ∀ i, k (.inl i) < n ∨ k (.inr i) = 0} ↦
      (x.2 : σ ⊕ σ →₀ ℕ) + sumElim (n • x.1) x.1 := by
  refine ⟨fun ⟨u, k, hk⟩ ⟨u', k', hk'⟩ h ↦ ?_, fun v ↦ ?_⟩
  · have hu : u = u' := by
      ext i
      have h₁ := DFunLike.congr_fun h (.inl i)
      have h₂ := DFunLike.congr_fun h (.inr i)
      simp only [add_apply, sumElim_inl, sumElim_inr, smul_apply,
        smul_eq_mul] at h₁ h₂
      have hi := hk i
      have hi' := hk' i
      rcases lt_trichotomy (u i) (u' i) with hlt | heq | hlt
      · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at this
        omega
      · exact heq
      · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at this
        omega
    subst hu
    simpa using h
  · rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨⟨v.comapDomain .inr Sum.inr_injective.injOn,
        v - sumElim 0 (v.comapDomain .inr Sum.inr_injective.injOn), fun i ↦ .inr (by simp)⟩,
        by ext (i | i) <;> simp⟩
    let u : σ →₀ ℕ := zipWith (fun a b ↦ min (a / n) b) (by simp)
      (v.comapDomain .inl Sum.inl_injective.injOn) (v.comapDomain .inr Sum.inr_injective.injOn)
    have hu (i : σ) : u i = min (v (.inl i) / n) (v (.inr i)) := by simp [u]
    have hdiv (i : σ) := Nat.div_add_mod (v (.inl i)) n
    have hmod (i : σ) := Nat.mod_lt (v (.inl i)) (Nat.pos_of_ne_zero hn)
    have hle (i : σ) : n * u i ≤ v (.inl i) := by
      rw [hu]
      exact (Nat.mul_le_mul_left n (min_le_left _ _)).trans (Nat.mul_div_le _ _)
    refine ⟨⟨u, v - sumElim (n • u) u, fun i ↦ ?_⟩, ext ?_⟩
    · simp only [tsub_apply, sumElim_inl, sumElim_inr, smul_apply,
        smul_eq_mul]
      rcases le_total (v (.inl i) / n) (v (.inr i)) with h | h
      · rw [hu, min_eq_left h]
        have := hdiv i
        have := hmod i
        omega
      · rw [hu, min_eq_right h]
        omega
    · rintro (i | i)
      · simpa using Nat.sub_add_cancel (hle i)
      · simpa using Nat.sub_add_cancel (by rw [hu]; exact min_le_right _ _)

end SumElim

section ModDivEquiv

variable [NeZero p]

/-- Adding a fixed exponent after scaling by `p ≠ 0` is injective on exponents. -/
theorem nsmul_add_injective (ν : σ →₀ ℕ) : Function.Injective fun μ : σ →₀ ℕ ↦ p • μ + ν :=
  (add_left_injective ν).comp (nsmul_right_injective (NeZero.ne p))

/-- For `0 < p`, an exponent `α` is determined by its entrywise remainders by `p`, valued in
`Fin p`, and its entrywise quotients by `p`: `α = p • (α / p) + α % p`. -/
noncomputable def modDivEquiv : (σ →₀ ℕ) ≃ (σ →₀ Fin p) × (σ →₀ ℕ) where
  toFun α := (α.mapRange (Fin.ofNat p) (Fin.ofNat_zero p), α.mapRange (· / p) (Nat.zero_div p))
  invFun βγ := βγ.1.mapRange Fin.val (Fin.val_zero p) + p • βγ.2
  left_inv α := by
    ext i
    simp [Nat.mod_add_div]
  right_inv βγ := by
    have hp : 0 < p := Nat.pos_of_neZero p
    ext i
    · simp [Nat.mod_eq_of_lt (βγ.1 i).isLt]
    · simp [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (βγ.1 i).isLt]

/-- The first component of `modDivEquiv p α` is the vector of remainders of `α` by `p`. -/
@[simp]
theorem modDivEquiv_apply_fst (α : σ →₀ ℕ) :
    (modDivEquiv p α).1 = α.mapRange (Fin.ofNat p) (Fin.ofNat_zero p) :=
  (rfl)

/-- The second component of `modDivEquiv p α` is the vector of quotients of `α` by `p`. -/
@[simp]
theorem modDivEquiv_apply_snd (α : σ →₀ ℕ) :
    (modDivEquiv p α).2 = α.mapRange (· / p) (Nat.zero_div p) :=
  (rfl)

/-- The inverse of `modDivEquiv p` sends remainders `β` and quotients `γ` to `β + p • γ`. -/
@[simp]
theorem modDivEquiv_symm_apply (βγ : (σ →₀ Fin p) × (σ →₀ ℕ)) :
    (modDivEquiv p).symm βγ = βγ.1.mapRange Fin.val (Fin.val_zero p) + p • βγ.2 :=
  (rfl)

/-- Adding `p • γ` to an exponent keeps its remainders by `p` and adds `γ` to its quotients. -/
theorem modDivEquiv_nsmul_add (γ α : σ →₀ ℕ) :
    modDivEquiv p (p • γ + α) = ((modDivEquiv p α).1, γ + (modDivEquiv p α).2) := by
  have hp : 0 < p := Nat.pos_of_neZero p
  ext i
  · simp
  · simp [Nat.mul_add_div hp]

end ModDivEquiv

end Finsupp
