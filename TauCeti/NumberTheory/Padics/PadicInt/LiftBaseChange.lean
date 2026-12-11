/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# `p`-adic extensions of maps that detect divisibility by `p`

Let `φ : M →ₗ[ℤ] T` be a `ℤ`-linear map from an abelian group to a `ℤ_[p]`-module, and let
`φ.liftBaseChange ℤ_[p] : ℤ_[p] ⊗[ℤ] M →ₗ[ℤ_[p]] T` be its `ℤ_[p]`-linear extension. Say that
`φ` *detects divisibility by `p ^ m`* when `φ x ∈ p ^ m • T` forces `x ∈ p ^ m • M`.

* If `M` is a free `ℤ`-module and `φ` detects divisibility by every power of `p`, the
  extension is injective (`LinearMap.injective_liftBaseChange_padicInt`).
* If `T` has no `p`-torsion and `φ` detects divisibility by `p`, the image of the extension is
  saturated: the cokernel is a torsion-free `ℤ_[p]`-module
  (`LinearMap.isTorsionFree_quotient_range_liftBaseChange_padicInt`).
* For free `M` and `T` without `p`-torsion, the extension is injective with torsion-free cokernel
  exactly when `φ` detects divisibility by `p`
  (`LinearMap.injective_liftBaseChange_padicInt_and_isTorsionFree_iff`).

For abelian varieties `A` and `B` over a field and a prime `ℓ` invertible in it, the Tate
realization `Hom(A, B) → Hom_{ℤ_ℓ}(T_ℓ A, T_ℓ B)` detects divisibility by every power of `ℓ`
(Milne, Lemma 10.16). Once `Hom(A, B)` is known to be free, these results therefore give the
embedding of `ℤ_ℓ ⊗ Hom(A, B)` into `Hom_{ℤ_ℓ}(T_ℓ A, T_ℓ B)` with torsion-free cokernel
(Milne, Theorem 10.15).

## References

* J. S. Milne, *Abelian Varieties* (2008), Lemma 10.16 and Theorem 10.15 with its proof.
-/

public section

open TensorProduct

namespace LinearMap

variable {p : ℕ} [Fact p.Prime] {M T : Type*} [AddCommGroup M] [AddCommGroup T] [Module ℤ_[p] T]

/-- Every tensor in `ℤ_[p] ⊗[ℤ] M` is congruent to an element `1 ⊗ₜ w` of `M` modulo `p ^ m`. -/
private lemma exists_eq_one_tmul_add_pow_smul (x : ℤ_[p] ⊗[ℤ] M) (m : ℕ) :
    ∃ (w : M) (t : ℤ_[p] ⊗[ℤ] M), x = 1 ⊗ₜ w + (p : ℤ_[p]) ^ m • t := by
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    obtain ⟨c, hc⟩ := PadicInt.dvd_sub_appr a m
    refine ⟨(a.appr m : ℤ) • y, c ⊗ₜ y, ?_⟩
    rw [← smul_tmul, smul_tmul', ← add_tmul, zsmul_eq_mul, mul_one, smul_eq_mul, ← hc]
    push_cast
    ring_nf
  | add x y hx hy =>
    obtain ⟨w, t, rfl⟩ := hx
    obtain ⟨w', t', rfl⟩ := hy
    exact ⟨w + w', t + t', by rw [tmul_add, smul_add]; abel⟩

/-- A `p`-adic integer divisible by every power of `p` is zero. -/
private lemma eq_zero_of_forall_pow_dvd {r : ℤ_[p]} (h : ∀ m : ℕ, (p : ℤ_[p]) ^ m ∣ r) :
    r = 0 := by
  by_contra hr
  have := (PadicInt.mem_span_pow_iff_le_valuation r hr (r.valuation + 1)).1
    (Ideal.mem_span_singleton.2 (h _))
  omega

/-- For a free `ℤ`-module `M`, a tensor of `ℤ_[p] ⊗[ℤ] M` divisible by every power of `p` is
zero. -/
private lemma eq_zero_of_forall_pow_smul [Module.Free ℤ M] {x : ℤ_[p] ⊗[ℤ] M}
    (h : ∀ m : ℕ, ∃ z, x = (p : ℤ_[p]) ^ m • z) : x = 0 := by
  let B := Algebra.TensorProduct.basis ℤ_[p] (Module.Free.chooseBasis ℤ M)
  refine B.repr.injective (Finsupp.ext fun i ↦ ?_)
  refine (eq_zero_of_forall_pow_dvd fun m ↦ ?_).trans (by simp)
  obtain ⟨z, rfl⟩ := h m
  exact ⟨B.repr z i, by simp⟩

/-- For a free `ℤ`-module `M`, if `1 ⊗ₜ x` is divisible by `p` in `ℤ_[p] ⊗[ℤ] M`, then `x` is
divisible by `p` in `M`. -/
private lemma exists_eq_smul_of_one_tmul_eq_smul [Module.Free ℤ M] {x : M}
    {z : ℤ_[p] ⊗[ℤ] M} (h : (1 : ℤ_[p]) ⊗ₜ[ℤ] x = (p : ℤ_[p]) • z) :
    ∃ y, x = (p : ℤ) • y := by
  let b := Module.Free.chooseBasis ℤ M
  let B := Algebra.TensorProduct.basis ℤ_[p] b
  have hdvd (i) : (p : ℤ) ∣ b.repr x i := by
    have hi := congr($(congrArg B.repr h) i)
    simp only [B, Algebra.TensorProduct.basis_repr_tmul, one_smul, Finsupp.mapRange_apply,
      algebraMap_int_eq, eq_intCast, map_smul, Finsupp.smul_apply, smul_eq_mul] at hi
    rw [← PadicInt.norm_int_lt_one_iff_dvd, PadicInt.norm_lt_one_iff_dvd]
    exact ⟨_, hi⟩
  refine ⟨b.repr.symm (Finsupp.mapRange (· / (p : ℤ)) (Int.zero_ediv _) (b.repr x)),
    b.repr.injective (Finsupp.ext fun i ↦ ?_)⟩
  simp [Int.mul_ediv_cancel' (hdvd i)]

variable (φ : M →ₗ[ℤ] T)

/-- If `T` has no `p`-torsion, a map that detects divisibility by `p` detects divisibility by
every power of `p`. -/
private lemma exists_eq_pow_smul_of_eq_pow_smul (hT : IsSMulRegular T (p : ℤ_[p]))
    (h : ∀ (x : M) (t : T), φ x = (p : ℤ_[p]) • t → ∃ y, x = (p : ℤ) • y) (m : ℕ) {x : M} {t : T}
    (hx : φ x = (p : ℤ_[p]) ^ m • t) : ∃ y, x = (p : ℤ) ^ m • y := by
  induction m generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ m ih =>
    obtain ⟨y, rfl⟩ := h x ((p : ℤ_[p]) ^ m • t) (by rw [hx, pow_succ', mul_smul])
    refine (ih (x := y) (hT (?_ : (p : ℤ_[p]) • φ y = (p : ℤ_[p]) • _))).imp
      fun z hz ↦ by rw [hz, pow_succ', mul_smul]
    rw [← mul_smul, ← pow_succ', ← hx, map_zsmul, ← Int.cast_smul_eq_zsmul ℤ_[p], Int.cast_natCast]

/-- **Injectivity of the `p`-adic extension.** For a free `ℤ`-module `M`, if `φ` detects
divisibility by every power of `p`, its `ℤ_[p]`-linear extension to `ℤ_[p] ⊗[ℤ] M` is
injective. -/
theorem injective_liftBaseChange_padicInt [Module.Free ℤ M]
    (h : ∀ (m : ℕ) (x : M) (t : T), φ x = (p : ℤ_[p]) ^ m • t → ∃ y, x = (p : ℤ) ^ m • y) :
    Function.Injective (φ.liftBaseChange ℤ_[p]) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ eq_zero_of_forall_pow_smul fun m ↦ ?_
  obtain ⟨w, t, rfl⟩ := exists_eq_one_tmul_add_pow_smul x m
  rw [map_add, map_smul, liftBaseChange_one_tmul, add_eq_zero_iff_eq_neg, ← smul_neg] at hx
  obtain ⟨y, rfl⟩ := h m w _ hx
  refine ⟨1 ⊗ₜ y + t, ?_⟩
  rw [tmul_smul, smul_add, ← Int.cast_smul_eq_zsmul ℤ_[p], Int.cast_pow, Int.cast_natCast]

/-- If `T` has no `p`-torsion and `φ` detects divisibility by `p`, then `t` lies in the image of
the `ℤ_[p]`-linear extension of `φ` as soon as `p ^ k • t` does. -/
private lemma mem_range_liftBaseChange_of_pow_smul_mem (hT : IsSMulRegular T (p : ℤ_[p]))
    (h : ∀ (x : M) (t : T), φ x = (p : ℤ_[p]) • t → ∃ y, x = (p : ℤ) • y) (k : ℕ) {t : T}
    (ht : (p : ℤ_[p]) ^ k • t ∈ range (φ.liftBaseChange ℤ_[p])) :
    t ∈ range (φ.liftBaseChange ℤ_[p]) := by
  induction k generalizing t with
  | zero => simpa using ht
  | succ k ih =>
    rw [pow_succ, mul_smul] at ht
    obtain ⟨x, hx⟩ := ih ht
    obtain ⟨w, s, rfl⟩ := exists_eq_one_tmul_add_pow_smul x 1
    rw [pow_one, map_add, map_smul, liftBaseChange_one_tmul] at hx
    have hw : φ w = (p : ℤ_[p]) • (t - φ.liftBaseChange ℤ_[p] s) := by
      rw [smul_sub, ← hx]
      abel
    obtain ⟨y, rfl⟩ := h w _ hw
    refine ⟨1 ⊗ₜ y + s, hT (?_ : (p : ℤ_[p]) • _ = (p : ℤ_[p]) • t)⟩
    rw [← hx, map_add, liftBaseChange_one_tmul, smul_add, map_zsmul,
      ← Int.cast_smul_eq_zsmul ℤ_[p], Int.cast_natCast]

/-- **Saturation of the image of the `p`-adic extension.** If `T` has no `p`-torsion and `φ`
detects divisibility by `p`, then an element of `T` lies in the image of the `ℤ_[p]`-linear
extension of `φ` as soon as some nonzero multiple of it does. -/
theorem mem_range_liftBaseChange_padicInt_of_smul_mem (hT : IsSMulRegular T (p : ℤ_[p]))
    (h : ∀ (x : M) (t : T), φ x = (p : ℤ_[p]) • t → ∃ y, x = (p : ℤ) • y) {r : ℤ_[p]}
    (hr : r ≠ 0) {t : T} (ht : r • t ∈ range (φ.liftBaseChange ℤ_[p])) :
    t ∈ range (φ.liftBaseChange ℤ_[p]) := by
  rw [PadicInt.unitCoeff_spec hr, mul_smul, Submodule.smul_mem_iff_of_isUnit _ (Units.isUnit _)]
    at ht
  exact mem_range_liftBaseChange_of_pow_smul_mem φ hT h _ ht

/-- **Torsion-freeness of the cokernel of the `p`-adic extension.** If `T` has no `p`-torsion and
`φ` detects divisibility by `p`, the cokernel of the `ℤ_[p]`-linear extension of `φ` is a
torsion-free `ℤ_[p]`-module. -/
theorem isTorsionFree_quotient_range_liftBaseChange_padicInt (hT : IsSMulRegular T (p : ℤ_[p]))
    (h : ∀ (x : M) (t : T), φ x = (p : ℤ_[p]) • t → ∃ y, x = (p : ℤ) • y) :
    Module.IsTorsionFree ℤ_[p] (T ⧸ range (φ.liftBaseChange ℤ_[p])) where
  isSMulRegular r hr a b hab := by
    induction a using Submodule.Quotient.induction_on with | H a => ?_
    induction b using Submodule.Quotient.induction_on with | H b => ?_
    dsimp only at hab
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      ← smul_sub] at hab
    exact (Submodule.Quotient.eq _).2
      (mem_range_liftBaseChange_padicInt_of_smul_mem φ hT h hr.ne_zero hab)

/-- **Characterization of the `p`-adic extension.** For a free `ℤ`-module `M` and a `ℤ_[p]`-module
`T` without `p`-torsion, the `ℤ_[p]`-linear extension of `φ` is injective with torsion-free
cokernel exactly when `φ` detects divisibility by `p`. -/
theorem injective_liftBaseChange_padicInt_and_isTorsionFree_iff [Module.Free ℤ M]
    (hT : IsSMulRegular T (p : ℤ_[p])) :
    Function.Injective (φ.liftBaseChange ℤ_[p]) ∧
        Module.IsTorsionFree ℤ_[p] (T ⧸ range (φ.liftBaseChange ℤ_[p])) ↔
      ∀ (x : M) (t : T), φ x = (p : ℤ_[p]) • t → ∃ y, x = (p : ℤ) • y := by
  refine ⟨fun ⟨hinj, htf⟩ x t hx ↦ ?_, fun h ↦ ⟨φ.injective_liftBaseChange_padicInt
    fun m _ _ ↦ exists_eq_pow_smul_of_eq_pow_smul φ hT h m,
    φ.isTorsionFree_quotient_range_liftBaseChange_padicInt hT h⟩⟩
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨z, rfl⟩ : t ∈ range (φ.liftBaseChange ℤ_[p]) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    refine (IsRegular.of_ne_zero hp).isSMulRegular (?_ : (p : ℤ_[p]) •
      (Submodule.Quotient.mk t : T ⧸ range (φ.liftBaseChange ℤ_[p])) = (p : ℤ_[p]) • 0)
    rw [← Submodule.Quotient.mk_smul, ← hx, smul_zero, Submodule.Quotient.mk_eq_zero]
    exact ⟨1 ⊗ₜ x, liftBaseChange_one_tmul _ _ _⟩
  rw [← liftBaseChange_one_tmul ℤ_[p], ← map_smul] at hx
  exact exists_eq_smul_of_one_tmul_eq_smul (hinj hx)

end LinearMap
