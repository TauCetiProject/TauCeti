/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA
public import TauCeti.LowDimTopology.Bordered.TypeDA.Basic
import TauCeti.RingTheory.Idempotents.Corner.Peirce

/-!
# The identity type `DA` bimodule

When the idempotents `ι s` of `A` are cycles summing to `1`, the
identity bimodule `[I]` (`TauCeti.TypeDAStructure.identity`) has one generator at each
idempotent and the single operation `δ¹₂(s, a) = ∑ t, ι s * a * ι t ⊗ t`, so that its block matrix
only has the entries `ι s * aₓ₊₁ * ι t` from `x` to `x + 1`
(`TauCeti.TypeDAStructure.blockMatrix_identity_apply`): it vanishes off the superdiagonal
(`TauCeti.TypeDAStructure.blockMatrix_identity_apply_eq_zero`), and its block from `x` to `x + 1`
is `δ¹₂(aₓ₊₁)` (`TauCeti.TypeDAStructure.blockMatrix_identity_castSucc_succ`). If the
idempotents are moreover orthogonal, the coefficients of `[I] ⊠ N` restricted to the generators
`(idem x, x)` are those of `N`, and the other generators carry zero coefficients
(`TauCeti.TypeDAStructure.boxCoeff_identity`). The identity bimodule is compatible with the
right idempotents `s ↦ s` (`TauCeti.TypeDAStructure.isRightIdemCompatible_identity`), balanced
over them (`TauCeti.TypeDAStructure.isIdemBalanced_identity`), strictly unital
(`TauCeti.TypeDAStructure.isStrictlyUnital_identity`), and
`[I] ⊠_I N` is `N`: its generators are the pairs `(idem x, x)`, with the idempotents and the
coefficients of `N` (`TauCeti.TypeDAStructure.boxTensorTypeD_identity_idem`,
`TauCeti.TypeDAStructure.boxTensorTypeD_identity_coeff`).

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.
-/

public section

open Finset

namespace TauCeti.TypeDAStructure

section Coefficients

variable {R A S : Type*} [Semiring R] [Semiring A] [Module R A] [SMulCommClass R A A]
  [IsScalarTower R A A] {ι : S → A}

variable (ι) in
/-- The operations of the identity bimodule: `δ¹₂(s, a) = ∑ t, ι s * a * ι t ⊗ t`, all others
zero. -/
private noncomputable def identityCoeff :
    (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix S S A)
  | 0 => 0
  | 1 => MultilinearMap.ofSubsingleton (RingHom.id R) A (Matrix S S A) 0 (blockLinear ι)
  | _ + 2 => 0

private theorem identityCoeff_one_apply (a : Fin 1 → A) (s t : S) :
    identityCoeff (R := R) ι 1 a s t = ι s * a 0 * ι t :=
  blockLinear_apply ι (a 0) s t

private theorem identityCoeff_eq_zero {n : ℕ} (hn : n ≠ 1) :
    identityCoeff (R := R) ι n = 0 := by
  match n, hn with
  | 0, _ => rfl
  | _ + 2, _ => rfl

private theorem identityCoeff_apply_eq_zero {n : ℕ} (hn : n ≠ 1) (a : Fin n → A) :
    identityCoeff (R := R) ι n a = 0 := by
  rw [identityCoeff_eq_zero hn, zero_apply]

end Coefficients

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {S : Type*}
variable {d : A →ₗ[R] A} {ι : S → A}

/-- The relation of length two of the identity bimodule:
`∑ u, ι s * a₀ * ι u * ι u * a₁ * ι t = ι s * a₀ * a₁ * ι t` cancels the product term. -/
private theorem identityCoeff_stasheff_two [Fintype S] [CharP R 2] (hιι : ∀ s, ι s * ι s = ι s)
    (hsum : ∑ s, ι s = 1) (a : Fin 2 → A) :
    typeDAComp (identityCoeff (R := R) ι) 2 a + (identityCoeff (R := R) ι 2 a).map d +
      ungradedStasheffDiff (identityCoeff (R := R) ι) d 2 a +
        ungradedStasheffMul (identityCoeff (R := R) ι) 2 a = 0 := by
  -- `∑ u, ι s * a₀ * ι u * ι u * a₁ * ι t = ι s * a₀ * a₁ * ι t`, the product term.
  have hmid : (identityCoeff (R := R) ι ((1 : Fin 3) : ℕ) fun l => a ⟨l, by omega⟩) *
      (identityCoeff (R := R) ι (2 - ((1 : Fin 3) : ℕ)) fun l =>
        a ⟨((1 : Fin 3) : ℕ) + l, by omega⟩) =
      identityCoeff (R := R) ι 1 fun _ => a 0 * a 1 :=
    blockLinear_mul_blockLinear (R := R) hιι hsum (a 0) (a 1)
  have hmul : Fin.contractNth (0 : Fin 1).castSucc (· * ·) a = fun _ => a 0 * a 1 :=
    funext fun l => by
      rw [Fin.fin_one_eq_zero l, Fin.contractNth_apply_of_eq _ _ _ _ rfl, Fin.castSucc_zero,
        Fin.succ_zero_eq_one]
  -- Only the composite `δ₁ * δ₁` and the product term survive, and they cancel.
  rw [typeDAComp_def, Fin.sum_univ_three, hmid, ungradedStasheffDiff_def,
    ungradedStasheffMul_succ, Fin.sum_univ_one, hmul]
  simp only [ne_eq, identityCoeff_apply_eq_zero, Fin.val_zero, Fin.val_two, Nat.sub_zero,
    Nat.sub_self, zero_ne_one, OfNat.ofNat_ne_one, not_false_eq_true, Matrix.mul_zero,
    Matrix.map_zero _ (map_zero d), Finset.sum_const_zero, zero_add, add_zero]
  exact add_self_eq_zero_of_charTwo R _

variable [Fintype S] [CharP R 2]

variable (ι) in
/-- **The identity type `DA` bimodule** `[I]` of a differential algebra `(A, d)` whose idempotents
`ι s` are cycles and sum to `1`, over a ring of characteristic two: one generator `s` at each
idempotent, with `δ¹₂(s, a) = ∑ t, ι s * a * ι t ⊗ t` and all other operations zero. -/
noncomputable def identity (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) : TypeDAStructure d d ι S where
  idem s := s
  coeff := identityCoeff ι
  idem_mul_coeff n a s t := by
    rcases eq_or_ne n 1 with rfl | hn
    · rw [identityCoeff_one_apply, ← mul_assoc, ← mul_assoc, hιι]
    · rw [identityCoeff_apply_eq_zero hn, Matrix.zero_apply, mul_zero]
  coeff_mul_idem n a s t := by
    rcases eq_or_ne n 1 with rfl | hn
    · rw [identityCoeff_one_apply, mul_assoc, hιι]
    · rw [identityCoeff_apply_eq_zero hn, Matrix.zero_apply, zero_mul]
  stasheff n a := by
    -- The relation of length one is the Leibniz rule for `ι s * a * ι t`, and that of length two
    -- is `∑ u, ι s * a * ι u * ι u * b * ι t = ι s * a * b * ι t`.
    -- The only nonzero operation has one algebra input, so composites vanish except in length two.
    have hcomp (n : ℕ) (hn : n ≠ 2) (a : Fin n → A) :
        typeDAComp (identityCoeff (R := R) ι) n a = 0 := by
      rw [typeDAComp_def]
      exact Finset.sum_eq_zero fun k _ => by
        rcases eq_or_ne (k : ℕ) 1 with hk | hk
        · rw [identityCoeff_apply_eq_zero (n := n - k) (by omega), Matrix.mul_zero]
        · rw [identityCoeff_apply_eq_zero hk, Matrix.zero_mul]
    match n with
    | 0 =>
      simp [hcomp 0 (by decide), ungradedStasheffDiff_def,
        identityCoeff_apply_eq_zero (n := 0) (by decide)]
    | 1 =>
      have hmap : (identityCoeff (R := R) ι 1 a).map d =
          identityCoeff (R := R) ι 1 fun _ => d (a 0) := by
        ext s t
        simp only [Matrix.map_apply, identityCoeff_one_apply, hd.map_mul, hι, mul_zero, zero_mul,
          add_zero, zero_add]
      have hupd : Function.update a 0 (d (a 0)) = fun _ => d (a 0) :=
        funext fun l => by rw [Fin.fin_one_eq_zero l, Function.update_self]
      simp only [hcomp 1 (by decide), hmap, ungradedStasheffDiff_def, Fin.sum_univ_one, hupd,
        ungradedStasheffMul_succ, identityCoeff_apply_eq_zero (n := 0) (by decide),
        Finset.sum_const_zero, zero_add, add_zero]
      exact add_self_eq_zero_of_charTwo R _
    | 2 => exact identityCoeff_stasheff_two hιι hsum a
    | n + 3 =>
      simp [hcomp (n + 3) (by omega), ungradedStasheffDiff_def, ungradedStasheffMul_succ,
        identityCoeff_apply_eq_zero]

@[simp]
theorem identity_idem (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) (s : S) :
    (identity ι hd hι hιι hsum).idem s = s :=
  (rfl)

/-- The operation `δ¹₂(s, a) = ∑ t, ι s * a * ι t ⊗ t` of the identity bimodule. -/
@[simp]
theorem identity_coeff_one_apply (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) (a : Fin 1 → A) (s t : S) :
    (identity ι hd hι hιι hsum).coeff 1 a s t = ι s * a 0 * ι t :=
  identityCoeff_one_apply a s t

/-- The operations of the identity bimodule other than `δ¹₂` vanish. -/
theorem identity_coeff_eq_zero (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) {n : ℕ} (hn : n ≠ 1) :
    (identity ι hd hι hιι hsum).coeff n = 0 :=
  identityCoeff_eq_zero hn

/-- The operations of the identity bimodule vanish from arity two on, so it can be boxed with any
type `D` structure (`TauCeti.TypeDAStructure.boxTypeD`). -/
theorem exists_forall_ge_identity_coeff_eq_zero (hd : IsUngradedDGAlgebra d)
    (hι : ∀ s, d (ι s) = 0) (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) :
    ∃ K, ∀ k, K ≤ k → (identity ι hd hι hιι hsum).coeff k = 0 :=
  ⟨2, fun _ hk => identity_coeff_eq_zero hd hι hιι hsum (by omega)⟩

/-- The entries of the block matrix (`TauCeti.TypeDAStructure.blockMatrix`) of the identity
bimodule: only a block of a single input `aₓ₊₁` carries a nonzero matrix, with entry
`ι s * aₓ₊₁ * ι t` from `s` to `t`. -/
theorem blockMatrix_identity_apply (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) {n : ℕ} (a : Fin n → A)
    (x x' : Fin (n + 1)) (s t : S) :
    (identity ι hd hι hιι hsum).blockMatrix a x x' s t =
      if h : (x' : ℕ) = x + 1 then ι s * a ⟨x, by omega⟩ * ι t else 0 := by
  rw [blockMatrix_apply]
  split_ifs with hle h h
  · rw [(identity ι hd hι hιι hsum).coeff_congr (show (x' : ℕ) - x = 1 by omega)
      (a := fun _ => a ⟨x, by omega⟩) fun l => congrArg a (Fin.ext (by
        have := l.isLt
        dsimp only
        omega)), identity_coeff_one_apply]
  · rw [identity_coeff_eq_zero hd hι hιι hsum (by omega), zero_apply, Matrix.zero_apply]
  · omega
  · rw [Matrix.zero_apply]

/-- The block matrix of the identity bimodule vanishes off the superdiagonal: its only operation
`δ¹₂` takes one input. -/
theorem blockMatrix_identity_apply_eq_zero (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) {n : ℕ} (a : Fin n → A)
    {x x' : Fin (n + 1)} (h : (x' : ℕ) ≠ x + 1) :
    (identity ι hd hι hιι hsum).blockMatrix a x x' = 0 :=
  Matrix.ext fun s t => by simp [blockMatrix_identity_apply, h]

/-- The entry of the block matrix of the identity bimodule from `x` to `x + 1` is `δ¹₂(aₓ₊₁)`. -/
theorem blockMatrix_identity_castSucc_succ (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) {n : ℕ} (a : Fin n → A) (x : Fin n) :
    (identity ι hd hι hιι hsum).blockMatrix a x.castSucc x.succ =
      (identity ι hd hι hιι hsum).coeff 1 fun _ => a x :=
  Matrix.ext fun s t => by simp [blockMatrix_identity_apply]

/-- **The coefficients of `[I] ⊠ N`.** If moreover the idempotents are orthogonal, the coefficient
of `[I] ⊠ N` from `(s, x)` to `(t, x')` is the coefficient of `N` from `x` to `x'` when `s` and `t`
are the idempotents of `x` and `x'`, and zero otherwise. So the coefficients restricted to the
generators `(idem x, x)` are those of `N`, and the other generators, the elementary tensors
`s ⊗ x` with `ι s * ι (idem x) = 0` that vanish over the idempotents, carry zero coefficients. -/
theorem boxCoeff_identity (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) (hιo : ∀ s t, s ≠ t → ι s * ι t = 0)
    [DecidableEq S] {X : Type*} [Fintype X] [DecidableEq X] (N : TypeDStructure d ι X)
    (p q : S × X) :
    (identity ι hd hι hιι hsum).boxCoeff N p q =
      if p.1 = N.idem p.2 ∧ q.1 = N.idem q.2 then N.coeff p.2 q.2 else 0 := by
  rw [boxCoeff_eq_add_of_coeff_eq_zero _ N (fun k hk => identity_coeff_eq_zero hd hι hιι hsum
    (by omega)) p.1 q.1 p.2 q.2]
  simp only [identity_coeff_eq_zero hd hι hιι hsum zero_ne_one, zero_apply, Matrix.zero_apply,
    ite_self, zero_add, identity_coeff_one_apply, Matrix.cons_val_zero]
  -- `ι s * δ * ι t` with `δ = ι (idem x) * δ * ι (idem x')`.
  by_cases h₁ : p.1 = N.idem p.2
  · by_cases h₂ : q.1 = N.idem q.2
    · rw [ite_eq_left ⟨h₁, h₂⟩, h₁, h₂, N.idem_mul_coeff, N.coeff_mul_idem]
    · -- `δ = δ * ι (idem x')` and `ι (idem x') * ι t = 0`.
      rw [ite_eq_right fun h => h₂ h.2, ← N.coeff_mul_idem]
      simp only [mul_assoc, hιo _ _ (Ne.symm h₂), mul_zero]
  · -- `δ = ι (idem x) * δ` and `ι s * ι (idem x) = 0`.
    rw [ite_eq_right fun h => h₁ h.1, ← N.idem_mul_coeff]
    simp only [← mul_assoc, hιo _ _ h₁, zero_mul]

/-- The identity bimodule is compatible with right idempotents, the generator `s` lying on the
right in the summand of `ι s`: its only operation `δ¹₂(s, a) = ∑ t, ι s * a * ι t ⊗ t` sees `a`
through `a * ι t` in its coefficient to `t`. -/
theorem isRightIdemCompatible_identity (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) :
    (identity ι hd hι hιι hsum).IsRightIdemCompatible ι id where
  coeff_zero_eq_zero a s t _ := by
    rw [identity_coeff_eq_zero hd hι hιι hsum zero_ne_one, zero_apply, Matrix.zero_apply]
  coeff_update_last_mul n a s t := by
    match n with
    | 0 => simp [identity_coeff_one_apply, mul_assoc, hιι]
    | n + 1 =>
      simp [identity_coeff_eq_zero hd hι hιι hsum (show n + 1 + 1 ≠ 1 by omega)]

/-- The identity bimodule is balanced over the idempotents, the generator `s` lying on the right
in the summand of `ι s`: its only operation `δ¹₂(s, a) = ∑ t, ι s * a * ι t ⊗ t` sees `a` through
`ι s * a`, and it has no operations with two or more inputs between which an idempotent could
pass. -/
theorem isIdemBalanced_identity (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) :
    (identity ι hd hι hιι hsum).IsIdemBalanced ι id where
  coeff_update_zero_idem_mul n a s t := by
    match n with
    | 0 => simp [identity_coeff_one_apply, ← mul_assoc, hιι]
    | n + 1 =>
      simp [identity_coeff_eq_zero hd hι hιι hsum (show n + 1 + 1 ≠ 1 by omega)]
  coeff_update_mul_idem n _ i _ := by
    rw [identity_coeff_eq_zero hd hι hιι hsum (show n + 1 ≠ 1 by have := i.pos; omega),
      zero_apply, zero_apply]

variable [DecidableEq S] {X : Type*} [Fintype X] [DecidableEq X]

/-- **The identity bimodule is strictly unital** for orthogonal idempotents: its operation
`δ¹₂(s, ι u) = ∑ t, ι s * ι u * ι t ⊗ t` is `ι s ⊗ s` when `u = s` and `0` otherwise, and it has no
operations with more inputs. -/
theorem isStrictlyUnital_identity (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) (hιo : ∀ s t, s ≠ t → ι s * ι t = 0) :
    (identity ι hd hι hιι hsum).IsStrictlyUnital ι id where
  coeff_one_apply u s t := by
    rw [identity_coeff_one_apply, identity_idem, id]
    by_cases hsu : s = u
    · subst hsu
      by_cases hst : s = t
      · subst hst
        rw [hιι, hιι, ite_eq_left ⟨rfl, rfl⟩]
      · rw [hιι, hιo _ _ hst, ite_eq_right fun h => hst h.1]
    · rw [hιo _ _ hsu, zero_mul, ite_eq_right fun h => hsu h.2]
  coeff_eq_zero {n} hn a _ _ _ := by
    rw [identity_coeff_eq_zero hd hι hιι hsum (show n ≠ 1 by omega), zero_apply]

/-- **`[I] ⊠ N` is `N` over the idempotents.** If the idempotents are moreover orthogonal, the
generators of the box tensor product over the idempotents of the identity bimodule with `N` are
the pairs `(idem x, x)`, identified with the generators `x` of `N` by `p ↦ p.1.2`, and this
identification carries the coefficients of `[I] ⊠_I N` to those of `N`. It also carries the
idempotents (`TauCeti.TypeDAStructure.boxTensorTypeD_identity_idem`), so it is an isomorphism of
type `D` structures. -/
theorem boxTensorTypeD_identity_coeff (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) (hιo : ∀ s t, s ≠ t → ι s * ι t = 0)
    (N : TypeDStructure d ι X) (p q : {p : S × X // p.1 = N.idem p.2}) :
    ((identity ι hd hι hιι hsum).boxTensorTypeD N (isRightIdemCompatible_identity hd hι hιι hsum)
        hιo hd (Or.inr (exists_forall_ge_identity_coeff_eq_zero hd hι hιι hsum))).coeff
        p q =
      N.coeff p.val.2 q.val.2 := by
  rw [boxTensorTypeD_coeff, boxCoeff_identity hd hι hιι hsum hιo,
    ite_eq_left ⟨p.property, q.property⟩]

/-- The idempotent of a generator `(idem x, x)` of `[I] ⊠_I N` is the idempotent of `x`. -/
theorem boxTensorTypeD_identity_idem (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) (hιo : ∀ s t, s ≠ t → ι s * ι t = 0)
    (N : TypeDStructure d ι X) (p : {p : S × X // p.1 = N.idem p.2}) :
    ((identity ι hd hι hιι hsum).boxTensorTypeD N (isRightIdemCompatible_identity hd hι hιι hsum)
        hιo hd (Or.inr (exists_forall_ge_identity_coeff_eq_zero hd hι hιι hsum))).idem
        p =
      N.idem p.val.2 := by
  rw [boxTensorTypeD_idem, identity_idem, p.property]

end TauCeti.TypeDAStructure
