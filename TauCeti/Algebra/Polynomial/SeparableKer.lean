/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Radicality and root-determined vanishing for kernels of polynomial homomorphisms

Let `K` be a field, `A` a (not necessarily commutative) semiring, and `φ : K[X] →+* A` a ring
homomorphism. Since `K[X]` is a PID, if `RingHom.ker φ` contains a squarefree polynomial `S`,
then its principal generator `G` is squarefree, making `RingHom.ker φ` radical
(`φ (P ^ n) = 0 → φ P = 0`). When `S` is separable and splits over `K` (e.g. when `K` is
algebraically closed), `G` splits into distinct linear factors, so `φ Q = 0` implies `φ P = 0`
for every `P` vanishing on all roots of `Q` in `K`. Taking `S = X ^ n - 1` with `(n : K) ≠ 0`
gives the finite-order specialization (`φ X ^ n = 1`), with `Polynomial.aeval` corollaries for
`K`-algebras.

## Main results

* `RingHom.map_X_pow_sub_one_eq_zero`
* `RingHom.squarefree_generator_ker`
* `RingHom.separable_generator_ker`
* `RingHom.isRadical_ker_of_map_squarefree_eq_zero`
* `RingHom.map_eq_zero_of_map_pow_eq_zero_of_squarefree`
* `RingHom.map_eq_zero_of_isRoot_of_splits_of_separable`
* `RingHom.map_eq_zero_of_isRoot_of_separable`
* `RingHom.isRadical_ker_of_map_X_pow_eq_one`
* `RingHom.map_eq_zero_of_isRoot_of_map_X_pow_eq_one`
* `TauCeti.Polynomial.aeval_eq_zero_of_aeval_pow_eq_zero_of_squarefree`
* `TauCeti.Polynomial.aeval_eq_zero_of_isRoot_of_splits_of_separable`
* `TauCeti.Polynomial.aeval_eq_zero_of_isRoot_of_separable`
* `TauCeti.Polynomial.aeval_eq_zero_of_isRoot_of_pow_eq_one`

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/PadicHodge/Crystalline/Regularity.lean`
(`New.Period.map_eq_zero_of_roots`).
-/

public section

open Polynomial

namespace RingHom

/-- If `φ : R[X] →+* A` satisfies `φ X ^ n = 1`, then `φ (X ^ n - 1) = 0`, even when `A` is
only a semiring. -/
theorem map_X_pow_sub_one_eq_zero {R A : Type*} [Ring R] [Semiring A] (φ : R[X] →+* A)
    {n : ℕ} (hX : φ X ^ n = 1) : φ (X ^ n - 1) = 0 := by
  calc φ (X ^ n - 1)
      = φ (X ^ n + (-1)) := by rw [sub_eq_add_neg]
    _ = φ X ^ n + φ (-1) := by rw [map_add, map_pow]
    _ = φ 1 + φ (-1) := by rw [hX, map_one]
    _ = φ (1 + (-1)) := (map_add φ 1 (-1)).symm
    _ = 0 := by simp

section Field

variable {K A : Type*} [Field K] [Semiring A] (φ : K[X] →+* A)

/-- If a ring homomorphism `φ : K[X] →+* A` vanishes on a squarefree polynomial `S`, then the
principal generator of `RingHom.ker φ` is squarefree. -/
theorem squarefree_generator_ker {S : K[X]} (hS : Squarefree S) (hφS : φ S = 0) :
    Squarefree (Submodule.IsPrincipal.generator (RingHom.ker φ)) :=
  hS.squarefree_of_dvd ((Submodule.IsPrincipal.mem_iff_generator_dvd (RingHom.ker φ)).mp hφS)

/-- If a ring homomorphism `φ : K[X] →+* A` vanishes on a separable polynomial `S`, then the
principal generator of `RingHom.ker φ` is separable. -/
theorem separable_generator_ker {S : K[X]} (hS : S.Separable) (hφS : φ S = 0) :
    (Submodule.IsPrincipal.generator (RingHom.ker φ)).Separable :=
  hS.of_dvd ((Submodule.IsPrincipal.mem_iff_generator_dvd (RingHom.ker φ)).mp hφS)

/-- If a ring homomorphism `φ : K[X] →+* A` vanishes on a squarefree polynomial `S`, then
`RingHom.ker φ` is a radical ideal. -/
theorem isRadical_ker_of_map_squarefree_eq_zero {S : K[X]} (hS : Squarefree S) (hφS : φ S = 0) :
    (RingHom.ker φ).IsRadical := by
  intro P ⟨n, hn⟩
  rw [Submodule.IsPrincipal.mem_iff_generator_dvd] at hn ⊢
  exact (φ.squarefree_generator_ker hS hφS).isRadical n P hn

/-- If `φ : K[X] →+* A` vanishes on a squarefree polynomial `S`, then `φ (P ^ n) = 0` implies
`φ P = 0`. -/
theorem map_eq_zero_of_map_pow_eq_zero_of_squarefree {S P : K[X]} {n : ℕ}
    (hS : Squarefree S) (hφS : φ S = 0) (hP : φ (P ^ n) = 0) :
    φ P = 0 :=
  φ.isRadical_ker_of_map_squarefree_eq_zero hS hφS ⟨n, hP⟩

/-- If `φ : K[X] →+* A` vanishes on a separable polynomial `S` that splits over `K`, and
`φ Q = 0`, then `φ P = 0` for every polynomial `P` vanishing at all roots of `Q` in `K`. -/
theorem map_eq_zero_of_isRoot_of_splits_of_separable {S P Q : K[X]}
    (hS : S.Separable) (hsplit : S.Splits) (hφS : φ S = 0) (hQ : φ Q = 0)
    (hroots : ∀ x : K, Q.IsRoot x → P.IsRoot x) :
    φ P = 0 := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · exact map_zero φ
  let G : K[X] := Submodule.IsPrincipal.generator (RingHom.ker φ)
  have hGS : G ∣ S := (Submodule.IsPrincipal.mem_iff_generator_dvd (RingHom.ker φ)).mp hφS
  have hGQ : G ∣ Q := (Submodule.IsPrincipal.mem_iff_generator_dvd (RingHom.ker φ)).mp hQ
  have hG_sep : G.Separable := hS.of_dvd hGS
  have hG_split : G.Splits := hsplit.of_dvd hS.ne_zero hGS
  have hG_le : G.roots ≤ P.roots := by
    rw [Multiset.le_iff_subset (nodup_roots hG_sep)]
    intro x hx
    exact (mem_roots hP).mpr (hroots x ((isRoot_of_mem_roots hx).dvd hGQ))
  have hGP : G ∣ P := hG_split.dvd_of_roots_le_roots hG_sep.ne_zero hG_le
  exact (Submodule.IsPrincipal.mem_iff_generator_dvd (RingHom.ker φ)).mpr hGP

/-- Over an algebraically closed field `K`, if `φ : K[X] →+* A` vanishes on a separable
polynomial `S` and on `Q`, then `φ P = 0` for every `P` vanishing at all roots of `Q`. -/
theorem map_eq_zero_of_isRoot_of_separable [IsAlgClosed K] {S P Q : K[X]}
    (hS : S.Separable) (hφS : φ S = 0) (hQ : φ Q = 0)
    (hroots : ∀ x : K, Q.IsRoot x → P.IsRoot x) :
    φ P = 0 :=
  φ.map_eq_zero_of_isRoot_of_splits_of_separable hS (IsAlgClosed.splits S) hφS hQ hroots

/-- If `φ : K[X] →+* A` satisfies `φ X ^ n = 1` with `(n : K) ≠ 0`, then `RingHom.ker φ` is
a radical ideal. -/
theorem isRadical_ker_of_map_X_pow_eq_one {n : ℕ} (hn : (n : K) ≠ 0) (hX : φ X ^ n = 1) :
    (RingHom.ker φ).IsRadical :=
  φ.isRadical_ker_of_map_squarefree_eq_zero (X_pow_sub_one_separable_iff.mpr hn).squarefree
    (φ.map_X_pow_sub_one_eq_zero hX)

/-- Over an algebraically closed field `K`, if `φ : K[X] →+* A` satisfies `φ X ^ n = 1` with
`(n : K) ≠ 0` and `φ Q = 0`, then `φ P = 0` for every `P` vanishing at all roots of `Q`. -/
theorem map_eq_zero_of_isRoot_of_map_X_pow_eq_one [IsAlgClosed K] {n : ℕ} (hn : (n : K) ≠ 0)
    (hX : φ X ^ n = 1) {P Q : K[X]} (hQ : φ Q = 0)
    (hroots : ∀ x : K, Q.IsRoot x → P.IsRoot x) :
    φ P = 0 :=
  φ.map_eq_zero_of_isRoot_of_separable (X_pow_sub_one_separable_iff.mpr hn)
    (φ.map_X_pow_sub_one_eq_zero hX) hQ hroots

end Field

end RingHom

namespace TauCeti.Polynomial

section Aeval

variable {K A : Type*} [Field K] [Semiring A] [Algebra K A]

/-- If `a : A` is annihilated by a squarefree polynomial `S : K[X]`, then `aeval a (P ^ n) = 0`
implies `aeval a P = 0`. -/
theorem aeval_eq_zero_of_aeval_pow_eq_zero_of_squarefree {a : A} {S P : K[X]} {n : ℕ}
    (hS : Squarefree S) (haS : aeval a S = 0) (haP : aeval a (P ^ n) = 0) :
    aeval a P = 0 :=
  (aeval a).toRingHom.map_eq_zero_of_map_pow_eq_zero_of_squarefree hS haS haP

/-- If `a : A` is annihilated by a separable polynomial `S : K[X]` that splits over `K` and by
`Q : K[X]`, then `aeval a P = 0` for every `P` vanishing at all roots of `Q` in `K`. -/
theorem aeval_eq_zero_of_isRoot_of_splits_of_separable {a : A} {S P Q : K[X]}
    (hS : S.Separable) (hsplit : S.Splits) (haS : aeval a S = 0) (haQ : aeval a Q = 0)
    (hroots : ∀ x : K, Q.IsRoot x → P.IsRoot x) :
    aeval a P = 0 :=
  (aeval a).toRingHom.map_eq_zero_of_isRoot_of_splits_of_separable hS hsplit haS haQ hroots

/-- Over an algebraically closed field `K`, if `a : A` is annihilated by a separable polynomial
`S : K[X]` and by `Q : K[X]`, then `aeval a P = 0` for every `P` vanishing at all roots of `Q`. -/
theorem aeval_eq_zero_of_isRoot_of_separable [IsAlgClosed K] {a : A} {S P Q : K[X]}
    (hS : S.Separable) (haS : aeval a S = 0) (haQ : aeval a Q = 0)
    (hroots : ∀ x : K, Q.IsRoot x → P.IsRoot x) :
    aeval a P = 0 :=
  (aeval a).toRingHom.map_eq_zero_of_isRoot_of_separable hS haS haQ hroots

/-- Over an algebraically closed field `K`, if `a : A` satisfies `a ^ n = 1` with `(n : K) ≠ 0`
and `aeval a Q = 0`, then `aeval a P = 0` for every `P` vanishing at all roots of `Q`. -/
theorem aeval_eq_zero_of_isRoot_of_pow_eq_one [IsAlgClosed K] {a : A} {n : ℕ} (hn : (n : K) ≠ 0)
    (ha : a ^ n = 1) {P Q : K[X]} (haQ : aeval a Q = 0)
    (hroots : ∀ x : K, Q.IsRoot x → P.IsRoot x) :
    aeval a P = 0 :=
  (aeval a).toRingHom.map_eq_zero_of_isRoot_of_map_X_pow_eq_one hn (by simpa using ha) haQ hroots

end Aeval

end TauCeti.Polynomial
