/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Map

import TauCeti.Algebra.Ring.Opposite

/-!
# Algebraic `K₀` of a ring and ring isomorphisms

Built on `TauCeti.KZero R` (`TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Defs`)
and `TauCeti.KZero.map` (`TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Map`), this file
provides ring-equivalence functoriality (`RingEquiv.kZeroEquiv`).

## References

* C. A. Weibel, *The K-book*, Chapter II, §2, Lemma 2.1, Examples 2.1.1–2.1.2, §2.8.
-/

public section

open CategoryTheory MulOpposite

universe u

namespace RingEquiv

open TauCeti

variable {R S T : Type u} [Ring R] [Ring S] [Ring T]

/-- A ring isomorphism `e : R ≃+* S` induces an isomorphism `KZero R ≃+ KZero S`. -/
noncomputable def kZeroEquiv (e : R ≃+* S) : KZero R ≃+ KZero S :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    (RingEquiv.op e)).symm.finiteProjectiveModulesSplitK0Equiv

/-- As an additive homomorphism, `e.kZeroEquiv` agrees with `TauCeti.KZero.map e.toRingHom`. -/
theorem toAddMonoidHom_kZeroEquiv (e : R ≃+* S) :
    (e.kZeroEquiv : KZero R →+ KZero S) = KZero.map e.toRingHom := by
  rw [KZero.map_eq_splitK0Map, ← RingEquiv.toRingHom_op,
    RingEquiv.splitK0Map_finiteProjectiveModulesExtendScalars_eq_restrictScalars]
  rfl

/-- Applying `e.kZeroEquiv` agrees with `TauCeti.KZero.map e.toRingHom`. -/
@[simp] theorem kZeroEquiv_apply (e : R ≃+* S) (x : KZero R) :
    e.kZeroEquiv x = KZero.map e.toRingHom x :=
  DFunLike.congr_fun (toAddMonoidHom_kZeroEquiv e) x

/-- The inverse of `e.kZeroEquiv` is `e.symm.kZeroEquiv`. -/
@[simp] theorem kZeroEquiv_symm (e : R ≃+* S) :
    e.kZeroEquiv.symm = e.symm.kZeroEquiv := by
  ext x
  apply e.kZeroEquiv.injective
  simp [kZeroEquiv_apply, KZero.map_map]

/-- Composition of ring isomorphisms induces composition of the corresponding `K₀` isomorphisms. -/
theorem kZeroEquiv_trans (e : R ≃+* S) (e' : S ≃+* T) :
    (e.trans e').kZeroEquiv = e.kZeroEquiv.trans e'.kZeroEquiv := by
  ext; simp [RingEquiv.toRingHom_trans]

/-- The identity ring isomorphism induces the identity isomorphism on `K₀`. -/
@[simp] theorem kZeroEquiv_refl (R : Type u) [Ring R] :
    (RingEquiv.refl R).kZeroEquiv = AddEquiv.refl (KZero R) := by ext; simp

end RingEquiv
