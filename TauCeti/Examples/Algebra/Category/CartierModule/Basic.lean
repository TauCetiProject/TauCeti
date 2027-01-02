/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.WittVector.Identities
public import TauCeti.Algebra.Category.CartierModule.Basic
import TauCeti.Algebra.Category.CartierModule.Abelian
import TauCeti.Algebra.Category.CartierModule.Isogeny

/-!
# Checks for Cartier modules

These examples test the definition of `TauCeti.CartierModule`: an abelian group with additive
endomorphisms `F` and `V` such that `F V = p`.

* The zero group has a unique Cartier module structure, and it is a zero object.
* On `ℤ`, `F = p` and `V = 1` define a Cartier module. The pair `F = V = 1` does not if `p ≠ 1`.
* The Witt vectors of a commutative ring are a Cartier module.
* On `(ℤ/p)²`, the operators `F (x, y) = (x, 0)` and `V (x, y) = (0, x)` satisfy `F V = 0 = p`, but
  `V F ≠ p`. So requiring `V F = p` would exclude this Cartier module.
* On `ℤ` with `p = 2`, the identity is an additive map from the structure `(F, V) = (2, 1)` to the
  structure `(1, 2)`. It commutes with `F V`, but it is not a morphism of Cartier modules.
* On the kernel of a morphism, `F` and `V` are the restrictions of those of the source, and on the
  cokernel they are induced by those of the target.
* An additive inverse up to an integer `n` of a morphism of Cartier modules need not commute with
  `F` or with `V`. Its multiple by `n` does.
-/

public section

open CategoryTheory Limits TauCeti.CartierModule

namespace TauCeti.Examples.CartierModule

section Zero

-- The operators on the zero group are unique, and it is a zero object.
example {p : ℕ} (M : CartierModule p) [Subsingleton M] :
    M.F = 0 ∧ M.V = 0 ∧ IsZero M :=
  ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, isZero_iff_subsingleton.2 ‹_›⟩

end Zero

section Int

/-- The integers, with `F = a` and `V = b` for integers with `a * b = p`. -/
abbrev intCartier (p : ℕ) (a b : ℤ) (h : a * b = p) : CartierModule p where
  carrier := ℤ
  F := AddMonoidHom.mulLeft a
  V := AddMonoidHom.mulLeft b
  F_V x := by simp [← mul_assoc, h]

-- `F = p` and `V = 1` define a Cartier module.
example (p : ℕ) (x : ℤ) : (intCartier p p 1 (mul_one _)).F x = p * x := rfl

-- `F = V = 1` is a Cartier module on `ℤ` only for `p = 1`.
example (p : ℕ) (M : CartierModule p) (e : M ≃+ ℤ) (hF : ∀ x, M.F x = x) (hV : ∀ x, M.V x = x) :
    p = 1 := by
  have h := congrArg e (M.F_V (e.symm 1))
  rw [hV, hF, map_nsmul, e.apply_symm_apply, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h.symm

-- For `p = 2`, the identity of `ℤ` is not a morphism from `(F, V) = (2, 1)` to `(F, V) = (1, 2)`,
-- although it commutes with `F V`.
example : ¬ ∃ f : intCartier 2 2 1 rfl ⟶ intCartier 2 1 2 rfl, f.hom = AddMonoidHom.id ℤ := by
  rintro ⟨f, hf⟩
  have h := f.map_F (1 : ℤ)
  rw [hf] at h
  exact absurd h (by decide)

end Int

section WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

/-- The Witt vectors of a commutative ring, with their Frobenius and Verschiebung. -/
noncomputable abbrev wittCartier (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    CartierModule p where
  carrier := WittVector p R
  F := (WittVector.frobenius : WittVector p R →+* WittVector p R).toAddMonoidHom
  V := WittVector.verschiebung
  F_V x := (WittVector.frobenius_verschiebung x).trans (by rw [mul_comm, nsmul_eq_mul])

-- `V (F x) = V 1 * x`.
example (x : WittVector p R) :
    (wittCartier p R).V ((wittCartier p R).F x) = WittVector.verschiebung 1 * x := by
  simpa using WittVector.verschiebung_mul_frobenius 1 x

end WittVector

section ModP

/-- The group `(ℤ/p)²`, with `F (x, y) = (x, 0)` and `V (x, y) = (0, x)`. -/
abbrev squareCartier (p : ℕ) : CartierModule p where
  carrier := ZMod p × ZMod p
  F := (AddMonoidHom.fst _ _).prod 0
  V := (0 : ZMod p × ZMod p →+ ZMod p).prod (AddMonoidHom.fst _ _)
  F_V x := by ext <;> simp

-- `V (F (1, 0)) = (0, 1)`, while `p • (1, 0) = 0`.
example (p : ℕ) [Fact (1 < p)] :
    (squareCartier p).V ((squareCartier p).F (1, 0)) ≠ p • ((1, 0) : ZMod p × ZMod p) := by
  simp

end ModP

section Kernel

variable {p : ℕ} {M N : CartierModule p} (f : M ⟶ N)

-- The operators of a kernel are restrictions.
example (x : ↥(kernel f)) :
    (kernelAddEquiv f ((kernel f).F x) : M) = M.F (kernelAddEquiv f x) ∧
      (kernelAddEquiv f ((kernel f).V x) : M) = M.V (kernelAddEquiv f x) := by
  simp

-- The operators of a cokernel are induced by those of the target.
example (y : N) :
    cokernelAddEquiv f ((cokernel f).F ((cokernel.π f).hom y)) = (N.F y : N ⧸ f.hom.range) ∧
      cokernelAddEquiv f ((cokernel f).V ((cokernel.π f).hom y)) = (N.V y : N ⧸ f.hom.range) := by
  simp only [← Hom.map_F, ← Hom.map_V, cokernelAddEquiv_π, and_self]

end Kernel

section ApproxInverse

/-- The group `ℤ/2` with `F = 1` and `V = 0`. -/
abbrev unitF : CartierModule 2 where
  carrier := ZMod 2
  F := AddMonoidHom.id _
  V := 0
  F_V := by decide

/-- The group `ℤ/2` with `F = 0` and `V = 1`. -/
abbrev unitV : CartierModule 2 where
  carrier := ZMod 2
  F := 0
  V := AddMonoidHom.id _
  F_V := by decide

-- The identity `g` of `ℤ/2` is an inverse up to `2` of the zero morphism `unitF ⟶ unitV`. It
-- commutes neither with `F` nor with `V`.
example : (∀ x, AddMonoidHom.id (ZMod 2) ((0 : unitF ⟶ unitV).hom x) = 2 • x) ∧
    (∀ y, (0 : unitF ⟶ unitV).hom (AddMonoidHom.id (ZMod 2) y) = 2 • y) ∧
    AddMonoidHom.id (ZMod 2) (unitV.F 1) ≠ unitF.F (AddMonoidHom.id (ZMod 2) 1) ∧
    AddMonoidHom.id (ZMod 2) (unitV.V 1) ≠ unitF.V (AddMonoidHom.id (ZMod 2) 1) := by
  simp only [zero_hom]
  decide

-- So the zero morphism is an isogeny between these two Cartier modules.
example : Preadditive.isogenies (CartierModule 2) (0 : unitF ⟶ unitV) :=
  (isogenies_iff _).2 ⟨2, two_ne_zero, by simp only [zero_hom]; decide,
    fun y ↦ ⟨0, by simp only [zero_hom]; revert y; decide⟩⟩

end ApproxInverse

end TauCeti.Examples.CartierModule
