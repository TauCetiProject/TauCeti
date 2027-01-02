/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Basis.Basic
public import TauCeti.Algebra.Lie.BaseChange.Subalgebra
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# Transport and extension of scalars of a Lie algebra basis

A `LieAlgebra.Basis ι H` consists of a Cartan matrix and of generators `h`, `e`, `f` of a Lie
algebra `L`, where the `h i` span the Cartan subalgebra `H`. This file transports such a basis along
an isomorphism `L ≃ L'` of Lie algebras and along a flat extension of scalars. Both constructions
keep the Cartan matrix.

`LieAlgebra.Basis.reindex`, which renumbers the nodes of a basis, is in
`TauCeti.Algebra.Lie.Basis.Reindex`.

## Main definitions

* `LieAlgebra.Basis.map`: the image of a basis under an isomorphism of Lie algebras.
* `LieAlgebra.Basis.baseChange`: the extension of scalars of a basis.
-/

public section

open scoped TensorProduct

namespace LieAlgebra.Basis

variable {ι R L : Type*} [Finite ι] [CommRing R] [LieRing L] [LieAlgebra R L]
  {H : LieSubalgebra R L} (b : Basis ι H)

section Map

variable {L' : Type*} [LieRing L'] [LieAlgebra R L'] (g : L ≃ₗ⁅R⁆ L')

/-- **The image of a Lie algebra basis under an isomorphism of Lie algebras.** It has the same
Cartan matrix, and its Cartan subalgebra is the image of that of the given basis. -/
def map : Basis ι (H.map g.toLieHom) where
  A := b.A
  h := g ∘ b.h
  e := g ∘ b.e
  f := g ∘ b.f
  cartan_eq_lieSpan := by
    conv_lhs => rw [b.cartan_eq_lieSpan]
    rw [LieSubalgebra.map_lieSpan, Set.range_comp, LieEquiv.coe_toLieHom]
  span_ef := by
    have h := congrArg (LieSubalgebra.map g.toLieHom) b.span_ef
    rwa [LieSubalgebra.map_lieSpan, Set.image_union, ← LieHom.range_eq_map,
      (LieHom.range_eq_top _).2 g.surjective, LieEquiv.coe_toLieHom, ← Set.range_comp,
      ← Set.range_comp] at h
  linInd := b.linInd.map' g.toLinearMap (LinearMap.ker_eq_bot.2 g.injective)
  nondegen := b.nondegen
  sl2 i := (b.sl2 i).mapLieEquiv g
  lie_h_h i j := by simp [← LieEquiv.map_lie, b.lie_h_h]
  lie_h_e i j := by simp [← LieEquiv.map_lie, b.lie_h_e]
  lie_h_f i j := by simp [← LieEquiv.map_lie, b.lie_h_f]
  lie_e_f_ne i j hij := by simp [← LieEquiv.map_lie, b.lie_e_f_ne i j hij]

/-- An isomorphism of Lie algebras does not change the Cartan matrix of a basis. -/
@[simp]
theorem map_A : (b.map g).A = b.A := (rfl)

/-- The Cartan generators of the image of a basis are the images of its Cartan generators. -/
@[simp]
theorem map_h : (b.map g).h = g ∘ b.h := (rfl)

/-- The raising generators of the image of a basis are the images of its raising generators. -/
@[simp]
theorem map_e : (b.map g).e = g ∘ b.e := (rfl)

/-- The lowering generators of the image of a basis are the images of its lowering generators. -/
@[simp]
theorem map_f : (b.map g).f = g ∘ b.f := (rfl)

end Map

section BaseChange

variable (S : Type*) [CommRing S] [Nontrivial S] [Algebra R S] [Module.Flat R S]

/-- **The extension of scalars of a Lie algebra basis** to a flat algebra `S`, with the generators
`1 ⊗ h i`, `1 ⊗ e i` and `1 ⊗ f i`. It has the same Cartan matrix. Flatness keeps the Cartan
generators linearly independent. -/
def baseChange : Basis ι (H.baseChange S) where
  A := b.A
  h i := 1 ⊗ₜ b.h i
  e i := 1 ⊗ₜ b.e i
  f i := 1 ⊗ₜ b.f i
  cartan_eq_lieSpan := by
    conv_lhs => rw [b.cartan_eq_lieSpan]
    rw [LieSubalgebra.baseChange_lieSpan, ← Set.range_comp]
    simp only [Function.comp_def, TensorProduct.mk_apply]
  span_ef := by
    have h := congrArg (LieSubalgebra.baseChange S) b.span_ef
    rwa [LieSubalgebra.baseChange_lieSpan, Set.image_union, ← Set.range_comp, ← Set.range_comp,
      LieSubalgebra.baseChange_top] at h
  linInd := Module.Flat.linearIndependent_one_tmul b.linInd
  nondegen := b.nondegen
  sl2 i :=
    { h_ne_zero := (Module.Flat.linearIndependent_one_tmul (S := S) b.linInd).ne_zero i
      lie_e_f := by simp [(b.sl2 i).lie_e_f]
      lie_h_e_nsmul := by simp [(b.sl2 i).lie_h_e_nsmul]
      lie_h_f_nsmul := by simp [(b.sl2 i).lie_h_f_nsmul, TensorProduct.tmul_neg] }
  lie_h_h i j := by simp [b.lie_h_h]
  lie_h_e i j := by simp [b.lie_h_e]
  lie_h_f i j := by simp [b.lie_h_f, TensorProduct.tmul_neg]
  lie_e_f_ne i j hij := by simp [b.lie_e_f_ne i j hij]

/-- Extension of scalars does not change the Cartan matrix of a basis. -/
@[simp]
theorem baseChange_A : (b.baseChange S).A = b.A := (rfl)

/-- The Cartan generators of the extension of scalars of a basis. -/
@[simp]
theorem baseChange_h (i : ι) : (b.baseChange S).h i = 1 ⊗ₜ b.h i := (rfl)

/-- The raising generators of the extension of scalars of a basis. -/
@[simp]
theorem baseChange_e (i : ι) : (b.baseChange S).e i = 1 ⊗ₜ b.e i := (rfl)

/-- The lowering generators of the extension of scalars of a basis. -/
@[simp]
theorem baseChange_f (i : ι) : (b.baseChange S).f i = 1 ⊗ₜ b.f i := (rfl)

end BaseChange

end LieAlgebra.Basis
