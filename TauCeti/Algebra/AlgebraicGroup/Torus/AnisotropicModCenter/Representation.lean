/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.AnisotropicModCenter.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.End
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Indecomposable
import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Coordinate

/-!
# Representations and anisotropy modulo the center

Let `T → G` be a homomorphism of affine groups over a commutative ring `R`, and let `V` be a
faithful representation of `G`. Suppose that the restriction of `V` to `T` is indecomposable as a
module over its endomorphism ring (`TauCeti.IsIndecomposableModule`), that is, nonzero and not the
direct sum of two nonzero submodules which are stable under all endomorphisms of the representation.
This file proves that `T → G` is anisotropic modulo the center. This is the case of cocharacters of
`TauCeti.Comodule.IsFaithful.isCentralPoint_comp_of_isIndecomposableModule`, which says that the
composite `D(X) → T → G` is central for every homomorphism from a diagonalizable group to `T`.

In particular this applies to `T → GL(V)`. For example, let `K` be a finite extension of a field `k`
and let `T = Res_{K/k} 𝔾ₘ` act on `V = K`. The multiplications by elements of `K` are endomorphisms,
and `0` and `K` are the only subspaces which are stable under them.

## Main results

* `BialgHom.isAnisotropicModCenter_of_isIndecomposableModule`: the criterion for a faithful
  representation of `G`.
* `TauCeti.Comodule.isAnisotropicModCenter_coordinateBialgHom`: the criterion for `T → GL_n`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 4 and 12.
-/

public section

open TauCeti WithConv
open scoped TensorProduct

universe u v

variable {R : Type u} [CommRing R] {V : Type u} [AddCommMonoid V] [Module R V]

/-- **A criterion for anisotropy modulo the center.** Let `V` be a faithful representation of `G`.
If the restriction of `V` to `T` is indecomposable as a module over its endomorphism ring, then
`T → G` is anisotropic modulo the center. -/
theorem BialgHom.isAnisotropicModCenter_of_isIndecomposableModule {H' : Type u} {H : Type v}
    [CommRing H'] [HopfAlgebra R H'] [Semiring H] [Bialgebra R H] [Comodule R H' V]
    (hV : Comodule.IsFaithful (k := R) (H := H') (V := V)) (φ : H' →ₐc[R] H)
    (h : letI : Comodule R H V := Comodule.Corestrict φ.toCoalgHom
      IsIndecomposableModule (Comodule.Hom R H V V) V) :
    φ.IsAnisotropicModCenter := by
  -- A cocharacter is a homomorphism from the diagonalizable group with character group `ℤ`.
  refine isAnisotropicModCenter_iff.2 fun l ↦ ?_
  have hl := hV.isCentralPoint_comp_of_isIndecomposableModule φ h
    ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)
  rwa [comp_assoc, HopfAlgebra.isCentralPoint_bialgEquiv_comp_iff] at hl

/-- **A criterion for `T → GL_n` to be anisotropic modulo the center.** Let `V` be a representation
of `T` with basis `b`. If `V` is indecomposable as a module over its endomorphism ring, then the
homomorphism `T → GL_n` attached to `b` is anisotropic modulo the center. -/
theorem TauCeti.Comodule.isAnisotropicModCenter_coordinateBialgHom {H : Type v} [CommRing H]
    [HopfAlgebra R H] [Comodule R H V] {n : ℕ} (b : Module.Basis (Fin n) R V)
    (h : IsIndecomposableModule (Hom R H V V) V) :
    (coordinateBialgHom (H := H) b).IsAnisotropicModCenter := by
  -- `GL_n` acts on `V` through `b`, and the representation of `T` is the restriction
  let _ : Comodule R (GeneralLinear.coordinateHopfAlgebra R n) V :=
    b.comoduleOfCoordinateBialgHom (.id R _)
  have hid := b.coordinateBialgHom_comoduleOfCoordinateBialgHom (.id R _)
  have hres : Comodule.Corestrict (coordinateBialgHom (H := H) b).toCoalgHom = ‹Comodule R H V› :=
    b.comoduleEquivCoordinateBialgHom.injective <| by
      simp only [Module.Basis.comoduleEquivCoordinateBialgHom_apply]
      rw [coordinateBialgHom_corestrict, hid, BialgHom.comp_id]
  refine BialgHom.isAnisotropicModCenter_of_isIndecomposableModule
    ((coordinateBialgHom_surjective_iff_isFaithful b).1 ?_) _ (by rw [hres]; exact h)
  exact hid ▸ Function.surjective_id
