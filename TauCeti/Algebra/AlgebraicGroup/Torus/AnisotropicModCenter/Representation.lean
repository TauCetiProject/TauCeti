/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.AnisotropicModCenter.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Coordinate

/-!
# Representations and anisotropy modulo the center

Let `T → G` be a homomorphism of affine groups over a commutative ring `R`, and let `V` be a
faithful representation of `G`. Suppose that `V` is not the direct sum of two nonzero submodules
which are stable under all endomorphisms of the `T`-representation `V`. This file proves that
`T → G` is anisotropic modulo the center. This is the case of cocharacters of
`BialgHom.isCentralPoint_comp_of_forall_isCompl`, which says that the composite `D(X) → T → G` is
central for every homomorphism from a diagonalizable group to `T`.

In particular this applies to `T → GL(V)`. For example, let `K` be a finite extension of a field `k`
and let `T = Res_{K/k} 𝔾ₘ` act on `V = K`. The multiplications by elements of `K` are endomorphisms,
and `0` and `K` are the only subspaces which are stable under them.

## Main results

* `BialgHom.isAnisotropicModCenter_of_forall_isCompl`: the criterion for a faithful representation
  of `G`.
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
If `V` is not the direct sum of two nonzero submodules which are stable under all endomorphisms of
the `T`-representation `V`, then `T → G` is anisotropic modulo the center. -/
theorem BialgHom.isAnisotropicModCenter_of_forall_isCompl {H' : Type u} {H : Type v} [CommRing H']
    [HopfAlgebra R H'] [Semiring H] [Bialgebra R H] [Comodule R H' V]
    (hV : Comodule.IsFaithful (k := R) (H := H') (V := V)) (φ : H' →ₐc[R] H)
    (h : letI : Comodule R H V := Comodule.Corestrict φ.toCoalgHom
      ∀ W W' : Submodule R V, IsCompl W W' →
        (∀ f : Comodule.Hom R H V V, W ≤ W.comap f.toLinearMap) →
        (∀ f : Comodule.Hom R H V V, W' ≤ W'.comap f.toLinearMap) → W = ⊥ ∨ W = ⊤) :
    φ.IsAnisotropicModCenter := by
  -- A cocharacter is a homomorphism from the diagonalizable group with character group `ℤ`.
  refine isAnisotropicModCenter_iff.2 fun l ↦ ?_
  have hl := isCentralPoint_comp_of_forall_isCompl hV φ h
    ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)
  rwa [comp_assoc, isCentralPoint_bialgEquiv_comp_iff] at hl

/-- **A criterion for `T → GL_n` to be anisotropic modulo the center.** Let `V` be a representation
of `T` with basis `b`. If `V` is not the direct sum of two nonzero submodules which are stable under
all endomorphisms of the representation, then the homomorphism `T → GL_n` attached to `b` is
anisotropic modulo the center. -/
theorem TauCeti.Comodule.isAnisotropicModCenter_coordinateBialgHom {H : Type v} [CommRing H]
    [HopfAlgebra R H] [Comodule R H V] {n : ℕ} (b : Module.Basis (Fin n) R V)
    (h : ∀ W W' : Submodule R V, IsCompl W W' →
      (∀ f : Comodule.Hom R H V V, W ≤ W.comap f.toLinearMap) →
      (∀ f : Comodule.Hom R H V V, W' ≤ W'.comap f.toLinearMap) → W = ⊥ ∨ W = ⊤) :
    (coordinateBialgHom (H := H) b).IsAnisotropicModCenter := by
  -- `GL_n` acts on `V` through `b`, and the representation of `T` is the restriction
  let _ : Comodule R (GeneralLinear.coordinateHopfAlgebra R n) V :=
    b.comoduleOfCoordinateBialgHom (.id R _)
  have hid := b.coordinateBialgHom_comoduleOfCoordinateBialgHom (.id R _)
  have hres : Comodule.Corestrict (coordinateBialgHom (H := H) b).toCoalgHom = ‹Comodule R H V› :=
    b.comoduleEquivCoordinateBialgHom.injective <| by
      simp only [Module.Basis.comoduleEquivCoordinateBialgHom_apply]
      rw [coordinateBialgHom_corestrict, hid, BialgHom.comp_id]
  refine BialgHom.isAnisotropicModCenter_of_forall_isCompl
    ((coordinateBialgHom_surjective_iff_isFaithful b).1 ?_) _ (by rw [hres]; exact h)
  exact hid ▸ Function.surjective_id
