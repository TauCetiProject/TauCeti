/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.AnisotropicModCenter.Basic
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Coordinate
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.CentralPoint

/-!
# Representations and anisotropy modulo the center

Let `T → G` be a homomorphism of affine groups over a commutative ring `R`, and let `V` be a
faithful representation of `G`. Suppose that the only submodules of `V` which are stable under all
endomorphisms of the `T`-representation `V` are `0` and `V`. This file proves that `T → G` is
anisotropic modulo the center. Indeed, the weight spaces of a cocharacter of `T` are stable under
these endomorphisms, so the cocharacter has only one weight on `V`, and is therefore central in `G`.

In particular this applies to `T → GL(V)`. For example, let `K` be a finite extension of a field `k`
and let `T = Res_{K/k} 𝔾ₘ` act on `V = K`. The multiplications by elements of `K` are endomorphisms.

## Main results

* `BialgHom.isAnisotropicModCenter_of_forall_submodule`: the criterion for a faithful representation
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
If `0` and `V` are the only subspaces of `V` stable under all endomorphisms of the
`T`-representation `V`, then `T → G` is anisotropic modulo the center. -/
theorem BialgHom.isAnisotropicModCenter_of_forall_submodule {H' : Type u} {H : Type v} [CommRing H']
    [HopfAlgebra R H'] [CommRing H] [Bialgebra R H] [Comodule R H' V]
    (hV : Comodule.IsFaithful (k := R) (H := H') (V := V)) (φ : H' →ₐc[R] H)
    (h : letI : Comodule R H V := Comodule.Corestrict φ.toCoalgHom
      ∀ W : Submodule R V, (∀ f : Comodule.Hom R H V V, W ≤ W.comap f.toLinearMap) →
        W = ⊥ ∨ W = ⊤) : φ.IsAnisotropicModCenter := by
  refine isAnisotropicModCenter_iff.2 fun l ↦ ?_
  -- some weight space of `l` on `V` is everything
  obtain ⟨a, ha⟩ : ∃ a, (l.comp φ).cocharacterWeightSpace V a = ⊤ := by
    by_contra! hne
    let _ : Comodule R H V := Comodule.Corestrict φ.toCoalgHom
    have hbot (a : ℤ) : l.cocharacterWeightSpace V a = ⊥ :=
      (h _ fun f _ hv ↦ l.map_mem_cocharacterWeightSpace f hv).resolve_right <| by
        rw [l.cocharacterWeightSpace_corestrict]
        exact hne a
    have htop := l.iSup_cocharacterWeightSpace_eq_top V
    simp only [hbot, iSup_bot] at htop
    exact hne 0 (Submodule.eq_top_iff'.2 fun v ↦ by
      rw [(Submodule.mem_bot R).1 (htop.ge (Submodule.mem_top (x := v)))]
      exact zero_mem _)
  exact HopfAlgebra.isCentralPoint_of_endOfPoint_one_tmul_eq_tmul hV fun v ↦
    ((l.comp φ).mem_cocharacterWeightSpace_iff_endOfPoint).1 (ha ▸ Submodule.mem_top)

/-- **A criterion for `T → GL_n` to be anisotropic modulo the center.** Let `V` be a representation
of `T` with basis `b`. If `0` and `V` are the only subspaces of `V` stable under all endomorphisms
of the representation, then the homomorphism `T → GL_n` attached to `b` is anisotropic modulo the
center. -/
theorem TauCeti.Comodule.isAnisotropicModCenter_coordinateBialgHom {H : Type v} [CommRing H]
    [HopfAlgebra R H] [Comodule R H V] {n : ℕ} (b : Module.Basis (Fin n) R V)
    (h : ∀ W : Submodule R V, (∀ f : Comodule.Hom R H V V, W ≤ W.comap f.toLinearMap) →
      W = ⊥ ∨ W = ⊤) : (coordinateBialgHom (H := H) b).IsAnisotropicModCenter := by
  -- `GL_n` acts on `V` through `b`, and the representation of `T` is the restriction
  let _ : Comodule R (GeneralLinear.coordinateHopfAlgebra R n) V :=
    b.comoduleOfCoordinateBialgHom (.id R _)
  have hid := b.coordinateBialgHom_comoduleOfCoordinateBialgHom (.id R _)
  have hres : Comodule.Corestrict (coordinateBialgHom (H := H) b).toCoalgHom = ‹Comodule R H V› :=
    b.comoduleEquivCoordinateBialgHom.injective <| by
      simp only [Module.Basis.comoduleEquivCoordinateBialgHom_apply]
      rw [coordinateBialgHom_corestrict, hid, BialgHom.comp_id]
  refine BialgHom.isAnisotropicModCenter_of_forall_submodule
    ((coordinateBialgHom_surjective_iff_isFaithful b).1 ?_) _ (by rw [hres]; exact h)
  exact hid ▸ Function.surjective_id
