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
faithful representation of `G`. Suppose that `V` is not the direct sum of two nonzero submodules
which are stable under all endomorphisms of the `T`-representation `V`. This file proves that
`T → G` is anisotropic modulo the center. Indeed, `V` is the direct sum of the weight spaces of a
cocharacter of `T`, and these are stable under all endomorphisms, so the cocharacter has only one
weight on `V`, and is therefore central in `G`.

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
    [HopfAlgebra R H'] [CommRing H] [Bialgebra R H] [Comodule R H' V]
    (hV : Comodule.IsFaithful (k := R) (H := H') (V := V)) (φ : H' →ₐc[R] H)
    (h : letI : Comodule R H V := Comodule.Corestrict φ.toCoalgHom
      ∀ W W' : Submodule R V, IsCompl W W' →
        (∀ f : Comodule.Hom R H V V, W ≤ W.comap f.toLinearMap) →
        (∀ f : Comodule.Hom R H V V, W' ≤ W'.comap f.toLinearMap) → W = ⊥ ∨ W = ⊤) :
    φ.IsAnisotropicModCenter := by
  refine isAnisotropicModCenter_iff.2 fun l ↦ ?_
  -- some weight space of `l` on `V` is everything
  obtain ⟨a, ha⟩ : ∃ a, (l.comp φ).cocharacterWeightSpace V a = ⊤ := by
    by_contra! hne
    let _ : Comodule R H V := Comodule.Corestrict φ.toCoalgHom
    have hstab (a : ℤ) (f : Comodule.Hom R H V V) :
        l.cocharacterWeightSpace V a ≤ (l.cocharacterWeightSpace V a).comap f.toLinearMap :=
      fun _ hv ↦ l.map_mem_cocharacterWeightSpace f hv
    have hcompl (a : ℤ) : IsCompl (l.cocharacterWeightSpace V a)
        (⨆ (b : ℤ) (_ : b ≠ a), l.cocharacterWeightSpace V b) :=
      ⟨(l.isInternal_cocharacterWeightSpace V).submodule_iSupIndep a, codisjoint_iff.2 <| by
        rw [← iSup_split_single, l.iSup_cocharacterWeightSpace_eq_top]⟩
    have hbot (a : ℤ) : l.cocharacterWeightSpace V a = ⊥ :=
      (h _ _ (hcompl a) (hstab a) fun f ↦ iSup₂_le fun b hb ↦ (hstab b f).trans <|
        Submodule.comap_mono (le_iSup₂_of_le b hb le_rfl)).resolve_right <| by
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
