/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.DirectLimit
import TauCeti.Algebra.Bialgebra.GroupLike.DirectLimit

/-!
# Geometric characters of an inverse limit of affine groups

Let `(Aᵢ, fᵢⱼ)` be a directed system of commutative Hopf algebras over a field `k`, the coordinate
rings of an inverse system of affine groups `Gᵢ`. The affine group with coordinate ring `colim Aᵢ`
is the inverse limit `G` of the `Gᵢ`. Its group of geometric characters is the directed colimit of
the groups of geometric characters of the `Gᵢ`: `X^*(lim Gᵢ) = colim X^*(Gᵢ)`.

Consequently a compatible family of homomorphisms `X^*(Gᵢ) → M` extends uniquely to `X^*(G)`. With
`M = ℤ` this is how a compatible family of cocharacters of tori `Gᵢ` defines a cocharacter of the
protorus `G`.

## Main definitions

* `TauCeti.CommHopfAlgCat.additiveCharacterDirectLimitEquiv`: the comparison
  `colim X^*(Gᵢ) ≃ X^*(lim Gᵢ)`.
* `TauCeti.CommHopfAlgCat.additiveCharacterDirectLimitLift`: the linear map out of
  `X^*(lim Gᵢ)` attached to a compatible family of linear maps out of the `X^*(Gᵢ)`.
-/

public section

open CategoryTheory

namespace TauCeti.CommHopfAlgCat

universe u

variable {k : Type u} [Field k] {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {A : ι → Type u} [∀ i, CommRing (A i)] [∀ i, HopfAlgebra k (A i)]
  (f : ∀ i j, i ≤ j → A i →ₐc[k] A j) [DirectedSystem A (f · · ·)]

/-- Every geometric character of an inverse limit of affine groups comes from a finite level. -/
theorem exists_additiveCharacterMap_directLimitι_eq
    (x : additiveCharacterGroup (_root_.CommHopfAlgCat.of k (DirectLimit A f))) :
    ∃ i, ∃ y : additiveCharacterGroup (_root_.CommHopfAlgCat.of k (A i)),
      additiveCharacterMap (directLimitι f i) y = x := by
  obtain ⟨i, y, hy⟩ := DirectLimit.exists_mapGroupLike_tensorProductMap_of_eq (f := f) x.toMul
  refine ⟨i, .ofMul y, Additive.toMul.injective ?_⟩
  rw [toMul_additiveCharacterMap_eq_mapGroupLike, hom_directLimitι, toMul_ofMul, hy]

/-- Two geometric characters of a finite level that agree on the inverse limit agree at a higher
level. -/
theorem exists_additiveCharacterMap_eq_of_directLimitι_eq {i : ι}
    {x y : additiveCharacterGroup (_root_.CommHopfAlgCat.of k (A i))}
    (h : additiveCharacterMap (directLimitι f i) x = additiveCharacterMap (directLimitι f i) y) :
    ∃ j, ∃ hij : i ≤ j, additiveCharacterMap (_root_.CommHopfAlgCat.ofHom (f i j hij)) x =
      additiveCharacterMap (_root_.CommHopfAlgCat.ofHom (f i j hij)) y := by
  have h' := congr(($h).toMul)
  simp only [toMul_additiveCharacterMap_eq_mapGroupLike, hom_directLimitι] at h'
  obtain ⟨j, hij, hj⟩ :=
    DirectLimit.exists_mapGroupLike_tensorProductMap_eq_of_mapGroupLike_tensorProductMap_of_eq h'
  refine ⟨j, hij, Additive.toMul.injective ?_⟩
  simpa only [toMul_additiveCharacterMap_eq_mapGroupLike,
    _root_.CommHopfAlgCat.hom_ofHom] using hj

omit [IsDirectedOrder ι] [Nonempty ι] in
/-- The geometric character groups of an inverse system of affine groups form a directed system. -/
instance directedSystem_additiveCharacterGroup :
    DirectedSystem (fun i ↦ additiveCharacterGroup (_root_.CommHopfAlgCat.of k (A i)))
      fun i j h ↦ additiveCharacterMap (_root_.CommHopfAlgCat.ofHom (f i j h)) where
  map_self i x := by
    have : _root_.CommHopfAlgCat.ofHom (f i i le_rfl) = 𝟙 _ :=
      _root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun x ↦ DirectedSystem.map_self' (f · · ·) x)
    rw [this, additiveCharacterMap_id, LinearMap.id_apply]
  map_map _ _ _ hij hjk x := by
    rw [← LinearMap.comp_apply, ← additiveCharacterMap_comp]
    congr 2
    exact _root_.CommHopfAlgCat.hom_ext
      (BialgHom.ext fun x ↦ DirectedSystem.map_map' (f · · ·) hij hjk x)

/-- The map `colim X^*(Gᵢ) → X^*(lim Gᵢ)` underlying `additiveCharacterDirectLimitEquiv`. -/
private noncomputable def additiveCharacterDirectLimitHom :
    DirectLimit (fun i ↦ additiveCharacterGroup (_root_.CommHopfAlgCat.of k (A i)))
        (fun i j h ↦ additiveCharacterMap (_root_.CommHopfAlgCat.ofHom (f i j h))) →ₗ[ℤ]
      additiveCharacterGroup (_root_.CommHopfAlgCat.of k (DirectLimit A f)) :=
  DirectLimit.Module.lift _ _ _ _ (fun i ↦ additiveCharacterMap (directLimitι f i))
    fun i j h x ↦ by
      rw [← LinearMap.comp_apply, ← additiveCharacterMap_comp, ofHom_comp_directLimitι]

private theorem additiveCharacterDirectLimitHom_mk (i : ι)
    (x : additiveCharacterGroup (_root_.CommHopfAlgCat.of k (A i))) :
    additiveCharacterDirectLimitHom f ⟦⟨i, x⟩⟧ = additiveCharacterMap (directLimitι f i) x :=
  DirectLimit.Module.lift_of ..

/-- **The geometric characters of an inverse limit of affine groups** are the directed colimit of
the geometric characters of its terms. -/
noncomputable def additiveCharacterDirectLimitEquiv :
    DirectLimit (fun i ↦ additiveCharacterGroup (_root_.CommHopfAlgCat.of k (A i)))
        (fun i j h ↦ additiveCharacterMap (_root_.CommHopfAlgCat.ofHom (f i j h))) ≃ₗ[ℤ]
      additiveCharacterGroup (_root_.CommHopfAlgCat.of k (DirectLimit A f)) :=
  .ofBijective (additiveCharacterDirectLimitHom f)
    ⟨fun x y h ↦ by
      induction x, y using DirectLimit.induction₂ with | _ i x y
      rw [additiveCharacterDirectLimitHom_mk, additiveCharacterDirectLimitHom_mk] at h
      obtain ⟨j, hij, hj⟩ := exists_additiveCharacterMap_eq_of_directLimitι_eq f h
      exact Quotient.sound ⟨j, hij, hij, hj⟩,
    fun x ↦ by
      obtain ⟨i, y, rfl⟩ := exists_additiveCharacterMap_directLimitι_eq f x
      exact ⟨⟦⟨i, y⟩⟧, additiveCharacterDirectLimitHom_mk f i y⟩⟩

@[simp]
theorem additiveCharacterDirectLimitEquiv_mk (i : ι)
    (x : additiveCharacterGroup (_root_.CommHopfAlgCat.of k (A i))) :
    additiveCharacterDirectLimitEquiv f ⟦⟨i, x⟩⟧ = additiveCharacterMap (directLimitι f i) x :=
  (LinearEquiv.ofBijective_apply _ _).trans (additiveCharacterDirectLimitHom_mk f i x)

@[simp]
theorem additiveCharacterDirectLimitEquiv_symm_directLimitι (i : ι)
    (x : additiveCharacterGroup (_root_.CommHopfAlgCat.of k (A i))) :
    (additiveCharacterDirectLimitEquiv f).symm (additiveCharacterMap (directLimitι f i) x) =
      ⟦⟨i, x⟩⟧ := by
  rw [← additiveCharacterDirectLimitEquiv_mk, LinearEquiv.symm_apply_apply]

variable {M : Type*} [AddCommGroup M]

variable {f} in
/-- Linear maps out of the geometric character group of an inverse limit of affine groups agree
when they agree on the characters of every finite level. -/
theorem additiveCharacter_directLimit_hom_ext
    {φ ψ : additiveCharacterGroup (_root_.CommHopfAlgCat.of k (DirectLimit A f)) →ₗ[ℤ] M}
    (h : ∀ i, φ ∘ₗ additiveCharacterMap (directLimitι f i) =
      ψ ∘ₗ additiveCharacterMap (directLimitι f i)) : φ = ψ :=
  LinearMap.ext fun x ↦ by
    obtain ⟨i, y, rfl⟩ := exists_additiveCharacterMap_directLimitι_eq f x
    exact congr($(h i) y)

variable (g : ∀ i, additiveCharacterGroup (_root_.CommHopfAlgCat.of k (A i)) →ₗ[ℤ] M)
  (hg : ∀ i j h, g j ∘ₗ additiveCharacterMap (_root_.CommHopfAlgCat.ofHom (f i j h)) = g i)

/-- The linear map out of the geometric character group of an inverse limit of affine groups
attached to a compatible family of linear maps out of the character groups of its terms. -/
noncomputable def additiveCharacterDirectLimitLift :
    additiveCharacterGroup (_root_.CommHopfAlgCat.of k (DirectLimit A f)) →ₗ[ℤ] M :=
  DirectLimit.Module.lift _ _ _ _ g (fun i j h x ↦ congr($(hg i j h) x)) ∘ₗ
    (additiveCharacterDirectLimitEquiv f).symm.toLinearMap

@[simp]
theorem additiveCharacterDirectLimitLift_directLimitι (i : ι)
    (x : additiveCharacterGroup (_root_.CommHopfAlgCat.of k (A i))) :
    additiveCharacterDirectLimitLift f g hg (additiveCharacterMap (directLimitι f i) x) =
      g i x := by
  simp [additiveCharacterDirectLimitLift]

@[simp]
theorem additiveCharacterDirectLimitLift_comp_directLimitι (i : ι) :
    additiveCharacterDirectLimitLift f g hg ∘ₗ additiveCharacterMap (directLimitι f i) = g i :=
  LinearMap.ext (additiveCharacterDirectLimitLift_directLimitι f g hg i)

end TauCeti.CommHopfAlgCat
