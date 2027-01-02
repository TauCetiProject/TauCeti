/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.CrossedCocycle
public import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Basic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.PresentedGroup
import TauCeti.Algebra.TrivSqZeroExt.Basic

/-!
# Infinitesimal deformations of crossed cocycles of a free group

Let a monoid `Γ` act by automorphisms on an affine group `G = Spec H` over a commutative ring `k`
whose cotangent space at the identity is finite projective, and let `𝔤` be its Lie algebra. Let `c`
be a crossed cocycle of `Γ` with values in `G(A)`, and let `f` be a homomorphism from a free group
to `Γ`. This file describes the crossed cocycles of the free group with values in `G(A[ε])` that
reduce to the restriction of `c` along `f` at `ε = 0`. They have the values `(1 + ε z(w)) c(f w)`,
where `z` is a one-cocycle of the free group for the adjoint representation of `c`. The cocycle `z`
is determined by its values at the generators, which are arbitrary elements of `A ⊗ 𝔤`.

## Main definitions

* `TauCeti.CrossedCocycle.infinitesimalDeformation`: the deformation `w ↦ (1 + ε z(w)) c(f w)`.

## Main results

* `TauCeti.CrossedCocycle.exists_infinitesimalDeformation_eq_iff` and
  `TauCeti.CrossedCocycle.infinitesimalDeformation_injective`: each deformation has this form, for a
  unique `z`.

## References

* R. H. Fox, *Free differential calculus. I. Derivation in the free group ring*.
-/

public section

open CategoryTheory Derivation TensorProduct WithConv TauCeti.Bialgebra TauCeti.CommHopfAlgCat

noncomputable section

universe u v

namespace TauCeti.CrossedCocycle

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v} k} {Γ : Type*} [Monoid Γ]
  {ρ : Γ →* Aut H} {A : Type*} [CommRing A] [Algebra k A]

/-- A constant point over `A[ε]` reduces to the point over `A` that it comes from. -/
private theorem mapValue_fstHom_mapValue_inlAlgHom (g : WithConv (H →ₐ[k] A)) :
    AlgHom.mapValue (TrivSqZeroExt.fstHom k A A)
      (AlgHom.mapValue (TrivSqZeroExt.inlAlgHom k A A) g) = g := by
  rw [AlgHom.mapValue_mapValue, TrivSqZeroExt.fstHom_comp_inlAlgHom, AlgHom.mapValue_id,
    MonoidHom.id_apply]

variable [Module.Finite k (CotangentSpace k H)] [Module.Projective k (CotangentSpace k H)]

local notation "𝔤" => Module.Dual k (CotangentSpace k H)

/-- The deformation `w ↦ (1 + ε z(w)) c(w)` over `A[ε]` of a crossed cocycle `c`, as a crossed
cocycle of the free group. Here `z` is the one-cocycle of the free group for the adjoint
representation of `c` whose values at the generators are `v`. -/
def infinitesimalDeformation {X : Type*} (f : FreeGroup X →* Γ)
    (c : CrossedCocycle (pointsAction ρ A)) (v : X → A ⊗[k] 𝔤) :
    CrossedCocycle ((pointsAction ρ (TrivSqZeroExt A A)).comp f) where
  toFun w := (tangentScalarExtensionEquiv
      (Representation.freeCocycle (c.adjointRepresentation.comp f) v w)).dualNumberPoint *
    AlgHom.mapValue (TrivSqZeroExt.inlAlgHom k A A) (c (f w))
  map_mul' w w' := by
    have hz : Representation.freeCocycle (c.adjointRepresentation.comp f) v (w * w') =
        Representation.freeCocycle (c.adjointRepresentation.comp f) v w +
          c.adjointRepresentation (f w)
            (Representation.freeCocycle (c.adjointRepresentation.comp f) v w') := by
      rw [Representation.freeCocycle_mul, add_comm, MonoidHom.comp_apply]
    simp only [hz, map_add, dualNumberPoint_add, c.dualNumberPoint_adjointRepresentation,
      map_mul, c.apply_mul, mapValue_pointsAction, MonoidHom.comp_apply, mul_assoc,
      inv_mul_cancel_left]

/-- The value of the deformation at `w` is `(1 + ε z(w)) c(w)`. -/
theorem infinitesimalDeformation_apply {X : Type*} (f : FreeGroup X →* Γ)
    (c : CrossedCocycle (pointsAction ρ A)) (v : X → A ⊗[k] 𝔤) (w : FreeGroup X) :
    infinitesimalDeformation f c v w = (tangentScalarExtensionEquiv
      (Representation.freeCocycle (c.adjointRepresentation.comp f) v w)).dualNumberPoint *
        AlgHom.mapValue (TrivSqZeroExt.inlAlgHom k A A) (c (f w)) :=
  (rfl)

/-- The value of the deformation at the generator `x` is `(1 + ε v(x)) c(x)`. -/
@[simp]
theorem infinitesimalDeformation_of {X : Type*} (f : FreeGroup X →* Γ)
    (c : CrossedCocycle (pointsAction ρ A)) (v : X → A ⊗[k] 𝔤) (x : X) :
    infinitesimalDeformation f c v (.of x) = (tangentScalarExtensionEquiv (v x)).dualNumberPoint *
      AlgHom.mapValue (TrivSqZeroExt.inlAlgHom k A A) (c (f (.of x))) := by
  rw [infinitesimalDeformation_apply, Representation.freeCocycle_of]

/-- The deformation reduces to `c` at `ε = 0`. This is not a `simp` lemma, because `simp` unfolds
`AlgHom.mapValue`. The `simp` form is `fstHom_comp_infinitesimalDeformation`. -/
theorem mapValue_fstHom_infinitesimalDeformation {X : Type*} (f : FreeGroup X →* Γ)
    (c : CrossedCocycle (pointsAction ρ A)) (v : X → A ⊗[k] 𝔤) (w : FreeGroup X) :
    AlgHom.mapValue (TrivSqZeroExt.fstHom k A A) (infinitesimalDeformation f c v w) = c (f w) := by
  rw [infinitesimalDeformation_apply, map_mul, mapValue_fstHom_dualNumberPoint, one_mul,
    mapValue_fstHom_mapValue_inlAlgHom]

/-- The deformation reduces to `c` at `ε = 0`, as a statement about homomorphisms of algebras. -/
@[simp]
theorem fstHom_comp_infinitesimalDeformation {X : Type*} (f : FreeGroup X →* Γ)
    (c : CrossedCocycle (pointsAction ρ A)) (v : X → A ⊗[k] 𝔤) (w : FreeGroup X) :
    (TrivSqZeroExt.fstHom k A A).comp (infinitesimalDeformation f c v w).ofConv =
      (c (f w)).ofConv := by
  rw [← mapValue_fstHom_infinitesimalDeformation f c v w, AlgHom.mapValue_apply, ofConv_toConv]

/-- The deformation determines the values `v` of its one-cocycle at the generators. -/
theorem infinitesimalDeformation_injective {X : Type*} (f : FreeGroup X →* Γ)
    (c : CrossedCocycle (pointsAction ρ A)) :
    Function.Injective (infinitesimalDeformation f c) := fun v v' h ↦ funext fun x ↦ by
  simpa only [infinitesimalDeformation_of, mul_left_inj, dualNumberPoint_injective.eq_iff,
    EmbeddingLike.apply_eq_iff_eq] using DFunLike.congr_fun h (.of x)

/-- **The deformations of a crossed cocycle.** A crossed cocycle of the free group over `A[ε]` has
the form `w ↦ (1 + ε z(w)) c(w)` if and only if its values at the generators reduce to those of `c`
at `ε = 0`. Then all its values do, by `mapValue_fstHom_infinitesimalDeformation`. -/
theorem exists_infinitesimalDeformation_eq_iff {X : Type*} {f : FreeGroup X →* Γ}
    {c : CrossedCocycle (pointsAction ρ A)}
    {c' : CrossedCocycle ((pointsAction ρ (TrivSqZeroExt A A)).comp f)} :
    (∃ v, infinitesimalDeformation f c v = c') ↔
      ∀ x, AlgHom.mapValue (TrivSqZeroExt.fstHom k A A) (c' (.of x)) = c (f (.of x)) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨v, rfl⟩ x
    exact mapValue_fstHom_infinitesimalDeformation f c v _
  have h (x : X) : ∃ y, dualNumberPoint y =
      c' (.of x) * (AlgHom.mapValue (TrivSqZeroExt.inlAlgHom k A A) (c (f (.of x))))⁻¹ := by
    rw [← mem_ker_mapValue_fstHom_iff, MonoidHom.mem_ker, map_mul, map_inv, h,
      mapValue_fstHom_mapValue_inlAlgHom, mul_inv_cancel]
  choose y hy using h
  refine ⟨fun x ↦ tangentScalarExtensionEquiv.symm (y x), ext_freeGroup fun x ↦ ?_⟩
  rw [infinitesimalDeformation_of, LinearEquiv.apply_symm_apply, hy, inv_mul_cancel_right]

end TauCeti.CrossedCocycle
