/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.CrossedCocycle
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.PresentedGroup
import TauCeti.Algebra.TrivSqZeroExt.Basic
import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Basic
import TauCeti.GroupTheory.CrossedCocycle.Lift

/-!
# Infinitesimal deformations of crossed cocycles

Let a monoid `Γ` act by automorphisms on an affine group `G = Spec H` over a commutative ring `k`
whose cotangent space at the identity is finite projective, and let `𝔤` be its Lie algebra. Let `c`
be a crossed cocycle of `Γ` with values in `G(A)`, and let `f : Δ → Γ` be a homomorphism of monoids.
This file describes the crossed cocycles of `Δ` with values in `G(A[ε])` that reduce to the
restriction of `c` along `f` at `ε = 0`. They have the values `(1 + ε z(w)) c(f w)`, for a unique
one-cocycle `z` of `Δ` for the adjoint representation of `c`. For the identity of `Γ`, these are the
deformations of `c`. This is the description of lifts of crossed cocycles in
`TauCeti.GroupTheory.CrossedCocycle.Lift`, with the kernel of `G(A[ε]) → G(A)` written as `A ⊗ 𝔤`.

If `Δ` is a free group, then `z` is determined by its values at the generators, which are arbitrary
elements of `A ⊗ 𝔤`, and the reduction has to be checked only at the generators.

## Main definitions

* `TauCeti.CrossedCocycle.infinitesimalDeformation`: the deformation `w ↦ (1 + ε z(w)) c(f w)`.

## Main results

* `TauCeti.CrossedCocycle.exists_infinitesimalDeformation_eq_iff` and
  `TauCeti.CrossedCocycle.infinitesimalDeformation_inj`: each deformation has this form, for a
  unique `z`.
* `TauCeti.CrossedCocycle.exists_infinitesimalDeformation_freeCocycle_eq_iff`: the case of a free
  group.

## References

* R. H. Fox, *Free differential calculus. I. Derivation in the free group ring*.
-/

public section

open CategoryTheory Derivation TensorProduct WithConv TauCeti.Bialgebra TauCeti.CommHopfAlgCat

noncomputable section

universe u v

namespace TauCeti.CrossedCocycle

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v} k} {Γ Δ : Type*} [Monoid Γ]
  [Monoid Δ] {ρ : Γ →* Aut H} {A : Type*} [CommRing A] [Algebra k A]

/-- The restriction of `c` along `f`, with values in the constant points over `A[ε]`. -/
private def constantDeformation (f : Δ →* Γ) (c : CrossedCocycle (pointsAction ρ A)) :
    CrossedCocycle ((pointsAction ρ (TrivSqZeroExt A A)).comp f) :=
  (c.map _ (mapValue_pointsAction ρ (TrivSqZeroExt.inlAlgHom k A A))).comap f

private theorem constantDeformation_apply (f : Δ →* Γ) (c : CrossedCocycle (pointsAction ρ A))
    (w : Δ) : constantDeformation f c w =
      AlgHom.mapValue (TrivSqZeroExt.inlAlgHom k A A) (c (f w)) := by
  rw [constantDeformation, comap_apply, map_apply]

private theorem mapValue_fstHom_constantDeformation (f : Δ →* Γ)
    (c : CrossedCocycle (pointsAction ρ A)) (w : Δ) :
    AlgHom.mapValue (TrivSqZeroExt.fstHom k A A) (constantDeformation f c w) = c (f w) := by
  rw [constantDeformation_apply, AlgHom.mapValue_mapValue, TrivSqZeroExt.fstHom_comp_inlAlgHom,
    AlgHom.mapValue_id, MonoidHom.id_apply]

/-- The reduction `G(A[ε]) → G(A)` at `ε = 0` is equivariant. -/
private theorem mapValue_fstHom_pointsAction_comp (f : Δ →* Γ) (w : Δ)
    (x : WithConv (H →ₐ[k] TrivSqZeroExt A A)) :
    AlgHom.mapValue (TrivSqZeroExt.fstHom k A A) ((pointsAction ρ _).comp f w x) =
      (pointsAction ρ A).comp f w (AlgHom.mapValue (TrivSqZeroExt.fstHom k A A) x) := by
  simp only [MonoidHom.comp_apply, mapValue_pointsAction]

variable [Module.Finite k (CotangentSpace k H)] [Module.Projective k (CotangentSpace k H)]

local notation "𝔤" => Module.Dual k (CotangentSpace k H)

/-- On the points `1 + ε z`, the action twisted by `c` is the adjoint representation of `c`. -/
private theorem twistAction_constantDeformation (f : Δ →* Γ)
    (c : CrossedCocycle (pointsAction ρ A)) (w : Δ) (z : A ⊗[k] 𝔤) :
    (constantDeformation f c).twistAction w (tangentScalarExtensionEquiv z).dualNumberPoint =
      (tangentScalarExtensionEquiv (c.adjointRepresentation.comp f w z)).dualNumberPoint := by
  rw [twistAction_apply, constantDeformation_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
    dualNumberPoint_adjointRepresentation]

/-- The deformation `w ↦ (1 + ε z(w)) c(f w)` over `A[ε]` of the restriction of a crossed cocycle
`c` along `f`. Here `z` is a one-cocycle for the adjoint representation of `c`. -/
def infinitesimalDeformation (f : Δ →* Γ) (c : CrossedCocycle (pointsAction ρ A))
    (z : Δ → A ⊗[k] 𝔤)
    (hz : ∀ w w', z (w * w') = c.adjointRepresentation.comp f w (z w') + z w) :
    CrossedCocycle ((pointsAction ρ (TrivSqZeroExt A A)).comp f) :=
  (constantDeformation f c).divEquiv.symm
    { toFun w := (tangentScalarExtensionEquiv (z w)).dualNumberPoint
      map_mul' w w' := by
        rw [twistAction_constantDeformation, hz, add_comm, map_add, dualNumberPoint_add] }

variable {f : Δ →* Γ} {c : CrossedCocycle (pointsAction ρ A)}

/-- The value of the deformation at `w` is `(1 + ε z(w)) c(f w)`. This is not a `simp` lemma:
`simp` computes the deformation only at the generators of a free group, by
`infinitesimalDeformation_freeCocycle_of`, and at `ε = 0`, by
`fstHom_comp_infinitesimalDeformation`. -/
theorem infinitesimalDeformation_apply {z : Δ → A ⊗[k] 𝔤}
    (hz : ∀ w w', z (w * w') = c.adjointRepresentation.comp f w (z w') + z w) (w : Δ) :
    infinitesimalDeformation f c z hz w = (tangentScalarExtensionEquiv (z w)).dualNumberPoint *
      AlgHom.mapValue (TrivSqZeroExt.inlAlgHom k A A) (c (f w)) := by
  rw [infinitesimalDeformation, divEquiv_symm_apply_apply, coe_mk, constantDeformation_apply]

/-- The deformation reduces to `c` at `ε = 0`. This is not a `simp` lemma, because `simp` unfolds
`AlgHom.mapValue`. The `simp` form is `fstHom_comp_infinitesimalDeformation`. -/
theorem mapValue_fstHom_infinitesimalDeformation {z : Δ → A ⊗[k] 𝔤}
    (hz : ∀ w w', z (w * w') = c.adjointRepresentation.comp f w (z w') + z w) (w : Δ) :
    AlgHom.mapValue (TrivSqZeroExt.fstHom k A A) (infinitesimalDeformation f c z hz w) =
      c (f w) := by
  rw [infinitesimalDeformation_apply, map_mul, mapValue_fstHom_dualNumberPoint, one_mul,
    ← constantDeformation_apply, mapValue_fstHom_constantDeformation]

/-- The deformation reduces to `c` at `ε = 0`, as a statement about homomorphisms of algebras. With
`simp↓` this is tried before `infinitesimalDeformation_freeCocycle_of` rewrites the deformation. -/
@[simp↓]
theorem fstHom_comp_infinitesimalDeformation {z : Δ → A ⊗[k] 𝔤}
    (hz : ∀ w w', z (w * w') = c.adjointRepresentation.comp f w (z w') + z w) (w : Δ) :
    (TrivSqZeroExt.fstHom k A A).comp (infinitesimalDeformation f c z hz w).ofConv =
      (c (f w)).ofConv := by
  rw [← mapValue_fstHom_infinitesimalDeformation hz w, AlgHom.mapValue_apply, ofConv_toConv]

/-- The deformation determines its one-cocycle. -/
@[simp]
theorem infinitesimalDeformation_inj {z z' : Δ → A ⊗[k] 𝔤}
    {hz : ∀ w w', z (w * w') = c.adjointRepresentation.comp f w (z w') + z w}
    {hz' : ∀ w w', z' (w * w') = c.adjointRepresentation.comp f w (z' w') + z' w} :
    infinitesimalDeformation f c z hz = infinitesimalDeformation f c z' hz' ↔ z = z' := by
  simp only [CrossedCocycle.ext_iff, infinitesimalDeformation_apply, mul_left_inj,
    dualNumberPoint_injective.eq_iff, EmbeddingLike.apply_eq_iff_eq, funext_iff]

/-- **The deformations of a crossed cocycle.** A crossed cocycle over `A[ε]` has the form
`w ↦ (1 + ε z(w)) c(f w)`, for a one-cocycle `z` for the adjoint representation of `c`, if and only
if it reduces to the restriction of `c` along `f` at `ε = 0`. -/
theorem exists_infinitesimalDeformation_eq_iff
    {c' : CrossedCocycle ((pointsAction ρ (TrivSqZeroExt A A)).comp f)} :
    (∃ z hz, infinitesimalDeformation f c z hz = c') ↔
      ∀ w, AlgHom.mapValue (TrivSqZeroExt.fstHom k A A) (c' w) = c (f w) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨z, hz, rfl⟩ w
    exact mapValue_fstHom_infinitesimalDeformation hz w
  let n := (constantDeformation f c).divEquiv c'
  have hn : ∀ w, n w ∈ (AlgHom.mapValue (H := H) (TrivSqZeroExt.fstHom k A A)).ker :=
    (map_eq_map_iff_divEquiv_mem_ker _ (mapValue_fstHom_pointsAction_comp f) _ c').1 <|
      ext fun w ↦ by rw [map_apply, map_apply, h, mapValue_fstHom_constantDeformation]
  let z (w : Δ) : A ⊗[k] 𝔤 := tangentScalarExtensionEquiv.symm
    ((derivationMulEquivKerMapValueFstHom k H A).symm ⟨n w, hn w⟩).toAdd
  have hz (w : Δ) : (tangentScalarExtensionEquiv (z w)).dualNumberPoint = n w := by
    rw [LinearEquiv.apply_symm_apply,
      dualNumberPoint_derivationMulEquivKerMapValueFstHom_symm_apply]
  refine ⟨z, fun w w' ↦ ?_, (constantDeformation f c).divEquiv.symm_apply_eq.2 (ext hz)⟩
  refine tangentScalarExtensionEquiv.injective (dualNumberPoint_injective ?_)
  rw [hz, n.apply_mul, add_comm, map_add, dualNumberPoint_add, ← twistAction_constantDeformation,
    hz, hz]

section FreeGroup

variable {X : Type*} {f : FreeGroup X →* Γ}

/-- For a free group, let `v` be the values of the one-cocycle at the generators. Then the value of
the deformation at the generator `x` is `(1 + ε v(x)) c(f x)`. -/
@[simp]
theorem infinitesimalDeformation_freeCocycle_of (v : X → A ⊗[k] 𝔤) (x : X) :
    infinitesimalDeformation f c _
        (Representation.freeCocycle_mul (c.adjointRepresentation.comp f) v) (.of x) =
      (tangentScalarExtensionEquiv (v x)).dualNumberPoint *
        AlgHom.mapValue (TrivSqZeroExt.inlAlgHom k A A) (c (f (.of x))) := by
  rw [infinitesimalDeformation_apply, Representation.freeCocycle_of]

/-- **The deformations for a free group.** A crossed cocycle of a free group over `A[ε]` is the
deformation of `c` for the one-cocycle with some values `v` at the generators if and only if its
values at the generators reduce to those of `c` at `ε = 0`. -/
theorem exists_infinitesimalDeformation_freeCocycle_eq_iff
    {c' : CrossedCocycle ((pointsAction ρ (TrivSqZeroExt A A)).comp f)} :
    (∃ v, infinitesimalDeformation f c _
        (Representation.freeCocycle_mul (c.adjointRepresentation.comp f) v) = c') ↔
      ∀ x, AlgHom.mapValue (TrivSqZeroExt.fstHom k A A) (c' (.of x)) = c (f (.of x)) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨v, rfl⟩ x
    exact mapValue_fstHom_infinitesimalDeformation _ _
  have h' : c'.map (α' := (pointsAction ρ A).comp f) (AlgHom.mapValue (TrivSqZeroExt.fstHom k A A))
      (mapValue_fstHom_pointsAction_comp f) = c.comap f :=
    ext_freeGroup fun x ↦ by rw [map_apply, h, comap_apply]
  obtain ⟨z, hz, rfl⟩ := exists_infinitesimalDeformation_eq_iff.2 fun w ↦ by
    simpa only [map_apply, comap_apply] using DFunLike.congr_fun h' w
  exact ⟨fun x ↦ z (.of x), ext_freeGroup fun x ↦ by
    rw [infinitesimalDeformation_freeCocycle_of, infinitesimalDeformation_apply]⟩

end FreeGroup

end TauCeti.CrossedCocycle
