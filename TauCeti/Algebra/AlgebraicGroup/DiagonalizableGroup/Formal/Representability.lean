/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Formal.Basic
public import TauCeti.RingTheory.Deformation.Completion
import Mathlib.RingTheory.FiniteType

/-!
# The formal diagonalizable group and its representing algebra

Let `Λ` be a commutative ring with a residue field `k`, so that `Λ → k` is surjective, and let `G`
be a commutative group. The special fibre of the diagonalizable group `D(G) = Spec Λ[G]` has the
identity point `Λ[G] → k`, sending every group-like element `g` to `1`
(`TauCeti.DiagonalizableGroup.identityPoint`). The *formal diagonalizable group* `D̂(G)` is the
completion of `D(G)` at this point. As a functor on the complete local coefficient category
`\hat{C}_Λ` it sends `A` to the group `Hom(G, 1 + 𝔪_A)` of characters of `G` with values in the
principal units of `A` (`TauCeti.DiagonalizableGroup.formalPointsFunctor`).

A point `Λ[G] → A` of `D(G)` reduces to the identity, that is, lies in `formalPoints Λ G 𝔪_A`,
exactly when it is compatible with the augmentations `Λ[G] → k` and `A → k`
(`TauCeti.DiagonalizableGroup.mem_formalPoints_maximalIdeal_iff`). So `D̂(G)` is the functor of
maps of augmented algebras out of `Λ[G]`. When `Λ` is Noetherian and `G` is finitely generated,
`Λ[G]` is Noetherian, and its completion at the kernel of the identity point is an object of
`\hat{C}_Λ` (`TauCeti.DiagonalizableGroup.formalCoordinateAlg`) that corepresents `D̂(G)`
(`TauCeti.DiagonalizableGroup.formalCoordinateAlgCorepresentableBy`). For `G = ℤ ^ t` this is the
formal torus `D̂(ℤ ^ t)`, and for `G = (ℤ / p ^ m) ^ t` its `p ^ m`-torsion.

## Main definitions

* `TauCeti.DiagonalizableGroup.identityPoint`: the identity point `Λ[G] → k` of the special fibre.
* `TauCeti.DiagonalizableGroup.formalPointsFunctor`: `D̂(G)` as a functor from `\hat{C}_Λ` to
  commutative groups, `A ↦ Hom(G, 1 + 𝔪_A)`.
* `TauCeti.DiagonalizableGroup.augmentedGroupAlgebra`: `Λ[G]` augmented by the identity point.
* `TauCeti.DiagonalizableGroup.augmentedGroupAlgebraHomEquiv`: maps of augmented algebras
  `Λ[G] → A` are characters `G →* 1 + 𝔪_A`.
* `TauCeti.DiagonalizableGroup.formalCoordinateAlg`: the completion of `Λ[G]` at the identity of
  the special fibre, an object of `\hat{C}_Λ`.
* `TauCeti.DiagonalizableGroup.formalCoordinateAlgCorepresentableBy`: `formalCoordinateAlg`
  corepresents `D̂(G)`.

## Main results

* `TauCeti.DiagonalizableGroup.mem_formalPoints_maximalIdeal_iff`: the points of `D(G)` in `A`
  reducing to the identity are those compatible with the augmentations.

## References

* C. Khare, J.-P. Wintenberger, *Serre's modularity conjecture (II)*, Invent. Math. 178 (2009),
  §2.5 (formal diagonalizable groups).
-/

public section

open CategoryTheory IsLocalRing WithConv TauCeti.Deformation

namespace TauCeti

universe u v w

namespace DiagonalizableGroup

section IdentityPoint

variable (Λ : Type u) [CommRing Λ] (k : Type v) [Field k] [Algebra Λ k] (G : Type w)
  [CommGroup G]

/-- The identity point of the special fibre of `D(G)`: the `Λ`-algebra map `Λ[G] → k` sending
every group-like element `single g 1` to `1`. -/
noncomputable def identityPoint : MonoidAlgebra Λ G →ₐ[Λ] k :=
  point 1

/-- The identity point is the point `point 1` of the special fibre attached to the trivial
character. -/
theorem identityPoint_def : identityPoint Λ k G = point 1 :=
  (rfl)

/-- The identity point sends `single g r` to the residue of `r`. -/
@[simp]
theorem identityPoint_single (g : G) (r : Λ) :
    identityPoint Λ k G (MonoidAlgebra.single g r) = algebraMap Λ k r := by
  simp [identityPoint, Algebra.smul_def]

/-- The identity point is surjective when `Λ → k` is. -/
theorem identityPoint_surjective (hk : Function.Surjective (algebraMap Λ k)) :
    Function.Surjective (identityPoint Λ k G) := fun c ↦ by
  obtain ⟨r, rfl⟩ := hk c
  exact ⟨MonoidAlgebra.single 1 r, identityPoint_single Λ k G 1 r⟩

end IdentityPoint

section FormalPointsFunctor

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k] {G : Type w}
  [CommGroup G]

/-- **Formal points are the points compatible with the augmentations.** A point of `D(G)` with
values in an object `A` of `\hat{C}_Λ` reduces to the identity modulo `𝔪_A` exactly when its
composite with the augmentation `A → k` is the identity point. -/
theorem mem_formalPoints_maximalIdeal_iff {A : CompleteLocalAlg Λ k}
    {f : WithConv (MonoidAlgebra Λ G →ₐ[Λ] A.obj.left)} :
    f ∈ formalPoints Λ G (maximalIdeal A.obj.left) ↔
      A.augmentation.comp f.ofConv = identityPoint Λ k G := by
  have hg (g : G) : f.ofConv (MonoidAlgebra.single g 1) - 1 ∈ maximalIdeal A.obj.left ↔
      A.augmentation (f.ofConv (MonoidAlgebra.single g 1)) = 1 := by
    rw [← CompleteLocalAlg.augmentation_eq_zero_iff, map_sub, map_one, sub_eq_zero]
  simp only [mem_formalPoints, hg]
  refine ⟨fun h ↦ MonoidAlgebra.algHom_ext (fun g ↦ ?_) (AlgHom.ext fun r ↦ ?_), fun h g ↦ ?_⟩
  · rw [AlgHom.comp_apply, h, identityPoint_single, map_one]
  · simpa [MonoidAlgebra.coe_algebraMap] using (A.augmentation.comp f.ofConv).commutes r
  · rw [← AlgHom.comp_apply, h, identityPoint_single, map_one]

variable (Λ k G)

/-- **The formal diagonalizable group** `D̂(G)` as a functor from `\hat{C}_Λ` to commutative
groups: it sends `A` to the characters `G →* 1 + 𝔪_A` with values in the principal units of `A`,
and a morphism `A ⟶ B` to postcomposition with the induced map `1 + 𝔪_A → 1 + 𝔪_B`. -/
-- Exposed because the value of `formalPointsFunctor Λ k G` on `A` is the group of characters
-- `G →* 1 + 𝔪_A` by definitional unfolding, which `formalCoordinateAlgCorepresentableBy` needs.
@[expose] noncomputable def formalPointsFunctor :
    CompleteLocalAlg Λ k ⥤ CommGrpCat.{max v w} where
  obj A := CommGrpCat.of (G →* (maximalIdeal A.obj.left).principalUnitGroup)
  map {A B} f := CommGrpCat.ofHom (MonoidHom.compHom (Ideal.principalUnitGroupMap f.hom.left.hom
    (maximalIdeal_comap (f.hom.left.hom : A.obj.left →+* B.obj.left)).ge))
  map_id A := by
    ext χ g
    simp
  map_comp f g := by
    ext χ x
    simp

variable {Λ k G}

/-- The value of `D̂(G)` on `A` is the group of characters `G →* 1 + 𝔪_A`. -/
@[simp]
theorem formalPointsFunctor_obj (A : CompleteLocalAlg Λ k) :
    (formalPointsFunctor Λ k G).obj A =
      CommGrpCat.of (G →* (maximalIdeal A.obj.left).principalUnitGroup) :=
  (rfl)

/-- `D̂(G)` acts on a morphism `f : A ⟶ B` of `\hat{C}_Λ` by applying `f` to the values of a
character. -/
@[simp]
theorem formalPointsFunctor_map_hom_apply {A B : CompleteLocalAlg Λ k} (f : A ⟶ B)
    (χ : G →* (maximalIdeal A.obj.left).principalUnitGroup) :
    ((formalPointsFunctor Λ k G).map f).hom χ =
      (Ideal.principalUnitGroupMap f.hom.left.hom
        (maximalIdeal_comap (f.hom.left.hom : A.obj.left →+* B.obj.left)).ge).comp χ :=
  (rfl)

end FormalPointsFunctor

section Representability

variable (Λ : Type u) [CommRing Λ] (k : Type u) [Field k] [Algebra Λ k] (G : Type u)
  [CommGroup G]

/-- The group algebra `Λ[G]`, augmented by the identity point of the special fibre. It is an object
of `Over (CommAlgCat.of Λ k)`, whose objects live in the universe of `k`, so here `Λ`, `k` and `G`
share a universe. -/
noncomputable abbrev augmentedGroupAlgebra : Over (CommAlgCat.of Λ k) :=
  Over.mk (CommAlgCat.ofHom (identityPoint Λ k G))

variable {Λ k G}

/-- **Points of `D̂(G)` as maps of augmented algebras.** Maps `Λ[G] → A` of augmented algebras into
an object `A` of `\hat{C}_Λ` are the characters `G →* 1 + 𝔪_A`, by evaluation at the group-like
elements. -/
noncomputable def augmentedGroupAlgebraHomEquiv (A : CompleteLocalAlg Λ k) :
    (augmentedGroupAlgebra Λ k G ⟶ A.obj) ≃
      (G →* (maximalIdeal A.obj.left).principalUnitGroup) :=
  Equiv.trans
    { toFun x := ⟨toConv x.left.hom, mem_formalPoints_maximalIdeal_iff.mpr <|
        CompleteLocalAlg.augmentation_comp_left_hom x⟩
      invFun f := Over.homMk (CommAlgCat.ofHom f.val.ofConv) <| CommAlgCat.hom_ext <|
        (congrArg (·.comp f.val.ofConv) (CompleteLocalAlg.augmentation_def A)).symm.trans
          (mem_formalPoints_maximalIdeal_iff.mp f.property)
      -- Both hold by `rfl`: `Over.homMk` is eta for morphisms of `Over` (whose `right` component
      -- lies in the punctual category), `CommAlgCat.ofHom` is inverse to `CommAlgCat.Hom.hom`,
      -- `toConv` is inverse to `ofConv`, and the membership proof is irrelevant.
      left_inv _ := rfl
      right_inv _ := rfl }
    (formalPointsMulEquiv Λ G _).toEquiv

/-- The character attached to a map of augmented algebras `x : Λ[G] → A` sends `g` to the value
of `x` on the group-like element `single g 1`. -/
@[simp]
theorem coe_augmentedGroupAlgebraHomEquiv_apply (A : CompleteLocalAlg Λ k)
    (x : augmentedGroupAlgebra Λ k G ⟶ A.obj) (g : G) :
    ((augmentedGroupAlgebraHomEquiv A x g : A.obj.leftˣ) : A.obj.left) =
      x.left.hom (MonoidAlgebra.single g 1) :=
  coe_formalPointsMulEquiv_apply _ _ g

/-- The map of augmented algebras attached to a character `χ : G →* 1 + 𝔪_A` sends the group-like
element `single g 1` to `χ g`. -/
-- Not `@[simp]`: `Over.mk_left` rewrites the domain `(augmentedGroupAlgebra Λ k G).left` in the
-- type of the left-hand side, so it is not in simp-normal form and the `simpNF` linter rejects the
-- attribute.
theorem augmentedGroupAlgebraHomEquiv_symm_apply_left_hom_single (A : CompleteLocalAlg Λ k)
    (χ : G →* (maximalIdeal A.obj.left).principalUnitGroup) (g : G) :
    ((augmentedGroupAlgebraHomEquiv A).symm χ).left.hom (MonoidAlgebra.single g 1) =
      ((χ g : A.obj.leftˣ) : A.obj.left) := by
  rw [← coe_augmentedGroupAlgebraHomEquiv_apply, Equiv.apply_symm_apply]

/-- `augmentedGroupAlgebraHomEquiv` is natural: postcomposing a map of augmented algebras with a
morphism `g : A ⟶ B` of `\hat{C}_Λ` applies `D̂(G)` to `g`. -/
theorem augmentedGroupAlgebraHomEquiv_comp {A B : CompleteLocalAlg Λ k}
    (x : augmentedGroupAlgebra Λ k G ⟶ A.obj) (g : A ⟶ B) :
    augmentedGroupAlgebraHomEquiv B (x ≫ g.hom) =
      ((formalPointsFunctor Λ k G).map g).hom (augmentedGroupAlgebraHomEquiv A x) := by
  refine MonoidHom.ext fun h ↦ Subtype.ext (Units.ext ?_)
  simp

variable [IsNoetherianRing Λ] [Group.FG G]

/-- The group algebra of a finitely generated group over a Noetherian ring is Noetherian, being of
finite type. -/
instance : IsNoetherianRing (augmentedGroupAlgebra Λ k G).left :=
  have := Group.fg_iff_monoid_fg.mp ‹Group.FG G›
  Algebra.FiniteType.isNoetherianRing Λ (MonoidAlgebra Λ G)

variable (Λ k G) in
/-- **The coordinate algebra of the formal diagonalizable group.** For a Noetherian ring `Λ` with
residue field `k` and a finitely generated commutative group `G`, the completion of the group
algebra `Λ[G]` at the kernel of the identity point of the special fibre, an object of
`\hat{C}_Λ`. -/
-- Exposed because `formalCoordinateAlg Λ k G hk` is the completion of the augmented group algebra
-- by definitional unfolding, which the completion API needs.
@[expose] noncomputable def formalCoordinateAlg (hk : Function.Surjective (algebraMap Λ k)) :
    CompleteLocalAlg Λ k :=
  CompleteLocalAlg.completion (augmentedGroupAlgebra Λ k G) (identityPoint_surjective Λ k G hk)

/-- **`D̂(G)` is corepresented by its coordinate algebra.** Morphisms `formalCoordinateAlg ⟶ A` of
`\hat{C}_Λ` correspond, naturally in `A`, to the characters `G →* 1 + 𝔪_A`: such a morphism
restricts to a map of augmented algebras `Λ[G] → A`, which is determined by its values on the
group-like elements. -/
noncomputable def formalCoordinateAlgCorepresentableBy
    (hk : Function.Surjective (algebraMap Λ k)) :
    (formalPointsFunctor Λ k G ⋙ forget CommGrpCat).CorepresentableBy
      (formalCoordinateAlg Λ k G hk) where
  homEquiv {A} := (CompleteLocalAlg.completionHomEquiv _ A).trans
    (augmentedGroupAlgebraHomEquiv A)
  homEquiv_comp g f :=
    (congrArg (augmentedGroupAlgebraHomEquiv _)
      (CompleteLocalAlg.completionHomEquiv_comp _ f g)).trans
      (augmentedGroupAlgebraHomEquiv_comp _ g)

/-- The character attached to a morphism `φ : formalCoordinateAlg ⟶ A` is the one attached to its
restriction `Λ[G] → A` along the completion map. -/
-- Not `@[simp]`, and neither is the next lemma: `Functor.comp_obj` rewrites the codomain
-- `(formalPointsFunctor Λ k G ⋙ forget CommGrpCat).obj A` in the type of `homEquiv`, so the
-- left-hand side is not in simp-normal form and the `simpNF` linter rejects the attribute.
theorem formalCoordinateAlgCorepresentableBy_homEquiv
    (hk : Function.Surjective (algebraMap Λ k)) {A : CompleteLocalAlg Λ k}
    (φ : formalCoordinateAlg Λ k G hk ⟶ A) :
    (formalCoordinateAlgCorepresentableBy hk).homEquiv φ =
      augmentedGroupAlgebraHomEquiv A (CompleteLocalAlg.toCompletion _ _ ≫ φ.hom) :=
  congrArg (augmentedGroupAlgebraHomEquiv A) (CompleteLocalAlg.completionHomEquiv_apply _ φ)

/-- The morphism `formalCoordinateAlg ⟶ A` attached to a character `χ : G →* 1 + 𝔪_A` is the
extension to the completion of the map of augmented algebras `Λ[G] → A` attached to `χ`. -/
theorem formalCoordinateAlgCorepresentableBy_homEquiv_symm
    (hk : Function.Surjective (algebraMap Λ k)) {A : CompleteLocalAlg Λ k}
    (χ : G →* (maximalIdeal A.obj.left).principalUnitGroup) :
    ((formalCoordinateAlgCorepresentableBy (G := G) hk).homEquiv (Y := A)).symm χ =
      CompleteLocalAlg.completionLift _ ((augmentedGroupAlgebraHomEquiv A).symm χ) :=
  (Equiv.symm_trans_apply _ _ χ).trans (CompleteLocalAlg.completionHomEquiv_symm_apply _ _)

end Representability

end DiagonalizableGroup

end TauCeti
