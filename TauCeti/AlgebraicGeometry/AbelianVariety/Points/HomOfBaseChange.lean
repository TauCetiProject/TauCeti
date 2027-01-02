/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.GaloisAction
public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic

/-!
# Homomorphisms defined over an extension, on points

Let `A` and `B` be abelian varieties over a field `K`, let `L / K` be a field extension and let `M`
be an `L`-algebra. A homomorphism `f : A_L ⟶ B_L`, which need not be defined over `K`, induces a
homomorphism `A(M) → B(M)`, because `A(M) = A_L(M)` and `B(M) = B_L(M)`
(`AbelianVariety.Points.baseChangeEquiv`). This is `AbelianVariety.Points.mapHomOfBaseChange f`.

It is functorial in `f`, and for `f` the base change of a homomorphism over `K` it is the map
`AbelianVariety.Points.mapHom`. It does not commute with the automorphisms of `M` over `K`: if an
algebra homomorphism `σ` restricts to the automorphism `g` of `L / K`, then `σ` carries the map of
`f` to the map of the conjugate `g • f` (`AbelianVariety.Points.map_mapHomOfBaseChange`).

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, Chapter III, §1.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AffineInvariantQuotient
open scoped CategoryTheory.MonObj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety.Points

variable {K : Type u} [Field K] {A B C : AbelianVariety K} {L : Type u} [Field L] [Algebra K L]
  (M : Type u) [CommRing M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

/-- **The map `A(M) → B(M)` of a homomorphism defined over `L`.** For an `L`-algebra `M`, a
homomorphism `f : A_L ⟶ B_L` acts on `A(M) = A_L(M)`. -/
noncomputable def mapHomOfBaseChange (f : A.baseChange L ⟶ B.baseChange L) :
    A.Points M →+ B.Points M :=
  (baseChangeEquiv B L M).toAddMonoidHom.comp
    ((mapHom M f).comp (baseChangeEquiv A L M).symm.toAddMonoidHom)

/-- On the points of the base changes, `mapHomOfBaseChange f` is `mapHom f`. -/
@[simp]
theorem mapHomOfBaseChange_baseChangeEquiv (f : A.baseChange L ⟶ B.baseChange L)
    (P : (A.baseChange L).Points M) :
    mapHomOfBaseChange M f (baseChangeEquiv A L M P) = baseChangeEquiv B L M (mapHom M f P) := by
  simp [mapHomOfBaseChange]

/-- On underlying morphisms of schemes, `mapHomOfBaseChange f` composes the point of `A_L`
corresponding to a point of `A` with `f` and the projection `B_L ⟶ B`. -/
@[simp]
theorem toMul_mapHomOfBaseChange_left (f : A.baseChange L ⟶ B.baseChange L) (P : A.Points M) :
    (mapHomOfBaseChange M f P).toMul.left =
      ((baseChangeEquiv A L M).symm P).toMul.left ≫ Hom.toSchemeHom f ≫ B.baseChangeπ L := by
  obtain ⟨P, rfl⟩ := (baseChangeEquiv A L M).surjective P
  rw [mapHomOfBaseChange_baseChangeEquiv, toMul_baseChangeEquiv_left, toMul_mapHom,
    Over.comp_left, Category.assoc, AddEquiv.symm_apply_apply]

/-- The identity induces the identity on points. -/
@[simp]
theorem mapHomOfBaseChange_id :
    mapHomOfBaseChange M (𝟙 (A.baseChange L)) = AddMonoidHom.id (A.Points M) := by
  refine AddMonoidHom.ext fun P ↦ ?_
  obtain ⟨P, rfl⟩ := (baseChangeEquiv A L M).surjective P
  simp

/-- The map on points is functorial in the homomorphism over `L`. -/
@[simp]
theorem mapHomOfBaseChange_comp (f : A.baseChange L ⟶ B.baseChange L)
    (g : B.baseChange L ⟶ C.baseChange L) :
    mapHomOfBaseChange M (f ≫ g) = (mapHomOfBaseChange M g).comp (mapHomOfBaseChange M f) := by
  refine AddMonoidHom.ext fun P ↦ ?_
  obtain ⟨P, rfl⟩ := (baseChangeEquiv A L M).surjective P
  simp [mapHom_comp]

/-- For a homomorphism defined over `K`, the map on points is the usual one. -/
@[simp]
theorem mapHomOfBaseChange_baseChange (f : A ⟶ B) :
    mapHomOfBaseChange M (Hom.baseChange f L) = mapHom M f := by
  refine AddMonoidHom.ext fun P ↦ ?_
  obtain ⟨P, rfl⟩ := (baseChangeEquiv A L M).surjective P
  rw [mapHomOfBaseChange_baseChangeEquiv, baseChangeEquiv_mapHom]

variable {M} {N : Type u} [CommRing N] [Algebra K N] [Algebra L N] [IsScalarTower K L N]

/-- Let `σ : M → N` restrict to the automorphism `g` of `L / K`. The point of `A_L` given by the
image under `σ` of a point of `A`, followed by the conjugation by `g`, is `Spec σ` followed by the
point of `A_L` given by the original point. -/
private theorem toMul_baseChangeEquiv_symm_map_left (σ : M →ₐ[K] N) (g : Gal(L/K))
    (h : ∀ a, σ (algebraMap L M a) = algebraMap L N (g a)) (P : A.Points M) :
    ((baseChangeEquiv A L N).symm (map σ P)).toMul.left ≫ A.baseChangeGalois g =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ ((baseChangeEquiv A L M).symm P).toMul.left := by
  have hw {M : Type u} [CommRing M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
      (Q : (A.baseChange L).Points M) :
      Q.toMul.left ≫ (A.baseChange L).toOver.hom =
        Spec.map (CommRingCat.ofHom (algebraMap L M)) := Over.w Q.toMul
  refine (A.isPullback_baseChangeπ L).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, baseChangeGalois_comp_baseChangeπ,
      ← toMul_baseChangeEquiv_left, ← toMul_baseChangeEquiv_left, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply, toMul_map_left]
  · rw [Category.assoc, Category.assoc, baseChangeGalois_comp_hom, reassoc_of% hw, hw,
      specComap_algEquiv, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) (RingHom.ext fun a ↦ (h a).symm)

/-- **Conjugation of a homomorphism defined over `L`, on points.** If `σ : M → N` restricts to the
automorphism `g` of `L / K`, then extension of scalars along `σ` carries the map of `f` to the map
of the conjugate `g • f`. -/
theorem map_mapHomOfBaseChange (σ : M →ₐ[K] N) (g : Gal(L/K))
    (h : ∀ a, σ (algebraMap L M a) = algebraMap L N (g a)) (f : A.baseChange L ⟶ B.baseChange L)
    (P : A.Points M) :
    map σ (mapHomOfBaseChange M f P) = mapHomOfBaseChange N (g • f) (map σ P) := by
  ext1
  rw [toMul_map_left, toMul_mapHomOfBaseChange_left, toMul_mapHomOfBaseChange_left,
    toSchemeHom_smul_comp_baseChangeπ, reassoc_of% toMul_baseChangeEquiv_symm_map_left σ g h P]

end TauCeti.AlgebraicGeometry.AbelianVariety.Points
