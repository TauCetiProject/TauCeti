/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange

/-!
# Base change of diagonalizable-group points

For a commutative group `G`, the diagonalizable group `D(G)` over `k` is represented by the
Hopf algebra `k[G]`. The imported `MonoidAlgebra.scalarTensorBialgEquiv` identifies its
base change `K ⊗[k] k[G]` with `K[G]` as a bialgebra. This file records the corresponding
calculation on functors of points: if `A` is a commutative `K`-algebra, then the `A`-valued
points of the base-changed Hopf algebra are still the character group `G →* Aˣ`.

The construction is the composition of two existing Tau Ceti equivalences:
`AlgHom.baseChangePointsMulEquiv`, which identifies points of `K ⊗[k] k[G]` with
`k`-algebra maps out of `k[G]`, and `DiagonalizableGroup.pointsMulEquiv`, which identifies
those maps with characters. The lemmas here spell out the values on the group-like generators
`1 ⊗ single g 1`, the inverse map, and compatibility with the contravariant functoriality
in `G`.

## Main declarations

* `TauCeti.DiagonalizableGroup.baseChangePointsMulEquiv`: the multiplicative equivalence
  from base-changed points of `D(G)` to the character group `G →* Aˣ`.
* `TauCeti.DiagonalizableGroup.baseChangeCoordinateRingIso`: base change of the finite-type
  coordinate Hopf algebra of `D(G)` is the corresponding coordinate Hopf algebra over the new
  base.
* `TauCeti.DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso`: the same isomorphism read in
  `CommHopfAlgCat`.
* `TauCeti.DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso_hom_apply`: its forward map is
  the scalar-tensor bialgebra equivalence.
* `TauCeti.DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso_hom_naturality`: it is natural
  in the character group.
* `TauCeti.DiagonalizableGroup.baseChangeTowerIso_inv_comp_baseChangeMap_comp_hom_one_tmul`: the
  coefficients of the scalar extension to `K` of a morphism `D(G)_A → (Spec H)_A`.
* `TauCeti.DiagonalizableGroup.kerOfSurjective_baseChangeMap_comp_hom`: the base change of a closed
  immersion of a diagonalizable group, read in standard coordinates, is cut out by the base change
  of its defining ideal.
* `TauCeti.DiagonalizableGroup.baseChangePointsMulEquiv_apply_coe`: the equivalence reads a
  point by evaluating it on `1 ⊗ single g 1`.
* `TauCeti.DiagonalizableGroup.baseChangePointsMulEquiv_mapDomain_scalarTensorBialgEquiv`:
  the coordinate-ring and points-level base-change equivalences agree.
* `TauCeti.DiagonalizableGroup.baseChangePointsMulEquiv_mapDomain`: under a homomorphism
  `G →* G'`, the base-changed points map is precomposition of characters.
* `TauCeti.DiagonalizableGroup.baseChangePointsMulEquiv_pointsBaseChange`: the character of the
  base change of a `k`-point is its character followed by `kˣ → Kˣ`.

## References

The group-algebra Hopf structure and `MonoidAlgebra.mapDomainBialgHom` are Mathlib's
`Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra` and
`Mathlib.RingTheory.Bialgebra.MonoidAlgebra`. The base-change equivalence and the
diagonalizable-group points calculation are Tau Ceti's
`TauCeti.AlgHom.baseChangePointsMulEquiv` and
`TauCeti.DiagonalizableGroup.pointsMulEquiv`.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti

universe u v w w'

namespace DiagonalizableGroup

variable {k : Type u} {K : Type v} {A : Type w} {G : Type w'}
variable [CommSemiring k] [CommSemiring K] [CommSemiring A]
variable [Algebra k K] [Algebra K A] [Algebra k A] [IsScalarTower k K A]
variable [CommGroup G]

/-- **The coordinate Hopf algebra of a finite-type diagonalizable group commutes with base
change.** This is the bundled form of `MonoidAlgebra.scalarTensorBialgEquiv` for a finitely
generated commutative group `G`:

```text
K ⊗[k] k[G] ≅ K[G].
```

It is an abbreviation so that `MonoidAlgebra.scalarTensorBialgEquiv_tmul` and
`MonoidAlgebra.scalarTensorBialgEquiv_symm_single` apply directly to its forward and inverse maps,
without duplicating their statements at this bundling layer.
-/
noncomputable abbrev baseChangeCoordinateRingIso
    (k : Type u) (K : Type v) [CommRing k] [CommRing K] [Algebra k K]
    (G : FGCommGrpCat.{u}) :
    FiniteTypeCommHopfAlgCat.baseChange (K := K) (coordinateRing k G) ≅
      coordinateRing K G :=
  ObjectProperty.isoMk _ <|
    _root_.CommHopfAlgCat.isoMk (MonoidAlgebra.scalarTensorBialgEquiv k K (G := G))

/-- The `CommHopfAlgCat`-level form of `baseChangeCoordinateRingIso`, obtained by forgetting the
finite-type property. It is the isomorphism `K ⊗[k] k[G] ≅ K[G]` of commutative Hopf algebras. -/
noncomputable abbrev baseChangeCoordinateHopfAlgebraIso
    (k : Type u) (K : Type v) [CommRing k] [CommRing K] [Algebra k K]
    (G : FGCommGrpCat.{u}) :
    CommHopfAlgCat.baseChange (K := K) (coordinateRing k G).obj ≅
      (coordinateRing K G).obj :=
  (ObjectProperty.ι _).mapIso (baseChangeCoordinateRingIso k K G)

/-- The forward map of the categorical coordinate-ring base-change isomorphism is the
scalar-tensor bialgebra equivalence.

This is the interface lemma for crossing the two bundling layers: forgetting the finite-type
property leaves the underlying morphism untouched, so the underlying bialgebra map of
`baseChangeCoordinateHopfAlgebraIso` is the one packaged by `CommHopfAlgCat.isoMk`. -/
-- Not `@[simp]`: `simp` rewrites the left-hand side through `Functor.mapIso_hom` and
-- `ObjectProperty.ι_map` into the `baseChangeCoordinateRingIso` spelling, so this equation is
-- stated for `rw` in goals phrased with the `CommHopfAlgCat`-level isomorphism.
theorem baseChangeCoordinateHopfAlgebraIso_hom_apply
    (k : Type u) (K : Type v) [CommRing k] [CommRing K] [Algebra k K]
    (G : FGCommGrpCat.{u}) (x : K ⊗[k] MonoidAlgebra k G) :
    (baseChangeCoordinateHopfAlgebraIso k K G).hom.hom x =
      MonoidAlgebra.scalarTensorBialgEquiv k K x :=
  rfl

/-- The isomorphism `K ⊗[k] k[G] ≅ K[G]` is natural in `G`: it intertwines the scalar extension
of the coordinate map `k[G] → k[H]` induced by `G ⟶ H` with the coordinate map `K[G] → K[H]`. -/
@[reassoc]
theorem baseChangeCoordinateHopfAlgebraIso_hom_naturality
    (k : Type u) (K : Type v) [CommRing k] [CommRing K] [Algebra k K]
    {G H : FGCommGrpCat.{u}} (f : G ⟶ H) :
    CommHopfAlgCat.baseChangeMap (K := K) (coordinateMap k f).hom ≫
        (baseChangeCoordinateHopfAlgebraIso k K H).hom =
      (baseChangeCoordinateHopfAlgebraIso k K G).hom ≫ (coordinateMap K f).hom := by
  ext x : 2
  simp only [_root_.CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_baseChangeMap,
    toBialgHom_coordinateMap, BialgHom.comp_apply]
  -- `simp` does not use the comparison-isomorphism lemma on this goal, so rewrite with it.
  rw [baseChangeCoordinateHopfAlgebraIso_hom_apply, baseChangeCoordinateHopfAlgebraIso_hom_apply]
  simpa using (DFunLike.congr_fun
    (MonoidAlgebra.mapDomainBialgHom_comp_scalarTensorBialgEquiv k K f.hom.hom) x).symm

/-- The scalar extension to `K` of a morphism `D(G)_A → (Spec H)_A` has as coefficients the images
in `K` of the coefficients of this morphism. -/
theorem baseChangeTowerIso_inv_comp_baseChangeMap_comp_hom_one_tmul {k A K : Type u} [CommRing k]
    [CommRing A] [CommRing K] [Algebra k A] [Algebra k K] [Algebra A K] [IsScalarTower k A K]
    {H : _root_.CommHopfAlgCat.{u} k} {G : FGCommGrpCat.{u}}
    (φA : CommHopfAlgCat.baseChange (K := A) H ⟶ (coordinateRing A G).obj) (h : H) :
    ((CommHopfAlgCat.baseChangeTowerIso (E := A) k K H).inv ≫
      CommHopfAlgCat.baseChangeMap (K := K) φA ≫
        (baseChangeCoordinateHopfAlgebraIso A K G).hom).hom (1 ⊗ₜ h) =
      MonoidAlgebra.mapAlgHom G (IsScalarTower.toAlgHom k A K) (φA.hom (1 ⊗ₜ h)) := by
  simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
  rw [CommHopfAlgCat.baseChangeTowerIso_inv_apply, CommHopfAlgCat.baseChangeMap_apply_tmul,
    baseChangeCoordinateHopfAlgebraIso_hom_apply, MonoidAlgebra.scalarTensorBialgEquiv_tmul,
    one_smul]
  ext x
  simp

section ClosedImmersion

variable {R : Type u} (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
  {H : _root_.CommHopfAlgCat.{u} R} {G : FGCommGrpCat.{u}} (π : H ⟶ (coordinateRing R G).obj)

/-- The base change of a closed immersion `D(G) → Spec H`, read in the standard coordinates of
`D(G)` over `S`, is a closed immersion. -/
theorem baseChangeMap_comp_hom_surjective (hπ : Function.Surjective π.hom) :
    Function.Surjective (CommHopfAlgCat.baseChangeMap (K := S) π ≫
      (baseChangeCoordinateHopfAlgebraIso R S G).hom).hom := by
  simpa only [Iso.refl_hom, Category.id_comp] using
    _root_.CommHopfAlgCat.baseChangeMap_surjective_of_iso (K := S) π hπ (Iso.refl _)
      (baseChangeCoordinateHopfAlgebraIso R S G)

/-- The base change of a closed immersion `D(G) → Spec H`, read in the standard coordinates of
`D(G)` over `S`, is cut out by the base change of the defining ideal. -/
theorem kerOfSurjective_baseChangeMap_comp_hom (hπ : Function.Surjective π.hom)
    (hS : Function.Surjective (CommHopfAlgCat.baseChangeMap (K := S) π ≫
      (baseChangeCoordinateHopfAlgebraIso R S G).hom).hom) :
    HopfIdeal.kerOfSurjective _ hS =
      CommHopfAlgCat.baseChangeHopfIdeal (K := S) (HopfIdeal.kerOfSurjective π.hom hπ) :=
  ((HopfIdeal.map_id _).symm.trans
    (CommHopfAlgCat.map_baseChangeHopfIdeal_kerOfSurjective (Iso.refl _)
      (baseChangeCoordinateHopfAlgebraIso R S G) hπ hS
      (by rw [Iso.refl_inv, Category.id_comp]))).symm

/-- The base change of a homomorphism `D(G) → Spec H`, read in the standard coordinates of `D(G)`
over `S`, restricts `1 ⊗ h` to the restriction of `h`, with coefficients mapped along `R → S`. -/
theorem baseChangeMap_comp_hom_one_tmul (h : H) :
    (CommHopfAlgCat.baseChangeMap (K := S) π ≫
      (baseChangeCoordinateHopfAlgebraIso R S G).hom).hom (1 ⊗ₜ h) =
        MonoidAlgebra.mapAlgHom _ (Algebra.ofId R S) (π.hom h) := by
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply, CommHopfAlgCat.baseChangeMap_apply_tmul,
    baseChangeCoordinateHopfAlgebraIso_hom_apply, MonoidAlgebra.scalarTensorBialgEquiv_tmul,
    one_smul]

end ClosedImmersion

/-- The `A`-points of the base change `K ⊗[k] k[G]` of the diagonalizable group `D(G)` are
the character group `G →* Aˣ`.

The source is the convolution group of `K`-algebra maps out of the base-changed Hopf algebra.
The target is the ordinary pointwise-multiplication group of characters. -/
@[expose] noncomputable def baseChangePointsMulEquiv :
    WithConv (K ⊗[k] MonoidAlgebra k G →ₐ[K] A) ≃* (G →* Aˣ) :=
  (AlgHom.baseChangePointsMulEquiv (k := k) (K := K)
      (A := MonoidAlgebra k G) (R := A)).symm.trans
    (pointsMulEquiv (R := k) (A := A) (G := G))

/-- Applying `baseChangePointsMulEquiv` first restricts a base-changed point along
`g ↦ 1 ⊗ single g 1`, then reads off its character. -/
@[simp]
theorem baseChangePointsMulEquiv_apply
    (f : WithConv (K ⊗[k] MonoidAlgebra k G →ₐ[K] A)) :
    baseChangePointsMulEquiv f =
      charOfPoint
        (((AlgHom.baseChangePointsMulEquiv (k := k) (K := K)
          (A := MonoidAlgebra k G) (R := A)).symm f).ofConv) :=
  rfl

/-- The base-changed diagonalizable-points equivalence reads a point by evaluating it on the
base-changed group-like element `1 ⊗ single g 1`. -/
@[simp]
theorem baseChangePointsMulEquiv_apply_coe
    (f : WithConv (K ⊗[k] MonoidAlgebra k G →ₐ[K] A)) (g : G) :
    (baseChangePointsMulEquiv f g : A) =
      f.ofConv (1 ⊗ₜ[k] MonoidAlgebra.single g (1 : k)) := by
  rw [baseChangePointsMulEquiv_apply, charOfPoint_apply_coe,
    AlgHom.baseChangePointsMulEquiv_symm_apply]

/-- The inverse base-changed diagonalizable-points equivalence extends a character after
base change. On a pure tensor it sends `s ⊗ single g r` to `s • (r • χ g)`. -/
@[simp]
theorem baseChangePointsMulEquiv_symm_apply_tmul_single (χ : G →* Aˣ) (s : K)
    (g : G) (r : k) :
    ((baseChangePointsMulEquiv (k := k) (K := K) (A := A) (G := G)).symm χ).ofConv
        (s ⊗ₜ[k] MonoidAlgebra.single g r) =
      s • (r • (χ g : A)) := by
  simp [baseChangePointsMulEquiv, DiagonalizableGroup.pointsMulEquiv_symm_apply,
    DiagonalizableGroup.point_single]

/-- The inverse base-changed diagonalizable-points equivalence takes `1 ⊗ single g 1` to the
value of the character at `g`. -/
theorem baseChangePointsMulEquiv_symm_apply_single_one (χ : G →* Aˣ) (g : G) :
    ((baseChangePointsMulEquiv (k := k) (K := K) (A := A) (G := G)).symm χ).ofConv
        (1 ⊗ₜ[k] MonoidAlgebra.single g (1 : k)) =
      (χ g : A) := by
  rw [baseChangePointsMulEquiv_symm_apply_tmul_single]
  simp

/-- The coordinate-ring and functor-of-points base-change identifications agree. A point of
`K[G]`, restricted along `K ⊗[k] k[G] ≃ₐc[K] K[G]`, gives the same character under
`baseChangePointsMulEquiv` as it does under the ordinary `pointsMulEquiv` over `K`. -/
theorem baseChangePointsMulEquiv_mapDomain_scalarTensorBialgEquiv
    (f : WithConv (MonoidAlgebra K G →ₐ[K] A)) :
    baseChangePointsMulEquiv (k := k) (K := K) (A := A) (G := G)
        (BialgHom.mapDomain (A := A)
          (MonoidAlgebra.scalarTensorBialgEquiv k K (G := G)).toBialgHom f) =
      pointsMulEquiv (R := K) (A := A) (G := G) f := by
  ext g
  simp

section MapDomain

variable {G' : Type*} [CommGroup G']

/-- Under base change, the points map induced contravariantly by `φ : G →* G'` is
precomposition of characters by `φ`. -/
theorem baseChangePointsMulEquiv_mapDomain (φ : G →* G')
    (f : WithConv (K ⊗[k] MonoidAlgebra k G' →ₐ[K] A)) :
    baseChangePointsMulEquiv
        (BialgHom.mapDomain (A := A)
          (_root_.Bialgebra.TensorProduct.map (_root_.BialgHom.id K K)
            (MonoidAlgebra.mapDomainBialgHom k φ)) f) =
      (baseChangePointsMulEquiv (k := k) (K := K) (A := A) (G := G') f).comp φ := by
  ext g
  simp only [baseChangePointsMulEquiv_apply_coe, MonoidHom.comp_apply,
    BialgHom.mapDomain_apply_apply, _root_.Bialgebra.TensorProduct.map_tmul,
    _root_.BialgHom.id_apply, MonoidAlgebra.mapDomainBialgHom,
    _root_.BialgHom.ofAlgHom_apply, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.mapDomain_single]

/-- Mapping the base-changed point attached to a character is precomposition of that character
by the homomorphism of character groups. -/
theorem mapDomain_baseChangePointsMulEquiv_symm_apply (φ : G →* G') (χ : G' →* Aˣ) :
    BialgHom.mapDomain (A := A)
        (_root_.Bialgebra.TensorProduct.map (_root_.BialgHom.id K K)
          (MonoidAlgebra.mapDomainBialgHom k φ))
        ((baseChangePointsMulEquiv (k := k) (K := K) (A := A) (G := G')).symm χ) =
      (baseChangePointsMulEquiv (k := k) (K := K) (A := A) (G := G)).symm (χ.comp φ) := by
  apply (baseChangePointsMulEquiv (k := k) (K := K) (A := A) (G := G)).injective
  rw [baseChangePointsMulEquiv_mapDomain]
  simp

end MapDomain

section PointsBaseChange

variable {k K : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]

/-- The character of the base change of a `k`-point of `k[G]` is the character of that point
followed by `kˣ → Kˣ`. -/
-- Not `@[simp]`: `baseChangePointsMulEquiv_apply` already rewrites the left-hand side, so it is not
-- in simp normal form.
theorem baseChangePointsMulEquiv_pointsBaseChange (f : WithConv (MonoidAlgebra k G →ₐ[k] k)) :
    baseChangePointsMulEquiv (AlgHom.pointsBaseChange (k := k) (A := MonoidAlgebra k G) K f) =
      (Units.map (algebraMap k K : k →* K)).comp (pointsMulEquiv f) := by
  ext g
  simp [pointsMulEquiv_apply]

end PointsBaseChange

end DiagonalizableGroup

end TauCeti
