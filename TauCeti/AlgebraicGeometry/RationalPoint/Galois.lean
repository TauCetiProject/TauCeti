/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.FieldTheory.KrullTopology
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec

/-!
# Galois action on field-valued points

An automorphism of a `K`-algebra `L` acts on the `L`-valued points of a scheme over `K` by
precomposition with its spectrum morphism. The two contravariances give a left action, by monoid
homomorphisms on the points of a monoid object. When `L/K` is a field extension this is the
Galois action on field-valued points.

The set of `L`-valued points of `X` is `CategoryTheory.Over.AlgPoints X L`. A morphism `X ⟶ Y` over
`K` gives an equivariant map of points (`CategoryTheory.Over.algPointsMap`), and a homomorphism
`L → M` gives a map from the `L`-valued to the `M`-valued points, which is equivariant for
automorphisms of `L` and `M` that it intertwines
(`CategoryTheory.Over.specOverMap_comp_smul_of_comp_eq`).

For a scheme locally of finite type and an algebraic extension, every point has a locally
constant orbit map for the Krull topology: on an affine neighbourhood it is determined by
finitely many coordinates in `L` (`CategoryTheory.Over.exists_finset_specOverMap_comp_eq`). The
affine neighbourhood comes from
`CategoryTheory.Over.exists_finiteType_spec_map_comp_eq`, and local constancy uses
`IsLocallyConstant.of_mul_eq_of_fixes`.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace CategoryTheory.Over

/-- The `L`-valued points of a scheme `X` over `K`, for a commutative `K`-algebra `L`: the morphisms
`Spec L ⟶ X` over `K`. -/
abbrev AlgPoints {K : Type u} [CommRing K] (X : Over (Spec (.of K))) (L : Type u) [CommRing L]
    [Algebra K L] : Type u :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⟶ X

section Action

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L] (X : Over (Spec (.of K)))

/-- The action of the `K`-algebra automorphisms of `L` on the `L`-valued points of a scheme
over `K`; for a field extension `L/K` this is the Galois action. -/
noncomputable scoped instance pointGaloisAction :
    MulAction (L ≃ₐ[K] L) (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⟶ X) where
  smul σ x := (algSpec (.of K)).map (CommAlgCat.ofHom σ.toAlgHom).op ≫ x
  one_smul x := by
    have h : CommAlgCat.ofHom ((1 : L ≃ₐ[K] L).toAlgHom) = 𝟙 (CommAlgCat.of K L) := by
      ext a
      rfl
    -- Expose scalar multiplication while constructing the instance.
    change (algSpec (.of K)).map (CommAlgCat.ofHom ((1 : L ≃ₐ[K] L).toAlgHom)).op ≫ x = x
    simp only [h, op_id, Functor.map_id]
    exact Category.id_comp x
  mul_smul σ τ x := by
    -- The two precompositions compose in the opposite order from the field automorphisms.
    have h : CommAlgCat.ofHom (σ * τ).toAlgHom =
        CommAlgCat.ofHom τ.toAlgHom ≫ CommAlgCat.ofHom σ.toAlgHom := by
      ext a
      rfl
    -- Expose the precomposition maps in the scalar action under construction.
    change (algSpec (.of K)).map (CommAlgCat.ofHom (σ * τ).toAlgHom).op ≫ x =
      (algSpec (.of K)).map (CommAlgCat.ofHom σ.toAlgHom).op ≫
        (algSpec (.of K)).map (CommAlgCat.ofHom τ.toAlgHom).op ≫ x
    rw [h, op_comp, Functor.map_comp]
    exact Category.assoc _ _ x

/-- The Galois action precomposes a point with the spectrum of the `K`-algebra
automorphism `σ`. -/
theorem pointGaloisAction_smul (σ : L ≃ₐ[K] L)
    (x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⟶ X) :
    σ • x = (algSpec (.of K)).map (CommAlgCat.ofHom σ.toAlgHom).op ≫ x :=
  (rfl)

/-- On underlying scheme morphisms, the Galois action precomposes with `Spec σ`. -/
@[simp]
theorem pointGaloisAction_smul_left (σ : L ≃ₐ[K] L)
    (x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⟶ X) :
    (σ • x).left = Spec.map (CommRingCat.ofHom (σ : L →+* L)) ≫ x.left := by
  rw [pointGaloisAction_smul]
  -- The source of `x` is `algSpec` of `L` by definition: its structure morphism is the spectrum
  -- of `algebraMap K L` (`algSpec_obj_hom`), so `x` composes in `Over` after `algSpec` of `σ`.
  -- The final `rfl` only identifies `Spec L` with the underlying scheme of `algSpec` of `L`.
  refine (Over.comp_left (b := (algSpec (.of K)).obj (.op (.of K L))) (c := X)
    ((algSpec (.of K)).map (CommAlgCat.ofHom σ.toAlgHom).op) x).trans ?_
  rw [TauCeti.algSpec_map_left_ofAlgHom, AlgEquiv.toAlgHom_toRingHom]
  rfl

/-- The Galois action commutes with postcomposition by a morphism of schemes over `K`. -/
@[simp]
theorem pointGaloisAction_smul_comp {Y : Over (Spec (.of K))} (σ : L ≃ₐ[K] L)
    (x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⟶ X) (f : X ⟶ Y) :
    (σ • x) ≫ f = σ • (x ≫ f) := by
  rw [pointGaloisAction_smul, pointGaloisAction_smul]
  exact Category.assoc _ _ _

/-- The Galois action precomposes a point with the morphism `specOverMap σ` over `K`. -/
theorem pointGaloisAction_smul_eq_specOverMap_comp (σ : L ≃ₐ[K] L) (x : AlgPoints X L) :
    σ • x = TauCeti.AlgebraicGeometry.specOverMap (σ : L →ₐ[K] L) ≫ x :=
  Over.OverMorphism.ext <| by simp

/-- **Equivariance in the value algebra.** For a homomorphism `φ : L → M` of `K`-algebras that
intertwines the automorphisms `σ` of `L` and `τ` of `M`, the map from the `L`-valued to the
`M`-valued points of `X` intertwines the actions of `σ` and `τ`. -/
theorem specOverMap_comp_smul_of_comp_eq {M : Type u} [CommRing M] [Algebra K M] {φ : L →ₐ[K] M}
    {σ : L ≃ₐ[K] L} {τ : M ≃ₐ[K] M} (h : φ.comp (σ : L →ₐ[K] L) = (τ : M →ₐ[K] M).comp φ)
    (x : AlgPoints X L) :
    TauCeti.AlgebraicGeometry.specOverMap φ ≫ (σ • x) =
      τ • (TauCeti.AlgebraicGeometry.specOverMap φ ≫ x) := by
  rw [pointGaloisAction_smul_eq_specOverMap_comp, pointGaloisAction_smul_eq_specOverMap_comp,
    ← Category.assoc, ← Category.assoc, ← TauCeti.AlgebraicGeometry.specOverMap_comp,
    ← TauCeti.AlgebraicGeometry.specOverMap_comp, h]

variable (L) {X} in
/-- The equivariant map from the `L`-valued points of `X` to those of `Y` given by a morphism
`f : X ⟶ Y` over `K`. -/
noncomputable def algPointsMap {Y : Over (Spec (.of K))} (f : X ⟶ Y) :
    AlgPoints X L →[L ≃ₐ[K] L] AlgPoints Y L where
  toFun x := x ≫ f
  map_smul' σ x := pointGaloisAction_smul_comp X σ x f

variable {X} in
/-- The map `algPointsMap L f` is composition with `f`. -/
@[simp]
theorem algPointsMap_apply {Y : Over (Spec (.of K))} (f : X ⟶ Y) (x : AlgPoints X L) :
    algPointsMap L f x = x ≫ f :=
  (rfl)

open scoped MonObj in
/-- For a monoid object over `K`, the action on `L`-valued points is by monoid
homomorphisms, since precomposition preserves the pointwise product. -/
noncomputable scoped instance pointGaloisMulDistribMulAction [MonObj X] :
    MulDistribMulAction (L ≃ₐ[K] L) (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⟶ X)
    where
  __ := pointGaloisAction X
  smul_mul _ := MonObj.comp_mul _
  smul_one _ := MonObj.comp_one _

end Action

section Krull

variable {K L : Type u} [Field K] [Field L] [Algebra K L] (X : Over (Spec (.of K)))

/-- The orbit map `σ ↦ σ • x` of a point of a scheme locally of finite type over a field is
locally constant for the Krull topology when the point takes values in an algebraic extension. -/
theorem isLocallyConstant_pointGaloisAction [LocallyOfFiniteType X.hom]
    [Algebra.IsIntegral K L]
    (x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⟶ X) :
    IsLocallyConstant fun σ : L ≃ₐ[K] L ↦ σ • x := by
  obtain ⟨s, hs⟩ := exists_finset_specOverMap_comp_eq X x
  refine IsLocallyConstant.of_mul_eq_of_fixes s
    (fun a _ ↦ Algebra.IsIntegral.isIntegral a) fun σ τ hτ ↦ ?_
  have hτx : τ • x = x := by
    have h := congrArg Over.Hom.left (hs τ.toAlgHom (AlgHom.id K L) hτ)
    apply Over.OverMorphism.ext
    rw [pointGaloisAction_smul_left]
    rwa [TauCeti.AlgebraicGeometry.specOverMap_id, Category.id_comp, Over.comp_left,
      TauCeti.AlgebraicGeometry.specOverMap_left, AlgHom.toRingHom_eq_coe,
      AlgEquiv.toAlgHom_toRingHom] at h
  rw [mul_smul, hτx]

end Krull

end CategoryTheory.Over
