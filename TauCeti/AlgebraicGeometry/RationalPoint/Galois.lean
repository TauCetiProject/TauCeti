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

section Coordinates

variable {R L : Type u} [CommRing R] [Field L] [Algebra R L] (X : Over (Spec (.of R)))

/-- **A field-valued point has finitely many coordinates.** For a point `x` with values in `L` of
a scheme locally of finite type over `R`, there is a finite set of elements of `L` such that the
image of `x` under a homomorphism of `R`-algebras `f : L → M` depends only on the values of `f` on
that set. -/
theorem exists_finset_specOverMap_comp_eq [LocallyOfFiniteType X.hom]
    (x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R L))) ⟶ X) :
    ∃ s : Finset L, ∀ {M : Type u} [CommRing M] [Algebra R M] (f g : L →ₐ[R] M),
      (∀ a ∈ s, f a = g a) → TauCeti.AlgebraicGeometry.specOverMap f ≫ x =
        TauCeti.AlgebraicGeometry.specOverMap g ≫ x := by
  classical
  -- The point factors through `Spec A` for a finitely generated `R`-algebra `A`, and a
  -- homomorphism out of `L` is determined on `A` by the images of finitely many generators.
  obtain ⟨A, _, _, hA, φ, i, -, hfactor⟩ := exists_finiteType_spec_map_comp_eq X x
  obtain ⟨generators, hgen⟩ := hA.out
  refine ⟨generators.image φ, fun f g hfg ↦ Over.OverMorphism.ext ?_⟩
  have h : f.comp φ = g.comp φ :=
    AlgHom.ext_of_adjoin_eq_top hgen fun a ha ↦ hfg (φ a) (Finset.mem_image_of_mem φ ha)
  have h' : f.toRingHom.comp φ.toRingHom = g.toRingHom.comp φ.toRingHom :=
    congrArg AlgHom.toRingHom h
  simp only [Over.comp_left, TauCeti.AlgebraicGeometry.specOverMap_left, ← hfactor,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h']

end Coordinates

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
    simp only [Over.comp_left, TauCeti.AlgebraicGeometry.specOverMap_left] at h
    exact h.trans ((congrArg (· ≫ x.left) (Spec.map_id _)).trans (Category.id_comp _))
  rw [mul_smul, hτx]

end Krull

end CategoryTheory.Over
