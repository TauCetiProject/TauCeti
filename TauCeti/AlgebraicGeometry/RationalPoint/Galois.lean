/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.Scheme.OverPoints
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Normal.Closure
import TauCeti.Topology.Algebra.GroupAction.Discrete
import TauCeti.AlgebraicGeometry.Morphisms.Epi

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
`IsLocallyConstant.of_mul_eq_of_fixes`. If the scheme is moreover locally quasi-finite, then the
extension need not be algebraic
(`CategoryTheory.Over.isLocallyConstant_pointGaloisAction_of_locallyQuasiFinite`). For a normal
extension, the finitely many coordinates lie in a finite normal subextension, so the point is
defined over it
(`CategoryTheory.Over.exists_finiteDimensional_normal_specOverMap_val_comp_eq`).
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

/-- **Equivariance in the value algebra.** For a homomorphism `φ : L → M` of `K`-algebras that
intertwines the automorphisms `σ` of `L` and `τ` of `M`, the map from the `L`-valued to the
`M`-valued points of `X` intertwines the actions of `σ` and `τ`. -/
theorem specOverMap_comp_smul_of_comp_eq {M : Type u} [CommRing M] [Algebra K M] {φ : L →ₐ[K] M}
    {σ : L ≃ₐ[K] L} {τ : M ≃ₐ[K] M} (h : φ.comp (σ : L →ₐ[K] L) = (τ : M →ₐ[K] M).comp φ)
    (x : AlgPoints X L) :
    TauCeti.AlgebraicGeometry.specOverMap φ ≫ (σ • x) =
      τ • (TauCeti.AlgebraicGeometry.specOverMap φ ≫ x) := by
  have h' : (φ : L →+* M).comp (σ : L →+* L) = (τ : M →+* M).comp (φ : L →+* M) :=
    RingHom.ext fun a ↦ DFunLike.congr_fun h a
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left, pointGaloisAction_smul_left, pointGaloisAction_smul_left, Over.comp_left,
    TauCeti.AlgebraicGeometry.specOverMap_left, AlgHom.toRingHom_eq_coe, ← Spec.map_comp_assoc,
    ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, h']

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

/-- The identity of `X` gives the identity map of points. -/
@[simp]
theorem algPointsMap_id : algPointsMap L (𝟙 X) = MulActionHom.id (L ≃ₐ[K] L) :=
  MulActionHom.ext fun x ↦ by simp

variable {X} in
/-- A composite of morphisms gives the composite of the maps of points. -/
@[simp]
theorem algPointsMap_comp {Y Z : Over (Spec (.of K))} (f : X ⟶ Y) (g : Y ⟶ Z) :
    algPointsMap L (f ≫ g) = (algPointsMap L g).comp (algPointsMap L f) :=
  MulActionHom.ext fun x ↦ by simp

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

/-- The orbit map `σ ↦ σ • x` of a point of a scheme over a field is locally constant for the Krull
topology if the scheme is locally of finite type and locally quasi-finite, for example finite. The
point may take values in any extension `L`, which need not be algebraic: the coordinates of the
point are algebraic over `K`. -/
theorem isLocallyConstant_pointGaloisAction_of_locallyQuasiFinite [LocallyOfFiniteType X.hom]
    [LocallyQuasiFinite X.hom] (x : AlgPoints X L) :
    IsLocallyConstant fun σ : L ≃ₐ[K] L ↦ σ • x := by
  -- the point factors through the spectrum of a quasi-finite, hence finite, `K`-algebra `A`
  obtain ⟨A, _, _, _, φ, f, _, hf, hx⟩ := exists_finiteType_spec_map_comp_eq X x
  have : LocallyQuasiFinite (Spec.map (CommRingCat.ofHom (algebraMap K A))) := hf ▸ inferInstance
  have : Algebra.QuasiFinite K A :=
    RingHom.quasiFinite_algebraMap.1
      ((HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)).1 this)
  have : Module.Finite K A := .of_quasiFinite
  refine TauCeti.isLocallyConstant_smul_of_isOpen_stabilizer <|
    Subgroup.isOpen_mono (fun τ hτ ↦ ?_) φ.stabilizer_isOpen
  rw [MulAction.mem_stabilizer_iff] at hτ ⊢
  have h : (τ : L →+* L).comp φ.toRingHom = φ.toRingHom := RingHom.ext fun a ↦ by
    simpa using DFunLike.congr_fun hτ a
  apply Over.OverMorphism.ext
  rw [pointGaloisAction_smul_left, ← hx, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, h]

open TauCeti.AlgebraicGeometry in
/-- **Points over a normal extension are defined over a finite normal subextension.** If `L` is a
normal extension of the field `K` and `X` is locally of finite type over `K`, every `L`-valued point
of `X` is the image of a point over an intermediate field `M` that is finite and normal over `K`. -/
theorem exists_finiteDimensional_normal_specOverMap_val_comp_eq [LocallyOfFiniteType X.hom]
    [Normal K L] (x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⟶ X) :
    ∃ M : IntermediateField K L, FiniteDimensional K M ∧ Normal K M ∧
      ∃ y : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K M))) ⟶ X,
        specOverMap M.val ≫ y = x := by
  -- the point factors through the spectrum of a finitely generated algebra `R`
  obtain ⟨R, _, _, hR, φ, f, -, -, hf⟩ := exists_finiteType_spec_map_comp_eq X x
  obtain ⟨t, ht⟩ := hR.out
  -- `M` is the normal closure of the field generated by the images of the generators of `R`
  set E := IntermediateField.adjoin K (φ '' (t : Set R))
  have : Finite (φ '' (t : Set R)) := (t.finite_toSet.image φ).to_subtype
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun x _ ↦
    Algebra.IsIntegral.isIntegral x
  set M := IntermediateField.normalClosure K E L
  have hEM : E ≤ M := IntermediateField.le_normalClosure E
  have hφ (a : R) : φ a ∈ M := by
    have h : Algebra.adjoin K (t : Set R) ≤ E.toSubalgebra.comap φ :=
      Algebra.adjoin_le fun b hb ↦ IntermediateField.subset_adjoin K _ (Set.mem_image_of_mem φ hb)
    exact hEM (h (by rw [ht]; exact Algebra.mem_top))
  let φM : R →ₐ[K] M := φ.codRestrict M.toSubalgebra hφ
  have hφM : M.val.toRingHom.comp φM.toRingHom = φ.toRingHom :=
    RingHom.ext fun a ↦ AlgHom.coe_codRestrict φ M.toSubalgebra hφ a
  let q : Spec (.of M) ⟶ X.left := Spec.map (CommRingCat.ofHom φM.toRingHom) ≫ f
  have hq : Spec.map (CommRingCat.ofHom M.val.toRingHom) ≫ q = x.left := by
    rw [← hf, ← hφM, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  -- `q` is a morphism over `Spec K`, since `Spec L ⟶ Spec M` is an epimorphism
  have hqK : q ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap K M)) := by
    rw [← cancel_epi (Spec.map (CommRingCat.ofHom M.val.toRingHom)), ← Category.assoc, hq,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine (Over.w x).trans (congrArg (fun g : K →+* L ↦ Spec.map (CommRingCat.ofHom g)) ?_)
    exact RingHom.ext fun x ↦ (M.val.commutes x).symm
  exact ⟨M, inferInstance, inferInstance, Over.homMk q hqK, Over.OverMorphism.ext <| by
    rw [Over.comp_left, specOverMap_left]; exact hq⟩

end Krull

end CategoryTheory.Over
