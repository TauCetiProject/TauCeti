/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.HomFromProjective.Functor
public import TauCeti.Algebra.Homology.DerivedCategory.Coproduct
public import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
public import TauCeti.Algebra.Category.ModuleCat.Forget.Corepresentable
public import TauCeti.Algebra.Category.ModuleCat.Generator
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Homology.DerivedCategory.Linear
import TauCeti.CategoryTheory.Linear.FullyFaithful

/-!
# The regular module generates the unbounded derived category

The regular module placed in degree zero has a coproduct-preserving additive Hom functor,
and its integer shifts detect zero objects of the unbounded derived category. More generally,
additive Hom from the regular module placed in degree `n` is the underlying abelian group
of `n`-th cohomology, naturally in the target complex.

For a target module concentrated in the same degree, evaluation at one identifies these
maps with elements of the module (`TauCeti.homSingleSelfEquiv`). This identification is
natural in the target module and linear over any commutative base ring over which the
given ring is an algebra.

The lifted comparison works with any chosen derived hom universe. When that universe agrees
with the module universe, it gives an unlifted comparison; the small-Hom derived category
supplied by `CategoryTheory.IsGrothendieckAbelian.hasDerivedCategory` is one such choice.
No commutativity, finiteness or boundedness is required.
The shift convention is cohomological: shifting `R[0]` by `-n` places it in degree `n`.

Over a commutative ring `A` and for `x` in `A`, the cohomology of `E` in degree `d` is `x`-power
torsion exactly when every map from the regular module placed in degree `d` to `E` is killed by a
power of `x` (`TauCeti.isTorsion'_homologyFunctor_obj_iff`).

This is the module case of compact generation in Stacks, Theorem 36.15.3 (Tag 09IS).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Functor ZeroObject DerivedCategory

universe w u

namespace TauCeti

section Single

open scoped ModuleCat.Algebra

variable (k : Type*) [CommRing k] (R : Type u) [Ring R] [Algebra k R]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] (M : ModuleCat.{u} R) (i : ℤ)

/-- Evaluation at one identifies maps from the free stalk to a stalk in the same degree
with elements of the target module, linearly over the base ring `k`. -/
def homSingleSelfEquiv :
    ((singleFunctor _ i).obj (ModuleCat.of R R) ⟶ (singleFunctor _ i).obj M) ≃ₗ[k] M :=
  ((singleFunctor _ i).homLinearEquiv k (ModuleCat.of R R) M).symm.trans
    (ModuleCat.homSelfLinearEquiv k M)

/-- On a stalk map, the equivalence evaluates the underlying module map at one. -/
@[simp]
lemma homSingleSelfEquiv_map (f : ModuleCat.of R R ⟶ M) :
    homSingleSelfEquiv k R M i ((singleFunctor _ i).map f) = f.hom 1 := by
  simp [homSingleSelfEquiv]

-- Match before simp reduces the carrier of an unbundled target to its underlying type.
variable {M} in
/-- Evaluation at one commutes with postcomposition by a stalk map. -/
@[simp↓]
lemma homSingleSelfEquiv_comp_map {N : ModuleCat.{u} R}
    (g : (singleFunctor _ i).obj (ModuleCat.of R R) ⟶ (singleFunctor _ i).obj M) (h : M ⟶ N) :
    homSingleSelfEquiv k R N i (g ≫ (singleFunctor _ i).map h) =
      h.hom (homSingleSelfEquiv k R M i g) := by
  obtain ⟨f, rfl⟩ := (singleFunctor _ i).map_surjective g
  rw [← Functor.map_comp, homSingleSelfEquiv_map, homSingleSelfEquiv_map, ModuleCat.hom_comp,
    LinearMap.comp_apply]

/-- The inverse takes an element to the stalk map sending one to that element. -/
@[simp]
lemma homSingleSelfEquiv_symm_apply (m : M) :
    (homSingleSelfEquiv k R M i).symm m =
      (singleFunctor _ i).map (ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)) := by
  apply (homSingleSelfEquiv k R M i).injective
  simp

variable (N : Type u) [AddCommGroup N] [Module R N]

-- For an unbundled target, simp reduces the carrier of ModuleCat.of R N to N
-- before matching the application of the equivalence or its inverse.
/-- Evaluation at one on a stalk map into the module with carrier `N`. -/
@[simp]
lemma homSingleSelfEquiv_map_of (f : ModuleCat.of R R ⟶ ModuleCat.of R N) :
    dsimp% homSingleSelfEquiv k R (ModuleCat.of R N) i ((singleFunctor _ i).map f) = f.hom 1 := by
  rw [homSingleSelfEquiv_map]

/-- An element of `N` gives the stalk map into `ModuleCat.of R N` with that value at one. -/
@[simp]
lemma homSingleSelfEquiv_symm_apply_of (m : N) :
    dsimp% (homSingleSelfEquiv k R (ModuleCat.of R N) i).symm m =
      (singleFunctor _ i).map (ModuleCat.ofHom (LinearMap.toSpanSingleton R N m)) := by
  rw [homSingleSelfEquiv_symm_apply]

/-- The stalk map sending one to the value of `g` at one is `g` itself. This also
simplifies composites in which the inverse evaluation has already been expanded. -/
@[simp]
lemma singleFunctor_map_ofHom_toSpanSingleton_homSingleSelfEquiv
    (g : (singleFunctor _ i).obj (ModuleCat.of R R) ⟶ (singleFunctor _ i).obj (ModuleCat.of R N)) :
    dsimp% (singleFunctor _ i).map (ModuleCat.ofHom
      (LinearMap.toSpanSingleton R N (homSingleSelfEquiv k R (ModuleCat.of R N) i g))) = g := by
  rw [← homSingleSelfEquiv_symm_apply_of k, LinearEquiv.symm_apply_apply]

end Single

variable (R : Type u) [Ring R]

section Lifted

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- Additive Hom from the regular stalk is cohomology, after lifting both abelian groups
into a common universe, for any chosen derived localization. -/
def derivedModuleCatPreadditiveCoyonedaRingLiftIso (n : ℤ) :
    preadditiveCoyoneda.obj (op ((singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R))) ⋙
        AddCommGrpCat.uliftFunctor.{u, w} ≅
      (homologyFunctor (ModuleCat.{u} R) n ⋙ forget₂ (ModuleCat R) AddCommGrpCat) ⋙
        AddCommGrpCat.uliftFunctor.{w, u} :=
  preadditiveCoyonedaSingleLiftIso (ModuleCat.of R R) n ≪≫
    isoWhiskerRight (isoWhiskerLeft _ (moduleCatPreadditiveCoyonedaRingIso R))
      AddCommGrpCat.uliftFunctor.{w, u}

/-- The lifted regular-stalk comparison evaluates the cohomology map at `1`. -/
@[simp]
lemma derivedModuleCatPreadditiveCoyonedaRingLiftIso_hom_app_apply (n : ℤ)
    (E : DerivedCategory (ModuleCat.{u} R))
    (f : ULift.{u} ((singleFunctor (ModuleCat R) n).obj (ModuleCat.of R R) ⟶ E)) :
    DFunLike.coe (F := ULift.{u} ((singleFunctor (ModuleCat R) n).obj (ModuleCat.of R R) ⟶ E) →+
      ULift.{w} ((homologyFunctor (ModuleCat R) n).obj E))
      ((derivedModuleCatPreadditiveCoyonedaRingLiftIso R n).hom.app E).hom f =
      ULift.up ((((singleFunctorCompHomologyFunctorIso (ModuleCat R) n).inv.app
        (ModuleCat.of R R)) ≫ (homologyFunctor (ModuleCat R) n).map f.down).hom (1 : R)) := by
  simp only [derivedModuleCatPreadditiveCoyonedaRingLiftIso, Iso.trans_hom, NatTrans.comp_app,
    isoWhiskerRight_hom, whiskerRight_app, isoWhiskerLeft_hom, whiskerLeft_app,
    AddCommGrpCat.uliftFunctor_map]
  -- Specify the bundled Hom types so the two component rules can rewrite without unfolding.
  change ULift.up (DFunLike.coe (F := (ModuleCat.of R R ⟶
      (homologyFunctor (ModuleCat R) n).obj E) →+ (homologyFunctor (ModuleCat R) n).obj E)
    ((moduleCatPreadditiveCoyonedaRingIso R).hom.app _).hom
      (DFunLike.coe (F := ULift.{u}
        ((singleFunctor (ModuleCat R) n).obj (ModuleCat.of R R) ⟶ E) →+
        ULift.{w} (ModuleCat.of R R ⟶ (homologyFunctor (ModuleCat R) n).obj E))
        ((preadditiveCoyonedaSingleLiftIso (ModuleCat.of R R) n).hom.app E).hom f).down) = _
  rw [preadditiveCoyonedaSingleLiftIso_hom_app_apply,
    ModuleCat.moduleCatPreadditiveCoyonedaRingIso_hom_app_apply]

/-- The inverse lifted regular-stalk comparison constructs a map from a cohomology class. -/
@[simp]
lemma derivedModuleCatPreadditiveCoyonedaRingLiftIso_inv_app_apply (n : ℤ)
    (E : DerivedCategory (ModuleCat.{u} R))
    (m : ULift.{w} ((homologyFunctor (ModuleCat R) n).obj E)) :
    DFunLike.coe (F := ULift.{w} ((homologyFunctor (ModuleCat R) n).obj E) →+
      ULift.{u} ((singleFunctor (ModuleCat R) n).obj (ModuleCat.of R R) ⟶ E))
      ((derivedModuleCatPreadditiveCoyonedaRingLiftIso R n).inv.app E).hom m =
      ULift.up ((homFromProjectiveSingleAddEquiv (ModuleCat.of R R) E n).symm
        (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ m.down))) := by
  simp only [derivedModuleCatPreadditiveCoyonedaRingLiftIso, Iso.trans_inv, NatTrans.comp_app,
    isoWhiskerRight_inv, whiskerRight_app, isoWhiskerLeft_inv, whiskerLeft_app,
    AddCommGrpCat.uliftFunctor_map]
  -- Give the inverse components their explicit Hom types for rewriting under implicit transparency.
  change DFunLike.coe (F := ULift.{w}
    (ModuleCat.of R R ⟶ (homologyFunctor (ModuleCat R) n).obj E) →+
    ULift.{u} ((singleFunctor (ModuleCat R) n).obj (ModuleCat.of R R) ⟶ E))
    ((preadditiveCoyonedaSingleLiftIso (ModuleCat.of R R) n).inv.app E).hom
      (ULift.up (DFunLike.coe (F := (homologyFunctor (ModuleCat R) n).obj E →+
        (ModuleCat.of R R ⟶ (homologyFunctor (ModuleCat R) n).obj E))
        ((moduleCatPreadditiveCoyonedaRingIso R).inv.app _).hom m.down)) = _
  rw [preadditiveCoyonedaSingleLiftIso_inv_app_apply,
    ModuleCat.moduleCatPreadditiveCoyonedaRingIso_inv_app_apply]

/-- Every small coproduct is preserved by additive Hom from the regular module placed in
any one degree, for any chosen derived localization. -/
instance preservesColimitsOfShape_preadditiveCoyoneda_ring (n : ℤ) (J : Type u) :
    PreservesColimitsOfShape (Discrete J)
      (preadditiveCoyoneda.obj
        (op ((singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)))) := by
  have := preservesColimitsOfShape_of_natIso (J := Discrete J)
    (derivedModuleCatPreadditiveCoyonedaRingLiftIso R n).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves _ AddCommGrpCat.uliftFunctor.{u, w}

end Lifted

section Torsion

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  {E : DerivedCategory (ModuleCat.{u} A)}

/-- If the cohomology of `E` in degree `d` is power torsion for `x`, every map from the
regular module placed in degree `d` to `E` is killed by a power of `x`. -/
theorem exists_pow_smul_eq_zero_single (x : A) (d : ℤ)
    (hE : Module.IsTorsion' ((homologyFunctor (ModuleCat A) d).obj E) (Submonoid.powers x))
    (a : (singleFunctor (ModuleCat A) d).obj (ModuleCat.of A A) ⟶ E) :
    ∃ k : ℕ, x ^ k • a = 0 := by
  let F := homologyFunctor (ModuleCat A) d
  let b := (singleFunctorCompHomologyFunctorIso (ModuleCat A) d).inv.app (ModuleCat.of A A)
  obtain ⟨k, hk⟩ := (Submodule.isTorsion'_powers_iff x).1 hE ((b ≫ F.map a).hom (1 : A))
  refine ⟨k, (homologyFunctor_map_bijective_of_projective (ModuleCat.of A A) E d).1 ?_⟩
  rw [F.map_smul, F.map_zero, ← cancel_epi b, comp_zero, Linear.comp_smul]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  rw [ModuleCat.hom_smul, ModuleCat.hom_zero, LinearMap.smul_apply, LinearMap.zero_apply]
  exact hk

/-- The cohomology of `E` in degree `d` is power torsion for `x` exactly when every map from the
regular module placed in degree `d` to `E` is killed by a power of `x`. -/
theorem isTorsion'_homologyFunctor_obj_iff (x : A) (d : ℤ) :
    Module.IsTorsion' ((homologyFunctor (ModuleCat A) d).obj E) (Submonoid.powers x) ↔
      ∀ a : (singleFunctor (ModuleCat A) d).obj (ModuleCat.of A A) ⟶ E, ∃ k : ℕ, x ^ k • a = 0 := by
  refine ⟨exists_pow_smul_eq_zero_single x d, fun h ↦ (Submodule.isTorsion'_powers_iff x).2
    fun m ↦ ?_⟩
  let F := homologyFunctor (ModuleCat A) d
  let e := (singleFunctorCompHomologyFunctorIso (ModuleCat A) d).app (ModuleCat.of A A)
  -- The class `m` is the image of `1` under the cohomology map of some `a`.
  obtain ⟨a, ha⟩ := (homologyFunctor_map_bijective_of_projective (ModuleCat.of A A) E d).2
    (e.hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton A _ m))
  obtain ⟨k, hk⟩ := h a
  refine ⟨k, ?_⟩
  have h₁ : e.inv ≫ F.map (x ^ k • a) =
      x ^ k • ModuleCat.ofHom (LinearMap.toSpanSingleton A _ m) := by
    rw [F.map_smul, Linear.comp_smul, ha, e.inv_hom_id_assoc]
  rw [hk, F.map_zero, comp_zero] at h₁
  simpa using (congrArg (fun g ↦ g.hom (1 : A)) h₁).symm

end Torsion

variable [HasDerivedCategory.{u} (ModuleCat.{u} R)]

/-- Additive Hom from the regular module in degree `n` is the underlying abelian group of
`n`-th cohomology. -/
def derivedModuleCatPreadditiveCoyonedaRingIso (n : ℤ) :
    preadditiveCoyoneda.obj (op ((singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R))) ≅
      homologyFunctor (ModuleCat.{u} R) n ⋙ forget₂ (ModuleCat R) AddCommGrpCat :=
  preadditiveCoyonedaSingleIso (ModuleCat.of R R) n ≪≫
    isoWhiskerLeft _ (moduleCatPreadditiveCoyonedaRingIso R)

/-- The cohomology class corresponding to a derived morphism from the regular module is
obtained by evaluating its cohomology map at `1`. -/
@[simp]
lemma derivedModuleCatPreadditiveCoyonedaRingIso_hom_app_apply (n : ℤ)
    (E : DerivedCategory (ModuleCat.{u} R))
    (f : (singleFunctor (ModuleCat R) n).obj (ModuleCat.of R R) ⟶ E) :
    DFunLike.coe (F := ((singleFunctor (ModuleCat R) n).obj (ModuleCat.of R R) ⟶ E) →+
      (homologyFunctor (ModuleCat R) n).obj E)
      ((derivedModuleCatPreadditiveCoyonedaRingIso R n).hom.app E).hom f =
      (((singleFunctorCompHomologyFunctorIso (ModuleCat R) n).inv.app (ModuleCat.of R R)) ≫
        (homologyFunctor (ModuleCat R) n).map f).hom (1 : R) := by
  simp only [derivedModuleCatPreadditiveCoyonedaRingIso, Iso.trans_hom, NatTrans.comp_app,
    isoWhiskerLeft_hom, whiskerLeft_app]
  rw [AddCommGrpCat.hom_comp]
  -- The component's bundled object types need default transparency for pointwise composition.
  erw [AddMonoidHom.comp_apply]
  -- Fix the underlying Hom types explicitly: the bundled functor objects otherwise prevent
  -- rewriting the evaluation lemma at implicit transparency.
  let g : ModuleCat.of R R ⟶ (homologyFunctor (ModuleCat R) n).obj E :=
    DFunLike.coe (F := ((singleFunctor (ModuleCat R) n).obj (ModuleCat.of R R) ⟶ E) →+
      (ModuleCat.of R R ⟶ (homologyFunctor (ModuleCat R) n).obj E))
      ((preadditiveCoyonedaSingleIso (ModuleCat.of R R) n).hom.app E).hom f
  change DFunLike.coe (F := (ModuleCat.of R R ⟶ (homologyFunctor (ModuleCat R) n).obj E) →+
    (homologyFunctor (ModuleCat R) n).obj E)
    ((moduleCatPreadditiveCoyonedaRingIso R).hom.app _).hom g = _
  rw [ModuleCat.moduleCatPreadditiveCoyonedaRingIso_hom_app_apply]
  exact congrArg (fun g : ModuleCat.of R R ⟶ _ ↦ g.hom (1 : R))
    (preadditiveCoyonedaSingleIso_hom_app_apply (ModuleCat.of R R) n E f)

/-- The inverse regular-stalk comparison constructs a derived morphism from a cohomology class. -/
@[simp]
lemma derivedModuleCatPreadditiveCoyonedaRingIso_inv_app_apply (n : ℤ)
    (E : DerivedCategory (ModuleCat.{u} R)) (m : (homologyFunctor (ModuleCat R) n).obj E) :
    DFunLike.coe (F := (homologyFunctor (ModuleCat R) n).obj E →+
      ((singleFunctor (ModuleCat R) n).obj (ModuleCat.of R R) ⟶ E))
      ((derivedModuleCatPreadditiveCoyonedaRingIso R n).inv.app E).hom m =
      (homFromProjectiveSingleAddEquiv (ModuleCat.of R R) E n).symm
        (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ m)) := by
  simp only [derivedModuleCatPreadditiveCoyonedaRingIso, Iso.trans_inv, NatTrans.comp_app,
    isoWhiskerLeft_inv, whiskerLeft_app]
  rw [AddCommGrpCat.hom_comp]
  -- The component's bundled object types need default transparency for pointwise composition.
  erw [AddMonoidHom.comp_apply]
  -- Specify the component Hom types hidden by the bundled functor objects.
  change DFunLike.coe (F := (ModuleCat.of R R ⟶ (homologyFunctor (ModuleCat R) n).obj E) →+
    ((singleFunctor (ModuleCat R) n).obj (ModuleCat.of R R) ⟶ E))
    ((preadditiveCoyonedaSingleIso (ModuleCat.of R R) n).inv.app E).hom
      (DFunLike.coe (F := (homologyFunctor (ModuleCat R) n).obj E →+
        (ModuleCat.of R R ⟶ (homologyFunctor (ModuleCat R) n).obj E))
        ((moduleCatPreadditiveCoyonedaRingIso R).inv.app _).hom m) = _
  rw [preadditiveCoyonedaSingleIso_inv_app_apply,
    ModuleCat.moduleCatPreadditiveCoyonedaRingIso_inv_app_apply]

end TauCeti
