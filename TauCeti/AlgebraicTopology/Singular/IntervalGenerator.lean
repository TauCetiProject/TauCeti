/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.DiskSphere
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Class

/-!
# The generator of the relative homology of the interval modulo its endpoints

The identification `TauCeti.singularHomologyCubeBoundaryPairIso R 1 : H₁(I¹, ∂I¹; R) ≅ R` is
transported from the disk pair `(D¹, S⁰)`, whose generator is sent by the connecting morphism to
the standard generator `[-e₀] - [e₀]` of reduced `H₀(S⁰)`
(`TauCeti.reducedSingularHomologyTopCatSphereIso`).
This file computes the generator explicitly: it is the **negative** of the relative class of the
standard singular simplex `t ↦ t` of the interval, that is, the class of the simplex running from
`1` to `0` (`TauCeti.singularHomologyCubeBoundaryPairIso_one_inv`).

The sign is checked through the connecting morphism, which is injective because `I¹` is
contractible. Under the homeomorphism `TauCeti.diskHomeomorphCube 1`, the point `e₀` of `S⁰` goes
to `1` and `-e₀` to `0` (the radial rescaling onto the sup-norm ball keeps the sign of the
coordinate and the affine map `x ↦ (x + 1) / 2` follows), so the generator is sent to `[0] - [1]`.
The standard simplex is sent to `[1] - [0]` (`TauCeti.cubeRelClass_singularHomologyδ`).

## Main definitions and results

* `TauCeti.cubeSimplex`, `TauCeti.cubeRelClass`: the standard `1`-simplex of `I¹` and its class in
  `H₁(I¹, ∂I¹; R)`; `TauCeti.cubeRelClass_singularHomologyMap`: its image under a map of pairs.
* `TauCeti.reducedSingularHomologyTopCatSphereIso_zero_inv_ι`: the generator of reduced `H₀(S⁰)` is
  `[-e₀] - [e₀]` (`TauCeti.sphereMinus` and `TauCeti.spherePlus`) on `TopCat.sphere 0`.
* `TauCeti.singularHomologyCubeBoundaryPairIso_one_inv`: the generator of `H₁(I¹, ∂I¹; R)` is
  `-cubeRelClass R`.
* `TauCeti.pathPairHom`: a path with endpoints in `B`, as a map of pairs `(I¹, ∂I¹) ⟶ (X, B)`;
  `TauCeti.cubeRelClass_singularHomologyMap_pathPairHom_singularHomologyδ`: the connecting
  morphism sends the image of `cubeRelClass R` to `[γ 1] - [γ 0]`;
  `TauCeti.cubeRelClass_singularHomologyMap_pathPairHom_of_eq`: for a loop, that image is the
  image of the absolute class of its singular simplex.
-/

public section

noncomputable section

open CategoryTheory Limits Simplicial unitInterval

universe w v u

namespace TauCeti

section Cube

/-- The point of the cube `I¹` with coordinate `t`. -/
def cubePoint (t : I) : (cubeBoundaryPair.{w} 1).fst := ULift.up fun _ ↦ t

@[simp]
lemma cubePoint_down (t : I) : (cubePoint.{w} t).down = fun _ ↦ t := by
  rw [cubePoint]

/-- The parametrization `TauCeti.cubePoint` of the cube `I¹` is continuous. -/
@[fun_prop]
lemma continuous_cubePoint : Continuous (cubePoint.{w}) :=
  continuous_uliftUp.comp (continuous_pi fun _ ↦ continuous_id)

/-- An endpoint of the cube `I¹`, as a point of its boundary. -/
def cubeEnd (t : I) (ht : t = 0 ∨ t = 1) : (cubeBoundaryPair.{w} 1).snd :=
  ⟨cubePoint t, ⟨0, ht⟩⟩

/-- The endpoint `TauCeti.cubeEnd t ht` of `I¹` is the point `TauCeti.cubePoint t`. -/
lemma map_cubeEnd (t : I) (ht : t = 0 ∨ t = 1) :
    (cubeBoundaryPair.{w} 1).map (cubeEnd t ht) = cubePoint t :=
  (rfl)

/-- The standard singular `1`-simplex of the cube `I¹`, from `0` to `1`: the singular
`1`-simplex `TauCeti.TopCat.simplex₁` of the parametrization `TauCeti.cubePoint` of `I¹`. -/
def cubeSimplex : (TopCat.toSSet.obj (cubeBoundaryPair.{w} 1).fst) _⦋1⦌ :=
  TopCat.simplex₁ ⟨cubePoint, continuous_cubePoint⟩

/-- An endpoint of the cube `I¹`, as a singular `0`-simplex of its boundary. -/
def cubeEndVertex (t : I) (ht : t = 0 ∨ t = 1) :
    (TopCat.toSSet.obj (cubeBoundaryPair.{w} 1).snd) _⦋0⦌ :=
  TopCat.toSSetObj₀Equiv.symm (cubeEnd t ht)

/-- The standard simplex of `I¹` is the parametrization of the standard `1`-simplex by its last
weight. -/
lemma toSSetObjEquiv_cubeSimplex_apply (a : Convexity.StdSimplex ℝ (Fin 2)) :
    (cubeBoundaryPair.{w} 1).fst.toSSetObjEquiv _ cubeSimplex a =
      cubePoint (Convexity.StdSimplex.homeomorphI a) := by
  rw [cubeSimplex, TopCat.toSSetObjEquiv_simplex₁, ContinuousMap.comp_apply,
    Homeomorph.coe_toContinuousMap, ContinuousMap.coe_mk]

lemma δ_one_cubeSimplex :
    (TopCat.toSSet.obj (cubeBoundaryPair.{w} 1).fst).δ 1 cubeSimplex =
      (TopCat.toSSet.map (cubeBoundaryPair.{w} 1).map).app _ (cubeEndVertex 0 (Or.inl rfl)) := by
  rw [cubeSimplex, TopCat.δ_one_simplex₁, cubeEndVertex,
    TopCat.toSSet_map_app_toSSetObj₀Equiv_symm, map_cubeEnd, ContinuousMap.coe_mk]

lemma δ_zero_cubeSimplex :
    (TopCat.toSSet.obj (cubeBoundaryPair.{w} 1).fst).δ 0 cubeSimplex =
      (TopCat.toSSet.map (cubeBoundaryPair.{w} 1).map).app _ (cubeEndVertex 1 (Or.inr rfl)) := by
  rw [cubeSimplex, TopCat.δ_zero_simplex₁, cubeEndVertex,
    TopCat.toSSet_map_app_toSSetObj₀Equiv_symm, map_cubeEnd, ContinuousMap.coe_mk]

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- The relative class in `H₁(I¹, ∂I¹; R)` of the standard singular `1`-simplex of the cube. -/
def cubeRelClass : R ⟶ (cubeBoundaryPair.{w} 1).singularHomology R 1 :=
  SSetPair.relClass₁ R (TopPair.toSSetPair.obj (cubeBoundaryPair.{w} 1)) cubeSimplex
    (cubeEndVertex 0 (Or.inl rfl)) (cubeEndVertex 1 (Or.inr rfl)) δ_one_cubeSimplex
    δ_zero_cubeSimplex

/-- The connecting morphism sends the relative class of the standard simplex of `I¹` to the
difference of the classes of its endpoints, `[1] - [0]`. -/
lemma cubeRelClass_singularHomologyδ :
    cubeRelClass R ≫ (cubeBoundaryPair.{w} 1).singularHomologyδ R 1 0 =
      singularHomology₀Section R (cubeEnd.{w} 1 (Or.inr rfl)) -
        singularHomology₀Section R (cubeEnd.{w} 0 (Or.inl rfl)) := by
  rw [cubeRelClass, singularHomology₀Section_def, singularHomology₀Section_def]
  exact SSetPair.relClass₁_homologyδ R _ _ _ _ _ _

/-- A map of pairs `f : (I¹, ∂I¹) ⟶ P` sends the relative class of the standard simplex of `I¹`
to the relative class of the image simplex. -/
lemma cubeRelClass_singularHomologyMap {P : TopPair.{w}} (f : cubeBoundaryPair.{w} 1 ⟶ P) :
    cubeRelClass R ≫ TopPair.singularHomologyMap f R 1 =
      SSetPair.relClass₁ R (TopPair.toSSetPair.obj P)
        ((TopPair.toSSetPair.map f).right.app _ cubeSimplex)
        ((TopPair.toSSetPair.map f).left.app _ (cubeEndVertex 0 (Or.inl rfl)))
        ((TopPair.toSSetPair.map f).left.app _ (cubeEndVertex 1 (Or.inr rfl)))
        (SSetPair.δ_map_eq _ _ 1 _ δ_one_cubeSimplex)
        (SSetPair.δ_map_eq _ _ 0 _ δ_zero_cubeSimplex) := by
  rw [cubeRelClass]
  exact SSetPair.relClass₁_homologyMap R _ _ _ _ _ _

end Cube

section Sphere

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- **The standard generator of reduced `H₀(S⁰)`** is the class `[-e₀] - [e₀]`. -/
lemma reducedSingularHomologyTopCatSphereIso_zero_inv_ι :
    (reducedSingularHomologyTopCatSphereIso R 0).inv ≫
        (reducedSingularHomologyι R 0).app (TopCat.sphere.{w} 0) =
      singularHomology₀Section R sphereMinus - singularHomology₀Section R spherePlus := by
  have hid : TopCat.ofHom (diskBoundaryHomeomorph.{w} 1).toHomotopyEquiv.toFun ≫
      TopCat.ofHom (diskBoundaryHomeomorph.{w} 1).toHomotopyEquiv.invFun = 𝟙 _ := by
    ext x
    exact (diskBoundaryHomeomorph 1).symm_apply_apply x
  have hinv : (reducedSingularHomologyTopCatSphereIso R 0).inv =
      (reducedSingularHomologySphereIso R sphereZeroBasis).inv ≫
        (reducedSingularHomologyFunctor R 0).map
          (TopCat.ofHom (diskBoundaryHomeomorph.{w} 1).toHomotopyEquiv.invFun) := by
    apply Iso.inv_ext
    rw [reducedSingularHomologyTopCatSphereIso_hom]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans
      ((Functor.map_comp _ _ _).symm.trans
        ((congrArg _ hid).trans (CategoryTheory.Functor.map_id _ _))))
  have key : (reducedSingularHomologySphereIso R sphereZeroBasis).inv ≫
      (reducedSingularHomologyFunctor R 0).map
        (TopCat.ofHom (diskBoundaryHomeomorph.{w} 1).toHomotopyEquiv.invFun) ≫
      (reducedSingularHomologyι R 0).app (TopCat.of (TopCat.diskBoundary.{w} 1)) =
        singularHomology₀Section R sphereMinus - singularHomology₀Section R spherePlus := by
    rw [(reducedSingularHomologyι R 0).naturality, ← Category.assoc,
      reducedSingularHomologySphereIso_inv_ι, Preadditive.sub_comp,
      singularHomology₀Section_naturality, singularHomology₀Section_naturality,
      sphereMinus_def, spherePlus_def]
    rfl
  rw [hinv]
  exact (Category.assoc _ _ _).trans key

lemma diskBoundaryPairToCube_snd_spherePlus :
    TopPair.Hom.snd (diskBoundaryPairToCube.{w} 1) spherePlus = cubeEnd 1 (Or.inr rfl) := by
  refine Subtype.ext (ULift.ext
    ((diskBoundaryPairToCube_snd_apply_down (n := 1) spherePlus).trans ?_))
  rw [diskHomeomorphCube_one_of_pos _ ⟨_, rfl⟩ (by rw [spherePlus_coord]; norm_num)]
  rfl

lemma diskBoundaryPairToCube_snd_sphereMinus :
    TopPair.Hom.snd (diskBoundaryPairToCube.{w} 1) sphereMinus = cubeEnd 0 (Or.inl rfl) := by
  refine Subtype.ext (ULift.ext
    ((diskBoundaryPairToCube_snd_apply_down (n := 1) sphereMinus).trans ?_))
  rw [diskHomeomorphCube_one_of_neg _ ⟨_, rfl⟩ (by rw [sphereMinus_coord]; norm_num)]
  rfl

end Sphere

section Generator

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- The connecting morphism of the cube pair `(I¹, ∂I¹)` is a monomorphism, since `I¹` is
contractible. -/
instance mono_cubeBoundaryPair_singularHomologyδ :
    Mono ((cubeBoundaryPair.{w} 1).singularHomologyδ R 1 0) :=
  ((cubeBoundaryPair.{w} 1).singularHomology_exact_relative R 1 0).mono_g
    ((isZero_singularHomologyFunctor_of_contractibleSpace R (cubeBoundaryPair.{w} 1).fst
      one_ne_zero).eq_of_src _ _)

/-- The connecting morphism sends the generator of `H₁(I¹, ∂I¹; R)` to `[0] - [1]`. -/
lemma singularHomologyCubeBoundaryPairIso_one_inv_singularHomologyδ :
    (singularHomologyCubeBoundaryPairIso R 1).inv ≫
        (cubeBoundaryPair.{w} 1).singularHomologyδ R 1 0 =
      singularHomology₀Section R (cubeEnd.{w} 0 (Or.inl rfl)) -
        singularHomology₀Section R (cubeEnd.{w} 1 (Or.inr rfl)) := by
  have hm : singularHomology₀Section R sphereMinus ≫
      ((AlgebraicTopology.singularHomologyFunctor C 0).obj R).map
        (TopPair.Hom.snd (diskBoundaryPairToCube.{w} 1)) =
      singularHomology₀Section R (cubeEnd.{w} 0 (Or.inl rfl)) :=
    (singularHomology₀Section_naturality R (TopPair.Hom.snd (diskBoundaryPairToCube.{w} 1))
      sphereMinus).trans (congrArg _ diskBoundaryPairToCube_snd_sphereMinus)
  have hp : singularHomology₀Section R spherePlus ≫
      ((AlgebraicTopology.singularHomologyFunctor C 0).obj R).map
        (TopPair.Hom.snd (diskBoundaryPairToCube.{w} 1)) =
      singularHomology₀Section R (cubeEnd.{w} 1 (Or.inr rfl)) :=
    (singularHomology₀Section_naturality R (TopPair.Hom.snd (diskBoundaryPairToCube.{w} 1))
      spherePlus).trans (congrArg _ diskBoundaryPairToCube_snd_spherePlus)
  have hδ := (singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ.{w} R 0).trans
    (reducedSingularHomologyTopCatSphereIso_zero_inv_ι R)
  have hn := TopPair.singularHomologyδ_naturality R (diskBoundaryPairToCube.{w} 1) 1 0
  rw [singularHomologyCubeBoundaryPairIso_inv, Category.assoc]
  refine (congrArg (_ ≫ ·) hn.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) hδ).trans ?_
  exact (Preadditive.sub_comp _ _ _).trans (congrArg₂ (· - ·) hm hp)

/-- **The generator of `H₁(I¹, ∂I¹; R)`** is the negative of the relative class of the standard
singular simplex `t ↦ t` of the interval: it is the class of the simplex running from `1` to `0`.
Indeed the connecting morphism sends the generator to `[0] - [1]`, the transport of the standard
generator `[-e₀] - [e₀]` of reduced `H₀(S⁰)`, and the standard simplex to `[1] - [0]`. -/
theorem singularHomologyCubeBoundaryPairIso_one_inv :
    (singularHomologyCubeBoundaryPairIso R 1).inv = -cubeRelClass.{w} R := by
  rw [← cancel_mono ((cubeBoundaryPair.{w} 1).singularHomologyδ R 1 0 rfl)]
  exact (singularHomologyCubeBoundaryPairIso_one_inv_singularHomologyδ R).trans
    ((neg_sub _ _).symm.trans ((congrArg Neg.neg (cubeRelClass_singularHomologyδ R)).symm.trans
      (Preadditive.neg_comp _ _).symm))

end Generator

section Path

/-- A path `γ` of `X` whose endpoints lie in `B`, as the map of pairs `(I¹, ∂I¹) ⟶ (X, B)` sending
the point of `I¹` with coordinate `t` to `γ t`: the map of pairs `TauCeti.cubeBoundaryPairHom` of
the singular `1`-cube `z ↦ γ (z 0)`. -/
def pathPairHom {X : TopCat.{w}} {B : Set X} (γ : C(I, X)) (h₀ : γ 0 ∈ B) (h₁ : γ 1 ∈ B) :
    cubeBoundaryPair.{w} 1 ⟶ TopPair.ofSubset B :=
  cubeBoundaryPairHom (γ.comp ⟨fun z : Fin 1 → I ↦ z 0, by fun_prop⟩) (by
    rw [TopPair.range_ofSubset_map]
    intro z hz
    -- `change`, not `simp only [ContinuousMap.comp_apply]`: the goal asks whether a point of
    -- `(TopPair.ofSubset B).fst` lies in `B : Set X`, which typechecks only after unfolding
    -- `TopPair.ofSubset`, so `simp` cannot rewrite it.
    change γ (z 0) ∈ B
    rcases Cube.boundary_fin_one_iff.1 hz with h | h
    · exact h ▸ h₀
    · exact h ▸ h₁)

/-- The ambient map of `TauCeti.pathPairHom γ h₀ h₁` sends the point with coordinate `t` to
`γ t`. -/
@[simp]
lemma pathPairHom_fst_apply {X : TopCat.{w}} {B : Set X} (γ : C(I, X)) (h₀ : γ 0 ∈ B)
    (h₁ : γ 1 ∈ B) (t : I) : TopPair.Hom.fst (pathPairHom γ h₀ h₁) (cubePoint t) = γ t :=
  cubeBoundaryPairHom_fst_apply (P := TopPair.ofSubset B)
    (γ.comp ⟨fun z : Fin 1 → I ↦ z 0, by fun_prop⟩) _ (cubePoint t)

/-- The subspace map of `TauCeti.pathPairHom γ h₀ h₁` sends the endpoint `t` of `I¹` to `γ t`. -/
@[simp]
lemma pathPairHom_snd_cubeEnd {X : TopCat.{w}} {B : Set X} (γ : C(I, X)) (h₀ : γ 0 ∈ B)
    (h₁ : γ 1 ∈ B) (t : I) (ht : t = 0 ∨ t = 1) :
    dsimp% only [MorphismProperty.Arrow.mk_left]
      ((TopPair.Hom.snd (pathPairHom γ h₀ h₁) (cubeEnd t ht)).val = γ t) :=
  (TopPair.Hom.w_apply (pathPairHom γ h₀ h₁) (cubeEnd t ht)).trans
    (pathPairHom_fst_apply γ h₀ h₁ t)

/-- A map of pairs `(X, B) ⟶ (Y, B')` induced by a continuous map `g` carries
`TauCeti.pathPairHom γ` to `TauCeti.pathPairHom` of the path `g ∘ γ`. -/
@[reassoc]
lemma pathPairHom_comp_ofSubsetMap {X Y : TopCat.{w}} {B : Set X} {B' : Set Y} (γ : C(I, X))
    (h₀ : γ 0 ∈ B) (h₁ : γ 1 ∈ B) (g : X ⟶ Y) (hg : Set.MapsTo g B B') :
    pathPairHom γ h₀ h₁ ≫ TopPair.ofSubsetMap g hg =
      pathPairHom ((ConcreteCategory.hom g).comp γ) (hg h₀) (hg h₁) :=
  TopPair.hom_ext_of_fst _ (by
    ext z
    -- Every point of `I¹` is the point `cubePoint t` of its coordinate `t`.
    rw [show z = cubePoint (z.down 0) from
      ULift.ext (funext fun i ↦ congrArg z.down (Subsingleton.elim i 0)),
      TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst]
    exact (congrArg g (pathPairHom_fst_apply γ h₀ h₁ _)).trans
      (pathPairHom_fst_apply ((ConcreteCategory.hom g).comp γ) (hg h₀) (hg h₁) _).symm)

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- **The connecting morphism on the class of a path**: the image of the relative class of the
standard simplex of `I¹` under `TauCeti.pathPairHom γ` is sent by the connecting morphism of
`(X, B)` to the difference `[γ 1] - [γ 0]` of the classes of the endpoints of `γ` in `H₀(B)`. -/
@[reassoc]
lemma cubeRelClass_singularHomologyMap_pathPairHom_singularHomologyδ {X : TopCat.{w}} {B : Set X}
    (γ : C(I, X)) (h₀ : γ 0 ∈ B) (h₁ : γ 1 ∈ B) :
    cubeRelClass R ≫ TopPair.singularHomologyMap (pathPairHom γ h₀ h₁) R 1 ≫
        (TopPair.ofSubset B).singularHomologyδ R 1 0 =
      singularHomology₀Section R (X := TopCat.of B) ⟨γ 1, h₁⟩ -
        singularHomology₀Section R (X := TopCat.of B) ⟨γ 0, h₀⟩ := by
  rw [← TopPair.singularHomologyδ_naturality R (pathPairHom γ h₀ h₁) 1 0]
  refine (Category.assoc _ _ _).symm.trans ((cubeRelClass_singularHomologyδ R =≫ _).trans ?_)
  exact (Preadditive.sub_comp _ _ _).trans (congr_arg₂ (· - ·)
    ((singularHomology₀Section_naturality R _ _).trans
      (congrArg _ (Subtype.ext (pathPairHom_snd_cubeEnd γ h₀ h₁ 1 _))))
    ((singularHomology₀Section_naturality R _ _).trans
      (congrArg _ (Subtype.ext (pathPairHom_snd_cubeEnd γ h₀ h₁ 0 _)))))

/-- **The class of a loop**: for a loop `γ` with base point in `B`, the image of the relative class
of the standard simplex of `I¹` under `TauCeti.pathPairHom γ` is the image in `H₁(X, B)` of the
absolute class of the singular `1`-simplex of `γ`. -/
lemma cubeRelClass_singularHomologyMap_pathPairHom_of_eq {X : TopCat.{w}} {B : Set X}
    (γ : C(I, X)) (h₀ : γ 0 ∈ B) (h₁ : γ 1 ∈ B) (h : γ 0 = γ 1) :
    cubeRelClass R ≫ TopPair.singularHomologyMap (pathPairHom γ h₀ h₁) R 1 =
      SSet.ιHomology₁ R (TopCat.toSSet.obj X) (TopCat.simplex₁ γ)
          (by rw [TopCat.δ_zero_simplex₁, TopCat.δ_one_simplex₁, h]) ≫
        (TopPair.ofSubset B).singularHomologyπ R 1 := by
  have hs : (TopCat.toSSet.map (TopPair.Hom.fst (pathPairHom γ h₀ h₁))).app _ cubeSimplex =
      TopCat.simplex₁ γ := by
    rw [cubeSimplex, TopCat.toSSet_map_app_simplex₁]
    congr 1
    ext t
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    exact pathPairHom_fst_apply γ h₀ h₁ t
  rw [cubeRelClass_singularHomologyMap]
  refine (SSetPair.ιHomology₁_homologyπ R _ _ _ _ _ _ ?_).symm.trans ?_
  · -- `erw`: the image simplex is written with `TopPair.toSSetPair.map`, and `hs` with
    -- `TopCat.toSSet.map` of the ambient map, which agree only after unfolding.
    erw [hs, TopCat.δ_zero_simplex₁, TopCat.δ_one_simplex₁, h]
  · have key : ∀ (s s' : (TopCat.toSSet.obj X) _⦋1⦌) (_ : s = s') h h',
        SSet.ιHomology₁ R _ s h = SSet.ιHomology₁ R _ s' h' := by
      rintro s _ rfl _ _
      rfl
    exact key _ _ hs _ _ =≫ _

end Path

end TauCeti
