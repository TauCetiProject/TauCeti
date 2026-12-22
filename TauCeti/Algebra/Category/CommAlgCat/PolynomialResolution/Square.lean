/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Augmented
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Map
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty

/-!
# Functoriality of the standard polynomial resolution in commutative squares of rings

A commutative square of rings
```
R ⟶ B
|     |
S ⟶ C
```
with vertical maps `f : R →+* S` and `g : B →+* C` induces a morphism from the standard simplicial
polynomial resolution of `B` over `R` to that of `C` over `S`, as augmented simplicial commutative
rings (`TauCeti.PolynomialResolution.squareMap`). In degree zero it is the map `R[B] → S[C]`
applying `f` to the coefficients and `g` to the variables; in every degree it applies `f` to the
coefficients and renames the variables by the map one stage lower
(`TauCeti.PolynomialResolution.stageMap_succ`).
Identity squares induce identity morphisms, and composite squares induce composites.

The two base rings differ, so the resolutions are compared as augmented simplicial commutative
rings, by forgetting their algebra structures
(`CategoryTheory.SimplicialObject.Augmented.toCommRingCat`).

The degreewise maps, and their compatibility with the counits and comultiplications of the
polynomial comonad, are those of `TauCeti.PolynomialResolution.map`. They are transported along
the identification `TauCeti.PolynomialResolution.stageIso` of the stages used there with the
iterates `CategoryTheory.Comonad.resolutionStage` which are the terms of the simplicial resolution.

## References

* The Stacks Project, Definition 92.3.1 (Tag 08PM) and Section 92.6 (Tag 08QL).
-/

public noncomputable section

open CategoryTheory Opposite CommAlgCat

universe u

namespace CategoryTheory.SimplicialObject.Augmented

variable (A : Type u) [CommRing A]

/-- The underlying augmented simplicial commutative ring of an augmented simplicial algebra. -/
abbrev toCommRingCat : SimplicialObject.Augmented (CommAlgCat.{u} A) ⥤
    SimplicialObject.Augmented CommRingCat.{u} :=
  (SimplicialObject.Augmented.whiskering _ _).obj (forget₂ (CommAlgCat.{u} A) CommRingCat.{u})

end CategoryTheory.SimplicialObject.Augmented

namespace TauCeti.PolynomialResolution

open SimplicialObject.Augmented

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

section stageIso

variable (B : CommAlgCat.{u} R)

/-- The recursively defined polynomial stages are the iterates of the polynomial comonad. -/
def stageIso : ∀ n : ℕ, stage R B n ≅ ((polynomialComonad.{u, u} R).resolutionStage n).obj B
  | 0 => Iso.refl _
  | n + 1 => (polynomialComonad.{u, u} R).mapIso (stageIso n)

@[simp]
lemma stageIso_zero : stageIso B 0 = Iso.refl _ := (rfl)

lemma stageIso_succ_hom (n : ℕ) :
    (stageIso B (n + 1)).hom = (polynomialComonad.{u, u} R).map (stageIso B n).hom := (rfl)

lemma stageIso_succ_inv (n : ℕ) :
    (stageIso B (n + 1)).inv = (polynomialComonad.{u, u} R).map (stageIso B n).inv := (rfl)

/-- The stage identification carries the recursive faces to the faces of the comonad resolution. -/
@[reassoc]
lemma stageIso_hom_comp_resolutionFace (n : ℕ) (i : Fin (n + 1)) :
    (stageIso B (n + 1)).hom ≫ ((polynomialComonad.{u, u} R).resolutionFace n i).app B =
      face B n i ≫ (stageIso B n).hom := by
  induction n with
  | zero =>
    rw [Fin.eq_zero i, Comonad.resolutionFace_zero_app, stageIso_succ_hom, face_zero]
    exact (polynomialComonad.{u, u} R).ε.naturality _
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      rw [Comonad.resolutionFace_zero_app, stageIso_succ_hom, face_zero]
      exact (polynomialComonad.{u, u} R).ε.naturality _
    | succ i =>
      rw [Comonad.resolutionFace_succ_app, stageIso_succ_hom, face_succ, stageIso_succ_hom B n]
      exact ((polynomialComonad.{u, u} R).map_comp _ _).symm.trans
        ((congrArg _ (ih i)).trans ((polynomialComonad.{u, u} R).map_comp _ _))

/-- The stage identification carries the recursive degeneracies to the degeneracies of the comonad
resolution. -/
@[reassoc]
lemma stageIso_hom_comp_resolutionDegeneracy (n : ℕ) (i : Fin (n + 1)) :
    (stageIso B (n + 1)).hom ≫ ((polynomialComonad.{u, u} R).resolutionDegeneracy n i).app B =
      degeneracy B n i ≫ (stageIso B (n + 2)).hom := by
  induction n with
  | zero =>
    rw [Fin.eq_zero i, Comonad.resolutionDegeneracy_zero_app, stageIso_succ_hom, degeneracy_zero]
    exact (polynomialComonad.{u, u} R).δ.naturality _
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      rw [Comonad.resolutionDegeneracy_zero_app, stageIso_succ_hom, degeneracy_zero]
      exact (polynomialComonad.{u, u} R).δ.naturality _
    | succ i =>
      rw [Comonad.resolutionDegeneracy_succ_app, stageIso_succ_hom, degeneracy_succ,
        stageIso_succ_hom B (n + 2)]
      exact ((polynomialComonad.{u, u} R).map_comp _ _).symm.trans
        ((congrArg _ (ih i)).trans ((polynomialComonad.{u, u} R).map_comp _ _))

end stageIso

variable {B : CommAlgCat.{u} R} {C : CommAlgCat.{u} S} {D : CommAlgCat.{u} T}

/-- The map induced by `f : R →+* S` and `g : B →+* C` on the `n`-fold iterates of the polynomial
comonads. -/
def stageMap (f : R →+* S) (g : B →+* C) (n : ℕ) :
    ((polynomialComonad.{u, u} R).resolutionStage n).obj B →+*
      ((polynomialComonad.{u, u} S).resolutionStage n).obj C :=
  ((stageIso C n).hom.hom.toRingHom.comp (map f g n)).comp (stageIso B n).inv.hom.toRingHom

private lemma stageMap_comp_stageIso (f : R →+* S) (g : B →+* C) (n : ℕ) (x : stage R B n) :
    stageMap f g n ((stageIso B n).hom.hom x) = (stageIso C n).hom.hom (map f g n x) := by
  -- Unfold the definition, a composite of three ring homomorphisms.
  change (stageIso C n).hom.hom (map f g n (((stageIso B n).hom ≫ (stageIso B n).inv).hom x)) = _
  rw [Iso.hom_inv_id]
  rfl

@[simp]
lemma stageMap_zero (f : R →+* S) (g : B →+* C) : stageMap f g 0 = g := by
  unfold stageMap
  rw [map_stage_zero]
  -- The stage `stage R B 0` and the zeroth iterate of the comonad are both `B`, and `stageIso B 0`
  -- is the identity (`stageIso_zero`), so the composite is `g` by definition.
  rfl

/-- At a successor stage, apply `f` to the coefficients and rename the variables by the map one
stage lower. -/
lemma stageMap_succ (f : R →+* S) (g : B →+* C) (n : ℕ) :
    stageMap f g (n + 1) =
      (MvPolynomial.map f).comp (MvPolynomial.rename (stageMap f g n)).toRingHom := by
  ext x
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (stageIso B _).hom).2 x
  rw [stageMap_comp_stageIso, map_stage_succ, stageIso_succ_hom, stageIso_succ_hom]
  -- At a successor stage the identifications rename variables by those one stage lower.
  change MvPolynomial.rename (stageIso C n).hom.hom
      (MvPolynomial.map f (MvPolynomial.rename (map f g n) x)) =
    MvPolynomial.map f (MvPolynomial.rename (stageMap f g n)
      (MvPolynomial.rename (stageIso B n).hom.hom x))
  rw [MvPolynomial.rename_rename, MvPolynomial.map_rename, MvPolynomial.map_rename,
    MvPolynomial.rename_rename]
  exact congrArg (MvPolynomial.rename · _) (funext fun x ↦ (stageMap_comp_stageIso f g n x).symm)

/-- The induced maps are compatible with the scalars. -/
lemma stageMap_algebraMap (f : R →+* S) (g : B →+* C)
    (h : g.comp (algebraMap R B) = (algebraMap S C).comp f) (n : ℕ) (r : R) :
    stageMap f g n (algebraMap R (((polynomialComonad.{u, u} R).resolutionStage n).obj B) r) =
      algebraMap S (((polynomialComonad.{u, u} S).resolutionStage n).obj C) (f r) := by
  rw [← (stageIso B n).hom.hom.commutes r, stageMap_comp_stageIso, map_algebraMap f g h,
    AlgHom.commutes]

/-- A compatibility of `map f g` with maps `u`, `u'` between the recursive stages transports to a
compatibility of `stageMap f g` with maps `v`, `v'` between the iterates of the polynomial comonads
which correspond to `u`, `u'` under `stageIso`. -/
private lemma stageMap_comp_of_map_comp (f : R →+* S) (g : B →+* C) {m k : ℕ}
    {u : stage R B m ⟶ stage R B k} {u' : stage S C m ⟶ stage S C k}
    {v : ((polynomialComonad.{u, u} R).resolutionStage m).obj B ⟶
      ((polynomialComonad.{u, u} R).resolutionStage k).obj B}
    {v' : ((polynomialComonad.{u, u} S).resolutionStage m).obj C ⟶
      ((polynomialComonad.{u, u} S).resolutionStage k).obj C}
    (hB : (stageIso B m).hom ≫ v = u ≫ (stageIso B k).hom)
    (hC : (stageIso C m).hom ≫ v' = u' ≫ (stageIso C k).hom)
    (hf : (map f g k).comp u.hom.toRingHom = u'.hom.toRingHom.comp (map f g m))
    (x : ((polynomialComonad.{u, u} R).resolutionStage m).obj B) :
    stageMap f g k (v.hom x) = v'.hom (stageMap f g m x) := by
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (stageIso B _).hom).2 x
  have hB := congrArg (fun φ ↦ φ.hom x) hB
  have hC := congrArg (fun φ ↦ φ.hom (map f g m x)) hC
  simp only [CommAlgCat.hom_comp, AlgHom.comp_apply] at hB hC
  rw [stageMap_comp_stageIso, hB, hC, stageMap_comp_stageIso]
  exact congrArg _ (DFunLike.congr_fun hf x)

/-- The induced maps commute with the faces of the comonad resolutions, including the counit. -/
lemma stageMap_resolutionFace (f : R →+* S) (g : B →+* C)
    (h : g.comp (algebraMap R B) = (algebraMap S C).comp f) (n : ℕ) (i : Fin (n + 1))
    (x : ((polynomialComonad.{u, u} R).resolutionStage (n + 1)).obj B) :
    stageMap f g n ((((polynomialComonad.{u, u} R).resolutionFace n i).app B).hom x) =
      (((polynomialComonad.{u, u} S).resolutionFace n i).app C).hom (stageMap f g (n + 1) x) :=
  stageMap_comp_of_map_comp f g (stageIso_hom_comp_resolutionFace B n i)
    (stageIso_hom_comp_resolutionFace C n i) (map_face f g h n i) x

/-- The induced maps commute with the degeneracies of the comonad resolutions. -/
lemma stageMap_resolutionDegeneracy (f : R →+* S) (g : B →+* C) (n : ℕ) (i : Fin (n + 1))
    (x : ((polynomialComonad.{u, u} R).resolutionStage (n + 1)).obj B) :
    stageMap f g (n + 2) ((((polynomialComonad.{u, u} R).resolutionDegeneracy n i).app B).hom x) =
      (((polynomialComonad.{u, u} S).resolutionDegeneracy n i).app C).hom
        (stageMap f g (n + 1) x) :=
  stageMap_comp_of_map_comp f g (stageIso_hom_comp_resolutionDegeneracy B n i)
    (stageIso_hom_comp_resolutionDegeneracy C n i) (map_degeneracy f g n i) x

@[simp]
lemma stageMap_id (n : ℕ) : stageMap (RingHom.id R) (RingHom.id B) n = RingHom.id _ := by
  ext x
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (stageIso B _).hom).2 x
  rw [stageMap_comp_stageIso, map_id]
  rfl

lemma stageMap_comp (f : R →+* S) (g : B →+* C) (f' : S →+* T) (g' : C →+* D) (n : ℕ) :
    stageMap (f'.comp f) (g'.comp g) n = (stageMap f' g' n).comp (stageMap f g n) := by
  ext x
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (stageIso B _).hom).2 x
  rw [RingHom.comp_apply, stageMap_comp_stageIso, stageMap_comp_stageIso, stageMap_comp_stageIso,
    map_comp]
  rfl

/-- The induced maps commute with the total collapse onto the original algebras. -/
lemma stageMap_resolutionCounit (f : R →+* S) (g : B →+* C)
    (h : g.comp (algebraMap R B) = (algebraMap S C).comp f) (n : ℕ)
    (x : ((polynomialComonad.{u, u} R).resolutionStage n).obj B) :
    g ((((polynomialComonad.{u, u} R).resolutionCounit n).app B).hom x) =
      (((polynomialComonad.{u, u} S).resolutionCounit n).app C).hom (stageMap f g n x) := by
  induction n with
  | zero =>
    rw [stageMap_zero, Comonad.resolutionCounit_zero_app, Comonad.resolutionCounit_zero_app]
    rfl
  | succ n ih =>
    have := stageMap_resolutionFace f g h n 0 x
    rw [Comonad.resolutionFace_zero_app, Comonad.resolutionFace_zero_app] at this
    rw [Comonad.resolutionCounit_succ_app, Comonad.resolutionCounit_succ_app]
    -- The counit of the `(n + 1)`-st iterate evaluates the outer layer, then collapses the rest.
    exact (ih _).trans (congrArg _ this)

/-- The degreewise ring homomorphisms of `squareMap`. -/
private def squareMapApp (f : R →+* S) (g : B →+* C) (n : SimplexCategoryᵒᵖ) :
    ((toCommRingCat R).obj ((polynomialAugmentedResolution.{u, u} R).obj B)).left.obj n ⟶
      ((toCommRingCat S).obj ((polynomialAugmentedResolution.{u, u} S).obj C)).left.obj n :=
  CommRingCat.ofHom (stageMap f g (n.unop.len + 1))

private lemma toCommRingCat_left_δ (B : CommAlgCat.{u} R) {n : ℕ} (i : Fin (n + 2)) :
    ((toCommRingCat R).obj ((polynomialAugmentedResolution.{u, u} R).obj B)).left.δ i =
      CommRingCat.ofHom
        (((polynomialComonad.{u, u} R).resolutionFace (n + 1) i).app B).hom.toRingHom :=
  congrArg (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).map
    (polynomialSimplicialResolution_δ.{u, u} R B i)

private lemma toCommRingCat_left_σ (B : CommAlgCat.{u} R) {n : ℕ} (i : Fin (n + 1)) :
    ((toCommRingCat R).obj ((polynomialAugmentedResolution.{u, u} R).obj B)).left.σ i =
      CommRingCat.ofHom
        (((polynomialComonad.{u, u} R).resolutionDegeneracy n i).app B).hom.toRingHom :=
  congrArg (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).map
    (polynomialSimplicialResolution_σ.{u, u} R B i)

private lemma toCommRingCat_hom_app (B : CommAlgCat.{u} R) (n : ℕ) :
    ((toCommRingCat R).obj ((polynomialAugmentedResolution.{u, u} R).obj B)).hom.app
        (op (SimplexCategory.mk n)) =
      CommRingCat.ofHom
        (((polynomialComonad.{u, u} R).resolutionCounit (n + 1)).app B).hom.toRingHom :=
  (Category.comp_id _).trans (congrArg (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).map
    (polynomialAugmentedResolution_hom_app.{u, u} R B n))

private lemma squareMapApp_δ (f : R →+* S) (g : B →+* C)
    (h : g.comp (algebraMap R B) = (algebraMap S C).comp f) {n : ℕ} (i : Fin (n + 2)) :
    ((toCommRingCat R).obj ((polynomialAugmentedResolution.{u, u} R).obj B)).left.δ i ≫
        squareMapApp f g (op (SimplexCategory.mk n)) =
      squareMapApp f g (op (SimplexCategory.mk (n + 1))) ≫
        ((toCommRingCat S).obj ((polynomialAugmentedResolution.{u, u} S).obj C)).left.δ i := by
  rw [toCommRingCat_left_δ, toCommRingCat_left_δ]
  exact CommRingCat.hom_ext (RingHom.ext (stageMap_resolutionFace f g h (n + 1) i))

private lemma squareMapApp_σ (f : R →+* S) (g : B →+* C) {n : ℕ} (i : Fin (n + 1)) :
    ((toCommRingCat R).obj ((polynomialAugmentedResolution.{u, u} R).obj B)).left.σ i ≫
        squareMapApp f g (op (SimplexCategory.mk (n + 1))) =
      squareMapApp f g (op (SimplexCategory.mk n)) ≫
        ((toCommRingCat S).obj ((polynomialAugmentedResolution.{u, u} S).obj C)).left.σ i := by
  rw [toCommRingCat_left_σ, toCommRingCat_left_σ]
  exact CommRingCat.hom_ext (RingHom.ext (stageMap_resolutionDegeneracy f g n i))

private lemma squareMapApp_hom (f : R →+* S) (g : B →+* C)
    (h : g.comp (algebraMap R B) = (algebraMap S C).comp f) (n : ℕ) :
    squareMapApp f g (op (SimplexCategory.mk n)) ≫
        ((toCommRingCat S).obj ((polynomialAugmentedResolution.{u, u} S).obj C)).hom.app
          (op (SimplexCategory.mk n)) =
      ((toCommRingCat R).obj ((polynomialAugmentedResolution.{u, u} R).obj B)).hom.app
          (op (SimplexCategory.mk n)) ≫ CommRingCat.ofHom g := by
  rw [toCommRingCat_hom_app, toCommRingCat_hom_app]
  exact CommRingCat.hom_ext (RingHom.ext fun x ↦ (stageMap_resolutionCounit f g h (n + 1) x).symm)

/-- **Functoriality of the standard polynomial resolution in commutative squares.** Ring
homomorphisms `f : R →+* S` and `g : B →+* C` compatible with the algebra structures induce a
morphism from the standard polynomial resolution of `B` over `R` to that of `C` over `S`, as
augmented simplicial commutative rings. -/
def squareMap (f : R →+* S) (g : B →+* C)
    (h : g.comp (algebraMap R B) = (algebraMap S C).comp f) :
    (toCommRingCat R).obj ((polynomialAugmentedResolution.{u, u} R).obj B) ⟶
      (toCommRingCat S).obj ((polynomialAugmentedResolution.{u, u} S).obj C) where
  left :=
    { app := squareMapApp f g
      naturality _ _ θ := MorphismProperty.of_eq_top
        (SimplexCategory.morphismProperty_eq_top
          (MorphismProperty.naturalityProperty (squareMapApp f g)).unop
          (fun i ↦ squareMapApp_δ f g h i) (fun i ↦ squareMapApp_σ f g i)) θ.unop }
  right := CommRingCat.ofHom g
  w := by
    ext n : 2
    exact congrArg CommRingCat.Hom.hom (squareMapApp_hom f g h n.unop.len)

/-- In degree `n`, the induced morphism is the map on `(n + 1)`-fold iterates of the polynomial
comonads. -/
lemma squareMap_left_app_hom (f : R →+* S) (g : B →+* C)
    (h : g.comp (algebraMap R B) = (algebraMap S C).comp f) (n : ℕ) :
    ((squareMap f g h).left.app (op (SimplexCategory.mk n))).hom = stageMap f g (n + 1) := (rfl)

/-- The induced morphism is compatible with the scalars, through `f`. -/
lemma squareMap_left_algebraMap (f : R →+* S) (g : B →+* C)
    (h : g.comp (algebraMap R B) = (algebraMap S C).comp f) (n : SimplexCategoryᵒᵖ) (r : R) :
    ((squareMap f g h).left.app n).hom
        (algebraMap R (((polynomialAugmentedResolution.{u, u} R).obj B).left.obj n) r) =
      algebraMap S (((polynomialAugmentedResolution.{u, u} S).obj C).left.obj n) (f r) :=
  stageMap_algebraMap f g h (n.unop.len + 1) r

@[simp]
lemma squareMap_right (f : R →+* S) (g : B →+* C)
    (h : g.comp (algebraMap R B) = (algebraMap S C).comp f) :
    (squareMap f g h).right = CommRingCat.ofHom g := (rfl)

/-- The identity square induces the identity morphism of resolutions. -/
@[simp]
lemma squareMap_id (h : (RingHom.id B).comp (algebraMap R B) =
    (algebraMap R B).comp (RingHom.id R)) :
    squareMap (B := B) (C := B) (RingHom.id R) (RingHom.id B) h = 𝟙 _ := by
  ext n x
  · exact DFunLike.congr_fun (stageMap_id (B := B) (n.unop.len + 1)) x
  · rfl

/-- A composite of commutative squares induces the composite morphism of resolutions. -/
@[reassoc]
lemma squareMap_comp (f : R →+* S) (g : B →+* C) (f' : S →+* T) (g' : C →+* D)
    (h : g.comp (algebraMap R B) = (algebraMap S C).comp f)
    (h' : g'.comp (algebraMap S C) = (algebraMap T D).comp f')
    (h'' : (g'.comp g).comp (algebraMap R B) = (algebraMap T D).comp (f'.comp f)) :
    squareMap (f'.comp f) (g'.comp g) h'' = squareMap f g h ≫ squareMap f' g' h' := by
  ext n x
  · exact DFunLike.congr_fun (stageMap_comp f g f' g' (n.unop.len + 1)) x
  · rfl

end TauCeti.PolynomialResolution
