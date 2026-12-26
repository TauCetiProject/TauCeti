/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveAction.Naturality
public import TauCeti.Algebra.Coalgebra.Convolution
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# The scheme action of an affine group on projective space

Let `H` be a commutative Hopf algebra over `R` and `M` an `H`-comodule, the module of homogeneous
linear coordinates of `ℙ = Proj(Sym_R M)`. The universal projective translation gives a
morphism `TauCeti.Comodule.projectiveTranslationMap : ℙ ×_{Spec R} Spec H ⟶ ℙ`. This file proves
that it
satisfies the two laws of an action, as identities of scheme morphisms:

* the counit acts trivially (`TauCeti.Comodule.lift_counit_projectiveTranslationMap`);
* the comultiplication acts by translating twice, first by the right tensor factor and then by
  the left one (`TauCeti.Comodule.lift_comul_projectiveTranslationMap`).

Both are tested on points with values in an arbitrary scheme, so nonreduced groups and
nonreduced test schemes are included. They follow from the specialization of universal
translation along algebra-valued points, and from the fact that projective translation is a
group homomorphism on algebra-valued points for the convolution product.

Consequently the affine group scheme `G = Spec H` acts on `ℙ` in the category of schemes over
`Spec R`, with Mathlib's `ModObj` structure (`TauCeti.Comodule.projectiveModObj`): the action
morphism `G ⊗ ℙ ⟶ ℙ` is universal translation after swapping the factors
(`TauCeti.Comodule.projectiveModObj_smul`). On points with values in any scheme over `Spec R`, a
group point `g` and a point `x` of `ℙ`, `g • x` is universal translation of the pair `(x, g)`
(`TauCeti.Comodule.projectiveModObj_smul_left`). Here `G` is Mathlib's group object
`(Spec H).asOver (Spec R)`, which is the group scheme `hopfSpec` attaches to `H` by definition
(`TauCeti.hopfSpec_obj_eq_asOver`). Translation by a point factoring through an algebra-valued
point is the projective point action of that algebra-valued point
(`TauCeti.Comodule.lift_comp_specMap_projectiveTranslationMap` and
`TauCeti.Comodule.projectiveModObj_smul_left_eq_projectivePointsAction`).

Over a field, an algebraic action of this kind restricts to a closed subscheme `Y` that is
invariant on dense sets of rational points of the group and of `Y`, provided the product of the
group with `Y` is reduced (`CategoryTheory.Over.Hom.modObjOfInvariantPoints`). Applied to a
reduced projective stabilizer in `GLₙ`, acting through the restriction of the standard comodule,
this is meant to give the action of the stabilizer on an invariant curve; that restriction is not
carried out here.

The action on `ℙ` itself needs no flatness, finiteness, smoothness or reducedness hypothesis.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.d–7.f.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §3.2.
* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  Section 2, second lemma, for the action of a projective stabilizer on an invariant curve.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WithConv Opposite
  MonoidalCategory CartesianMonoidalCategory
open TauCeti.SymmetricAlgebra
open scoped TensorProduct MonObj

namespace TauCeti.Comodule

universe u

variable (R H M : Type u) [CommRing R] [CommRing H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M] [Comodule R H M]

section Laws

variable {R H M} {T : Scheme.{u}}

/-- **Translation by an algebra-valued point.** Let `t` be a point of `Spec S` lying over the same
point of `Spec R` as a point `x` of projective space, and `φ : H →ₐ[R] S`. Translating `x` by the
point `t ≫ Spec φ` of `Spec H` is acting on the pair `(x, t)` by the projective point action of
`φ` and projecting back to projective space. -/
@[reassoc]
theorem lift_comp_specMap_projectiveTranslationMap {S : Type u} [CommRing S] [Algebra R S]
    (φ : H →ₐ[R] S) (x : T ⟶ Proj (homogeneousSubmodule R M)) (t : T ⟶ Spec (.of S))
    (ht : x ≫ Proj.toSpecCoeff (homogeneousSubmodule R M) =
      t ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) :
    pullback.lift x (t ≫ Spec.map (CommRingCat.ofHom (φ : H →+* S)))
        (by rw [Category.assoc, Spec.map_algHom_comp_map_algebraMap, ht]) ≫
      projectiveTranslationMap R H M =
    pullback.lift x t ht ≫ (projectivePointsAction R H M S (toConv φ)).asIso.hom ≫
      pullback.fst _ _ := by
  rw [← projectiveTranslationMap_specialize, ← Category.assoc]
  congr 1
  ext <;> simp

/-- **The counit acts trivially.** Translating a point `x` of projective space by the identity
of the group, the point `Spec ε` of `Spec H`, returns `x`. -/
@[reassoc (attr := simp)]
theorem lift_counit_projectiveTranslationMap (x : T ⟶ Proj (homogeneousSubmodule R M)) :
    pullback.lift x (x ≫ Proj.toSpecCoeff (homogeneousSubmodule R M) ≫
        Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom R H : H →+* R)))
        (by simp only [Category.assoc, Spec.map_algHom_comp_map_algebraMap_self,
          Category.comp_id]) ≫
      projectiveTranslationMap R H M = x := by
  have hx : x ≫ Proj.toSpecCoeff (homogeneousSubmodule R M) =
      (x ≫ Proj.toSpecCoeff (homogeneousSubmodule R M)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R R)) := by
    simp only [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
  have hε := lift_comp_specMap_projectiveTranslationMap (M := M) (Bialgebra.counitAlgHom R H) x
    (x ≫ Proj.toSpecCoeff (homogeneousSubmodule R M)) hx
  simp only [Category.assoc] at hε
  rw [hε, Bialgebra.toConv_counitAlgHom, map_one, Aut.one_asIso, Iso.refl_hom, Category.id_comp,
    pullback.lift_fst]

/-- **The comultiplication acts by translating twice.** Let `k` be a point of
`Spec (H ⊗[R] H) = G × G` lying over the same point of `Spec R` as a point `x` of projective
space. Translating `x` by the product of the two components of `k`, its composite with the
spectrum of the comultiplication `Δ`, is translating it first by the right component (the
composite with the spectrum of `ι₂ : h ↦ 1 ⊗ h`) and then by the left one (with
`ι₁ : h ↦ h ⊗ 1`). -/
@[reassoc]
theorem lift_comul_projectiveTranslationMap (x : T ⟶ Proj (homogeneousSubmodule R M))
    (k : T ⟶ Spec (.of (H ⊗[R] H)))
    (hk : x ≫ Proj.toSpecCoeff (homogeneousSubmodule R M) =
      k ≫ Spec.map (CommRingCat.ofHom (algebraMap R (H ⊗[R] H)))) :
    pullback.lift x (k ≫ Spec.map (CommRingCat.ofHom
        (Bialgebra.comulAlgHom R H : H →+* H ⊗[R] H)))
        (by rw [Category.assoc, Spec.map_algHom_comp_map_algebraMap, hk]) ≫
      projectiveTranslationMap R H M =
    pullback.lift
        (pullback.lift x (k ≫ Spec.map (CommRingCat.ofHom
          ((Algebra.TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H) : H →+* H ⊗[R] H)))
          (by rw [Category.assoc, Spec.map_algHom_comp_map_algebraMap, hk]) ≫
          projectiveTranslationMap R H M)
        (k ≫ Spec.map (CommRingCat.ofHom
          ((Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H) : H →+* H ⊗[R] H)))
        (by rw [Category.assoc, projectiveTranslationMap_toSpecCoeff, pullback.lift_snd_assoc,
          Category.assoc, Category.assoc, Spec.map_algHom_comp_map_algebraMap,
          Spec.map_algHom_comp_map_algebraMap]) ≫
      projectiveTranslationMap R H M := by
  set act := projectivePointsAction R H M (H ⊗[R] H)
  have hk' : (pullback.lift x (k ≫ Spec.map (CommRingCat.ofHom
        ((Algebra.TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H) : H →+* H ⊗[R] H)))
        (by rw [Category.assoc, Spec.map_algHom_comp_map_algebraMap, hk]) ≫
        projectiveTranslationMap R H M) ≫ Proj.toSpecCoeff (homogeneousSubmodule R M) =
      k ≫ Spec.map (CommRingCat.ofHom (algebraMap R (H ⊗[R] H))) := by
    rw [Category.assoc, projectiveTranslationMap_toSpecCoeff, pullback.lift_snd_assoc,
      Category.assoc, Spec.map_algHom_comp_map_algebraMap]
  -- The translated pair `(ι₂ • x, k)` is the pair `(x, k)` acted on by `ι₂`.
  have hy : pullback.lift _ k hk' =
      pullback.lift x k hk ≫ (act (toConv Algebra.TensorProduct.includeRight)).asIso.hom := by
    ext
    · rw [pullback.lift_fst, lift_comp_specMap_projectiveTranslationMap, Category.assoc]
    · simp [act]
  rw [lift_comp_specMap_projectiveTranslationMap _ _ k hk,
    lift_comp_specMap_projectiveTranslationMap _ _ k hk', hy,
    Bialgebra.comulPoint_eq_include_mul, map_mul, Aut.mul_asIso, Iso.trans_hom]
  simp only [Category.assoc, act]

/-- `lift_comul_projectiveTranslationMap` with the group points and the translated point given
by equations, for points whose types agree with those of the lemma only up to unfolding. -/
private theorem lift_comul_projectiveTranslationMap_of_eq
    (x y : T ⟶ Proj (homogeneousSubmodule R M)) (a b c : T ⟶ Spec (.of H))
    (k : T ⟶ Spec (.of (H ⊗[R] H)))
    (hk : x ≫ Proj.toSpecCoeff (homogeneousSubmodule R M) =
      k ≫ Spec.map (CommRingCat.ofHom (algebraMap R (H ⊗[R] H))))
    (hxa : x ≫ Proj.toSpecCoeff (homogeneousSubmodule R M) =
      a ≫ Spec.map (CommRingCat.ofHom (algebraMap R H)))
    (hyb : y ≫ Proj.toSpecCoeff (homogeneousSubmodule R M) =
      b ≫ Spec.map (CommRingCat.ofHom (algebraMap R H)))
    (hxc : x ≫ Proj.toSpecCoeff (homogeneousSubmodule R M) =
      c ≫ Spec.map (CommRingCat.ofHom (algebraMap R H)))
    (ha : a = k ≫ Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom R H : H →+* H ⊗[R] H)))
    (hb : b = k ≫ Spec.map (CommRingCat.ofHom
      ((Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H) : H →+* H ⊗[R] H)))
    (hc : c = k ≫ Spec.map (CommRingCat.ofHom
      ((Algebra.TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H) : H →+* H ⊗[R] H)))
    (hy : y = pullback.lift x c hxc ≫ projectiveTranslationMap R H M) :
    pullback.lift x a hxa ≫ projectiveTranslationMap R H M =
      pullback.lift y b hyb ≫ projectiveTranslationMap R H M := by
  subst ha hb hc hy
  exact lift_comul_projectiveTranslationMap x k hk

end Laws

section Action

/-- The action morphism `Spec H ×_{Spec R} ℙ ⟶ ℙ`: universal translation after swapping the two
factors. -/
noncomputable def projectiveSmul :
    (Spec (.of H)).asOver (Spec (.of R)) ⊗ Over.mk (Proj.toSpecCoeff (homogeneousSubmodule R M)) ⟶
      Over.mk (Proj.toSpecCoeff (homogeneousSubmodule R M)) :=
  (β_ _ _).hom ≫ Over.homMk (projectiveTranslationMap R H M) (by
    -- The structure morphisms of `Over.mk` and of `asOver` unfold to `Proj.toSpecCoeff` and to
    -- the spectrum of the algebra map.
    exact (projectiveTranslationMap_toSpecCoeff R H M).trans pullback.condition.symm)

/-- The action morphism is universal translation after swapping the two factors. -/
theorem projectiveSmul_left :
    (projectiveSmul R H M).left =
      (pullbackSymmetry _ _).hom ≫ projectiveTranslationMap R H M := by
  rw [projectiveSmul, Over.comp_left, Over.braiding_hom_left]
  -- The source of `Over.homMk` is a pullback only after unfolding the tensor product in `Over`,
  -- so `Over.homMk_left` is applied as a term rather than by rewriting.
  exact congrArg (_ ≫ ·) (Over.homMk_left _ _)

variable {R H M}

/-- On points, the action morphism is universal translation of the swapped pair. -/
theorem lift_projectiveSmul_left {Z : Over (Spec (.of R))}
    (g : Z ⟶ (Spec (.of H)).asOver (Spec (.of R)))
    (x : Z ⟶ Over.mk (Proj.toSpecCoeff (homogeneousSubmodule R M))) :
    (lift g x ≫ projectiveSmul R H M).left =
      pullback.lift x.left g.left ((Over.w x).trans (Over.w g).symm) ≫
        projectiveTranslationMap R H M := by
  rw [projectiveSmul, lift_braiding_hom_assoc, Over.comp_left, Over.lift_left]
  -- As in `projectiveSmul_left`, `Over.homMk_left` is applied as a term.
  exact congrArg (_ ≫ ·) (Over.homMk_left _ _)

/-- Pairing two points of `Spec H` and passing to `Spec (H ⊗[R] H)`, the left inclusion
`ι₁ : h ↦ h ⊗ 1` recovers the first point. -/
private theorem lift_pullbackSpecIso_hom_includeLeft {T : Scheme.{u}} (a b : T ⟶ Spec (.of H))
    (hab : a ≫ Spec.map (CommRingCat.ofHom (algebraMap R H)) =
      b ≫ Spec.map (CommRingCat.ofHom (algebraMap R H))) :
    pullback.lift a b hab ≫ (pullbackSpecIso R H H).hom ≫ Spec.map (CommRingCat.ofHom
      ((Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H) : H →+* H ⊗[R] H)) = a :=
  (congrArg (_ ≫ ·) (pullbackSpecIso_hom_fst R H H)).trans (pullback.lift_fst _ _ _)

/-- Pairing two points of `Spec H` and passing to `Spec (H ⊗[R] H)`, the right inclusion
`ι₂ : h ↦ 1 ⊗ h` recovers the second point. -/
private theorem lift_pullbackSpecIso_hom_includeRight {T : Scheme.{u}} (a b : T ⟶ Spec (.of H))
    (hab : a ≫ Spec.map (CommRingCat.ofHom (algebraMap R H)) =
      b ≫ Spec.map (CommRingCat.ofHom (algebraMap R H))) :
    pullback.lift a b hab ≫ (pullbackSpecIso R H H).hom ≫ Spec.map (CommRingCat.ofHom
      ((Algebra.TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H) : H →+* H ⊗[R] H)) = b := by
  rw [pullbackSpecIso_hom_snd, pullback.lift_snd]

/-- The identity of the group acts trivially on points of projective space. -/
private theorem one_smul_projectiveSmul {Z : Over (Spec (.of R))}
    (x : Z ⟶ Over.mk (Proj.toSpecCoeff (homogeneousSubmodule R M))) :
    lift (toUnit Z ≫ η[(Spec (.of H)).asOver (Spec (.of R))]) x ≫ projectiveSmul R H M = x := by
  ext1
  rw [lift_projectiveSmul_left]
  have hx : (toUnit Z ≫ η[(Spec (.of H)).asOver (Spec (.of R))]).left =
      x.left ≫ Proj.toSpecCoeff (homogeneousSubmodule R M) ≫
        Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom R H : H →+* R)) := by
    rw [Over.comp_left, one_spec_asOver_spec_left, Over.toUnit_left, ← Over.w x]
    -- `(Over.mk f).hom` is `f` by unfolding `Over.mk`.
    exact Category.assoc _ _ _
  simp only [hx]
  exact lift_counit_projectiveTranslationMap x.left

/-- A product of group points acts as the composite of their actions on points. -/
private theorem mul_smul_projectiveSmul {Z : Over (Spec (.of R))}
    (g h : Z ⟶ (Spec (.of H)).asOver (Spec (.of R)))
    (x : Z ⟶ Over.mk (Proj.toSpecCoeff (homogeneousSubmodule R M))) :
    lift (g * h) x ≫ projectiveSmul R H M =
      lift g (lift h x ≫ projectiveSmul R H M) ≫ projectiveSmul R H M := by
  ext1
  rw [lift_projectiveSmul_left, lift_projectiveSmul_left]
  -- The pair `(g, h)` is a point `k` of `Spec (H ⊗[R] H)`.
  set k := pullback.lift g.left h.left ((Over.w g).trans (Over.w h).symm) ≫
    (pullbackSpecIso R H H).hom
  -- `g`, `h` and `g * h` are morphisms to `Spec H` only after unfolding `asOver`, and `x` one to
  -- `Proj` only after unfolding `Over.mk`, so most identities below are assembled as terms.
  have hgh : (g * h).left = k ≫ Spec.map (CommRingCat.ofHom
      (Bialgebra.comulAlgHom R H : H →+* H ⊗[R] H)) := by
    rw [Hom.mul_def, Over.comp_left, mul_spec_asOver_spec_left, Over.lift_left]
    exact (Category.assoc _ _ _).symm
  have hg : g.left = k ≫ Spec.map (CommRingCat.ofHom
      ((Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H) : H →+* H ⊗[R] H)) :=
    ((Category.assoc _ _ _).trans (lift_pullbackSpecIso_hom_includeLeft _ _ _)).symm
  have hh : h.left = k ≫ Spec.map (CommRingCat.ofHom
      ((Algebra.TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H) : H →+* H ⊗[R] H)) :=
    ((Category.assoc _ _ _).trans (lift_pullbackSpecIso_hom_includeRight _ _ _)).symm
  have hxh : x.left ≫ Proj.toSpecCoeff (homogeneousSubmodule R M) =
      h.left ≫ Spec.map (CommRingCat.ofHom (algebraMap R H)) :=
    (Over.w x).trans (Over.w h).symm
  have hk : x.left ≫ Proj.toSpecCoeff (homogeneousSubmodule R M) =
      k ≫ Spec.map (CommRingCat.ofHom (algebraMap R (H ⊗[R] H))) :=
    hxh.trans ((congrArg (· ≫ _) hh).trans ((Category.assoc _ _ _).trans
      (congrArg (k ≫ ·) (Spec.map_algHom_comp_map_algebraMap _))))
  exact lift_comul_projectiveTranslationMap_of_eq x.left _ _ _ _ k hk _ _ _ hgh hg hh
    (lift_projectiveSmul_left h x)

/-- Group points with values in `Z` act on the points of projective space with values in `Z`,
the values of the functor represented by projective space, through the action morphism. -/
@[instance_reducible]
private noncomputable def pointsMulAction (Z : Over (Spec (.of R))) :
    MulAction (Z ⟶ (Spec (.of H)).asOver (Spec (.of R)))
      ((yoneda.obj (Over.mk (Proj.toSpecCoeff (homogeneousSubmodule R M)))).obj (op Z)) where
  smul g x := lift g x ≫ projectiveSmul R H M
  one_smul x := by
    rw [Hom.one_def]
    exact one_smul_projectiveSmul x
  mul_smul g h x := mul_smul_projectiveSmul g h x

attribute [local instance] pointsMulAction

/-- The action on points is natural in the test object. -/
private theorem map_smul_pointsMulAction ⦃Z Z' : Over (Spec (.of R))⦄ (f : Z' ⟶ Z)
    (g : Z ⟶ (Spec (.of H)).asOver (Spec (.of R)))
    (x : (yoneda.obj (Over.mk (Proj.toSpecCoeff (homogeneousSubmodule R M)))).obj (op Z)) :
    (yoneda.obj (Over.mk (Proj.toSpecCoeff (homogeneousSubmodule R M)))).map f.op (g • x) =
      (f ≫ g) •
        (yoneda.obj (Over.mk (Proj.toSpecCoeff (homogeneousSubmodule R M)))).map f.op x :=
  comp_lift_assoc f g x (projectiveSmul R H M)

variable (R H M) in
/-- **The algebraic action of an affine group on projective space.** The affine group scheme
`Spec H` over `Spec R` acts on `Proj(Sym_R M)` by universal projective translation, for every
`H`-comodule `M`. -/
@[instance_reducible]
noncomputable def projectiveModObj :
    ModObj ((Spec (.of H)).asOver (Spec (.of R)))
      (Over.mk (Proj.toSpecCoeff (homogeneousSubmodule R M))) :=
  TauCeti.ModObj.ofRepresentableBy _ map_smul_pointsMulAction
    (Functor.RepresentableBy.yoneda (Over.mk (Proj.toSpecCoeff (homogeneousSubmodule R M))))

/-- A group point `g` translates a point `x` of projective space, both with values in the same
scheme over `Spec R`, by the action morphism applied to the pair `(g, x)`. -/
theorem projectiveModObj_smul_eq {Z : Over (Spec (.of R))}
    (g : Z ⟶ (Spec (.of H)).asOver (Spec (.of R)))
    (x : Z ⟶ Over.mk (Proj.toSpecCoeff (homogeneousSubmodule R M))) :
    letI := projectiveModObj R H M
    g • x = lift g x ≫ projectiveSmul R H M :=
  -- The `homEquiv` of `Functor.RepresentableBy.yoneda` is the identity
  -- (`Functor.RepresentableBy.coyoneda_homEquiv`), and the action on its values is
  -- `pointsMulAction`, whose scalar multiplication is this composite by definition.
  TauCeti.ModObj.homEquiv_smul_ofRepresentableBy map_smul_pointsMulAction
    (Functor.RepresentableBy.yoneda (Over.mk (Proj.toSpecCoeff (homogeneousSubmodule R M))))
    g x

/-- The action morphism of `projectiveModObj` is `projectiveSmul`. -/
theorem projectiveModObj_smul :
    letI := projectiveModObj R H M
    γ[(Spec (.of H)).asOver (Spec (.of R)),
      Over.mk (Proj.toSpecCoeff (homogeneousSubmodule R M))] = projectiveSmul R H M := by
  let := projectiveModObj R H M
  have h := projectiveModObj_smul_eq (R := R) (H := H) (M := M) (fst _ _) (snd _ _)
  rwa [Hom.smul_def, lift_fst_snd, Category.id_comp, Category.id_comp] at h

/-- On points with values in any scheme over `Spec R`, a group point `g` translates a point `x`
of projective space by universal translation of the pair `(x, g)`. -/
@[simp]
theorem projectiveModObj_smul_left {Z : Over (Spec (.of R))}
    (g : Z ⟶ (Spec (.of H)).asOver (Spec (.of R)))
    (x : Z ⟶ Over.mk (Proj.toSpecCoeff (homogeneousSubmodule R M))) :
    letI := projectiveModObj R H M
    (g • x).left =
      pullback.lift x.left g.left ((Over.w x).trans (Over.w g).symm) ≫
        projectiveTranslationMap R H M := by
  rw [projectiveModObj_smul_eq, lift_projectiveSmul_left]

/-- A group point `g` whose underlying morphism factors as `t ≫ Spec φ` through an algebra-valued
point `φ : H →ₐ[R] S` translates a point `x` of projective space by the projective point action of
`φ` on the pair `(x, t)`. -/
theorem projectiveModObj_smul_left_eq_projectivePointsAction {Z : Over (Spec (.of R))}
    {S : Type u} [CommRing S] [Algebra R S] (φ : H →ₐ[R] S)
    (g : Z ⟶ (Spec (.of H)).asOver (Spec (.of R)))
    (x : Z ⟶ Over.mk (Proj.toSpecCoeff (homogeneousSubmodule R M))) (t : Z.left ⟶ Spec (.of S))
    (ht : x.left ≫ Proj.toSpecCoeff (homogeneousSubmodule R M) =
      t ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (hg : g.left = t ≫ Spec.map (CommRingCat.ofHom (φ : H →+* S))) :
    letI := projectiveModObj R H M
    (g • x).left = pullback.lift x.left t ht ≫
      (projectivePointsAction R H M S (toConv φ)).asIso.hom ≫ pullback.fst _ _ := by
  rw [projectiveModObj_smul_left, ← lift_comp_specMap_projectiveTranslationMap]
  simp only [hg]
  -- The two sides differ only in the structure morphism of `Spec H` over which the pullback is
  -- formed: `((Spec H).asOver _).hom` on the left, the spectrum of the algebra map on the right.
  -- These agree by unfolding `asOver`.
  rfl

end Action

end TauCeti.Comodule
