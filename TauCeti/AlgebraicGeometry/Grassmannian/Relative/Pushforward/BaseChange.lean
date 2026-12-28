/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Comap.Pullback
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Pushforward
public import TauCeti.AlgebraicGeometry.Modules.Algebra.Pushforward.BaseChange

import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.HomExt

/-!
# Base change of the universal quotient closed subscheme of an affine morphism

For an affine morphism `π : G ⟶ X` and a morphism `f : Y ⟶ X`, write `π' : G ×_X Y ⟶ Y` for the
base change. This file proves that the universal quotient closed subscheme
(`AlgebraicGeometry.Scheme.Hom.grassmannianUniversalIdeal`) of
`G(k, π'_* 𝒪_{G ×_X Y}) ×_Y (G ×_X Y)` is the inverse image of that of `G(k, π_* 𝒪_G) ×_X G`
along the comparison of ambient schemes, which is
`CategoryTheory.Over.pullbackGrassmannianHom` on the Grassmannians and the projection
`G ×_X Y ⟶ G` on the second factors. This is how base change of the universal family over the
Hopf-ideal locus reduces to base change of the closed subscheme of Hopf ideals
(`CategoryTheory.Over.isPullback_pullbackGrassmannianHom_grassmannianHopfIdealLocus`).

The proof is local. Over affine opens `U` of `X` and `V ≤ f⁻¹ U` of `Y`, pullback of functions
along `(G ×_X Y) ×_Y Spec Γ(Y, V) ⟶ G ×_X Spec Γ(X, U)` exhibits the coordinate algebra of the
source as the base change of that of the target along `Γ(X, U) → Γ(Y, V)`
(`CategoryTheory.Over.isBaseChange_pullbackAffineOpensAlgHom`). On the parts over `V` and `U` the
comparison of Grassmannians is then the morphism of Grassmannian schemes along this base change
(`CategoryTheory.Over.grassmannianι_pullbackGrassmannianHom`), and the construction of the
universal quotient over an affine base commutes with base change
(`IsBaseChange.comap_grassmannianPullbackHom_schemeUniversalIdeal`). The parts over such `V` cover
`G(k, π'_* 𝒪_{G ×_X Y}) ×_Y (G ×_X Y)`.

## Main definitions

* `CategoryTheory.Over.pullbackGrassmannianHom G f k`: the comparison
  `G(k, π'_* 𝒪_{G ×_X Y}) ⟶ G(k, π_* 𝒪_G)` of relative Grassmannians, induced by
  `f^* π_* 𝒪_G ≅ π'_* 𝒪_{G ×_X Y}` (`CategoryTheory.Over.pullbackFunctionAlgebraIso`).
* `CategoryTheory.Over.pullbackGrassmannianPullbackHom G f k`: the comparison
  `G(k, π'_* 𝒪_{G ×_X Y}) ×_Y (G ×_X Y) ⟶ G(k, π_* 𝒪_G) ×_X G`.
* `CategoryTheory.Over.pullbackGrassmannianUniversalIdealMap G f k`: its restriction to the
  universal quotient closed subschemes.

## Main results

* `CategoryTheory.Over.isPullback_pullbackGrassmannianHom`: the comparison exhibits the relative
  Grassmannian of `G ×_X Y` as the base change of that of `G`.
* `CategoryTheory.Over.grassmannianι_pullbackGrassmannianHom`: the comparison of relative
  Grassmannians over an affine pair of opens.
* `CategoryTheory.Over.isPullback_pullbackGrassmannianPullbackHom_fst`: the source of the
  comparison of ambient schemes is the base change of its target along the comparison of
  Grassmannians.
* `CategoryTheory.Over.comap_pullbackGrassmannianPullbackHom_grassmannianUniversalIdeal`:
  **base change of the universal quotient closed subscheme**.
* `CategoryTheory.Over.isPullback_pullbackGrassmannianUniversalIdealMap`: the same, as a
  cartesian square of closed subschemes over the Grassmannians.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, for
  the Grassmannian, its universal quotient and their base change.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §6.5, for the parameter scheme
  of finite locally free subgroup schemes.
-/

public section

universe u

open CategoryTheory Limits TensorProduct AlgebraicGeometry Module.Grassmannian
  Scheme.IdealSheafData

namespace CategoryTheory.Over

variable {X Y : Scheme.{u}} (G : Over X) (f : Y ⟶ X)

section Grassmannian

variable [IsAffineHom G.hom] (k : ℕ)

/-- The **comparison of relative Grassmannians along a base change**: for an affine morphism
`π : G ⟶ X` and a morphism `f : Y ⟶ X`, the morphism `G(k, π'_* 𝒪_{G ×_X Y}) ⟶ G(k, π_* 𝒪_G)`
over `f` induced by the isomorphism `f^* π_* 𝒪_G ≅ π'_* 𝒪_{G ×_X Y}`
(`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianPullbackHom`), that is, the closed immersion
`G(k, π'_* 𝒪_{G ×_X Y}) ⟶ G(k, f^* π_* 𝒪_G)` followed by the base change comparison
`G(k, f^* π_* 𝒪_G) ⟶ G(k, π_* 𝒪_G)`. It exhibits its source as the base change of its target
(`CategoryTheory.Over.isPullback_pullbackGrassmannianHom`). -/
noncomputable def pullbackGrassmannianHom :
    ((Over.pullback f).obj G).hom.pushforwardStructureAlgebra.X.grassmannian k ⟶
      G.hom.pushforwardStructureAlgebra.X.grassmannian k :=
  (pullbackFunctionAlgebraIso G f).hom.grassmannianPullbackHom k

/-- `CategoryTheory.Over.pullbackGrassmannianHom` is the morphism of relative Grassmannians
induced by the isomorphism `f^* π_* 𝒪_G ≅ π'_* 𝒪_{G ×_X Y}`. -/
theorem pullbackGrassmannianHom_def :
    G.pullbackGrassmannianHom f k =
      (pullbackFunctionAlgebraIso G f).hom.grassmannianPullbackHom k :=
  (rfl)

/-- `CategoryTheory.Over.pullbackGrassmannianHom` lies over `f`. -/
@[reassoc (attr := simp)]
theorem pullbackGrassmannianHom_toBase :
    G.pullbackGrassmannianHom f k ≫ Scheme.Modules.grassmannianToBase _ k =
      Scheme.Modules.grassmannianToBase _ k ≫ f :=
  Scheme.Modules.Hom.grassmannianPullbackHom_toBase _ k

/-- **Base change of the relative Grassmannian of the function algebra.** The relative Grassmannian
of the function algebra of `G ×_X Y` is the fibre product of that of `G` with `Y` over `X`, through
`CategoryTheory.Over.pullbackGrassmannianHom`. -/
theorem isPullback_pullbackGrassmannianHom :
    IsPullback (Scheme.Modules.grassmannianToBase _ k) (G.pullbackGrassmannianHom f k) f
      (Scheme.Modules.grassmannianToBase G.hom.pushforwardStructureAlgebra.X k) :=
  (pullbackFunctionAlgebraIso G f).hom.isPullback_grassmannianPullbackHom k

end Grassmannian

section AffineOpens

variable [IsAffineHom G.hom] {U : X.affineOpens} {V : Y.affineOpens} (h : V.val ≤ f ⁻¹ᵁ U.val)

/-- **The comparison of relative Grassmannians over an affine pair.** For affine opens `U` of `X`
and `V ≤ f⁻¹ U` of `Y`, on the part over `V` the comparison
`G(k, π'_* 𝒪_{G ×_X Y}) ⟶ G(k, π_* 𝒪_G)` is, through the identifications of sections with
coordinate algebras (`AlgebraicGeometry.Scheme.Hom.pushforwardSectionsLinearEquiv`), the morphism
of Grassmannian schemes along the base change of coordinate algebras
`CategoryTheory.Over.isBaseChange_pullbackAffineOpensAlgHom`, followed by the inclusion of the part
over `U`. -/
theorem grassmannianι_pullbackGrassmannianHom (k : ℕ) :
    letI := (f.appLE U.val V.val h).hom.toAlgebra
    letI := pullbackAffineOpensAlgebra G f V.property h
    haveI := isScalarTower_pullbackAffineOpensAlgebra G f V.property h
    Scheme.Modules.grassmannianι ((Over.pullback f).obj G).hom.pushforwardStructureAlgebra.X k V ≫
        G.pullbackGrassmannianHom f k =
      (schemeIsoOfLinearEquiv k
          (((Over.pullback f).obj G).hom.pushforwardSectionsLinearEquiv V.property)).hom ≫
        (isBaseChange_pullbackAffineOpensAlgHom G f U.property V.property
          h).grassmannianSchemeHom k ≫
        (schemeIsoOfLinearEquiv k (G.hom.pushforwardSectionsLinearEquiv U.property)).inv ≫
        Scheme.Modules.grassmannianι G.hom.pushforwardStructureAlgebra.X k U := by
  let := (f.appLE U.val V.val h).hom.toAlgebra
  let := pullbackAffineOpensAlgebra G f V.property h
  have := isScalarTower_pullbackAffineOpensAlgebra G f V.property h
  let E := G.hom.pushforwardStructureAlgebra.X
  let p := (pullbackFunctionAlgebraIso G f).hom
  -- the sections of `f^* π_* 𝒪_G ≅ π'_* 𝒪_{G ×_X Y}` over `V`
  let ε := Scheme.Modules.sectionsLinearEquiv (pullbackFunctionAlgebraIso G f) V.val
  let := Module.compHom Γ((Scheme.Modules.pullback f).obj E, V.val) (f.appLE U.val V.val h).hom
  have := IsScalarTower.of_compHom Γ(X, U.val) Γ(Y, V.val)
    Γ((Scheme.Modules.pullback f).obj E, V.val)
  have hs := f.isBaseChange_pullbackSectionsLE_appLE E U.property V.property h
  -- the closed immersion induced by the isomorphism `p` on sections is the isomorphism induced by
  -- the inverse of `ε`
  have hp : (p.appₗ V.val).grassmannianComap
      (p.appₗ_surjective_of_epi_of_isAffineOpen V.val V.property) k =
        (schemeIsoOfLinearEquiv k ε.symm).hom := by
    rw [← schemeIsoOfLinearEquiv_hom_comp_grassmannianComap (LinearEquiv.refl _ _) ε.symm
      (p.appₗ V.val) _ (LinearMap.ext fun x ↦ ?_), schemeIsoOfLinearEquiv_refl, Iso.refl_hom,
      Category.id_comp]
    exact (Scheme.Modules.Hom.appₗ_apply p V.val _).trans
      ((Scheme.Modules.sectionsLinearEquiv_apply _ _ _).symm.trans (ε.apply_symm_apply x))
  have key := IsBaseChange.grassmannianSchemeHom_comp_schemeIsoOfLinearEquiv_hom hs
    (isBaseChange_pullbackAffineOpensAlgHom G f U.property V.property h) (k := k)
    (G.hom.pushforwardSectionsLinearEquiv U.property)
    (ε.trans (((Over.pullback f).obj G).hom.pushforwardSectionsLinearEquiv V.property))
    fun s ↦ (pullbackAffineOpensAlgHom_apply G f U.property V.property h _).trans
      (pullbackAffineOpensMap_appTop_eq G f U.property V.property h s)
  have key' : hs.grassmannianSchemeHom k =
      (schemeIsoOfLinearEquiv k
          (ε.trans (((Over.pullback f).obj G).hom.pushforwardSectionsLinearEquiv V.property))).hom ≫
        (isBaseChange_pullbackAffineOpensAlgHom G f U.property V.property
          h).grassmannianSchemeHom k ≫
        (schemeIsoOfLinearEquiv k (G.hom.pushforwardSectionsLinearEquiv U.property)).inv :=
    ((Iso.eq_comp_inv _).mpr key).trans (Category.assoc _ _ _)
  rw [pullbackGrassmannianHom_def, Scheme.Modules.Hom.grassmannianPullbackHom_def,
    Scheme.Modules.Hom.grassmannianι_grassmannianComap_assoc,
    f.grassmannianι_pullbackGrassmannianHom E k h, hp, key']
  -- `G(k, ε)⁻¹ ≫ G(k, ε ≫ e) = G(k, e)`, proved for arbitrary modules: on the sections of
  -- `π'_* 𝒪_{G ×_X Y}` the module structure from the sheaf of modules and the one from the sheaf of
  -- algebras agree only up to unfolding, which blocks rewriting in the goal
  have c {R M M' M'' : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
      [Module R M'] [AddCommGroup M''] [Module R M''] (ε : M ≃ₗ[R] M') (e : M' ≃ₗ[R] M'') :
      (schemeIsoOfLinearEquiv k ε.symm).hom ≫ (schemeIsoOfLinearEquiv k (ε.trans e)).hom =
        (schemeIsoOfLinearEquiv k e).hom := by
    rw [schemeIsoOfLinearEquiv_trans, Iso.trans_hom, ← schemeIsoOfLinearEquiv_symm, Iso.symm_hom,
      Iso.inv_hom_id_assoc]
  exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm).trans
    ((congrArg (· ≫ _) (c ε _)).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

end AffineOpens

section UniversalIdeal

variable [IsAffineHom G.hom] (k : ℕ)

/-- The comparison `G(k, π'_* 𝒪_{G ×_X Y}) ×_Y (G ×_X Y) ⟶ G(k, π_* 𝒪_G) ×_X G` of the ambient
schemes of the universal quotient closed subschemes, given by
`CategoryTheory.Over.pullbackGrassmannianHom` on the Grassmannians and by the projection
`G ×_X Y ⟶ G` on the second factors. -/
noncomputable def pullbackGrassmannianPullbackHom :
    Limits.pullback (Scheme.Modules.grassmannianToBase
        ((Over.pullback f).obj G).hom.pushforwardStructureAlgebra.X k)
        ((Over.pullback f).obj G).hom ⟶
      Limits.pullback (Scheme.Modules.grassmannianToBase G.hom.pushforwardStructureAlgebra.X k)
        G.hom :=
  Limits.pullback.map _ _ _ _ (G.pullbackGrassmannianHom f k) (Limits.pullback.fst G.hom f) f
    (pullbackGrassmannianHom_toBase G f k).symm Limits.pullback.condition.symm

/-- `CategoryTheory.Over.pullbackGrassmannianPullbackHom` is
`CategoryTheory.Over.pullbackGrassmannianHom` on the Grassmannian factors. -/
@[reassoc (attr := simp)]
theorem pullbackGrassmannianPullbackHom_fst :
    G.pullbackGrassmannianPullbackHom f k ≫ Limits.pullback.fst _ _ =
      Limits.pullback.fst _ _ ≫ G.pullbackGrassmannianHom f k :=
  Limits.pullback.lift_fst _ _ _

/-- `CategoryTheory.Over.pullbackGrassmannianPullbackHom` is the projection `G ×_X Y ⟶ G` on the
second factors. -/
@[reassoc (attr := simp)]
theorem pullbackGrassmannianPullbackHom_snd :
    G.pullbackGrassmannianPullbackHom f k ≫ Limits.pullback.snd _ _ =
      Limits.pullback.snd _ _ ≫ Limits.pullback.fst G.hom f :=
  Limits.pullback.lift_snd _ _ _

/-- `CategoryTheory.Over.pullbackGrassmannianPullbackHom` exhibits its source as the base change of
its target along the comparison of Grassmannians `CategoryTheory.Over.pullbackGrassmannianHom`. -/
theorem isPullback_pullbackGrassmannianPullbackHom_fst :
    IsPullback (G.pullbackGrassmannianPullbackHom f k) (Limits.pullback.fst _ _)
      (Limits.pullback.fst _ _) (G.pullbackGrassmannianHom f k) := by
  have H := (IsPullback.of_hasPullback (Scheme.Modules.grassmannianToBase
      ((Over.pullback f).obj G).hom.pushforwardStructureAlgebra.X k)
      ((Over.pullback f).obj G).hom).flip.paste_horiz (IsPullback.of_hasPullback G.hom f)
  rw [← pullbackGrassmannianPullbackHom_snd, ← pullbackGrassmannianHom_toBase] at H
  exact H.of_right (pullbackGrassmannianPullbackHom_fst G f k) (IsPullback.of_hasPullback _ _).flip

variable {f} {U : X.affineOpens} {V : Y.affineOpens} (h : V.val ≤ f ⁻¹ᵁ U.val)

/-- The comparison `G(k, Γ(π'_* 𝒪_{G ×_X Y}, V)) ⟶ G(k, Γ(π_* 𝒪_G, U))` of the charts of the
relative Grassmannians over affine opens `V ≤ f⁻¹ U`
(`CategoryTheory.Over.grassmannianι_pullbackGrassmannianHom`). -/
private noncomputable def pullbackGrassmannianChartHom :
    Scheme.Modules.grassmannianChart ((Over.pullback f).obj G).hom.pushforwardStructureAlgebra.X
        k V ⟶
      Scheme.Modules.grassmannianChart G.hom.pushforwardStructureAlgebra.X k U :=
  letI := (f.appLE U.val V.val h).hom.toAlgebra
  letI := pullbackAffineOpensAlgebra G f V.property h
  haveI := isScalarTower_pullbackAffineOpensAlgebra G f V.property h
  (schemeIsoOfLinearEquiv k
      (((Over.pullback f).obj G).hom.pushforwardSectionsLinearEquiv V.property)).hom ≫
    (isBaseChange_pullbackAffineOpensAlgHom G f U.property V.property h).grassmannianSchemeHom k ≫
    (schemeIsoOfLinearEquiv k (G.hom.pushforwardSectionsLinearEquiv U.property)).inv

/-- `CategoryTheory.Over.grassmannianι_pullbackGrassmannianHom`, through the comparison of
charts. -/
@[reassoc]
private theorem grassmannianι_pullbackGrassmannianHom_eq :
    Scheme.Modules.grassmannianι ((Over.pullback f).obj G).hom.pushforwardStructureAlgebra.X k V ≫
        G.pullbackGrassmannianHom f k =
      pullbackGrassmannianChartHom G k h ≫
        Scheme.Modules.grassmannianι G.hom.pushforwardStructureAlgebra.X k U :=
  -- reassociate by explicit steps: `simp only [Category.assoc]` makes no progress, as the target
  -- is not type-correct at implicit transparency (the module structures on the sections of
  -- `π_* 𝒪_G` from the sheaf of modules and from the sheaf of algebras agree only up to unfolding)
  (grassmannianι_pullbackGrassmannianHom G f h k).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

/-- The comparison of charts lies over `Spec Γ(Y, V) ⟶ Spec Γ(X, U)`. -/
@[reassoc]
private theorem pullbackGrassmannianChartHom_toSpec :
    pullbackGrassmannianChartHom G k h ≫ toSpec Γ(X, U.val)
        Γ(G.hom.pushforwardStructureAlgebra.X, U.val) k =
      toSpec Γ(Y, V.val) Γ(((Over.pullback f).obj G).hom.pushforwardStructureAlgebra.X, V.val) k ≫
        Spec.map (f.appLE U.val V.val h) := by
  let := (f.appLE U.val V.val h).hom.toAlgebra
  let := pullbackAffineOpensAlgebra G f V.property h
  have := isScalarTower_pullbackAffineOpensAlgebra G f V.property h
  -- each of the three factors lies over the corresponding morphism of spectra; the steps are
  -- explicit because `rw [Category.assoc]` fails, the target not being type-correct at implicit
  -- transparency (see `grassmannianι_pullbackGrassmannianHom_eq`)
  exact (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Iso.inv_comp_eq _).mpr (schemeIsoOfLinearEquiv_hom_toSpec _).symm)))).trans <|
    ((congrArg (_ ≫ ·) ((isBaseChange_pullbackAffineOpensAlgHom G f U.property V.property
      h).grassmannianSchemeHom_toSpec k)).trans (Category.assoc _ _ _).symm).trans
    (congrArg (· ≫ _) (schemeIsoOfLinearEquiv_hom_toSpec _))

/-- Through the identifications of sections with coordinate algebras, the comparison of charts is
the morphism of Grassmannian schemes along the base change of coordinate algebras. -/
private theorem pullbackGrassmannianChartHom_schemeIsoOfLinearEquiv_hom :
    letI := (f.appLE U.val V.val h).hom.toAlgebra
    letI := pullbackAffineOpensAlgebra G f V.property h
    haveI := isScalarTower_pullbackAffineOpensAlgebra G f V.property h
    pullbackGrassmannianChartHom G k h ≫
        (schemeIsoOfLinearEquiv k (G.hom.pushforwardSectionsLinearEquiv U.property)).hom =
      (schemeIsoOfLinearEquiv k
          (((Over.pullback f).obj G).hom.pushforwardSectionsLinearEquiv V.property)).hom ≫
        (isBaseChange_pullbackAffineOpensAlgHom G f U.property V.property h).grassmannianSchemeHom
          k :=
  -- cancel `G(k, e_U)⁻¹ ≫ G(k, e_U)` by explicit steps: `simp` makes no progress, the target not
  -- being type-correct at implicit transparency (see `grassmannianι_pullbackGrassmannianHom_eq`)
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))))

/-- The comparison of the parts of the ambient schemes over the affine opens `V` of `Y` and `U` of
`X`, for `V ≤ f⁻¹ U`. -/
private noncomputable def pullbackGrassmannianPullbackChartMap :
    Limits.pullback (Limits.pullback.fst (Scheme.Modules.grassmannianToBase
        ((Over.pullback f).obj G).hom.pushforwardStructureAlgebra.X k)
        ((Over.pullback f).obj G).hom)
        (Scheme.Modules.grassmannianι ((Over.pullback f).obj G).hom.pushforwardStructureAlgebra.X
          k V) ⟶
      Limits.pullback (Limits.pullback.fst (Scheme.Modules.grassmannianToBase
        G.hom.pushforwardStructureAlgebra.X k) G.hom)
        (Scheme.Modules.grassmannianι G.hom.pushforwardStructureAlgebra.X k U) :=
  Limits.pullback.lift (Limits.pullback.fst _ _ ≫ G.pullbackGrassmannianPullbackHom f k)
    (Limits.pullback.snd _ _ ≫ pullbackGrassmannianChartHom G k h) <| by
    rw [Category.assoc, pullbackGrassmannianPullbackHom_fst, Limits.pullback.condition_assoc,
      grassmannianι_pullbackGrassmannianHom_eq, Category.assoc]

/-- The comparison of parts is `CategoryTheory.Over.pullbackGrassmannianPullbackHom` on the first
factors. -/
@[reassoc]
private theorem pullbackGrassmannianPullbackChartMap_fst :
    pullbackGrassmannianPullbackChartMap G k h ≫ Limits.pullback.fst _ _ =
      Limits.pullback.fst _ _ ≫ G.pullbackGrassmannianPullbackHom f k :=
  Limits.pullback.lift_fst _ _ _

/-- The comparison of parts is the comparison of charts on the second factors. -/
@[reassoc]
private theorem pullbackGrassmannianPullbackChartMap_snd :
    pullbackGrassmannianPullbackChartMap G k h ≫ Limits.pullback.snd _ _ =
      Limits.pullback.snd _ _ ≫ pullbackGrassmannianChartHom G k h :=
  Limits.pullback.lift_snd _ _ _

/-- The comparison of parts lies over `CategoryTheory.Over.pullbackAffineOpensMap`. -/
@[reassoc]
private theorem pullbackGrassmannianPullbackChartMap_grassmannianPullbackToPullbackFromSpec :
    pullbackGrassmannianPullbackChartMap G k h ≫
        G.hom.grassmannianPullbackToPullbackFromSpec k U =
      ((Over.pullback f).obj G).hom.grassmannianPullbackToPullbackFromSpec k V ≫
        pullbackAffineOpensMap G f U.property V.property h :=
  Limits.pullback.hom_ext
    (by rw [Category.assoc, Category.assoc, pullbackAffineOpensMap_fst G f U.property V.property h,
      Scheme.Hom.grassmannianPullbackToPullbackFromSpec_fst,
      Scheme.Hom.grassmannianPullbackToPullbackFromSpec_fst_assoc,
      pullbackGrassmannianPullbackChartMap_fst_assoc G k h, pullbackGrassmannianPullbackHom_snd])
    (by rw [Category.assoc, Category.assoc, pullbackAffineOpensMap_snd G f U.property V.property h,
      Scheme.Hom.grassmannianPullbackToPullbackFromSpec_snd,
      Scheme.Hom.grassmannianPullbackToPullbackFromSpec_snd_assoc,
      pullbackGrassmannianPullbackChartMap_snd_assoc G k h,
      pullbackGrassmannianChartHom_toSpec G k h])

/-- Through the chart maps, the comparison of parts is the comparison of the fibre products over
the affine bases along the base change of coordinate algebras. -/
private theorem pullbackGrassmannianPullbackChartMap_grassmannianPullbackChartHom :
    letI := (f.appLE U.val V.val h).hom.toAlgebra
    letI := pullbackAffineOpensAlgebra G f V.property h
    haveI := isScalarTower_pullbackAffineOpensAlgebra G f V.property h
    pullbackGrassmannianPullbackChartMap G k h ≫ G.hom.grassmannianPullbackChartHom k U =
      ((Over.pullback f).obj G).hom.grassmannianPullbackChartHom k V ≫
        (isBaseChange_pullbackAffineOpensAlgHom G f U.property V.property h).grassmannianPullbackHom
          k := by
  let := (f.appLE U.val V.val h).hom.toAlgebra
  let := pullbackAffineOpensAlgebra G f V.property h
  have := isScalarTower_pullbackAffineOpensAlgebra G f V.property h
  refine Limits.pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, Scheme.Hom.grassmannianPullbackChartHom_fst,
      IsBaseChange.grassmannianPullbackHom_fst, Scheme.Hom.grassmannianPullbackChartHom_fst_assoc]
    -- explicit steps: `rw` with the `_assoc` forms of these lemmas fails, the target not being
    -- type-correct at implicit transparency (see `grassmannianι_pullbackGrassmannianHom_eq`)
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) (pullbackGrassmannianPullbackChartMap_snd G k h)).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (pullbackGrassmannianChartHom_schemeIsoOfLinearEquiv_hom G k h)).trans
      (Category.assoc _ _ _).symm
  · rw [Category.assoc, Category.assoc, Scheme.Hom.grassmannianPullbackChartHom_snd,
      IsBaseChange.grassmannianPullbackHom_snd, Scheme.Hom.grassmannianPullbackChartHom_snd_assoc,
      pullbackGrassmannianPullbackChartMap_grassmannianPullbackToPullbackFromSpec_assoc G k h,
      ofHom_pullbackAffineOpensAlgHom G f U.property V.property h]
    exact congrArg (_ ≫ ·) (Scheme.isoSpec_hom_naturality _).symm

variable (f)

/-- **Base change of the universal quotient closed subscheme.** For a morphism `f : Y ⟶ X` and an
affine morphism `π : G ⟶ X`, the inverse image of the universal quotient closed subscheme of
`G(k, π_* 𝒪_G) ×_X G` under `CategoryTheory.Over.pullbackGrassmannianPullbackHom` is the universal
quotient closed subscheme of `G(k, π'_* 𝒪_{G ×_X Y}) ×_Y (G ×_X Y)`. -/
@[simp]
theorem comap_pullbackGrassmannianPullbackHom_grassmannianUniversalIdeal :
    (G.hom.grassmannianUniversalIdeal k).comap (G.pullbackGrassmannianPullbackHom f k) =
      ((Over.pullback f).obj G).hom.grassmannianUniversalIdeal k := by
  refine Scheme.IdealSheafData.ext_of_comap_iSup_opensRange_eq_top
    (ι := {V : Y.affineOpens // ∃ U : X.affineOpens, V.val ≤ f ⁻¹ᵁ U.val})
    (fun V ↦ Limits.pullback.fst (Limits.pullback.fst (Scheme.Modules.grassmannianToBase
        ((Over.pullback f).obj G).hom.pushforwardStructureAlgebra.X k)
        ((Over.pullback f).obj G).hom)
      (Scheme.Modules.grassmannianι ((Over.pullback f).obj G).hom.pushforwardStructureAlgebra.X k
        V.val)) ?_ ?_
  · simp_rw [Scheme.Hom.opensRange_pullbackFst, Scheme.Modules.opensRange_grassmannianι,
      ← Scheme.Hom.comp_preimage, Limits.pullback.condition, Scheme.Hom.comp_preimage,
      ← Scheme.Hom.preimage_iSup, f.iSup_affineOpens_le_preimage_eq_top, Scheme.Hom.preimage_top]
  · rintro ⟨V, U, h⟩
    let := (f.appLE U.val V.val h).hom.toAlgebra
    let := pullbackAffineOpensAlgebra G f V.property h
    have := isScalarTower_pullbackAffineOpensAlgebra G f V.property h
    rw [← comap_comp, ← pullbackGrassmannianPullbackChartMap_fst G k h, comap_comp,
      Scheme.Hom.comap_pullbackFst_grassmannianUniversalIdeal, ← comap_comp,
      pullbackGrassmannianPullbackChartMap_grassmannianPullbackChartHom, comap_comp,
      IsBaseChange.comap_grassmannianPullbackHom_schemeUniversalIdeal,
      Scheme.Hom.comap_pullbackFst_grassmannianUniversalIdeal]

/-- The comparison `Z' ⟶ Z` of the universal quotient closed subschemes of
`G(k, π'_* 𝒪_{G ×_X Y}) ×_Y (G ×_X Y)` and of `G(k, π_* 𝒪_G) ×_X G`, the restriction of
`CategoryTheory.Over.pullbackGrassmannianPullbackHom`. It exhibits `Z'` as the base change of `Z`
along `CategoryTheory.Over.pullbackGrassmannianHom`
(`CategoryTheory.Over.isPullback_pullbackGrassmannianUniversalIdealMap`). -/
noncomputable def pullbackGrassmannianUniversalIdealMap :
    (((Over.pullback f).obj G).hom.grassmannianUniversalIdeal k).subscheme ⟶
      (G.hom.grassmannianUniversalIdeal k).subscheme :=
  subschemeMap (((Over.pullback f).obj G).hom.grassmannianUniversalIdeal k)
    (G.hom.grassmannianUniversalIdeal k) (G.pullbackGrassmannianPullbackHom f k)
    (le_map_iff_comap_le.2
      (G.comap_pullbackGrassmannianPullbackHom_grassmannianUniversalIdeal f k).le)

/-- `CategoryTheory.Over.pullbackGrassmannianUniversalIdealMap` is the restriction of
`CategoryTheory.Over.pullbackGrassmannianPullbackHom`. -/
@[reassoc (attr := simp)]
theorem pullbackGrassmannianUniversalIdealMap_subschemeι :
    G.pullbackGrassmannianUniversalIdealMap f k ≫ (G.hom.grassmannianUniversalIdeal k).subschemeι =
      (((Over.pullback f).obj G).hom.grassmannianUniversalIdeal k).subschemeι ≫
        G.pullbackGrassmannianPullbackHom f k :=
  subschemeMap_subschemeι _ _ _ _

/-- **The universal quotient closed subscheme of a base change.** The universal quotient closed
subscheme of `G(k, π'_* 𝒪_{G ×_X Y}) ×_Y (G ×_X Y)`, as a scheme over `G(k, π'_* 𝒪_{G ×_X Y})`, is
the base change along `CategoryTheory.Over.pullbackGrassmannianHom` of the universal quotient closed
subscheme of `G(k, π_* 𝒪_G) ×_X G`, as a scheme over `G(k, π_* 𝒪_G)`, through
`CategoryTheory.Over.pullbackGrassmannianUniversalIdealMap`. -/
theorem isPullback_pullbackGrassmannianUniversalIdealMap :
    IsPullback (G.pullbackGrassmannianUniversalIdealMap f k)
      ((((Over.pullback f).obj G).hom.grassmannianUniversalIdeal k).subschemeι ≫
        Limits.pullback.fst _ _)
      ((G.hom.grassmannianUniversalIdeal k).subschemeι ≫ Limits.pullback.fst _ _)
      (G.pullbackGrassmannianHom f k) :=
  isPullback_subschemeMap_of_eq
    (G.comap_pullbackGrassmannianPullbackHom_grassmannianUniversalIdeal f k).symm
    (G.isPullback_pullbackGrassmannianPullbackHom_fst f k)

end UniversalIdeal

end CategoryTheory.Over
