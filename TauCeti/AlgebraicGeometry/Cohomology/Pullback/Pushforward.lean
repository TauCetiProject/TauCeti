/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Leray

/-!
# The map from the cohomology of a direct image over an open

For a morphism of schemes `f : X ⟶ Y`, a sheaf of modules `M` on `X` and an open `U` of `Y`,
pullback along `f` followed by the counit `f^* f_* M ⟶ M` gives a map `Hⁿ(U, f_* M) ⟶ Hⁿ(f⁻¹ U, M)`
(`Scheme.Hom.cohomologyOnPushforwardMap`). For `U = ⊤` it is the Leray edge map
`Scheme.Hom.lerayEdge`. It is natural in `M`, commutes with restriction, is semilinear over global
functions, and in degree zero is the identity on sections of `M` over `f⁻¹ U`. It commutes with the
connecting maps of the Mayer–Vietoris sequences of two opens and of their inverse images
(`Scheme.Hom.cohomologyOnPushforwardMap_mayerVietorisδ`).

## References

* [The Stacks Project, Section 21.14](https://stacks.math.columbia.edu/tag/072X), for the edge map.
* R. Hartshorne, *Algebraic Geometry*, III, Exercise 8.1, compares the two groups.
-/

public section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules) (n : ℕ)

/-- The map `Hⁿ(U, f_* M) ⟶ Hⁿ(f⁻¹ U, M)`: pullback along `f`, then the counit `f^* f_* M ⟶ M`. -/
def cohomologyOnPushforwardMap (U : Y.Opens) :
    cohomologyOn ((pushforward f).obj M) n U ⟶ cohomologyOn M n (f ⁻¹ᵁ U) :=
  f.cohomologyOnPullback ((pushforward f).obj M) n U ≫
    cohomologyOnMap ((pullbackPushforwardAdjunction f).counit.app M) n (f ⁻¹ᵁ U)

/-- The map `Hⁿ(U, f_* M) ⟶ Hⁿ(f⁻¹ U, M)` as a composite of morphisms. -/
lemma cohomologyOnPushforwardMap_def (U : Y.Opens) :
    f.cohomologyOnPushforwardMap M n U = f.cohomologyOnPullback ((pushforward f).obj M) n U ≫
      cohomologyOnMap ((pullbackPushforwardAdjunction f).counit.app M) n (f ⁻¹ᵁ U) := (rfl)

/-- On classes, `Hⁿ(U, f_* M) ⟶ Hⁿ(f⁻¹ U, M)` is pullback, then the map induced by the counit. -/
lemma cohomologyOnPushforwardMap_apply (U : Y.Opens)
    (x : cohomologyOn ((pushforward f).obj M) n U) :
    f.cohomologyOnPushforwardMap M n U x =
      cohomologyOnMap ((pullbackPushforwardAdjunction f).counit.app M) n (f ⁻¹ᵁ U)
        (f.cohomologyOnPullback ((pushforward f).obj M) n U x) := ConcreteCategory.comp_apply _ _ x

/-- Over the top open, `cohomologyOnPushforwardMap` is the Leray edge map. -/
lemma cohomologyOnTopIso_hom_cohomologyOnPushforwardMap
    (x : cohomologyOn ((pushforward f).obj M) n ⊤) :
    (cohomologyOnTopIso M n).hom (f.cohomologyOnPushforwardMap M n ⊤ x) =
      f.lerayEdge M n ((cohomologyOnTopIso ((pushforward f).obj M) n).hom x) := by
  rw [cohomologyOnPushforwardMap_apply, lerayEdge_apply,
    ← f.cohomologyOnTopIso_hom_cohomologyOnPullback]
  exact (cohomologyOnTopIso_hom_cohomologyOnMap _ _ n _).trans
    (by rw [cohomologyFunctor_map]; exact AddCommGrpCat.ofHom_apply _ _)

/-- Over a terminal open `W` of `Y`, `cohomologyOnPushforwardMap` is the Leray edge map,
under the identifications of cohomology over a terminal open with global cohomology. -/
lemma cohomologyPresheafObjIsoH_hom_cohomologyOnPushforwardMap {W : Y.Opens}
    (hY : Limits.IsTerminal W) (hX : Limits.IsTerminal (f ⁻¹ᵁ W))
    (x : cohomologyOn ((pushforward f).obj M) n W) :
    (Sheaf.cohomologyPresheafObjIsoH ((toSheaf X).obj M) n hX).hom
        (f.cohomologyOnPushforwardMap M n W x) =
      f.lerayEdge M n
        ((Sheaf.cohomologyPresheafObjIsoH ((toSheaf Y).obj ((pushforward f).obj M)) n hY).hom
          x) := by
  obtain rfl : W = ⊤ := top_le_iff.mp (leOfHom (hY.from ⊤))
  obtain rfl := Subsingleton.elim hY Limits.isTerminalTop
  obtain rfl : hX = Limits.isTerminalTop := Subsingleton.elim _ _
  exact f.cohomologyOnTopIso_hom_cohomologyOnPushforwardMap M n x

/-- The map `Hⁿ(U, f_* M) ⟶ Hⁿ(f⁻¹ U, M)` is natural in the module `M`. -/
@[reassoc]
lemma cohomologyOnMap_comp_cohomologyOnPushforwardMap {M N : X.Modules} (φ : M ⟶ N) (n : ℕ)
    (U : Y.Opens) :
    cohomologyOnMap ((pushforward f).map φ) n U ≫ f.cohomologyOnPushforwardMap N n U =
      f.cohomologyOnPushforwardMap M n U ≫ cohomologyOnMap φ n (f ⁻¹ᵁ U) := by
  simp only [cohomologyOnPushforwardMap_def, Category.assoc, ← cohomologyOnMap_comp,
    cohomologyOnMap_comp_cohomologyOnPullback_assoc]
  exact congrArg (_ ≫ cohomologyOnMap · n _) ((pullbackPushforwardAdjunction f).counit.naturality φ)

/-- The maps `Hⁿ(U, f_* M) ⟶ Hⁿ(f⁻¹ U, M)` commute with restriction to a smaller open. -/
@[reassoc]
lemma cohomologyOnRes_comp_cohomologyOnPushforwardMap {U V : Y.Opens} (h : U ≤ V) :
    cohomologyOnRes ((pushforward f).obj M) n h ≫ f.cohomologyOnPushforwardMap M n U =
      f.cohomologyOnPushforwardMap M n V ≫ cohomologyOnRes M n (f.preimage_mono h) := by
  rw [cohomologyOnPushforwardMap_def, cohomologyOnPushforwardMap_def, Category.assoc,
    cohomologyOnRes_comp_cohomologyOnPullback_assoc]
  exact congrArg (_ ≫ ·) (cohomologyOnRes_comp_cohomologyOnMap _ n (f.preimage_mono h))

/-- The maps `Hⁿ(-, f_* M) ⟶ Hⁿ(f⁻¹ -, M)` commute with the connecting maps of the Mayer–Vietoris
sequences of two opens `U`, `V` of `Y` and of their inverse images. -/
theorem cohomologyOnPushforwardMap_mayerVietorisδ (U V : Y.Opens) {n₀ n₁ : ℕ} (h : n₀ + 1 = n₁)
    (x : cohomologyOn ((pushforward f).obj M) n₀ (U ⊓ V)) :
    f.cohomologyOnPushforwardMap M n₁ (U ⊔ V)
        (mayerVietorisδ ((pushforward f).obj M) U V n₀ n₁ h x) =
      mayerVietorisδ M (f ⁻¹ᵁ U) (f ⁻¹ᵁ V) n₀ n₁ h
        (f.cohomologyOnPushforwardMap M n₀ (U ⊓ V) x) := by
  let ε := (pullbackPushforwardAdjunction f).counit.app M
  refine (f.cohomologyOnPushforwardMap_apply M n₁ (U ⊔ V) _).trans ?_
  -- `f⁻¹ (U ⊔ V)` is `f⁻¹ U ⊔ f⁻¹ V` by definition.
  refine (congrArg (cohomologyOnMap ε n₁ (f ⁻¹ᵁ U ⊔ f ⁻¹ᵁ V))
    (f.cohomologyOnPullback_mayerVietorisδ _ U V n₀ n₁ h x)).trans ?_
  refine (cohomologyOnMap_mayerVietorisδ (f ⁻¹ᵁ U) (f ⁻¹ᵁ V) ε n₀ n₁ h _).trans ?_
  exact congrArg (mayerVietorisδ M (f ⁻¹ᵁ U) (f ⁻¹ᵁ V) n₀ n₁ h)
    (f.cohomologyOnPushforwardMap_apply M n₀ (U ⊓ V) x).symm

/-- In degree zero, under the identifications of `H⁰` with sections, the map
`H⁰(U, f_* M) ⟶ H⁰(f⁻¹ U, M)` is the identity of `Γ(f⁻¹ U, M)`. -/
@[simp]
theorem cohomologyOnZeroEquiv_cohomologyOnPushforwardMap (U : Y.Opens)
    (x : cohomologyOn ((pushforward f).obj M) 0 U) :
    M.cohomologyOnZeroEquiv (f ⁻¹ᵁ U) (f.cohomologyOnPushforwardMap M 0 U x) =
      ((pushforward f).obj M).cohomologyOnZeroEquiv U x := by
  rw [cohomologyOnPushforwardMap_apply, cohomologyOnZeroEquiv_naturality]
  exact (congrArg _ (f.cohomologyOnZeroEquiv_cohomologyOnPullback _ U x)).trans
    (f.pullbackPushforwardAdjunction_counit_app_app_pullbackSections M U _)

/-- The map `Hⁿ(U, f_* M) ⟶ Hⁿ(f⁻¹ U, M)` is inverse image of cohomology classes of abelian sheaves
followed by the map induced by the counit `f⁻¹ f_* M ⟶ M`. -/
lemma cohomologyOnPushforwardMap_eq_sheafAdjunctionContinuous_counit (U : Y.Opens)
    (x : cohomologyOn ((pushforward f).obj M) n U) :
    f.cohomologyOnPushforwardMap M n U x =
      ((Sheaf.cohomologyPresheafFunctor _ n).map (((Opens.map f.base).sheafAdjunctionContinuous
          AddCommGrpCat.{u} _ _).counit.app ((toSheaf X).obj M))).app (op (f ⁻¹ᵁ U))
        (Sheaf.H'.pullback _ ((Opens.map f.base).freeYonedaSheafToSheafPullback _ _)
          ((toSheaf Y).obj ((pushforward f).obj M)) n (𝟙 _) x) := by
  rw [cohomologyOnPushforwardMap_apply, cohomologyOnPullback_apply]
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom
    (NatTrans.congr_app (((Sheaf.cohomologyPresheafFunctor _ n).map_comp _ _).symm.trans
      (congrArg _ (f.toSheafPullbackComparison_counit M))) _) _)

/-- The map `Hⁿ(U, f_* M) ⟶ Hⁿ(f⁻¹ U, M)` is semilinear over global functions along `f^♯`. -/
lemma cohomologyOnPushforwardMap_smul (U : Y.Opens) (r : Γ(Y, ⊤))
    (x : cohomologyOn ((pushforward f).obj M) n U) :
    f.cohomologyOnPushforwardMap M n U (r • x) =
      f.appTop r • f.cohomologyOnPushforwardMap M n U x := by
  rw [cohomologyOnPushforwardMap_apply, cohomologyOnPushforwardMap_apply, cohomologyOnPullback_smul,
    ← cohomologyOnMapLinear_apply, _root_.map_smul, cohomologyOnMapLinear_apply]

end AlgebraicGeometry.Scheme.Hom
