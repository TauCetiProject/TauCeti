/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Presheaf.KoszulComplex
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SectionsFunctional

/-!
# The Koszul complex of a morphism to the structure sheaf

Let `R` be a sheaf of commutative rings on a site and `M` a sheaf of `R`-modules. Any morphism
`φ : M ⟶ R` has a Koszul complex

`⋯ ⟶ ⋀² M ⟶ ⋀¹ M ⟶ ⋀⁰ M`,

whose differential is contraction with `φ`. On local sections it is
`d(m₀ ∧ ⋯ ∧ mₙ) = ∑ᵢ (-1) ^ i φ(mᵢ) m₀ ∧ ⋯ ∧ m̂ᵢ ∧ ⋯ ∧ mₙ`.
No finiteness or local freeness of `M` is assumed, and the complex need not be exact.
For a scheme `X` and `R = X.sheaf` this is a chain complex of `𝒪_X`-modules. A section `s` of a
vector bundle `E` gives an example, with `M` the dual of `E` and `φ` the contraction with `s`. When
`s` is regular the complex is used to resolve the structure sheaf of its zero locus.

The differential is the sheafification of `PresheafOfModulesOfCommRing.koszulDifferential`, which on
sections is the differential `TauCeti.koszulDifferential` of a linear functional. This file
constructs the complex of sheaves of modules only. The multiplication that makes it a sheaf of
differential graded algebras is not treated.

## Main declarations

* `SheafOfModules.koszulDifferential φ n`: the differential `⋀ⁿ⁺¹ M ⟶ ⋀ⁿ M`, computed on local
  wedges by `koszulDifferential_val_app_mk` and compared with the differential of `M(U)` by
  `koszulDifferential_val_app_alternatingMapLinearEquiv`. The first differential is `φ`
  (`koszulDifferential_zero_comp_exteriorPowerZeroIso_hom_app`).
* `SheafOfModules.koszulComplex φ`: the Koszul complex, as an `ℕ`-indexed chain complex.
* `SheafOfModules.koszulComplex.map`: the chain map `K(φ) ⟶ K(ψ)` induced by `g : M ⟶ N` with
  `g ≫ ψ = φ`, compatible with identities and composition.
* `SheafOfModules.koszulComplex.mapIso`: the isomorphism induced by an isomorphism of modules.

## References

* [The Stacks Project, Definition 17.24.1](https://stacks.math.columbia.edu/tag/062K), for a
  morphism `ℰ ⟶ 𝒪_X` of modules on a ringed space, and
  [Lemma 15.29.3](https://stacks.math.columbia.edu/tag/0624), for functoriality over a ring.
* I. M. Gelfand, M. M. Kapranov, A. V. Zelevinsky, *Discriminants, Resultants, and Multidimensional
  Determinants*, Birkhäuser, 1994, Chapter 2, (1.7): the complex `𝒦₋(E, s)` of a section `s` of a
  vector bundle `E` on a variety, with `⋀ʲ E^*` in degree `-j`.
* J. Weyman, *Cohomology of Vector Bundles and Syzygies*, Cambridge University Press, 2003,
  Proposition (5.1.1)(a): for an affine space `X`, a projective variety `V`, the projection
  `p : X × V ⟶ V` and a subbundle `𝒮` of the trivial bundle `ℰ = X × V` over `V`, the Koszul
  complex `𝒦(ξ)` with terms `⋀ⁿ (p^* ξ)`, where `ξ = (ℰ / 𝒮)^*`. It resolves the structure sheaf
  of the total space of `𝒮`.

The interface follows `TauCeti.koszulComplex`. Adapted from Richard Eager's unpublished Lean
formalization of Grassmannians (`Grassmannians.GeometricTechnique.SheafKoszul`, and `SheafExact` for
the first differential), where the complex is constructed on a scheme.
-/

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u v₁ u₁

noncomputable section

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  {R : Sheaf J CommRingCat.{u}} {M N P : SheafOfModules.{u} (ringCatSheaf R)}

variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

section Differential

variable (φ : M ⟶ unit (ringCatSheaf R))

/-- The Koszul differential `⋀ⁿ⁺¹ M ⟶ ⋀ⁿ M` of a morphism `φ` from `M` to the structure sheaf: the
sheafification of the sectionwise Koszul differential
`PresheafOfModulesOfCommRing.koszulDifferential`. On local wedges it is given by
`koszulDifferential_val_app_mk`. -/
def koszulDifferential (n : ℕ) : (exteriorPower R (n + 1)).obj M ⟶ (exteriorPower R n).obj M :=
  (exteriorPowerIso (n + 1) M).hom ≫
    (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
      (PresheafOfModulesOfCommRing.koszulDifferential (R := R.obj) φ.val n) ≫
    (exteriorPowerIso n M).inv

/-- The Koszul differential is the sheafified sectionwise Koszul differential, through
`exteriorPowerIso`. -/
theorem koszulDifferential_def (n : ℕ) :
    koszulDifferential φ n =
      (exteriorPowerIso (n + 1) M).hom ≫
        (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
          (PresheafOfModulesOfCommRing.koszulDifferential (R := R.obj) φ.val n) ≫
        (exteriorPowerIso n M).inv :=
  (rfl)

/-- The Koszul differential squares to zero. -/
@[reassoc (attr := simp)]
theorem koszulDifferential_comp_koszulDifferential (n : ℕ) :
    koszulDifferential φ (n + 1) ≫ koszulDifferential φ n = 0 := by
  let F := PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)
  have h : F.map (PresheafOfModulesOfCommRing.koszulDifferential (R := R.obj) φ.val (n + 1)) ≫
      F.map (PresheafOfModulesOfCommRing.koszulDifferential (R := R.obj) φ.val n) = 0 :=
    ((ShortComplex.mk _ _ (PresheafOfModulesOfCommRing.koszulDifferential_comp_koszulDifferential
      (R := R.obj) φ.val n)).map F).zero
  simp only [koszulDifferential_def, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h, Limits.zero_comp, Limits.comp_zero]

/-- **The first Koszul differential is `φ`**: under the identifications `⋀⁰ M ≅ R` and
`⋀¹ M ≅ M`, the differential `⋀¹ M ⟶ ⋀⁰ M` is `φ`. -/
-- Not `@[simp]`: `exteriorPowerZeroIso_hom_app` unfolds the left-hand side.
@[reassoc]
theorem koszulDifferential_zero_comp_exteriorPowerZeroIso_hom_app :
    koszulDifferential φ 0 ≫ (exteriorPowerZeroIso R).hom.app M =
      (exteriorPowerOneIso R).hom.app M ≫ φ := by
  let F := PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)
  have h := (F.map_commSq
    ⟨PresheafOfModulesOfCommRing.koszulDifferential_zero_comp_exteriorPowerZeroIso_hom_app
      (R := R.obj) φ.val⟩).w
  rw [koszulDifferential_def, exteriorPowerZeroIso_hom_app, exteriorPowerOneIso_hom_app]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  -- `PresheafOfModulesOfCommRing.unit R.obj` is the presheaf underlying `unit (ringCatSheaf R)`
  -- only after unfolding `ringCatSheaf`, so the last steps are explicit equalities.
  refine congrArg ((exteriorPowerIso 1 M).hom ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  exact (Category.assoc _ _ _).trans
    (congrArg (F.map _ ≫ ·) (TauCeti.SheafOfModules.sheafificationIso_hom_naturality φ))

variable {φ} in
/-- The Koszul differential is natural: if `g ≫ ψ = φ`, then the exterior powers of `g` intertwine
the Koszul differentials of `φ` and `ψ`. -/
@[reassoc]
theorem exteriorPower_map_comp_koszulDifferential {ψ : N ⟶ unit (ringCatSheaf R)} {g : M ⟶ N}
    (h : g ≫ ψ = φ) (n : ℕ) :
    (exteriorPower R (n + 1)).map g ≫ koszulDifferential ψ n =
      koszulDifferential φ n ≫ (exteriorPower R n).map g := by
  let F := PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)
  have h' := (F.map_commSq
    ⟨PresheafOfModulesOfCommRing.exteriorPower_map_comp_koszulDifferential (R := R.obj)
      (congrArg SheafOfModules.Hom.val h) n⟩).w
  simp only [koszulDifferential_def, exteriorPower_map, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h']

/-- On the sheafification map of the sectionwise exterior power, the Koszul differential is the
sectionwise Koszul differential `PresheafOfModulesOfCommRing.koszulDifferential`. -/
theorem unit_comp_val_koszulDifferential (n : ℕ) :
    (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) (n + 1)).obj M.val) ≫
      ((exteriorPowerIso (n + 1) M).inv ≫ koszulDifferential φ n).val =
    PresheafOfModulesOfCommRing.koszulDifferential (R := R.obj) φ.val n ≫
      (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) n).obj M.val) ≫
      (exteriorPowerIso n M).inv.val := by
  rw [koszulDifferential_def, Iso.inv_hom_id_assoc]
  -- The underlying morphism of a composite is the composite of the underlying morphisms by
  -- definition, so this is naturality of the sheafification map.
  exact ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringCatSheaf R).obj)).unit.naturality_assoc _ _).symm

/-- The maps `⋀ⁿ M(U) ⟶ (⋀ⁿ M)(U)` carry the Koszul differential of the functional
`sectionsFunctional φ U` on the module `M(U)` to the Koszul differential of `φ` on sections over
`U`. -/
@[simp]
theorem koszulDifferential_val_app_alternatingMapLinearEquiv (n : ℕ) (U : Cᵒᵖ)
    (x : ⋀[R.obj.obj U]^(n + 1) (M.val.obj U)) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    ((koszulDifferential φ n).val.app U
        (_root_.exteriorPower.alternatingMapLinearEquiv
          (M.exteriorPowerAlternatingMap (R := R) (n + 1) U) x) =
      _root_.exteriorPower.alternatingMapLinearEquiv (M.exteriorPowerAlternatingMap (R := R) n U)
        (TauCeti.koszulDifferential (sectionsFunctional φ U) n x)) := by
  rw [alternatingMapLinearEquiv_exteriorPowerAlternatingMap_apply,
    alternatingMapLinearEquiv_exteriorPowerAlternatingMap_apply, sectionsFunctional_def]
  have h := congrArg (fun α ↦ α.app U) (unit_comp_val_koszulDifferential φ n)
  have hd := PresheafOfModulesOfCommRing.koszulDifferential_app (R := R.obj) φ.val n U
  -- Evaluate `h` at `x`: composites of morphisms act on sections by definition.
  refine (ConcreteCategory.congr_hom h x).trans ?_
  exact congrArg (fun y ↦ (exteriorPowerIso n M).inv.val.app U
    (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower n).obj M.val)).app U y))
        (ConcreteCategory.congr_hom hd x)

/-- The Koszul differential of a local wedge is the alternating sum of deletions:
`d(m₀ ∧ ⋯ ∧ mₙ) = ∑ᵢ (-1) ^ i φ(mᵢ) m₀ ∧ ⋯ ∧ m̂ᵢ ∧ ⋯ ∧ mₙ`. -/
@[simp]
theorem koszulDifferential_val_app_mk (n : ℕ) (U : Cᵒᵖ) (m : Fin (n + 1) → M.val.obj U) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    ((koszulDifferential φ n).val.app U (M.exteriorPowerMk (R := R) U m) =
      ∑ i : Fin (n + 1), ((-1 : R.obj.obj U) ^ (i : ℕ) * sectionsFunctional φ U (m i)) •
        (M.exteriorPowerMk (R := R) U (i.removeNth m) :
          ((exteriorPower R n).obj M).val.obj U)) := by
  have h := koszulDifferential_val_app_alternatingMapLinearEquiv φ n U
    (_root_.exteriorPower.ιMulti _ (n + 1) m)
  simpa only [TauCeti.koszulDifferential_ιMulti, map_sum, map_smul,
    _root_.exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    exteriorPowerAlternatingMap_apply] using h

end Differential

/-- The **Koszul complex** `K(φ)` of a morphism `φ` from a sheaf of modules `M` to the structure
sheaf: the `ℕ`-indexed chain complex with `K(φ)ₙ = ⋀ⁿ M` and differential `koszulDifferential φ`.
This is the complex underlying the sheaf of differential graded algebras of
[Stacks, Definition 17.24.1](https://stacks.math.columbia.edu/tag/062K). For the dual `M` of a
vector bundle `E` and the contraction `φ` with a section `s` of `E`, it is the complex `𝒦₋(E, s)`
of Gelfand, Kapranov and Zelevinsky, Chapter 2, (1.7), with `⋀ⁿ M` placed in degree `n` rather than
`-n`.

The body is exposed so that the terms of the complex are definitionally the exterior powers, as the
types in `koszulComplex_d` and `koszulComplex.map_f` require. -/
@[expose] def koszulComplex (φ : M ⟶ unit (ringCatSheaf R)) :
    ChainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℕ :=
  ChainComplex.of (fun n ↦ (exteriorPower R n).obj M) (koszulDifferential φ)
    (koszulDifferential_comp_koszulDifferential φ)

section

variable (φ : M ⟶ unit (ringCatSheaf R))

/-- The terms of the Koszul complex are the exterior powers. -/
@[simp]
theorem koszulComplex_X (n : ℕ) : (koszulComplex φ).X n = (exteriorPower R n).obj M :=
  (rfl)

/-- The differential of the Koszul complex is the Koszul differential. -/
-- Not `@[simp]`: it would rewrite inside composites that `HomologicalComplex.d_comp_d` simplifies.
theorem koszulComplex_d (n : ℕ) : (koszulComplex φ).d (n + 1) n = koszulDifferential φ n :=
  ChainComplex.of_d (fun n ↦ (exteriorPower R n).obj M) (koszulDifferential φ) n

end

namespace koszulComplex

variable {φ : M ⟶ unit (ringCatSheaf R)} {ψ : N ⟶ unit (ringCatSheaf R)}
  {χ : P ⟶ unit (ringCatSheaf R)}

/-- The chain map `K(φ) ⟶ K(ψ)` induced by a morphism `g : M ⟶ N` with `g ≫ ψ = φ`: in degree `n`
it is `⋀ⁿ g`. Compare [Stacks, Lemma 15.29.3](https://stacks.math.columbia.edu/tag/0624), for
modules over a ring. -/
def map (g : M ⟶ N) (h : g ≫ ψ = φ) : koszulComplex φ ⟶ koszulComplex ψ :=
  ChainComplex.ofHom (fun n ↦ (exteriorPower R n).map g) fun n ↦ by
    rw [koszulComplex_d, koszulComplex_d]
    exact exteriorPower_map_comp_koszulDifferential h n

/-- In degree `n`, the chain map induced by `g` is `⋀ⁿ g`. -/
@[simp]
theorem map_f (g : M ⟶ N) (h : g ≫ ψ = φ) (n : ℕ) :
    (map g h).f n = (exteriorPower R n).map g :=
  (rfl)

/-- The identity of `M` induces the identity of `K(φ)`. -/
@[simp]
theorem map_id : map (𝟙 M) (Category.id_comp φ) = 𝟙 (koszulComplex φ) := by
  ext n : 1
  rw [map_f, HomologicalComplex.id_f]
  -- The terms of `koszulComplex φ` are the exterior powers by definition.
  exact (exteriorPower R n).map_id M

/-- The chain map induced by a composite is the composite of the induced chain maps. -/
@[reassoc]
theorem map_comp (g : M ⟶ N) (h : g ≫ ψ = φ) (g' : N ⟶ P) (h' : g' ≫ χ = ψ) :
    map (g ≫ g') (by rw [Category.assoc, h', h]) = map g h ≫ map g' h' := by
  ext n : 1
  rw [map_f, HomologicalComplex.comp_f, map_f, map_f]
  -- The terms of the complexes are the exterior powers by definition.
  exact (exteriorPower R n).map_comp g g'

/-- The isomorphism `K(φ) ≅ K(ψ)` induced by an isomorphism `e : M ≅ N` with `e.hom ≫ ψ = φ`; in
degree `n` it is `⋀ⁿ e`. -/
def mapIso (e : M ≅ N) (h : e.hom ≫ ψ = φ) : koszulComplex φ ≅ koszulComplex ψ where
  hom := map e.hom h
  inv := map e.inv (e.inv_comp_eq.mpr h.symm)
  hom_inv_id := by simp [← map_comp]
  inv_hom_id := by simp [← map_comp]

/-- The isomorphism induced by `e` is the chain map induced by `e.hom`. -/
@[simp]
theorem mapIso_hom (e : M ≅ N) (h : e.hom ≫ ψ = φ) : (mapIso e h).hom = map e.hom h :=
  (rfl)

/-- The inverse of the isomorphism induced by `e` is the chain map induced by `e.inv`. -/
@[simp]
theorem mapIso_inv (e : M ≅ N) (h : e.hom ≫ ψ = φ) :
    (mapIso e h).inv = map e.inv (e.inv_comp_eq.mpr h.symm) :=
  (rfl)

end koszulComplex

end SheafOfModules
