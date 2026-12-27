/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Basic
public import TauCeti.Logic.Function.Extend
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Pullback of singular cochains with local coefficients

A continuous map `f : X ⟶ Y` pulls a cochain valued in a local system `L` on `Y` back to a
cochain valued in `f^* L` on `X`. Its value on a simplex `σ` is the original value on `f ∘ σ`.
Inverse vertex transport commutes with this operation, so it defines a map of cosimplicial
modules, cochain complexes, and cohomology groups. These maps respect identities, composition,
and coefficient maps, using the canonical identifications of pullback systems.
The map `TauCeti.LocalCoefficientSystem.cochainComplexPullbackMap` combines pullback of
absolute cochains with a morphism of coefficient systems.

For subsets `A ⊆ B` of a space, pullback along the inclusion followed by the identification of
the two restrictions of `L` to `A` restricts cochains from `B` to `A`
(`TauCeti.LocalCoefficientSystem.subsetCochainComplexPullback`), surjectively in every degree. A
cochain restricting to zero on `A` pulls back to zero along every map with range in `A`
(`TauCeti.LocalCoefficientSystem.cochainComplexPullback_f_eq_zero_of_range_subset`), so it
restricts to zero on `A` exactly when its restriction to `B` does so on the trace of `A` in `B`
(`TauCeti.LocalCoefficientSystem.cochainComplexPullback_f_eq_zero_iff_of_subset`).

Pullback commutes with restricting scalars to `ℤ`
(`TauCeti.LocalCoefficientSystem.forgetCochains_map_cochainComplexPullback`).

These are cochains valued in `L` itself, not in its dual. In particular, pullback to a covering
space can be followed by a trivialization of the pulled-back system to compare local cochains
on the base with cochains on the cover.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.H.
* K. S. Brown, *Cohomology of Groups*, Springer, 1982, Sections II.4 and III.1.
-/

public section

noncomputable section

open CategoryTheory SimplexCategory
open scoped Simplicial

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X Y Z : TopCat.{v}}
  (f : X ⟶ Y) (L : LocalCoefficientSystem.{u, v, w} R Y)

/-- Pullback commutes with a change of local coefficients. -/
@[reassoc]
lemma cochainsPullback_coefficient_naturality {K : LocalCoefficientSystem.{u, v, w} R Y}
    (η : L ⟶ K) :
    cochainsCoefficientMap η ≫ cochainsPullback f K =
      cochainsPullback f L ≫ cochainsCoefficientMap ((pullback f.hom).map η) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro c
  apply cochains_ext
  intro σ
  simp only [NatTrans.comp_app, ModuleCat.comp_apply]
  rw [cochainsPullback_eval, cochainsCoefficientMap_eval, cochainsCoefficientMap_eval,
    cochainsPullback_eval, pullback_map_app]
  -- The initial vertex of the image simplex is definitionally the image of its initial vertex.
  rfl

/-- Pullback along the identity is the canonical identification of coefficient systems. -/
@[simp]
lemma cochainsPullback_id (L : LocalCoefficientSystem.{u, v, w} R X) :
    cochainsPullback (𝟙 X) L =
      cochainsCoefficientMap ((pullbackIdIso (R := R) X).inv.app L) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro c
  apply cochains_ext
  intro σ
  rw [cochainsPullback_eval, cochainsCoefficientMap_eval]
  simp only [pullbackIdIso_inv_app_app]
  -- The identity simplex map and the identity on its fibre act definitionally as identities.
  rfl

/-- Pullback along a composite is successive pullback, with its canonical coefficient
identification. -/
@[reassoc]
lemma cochainsPullback_comp (g : Y ⟶ Z) (L : LocalCoefficientSystem.{u, v, w} R Z) :
    cochainsPullback (f ≫ g) L ≫
        cochainsCoefficientMap ((pullbackCompIso f.hom g.hom).hom.app L) =
      cochainsPullback g L ≫ cochainsPullback f ((pullback g.hom).obj L) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro c
  apply cochains_ext
  intro σ
  simp only [NatTrans.comp_app, ModuleCat.comp_apply]
  simp only [Functor.comp_obj]
  rw [cochainsCoefficientMap_eval, pullbackCompIso_hom_app_app]
  rw [cochainsPullback_eval f, cochainsPullback_eval g, cochainsPullback_eval (f ≫ g)]
  -- Composite simplex maps and pullback fibres agree definitionally; the fibre map is identity.
  rfl

/-- Pullback of cochain complexes is natural in the local coefficient system. -/
@[reassoc]
lemma cochainComplexPullback_coefficient_naturality
    {K : LocalCoefficientSystem.{u, v, w} R Y} (η : L ⟶ K) :
    cochainComplexCoefficientMap η ≫ cochainComplexPullback f K =
      cochainComplexPullback f L ≫ cochainComplexCoefficientMap ((pullback f.hom).map η) := by
  simp only [cochainComplexPullback_eq, cochainComplexCoefficientMap_eq, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Functor.map_comp_assoc,
    cochainsPullback_coefficient_naturality]

/-- In each degree, pullback of cochain complexes is natural in the local coefficient system. -/
@[reassoc, elementwise]
lemma cochainComplexPullback_coefficient_naturality_f
    {K : LocalCoefficientSystem.{u, v, w} R Y} (η : L ⟶ K) (n : ℕ) :
    (cochainComplexCoefficientMap η).f n ≫ (cochainComplexPullback f K).f n =
      (cochainComplexPullback f L).f n ≫
        (cochainComplexCoefficientMap ((pullback f.hom).map η)).f n :=
  HomologicalComplex.congr_hom (cochainComplexPullback_coefficient_naturality f L η) n

/-- Pullback of cochain complexes along the identity is the canonical coefficient map. -/
@[simp]
lemma cochainComplexPullback_id (L : LocalCoefficientSystem.{u, v, w} R X) :
    cochainComplexPullback (𝟙 X) L =
      cochainComplexCoefficientMap ((pullbackIdIso (R := R) X).inv.app L) := by
  simp only [cochainComplexPullback_eq, cochainComplexCoefficientMap_eq, cochainsPullback_id]

/-- Pullback of cochain complexes respects composition. -/
@[reassoc]
lemma cochainComplexPullback_comp (g : Y ⟶ Z) (L : LocalCoefficientSystem.{u, v, w} R Z) :
    cochainComplexPullback (f ≫ g) L ≫
        cochainComplexCoefficientMap ((pullbackCompIso f.hom g.hom).hom.app L) =
      cochainComplexPullback g L ≫ cochainComplexPullback f ((pullback g.hom).obj L) := by
  simp only [cochainComplexPullback_eq, cochainComplexCoefficientMap_eq, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Functor.map_comp_assoc,
    cochainsPullback_comp]

/-- In each degree, pullback of cochain complexes respects composition. -/
@[reassoc, elementwise]
lemma cochainComplexPullback_comp_f (g : Y ⟶ Z) (L : LocalCoefficientSystem.{u, v, w} R Z)
    (n : ℕ) :
    (cochainComplexPullback (f ≫ g) L).f n ≫
        (cochainComplexCoefficientMap ((pullbackCompIso f.hom g.hom).hom.app L)).f n =
      (cochainComplexPullback g L).f n ≫ (cochainComplexPullback f ((pullback g.hom).obj L)).f n :=
  HomologicalComplex.congr_hom (cochainComplexPullback_comp f g L) n

variable {f} in
/-- Restricting cochains along `g` and then along `f` is restricting them along a map `h` equal to
`f ≫ g`, read in the coefficients pulled back along `h`. -/
lemma cochainComplexPullback_comp_eqToHom {g : Y ⟶ Z} {h : X ⟶ Z} (hfg : f ≫ g = h)
    (L : LocalCoefficientSystem.{u, v, w} R Z)
    (e : (pullback f.hom).obj ((pullback g.hom).obj L) = (pullback h.hom).obj L) :
    cochainComplexPullback g L ≫ cochainComplexPullback f _ ≫
        cochainComplexCoefficientMap (eqToHom e) = cochainComplexPullback h L := by
  subst hfg
  rw [← cochainComplexPullback_comp_assoc, pullbackCompIso_hom_app_eq_eqToHom,
    ← cochainComplexCoefficientMap_comp, eqToHom_trans, eqToHom_refl,
    cochainComplexCoefficientMap_id, Category.comp_id]

variable {f} in
/-- A cochain restricting to zero along `g` restricts to zero along every map `h` equal to the
composite `f ≫ g`. -/
theorem cochainComplexPullback_comp_f_eq_zero {g : Y ⟶ Z} {h : X ⟶ Z} (hfg : f ≫ g = h)
    (L : LocalCoefficientSystem.{u, v, w} R Z) {n : ℕ} {c : (cochainComplex L).X n}
    (hc : (cochainComplexPullback g L).f n c = 0) :
    (cochainComplexPullback h L).f n c = 0 := by
  subst hfg
  have e := cochainComplexPullback_comp_f_apply f g L n c
  rw [hc, map_zero] at e
  exact (ModuleCat.mono_iff_injective _).1 (inferInstanceAs (Mono
    ((cochainComplexCoefficientMap ((pullbackCompIso f.hom g.hom).hom.app L)).f n)))
      (e.trans (map_zero _).symm)

/-- Pullback of cochains along a monomorphism is surjective in every degree: a cochain on the
simplices of `X` extends by zero to the other simplices of `Y`. -/
theorem cochainComplexPullback_f_surjective [Mono f] (n : ℕ) :
    Function.Surjective ((cochainComplexPullback f L).f n) := by
  intro c
  have : Mono (TopCat.toSSet.map f) := Functor.map_mono _ _
  obtain ⟨g, hg⟩ := ((mono_iff_injective ((TopCat.toSSet.map f).app (Opposite.op ⦋n⦌))).1
    inferInstance).surjective_pi_comp_right (G := fun τ ↦ L.obj (initialVertex τ)) 0
    ((cochainComplexXIso _ n).hom c)
  refine ⟨(cochainComplexXIso L n).inv g, cochainComplex_ext _ fun σ ↦ ?_⟩
  rw [cochainComplexPullback_eval, cochainComplexXIso_inv_eval]
  exact (congrFun hg σ).trans (cochainComplexXIso_hom_apply _ n c σ)

instance epi_cochainComplexPullback [Mono f] : Epi (cochainComplexPullback f L) :=
  HomologicalComplex.epi_of_epi_f _ fun n ↦
    (ModuleCat.epi_iff_surjective _).2 (cochainComplexPullback_f_surjective f L n)

/-- Pullback on singular cohomology with values in a local system. -/
def cohomologyPullback (n : ℕ) : cohomology L n ⟶ cohomology ((pullback f.hom).obj L) n :=
  HomologicalComplex.homologyMap (cochainComplexPullback f L) n

/-- Cohomology pullback is induced by cochain pullback. -/
lemma cohomologyPullback_eq (n : ℕ) :
    cohomologyPullback f L n =
      HomologicalComplex.homologyMap (cochainComplexPullback f L) n := (rfl)

/-- Cochain pullback is a quasi-isomorphism once cohomology pullback is an isomorphism in every
degree. -/
lemma quasiIso_cochainComplexPullback_of_isIso (h : ∀ n, IsIso (cohomologyPullback f L n)) :
    QuasiIso (cochainComplexPullback f L) :=
  (quasiIso_iff _).2 fun n ↦
    (quasiIsoAt_iff_isIso_homologyMap _ n).2 (cohomologyPullback_eq f L n ▸ h n)

/-- Pullback on cohomology is natural in the local coefficient system. -/
@[reassoc]
lemma cohomologyPullback_coefficient_naturality {K : LocalCoefficientSystem.{u, v, w} R Y}
    (η : L ⟶ K) (n : ℕ) :
    cohomologyCoefficientMap η n ≫ cohomologyPullback f K n =
      cohomologyPullback f L n ≫ cohomologyCoefficientMap ((pullback f.hom).map η) n := by
  simp only [cohomologyPullback, cohomologyCoefficientMap_eq,
    ← HomologicalComplex.homologyMap_comp, cochainComplexPullback_coefficient_naturality]

/-- Identity pullback on cohomology is the canonical coefficient identification. -/
@[simp]
lemma cohomologyPullback_id (L : LocalCoefficientSystem.{u, v, w} R X) (n : ℕ) :
    cohomologyPullback (𝟙 X) L n =
      cohomologyCoefficientMap ((pullbackIdIso (R := R) X).inv.app L) n := by
  simp [cohomologyPullback, cohomologyCoefficientMap_eq]

/-- Pullback on cohomology respects composition. -/
@[reassoc]
lemma cohomologyPullback_comp (g : Y ⟶ Z) (L : LocalCoefficientSystem.{u, v, w} R Z) (n : ℕ) :
    cohomologyPullback (f ≫ g) L n ≫
        cohomologyCoefficientMap ((pullbackCompIso f.hom g.hom).hom.app L) n =
      cohomologyPullback g L n ≫ cohomologyPullback f ((pullback g.hom).obj L) n := by
  simp only [cohomologyPullback, cohomologyCoefficientMap_eq,
    ← HomologicalComplex.homologyMap_comp, cochainComplexPullback_comp]

end TauCeti.LocalCoefficientSystem

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {Y Y' Y'' : TopCat.{v}} (g : Y ⟶ Y') (g' : Y' ⟶ Y'')
  {K J : LocalCoefficientSystem.{u, v, w} R Y} {L N : LocalCoefficientSystem.{u, v, w} R Y'}
  {P : LocalCoefficientSystem.{u, v, w} R Y''}

/-- The map `C*(Y'; L) ⟶ C*(Y; K)` of cochains with local coefficients induced by a continuous map
`g : Y ⟶ Y'` and a morphism of local systems `η : g*L ⟶ K`: pull a cochain back along `g` and apply
`η` to its values. -/
def cochainComplexPullbackMap (η : (pullback g.hom).obj L ⟶ K) :
    L.cochainComplex ⟶ K.cochainComplex :=
  cochainComplexPullback g L ≫ cochainComplexCoefficientMap η

/-- The map of cochains over `g` and `η` is pullback along `g` followed by the change of
coefficients along `η`. -/
lemma cochainComplexPullbackMap_def (η : (pullback g.hom).obj L ⟶ K) :
    cochainComplexPullbackMap g η = cochainComplexPullback g L ≫ cochainComplexCoefficientMap η :=
  (rfl)

/-- On cohomology, pullback along `g` is followed by change of coefficients along `η`. -/
@[reassoc]
lemma homologyMap_cochainComplexPullbackMap (η : (pullback g.hom).obj L ⟶ K) (n : ℕ) :
    HomologicalComplex.homologyMap (cochainComplexPullbackMap g η) n =
      cohomologyPullback g L n ≫ cohomologyCoefficientMap η n := by
  rw [cochainComplexPullbackMap_def, HomologicalComplex.homologyMap_comp,
    cohomologyPullback_eq, cohomologyCoefficientMap_eq]

/-- For the identity of `g*L`, the map of cochains is pullback along `g`. -/
@[simp]
lemma cochainComplexPullbackMap_id_right :
    cochainComplexPullbackMap g (𝟙 ((pullback g.hom).obj L)) = cochainComplexPullback g L := by
  simp [cochainComplexPullbackMap_def]

/-- The value on a simplex `σ` of the image of a cochain `c` is the image under `η` of the value of
`c` on `g ∘ σ`. -/
@[simp↓]
lemma cochainComplexPullbackMap_eval (η : (pullback g.hom).obj L ⟶ K) (n : ℕ)
    (c : L.cochainComplex.X n) (σ : (TopCat.toSSet.obj Y) _⦋n⦌) :
    cochainComplexEval K n σ ((cochainComplexPullbackMap g η).f n c) =
      η.app (initialVertex σ) (cochainComplexEval L n ((TopCat.toSSet.map g).app _ σ) c) := by
  rw [cochainComplexPullbackMap_def, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    cochainComplexCoefficientMap_eval, cochainComplexPullback_eval]

end TauCeti.LocalCoefficientSystem

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X Y Z : TopCat.{v}}
  (f : X ⟶ Y) (L : LocalCoefficientSystem.{u, v, w} R Y)

section Subset

variable {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, w} R X) {A B : Set X}

/-- The restriction of cochains with values in `L` from a subset `B` of `X` to a subset `A ⊆ B`,
with `L` restricted to `B` and to `A`: pullback along the inclusion of `A` into `B`, followed by
the identification of the two restrictions of `L` to `A`. -/
def subsetCochainComplexPullback (h : A ⊆ B) :
    ((pullback (X := TopCat.of ↥B) (ContinuousMap.subtypeVal B)).obj L).cochainComplex ⟶
      ((pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).obj L).cochainComplex :=
  cochainComplexPullbackMap (TopCat.ofHom (ContinuousMap.inclusion h))
      ((pullbackCompIso (TopCat.ofHom (ContinuousMap.inclusion h)).hom
        (TopCat.ofHom (ContinuousMap.subtypeVal B)).hom).inv.app L)

/-- Restriction is pullback along the inclusion followed by identification of the two
restrictions of the coefficient system. -/
lemma subsetCochainComplexPullback_def (h : A ⊆ B) :
    subsetCochainComplexPullback L h =
      cochainComplexPullback (TopCat.ofHom (ContinuousMap.inclusion h))
        ((pullback (X := TopCat.of ↥B) (ContinuousMap.subtypeVal B)).obj L) ≫
      cochainComplexCoefficientMap
        ((pullbackCompIso (TopCat.ofHom (ContinuousMap.inclusion h)).hom
          (TopCat.ofHom (ContinuousMap.subtypeVal B)).hom).inv.app L) :=
  cochainComplexPullbackMap_def _ _

/-- Restricting a cochain from `B` to `A ⊆ B` evaluates it on the image simplex. -/
@[simp↓]
lemma subsetCochainComplexPullback_eval (h : A ⊆ B) (n : ℕ)
    (c : ((pullback (X := TopCat.of ↥B) (ContinuousMap.subtypeVal B)).obj L).cochainComplex.X n)
    (σ : (TopCat.toSSet.obj (TopCat.of ↥A)) _⦋n⦌) :
    cochainComplexEval _ n σ ((subsetCochainComplexPullback L h).f n c) =
      cochainComplexEval _ n
        ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion h))).app _ σ) c := by
  rw [subsetCochainComplexPullback]
  refine (cochainComplexPullbackMap_eval _ _ n c σ).trans ?_
  rw [pullbackCompIso_inv_app_app]
  -- The fibre at the initial vertex in A agrees definitionally with the fibre at its image in B.
  exact ModuleCat.id_apply _ _

/-- Restricting cochains from `X` to `B` and then to `A ⊆ B` is restricting them to `A`. -/
@[reassoc (attr := simp)]
lemma cochainComplexPullback_comp_subsetCochainComplexPullback (h : A ⊆ B) :
    cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal B)) L ≫
        subsetCochainComplexPullback L h =
      cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal A)) L := by
  ext n c : 3
  refine cochainComplex_ext _ fun σ ↦ ?_
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, subsetCochainComplexPullback_eval]
  exact (cochainComplexPullback_eval (TopCat.ofHom (ContinuousMap.subtypeVal B)) L n c _).trans
    (cochainComplexPullback_eval (TopCat.ofHom (ContinuousMap.subtypeVal A)) L n c σ).symm

/-- Restriction from `B` to `A ⊆ B` is surjective in every degree: a cochain of `A` extends by zero
to the simplices of `B` that do not lie in `A`. -/
instance epi_subsetCochainComplexPullback (h : A ⊆ B) : Epi (subsetCochainComplexPullback L h) := by
  have : Mono (TopCat.ofHom (ContinuousMap.inclusion h)) :=
    (TopCat.mono_iff_injective _).2 (Set.inclusion_injective h)
  rw [subsetCochainComplexPullback_def]
  exact epi_comp' (epi_cochainComplexPullback (TopCat.ofHom (ContinuousMap.inclusion h)) _)
    (@IsIso.epi_of_iso _ _ _ _ _ ((cochainComplexFunctor R (TopCat.of ↥A)).mapIso
      ((pullbackCompIso (TopCat.ofHom (ContinuousMap.inclusion h)).hom
        (TopCat.ofHom (ContinuousMap.subtypeVal B)).hom).app L).symm).isIso_hom)

/-- **A cochain vanishing on `A` vanishes along every map into `A`**: if a cochain of `X` with
values in `L` restricts to zero on `A`, then it pulls back to zero along every map `g : Y ⟶ X`
whose range lies in `A`, since `g` sends every singular simplex of `Y` to a simplex of `A`. -/
theorem cochainComplexPullback_f_eq_zero_of_range_subset {Y : TopCat.{v}} {g : Y ⟶ X}
    (hg : Set.range g ⊆ A) {n : ℕ} {c : L.cochainComplex.X n}
    (hc : (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal A)) L).f n c = 0) :
    (cochainComplexPullback g L).f n c = 0 := by
  ext τ
  have hind : Topology.IsInducing (TopCat.ofHom (ContinuousMap.subtypeVal A)) :=
    Topology.IsInducing.subtypeVal
  obtain ⟨ρ, hρ⟩ := (hind.mem_range_toSSet_map_app_iff _ ((TopCat.toSSet.map g).app _ τ)).2 (by
    rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.coe_comp, Set.range_comp]
    exact (Set.image_subset_range _ _).trans (hg.trans Subtype.range_coe.symm.subset))
  have h₀ : cochainComplexEval L n ((TopCat.toSSet.map g).app _ τ) c = 0 := by
    rw [← hρ, ← cochainComplexPullback_eval, hc, map_zero]
    -- The two zeros lie in the fibres of the pulled-back and of the original system over the same
    -- point, which agree by definition.
    rfl
  rw [cochainComplexPullback_eval, h₀, map_zero]
  rfl

/-- **Vanishing on `A` seen from a subset containing it**: for `A ⊆ B`, a cochain of `X` with
values in `L` restricts to zero on `A` exactly when its restriction to `B` restricts to zero on the
trace `B ∩ A` of `A` in `B`. -/
theorem cochainComplexPullback_f_eq_zero_iff_of_subset (h : A ⊆ B) {n : ℕ}
    (c : L.cochainComplex.X n) :
    (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal A)) L).f n c = 0 ↔
      (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal ((↑) ⁻¹' A : Set ↥B)))
        ((pullback (X := TopCat.of ↥B) (ContinuousMap.subtypeVal B)).obj L)).f n
          ((cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal B)) L).f n c) = 0 := by
  constructor
  · intro hc
    -- Restricting to `B` and then to the trace of `A` is restricting along a map into `A`.
    have e := congrArg (fun φ ↦ φ.f n c) (cochainComplexPullback_comp
      (TopCat.ofHom (ContinuousMap.subtypeVal ((↑) ⁻¹' A : Set ↥B)))
      (TopCat.ofHom (ContinuousMap.subtypeVal B)) L)
    simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at e
    refine e.symm.trans ?_
    rw [cochainComplexPullback_f_eq_zero_of_range_subset L
      (by rintro _ ⟨x, rfl⟩; exact x.property) hc, map_zero]
  · intro hc
    -- Restricting to `A` is restricting to `B` and then along the inclusion of `A`, which lands in
    -- the trace of `A`.
    rw [← cochainComplexPullback_comp_subsetCochainComplexPullback L h, HomologicalComplex.comp_f,
      ConcreteCategory.comp_apply, subsetCochainComplexPullback_def,
      HomologicalComplex.comp_f]
    -- Restriction to A directly and via B gives definitionally equal target modules.
    erw [ConcreteCategory.comp_apply]
    rw [cochainComplexPullback_f_eq_zero_of_range_subset _
        (by rintro _ ⟨x, rfl⟩; exact x.property) hc, map_zero]

end Subset

section RestrictScalars

/-- Forgetting the `R`-module structure, pullback of cochains with values in `L` is pullback of
cochains with values in `L` regarded as a local system of abelian groups. -/
lemma forgetCochains_map_cochainComplexPullback :
    (forgetCochains R).map (cochainComplexPullback f L) =
      (forgetCochainsIso L).hom ≫ cochainComplexPullback f (restrictScalarsInt L) ≫
        cochainComplexCoefficientMap (pullbackRestrictScalarsIntIso f.hom L).hom ≫
          (forgetCochainsIso ((pullback f.hom).obj L)).inv := by
  rw [← Category.assoc, ← Category.assoc, Iso.eq_comp_inv]
  ext n c : 3
  refine cochainComplex_ext _ fun σ ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    cochainComplexCoefficientMap_eval]
  rw [cochainComplexEval_forgetCochainsIso_hom_f, pullbackRestrictScalarsIntIso_hom_app_apply]
  exact (cochainComplexPullback_eval f L n c σ).trans
    ((cochainComplexEval_forgetCochainsIso_hom_f L n c _).symm.trans
      (cochainComplexPullback_eval f (restrictScalarsInt L) n _ σ).symm)

end RestrictScalars

end TauCeti.LocalCoefficientSystem

open CategoryTheory
open scoped Simplicial


namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {Y Y' Y'' : TopCat.{v}} (g : Y ⟶ Y') (g' : Y' ⟶ Y'')
  {K J : LocalCoefficientSystem.{u, v, w} R Y} {L N : LocalCoefficientSystem.{u, v, w} R Y'}
  {P : LocalCoefficientSystem.{u, v, w} R Y''}

/-- Over the identity of `Y`, the map of cochains is the change of coefficients. -/
@[simp]
lemma cochainComplexPullbackMap_id_left (η : K ⟶ J) :
    cochainComplexPullbackMap (𝟙 Y) ((pullbackIdIso Y).hom.app K ≫ η) =
      cochainComplexCoefficientMap η := by
  rw [cochainComplexPullbackMap_def, cochainComplexPullback_id, ← cochainComplexCoefficientMap_comp,
    Iso.inv_hom_id_app_assoc]

/-- Over the identity of `Y` and the canonical identification of `K` with its pullback, the map of
cochains is the identity. -/
@[simp]
lemma cochainComplexPullbackMap_id :
    cochainComplexPullbackMap (𝟙 Y) ((pullbackIdIso Y).hom.app K) = 𝟙 _ := by
  simpa using cochainComplexPullbackMap_id_left (𝟙 K)

/-- The composite of the maps of cochains over `g'` and `g` is the map over `g ≫ g'` and the
composite of the maps of coefficients. -/
@[reassoc]
lemma cochainComplexPullbackMap_comp (η' : (pullback g'.hom).obj P ⟶ L)
    (η : (pullback g.hom).obj L ⟶ K) :
    cochainComplexPullbackMap g' η' ≫ cochainComplexPullbackMap g η =
      cochainComplexPullbackMap (g ≫ g')
        ((pullbackCompIso g.hom g'.hom).hom.app P ≫ (pullback g.hom).map η' ≫ η) := by
  simp only [cochainComplexPullbackMap_def, Category.assoc, cochainComplexCoefficientMap_comp,
    cochainComplexPullback_coefficient_naturality_assoc, cochainComplexPullback_comp_assoc]

/-- The map of cochains over `g` and `η` followed by the change of coefficients along `θ` is the map
over `g` and `η ≫ θ`. -/
@[reassoc]
lemma cochainComplexPullbackMap_comp_cochainComplexCoefficientMap (η : (pullback g.hom).obj L ⟶ K)
    (θ : K ⟶ J) :
    cochainComplexPullbackMap g η ≫ cochainComplexCoefficientMap θ =
      cochainComplexPullbackMap g (η ≫ θ) := by
  simp only [cochainComplexPullbackMap_def, Category.assoc, cochainComplexCoefficientMap_comp]

/-- The change of coefficients along `θ` followed by the map of cochains over `g` and `η` is the map
over `g` and the composite of `g*θ` with `η`. -/
@[reassoc]
lemma cochainComplexCoefficientMap_comp_cochainComplexPullbackMap (θ : N ⟶ L)
    (η : (pullback g.hom).obj L ⟶ K) :
    cochainComplexCoefficientMap θ ≫ cochainComplexPullbackMap g η =
      cochainComplexPullbackMap g ((pullback g.hom).map θ ≫ η) := by
  simp only [cochainComplexPullbackMap_def, cochainComplexCoefficientMap_comp,
    cochainComplexPullback_coefficient_naturality_assoc]

/-- **Naturality in the coefficients.** The maps of cochains over `g` commute with the changes of
coefficients along `θ` on `Y'` and `θ'` on `Y` when the morphisms of local systems on `Y` do. -/
@[reassoc]
lemma cochainComplexPullbackMap_naturality {θ : N ⟶ L} {θ' : J ⟶ K}
    {η : (pullback g.hom).obj L ⟶ K} {ζ : (pullback g.hom).obj N ⟶ J}
    (h : (pullback g.hom).map θ ≫ η = ζ ≫ θ') :
    cochainComplexCoefficientMap θ ≫ cochainComplexPullbackMap g η =
      cochainComplexPullbackMap g ζ ≫ cochainComplexCoefficientMap θ' := by
  rw [cochainComplexCoefficientMap_comp_cochainComplexPullbackMap,
    cochainComplexPullbackMap_comp_cochainComplexCoefficientMap, h]

variable {g} in
/-- Equal maps of spaces induce the same map of cochains, after the identification of the pulled
back systems. -/
lemma cochainComplexPullbackMap_eqToHom_comp {f : Y ⟶ Y'} (h : f = g)
    (η : (pullback g.hom).obj L ⟶ K) :
    cochainComplexPullbackMap f (eqToHom (congrArg (fun h ↦ (pullback h.hom).obj L) h) ≫ η) =
      cochainComplexPullbackMap g η := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

/-- If pullback along `g` is a quasi-isomorphism and `η` is an isomorphism, the map of cochains over
`g` and `η` is a quasi-isomorphism. -/
instance [QuasiIso (cochainComplexPullback g L)] (η : (pullback g.hom).obj L ⟶ K) [IsIso η] :
    QuasiIso (cochainComplexPullbackMap g η) := by
  rw [cochainComplexPullbackMap_def]
  infer_instance

section Square

variable {g} {A A' : TopCat.{v}} {i : A ⟶ Y} {i' : A' ⟶ Y'} {r : A ⟶ A'}

/-- **Naturality in commutative squares.** For a commutative square `r ≫ i' = i ≫ g` of spaces,
restricting along `i'` and mapping over `r` is mapping over `g` and restricting along `i`. -/
@[reassoc]
lemma cochainComplexPullback_comp_cochainComplexPullbackMap_pullbackSquareMap (w : r ≫ i' = i ≫ g)
    (η : (pullback g.hom).obj L ⟶ K) :
    cochainComplexPullback i' L ≫ cochainComplexPullbackMap r (pullbackSquareMap w η) =
      cochainComplexPullbackMap g η ≫ cochainComplexPullback i K := by
  have h := cochainComplexPullback_comp_eqToHom w L
    ((pullback_obj_comp r.hom i'.hom L).symm.trans
      (congrArg (fun h : A ⟶ Y' ↦ (pullback h.hom).obj L) w))
  rw [cochainComplexPullbackMap_def, cochainComplexPullbackMap_def,
    pullbackSquareMap_eq_eqToHom_comp,
    cochainComplexCoefficientMap_comp, reassoc_of% h, cochainComplexCoefficientMap_comp,
    cochainComplexPullback_comp_assoc, Category.assoc,
    cochainComplexPullback_coefficient_naturality]

end Square

end TauCeti.LocalCoefficientSystem
