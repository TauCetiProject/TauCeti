/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Milnor.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback
import TauCeti.AlgebraicTopology.Singular.DirectedUnion

/-!
# Cochains with values in a local system as an inverse limit

Let `F 0 ⟶ F 1 ⟶ ⋯` be a sequence of spaces with a cocone `c` to a space `X`, and let `L` be a
local coefficient system on `X`. Restricting `L` to every stage along the leg `c.ι.app n`, the
singular cochain complexes `C*(F n; L)` with values in `L`
(`TauCeti.LocalCoefficientSystem.cochainComplex`), with the restrictions
`C*(F (n + 1); L) ⟶ C*(F n; L)`, form a tower of cochain complexes
(`TauCeti.LocalCoefficientSystem.cochainComplexTower`). The restrictions from `X` form a cone over
it (`TauCeti.LocalCoefficientSystem.cochainComplexCone`).

Suppose that the legs of `c` are embeddings and that every compact subset of `X` lies in the range
of one of them, as for the skeleta of a CW complex. A singular simplex of `X` has compact image, so
it comes from some stage, and a cochain on `X` is determined by its restrictions to the stages.
Conversely a compatible family of cochains on the stages has well-defined values on every simplex
of `X`. So the cone is a limit (`TauCeti.LocalCoefficientSystem.isLimitCochainComplexCone`): the
cochains of `X` with values in `L` are the inverse limit of the cochains of the stages. No
hypothesis on the fibres of `L` is needed, since the cochains in each degree are the product of the
fibres over the simplices.

Every cochain on a stage extends to the next stage by zero on the other simplices, so the
restrictions of the tower are surjective in every degree
(`TauCeti.LocalCoefficientSystem.cochainComplexTower_transition_surjective`), although these
extensions do not commute with the coboundary. The Milnor sequence of a tower of complexes
therefore applies:

`0 → lim¹ₙ Hᵏ(F n; L) → Hᵏ⁺¹(X; L) → limₙ Hᵏ⁺¹(F n; L) → 0`

is exact (`TauCeti.LocalCoefficientSystem.limOneToCohomology_injective`,
`TauCeti.LocalCoefficientSystem.exact_limOneToCohomology_cohomologyToLim` and
`TauCeti.LocalCoefficientSystem.cohomologyToLim_surjective`), and `H⁰(X; L) → limₙ H⁰(F n; L)` is
bijective (`TauCeti.LocalCoefficientSystem.cohomologyToLim_zero_bijective`). The map to the limit
is induced by the restrictions (`TauCeti.LocalCoefficientSystem.limπ_cohomologyToLim`).

## Main declarations

* `TauCeti.LocalCoefficientSystem.cochainComplexTower`: the tower of cochain complexes of the
  stages, with values in the restrictions of `L`.
* `TauCeti.LocalCoefficientSystem.cochainComplexCone` and
  `TauCeti.LocalCoefficientSystem.isLimitCochainComplexCone`: the cochains of `X` are its limit.
* `TauCeti.LocalCoefficientSystem.cohomologyToLim` and
  `TauCeti.LocalCoefficientSystem.limOneToCohomology`: the two maps of the Milnor sequence.

## References

* J. Milnor, *On axiomatic homology theory*, Pacific J. Math. 12 (1962), 337–341.
* A. Hatcher, *Algebraic Topology*, Section 3.F (the Milnor sequence for the skeleta of a CW
  complex) and Section 3.H (cohomology with local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Topology
open scoped Simplicial

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R]

/-- Restricting cochains along `g` and then along `f` is restricting them along `f ≫ g`, read in
the coefficients pulled back along the composite. -/
private lemma cochainComplexPullback_comp_eqToHom {X Y Z : TopCat.{v}} {f : Y ⟶ Z} {g : Z ⟶ X}
    {h : Y ⟶ X} (hfg : f ≫ g = h) (L : LocalCoefficientSystem.{u, v, w} R X)
    (e : (pullback f.hom).obj ((pullback g.hom).obj L) = (pullback h.hom).obj L) :
    cochainComplexPullback g L ≫ cochainComplexPullback f _ ≫
        cochainComplexCoefficientMap (eqToHom e) = cochainComplexPullback h L := by
  subst hfg
  rw [← cochainComplexPullback_comp_assoc, pullbackCompIso_hom_app_eq_eqToHom,
    ← cochainComplexCoefficientMap_comp, eqToHom_trans, eqToHom_refl,
    cochainComplexCoefficientMap_id, Category.comp_id]

section Tower

variable {F : ℕ ⥤ TopCat.{v}} (c : Cocone F) (L : LocalCoefficientSystem.{u, v, w} R c.pt)

/-- Pulling `L` back to `F (n + 1)` and then to `F n` is pulling it back to `F n`. -/
lemma pullback_obj_pullback_obj_map_succ (n : ℕ) :
    (pullback (F.map (homOfLE (Nat.le_succ n))).hom).obj
        ((pullback (c.ι.app (n + 1)).hom).obj L) =
      (pullback (c.ι.app n).hom).obj L :=
  (pullback_obj_comp _ _ L).symm.trans
    (congrArg (fun g : F.obj n ⟶ c.pt ↦ (pullback g.hom).obj L) (c.w (homOfLE (Nat.le_succ n))))

/-- The tower of singular cochain complexes `C*(F n; L)` of the stages of a cocone over a sequence
of spaces, with values in the pullbacks of `L`, whose transitions restrict cochains from
`F (n + 1)` to `F n`. -/
-- The body is exposed so that the terms of the tower are the cochain complexes of the stages,
-- which the statements about its cone and its Milnor sequence need in order to typecheck.
@[expose]
def cochainComplexTower : ComplexTower.{max v w} R (ComplexShape.up ℕ) :=
  Functor.ofOpSequence (X := fun n ↦ cochainComplex ((pullback (c.ι.app n).hom).obj L))
    fun n ↦ cochainComplexPullback (F.map (homOfLE (Nat.le_succ n))) _ ≫
      cochainComplexCoefficientMap (eqToHom (pullback_obj_pullback_obj_map_succ c L n))

/-- The terms of the tower are the cochain complexes of the stages. -/
lemma cochainComplexTower_obj (n : ℕ) :
    (cochainComplexTower c L).obj (op n) = cochainComplex ((pullback (c.ι.app n).hom).obj L) :=
  (rfl)

/-- The transitions of the tower restrict cochains from `F (n + 1)` to `F n`. -/
@[simp]
lemma cochainComplexTower_map_succ (n : ℕ) :
    (cochainComplexTower c L).map (homOfLE (Nat.le_succ n)).op =
      cochainComplexPullback (F.map (homOfLE (Nat.le_succ n))) _ ≫
        cochainComplexCoefficientMap (eqToHom (pullback_obj_pullback_obj_map_succ c L n)) :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

/-- Restricting cochains from `X` to `F (n + 1)` and then to `F n` is restricting them to `F n`. -/
private lemma cochainComplexPullback_comp_cochainComplexTower_map_succ (n : ℕ) :
    cochainComplexPullback (c.ι.app (n + 1)) L ≫
        (cochainComplexTower c L).map (homOfLE (Nat.le_succ n)).op =
      cochainComplexPullback (c.ι.app n) L :=
  (congrArg (_ ≫ ·) (cochainComplexTower_map_succ c L n)).trans
    (cochainComplexPullback_comp_eqToHom (c.w _) L _)

/-- Restricting cochains from `X` to a stage and then along a map of the tower is restricting them
to the target stage. -/
@[reassoc, simp]
lemma cochainComplexPullback_comp_cochainComplexTower_map {m n : ℕ} (f : op m ⟶ op n) :
    cochainComplexPullback (c.ι.app m) L ≫ (cochainComplexTower c L).map f =
      cochainComplexPullback (c.ι.app n) L := by
  have hnm : n ≤ m := leOfHom f.unop
  induction m, hnm using Nat.le_induction with
  | base =>
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    exact (congrArg (_ ≫ ·) ((cochainComplexTower c L).map_id _)).trans (Category.comp_id _)
  | succ m hnm ih =>
    obtain rfl : f = (homOfLE (Nat.le_succ m)).op ≫ (homOfLE hnm).op := Subsingleton.elim _ _
    -- The terms of the tower are cochain complexes only up to unfolding `Functor.ofOpSequence`,
    -- so the composites are reassociated by unification rather than by rewriting.
    exact (congrArg (_ ≫ ·) ((cochainComplexTower c L).map_comp _ _)).trans <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) (cochainComplexPullback_comp_cochainComplexTower_map_succ c L m)).trans
          (ih _)

/-- The restrictions of cochains from `X` to the stages, as a cone over the tower. -/
-- The body is exposed so that the point and legs of the cone are visible to its consumers.
@[expose]
def cochainComplexCone : Cone (cochainComplexTower c L) where
  pt := cochainComplex L
  π := NatTrans.ofOpSequence (fun n ↦ cochainComplexPullback (c.ι.app n) L) fun n ↦
    (Category.id_comp _).trans
      (cochainComplexPullback_comp_cochainComplexTower_map c L (homOfLE (Nat.le_succ n)).op).symm

/-- The point of the cone of restrictions is the cochain complex of `X`. -/
@[simp]
lemma cochainComplexCone_pt : (cochainComplexCone c L).pt = cochainComplex L :=
  (rfl)

/-- The legs of the cone of restrictions restrict cochains to the stages. -/
@[simp]
lemma cochainComplexCone_π_app (n : ℕ) :
    (cochainComplexCone c L).π.app (op n) = cochainComplexPullback (c.ι.app n) L :=
  (rfl)

end Tower

section Limit

variable {F : ℕ ⥤ TopCat.{v}} {c : Cocone F} (L : LocalCoefficientSystem.{u, v, w} R c.pt)

/-- If the legs of the cocone are injective, the transitions of the tower are surjective in every
degree: a cochain on a stage extends by zero to the next stage. -/
lemma cochainComplexTower_transition_surjective (hc : ∀ n, Function.Injective (c.ι.app n))
    (k n : ℕ) : Function.Surjective (((cochainComplexTower c L).term k).transition n) := by
  have : Mono (c.ι.app n) := (TopCat.mono_iff_injective _).2 (hc n)
  have : Mono (F.map (homOfLE (Nat.le_succ n))) := mono_of_mono_fac (c.w _)
  rw [ModuleTower.transition_def, Functor.comp_map, HomologicalComplex.eval_map,
    cochainComplexTower_map_succ]
  -- The transition is a restriction followed by an identification of coefficients; the latter
  -- is an isomorphism.
  exact (ConcreteCategory.bijective_of_isIso
    ((cochainComplexFunctor R _ ⋙ HomologicalComplex.eval _ _ k).mapIso
      (eqToIso (pullback_obj_pullback_obj_map_succ c L n))).hom).2.comp
    (cochainComplexPullback_f_surjective _ _ k)

/-- If the legs of the cocone are injective, the tower has surjective shift maps in every degree, so
the Milnor sequence applies to it. -/
lemma cochainComplexTower_shift_surjective (hc : ∀ n, Function.Injective (c.ι.app n)) (k : ℕ) :
    Function.Surjective ((cochainComplexTower c L).term k).shift :=
  ModuleTower.shift_surjective _ (cochainComplexTower_transition_surjective L hc k)

variable (hc : ∀ n, IsEmbedding (c.ι.app n))
  (hK : ∀ K : Set c.pt, IsCompact K → ∃ n, K ⊆ Set.range (c.ι.app n))

include hc hK in
/-- Every singular simplex of `X` comes from some stage, since the singular simplicial set of `X` is
the colimit of those of the stages (`TauCeti.isColimitMapCoconeToSSet`). -/
private lemma exists_toSSet_map_app_eq {k : ℕ} (σ : (TopCat.toSSet.obj c.pt) _⦋k⦌) :
    ∃ n, ∃ τ, (TopCat.toSSet.map (c.ι.app n)).app _ τ = σ :=
  Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj _) (isColimitMapCoconeToSSet c hc hK)) σ

/-- The degree-`k` component of the map from the cochains of `X` to the limit of the tower. -/
private abbrev toLim (k : ℕ) : (cochainComplex L).X k ⟶ (cochainComplexTower c L).limComplex.X k :=
  ((cochainComplexTower c L).isLimitLimComplexCone.lift (cochainComplexCone c L)).f k

private lemma limπ_toLim_apply (k n : ℕ) (x : (cochainComplex L).X k) :
    ((cochainComplexTower c L).term k).limπ n ((toLim L k).hom x) =
      ((cochainComplexPullback (c.ι.app n) L).f k).hom x := by
  have h := congrArg (fun φ : cochainComplex L ⟶ (cochainComplexTower c L).obj (op n) ↦
      (φ.f k).hom x)
    ((cochainComplexTower c L).isLimitLimComplexCone.fac (cochainComplexCone c L) (op n))
  rw [← ComplexTower.limComplexπ_f_hom]
  -- `h` is the goal up to definitional unfolding: the leg of `limComplexCone` at `n` is
  -- `limComplexπ n` (`ComplexTower.limComplexCone_π_app`), the leg of `cochainComplexCone` at `n`
  -- is the restriction to `F n`, and the component of a composite of chain maps applied to an
  -- element is the composite application.
  exact h

include hc hK in
/-- The map from the cochains of `X` to the limit of the tower is bijective in every degree. -/
private lemma bijective_toLim (k : ℕ) : Function.Bijective (toLim L k).hom := by
  refine ⟨fun x y h ↦ cochainComplex_ext L fun σ ↦ ?_, fun z ↦ ?_⟩
  · -- Two cochains with the same restrictions agree on every simplex, since it comes from a stage.
    obtain ⟨n, τ, rfl⟩ := exists_toSSet_map_app_eq hc hK σ
    have h' := congrArg (fun y ↦ cochainComplexEval _ k τ
      (((cochainComplexTower c L).term k).limπ n y)) h
    simp only [limπ_toLim_apply, cochainComplexPullback_eval] at h'
    exact h'
  -- Lift every term of the compatible family `z` to a cochain `a n` on `X`.
  have hmono (n : ℕ) : Mono (c.ι.app n) := (TopCat.mono_iff_injective _).2 (hc n).injective
  choose a ha using fun n ↦ cochainComplexPullback_f_surjective (c.ι.app n) L k
    (((cochainComplexTower c L).term k).limπ n z)
  -- The lifts `a m` and `a n` agree on the simplices coming from `F n` when `n ≤ m`.
  have hagree {m n : ℕ} (hnm : n ≤ m) (τ : (TopCat.toSSet.obj (F.obj n)) _⦋k⦌) :
      cochainComplexEval L k ((TopCat.toSSet.map (c.ι.app n)).app _ τ) (a m) =
        cochainComplexEval L k ((TopCat.toSSet.map (c.ι.app n)).app _ τ) (a n) := by
    have hm : ((cochainComplexPullback (c.ι.app n) L).f k).hom (a m) =
        ((cochainComplexPullback (c.ι.app n) L).f k).hom (a n) :=
      (congrArg (fun φ ↦ (φ.f k).hom (a m))
        (cochainComplexPullback_comp_cochainComplexTower_map c L (homOfLE hnm).op)).symm.trans <|
          (congrArg (((cochainComplexTower c L).map (homOfLE hnm).op).f k).hom
            ((ha m).trans (ModuleTower.limπ_apply _ m z))).trans <|
            (ModuleTower.map_apply_of_mem_lim _ z.property _).trans
              ((ModuleTower.limπ_apply _ n z).symm.trans (ha n).symm)
    have h' := congrArg (cochainComplexEval _ k τ) hm
    rwa [cochainComplexPullback_eval, cochainComplexPullback_eval] at h'
  -- Glue: on a simplex `σ`, use the lift at a stage through which `σ` factors.
  choose N τ hτ using fun σ : (TopCat.toSSet.obj c.pt) _⦋k⦌ ↦ exists_toSSet_map_app_eq hc hK σ
  let b : (cochainComplex L).X k :=
    (cochainComplexXIso L k).inv fun σ ↦ cochainComplexEval L k σ (a (N σ))
  refine ⟨b, ModuleTower.lim_ext _ fun n ↦ ?_⟩
  rw [limπ_toLim_apply, ← ha n]
  refine cochainComplex_ext _ fun ρ ↦ ?_
  rw [cochainComplexPullback_eval, cochainComplexPullback_eval]
  -- On `σ = ι ρ`, compare the lifts at `n` and at `N σ` with the lift at their maximum.
  have h₁ := hagree (le_max_left n (N ((TopCat.toSSet.map (c.ι.app n)).app _ ρ))) ρ
  have h₂ := hagree (le_max_right n _) (τ ((TopCat.toSSet.map (c.ι.app n)).app _ ρ))
  rw [hτ] at h₂
  exact ((cochainComplexXIso_inv_eval L k _ _).trans h₂.symm).trans h₁

include hc hK in
/-- The map from the cochains of `X` to the limit complex of the tower is an isomorphism. -/
lemma isIso_isLimitLimComplexCone_lift_cochainComplexCone :
    IsIso ((cochainComplexTower c L).isLimitLimComplexCone.lift (cochainComplexCone c L)) := by
  have (k : ℕ) : IsIso
      (((cochainComplexTower c L).isLimitLimComplexCone.lift (cochainComplexCone c L)).f k) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_toLim L hc hK k)
  exact HomologicalComplex.Hom.isIso_of_components _

include hc hK in
/-- **Cochains with values in a local system form an inverse limit.** If the legs of a cocone `c`
over a sequence of spaces are embeddings and every compact subset of its point `X` lies in the
range of a leg, then the cochain complex of `X` with values in `L`, with the restrictions to the
stages, is the limit of the tower of cochain complexes of the stages. -/
def isLimitCochainComplexCone : IsLimit (cochainComplexCone c L) :=
  have := isIso_isLimitLimComplexCone_lift_cochainComplexCone L hc hK
  IsLimit.ofPointIso (cochainComplexTower c L).isLimitLimComplexCone

/-- The isomorphism from the cochain complex of `X` to the limit complex of the tower, whose
components are the restrictions to the stages
(`TauCeti.LocalCoefficientSystem.cochainComplexIsoLimComplex_hom_comp_limComplexπ`). -/
def cochainComplexIsoLimComplex : cochainComplex L ≅ (cochainComplexTower c L).limComplex :=
  (isLimitCochainComplexCone L hc hK).conePointUniqueUpToIso
    (cochainComplexTower c L).isLimitLimComplexCone

/-- The components of the isomorphism to the limit complex are the restrictions to the stages. -/
@[reassoc (attr := simp)]
lemma cochainComplexIsoLimComplex_hom_comp_limComplexπ (n : ℕ) :
    (cochainComplexIsoLimComplex L hc hK).hom ≫ (cochainComplexTower c L).limComplexπ n =
      cochainComplexPullback (c.ι.app n) L :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (op n)

end Limit

section Milnor

variable {F : ℕ ⥤ TopCat.{v}} {c : Cocone F} (L : LocalCoefficientSystem.{u, v, w} R c.pt)
  (hc : ∀ n, IsEmbedding (c.ι.app n))
  (hK : ∀ K : Set c.pt, IsCompact K → ∃ n, K ⊆ Set.range (c.ι.app n))

/-- The map from the cohomology of `X` with values in `L` to the limit of the cohomology modules
of the stages, whose components are induced by the restrictions
(`TauCeti.LocalCoefficientSystem.limπ_cohomologyToLim`). -/
def cohomologyToLim (k : ℕ) :
    cohomology L k →ₗ[R] ((cochainComplexTower c L).homology k).lim :=
  (cochainComplexTower c L).homologyToLim k ∘ₗ
    (HomologicalComplex.homologyMap (cochainComplexIsoLimComplex L hc hK).hom k).hom

/-- The map from cohomology to the limit of the cohomology of the stages is the map of the tower of
complexes to the limit of its cohomology, after identifying the cochains of `X` with the limit
complex. -/
lemma cohomologyToLim_def (k : ℕ) :
    cohomologyToLim L hc hK k = (cochainComplexTower c L).homologyToLim k ∘ₗ
      (HomologicalComplex.homologyMap (cochainComplexIsoLimComplex L hc hK).hom k).hom :=
  (rfl)

/-- The components of the map from cohomology to the limit of the cohomology of the stages are the
pullbacks to the stages. -/
lemma limπ_cohomologyToLim (k n : ℕ) (x : cohomology L k) :
    ((cochainComplexTower c L).homology k).limπ n (cohomologyToLim L hc hK k x) =
      (cohomologyPullback (c.ι.app n) L k).hom x := by
  rw [ModuleTower.limπ_apply, cohomologyToLim_def, LinearMap.comp_apply,
    ComplexTower.coe_homologyToLim_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ← HomologicalComplex.homologyMap_comp, cochainComplexIsoLimComplex_hom_comp_limComplexπ,
    cohomologyPullback_eq]
  -- The two sides differ only in the carrier of `x`, `cohomology L k` against the homology of the
  -- point of the cone, which agree by unfolding the abbreviation `cohomology`.
  rfl

/-- The map from `lim¹` of the cohomology modules `Hᵏ(F n; L)` of the stages to the cohomology
`Hᵏ⁺¹(X; L)`: the connecting map of the Milnor sequence. -/
def limOneToCohomology (k : ℕ) :
    ((cochainComplexTower c L).homology k).limOne →ₗ[R] cohomology L (k + 1) :=
  (HomologicalComplex.homologyMap (cochainComplexIsoLimComplex L hc hK).inv (k + 1)).hom ∘ₗ
    (cochainComplexTower c L).limOneToHomology
      (cochainComplexTower_shift_surjective L fun n ↦ (hc n).injective)
      (ComplexShape.up_mk k (k + 1) rfl)

/-- The connecting map of the Milnor sequence of cohomology is the connecting map of the tower of
complexes, after identifying the limit complex with the cochains of `X`. -/
lemma limOneToCohomology_def (k : ℕ) :
    limOneToCohomology L hc hK k =
      (HomologicalComplex.homologyMap (cochainComplexIsoLimComplex L hc hK).inv (k + 1)).hom ∘ₗ
        (cochainComplexTower c L).limOneToHomology
          (cochainComplexTower_shift_surjective L fun n ↦ (hc n).injective)
          (ComplexShape.up_mk k (k + 1) rfl) :=
  (rfl)

/-- The connecting map of the Milnor sequence of cohomology is injective. -/
theorem limOneToCohomology_injective (k : ℕ) :
    Function.Injective (limOneToCohomology L hc hK k) := by
  let e := (HomologicalComplex.homologyMapIso (cochainComplexIsoLimComplex L hc hK)
    (k + 1)).toLinearEquiv
  rw [limOneToCohomology_def, LinearMap.coe_comp]
  exact e.symm.injective.comp (ComplexTower.limOneToHomology_injective _ _)

/-- **The Milnor sequence of cohomology with values in a local system** is exact in the middle: the
image of `lim¹ₙ Hᵏ(F n; L)` is the kernel of the map `Hᵏ⁺¹(X; L) → limₙ Hᵏ⁺¹(F n; L)`. -/
theorem exact_limOneToCohomology_cohomologyToLim (k : ℕ) :
    Function.Exact (limOneToCohomology L hc hK k) (cohomologyToLim L hc hK (k + 1)) := by
  let e := (HomologicalComplex.homologyMapIso (cochainComplexIsoLimComplex L hc hK)
    (k + 1)).toLinearEquiv
  have hexact := ComplexTower.exact_limOneToHomology_homologyToLim
    (cochainComplexTower_shift_surjective L fun n ↦ (hc n).injective)
    (ComplexShape.up_mk k (k + 1) rfl)
  refine Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := LinearEquiv.refl R _)
    (e₂ := e.symm) (e₃ := LinearEquiv.refl R _) ?_ ?_ hexact
  · rw [limOneToCohomology_def]
    rfl
  · rw [cohomologyToLim_def]
    exact LinearMap.ext fun x ↦
      congrArg ((cochainComplexTower c L).homologyToLim (k + 1)) (e.apply_symm_apply x)

/-- The map from cohomology with values in `L` to the limit of the cohomology of the stages is
surjective. -/
theorem cohomologyToLim_surjective (k : ℕ) : Function.Surjective (cohomologyToLim L hc hK k) := by
  let e := (HomologicalComplex.homologyMapIso (cochainComplexIsoLimComplex L hc hK) k).toLinearEquiv
  rw [cohomologyToLim_def, LinearMap.coe_comp]
  exact (ComplexTower.homologyToLim_surjective
    (cochainComplexTower_shift_surjective L fun n ↦ (hc n).injective) k).comp e.surjective

/-- The map from `Hᵏ⁺¹(X; L)` to the limit of the cohomology of the stages is bijective when `lim¹`
of the cohomology modules of the stages in degree `k` vanishes. -/
theorem cohomologyToLim_bijective (k : ℕ)
    [Subsingleton ((cochainComplexTower c L).homology k).limOne] :
    Function.Bijective (cohomologyToLim L hc hK (k + 1)) := by
  let e := (HomologicalComplex.homologyMapIso (cochainComplexIsoLimComplex L hc hK)
    (k + 1)).toLinearEquiv
  rw [cohomologyToLim_def, LinearMap.coe_comp]
  exact (ComplexTower.homologyToLim_bijective
    (cochainComplexTower_shift_surjective L fun n ↦ (hc n).injective)
    (ComplexShape.up_mk k (k + 1) rfl)).comp e.bijective

/-- In degree zero there is no `lim¹` term: `H⁰(X; L)` is the limit of the `H⁰(F n; L)`. -/
theorem cohomologyToLim_zero_bijective : Function.Bijective (cohomologyToLim L hc hK 0) := by
  let e := (HomologicalComplex.homologyMapIso (cochainComplexIsoLimComplex L hc hK) 0).toLinearEquiv
  rw [cohomologyToLim_def, LinearMap.coe_comp]
  exact (ComplexTower.homologyToLim_bijective_of_subsingleton_limOne
    (cochainComplexTower_shift_surjective L fun n ↦ (hc n).injective) 0
    fun i hi ↦ absurd hi (by simp)).comp e.bijective

end Milnor

end TauCeti.LocalCoefficientSystem
