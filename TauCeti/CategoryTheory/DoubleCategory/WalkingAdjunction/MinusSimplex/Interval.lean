/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.MinusSimplex.Ordinal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Horizontal.Negative
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Monoidal
import TauCeti.CategoryTheory.Bicategory.Basic
import TauCeti.CategoryTheory.EqToHom
public import TauCeti.Data.Fin.Cast

/-!
# The interval model of the negative endomorphism category

Composing the finite-ordinal cut duality `Δ₊ᵒᵖ ≅ Δ_∂` with the negative simplex
isomorphism `Δ₊ᵒᵖ ≅ (minus ⟶ minus)` gives a strict isomorphism of categories
`intervalSimplexIso : IsoCat EndpointPreserving (minus ⟶ minus)`. Its forward
functor `intervalSimplex` sends the interval `⦋n⦌` to `(gf)ⁿ`, and in particular
the one-vertex interval `⦋0⦌` to the empty path `𝟙 minus`, while its strict
inverse `intervalOrdinal` sends `(gf)ⁿ` to `⦋n⦌`.

On morphisms, `intervalOrdinal` sends the generating counit `g ≫ f ⟶ 𝟙 minus`
to the unique endpoint-preserving map `⦋1⦌ ⟶ ⦋0⦌`, while `intervalSimplex`
maps inner cofaces `EndpointPreserving.δ` to duals of positive resolution
degeneracies, codegeneracies `EndpointPreserving.σ` to duals of positive
resolution faces, and `EndpointPreserving.toZero` to duals of positive
resolution counits.

Both functors intertwine horizontal composition in `minus ⟶ minus` with
interval concatenation in `EndpointPreserving`, in reversed factor order to match
diagrammatic path composition.

This file builds on Fernando Chu's strict category isomorphism API `IsoCat` and
Robin Carlier's ordinal-sum monoidal structure in Mathlib.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Opposite Simplicial
open TauCeti.AugmentedSimplexCategory TauCeti.SimplexCategory
open scoped CategoryTheory.Prod

/-- Strict isomorphism of categories between endpoint-preserving simplex maps and
the negative endomorphism category of the walking adjunction. -/
def intervalSimplexIso : IsoCat EndpointPreserving (minus ⟶ minus) :=
  cutIsoCat.symm.trans minusSimplexIso

/-- Realize endpoint-preserving simplex maps as negative walking-adjunction cells
via cut duality and opposite simplex realization. -/
def intervalSimplex : EndpointPreserving ⥤ (minus ⟶ minus) :=
  intervalSimplexIso.functor

@[simp]
theorem intervalSimplexIso_functor : intervalSimplexIso.functor = intervalSimplex := (rfl)

/-- `intervalSimplex` unfolds as `uncut` followed by `minusSimplex`. -/
theorem intervalSimplex_def : intervalSimplex = uncut ⋙ minusSimplex := by
  dsimp only [intervalSimplex, intervalSimplexIso]
  rw [IsoCat.trans_functor, IsoCat.symm_functor, cutIsoCat_inverse, minusSimplexIso_functor]

/-- Realizing an interval applies `minusSimplex` to its uncut opposite ordinal. -/
theorem intervalSimplex_obj (X : EndpointPreserving) :
    intervalSimplex.obj X = minusSimplex.obj (uncut.obj X) :=
  Functor.congr_obj intervalSimplex_def X

/-- Realizing an endpoint-preserving map applies `minusSimplex` to its uncut map,
with explicit path boundary transports. -/
theorem intervalSimplex_map {X Y : EndpointPreserving} (f : X ⟶ Y) :
    intervalSimplex.map f =
      eqToHom (intervalSimplex_obj X) ≫
        minusSimplex.map (uncut.map f) ≫
          eqToHom (intervalSimplex_obj Y).symm :=
  Functor.congr_hom intervalSimplex_def f

/-- Every negative endopath and cell comes uniquely from an endpoint-preserving
simplex object and map. -/
instance : intervalSimplex.IsIso :=
  intervalSimplexIso.isIso_functor

/-- Concrete interpretation of negative walking-adjunction cells in the interval
category `EndpointPreserving`, obtained by composing `minusOrdinal` with `cut`. -/
def intervalOrdinal : (minus ⟶ minus) ⥤ EndpointPreserving :=
  minusOrdinal ⋙ cut

/-- `intervalOrdinal` unfolds as `minusOrdinal` followed by `cut`. -/
theorem intervalOrdinal_def : intervalOrdinal = minusOrdinal ⋙ cut := (rfl)

/-- The interval interpretation of a negative endopath is the cut chain of its
negative ordinal. -/
theorem intervalOrdinal_obj (p : minus ⟶ minus) :
    intervalOrdinal.obj p = cut.obj (minusOrdinal.obj p) := (rfl)

/-- The interval interpretation of a negative cell is the cut map of its negative
ordinal map. -/
theorem intervalOrdinal_map {p q : minus ⟶ minus} (α : p ⟶ q) :
    intervalOrdinal.map α =
      eqToHom (intervalOrdinal_obj p) ≫
        cut.map (minusOrdinal.map α) ≫
          eqToHom (intervalOrdinal_obj q).symm :=
  Functor.congr_hom intervalOrdinal_def α

/-- Interpreting a realized interval recovers that interval, as an equality of
functors. -/
@[simp]
theorem intervalSimplex_comp_intervalOrdinal :
    intervalSimplex ⋙ intervalOrdinal = 𝟭 EndpointPreserving := by
  calc
    intervalSimplex ⋙ intervalOrdinal
      = uncut ⋙ ((minusSimplex ⋙ minusOrdinal) ⋙ cut) := by
          simp only [intervalSimplex_def, intervalOrdinal_def, Functor.assoc]
    _ = uncut ⋙ cut := by rw [minusSimplex_comp_minusOrdinal, Functor.id_comp]
    _ = 𝟭 EndpointPreserving := uncut_comp_cut

/-- The strict inverse of interval realization is the concrete interval
interpretation `intervalOrdinal`. -/
@[simp]
theorem intervalSimplexIso_inverse_eq_intervalOrdinal :
    intervalSimplexIso.inverse = intervalOrdinal := by
  apply intervalSimplexIso.functor_comp_injective
  rw [← intervalSimplexIso.unit_eq]
  simpa only [intervalSimplexIso_functor] using intervalSimplex_comp_intervalOrdinal.symm

/-- Realization after concrete interval interpretation fixes every negative
endopath and cell, as an equality of functors. -/
@[simp]
theorem intervalOrdinal_comp_intervalSimplex :
    intervalOrdinal ⋙ intervalSimplex = 𝟭 (minus ⟶ minus) := by
  rw [← intervalSimplexIso_inverse_eq_intervalOrdinal, ← intervalSimplexIso_functor]
  exact intervalSimplexIso.counit_eq

/-- Concrete interval interpretation is an isomorphism of categories. -/
instance : intervalOrdinal.IsIso := by
  rw [← intervalSimplexIso_inverse_eq_intervalOrdinal]
  exact intervalSimplexIso.symm.isIso_functor

/-- Realizing an interval and interpreting it back recovers the interval. -/
@[simp]
theorem intervalOrdinal_obj_intervalSimplex_obj (X : EndpointPreserving) :
    intervalOrdinal.obj (intervalSimplex.obj X) = X :=
  Functor.congr_obj intervalSimplex_comp_intervalOrdinal X

/-- Interpreting a negative endopath and realizing its interval recovers the path. -/
@[simp]
theorem intervalSimplex_obj_intervalOrdinal_obj (p : minus ⟶ minus) :
    intervalSimplex.obj (intervalOrdinal.obj p) = p :=
  Functor.congr_obj intervalOrdinal_comp_intervalSimplex p

/-- The alternating negative endopath `(gf)ⁿ` maps to the interval `⦋n⦌`. -/
@[simp]
theorem intervalOrdinal_obj_loopPow (n : ℕ) :
    intervalOrdinal.obj ((g ≫ f).loopPow n) = EndpointPreserving.mk n := by
  rw [intervalOrdinal_obj, minusOrdinal_obj_loopPow, cut_obj, unop_op, card_ofCard]

/-- The empty negative endopath `𝟙 minus` maps to the one-vertex interval `⦋0⦌`. -/
-- Prefer direct normalization over `intervalOrdinal_obj_loopPow` at `n = 0`.
@[simp high]
theorem intervalOrdinal_obj_id :
    intervalOrdinal.obj (𝟙 minus) = EndpointPreserving.mk 0 := by
  rw [intervalOrdinal_obj, minusOrdinal_obj_id, cut_obj, unop_op,
    _root_.AugmentedSimplexCategory.card_star]

/-- The interval `⦋n⦌` realizes to `(gf)ⁿ`. -/
@[simp]
theorem intervalSimplex_obj_mk (n : ℕ) :
    intervalSimplex.obj (EndpointPreserving.mk n) = (g ≫ f).loopPow n := by
  rw [intervalSimplex_obj, uncut_obj, _root_.SimplexCategory.len_mk,
    minusSimplex_obj_ofCard]

/-- The one-vertex interval `⦋0⦌` realizes to the empty negative endopath `𝟙 minus`. -/
-- Prefer direct normalization over `intervalSimplex_obj_mk` at `n = 0`.
@[simp high]
theorem intervalSimplex_obj_zero :
    intervalSimplex.obj (EndpointPreserving.mk 0) = 𝟙 minus := by
  rw [intervalSimplex_obj, uncut_obj, _root_.SimplexCategory.len_mk,
    ofCard_zero, minusSimplex_obj_star]

/-- The path length of a realized interval `⦋n⦌` is `2 * n`. -/
@[simp]
theorem length_intervalSimplex_obj (X : EndpointPreserving) :
    (intervalSimplex.obj X).length = 2 * X.obj.len := by
  rw [intervalSimplex_obj, length_minusSimplex_obj, uncut_obj, unop_op, card_ofCard]

/-- Path length is determined by the size of its interval ordinal interpretation. -/
theorem length_eq_intervalOrdinal_obj (p : minus ⟶ minus) :
    p.length = 2 * (intervalOrdinal.obj p).obj.len := by
  have h := congrArg Quiver.Path.length (intervalSimplex_obj_intervalOrdinal_obj p)
  rw [length_intervalSimplex_obj] at h
  exact h.symm

/-- The generating counit maps to the unique map `⦋1⦌ ⟶ ⦋0⦌` in `Δ_∂`, with its
boundary transports. -/
@[simp]
theorem intervalOrdinal_map_counit :
    intervalOrdinal.map counit =
      eqToHom (by rw [← Quiver.Path.loopPow_one (g ≫ f), intervalOrdinal_obj_loopPow]) ≫
        EndpointPreserving.toZero (EndpointPreserving.mk 1) ≫
        eqToHom intervalOrdinal_obj_id.symm :=
  EndpointPreserving.hom_ext' (by
    ext i : 2
    exact Subsingleton.elim (α := Fin 1) _ _)

private theorem intervalSimplex_map_heq_of_uncut {X Y : EndpointPreserving}
    {U V : AugmentedSimplexCategoryᵒᵖ} {f : X ⟶ Y} {g : U ⟶ V}
    (hX : uncut.obj X = U) (hY : uncut.obj Y = V) (h : uncut.map f ≍ g) :
    intervalSimplex.map f ≍ minusSimplex.map g := by
  refine (heq_of_eq (intervalSimplex_map f)).trans ?_
  refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_)
  exact minusSimplex.map_heq hX hY h

/-- The terminal map `⦋n + 1⦌ ⟶ ⦋0⦌` realizes to the dual of the positive resolution
counit, with explicit boundary transports. -/
@[simp]
theorem intervalSimplex_map_toZero (n : ℕ) :
    intervalSimplex.map (EndpointPreserving.toZero (EndpointPreserving.mk (n + 1))) =
      eqToHom ((intervalSimplex_obj _).trans (minusSimplex_obj _)) ≫
        dualCell (((plusComonad.resolutionCounit (n + 1)).app (op (𝟙 plus))).unop) ≫
          eqToHom ((intervalSimplex_obj _).trans (minusSimplex_obj _)).symm := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).2
  refine (intervalSimplex_map_heq_of_uncut rfl rfl (heq_of_eq (uncut_map_toZero _))).trans ?_
  refine (heq_of_eq (minusSimplex_map_homTo n)).trans ?_
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- The unique map `⦋1⦌ ⟶ ⦋0⦌` in `Δ_∂` realizes to the generating counit, with its
path boundary transports. -/
theorem intervalSimplex_map_counit :
    intervalSimplex.map (EndpointPreserving.toZero (EndpointPreserving.mk 1)) =
      eqToHom (by
        rw [intervalSimplex_obj_mk, Quiver.Path.loopPow_succ,
          Quiver.Path.loopPow_zero, Quiver.Path.nil_comp]) ≫ counit ≫
        eqToHom intervalSimplex_obj_zero.symm := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).2
  refine (intervalSimplex_map_heq_of_uncut rfl rfl (heq_of_eq (uncut_map_toZero _))).trans ?_
  refine (heq_of_eq minusSimplex_map_counit).trans ?_
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- Endpoint-preserving inner cofaces realize to the duals of positive resolution
degeneracies, with explicit boundary transports. -/
@[simp]
theorem intervalSimplex_map_δ {n : ℕ} (i : Fin (n + 1)) :
    intervalSimplex.map (EndpointPreserving.δ i) =
      eqToHom ((intervalSimplex_obj _).trans (minusSimplex_obj _)) ≫
        dualCell (((plusComonad.resolutionDegeneracy n i).app (op (𝟙 plus))).unop) ≫
          eqToHom ((intervalSimplex_obj _).trans (minusSimplex_obj _)).symm := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).2
  refine (intervalSimplex_map_heq_of_uncut rfl rfl (heq_of_eq (uncut_map_δ i))).trans ?_
  refine (heq_of_eq (minusSimplex_map_σ i)).trans ?_
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- Endpoint-preserving codegeneracies realize to the duals of positive resolution
faces, with explicit boundary transports. -/
@[simp]
theorem intervalSimplex_map_σ_succ {n : ℕ} (i : Fin (n + 2)) :
    intervalSimplex.map (EndpointPreserving.σ (n := n + 1) i) =
      eqToHom ((intervalSimplex_obj _).trans (minusSimplex_obj _)) ≫
        dualCell (((plusComonad.resolutionFace (n + 1) i).app (op (𝟙 plus))).unop) ≫
          eqToHom ((intervalSimplex_obj _).trans (minusSimplex_obj _)).symm := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).2
  refine (intervalSimplex_map_heq_of_uncut rfl rfl (heq_of_eq (uncut_map_σ_succ i))).trans ?_
  refine (heq_of_eq (minusSimplex_map_δ i)).trans ?_
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- Interval interpretation turns negative path concatenation into interval concatenation
with reversed factors. -/
@[simp]
theorem intervalOrdinal_obj_comp (p q : minus ⟶ minus) :
    intervalOrdinal.obj (p ≫ q) = intervalOrdinal.obj q ⊗ intervalOrdinal.obj p := by
  simp only [intervalOrdinal_obj, minusOrdinal_obj_comp, EndpointPreserving.tensorObj_cut]

/-- Interval realization turns interval concatenation into negative path composition
with reversed factors. -/
@[simp]
theorem intervalSimplex_obj_tensor (X Y : EndpointPreserving) :
    intervalSimplex.obj (X ⊗ Y) = intervalSimplex.obj Y ≫ intervalSimplex.obj X := by
  apply intervalOrdinal.bijective_obj.injective
  rw [intervalOrdinal_obj_intervalSimplex_obj, intervalOrdinal_obj_comp,
    intervalOrdinal_obj_intervalSimplex_obj, intervalOrdinal_obj_intervalSimplex_obj]

/-- Negative interval interpretation identifies the full horizontal-composition functor
with interval concatenation, with its two factors reversed. -/
theorem uncurry_precomposing_comp_intervalOrdinal :
    Functor.uncurry.obj (precomposing minus minus minus) ⋙ intervalOrdinal =
      (intervalOrdinal.prod intervalOrdinal) ⋙
        CategoryTheory.Prod.swap EndpointPreserving EndpointPreserving ⋙
          tensor EndpointPreserving := by
  rw [intervalOrdinal_def, ← Functor.assoc, uncurry_precomposing_comp_minusOrdinal,
    Functor.assoc, Functor.assoc, EndpointPreserving.tensor_comp_cut]
  -- `Prod.swap` commutes with `F.prod F` definitionally, and
  -- `(F ⋙ G).prod (F ⋙ G)` is definitionally `F.prod F ⋙ G.prod G`.
  rfl

/-- Negative horizontal pasting is interval concatenation with reversed factors.
All cells and boundary paths are arbitrary, including empty paths. -/
theorem intervalOrdinal_map_whiskerRight_comp_whiskerLeft {p q r s : minus ⟶ minus}
    (α : p ⟶ q) (β : r ⟶ s) :
    intervalOrdinal.map (α ▷ r ≫ q ◁ β) =
      eqToHom (intervalOrdinal_obj_comp p r) ≫
        (intervalOrdinal.map β ⊗ₘ intervalOrdinal.map α) ≫
          eqToHom (intervalOrdinal_obj_comp q s).symm :=
  Functor.congr_hom uncurry_precomposing_comp_intervalOrdinal
    (X := (p, r)) (Y := (q, s)) (α, β)

/-- Right whiskering a negative cell fixes the first interval block and acts on the
second in `EndpointPreserving`. -/
@[simp]
theorem intervalOrdinal_map_whiskerRight {p q : minus ⟶ minus}
    (α : p ⟶ q) (r : minus ⟶ minus) :
    intervalOrdinal.map (α ▷ r) =
      eqToHom (intervalOrdinal_obj_comp p r) ≫
        (intervalOrdinal.obj r ◁ intervalOrdinal.map α) ≫
          eqToHom (intervalOrdinal_obj_comp q r).symm := by
  have h := intervalOrdinal_map_whiskerRight_comp_whiskerLeft α (𝟙 r)
  simpa only [Bicategory.whiskerLeft_id, Category.comp_id, intervalOrdinal.map_id,
    MonoidalCategory.id_tensorHom] using h

/-- Left whiskering a negative cell acts on the first interval block and fixes the
second in `EndpointPreserving`. -/
@[simp]
theorem intervalOrdinal_map_whiskerLeft (r : minus ⟶ minus) {p q : minus ⟶ minus}
    (α : p ⟶ q) :
    intervalOrdinal.map (r ◁ α) =
      eqToHom (intervalOrdinal_obj_comp r p) ≫
        (intervalOrdinal.map α ▷ intervalOrdinal.obj r) ≫
          eqToHom (intervalOrdinal_obj_comp r q).symm := by
  have h := intervalOrdinal_map_whiskerRight_comp_whiskerLeft (𝟙 r) α
  simpa only [Bicategory.id_whiskerRight, Category.id_comp, intervalOrdinal.map_id,
    MonoidalCategory.tensorHom_id] using h

/-- Postcomposition by a negative endopath is intertwined with left interval
concatenation by its interval. -/
theorem postcomp_comp_intervalOrdinal (r : minus ⟶ minus) :
    postcomp minus r ⋙ intervalOrdinal =
      intervalOrdinal ⋙ tensorLeft (intervalOrdinal.obj r) := by
  refine CategoryTheory.Functor.ext (fun p ↦ intervalOrdinal_obj_comp p r) ?_
  intro p q α
  exact intervalOrdinal_map_whiskerRight α r

/-- Precomposition by a negative endopath is intertwined with right interval
concatenation by its interval. -/
theorem precomp_comp_intervalOrdinal (p : minus ⟶ minus) :
    precomp minus p ⋙ intervalOrdinal =
      intervalOrdinal ⋙ tensorRight (intervalOrdinal.obj p) := by
  refine CategoryTheory.Functor.ext (fun r ↦ intervalOrdinal_obj_comp p r) ?_
  intro r s α
  exact intervalOrdinal_map_whiskerLeft p α

/-- Interval realization carries interval concatenation to the full negative
horizontal-composition functor, reversing its factors. -/
theorem tensor_comp_intervalSimplex :
    tensor EndpointPreserving ⋙ intervalSimplex =
      (intervalSimplex.prod intervalSimplex) ⋙
        CategoryTheory.Prod.swap (minus ⟶ minus) (minus ⟶ minus) ⋙
          Functor.uncurry.obj (precomposing minus minus minus) := by
  apply intervalSimplexIso.symm.comp_functor_injective
  simp only [IsoCat.symm_functor, intervalSimplexIso_inverse_eq_intervalOrdinal]
  rw [Functor.assoc, intervalSimplex_comp_intervalOrdinal, Functor.comp_id,
    Functor.assoc, Functor.assoc, uncurry_precomposing_comp_intervalOrdinal]
  -- `Prod.swap` commutes with `F.prod F` definitionally, and
  -- `(F ⋙ G).prod (F ⋙ G)` is definitionally `F.prod F ⋙ G.prod G`.
  exact (congrArg
    (fun H : EndpointPreserving ⥤ EndpointPreserving ↦
      H.prod H ⋙ tensor EndpointPreserving)
    intervalSimplex_comp_intervalOrdinal).symm

/-- Realizing a tensor product of interval maps is horizontal pasting of their
realized cells in reversed order, with explicit path transports. -/
@[simp]
theorem intervalSimplex_map_tensorHom {X Y R S : EndpointPreserving}
    (α : X ⟶ Y) (β : R ⟶ S) :
    intervalSimplex.map (α ⊗ₘ β) =
      eqToHom (intervalSimplex_obj_tensor X R) ≫
        (intervalSimplex.map β ▷ intervalSimplex.obj X ≫
          intervalSimplex.obj S ◁ intervalSimplex.map α) ≫
            eqToHom (intervalSimplex_obj_tensor Y S).symm :=
  Functor.congr_hom tensor_comp_intervalSimplex (X := (X, R)) (Y := (Y, S)) (α, β)

/-- Right whiskering an interval map realizes to left whiskering its negative cell,
with explicit path boundary transports. -/
@[simp]
theorem intervalSimplex_map_whiskerRight {X Y : EndpointPreserving}
    (α : X ⟶ Y) (R : EndpointPreserving) :
    intervalSimplex.map (α ▷ R) =
      eqToHom (intervalSimplex_obj_tensor X R) ≫
        intervalSimplex.obj R ◁ intervalSimplex.map α ≫
          eqToHom (intervalSimplex_obj_tensor Y R).symm := by
  have h := intervalSimplex_map_tensorHom α (𝟙 R)
  simpa only [MonoidalCategory.tensorHom_id, intervalSimplex.map_id,
    Bicategory.id_whiskerRight, Category.id_comp] using h

/-- Left whiskering an interval map realizes to right whiskering its negative cell,
with explicit path boundary transports. -/
@[simp]
theorem intervalSimplex_map_whiskerLeft (R : EndpointPreserving)
    {X Y : EndpointPreserving} (α : X ⟶ Y) :
    intervalSimplex.map (R ◁ α) =
      eqToHom (intervalSimplex_obj_tensor R X) ≫
        intervalSimplex.map α ▷ intervalSimplex.obj R ≫
          eqToHom (intervalSimplex_obj_tensor R Y).symm := by
  have h := intervalSimplex_map_tensorHom (𝟙 R) α
  simpa only [MonoidalCategory.id_tensorHom, intervalSimplex.map_id,
    Bicategory.whiskerLeft_id, Category.comp_id] using h

/-- Interval realization identifies right interval concatenation with precomposition
by the realized path, as an equality of full functors. -/
theorem tensorRight_comp_intervalSimplex (R : EndpointPreserving) :
    tensorRight R ⋙ intervalSimplex =
      intervalSimplex ⋙ precomp minus (intervalSimplex.obj R) := by
  refine CategoryTheory.Functor.ext (fun X ↦ intervalSimplex_obj_tensor X R) ?_
  intro X Y α
  exact intervalSimplex_map_whiskerRight α R

/-- Interval realization identifies left interval concatenation with postcomposition
by the realized path, as an equality of full functors. -/
theorem tensorLeft_comp_intervalSimplex (R : EndpointPreserving) :
    tensorLeft R ⋙ intervalSimplex =
      intervalSimplex ⋙ postcomp minus (intervalSimplex.obj R) := by
  refine CategoryTheory.Functor.ext (fun X ↦ intervalSimplex_obj_tensor R X) ?_
  intro X Y α
  exact intervalSimplex_map_whiskerLeft R α

/-- Every negative endopath maps under `intervalOrdinal` to `[p.length / 2]`. -/
theorem intervalOrdinal_obj_eq (p : minus ⟶ minus) :
    intervalOrdinal.obj p = EndpointPreserving.mk (p.length / 2) := by
  rw [intervalOrdinal_obj, cut_obj, card_minusOrdinal_obj]

/-- A negative endopath of length `2 * n` represents the interval `[n]`. -/
theorem intervalOrdinal_obj_eq_of_length {p : minus ⟶ minus} {n : ℕ}
    (h : p.length = 2 * n) : intervalOrdinal.obj p = EndpointPreserving.mk n := by
  rw [intervalOrdinal_obj_eq, h]
  congr 1
  omega

/-- Every minus endopath is the alternating loop indexed by half its length. -/
@[simp]
theorem gf_loopPow_length_div_two (p : minus ⟶ minus) :
    (g ≫ f).loopPow (p.length / 2) = p := by
  conv_rhs => rw [← intervalSimplex_obj_intervalOrdinal_obj p, intervalOrdinal_obj_eq,
      intervalSimplex_obj_mk]

/-- The source boundary of a doubly whiskered unit under `intervalOrdinal`. -/
theorem intervalOrdinal_obj_unit_whiskered_src (a b : ℕ) :
    intervalOrdinal.obj ((((g ≫ f).loopPow a ≫ g) ≫ 𝟙 plus) ≫ (f ≫ (g ≫ f).loopPow b)) =
      EndpointPreserving.mk (a + b + 1) := by
  apply intervalOrdinal_obj_eq_of_length
  simp only [length_comp, length_id, length_f, length_g, length_gf_loopPow]
  omega

/-- The target boundary of a doubly whiskered unit under `intervalOrdinal`. -/
theorem intervalOrdinal_obj_unit_whiskered_tgt (a b : ℕ) :
    intervalOrdinal.obj ((((g ≫ f).loopPow a ≫ g) ≫ (f ≫ g)) ≫ (f ≫ (g ≫ f).loopPow b)) =
      EndpointPreserving.mk (a + b + 2) := by
  apply intervalOrdinal_obj_eq_of_length
  simp only [length_comp, length_f, length_g, length_gf_loopPow]
  omega

/-- The source boundary of a doubly whiskered counit under `intervalOrdinal`. -/
theorem intervalOrdinal_obj_counit_whiskered_src (a b : ℕ) :
    intervalOrdinal.obj (((g ≫ f).loopPow a ≫ (g ≫ f)) ≫ (g ≫ f).loopPow b) =
      EndpointPreserving.mk (a + b + 1) := by
  apply intervalOrdinal_obj_eq_of_length
  simp only [length_comp, length_f, length_g, length_gf_loopPow]
  omega

/-- The target boundary of a doubly whiskered counit under `intervalOrdinal`. -/
theorem intervalOrdinal_obj_counit_whiskered_tgt (a b : ℕ) :
    intervalOrdinal.obj (((g ≫ f).loopPow a ≫ 𝟙 minus) ≫ (g ≫ f).loopPow b) =
      EndpointPreserving.mk (a + b) := by
  apply intervalOrdinal_obj_eq_of_length
  simp only [length_comp, length_id, length_gf_loopPow]
  omega

/-- Any doubly whiskered generating unit into `minus ⟶ minus` acts under `intervalOrdinal` as
the corresponding endpoint-preserving inner coface map. -/
theorem intervalOrdinal_map_unit_whiskered (a b : ℕ) :
    intervalOrdinal.map ((((g ≫ f).loopPow a ≫ g) ◁ unit) ▷ (f ≫ (g ≫ f).loopPow b)) ≍
      EndpointPreserving.δ (n := a + b) ⟨b, by omega⟩ := by
  refine (Functor.hcongr_hom intervalOrdinal_def _).trans ?_
  refine (cut.map_heq ?_ ?_ (minusOrdinal_map_unit_whiskered a b)).trans
    (heq_of_eq (cut_map_σ_op ⟨b, by omega⟩))
  · apply minusOrdinal_obj_eq_of_length
    simp only [length_comp, length_id, length_f, length_g, length_gf_loopPow]
    omega
  · apply minusOrdinal_obj_eq_of_length
    simp only [length_comp, length_f, length_g, length_gf_loopPow]
    omega

/-- Any doubly whiskered generating counit into `minus ⟶ minus` acts under `intervalOrdinal` as
the corresponding endpoint-preserving codegeneracy map. -/
theorem intervalOrdinal_map_counit_whiskered (a b : ℕ) :
    intervalOrdinal.map (((g ≫ f).loopPow a ◁ counit) ▷ (g ≫ f).loopPow b) ≍
      EndpointPreserving.σ (n := a + b) ⟨b, by omega⟩ := by
  by_cases h0 : a + b = 0
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h0
    have hz : (g ≫ f).loopPow 0 = 𝟙 minus := Quiver.Path.loopPow_zero _
    have hcell : ((g ≫ f).loopPow 0 ◁ counit) ▷ (g ≫ f).loopPow 0 ≍
        ((𝟙 minus) ◁ counit) ▷ 𝟙 minus :=
      Bicategory.whiskerLeft_whiskerRight_heq hz rfl rfl HEq.rfl hz
    have himap := intervalOrdinal.map_heq (by rw [hz]) (by rw [hz]) hcell
    refine himap.trans ((Functor.hcongr_hom intervalOrdinal_def _).trans ?_)
    refine (cut.map_heq ?_ ?_ minusOrdinal_map_counit_whiskered_zero).trans ?_
    · rw [Strict.id_comp, Strict.comp_id, ← Quiver.Path.loopPow_one (g ≫ f),
        minusOrdinal_obj_loopPow, ofCard_succ]
    · rw [Strict.comp_id, Strict.comp_id, minusOrdinal_obj_id]
    · refine (heq_of_eq (_root_.AugmentedSimplexCategory.cut_map_to_op (.of ⦋0⦌))).trans ?_
      exact heq_of_eq (EndpointPreserving.hom_ext' (by
        ext i : 2
        exact Subsingleton.elim (α := Fin 1) _ _))
  · obtain ⟨k, h⟩ := Nat.exists_eq_succ_of_ne_zero h0
    refine (Functor.hcongr_hom intervalOrdinal_def _).trans ?_
    refine (cut.map_heq ?_ ?_ (minusOrdinal_map_counit_whiskered h)).trans ?_
    · apply minusOrdinal_obj_eq_of_length
      simp only [length_comp, length_f, length_g, length_gf_loopPow]
      omega
    · apply minusOrdinal_obj_eq_of_length
      simp only [length_comp, length_id, length_gf_loopPow]
      omega
    · refine (heq_of_eq (cut_map_δ_op (n := k) ⟨b, by omega⟩)).trans ?_
      exact Fin.heq_apply (fun {n} i ↦ EndpointPreserving.σ (n := n) i)
        h.symm _ _ rfl

end TauCeti.WalkingAdjunction
