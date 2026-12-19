/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.Limits
public import TauCeti.AlgebraicTopology.Quasicategory.Core
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import Mathlib.CategoryTheory.LiftingProperties.Adjunction

import TauCeti.AlgebraicTopology.SimplicialSet.Horn

/-!
# Marked anodyne extensions

The *marked anodyne extensions* are the morphisms of marked simplicial sets with the left lifting
property with respect to every morphism which has the right lifting property with respect to the
following generators (HTT Definition 3.1.1.1):

1. the inner horn inclusions `Λ[n, i]♭ ⟶ Δ[n]♭` for `0 < i < n`;
2. the inclusions `Λ[n + 1, n + 1] ⟶ Δ[n + 1]` of the last horns, where in both the edge from
   `n` to `n + 1` is marked together with the degenerate edges;
3. the morphism `Δ[2] ⟶ Δ[2]♯` from `Δ[2]` marked at the two edges of its spine `Λ[2, 1]`, that
   is, from the pushout `Λ[2, 1]♯ ⊔ Δ[2]♭` of `Λ[2, 1]♭ ⟶ Λ[2, 1]♯` along `Λ[2, 1]♭ ⟶ Δ[2]♭`;
4. the morphisms `K♭ ⟶ K♯` for every Kan complex `K`.

Being defined by a left lifting property, they form a weakly saturated class. They are the
anodyne extensions of the marked models for Cartesian fibrations. The morphisms with the right
lifting property with respect to them are the marked fibrations. An object of the Cartesian
model structure is fibrant exactly when its morphism to the base has this lifting property, and
over a point the fibrant objects are the quasicategories marked at their equivalences (HTT
Proposition 3.1.4.1).

This file proves the properties of the class which do not use Cartesian edges or Joyal's theorem
on special outer horns. The functor `(-)♭` sends inner anodyne extensions to marked anodyne
extensions, and the functor `(-)♯` sends every morphism with the right lifting property with
respect to the horns `Λ[n, i]`, `0 < i`, for instance every Kan fibration, to a morphism with the
right lifting property with respect to marked anodyne extensions; in particular `K♯` is fibrant
for every Kan complex `K`. Conversely, if a marked simplicial set `X` is fibrant, that is
`X ⟶ 𝟙_` has the right lifting property with respect to marked anodyne extensions, then its
underlying simplicial set is a quasicategory, a composite of two marked edges is marked,
and every morphism from a Kan complex sends all edges to marked edges.
The identification of marked edges with equivalences is in `Marked.Cartesian`.

## Main definitions

* `TauCeti.MarkedSSet.markedAnodyneGenerators`: the four families of generators above.
* `TauCeti.MarkedSSet.markedAnodyneExtensions`: the marked anodyne extensions.

## Main results

* `TauCeti.MarkedSSet.markedAnodyneExtensions.flat_map`: `(-)♭` sends inner anodyne extensions to
  marked anodyne extensions.
* `TauCeti.MarkedSSet.rlp_markedAnodyneExtensions_sharp_map`: `(-)♯` sends a morphism with the
  right lifting property with respect to the horns `Λ[n, i]`, `0 < i`, to a morphism with the right
  lifting property with respect to marked anodyne extensions.
* `TauCeti.MarkedSSet.rlp_markedAnodyneExtensions_toUnit_sharp_obj`: `K♯` is fibrant for every Kan
  complex `K`.
* `TauCeti.MarkedSSet.hasLiftingProperty_iff_of_hom_eq_id`: lifting against a morphism `A ⟶ A♯`
  which is the identity on underlying simplicial sets only asks to mark edges.
* `hasLiftingProperty_spineMarkedToSharp_iff` characterizes lifting against the marked
  spine by closure under composition over marked edges.
* `quasicategory_of_rlp_markedAnodyneExtensions`, `mem_marked_of_compStruct`
  and `map_mem_marked_of_kanComplex` give the properties of fibrant objects listed above.

## References

* J. Lurie, *Higher Topos Theory*, Definition 3.1.1.1 and Proposition 3.1.4.1.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite Simplicial
  CartesianMonoidalCategory

universe u

namespace TauCeti

namespace MarkedSSet

section generators

/-- The standard simplex `Δ[n + 1]` marked at its last edge, from `n` to `n + 1`. -/
abbrev lastEdgeSimplex (n : ℕ) : MarkedSSet.{u} :=
  ofEdges Δ[n + 1]
    {SSet.stdSimplex.edge (n + 1) (Fin.last n).castSucc (Fin.last (n + 1)) (Fin.le_last _)}

/-- The horn `Λ[n + 1, n + 1]` marked at the last edge of `Δ[n + 1]`. For `n = 0` this edge does
not lie in the horn, and no nondegenerate edge is marked. -/
abbrev lastEdgeHorn (n : ℕ) : MarkedSSet.{u} :=
  ofEdges Λ[n + 1, Fin.last (n + 1)]
    (Λ[n + 1, Fin.last (n + 1)].ι.app _ ⁻¹'
      {SSet.stdSimplex.edge (n + 1) (Fin.last n).castSucc (Fin.last (n + 1)) (Fin.le_last _)})

/-- The distinguished last edge in a last horn of dimension at least two. -/
abbrev lastEdgeHornEdge (n : ℕ) : (lastEdgeHorn.{u} (n + 1)).toSSet _⦋1⦌ :=
  SSet.horn.edge (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc
    (Fin.last (n + 2)) (Fin.le_last _) (by simp)

/-- The distinguished horn edge is the unique edge over the last edge of the simplex. -/
lemma lastEdgeHorn_ι_app_eq_iff (n : ℕ) (z : (lastEdgeHorn.{u} (n + 1)).toSSet _⦋1⦌) :
    Λ[n + 2, Fin.last (n + 2)].ι.app _ z =
      SSet.stdSimplex.edge (n + 2) (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
        (Fin.le_last _) ↔ z = lastEdgeHornEdge n :=
  -- The inclusion takes the subtype value, which for horn.edge is the defining simplex edge.
  ⟨fun h ↦ Subtype.ext h, by rintro rfl; rfl⟩

lemma lastEdgeHornEdge_mem_marked (n : ℕ) :
    lastEdgeHornEdge.{u} n ∈ (lastEdgeHorn (n + 1)).marked :=
  Or.inr rfl

/-- The inclusion of the marked horn `lastEdgeHorn n` into `lastEdgeSimplex n`. -/
def lastEdgeHornι (n : ℕ) : lastEdgeHorn.{u} n ⟶ lastEdgeSimplex n :=
  ofEdgesHom Λ[n + 1, Fin.last (n + 1)].ι fun _ he ↦ Or.inr he

@[simp]
lemma lastEdgeHornι_hom (n : ℕ) :
    (lastEdgeHornι.{u} n).hom = Λ[n + 1, Fin.last (n + 1)].ι :=
  ofEdgesHom_hom _ _

/-- The standard simplex `Δ[2]` marked at the two edges of its spine `Λ[2, 1]`, the faces `δ 2`
from `0` to `1` and `δ 0` from `1` to `2`. This is the pushout of `Λ[2, 1]♭ ⟶ Λ[2, 1]♯` along
`Λ[2, 1]♭ ⟶ Δ[2]♭`. -/
abbrev spineMarked : MarkedSSet.{u} :=
  ofEdges Δ[2]
    {SSet.yonedaEquiv (SSet.stdSimplex.δ 2), SSet.yonedaEquiv (SSet.stdSimplex.δ 0)}

/-- The morphism from `Δ[2]` marked along its spine to `Δ[2]♯`, the identity on underlying
simplicial sets. -/
def spineMarkedToSharp : spineMarked.{u} ⟶ sharp.obj Δ[2] :=
  toSharp (𝟙 _)

@[simp]
lemma spineMarkedToSharp_hom : spineMarkedToSharp.{u}.hom = 𝟙 Δ[2] :=
  (rfl)

/-- The generators of the marked anodyne extensions (HTT Definition 3.1.1.1). -/
inductive markedAnodyneGenerators : MorphismProperty MarkedSSet.{u} where
  | innerHorn {n : ℕ} (i : Fin (n + 3)) (h0 : 0 < i) (hn : i < Fin.last (n + 2)) :
    markedAnodyneGenerators (flat.map Λ[n + 2, i].ι)
  | lastEdgeHorn (n : ℕ) : markedAnodyneGenerators (lastEdgeHornι n)
  | spine : markedAnodyneGenerators spineMarkedToSharp
  | kanComplex (K : SSet.{u}) [K.KanComplex] : markedAnodyneGenerators (flatToSharp.app K)

/-- The marked anodyne extensions: the morphisms with the left lifting property with respect to
every morphism with the right lifting property with respect to `markedAnodyneGenerators`. -/
def markedAnodyneExtensions : MorphismProperty MarkedSSet.{u} :=
  markedAnodyneGenerators.rlp.llp
deriving IsMultiplicative, RespectsIso, IsStableUnderCobaseChange,
  IsStableUnderRetracts, IsStableUnderTransfiniteComposition,
  IsStableUnderCoproducts

lemma markedAnodyneExtensions_eq_llp_rlp :
    markedAnodyneExtensions.{u} = markedAnodyneGenerators.rlp.llp :=
  (rfl)

lemma markedAnodyneGenerators_le :
    markedAnodyneGenerators.{u} ≤ markedAnodyneExtensions :=
  le_llp_rlp _

/-- A morphism has the right lifting property with respect to all marked anodyne extensions
exactly when it has it with respect to the generators. -/
lemma rlp_markedAnodyneExtensions :
    markedAnodyneExtensions.{u}.rlp = markedAnodyneGenerators.rlp :=
  rlp_llp_rlp _

/-- The functor `(-)♭` sends inner anodyne extensions to marked anodyne extensions. -/
lemma markedAnodyneExtensions.flat_map {A B : SSet.{u}} {f : A ⟶ B}
    (hf : SSet.innerAnodyneExtensions f) : markedAnodyneExtensions (flat.map f) := by
  intro X Y p hp
  rw [flatForgetAdj.hasLiftingProperty_iff]
  apply hf
  rintro _ _ _ ⟨i, h0, hn⟩
  exact (flatForgetAdj.hasLiftingProperty_iff _ _).1 (hp _ (.innerHorn i h0 hn))

end generators

section lifting

variable {X Y : MarkedSSet.{u}}

/-- Lifting against a morphism `A ⟶ A♯` which is the identity on underlying simplicial sets: every
morphism `A ⟶ X` sending all edges to edges with marked image in `Y` sends all edges to marked
edges. -/
lemma hasLiftingProperty_iff_of_hom_eq_id {A : MarkedSSet.{u}} (i : A ⟶ sharp.obj A.toSSet)
    (hi : i.hom = 𝟙 _) (p : X ⟶ Y) :
    HasLiftingProperty i p ↔ ∀ a : A ⟶ X, (∀ e, p.hom.app _ (a.hom.app _ e) ∈ Y.marked) →
      ∀ e, a.hom.app _ e ∈ X.marked := by
  have hcomp {Z : MarkedSSet.{u}} (b : sharp.obj A.toSSet ⟶ Z) : (i ≫ b).hom = b.hom := by
    rw [hom_comp, hi]
    exact Category.id_comp _
  refine ⟨fun _ a ha e ↦ ?_, fun H ↦ ⟨fun {a b} sq ↦ ?_⟩⟩
  · let b : sharp.obj A.toSSet ⟶ Y := ⟨a.hom ≫ p.hom, fun e _ ↦ ha e⟩
    have sq : CommSq a i p b := ⟨by ext : 1; rw [hcomp]; exact hom_comp a p⟩
    rw [← congrArg Hom.hom sq.fac_left, hcomp]
    exact map_mem_marked _ (mem_sharp_marked e)
  · have hw : a.hom ≫ p.hom = b.hom := (congrArg Hom.hom sq.w).trans (hcomp b)
    have hb (e : A.toSSet _⦋1⦌) : p.hom.app _ (a.hom.app _ e) ∈ Y.marked := by
      rw [← NatTrans.comp_app_apply, hw]
      exact map_mem_marked b (mem_sharp_marked e)
    exact ⟨⟨{ l := ⟨a.hom, fun e _ ↦ H a hb e⟩
              fac_left := by ext : 1; exact hcomp _
              fac_right := by ext : 1; exact hw }⟩⟩

/-- Lifting against the marked spine means composites of marked edges are marked
whenever the composite itself has marked image in the base. -/
theorem hasLiftingProperty_spineMarkedToSharp_iff (p : X ⟶ Y) :
    HasLiftingProperty spineMarkedToSharp p ↔ ∀ σ : X.toSSet _⦋2⦌,
      X.toSSet.δ 2 σ ∈ X.marked → X.toSSet.δ 0 σ ∈ X.marked →
      p.hom.app _ (X.toSSet.δ 1 σ) ∈ Y.marked → X.toSSet.δ 1 σ ∈ X.marked := by
  rw [hasLiftingProperty_iff_of_hom_eq_id spineMarkedToSharp spineMarkedToSharp_hom]
  constructor
  · intro H σ h₂ h₀ h₁
    let a : spineMarked ⟶ X := ofEdgesHom (SSet.yonedaEquiv.symm σ) (by
      rintro _ (rfl | rfl) <;>
        simpa [← SSet.yonedaEquiv_comp, SSet.stdSimplex.δ_comp_yonedaEquiv_symm])
    have hm (i : Fin 3) : Y.toSSet.δ i (SSet.yonedaEquiv (a.hom ≫ p.hom)) ∈ Y.marked := by
      rw [SSet.yonedaEquiv_comp, ← SSet.δ_naturality_apply]
      simp only [a, ofEdgesHom_hom, Equiv.apply_symm_apply]
      fin_cases i
      · exact map_mem_marked p h₀
      · exact h₁
      · exact map_mem_marked p h₂
    simpa [a, ← SSet.yonedaEquiv_comp, SSet.stdSimplex.δ_comp_yonedaEquiv_symm] using
      H a (mem_marked_of_faces _ hm) (SSet.yonedaEquiv (SSet.stdSimplex.δ 1))
  · intro H a ha
    have h₀ := map_mem_marked a (e := SSet.yonedaEquiv (SSet.stdSimplex.δ 0))
      (Or.inr (Or.inr rfl))
    have h₂ := map_mem_marked a (e := SSet.yonedaEquiv (SSet.stdSimplex.δ 2))
      (Or.inr (Or.inl rfl))
    have h₁ := ha (SSet.yonedaEquiv (SSet.stdSimplex.δ 1))
    simp only [← SSet.yonedaEquiv_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at h₀ h₁ h₂
    apply mem_marked_of_faces a.hom
    intro i
    fin_cases i
    · exact h₀
    · exact H _ h₂ h₀ h₁
    · exact h₂

/-- The functor `(-)♯` sends a morphism with the right lifting property with respect to the horns
`Λ[n + 1, i]` with `0 < i` to a morphism with the right lifting property with respect to all marked
anodyne extensions. -/
lemma rlp_markedAnodyneExtensions_sharp_map {A B : SSet.{u}} (p : A ⟶ B)
    (hp : ∀ ⦃n : ℕ⦄ (i : Fin (n + 2)), 0 < i → HasLiftingProperty Λ[n + 1, i].ι p) :
    markedAnodyneExtensions.rlp (sharp.map p) := by
  rw [rlp_markedAnodyneExtensions]
  intro _ _ i hi
  rw [← forgetSharpAdj.hasLiftingProperty_iff]
  induction hi with
  | innerHorn i h0 _ => exact hp i h0
  | lastEdgeHorn n =>
    rw [forget_map, lastEdgeHornι_hom]
    exact hp (Fin.last (n + 1)) Fin.last_pos
  | spine =>
    have : IsIso (forget.map spineMarkedToSharp.{u}) := by
      rw [forget_map, spineMarkedToSharp_hom]
      exact IsIso.id _
    infer_instance
  | kanComplex K =>
    have : IsIso (forget.map (flatToSharp.app K)) := by
      rw [forget_map, flatToSharp_app_hom]
      exact IsIso.id _
    infer_instance

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- The functor `(-)♯` sends Kan fibrations to morphisms with the right lifting property with
respect to marked anodyne extensions. -/
lemma rlp_markedAnodyneExtensions_sharp_map_of_fibration {A B : SSet.{u}} (p : A ⟶ B)
    [Fibration p] : markedAnodyneExtensions.rlp (sharp.map p) :=
  rlp_markedAnodyneExtensions_sharp_map p fun n i _ ↦
    (SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance _ (horn_ι_mem_J (n + 1) i)

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- For a Kan complex `K`, the marked simplicial set `K♯` is fibrant: its morphism to the terminal
object has the right lifting property with respect to marked anodyne extensions. -/
lemma rlp_markedAnodyneExtensions_toUnit_sharp_obj (K : SSet.{u}) [K.KanComplex] :
    markedAnodyneExtensions.rlp (toUnit (sharp.obj K)) := by
  have : Fibration (toUnit K) := (isFibrant_iff_of_isTerminal _ isTerminalTensorUnit).1 ‹_›
  have : IsIso (toUnit (sharp.obj (𝟙_ SSet.{u}))) :=
    isIso_of_isTerminal (isTerminalSharpObj isTerminalTensorUnit) isTerminalTensorUnit _
  rw [← toUnit_unique (sharp.map (toUnit K) ≫ toUnit _) (toUnit (sharp.obj K))]
  exact comp_mem _ _ _ (rlp_markedAnodyneExtensions_sharp_map_of_fibration _) (of_isIso _ _)

end lifting

/-- A composite of two marked edges is marked if its image is marked and the
map lifts against marked anodyne extensions. -/
lemma mem_marked_of_compStruct_of_map {X Y : MarkedSSet.{u}} {p : X ⟶ Y}
    (hp : markedAnodyneExtensions.rlp p) {x₀ x₁ x₂ : X.toSSet _⦋0⦌}
    {e₀₁ : SSet.Edge x₀ x₁} {e₁₂ : SSet.Edge x₁ x₂} {e₀₂ : SSet.Edge x₀ x₂}
    (h : e₀₁.CompStruct e₁₂ e₀₂) (h₀₁ : e₀₁.edge ∈ X.marked) (h₁₂ : e₁₂.edge ∈ X.marked)
    (hm : p.hom.app _ e₀₂.edge ∈ Y.marked) : e₀₂.edge ∈ X.marked := by
  have H := (hasLiftingProperty_spineMarkedToSharp_iff p).1
    (hp _ (markedAnodyneGenerators_le _ .spine)) h.simplex
  rw [h.d₂, h.d₀, h.d₁] at H
  exact H h₀₁ h₁₂ hm

section fibrant

variable {X : MarkedSSet.{u}}

/-- A morphism with the right lifting property with respect to marked anodyne extensions is an
inner fibration on underlying simplicial sets. -/
lemma innerFibration_hom_of_rlp_markedAnodyneExtensions {Y : MarkedSSet.{u}} {p : X ⟶ Y}
    (hp : markedAnodyneExtensions.rlp p) : SSet.InnerFibration p.hom := by
  constructor
  rintro _ _ _ ⟨i, h0, hn⟩
  exact (flatForgetAdj.hasLiftingProperty_iff _ p).1
    (hp _ (markedAnodyneGenerators_le _ (.innerHorn i h0 hn)))

/-- The underlying simplicial set of a fibrant marked simplicial set is a quasicategory. -/
lemma quasicategory_of_rlp_markedAnodyneExtensions
    (hX : markedAnodyneExtensions.rlp (toUnit X)) : SSet.Quasicategory X.toSSet := by
  have := innerFibration_hom_of_rlp_markedAnodyneExtensions hX
  exact (SSet.quasicategory_iff_of_isTerminal (toUnit X).hom
    (isTerminalTensorUnit.isTerminalObj forget)).2 this

/-- In a fibrant marked simplicial set, every morphism from a Kan complex sends all edges to marked
edges. -/
lemma map_mem_marked_of_kanComplex (hX : markedAnodyneExtensions.rlp (toUnit X))
    {K : SSet.{u}} [K.KanComplex] (g : K ⟶ X.toSSet) (e : K _⦋1⦌) : g.app _ e ∈ X.marked := by
  have h := (hasLiftingProperty_iff_of_hom_eq_id (flatToSharp.app K) (flatToSharp_app_hom K)
    (toUnit X)).1 (hX _ (markedAnodyneGenerators_le _ (.kanComplex K))) (fromFlat g)
    (fun _ ↦ mem_tensorUnit_marked _) e
  rwa [fromFlat_hom] at h

/-- In a fibrant marked simplicial set, the composite of two marked edges is marked: in a
`2`-simplex whose edges from `0` to `1` and from `1` to `2` are marked, the edge from `0` to `2` is
marked. -/
lemma mem_marked_of_compStruct (hX : markedAnodyneExtensions.rlp (toUnit X))
    {x₀ x₁ x₂ : X.toSSet _⦋0⦌} {e₀₁ : SSet.Edge x₀ x₁} {e₁₂ : SSet.Edge x₁ x₂}
    {e₀₂ : SSet.Edge x₀ x₂} (h : e₀₁.CompStruct e₁₂ e₀₂) (h₀₁ : e₀₁.edge ∈ X.marked)
    (h₁₂ : e₁₂.edge ∈ X.marked) : e₀₂.edge ∈ X.marked := by
  exact mem_marked_of_compStruct_of_map hX h h₀₁ h₁₂ (mem_tensorUnit_marked _)

end fibrant

end MarkedSSet

end TauCeti
