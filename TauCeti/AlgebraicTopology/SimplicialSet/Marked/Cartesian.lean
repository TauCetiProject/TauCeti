/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.Anodyne
public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Basic
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness

/-!
# Cartesian edges and marked anodyne lifting

A map `p : X ⟶ Y` of marked simplicial sets lifting against the marked anodyne extensions
is an inner fibration on underlying simplicial sets. We identify the marked edges of
`X` as exactly the Cartesian edges over marked edges of `Y`. When the base is sharply
marked, the underlying map is therefore a Cartesian fibration. Over a point we also
prove the converse, giving the characterization of fibrant marked simplicial sets as
quasicategories marked at the equivalences.

## Main results

* `hasLiftingProperty_lastEdgeHornι_succ_iff`, `hasLiftingProperty_lastEdgeHornι_zero_iff`
  and `hasLiftingProperty_spineMarkedToSharp_iff` interpret three lifting conditions as
  Cartesianity of marked edges, existence of marked lifts, and closure under composition
  over marked edges.
* `cartesianFibration_hom_of_rlp_markedAnodyneExtensions` gives the underlying Cartesian
  fibration over a sharp base.
* `mem_marked_iff_isCartesian_and_map` characterizes the markings over an arbitrary base,
  and `mem_marked_iff_isCartesian` specializes this to a sharp base.
* `rlp_markedAnodyneExtensions_toUnit_iff` characterizes the fibrant objects over a point.

## Proof of the marking criterion

The higher last-edge generators give Cartesianity by the horn criterion. To go back,
compare a Cartesian edge over a marked edge with the marked lift supplied by the
one-dimensional generator. Uniqueness of coCartesian lifts in the opposite produces
a triangle, with the remaining edge an equivalence in the fiber. Its marking follows
from the Kan complex generator applied to the core of that fiber. The marked spine
generator then gives the desired marking of the long edge.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 3.1.1.6 and 3.1.4.1.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

universe u

namespace TauCeti.MarkedSSet

variable {X Y : MarkedSSet.{u}} {p : X ⟶ Y}

/-- Lifting against all last-edge horns of dimension at least two says precisely that
all marked edges are Cartesian. This requires neither inner fibrancy nor a sharp target. -/
theorem hasLiftingProperty_lastEdgeHornι_succ_iff (p : X ⟶ Y) :
    (∀ n, HasLiftingProperty (lastEdgeHornι (n + 1)) p) ↔
      ∀ ⦃x y : X.toSSet _⦋0⦌⦄ (e : SSet.Edge x y), e.edge ∈ X.marked → e.IsCartesian p.hom := by
  constructor
  · intro H x y e he
    apply SSet.Edge.isCartesian_of_hornFilling_last
    intro n σ₀ τ hσ₀ hτ
    let l := SSet.horn.edge.{u} (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc
      (Fin.last (n + 2)) (Fin.le_last _) (by simp)
    let a : lastEdgeHorn (n + 1) ⟶ X := ofEdgesHom σ₀ (by
      intro z hz
      obtain rfl : z = l := Subtype.ext hz
      exact hσ₀.symm ▸ he)
    let b : lastEdgeSimplex (n + 1) ⟶ Y := ofEdgesHom τ (by
      rintro _ rfl
      have h := congr(($hτ).app _ l)
      rw [NatTrans.comp_app_apply, hσ₀] at h
      exact h ▸ map_mem_marked p he)
    have := H n
    have sq : CommSq a (lastEdgeHornι (n + 1)) p b := ⟨hom_ext (by simpa [a, b])⟩
    exact ⟨sq.lift.hom, by
      simpa only [a, hom_comp, lastEdgeHornι_hom, ofEdgesHom_hom] using
        congrArg Hom.hom sq.fac_left,
      by simpa only [b, hom_comp, ofEdgesHom_hom] using congrArg Hom.hom sq.fac_right⟩
  · intro H n
    refine ⟨fun {a b} sq ↦ ?_⟩
    let l := SSet.horn.edge.{u} (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc
      (Fin.last (n + 2)) (Fin.le_last _) (by simp)
    have hl := map_mem_marked a (e := l) (Or.inr rfl)
    obtain ⟨σ, hσ, hτ⟩ := (H (SSet.Edge.mk' (a.hom.app _ l)) hl).exists_lift_horn_last
      a.hom rfl b.hom (by simpa using congrArg Hom.hom sq.w)
    let f : lastEdgeSimplex (n + 1) ⟶ X := ofEdgesHom σ (by
      rintro _ rfl
      rw [← hσ] at hl
      exact hl)
    exact ⟨⟨{ l := f
              fac_left := hom_ext (by simpa [f])
              fac_right := hom_ext (by simpa [f]) }⟩⟩

/-- Marked anodyne lifting forces marked edges to be Cartesian. -/
theorem isCartesian_of_mem_marked (hp : markedAnodyneExtensions.rlp p)
    {x y : X.toSSet _⦋0⦌} (e : SSet.Edge x y) (he : e.edge ∈ X.marked) : e.IsCartesian p.hom :=
  (hasLiftingProperty_lastEdgeHornι_succ_iff p).1
    (fun n ↦ hp _ (markedAnodyneGenerators_le _ (.lastEdgeHorn (n + 1)))) e he

private lemma mem_marked_const {K : SSet.{u}} (y : X.toSSet _⦋0⦌) (z : K _⦋1⦌) :
    (SSet.const (X := K) y).app _ z ∈ X.marked := by
  rw [← SSet.yonedaEquiv.apply_symm_apply z, ← SSet.yonedaEquiv_comp, SSet.comp_const,
    ← SSet.σ_zero_eq_yonedaEquiv_const]
  exact X.σ_mem_marked y

private lemma lastEdgeSimplex_zero_iff (a : Δ[1] ⟶ X.toSSet) :
    (∀ z ∈ ({(SSet.stdSimplex.edge 1 (Fin.last 0).castSucc (Fin.last 1)
      (Fin.le_last _))} : Set (Δ[1] _⦋1⦌)), a.app _ z ∈ X.marked) ↔
      SSet.yonedaEquiv a ∈ X.marked := by
  rw [Set.forall_mem_singleton]
  let z := SSet.stdSimplex.edge.{u} 1 (Fin.last 0).castSucc (Fin.last 1) (Fin.le_last _)
  have hz : SSet.stdSimplex.objEquiv z = 𝟙 ⦋1⦌ := by ext i; fin_cases i <;> rfl
  change a.app _ z ∈ X.marked ↔ _
  rw [← SSet.yonedaEquiv.symm_apply_apply a, SSet.yonedaEquiv_symm_app, hz, op_id,
    CategoryTheory.Functor.map_id, Equiv.apply_symm_apply]
  rfl

/-- Lifting against the one-dimensional last-edge horn means every marked edge of the
base has a marked lift with prescribed target. -/
theorem hasLiftingProperty_lastEdgeHornι_zero_iff (p : X ⟶ Y) :
    HasLiftingProperty (lastEdgeHornι 0) p ↔
      ∀ ⦃y : X.toSSet _⦋0⦌⦄ ⦃s : Y.toSSet _⦋0⦌⦄ (e : SSet.Edge s (p.hom.app _ y)),
        e.edge ∈ Y.marked → ∃ (x : X.toSSet _⦋0⦌) (f : SSet.Edge x y),
          f.edge ∈ X.marked ∧ (f.map p.hom).edge = e.edge := by
  constructor
  · intro hp y s e he
    let a : lastEdgeHorn 0 ⟶ X := ofEdgesHom (SSet.const y) (fun z _ ↦ mem_marked_const _ z)
    let b : lastEdgeSimplex 0 ⟶ Y := ofEdgesHom (SSet.yonedaEquiv.symm e.edge)
      ((lastEdgeSimplex_zero_iff _).2 (by simpa))
    have sq : CommSq a (lastEdgeHornι 0) p b := by
      refine ⟨hom_ext ?_⟩
      simp only [hom_comp, a, b, lastEdgeHornι_hom, ofEdgesHom_hom]
      change SSet.const y ≫ p.hom = Λ[1, 1].ι ≫ SSet.yonedaEquiv.symm e.edge
      rw [SSet.horn_one_ι_eq_const, SSet.const_comp, SSet.const_comp,
        SSet.Edge.yonedaEquiv_symm_edge_app_one]
    have h₀ : Λ[1, 1].ι ≫ sq.lift.hom = SSet.const y := by
      simpa only [a, hom_comp, lastEdgeHornι_hom, ofEdgesHom_hom] using!
        congrArg Hom.hom sq.fac_left
    have h₁ : sq.lift.hom ≫ p.hom = SSet.yonedaEquiv.symm e.edge := by
      simpa only [b, hom_comp, ofEdgesHom_hom] using congrArg Hom.hom sq.fac_right
    refine ⟨_, .mk (SSet.yonedaEquiv sq.lift.hom) rfl ?_, ?_, ?_⟩
    · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.horn.ι_ι_assoc (n := 0) 1 0 (by decide),
        h₀, SSet.comp_const, SSet.yonedaEquiv_const]
    · exact (lastEdgeSimplex_zero_iff _).1 fun _ hz ↦ map_mem_marked sq.lift (Or.inr hz)
    · exact (SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv h₁).trans (Equiv.apply_symm_apply _ _))
  · intro H
    refine ⟨fun {a b} sq ↦ ?_⟩
    let y := SSet.yonedaEquiv (SSet.horn.ι 1 0 (by decide) ≫ a.hom)
    have hw : a.hom ≫ p.hom = Λ[1, 1].ι ≫ b.hom := by simpa using! congrArg Hom.hom sq.w
    have hy : Y.toSSet.δ 0 (SSet.yonedaEquiv b.hom) = p.hom.app _ y := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.horn.ι_ι_assoc (n := 0) 1 0 (by decide),
        ← hw, ← Category.assoc, SSet.yonedaEquiv_comp]
    obtain ⟨x, f, hf, he⟩ := H (.mk _ rfl hy)
      ((lastEdgeSimplex_zero_iff _).1 fun _ hz ↦ map_mem_marked b (Or.inr hz))
    let l : lastEdgeSimplex 0 ⟶ X := ofEdgesHom (SSet.yonedaEquiv.symm f.edge)
      ((lastEdgeSimplex_zero_iff _).2 (by simpa))
    refine ⟨⟨{ l := l, fac_left := hom_ext ?_, fac_right := hom_ext ?_ }⟩⟩
    · simp only [hom_comp, lastEdgeHornι_hom, l, ofEdgesHom_hom]
      have := SSet.horn.isIso_ι_one (1 : Fin 2) 0 (by decide)
      change Λ[1, 1].ι ≫ SSet.yonedaEquiv.symm f.edge = a.hom
      rw [← cancel_epi (SSet.horn.ι 1 0 (by decide)), SSet.horn.ι_ι_assoc,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq]
      exact SSet.yonedaEquiv.symm_apply_apply _
    · change p.hom.app _ f.edge = SSet.yonedaEquiv b.hom at he
      simp only [hom_comp, l, ofEdgesHom_hom, SSet.yonedaEquiv_symm_comp, he,
        Equiv.symm_apply_apply]

private lemma mem_marked_of_faces (a : Δ[2] ⟶ X.toSSet)
    (h : ∀ i, X.toSSet.δ i (SSet.yonedaEquiv a) ∈ X.marked)
    (z : Δ[2] _⦋1⦌) : a.app _ z ∈ X.marked := by
  rw [← SSet.yonedaEquiv.symm_apply_apply a, SSet.yonedaEquiv_symm_app]
  obtain h₀ | h₁ | h₂ | ⟨k, hk⟩ :=
    SimplexCategory.eq_of_one_to_two' (SSet.stdSimplex.objEquiv z)
  · rw [h₀]; exact h 0
  · rw [h₁]; exact h 1
  · rw [h₂]; exact h 2
  · have hconst : ⦋1⦌.const ⦋2⦌ k = SimplexCategory.σ 0 ≫ ⦋0⦌.const ⦋2⦌ k := by
      ext i
      rfl
    rw [hk, hconst, op_comp, Functor.map_comp]
    exact X.σ_mem_marked _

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

/-- The underlying map of a marked fibration over a sharply marked simplicial set is a
Cartesian fibration, even if the base is not a quasicategory. -/
theorem cartesianFibration_hom_of_rlp_markedAnodyneExtensions {S : SSet.{u}}
    {p : X ⟶ sharp.obj S} (hp : markedAnodyneExtensions.rlp p) :
    SSet.CartesianFibration p.hom where
  toInnerFibration := innerFibration_hom_of_rlp_markedAnodyneExtensions hp
  exists_isCartesian_lift {y s} e := by
    obtain ⟨x, f, hf, he⟩ := (hasLiftingProperty_lastEdgeHornι_zero_iff p).1
      (hp _ (markedAnodyneGenerators_le _ (.lastEdgeHorn 0))) e (mem_sharp_marked _)
    exact ⟨x, f, isCartesian_of_mem_marked hp f hf, he⟩

open SSet

private lemma mem_marked_of_isEquivalence_op_fiber (hp : markedAnodyneExtensions.rlp p)
    {s : Y.toSSet.op _⦋0⦌} {x x' : (fiber (opFunctor.map p.hom) s : SSet) _⦋0⦌}
    {g : Edge x x'} (hg : g.IsEquivalence) : X.toSSet.opObjEquiv g.edge.val ∈ X.marked := by
  have := innerFibration_hom_of_rlp_markedAnodyneExtensions hp
  let F := fiber (opFunctor.map p.hom) s
  let K := (F.toSSet.core : SSet)
  let a := opFunctor.map (F.toSSet.core.ι ≫ F.ι) ≫ opFunctorCompOpFunctorIso.hom.app X.toSSet
  have ha (z : K.op _⦋1⦌) : p.hom.app _ (a.app _ z) ∈ Y.marked := by
    let w : F.toSSet _⦋1⦌ := F.toSSet.core.ι.app _ (K.opObjEquiv z)
    have h := congr(($(fiber.ι_comp (opFunctor.map p.hom) s)).app _ w)
    have hσ : (SSet.const (X := F.toSSet) s).app _ w = Y.toSSet.op.σ 0 s := by
      rw [← yonedaEquiv.apply_symm_apply w, ← yonedaEquiv_comp, comp_const,
        σ_zero_eq_yonedaEquiv_const]
    rw [hσ] at h
    have h' := congrArg Y.toSSet.opObjEquiv h
    rw [← show Y.toSSet.σ 0 (Y.toSSet.opObjEquiv s) =
      Y.toSSet.opObjEquiv (Y.toSSet.op.σ 0 s) from σ_opObjEquiv _ 0 s] at h'
    exact h'.symm ▸ Y.σ_mem_marked _
  have key := (hasLiftingProperty_iff_of_hom_eq_id (flatToSharp.app K.op)
    (flatToSharp_app_hom _) p).1 (hp _ (markedAnodyneGenerators_le _ (.kanComplex K.op)))
    (fromFlat a)
  have h := key (by rw [fromFlat_hom]; exact ha)
    (K.opObjEquiv.symm ⟨g.edge, (Edge.edge_mem_core_iff g).2 hg⟩)
  rw [fromFlat_hom] at h
  exact h

/-- A map lifting against the marked anodyne extensions marks exactly the Cartesian
edges whose image in the base is marked. In the converse direction, compare a given
Cartesian edge with a marked lift using the core of the fiber over its source. -/
theorem mem_marked_iff_isCartesian_and_map (hp : markedAnodyneExtensions.rlp p)
    {x y : X.toSSet _⦋0⦌} (e : Edge x y) :
    e.edge ∈ X.marked ↔ e.IsCartesian p.hom ∧ p.hom.app _ e.edge ∈ Y.marked := by
  refine ⟨fun h ↦ ⟨isCartesian_of_mem_marked hp e h, map_mem_marked p h⟩, ?_⟩
  rintro ⟨he, hm⟩
  obtain ⟨x', f, hf, heq⟩ := (hasLiftingProperty_lastEdgeHornι_zero_iff p).1
    (hp _ (markedAnodyneGenerators_le _ (.lastEdgeHorn 0))) (e.map p.hom) hm
  let q := opFunctor.map p.hom
  have sq : IsPullback (opFunctorCompOpFunctorIso.hom.app X.toSSet)
      (opFunctor.map q) p.hom (opFunctorCompOpFunctorIso.hom.app Y.toSSet) :=
    IsPullback.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.hom.naturality p.hom).symm⟩
  have hrev {z : X.toSSet _⦋0⦌} (u : Edge z y) (hu : u.IsCartesian p.hom) :
      (Edge.opEquiv u).IsCoCartesian q := by
    rw [Edge.isCoCartesian_iff_isCartesian_opEquiv]
    exact .of_isPullback sq (hu.of_edge_eq (by
      rw [Edge.map_edge, Edge.opEquiv_edge, Edge.opEquiv_edge]; rfl))
  have heq' : q.app _ (Edge.opEquiv e).edge = q.app _ (Edge.opEquiv f).edge := by
    rw [Edge.opEquiv_edge, Edge.opEquiv_edge]
    exact congrArg Y.toSSet.opObjEquiv.symm heq.symm
  have hx : q.app _ (X.toSSet.opObjEquiv.symm x) = q.app _ (X.toSSet.opObjEquiv.symm x') := by
    simpa [← δ_naturality_apply] using congrArg (Y.toSSet.op.δ 0) heq'
  let y₀ := X.toSSet.opObjEquiv.symm x'
  let y₁ := X.toSSet.opObjEquiv.symm x
  let F := fiber q (q.app _ y₀)
  have hy₀ : y₀ ∈ F.obj _ := by simp [F]
  have hy₁ : y₁ ∈ F.obj _ := by simpa [F] using hx
  have h₁ := hrev f (isCartesian_of_mem_marked hp f hf)
  obtain ⟨g, hg, c, _⟩ := h₁.exists_isEquivalence (y := ⟨y₀, hy₀⟩)
    (y' := ⟨y₁, hy₁⟩) (hrev e he) heq'
  let u : Edge y₀ y₁ := g.map F.ι
  let g' : Edge x x' := Edge.opEquiv.symm u
  have hc : (Edge.opEquiv f).CompStruct (Edge.opEquiv g') (Edge.opEquiv e) := by
    rw [show Edge.opEquiv g' = u from (@Edge.opEquiv _ x x').apply_symm_apply u]
    exact c
  let σ : g'.CompStruct f e := Edge.CompStruct.opEquiv.symm hc
  have H := (hasLiftingProperty_spineMarkedToSharp_iff p).1
    (hp _ (markedAnodyneGenerators_le _ .spine)) σ.simplex
  rw [σ.d₂, σ.d₀, σ.d₁] at H
  exact H (by rw [show g'.edge = X.toSSet.opObjEquiv g.edge.val from
    Edge.opEquiv_symm_edge _]; exact mem_marked_of_isEquivalence_op_fiber hp hg) hf hm

/-- Over a sharply marked base, marked anodyne lifting marks precisely the Cartesian edges. -/
theorem mem_marked_iff_isCartesian {S : SSet.{u}} {p : X ⟶ sharp.obj S}
    (hp : markedAnodyneExtensions.rlp p) {x y : X.toSSet _⦋0⦌} (e : Edge x y) :
    e.edge ∈ X.marked ↔ e.IsCartesian p.hom := by
  rw [mem_marked_iff_isCartesian_and_map hp]
  exact and_iff_left (mem_sharp_marked _)

open CartesianMonoidalCategory

/-- Fibrant marked simplicial sets are exactly quasicategories marked at the equivalences
(HTT Proposition 3.1.4.1 over a point). -/
theorem rlp_markedAnodyneExtensions_toUnit_iff (X : MarkedSSet.{u}) :
    markedAnodyneExtensions.rlp (toUnit X) ↔ Quasicategory X.toSSet ∧
      ∀ ⦃x y : X.toSSet _⦋0⦌⦄ (e : Edge x y), e.edge ∈ X.marked ↔ e.IsEquivalence := by
  have ht := isTerminalTensorUnit.isTerminalObj forget
  constructor
  · intro h
    have := quasicategory_of_rlp_markedAnodyneExtensions h
    refine ⟨this, fun x y e ↦ ?_⟩
    rw [mem_marked_iff_isCartesian_and_map h, Edge.isEquivalence_iff_isCartesian e
      (toUnit X).hom ht]
    exact and_iff_left (mem_tensorUnit_marked _)
  · rintro ⟨hX, h⟩
    rw [rlp_markedAnodyneExtensions]
    intro _ _ i hi
    induction hi with
    | innerHorn i h₀ hn =>
      have := (quasicategory_iff_of_isTerminal (toUnit X).hom ht).1 hX
      exact (flatForgetAdj.hasLiftingProperty_iff _ _).2
        (InnerFibration.mem (q := (toUnit X).hom) _ ⟨i, h₀, hn⟩)
    | lastEdgeHorn n =>
      cases n with
      | zero =>
        rw [hasLiftingProperty_lastEdgeHornι_zero_iff]
        intro y s e _
        refine ⟨y, Edge.id y, X.σ_mem_marked y, yonedaEquiv.symm.injective ?_⟩
        exact ht.hom_ext _ _
      | succ n =>
        exact (hasLiftingProperty_lastEdgeHornι_succ_iff _).2
          (fun x y e he ↦ (Edge.isEquivalence_iff_isCartesian e _ ht).1 ((h e).1 he)) n
    | spine =>
      rw [hasLiftingProperty_spineMarkedToSharp_iff]
      intro σ
      obtain ⟨_, _, _, f, g, e, c, rfl⟩ := Edge.CompStruct.exists_of_simplex σ
      rw [c.d₂, c.d₀, c.d₁, h f, h g, h e]
      exact fun hf hg _ ↦ c.isEquivalence₀₂ hf hg
    | kanComplex K =>
      apply (hasLiftingProperty_iff_of_hom_eq_id _ (flatToSharp_app_hom K) _).2
      intro a _ e
      exact (h ((Edge.mk' e).map a.hom)).2 ((Edge.isEquivalence_of_kanComplex (X := K) _).map _)

end TauCeti.MarkedSSet
