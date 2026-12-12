/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Parametrized
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice

/-!
# Representable right fibrations

A right fibration over a quasicategory is connected to a slice projection by a span
of trivial fibrations over the base exactly when its total space has a terminal
vertex. A terminal vertex supplies a canonical span via its slice. In the converse
direction, trivial fibrations preserve and reflect terminal vertices, and the
identity edge is terminal in a slice. Splitting one leg gives a single map
over the base inducing a weak homotopy equivalence on each fibre.

The dual criterion for left fibrations uses initial vertices and coslices.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  Simplicial Opposite

universe u

namespace SSet

variable {E S : SSet.{u}}

/-- A contraction from a vertex to the identity that fixes the vertex exhibits
it as initial in a quasicategory. -/
theorem isInitialVertex_of_contraction [S.Quasicategory] (s : S _⦋0⦌)
    (H : S ⊗ Δ[1] ⟶ S) (h₀ : ι₀ ≫ H = const s) (h₁ : ι₁ ≫ H = 𝟙 _)
    (hs : lift (const s) (𝟙 Δ[1]) ≫ H = const s) :
    S.IsInitialVertex s := by
  rw [isInitialVertex_iff]
  intro n a ha
  have he : a.app _ (boundary.edgeZero n) = yonedaEquiv (const s) := by
    have hz : boundary.edgeZero.{u} n = yonedaEquiv (const (boundary.vertex n 0)) := by
      apply Subtype.ext
      rw [boundary.edgeZero_val]
      change _ = ∂Δ[n + 1].ι.app _ (yonedaEquiv (const (boundary.vertex n 0)))
      rw [← yonedaEquiv_comp, const_comp]
      change _ = yonedaEquiv (const (boundary.vertex n 0).val)
      rw [boundary.vertex_val]
      rfl
    rw [hz, ← yonedaEquiv_comp, const_comp, ha]
  obtain ⟨L, _, hL⟩ := Quasicategory.exists_ext_cylinder_boundary
    (const (X := Δ[n + 1]) s) (a ▷ Δ[1] ≫ H)
    (by rw [ι₀_comp_assoc, h₀, comp_const, comp_const]) (by
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id s)
      change _ = H.app _ (a.app _ (boundary.edgeZero n), stdSimplex.edge 1 0 1 (Fin.zero_le _))
      rw [he]
      rw [Edge.id_edge, σ_zero_eq_yonedaEquiv_const]
      have h := (congrArg yonedaEquiv hs).symm
      rw [yonedaEquiv_comp] at h
      refine h.trans (congrArg (H.app _) ?_)
      exact Prod.ext rfl (stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl))
  exact ⟨ι₁ ≫ L, by rw [← ι₁_comp_assoc, hL, ι₁_comp_assoc, h₁, Category.comp_id]⟩

/-- Dually, a contraction to a vertex that fixes the vertex exhibits it as terminal. -/
theorem isTerminalVertex_of_contraction [S.Quasicategory] (s : S _⦋0⦌)
    (H : S ⊗ Δ[1] ⟶ S) (h₀ : ι₀ ≫ H = 𝟙 _) (h₁ : ι₁ ≫ H = const s)
    (hs : lift (const s) (𝟙 Δ[1]) ≫ H = const s) :
    S.IsTerminalVertex s := by
  rw [← isInitialVertex_op_iff]
  let r : S.op ⊗ Δ[1] ⟶ opFunctor.obj (S ⊗ Δ[1]) :=
    S.op ◁ (stdSimplex.opIso ⦋1⦌).inv ≫ (Functor.Monoidal.μIso opFunctor _ _).hom
  refine isInitialVertex_of_contraction _ (r ≫ opFunctor.map H) ?_ ?_ ?_
  · have h : ι₀ ≫ r = opFunctor.map ι₁ := by
      ext n x
      exact Prod.ext rfl (stdSimplex.ext _ _ fun _ ↦ rfl)
    rw [← Category.assoc, h, ← Functor.map_comp, h₁]
    rfl
  · have h : ι₁ ≫ r = opFunctor.map ι₀ := by
      ext n x
      exact Prod.ext rfl (stdSimplex.ext _ _ fun _ ↦ rfl)
    rw [← Category.assoc, h, ← Functor.map_comp, h₀, opFunctor.map_id]
  · have h : lift (const (S.opObjEquiv.symm s)) (𝟙 Δ[1]) ≫ r =
        (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (lift (const s) (𝟙 Δ[1])) := by
      ext n x
      rfl
    rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp, hs]
    rfl

/-- The identity of a vertex is terminal in its slice. -/
theorem isTerminalVertex_sliceModelVertex [S.Quasicategory] (s : S _⦋0⦌) :
    (sliceModel S s : SSet).IsTerminalVertex (sliceModelVertex s) := by
  have := quasicategory_of_innerFibration (sliceModelπ S s)
  exact isTerminalVertex_of_contraction _ (sliceModelContraction s)
    (ι₀_sliceModelContraction s) (ι₁_sliceModelContraction s)
    (lift_const_sliceModelVertex_sliceModelContraction s _)

/-- The identity of a vertex is initial in its coslice. -/
theorem isInitialVertex_cosliceModelVertex [S.Quasicategory] (s : S _⦋0⦌) :
    (cosliceModel S s : SSet).IsInitialVertex (cosliceModelVertex s) := by
  have := quasicategory_of_innerFibration (cosliceModelπ S s)
  exact isInitialVertex_of_contraction _ (cosliceModelContraction s)
    (ι₀_cosliceModelContraction s) (ι₁_cosliceModelContraction s)
    (lift_const_cosliceModelVertex_cosliceModelContraction s _)

/-- Trivial fibrations preserve and reflect terminal vertices. -/
theorem isTerminalVertex_app_iff_of_rlp_monomorphisms {p : E ⟶ S}
    (hp : (monomorphisms SSet.{u}).rlp p) (e : E _⦋0⦌) :
    S.IsTerminalVertex (p.app _ e) ↔ E.IsTerminalVertex e := by
  rw [← isInitialVertex_op_iff, ← isInitialVertex_op_iff e]
  exact isInitialVertex_app_iff_of_rlp_monomorphisms
    ((rlp_monomorphisms_opFunctor_map_iff p).mpr hp) _

variable {F G : SSet.{u}} {p : E ⟶ S} {q : F ⟶ S} {r : G ⟶ S}

/-- A common replacement of two maps to `S` by trivial fibrations over `S`. -/
def HasTrivialFibrationSpan (p : E ⟶ S) (q : F ⟶ S) : Prop :=
  ∃ (T : SSet.{u}) (f : T ⟶ E) (g : T ⟶ F), f ≫ p = g ≫ q ∧
    (monomorphisms SSet.{u}).rlp f ∧ (monomorphisms SSet.{u}).rlp g

namespace HasTrivialFibrationSpan

@[refl]
lemma refl (p : E ⟶ S) : HasTrivialFibrationSpan p p :=
  ⟨E, 𝟙 _, 𝟙 _, rfl, MorphismProperty.id_mem _ _, MorphismProperty.id_mem _ _⟩

@[symm]
lemma symm (h : HasTrivialFibrationSpan p q) : HasTrivialFibrationSpan q p := by
  obtain ⟨T, f, g, w, hf, hg⟩ := h
  exact ⟨T, g, f, w.symm, hg, hf⟩

@[trans]
lemma trans (h : HasTrivialFibrationSpan p q) (h' : HasTrivialFibrationSpan q r) :
    HasTrivialFibrationSpan p r := by
  obtain ⟨T, f, g, w, hf, hg⟩ := h
  obtain ⟨U, i, j, w', hi, hj⟩ := h'
  refine ⟨pullback g i, pullback.fst g i ≫ f, pullback.snd g i ≫ j, ?_, ?_, ?_⟩
  · rw [Category.assoc, w, pullback.condition_assoc, w', Category.assoc]
  · exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
      ((monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback g i).flip hi) hf
  · exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
      ((monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback g i) hg) hj

/-- A terminal vertex transfers along the span without changing its image in the base. -/
lemma exists_isTerminalVertex (h : HasTrivialFibrationSpan p q) {e : E _⦋0⦌}
    (he : E.IsTerminalVertex e) :
    ∃ b : F _⦋0⦌, q.app _ b = p.app _ e ∧ F.IsTerminalVertex b := by
  obtain ⟨T, f, g, w, hf, hg⟩ := h
  obtain ⟨t, rfl⟩ := exists_app_eq_of_rlp hf e
  exact ⟨g.app _ t, congrArg (fun a ↦ a.app _ t) w.symm,
    (isTerminalVertex_app_iff_of_rlp_monomorphisms hg t).2
      ((isTerminalVertex_app_iff_of_rlp_monomorphisms hf t).1 he)⟩

/-- An initial vertex transfers along the span without changing its image in the base. -/
lemma exists_isInitialVertex (h : HasTrivialFibrationSpan p q) {e : E _⦋0⦌}
    (he : E.IsInitialVertex e) :
    ∃ b : F _⦋0⦌, q.app _ b = p.app _ e ∧ F.IsInitialVertex b := by
  obtain ⟨T, f, g, w, hf, hg⟩ := h
  obtain ⟨t, rfl⟩ := exists_app_eq_of_rlp hf e
  exact ⟨g.app _ t, congrArg (fun a ↦ a.app _ t) w.symm,
    (isInitialVertex_app_iff_of_rlp_monomorphisms hg t).2
      ((isInitialVertex_app_iff_of_rlp_monomorphisms hf t).1 he)⟩

/-- A common replacement induces an actual map over the base which is a weak
homotopy equivalence on each fibre. No fibrancy conditions are needed. -/
theorem exists_isWeakHomotopyEquivalence_fiber_map (h : HasTrivialFibrationSpan p q) :
    ∃ (k : E ⟶ F) (hk : k ≫ q = p), ∀ s : S _⦋0⦌, IsWeakHomotopyEquivalence (fiber.map k hk s) := by
  obtain ⟨T, f, g, w, hf, hg⟩ := h
  have := isSplitEpi_of_rlp_monomorphisms hf
  have hσ : section_ f ≫ g ≫ q = p := by rw [← w, IsSplitEpi.id_assoc]
  refine ⟨section_ f ≫ g, by rw [Category.assoc, hσ], fun s ↦ ?_⟩
  have : IsWeakHomotopyEquivalence (fiber.map f w s) :=
    isWeakHomotopyEquivalence_of_rlp_monomorphisms
      ((monomorphisms SSet.{u}).rlp.of_isPullback (fiber.isPullback_map f w s) hf)
  rw [fiber.map_comp _ hσ g (q := p) (q' := g ≫ q) rfl]
  refine (isWeakHomotopyEquivalence_section_comp_iff (s := fiber.map f w s) _ _ ?_).2 ?_
  · rw [← fiber.map_comp]
    simp
  · exact isWeakHomotopyEquivalence_of_rlp_monomorphisms
      ((monomorphisms SSet.{u}).rlp.of_isPullback
        (fiber.isPullback_map g (q := g ≫ q) rfl s) hg)

end HasTrivialFibrationSpan

/-- Over any base, a terminal vertex of the total space of a right fibration
gives a comparison with the slice at its image. Both maps from the slice of
the total space are trivial fibrations. -/
theorem IsTerminalVertex.hasTrivialFibrationSpan_sliceModelπ {e : E _⦋0⦌}
    (he : E.IsTerminalVertex e) (p : E ⟶ S) [RightFibration p] :
    HasTrivialFibrationSpan p (sliceModelπ S (p.app _ e)) := by
  have h : 𝟙 Δ[0] ≫ yonedaEquiv.symm e ≫ p = yonedaEquiv.symm (p.app _ e) := by
    apply yonedaEquiv.injective
    simp
  refine ⟨_, slice.π (yonedaEquiv.symm e), slice.map (𝟙 _) p h ≫
    (sliceModelIso (p.app _ e)).hom, ?_, (isTerminalVertex_iff_rlp_monomorphisms_π e).1 he, ?_⟩
  · rw [Category.assoc, sliceModelIso_hom_sliceModelπ, slice.map_π]
  · rw [cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp]
    exact slice.rlp_map_of_rightFibration p _ h

/-- A map represented by `s` over a quasicategory has a terminal vertex over `s`.
The map itself need not be a right fibration. -/
theorem HasTrivialFibrationSpan.exists_isTerminalVertex_of_sliceModelπ
    [S.Quasicategory] {s : S _⦋0⦌} (h : HasTrivialFibrationSpan p (sliceModelπ S s)) :
    ∃ e : E _⦋0⦌, p.app _ e = s ∧ E.IsTerminalVertex e := by
  obtain ⟨e, he, he'⟩ := h.symm.exists_isTerminalVertex (isTerminalVertex_sliceModelVertex s)
  refine ⟨e, he.trans ?_, he'⟩
  rw [← yonedaEquiv_const (sliceModelVertex s), ← yonedaEquiv_comp,
    const_sliceModelVertex_sliceModelπ, yonedaEquiv_const]

/-- Over any base, a initial vertex of the total space of a left fibration
gives a comparison with the coslice at its image. Both maps from the coslice of
the total space are trivial fibrations. -/
theorem IsInitialVertex.hasTrivialFibrationSpan_cosliceModelπ {e : E _⦋0⦌}
    (he : E.IsInitialVertex e) (p : E ⟶ S) [LeftFibration p] :
    HasTrivialFibrationSpan p (cosliceModelπ S (p.app _ e)) := by
  have h : 𝟙 Δ[0] ≫ yonedaEquiv.symm e ≫ p = yonedaEquiv.symm (p.app _ e) := by
    apply yonedaEquiv.injective
    simp
  refine ⟨_, coslice.π (yonedaEquiv.symm e), coslice.map (𝟙 _) p h ≫
    (cosliceModelIso (p.app _ e)).hom, ?_, (isInitialVertex_iff_rlp_monomorphisms_π e).1 he, ?_⟩
  · rw [Category.assoc, cosliceModelIso_hom_cosliceModelπ, coslice.map_π]
  · rw [cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp]
    exact coslice.rlp_map_of_leftFibration p _ h

/-- A map corepresented by `s` over a quasicategory has a initial vertex over `s`.
The map itself need not be a left fibration. -/
theorem HasTrivialFibrationSpan.exists_isInitialVertex_of_cosliceModelπ
    [S.Quasicategory] {s : S _⦋0⦌} (h : HasTrivialFibrationSpan p (cosliceModelπ S s)) :
    ∃ e : E _⦋0⦌, p.app _ e = s ∧ E.IsInitialVertex e := by
  obtain ⟨e, he, he'⟩ := h.symm.exists_isInitialVertex (isInitialVertex_cosliceModelVertex s)
  refine ⟨e, he.trans ?_, he'⟩
  rw [← yonedaEquiv_const (cosliceModelVertex s), ← yonedaEquiv_comp,
    const_cosliceModelVertex_cosliceModelπ, yonedaEquiv_const]

end SSet
