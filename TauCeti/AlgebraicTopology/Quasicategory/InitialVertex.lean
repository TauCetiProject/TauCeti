/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.TerminalVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Op
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Cylinder
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

/-!
# Initial vertices of simplicial sets

A vertex `x` of a simplicial set `X` is initial (`SSet.IsInitialVertex`) if it is a terminal vertex
of the opposite simplicial set `Xᵒᵖ` (`SSet.IsTerminalVertex`), which reverses the order of the
vertices of every simplex. This is the definition of an initial object of a quasicategory in
Higher Topos Theory, and colimits of diagrams in a quasicategory are the initial vertices of its
coslices.

Equivalently, every simplex boundary whose first vertex is `x` extends to a simplex
(`SSet.isInitialVertex_iff`). This criterion uses reversal of simplex boundaries. Equivalently, the
projection `X_{x/} ⟶ X` from the coslice under `x` is a trivial fibration
(`SSet.isInitialVertex_iff_rlp_monomorphisms_π`): it is the opposite of the projection from the
slice of `Xᵒᵖ` over `x`, which is a trivial fibration exactly when `x` is terminal in `Xᵒᵖ`.

Through the identification of the edges and `2`-simplices of `Xᵒᵖ` with those of `X`
(`SSet.Edge.opEquiv`, `SSet.Edge.CompStruct.opEquiv`), the properties of terminal vertices give
an edge from an initial vertex to every vertex (`SSet.IsInitialVertex.nonempty_edge`), a
`2`-simplex filling every triangle starting at an initial vertex
(`SSet.IsInitialVertex.nonempty_compStruct`), and inverses of the edges between initial vertices
(`SSet.IsInitialVertex.nonempty_invStruct`), so that initial vertices are unique up to
equivalence. Conversely, terminal vertices of `X` are the initial vertices of `Xᵒᵖ`
(`SSet.isInitialVertex_op_iff`). Since the nerve of `Cᵒᵖ` is the opposite of the nerve of `C`
(`CategoryTheory.nerve.opIso`), a vertex of the nerve of a category is initial exactly when it is
an initial object (`CategoryTheory.nerve.isInitialVertex_iff`), and the first vertex of `Δ[n]` is
initial (`SSet.stdSimplex.isInitialVertex_zero`). Every vertex of a terminal simplicial set, such
as `Δ[0]`, is initial (`SSet.isInitialVertex_of_isTerminal`). A simplicial set with an initial
vertex or a terminal vertex is weakly contractible (`SSet.IsInitialVertex.isWeaklyContractible`,
`SSet.IsTerminalVertex.isWeaklyContractible`). Trivial fibrations preserve and reflect initial
vertices and terminal vertices (`SSet.isInitialVertex_app_iff_of_rlp_monomorphisms`,
`SSet.isTerminalVertex_app_iff_of_rlp_monomorphisms`).

## References

* J. Lurie, *Higher Topos Theory*, §1.2.12 (initial and final objects).
-/

public section

universe v u

open CategoryTheory Limits Opposite Simplicial

namespace SSet

variable {X Y : SSet.{u}}

/-- A vertex `x` of a simplicial set `X` is *initial* if it is a terminal vertex
(`SSet.IsTerminalVertex`) of the opposite simplicial set `Xᵒᵖ`, which reverses the order of the
vertices of every simplex. -/
def IsInitialVertex (x : X _⦋0⦌) : Prop :=
  X.op.IsTerminalVertex (X.opObjEquiv.symm x)

lemma isInitialVertex_iff_isTerminalVertex_op (x : X _⦋0⦌) :
    X.IsInitialVertex x ↔ X.op.IsTerminalVertex (X.opObjEquiv.symm x) :=
  Iff.rfl

/-- The terminal vertices of a simplicial set `X` are the initial vertices of `Xᵒᵖ`. -/
lemma isInitialVertex_op_iff (x : X _⦋0⦌) :
    X.op.IsInitialVertex (X.opObjEquiv.symm x) ↔ X.IsTerminalVertex x :=
  isTerminalVertex_iff_of_iso (opFunctorCompOpFunctorIso.app X).symm x

/-- A vertex is initial exactly when every simplex boundary starting at that vertex extends
across the simplex. The condition uses the first vertex of the boundary. -/
lemma isInitialVertex_iff (x : X _⦋0⦌) :
    X.IsInitialVertex x ↔ ∀ ⦃n : ℕ⦄ (σ₀ : (∂Δ[n + 1] : SSet) ⟶ X),
      σ₀.app _ (boundary.vertex n 0) = x →
        ∃ σ : Δ[n + 1] ⟶ X, σ₀ = ∂Δ[n + 1].ι ≫ σ := by
  constructor
  · intro hx n σ₀ hσ₀
    rw [isInitialVertex_iff_isTerminalVertex_op, isTerminalVertex_iff] at hx
    let τ₀ := (boundary.opIso (n + 1)).inv ≫ opFunctor.map σ₀
    obtain ⟨τ, hτ⟩ := hx τ₀ (by
      rw [yonedaEquiv_comp, ← NatTrans.naturality_apply, boundary.map_const_yonedaEquiv_ι]
      simp only [τ₀, NatTrans.comp_app, ConcreteCategory.comp_apply]
      simp [opFunctor_map, hσ₀])
    exact (boundary.exists_extension_iff_op σ₀).2 ⟨τ, hτ⟩
  · intro hx
    rw [isInitialVertex_iff_isTerminalVertex_op, isTerminalVertex_iff]
    intro n σ₀ hσ₀
    let τ₀ := (boundary.opIso (n + 1)).inv ≫ opFunctor.map σ₀ ≫
      opFunctorCompOpFunctorIso.hom.app X
    have hlast : σ₀.app _ (boundary.vertex n (Fin.last (n + 1))) = opObjEquiv.symm x := by
      rw [yonedaEquiv_comp, ← NatTrans.naturality_apply, boundary.map_const_yonedaEquiv_ι]
        at hσ₀
      simpa using hσ₀
    obtain ⟨τ, hτ⟩ := hx τ₀ (by
      simp only [τ₀, NatTrans.comp_app, ConcreteCategory.comp_apply]
      simp [opFunctor_map, hlast])
    apply (boundary.exists_extension_iff_op σ₀).2
    refine ⟨τ ≫ opFunctorCompOpFunctorIso.inv.app X, ?_⟩
    rw [← Category.assoc, ← hτ]
    simp [τ₀]

namespace IsInitialVertex

variable {x : X _⦋0⦌}

/-- An initial vertex has an edge to every vertex. -/
lemma nonempty_edge (hx : X.IsInitialVertex x) (y : X _⦋0⦌) : Nonempty (X.Edge x y) :=
  (IsTerminalVertex.nonempty_edge hx (X.opObjEquiv.symm y)).map Edge.opEquiv.symm

/-- Every triangle whose first vertex is initial is filled by a `2`-simplex. In particular, any two
edges from an initial vertex to a vertex are homotopic. -/
lemma nonempty_compStruct (hx : X.IsInitialVertex x) {x₁ x₂ : X _⦋0⦌} (e₀₁ : X.Edge x x₁)
    (e₁₂ : X.Edge x₁ x₂) (e₀₂ : X.Edge x x₂) : Nonempty (Edge.CompStruct e₀₁ e₁₂ e₀₂) :=
  (IsTerminalVertex.nonempty_compStruct hx (Edge.opEquiv e₁₂) (Edge.opEquiv e₀₁)
    (Edge.opEquiv e₀₂)).map Edge.CompStruct.opEquiv.symm

/-- Every edge between initial vertices is invertible. Thus initial vertices are unique up to
equivalence. -/
lemma nonempty_invStruct (hx : X.IsInitialVertex x) {x' : X _⦋0⦌}
    (hx' : X.IsInitialVertex x') (e : X.Edge x x') : Nonempty e.InvStruct := by
  obtain ⟨e'⟩ := hx'.nonempty_edge x
  obtain ⟨h⟩ := hx.nonempty_compStruct e e' (.id x)
  obtain ⟨h'⟩ := hx'.nonempty_compStruct e' e (.id x')
  exact ⟨⟨e', h, h'⟩⟩

/-- Initial vertices are preserved by isomorphisms of simplicial sets. -/
lemma map_iso (hx : X.IsInitialVertex x) (e : X ≅ Y) : Y.IsInitialVertex (e.hom.app _ x) :=
  IsTerminalVertex.map_iso hx (opFunctor.mapIso e)

end IsInitialVertex

/-- Initial vertices correspond under isomorphisms of simplicial sets. -/
lemma isInitialVertex_iff_of_iso (e : X ≅ Y) (x : X _⦋0⦌) :
    Y.IsInitialVertex (e.hom.app _ x) ↔ X.IsInitialVertex x :=
  isTerminalVertex_iff_of_iso (opFunctor.mapIso e) _

open MorphismProperty in
/-- **A vertex `x` is initial exactly when the projection `X_{x/} ⟶ X` from the coslice under `x`
is a trivial fibration**: it has the right lifting property with respect to all monomorphisms.
Through `SSet.coslice.opSliceIso`, this projection is the opposite of the projection from the slice
of `Xᵒᵖ` over `x` (`SSet.coslice.opSliceIso_inv_comp_π`), so this is the criterion
`SSet.isTerminalVertex_iff_rlp_monomorphisms_π` for the terminal vertex `x` of `Xᵒᵖ`. -/
theorem isInitialVertex_iff_rlp_monomorphisms_π (x : X _⦋0⦌) :
    X.IsInitialVertex x ↔
      (monomorphisms SSet.{u}).rlp (coslice.π (yonedaEquiv.symm x)) := by
  -- Restricting along `Δ[0] ≅ Δ[0]ᵒᵖ` identifies the slice of `Xᵒᵖ` over the opposite of
  -- `yonedaEquiv.symm x` with the slice over the vertex `x` of `Xᵒᵖ`, compatibly with projections.
  have hq : (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (yonedaEquiv.symm x) ≫ 𝟙 X.op =
      yonedaEquiv.symm (X.opObjEquiv.symm x) := by
    rw [Category.comp_id, stdSimplex.opIso_inv_comp_opFunctor_map_yonedaEquiv_symm]
  have h := slice.map_π _ _ hq
  rw [Category.comp_id] at h
  rw [isInitialVertex_iff_isTerminalVertex_op, isTerminalVertex_iff_rlp_monomorphisms_π,
    ← cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp (slice.map _ _ hq), h,
    ← rlp_monomorphisms_opFunctor_map_iff,
    ← cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp _
      (opFunctorCompOpFunctorIso.hom.app X),
    ← coslice.opSliceIso_inv_comp_π, cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp]

open MorphismProperty in
/-- Trivial fibrations preserve and reflect initial vertices. -/
lemma isInitialVertex_app_iff_of_rlp_monomorphisms {q : X ⟶ Y}
    (hq : (monomorphisms SSet.{u}).rlp q) (x : X _⦋0⦌) :
    Y.IsInitialVertex (q.app _ x) ↔ X.IsInitialVertex x := by
  rw [isInitialVertex_iff, isInitialVertex_iff]
  refine ⟨fun h n σ₀ hσ₀ ↦ ?_, fun h n σ₀ hσ₀ ↦ ?_⟩
  · obtain ⟨σ, hσ⟩ := h (σ₀ ≫ q) (by simp [hσ₀])
    have := hq ∂Δ[n + 1].ι (monomorphisms.infer_property _)
    have sq : CommSq σ₀ ∂Δ[n + 1].ι q σ := ⟨hσ⟩
    exact ⟨sq.lift, sq.fac_left.symm⟩
  · -- Lift the boundary to `X`, with first vertex `x`.
    have hv : Mono (const (boundary.vertex n 0) : Δ[0] ⟶ (∂Δ[n + 1] : SSet.{u})) :=
      stdSimplex.isTerminalObj₀.mono_from _
    have := hq (const (boundary.vertex n 0) : Δ[0] ⟶ (∂Δ[n + 1] : SSet.{u}))
      (monomorphisms.infer_property _)
    have sq : CommSq (const x) (const (boundary.vertex n 0) : Δ[0] ⟶ _) q σ₀ :=
      ⟨by rw [const_comp, const_comp, hσ₀]⟩
    have hl := sq.fac_left
    rw [const_comp] at hl
    obtain ⟨σ, hσ⟩ := h sq.lift (by simpa only [yonedaEquiv_const] using congrArg yonedaEquiv hl)
    exact ⟨σ ≫ q, by rw [← reassoc_of% hσ, sq.fac_right]⟩

open MorphismProperty in
/-- Trivial fibrations preserve and reflect terminal vertices. -/
lemma isTerminalVertex_app_iff_of_rlp_monomorphisms {q : X ⟶ Y}
    (hq : (monomorphisms SSet.{u}).rlp q) (x : X _⦋0⦌) :
    Y.IsTerminalVertex (q.app _ x) ↔ X.IsTerminalVertex x := by
  rw [← isInitialVertex_op_iff, ← isInitialVertex_op_iff,
    ← isInitialVertex_app_iff_of_rlp_monomorphisms ((rlp_monomorphisms_opFunctor_map_iff q).2 hq)]
  simp [opFunctor_map]

/-- A simplicial set with an initial vertex is weakly contractible. -/
lemma IsInitialVertex.isWeaklyContractible {x : X _⦋0⦌} (hx : X.IsInitialVertex x) :
    IsWeaklyContractible X := by
  -- A section of the trivial fibration `X_{x/} ⟶ X` is a cone `Δ[0] ⋆ X ⟶ X` with cone point `x`
  -- which is the identity on `X`. Restricted to the cylinder, it is a contraction of `X`.
  have := isSplitEpi_of_rlp_monomorphisms ((isInitialVertex_iff_rlp_monomorphisms_π x).1 hx)
  let s := section_ (coslice.π (yonedaEquiv.symm x))
  let τ := coslice.homEquiv s
  have hs : join.inr _ _ ≫ τ.val = 𝟙 X :=
    (coslice.comp_π s).symm.trans (IsSplitEpi.id (coslice.π (yonedaEquiv.symm x)))
  refine .of_homotopy (x := x) (.mk' (join.cylinderToCone X ≫ τ.val) ?_ ?_)
  · rw [join.ι₀_cylinderToCone_assoc, τ.property, yonedaEquiv_symm_zero, comp_const]
  · rw [join.ι₁_cylinderToCone_assoc, hs]

/-- A simplicial set with a terminal vertex is weakly contractible. -/
lemma IsTerminalVertex.isWeaklyContractible {x : X _⦋0⦌} (hx : X.IsTerminalVertex x) :
    IsWeaklyContractible X :=
  (isWeaklyContractible_op_iff X).1 ((isInitialVertex_op_iff x).2 hx).isWeaklyContractible

/-- Every vertex of a terminal simplicial set, such as `Δ[0]`, is initial. -/
lemma isInitialVertex_of_isTerminal (hX : IsTerminal X) (x : X _⦋0⦌) : X.IsInitialVertex x :=
  (isInitialVertex_iff x).2 fun _ _ _ ↦ ⟨hX.from _, hX.hom_ext _ _⟩

end SSet

namespace CategoryTheory.nerve

open SSet

/-- A vertex of the nerve of a category is initial exactly when it is an initial object of the
category. -/
theorem isInitialVertex_iff {C : Type u} [Category.{v} C] (x : C) :
    (nerve C).IsInitialVertex (nerveEquiv.symm x) ↔ Nonempty (IsInitial x) := by
  -- The vertex `x` of `(nerve C)ᵒᵖ` is the vertex `op x` of `nerve Cᵒᵖ`.
  have h := isTerminalVertex_iff_of_iso (opIso C) (nerveEquiv.symm (op x))
  rw [opIso_hom_app_nerveEquiv_symm, nerve.isTerminalVertex_iff] at h
  exact h.trans ⟨fun ⟨h⟩ ↦ ⟨h.unop⟩, fun ⟨h⟩ ↦ ⟨h.op⟩⟩

end CategoryTheory.nerve

namespace SSet.stdSimplex

/-- The first vertex of the standard simplex `Δ[n]` is initial. -/
theorem isInitialVertex_zero (n : ℕ) :
    (Δ[n] : SSet.{u}).IsInitialVertex (obj₀Equiv.symm 0) := by
  rw [isInitialVertex_iff_isTerminalVertex_op, ← isTerminalVertex_iff_of_iso (opIso ⦋n⦌)]
  -- Reversing the vertices of `Δ[n]` exchanges its first and last vertices.
  convert isTerminalVertex_last.{u} n
  ext i
  simp [stdSimplex.opObjEquiv_apply]

end SSet.stdSimplex
