/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.TerminalVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Pushout
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Op
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.Isom
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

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
More generally, for a diagram `p : K ⟶ X` whose vertices are all initial, the projection
`X_{p/} ⟶ X` is a trivial fibration
(`SSet.coslice.rlp_monomorphisms_π_of_forall_isInitialVertex`).
It follows that the inclusion of an initial vertex is left anodyne
(`SSet.IsInitialVertex.leftAnodyneExtensions_const`), and dually the inclusion of a terminal vertex
is right anodyne (`SSet.IsTerminalVertex.rightAnodyneExtensions_const`).

Through the identification of the edges and `2`-simplices of `Xᵒᵖ` with those of `X`
(`SSet.Edge.opEquiv`, `SSet.Edge.CompStruct.opEquiv`), the properties of terminal vertices give
an edge from an initial vertex to every vertex (`SSet.IsInitialVertex.nonempty_edge`), a
`2`-simplex filling every triangle starting at an initial vertex
(`SSet.IsInitialVertex.nonempty_compStruct`), and inverses of the edges between initial vertices
(`SSet.IsInitialVertex.nonempty_invStruct`), so that initial vertices are unique up to
equivalence. An initial vertex is an initial object of the homotopy category
(`SSet.IsInitialVertex.isInitialMk`). In a quasicategory, initiality is invariant under equivalence
(`SSet.Edge.IsEquivalence.isInitialVertex_iff`).

Every diagram in a simplicial set with a terminal vertex `x` has a cocone with cone point `x`
(`SSet.IsTerminalVertex.exists_coslice_π_app_eq`), and every diagram in a simplicial set with an
initial vertex `x` has a cone with cone point `x` (`SSet.IsInitialVertex.exists_slice_π_app_eq`).

Terminal vertices of `X` are the initial vertices of `Xᵒᵖ`
(`SSet.isInitialVertex_op_iff`). Since the nerve of `Cᵒᵖ` is the opposite of the nerve of `C`
(`CategoryTheory.nerve.opIso`), a vertex of the nerve of a category is initial exactly when it is
an initial object (`CategoryTheory.nerve.isInitialVertex_iff`), and the first vertex of `Δ[n]` is
initial (`SSet.stdSimplex.isInitialVertex_zero`). Initiality is invariant under universe lifts
(`SSet.isInitialVertex_uliftFunctorObjEquiv_iff`), in particular for nerves
(`CategoryTheory.nerve.isInitialVertex_uliftFunctorObjEquiv_iff`). Every vertex of a terminal
simplicial set, such as `Δ[0]`, is initial (`SSet.isInitialVertex_of_isTerminal`). A simplicial set
with an initial vertex or a terminal vertex is weakly contractible
(`SSet.IsInitialVertex.isWeaklyContractible`, `SSet.IsTerminalVertex.isWeaklyContractible`).
Trivial fibrations preserve and reflect initial vertices
(`SSet.isInitialVertex_app_iff_of_rlp_monomorphisms`), so a simplicial set has an initial vertex
exactly when the target of a trivial fibration out of it does
(`SSet.exists_isInitialVertex_iff_of_rlp`). Through two pairs of trivial fibrations out of a common
source, preservation of initial vertices by a map transfers from one target to the other
(`SSet.forall_isInitialVertex_app_iff_of_rlp`); this compares preservation of the colimits of two
diagrams whose cocones are related through a simplicial set of cocones. Cocones under a span
`Λ[2, 0] ⟶ Y` whose source is an initial vertex are, up to a trivial fibration, pairs of cocones
under its two targets with a common cone point (`SSet.coslice.rlp_lift_map_horn₂₀`).

## References

* J. Lurie, *Higher Topos Theory*, §1.2.12 (initial and final objects) and §4.2.3.
-/

public section

universe w v u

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

/-- Every edge between two initial vertices of a simplicial set is an equivalence. -/
lemma isEquivalence {y : X _⦋0⦌} (hx : X.IsInitialVertex x)
    (hy : X.IsInitialVertex y) (e : X.Edge x y) : e.IsEquivalence := by
  obtain ⟨i⟩ := hx.nonempty_invStruct hy e
  exact i.isEquivalence

end IsInitialVertex

/-- Initial vertices correspond under isomorphisms of simplicial sets. -/
lemma isInitialVertex_iff_of_iso (e : X ≅ Y) (x : X _⦋0⦌) :
    Y.IsInitialVertex (e.hom.app _ x) ↔ X.IsInitialVertex x :=
  isTerminalVertex_iff_of_iso (opFunctor.mapIso e) _

/-- Initiality of a vertex is invariant under universe lifts: a vertex of the universe lift of a
simplicial set `X` is initial exactly when the corresponding vertex of `X` is. -/
theorem isInitialVertex_uliftFunctorObjEquiv_iff (x : X _⦋0⦌) :
    (uliftFunctor.{w}.obj X).IsInitialVertex (X.uliftFunctorObjEquiv _ x) ↔
      X.IsInitialVertex x := by
  -- The universe lift of `Xᵒᵖ` is the opposite of the universe lift of `X`.
  have h : (opFunctorCompUliftFunctorIso.{u, w}.hom.app X).app _
      (X.op.uliftFunctorObjEquiv _ (X.opObjEquiv.symm x)) =
        (uliftFunctor.{w}.obj X).opObjEquiv.symm (X.uliftFunctorObjEquiv _ x) := by
    rw [opFunctorCompUliftFunctorIso_hom_app_app_apply, uliftFunctorObjEquiv_down,
      Equiv.apply_symm_apply]
    exact congrArg _ (ULift.ext (X.uliftFunctorObjEquiv_down _ x).symm)
  rw [isInitialVertex_iff_isTerminalVertex_op, isInitialVertex_iff_isTerminalVertex_op, ← h]
  exact (isTerminalVertex_iff_of_iso (opFunctorCompUliftFunctorIso.{u, w}.app X) _).trans
    (isTerminalVertex_uliftFunctorObjEquiv_iff _)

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
/-- If every vertex of the diagram is initial, then the projection `X_{p/} ⟶ X` is a trivial
fibration. -/
lemma coslice.rlp_monomorphisms_π_of_forall_isInitialVertex
    {K : SSet.{u}} {p : K ⟶ X} (hp : ∀ k : K _⦋0⦌, X.IsInitialVertex (p.app _ k)) :
    (monomorphisms SSet.{u}).rlp (π p) := by
  rw [← cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp
      (opSliceIso p).inv, opSliceIso_inv_comp_π,
    cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp,
    rlp_monomorphisms_opFunctor_map_iff]
  refine slice.rlp_monomorphisms_π_of_forall_isTerminalVertex fun k ↦ ?_
  rw [opFunctor_map]
  exact (isInitialVertex_iff_isTerminalVertex_op _).1 (hp (opObjEquiv k))

open MorphismProperty in
/-- The inclusion of an initial vertex is left anodyne. -/
theorem IsInitialVertex.leftAnodyneExtensions_const {x : X _⦋0⦌} (hx : X.IsInitialVertex x) :
    leftAnodyneExtensions (const x : Δ[0] ⟶ X) := by
  -- The projection of the coslice under `x` has a section `s` sending `x` to the identity vertex.
  have : Mono (const x : Δ[0] ⟶ X) := stdSimplex.isTerminalObj₀.mono_from _
  have sq : CommSq (const (coslice.idVertex x) : Δ[0] ⟶ _) (const x)
      (coslice.π (const x : Δ[0] ⟶ X)) (𝟙 X) :=
    ⟨by rw [const_comp, coslice.π_app_idVertex, Category.comp_id]⟩
  have hπ := (isInitialVertex_iff_rlp_monomorphisms_π x).1 hx
  rw [yonedaEquiv_symm_zero] at hπ
  have := hπ _ (monomorphisms.infer_property (const x : Δ[0] ⟶ X))
  let s := sq.lift
  -- The section gives a retraction `θ` of `X ⟶ Δ[0] ⋆ X` which is constant on `Δ[0] ⋆ {x}`.
  let θ : join Δ[0] X ⟶ X := (coslice.homEquiv s).val
  have hθ : join.inr Δ[0] X ≫ θ = 𝟙 X := by rw [← coslice.comp_π, sq.fac_right]
  have hθ' : join.map (𝟙 _) (const x : Δ[0] ⟶ X) ≫ θ = const x := by
    rw [← coslice.homEquiv_comp_coe, sq.fac_left, coslice.const_idVertex, Equiv.apply_symm_apply]
  have hj := join.leftAnodyneExtensions_map_id_stdSimplex_zero (const x : Δ[0] ⟶ X)
  rw [leftAnodyneExtensions_eq_llp] at hj ⊢
  -- So a lift of `θ ≫ b` relative to `Δ[0] ⋆ {x}` restricts to a lift of `b` relative to `x`.
  refine fun E T p hp ↦ ⟨fun {a b} w ↦ ?_⟩
  have w' : CommSq (stdSimplex.isTerminalObj₀.from _ ≫ a) (join.map (𝟙 _) (const x)) p
      (θ ≫ b) :=
    ⟨by rw [Category.assoc, w.w, reassoc_of% hθ', ← Category.assoc, comp_const]⟩
  have := hj p hp
  refine ⟨⟨⟨join.inr _ _ ≫ w'.lift, ?_, by rw [Category.assoc, w'.fac_right, reassoc_of% hθ]⟩⟩⟩
  rw [← join.inr_map_assoc, w'.fac_left, ← Category.assoc,
    stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]

/-- The inclusion of a terminal vertex is right anodyne. -/
theorem IsTerminalVertex.rightAnodyneExtensions_const {x : X _⦋0⦌} (hx : X.IsTerminalVertex x) :
    rightAnodyneExtensions (const x : Δ[0] ⟶ X) := by
  -- The opposite of the inclusion of `x` is the inclusion of the initial vertex `x` of `Xᵒᵖ`.
  have e : opFunctor.map (const x : Δ[0] ⟶ X) =
      (stdSimplex.opIso ⦋0⦌).hom ≫ const (X.opObjEquiv.symm x) := by
    rw [opFunctor_map_const, comp_const]
  rw [← leftAnodyneExtensions_opFunctor_map_iff, e,
    MorphismProperty.cancel_left_of_respectsIso leftAnodyneExtensions]
  exact ((isInitialVertex_op_iff x).2 hx).leftAnodyneExtensions_const

/-- A simplicial set with an initial vertex is weakly contractible. -/
lemma IsInitialVertex.isWeaklyContractible {x : X _⦋0⦌} (hx : X.IsInitialVertex x) :
    IsWeaklyContractible X := by
  -- The projection `X_{x/} ⟶ X` is a trivial fibration from a weakly contractible coslice.
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms
    ((isInitialVertex_iff_rlp_monomorphisms_π x).1 hx)
  rw [yonedaEquiv_symm_zero] at this
  exact (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence
    (coslice.π (const x : Δ[0] ⟶ X))).1 inferInstance

/-- A simplicial set with a terminal vertex is weakly contractible. -/
lemma IsTerminalVertex.isWeaklyContractible {x : X _⦋0⦌} (hx : X.IsTerminalVertex x) :
    IsWeaklyContractible X :=
  (isWeaklyContractible_op_iff X).1 ((isInitialVertex_op_iff x).2 hx).isWeaklyContractible

/-- Every vertex of a terminal simplicial set, such as `Δ[0]`, is initial. -/
lemma isInitialVertex_of_isTerminal (hX : IsTerminal X) (x : X _⦋0⦌) : X.IsInitialVertex x :=
  (isInitialVertex_iff x).2 fun _ _ _ ↦ ⟨hX.from _, hX.hom_ext _ _⟩

open MorphismProperty in
/-- **Trivial fibrations preserve and reflect initial vertices**: for a map `f : X ⟶ Y` with the
right lifting property with respect to all monomorphisms, a vertex `x` of `X` is initial exactly
when `f x` is initial in `Y`. -/
theorem isInitialVertex_app_iff_of_rlp_monomorphisms {f : X ⟶ Y}
    (hf : (monomorphisms SSet.{u}).rlp f) (x : X _⦋0⦌) :
    Y.IsInitialVertex (f.app _ x) ↔ X.IsInitialVertex x := by
  simp only [isInitialVertex_iff]
  constructor
  · intro h n σ₀ hσ₀
    obtain ⟨σ, hσ⟩ := h (σ₀ ≫ f) (by simp [hσ₀])
    have := hf _ (monomorphisms.infer_property ∂Δ[n + 1].ι)
    have sq : CommSq σ₀ ∂Δ[n + 1].ι f σ := ⟨hσ⟩
    exact ⟨sq.lift, sq.fac_left.symm⟩
  · intro h n τ₀ hτ₀
    -- Lift the boundary `τ₀` to `X`, starting at `x`, and extend the lift by initiality of `x`.
    let v : Δ[0] ⟶ (∂Δ[n + 1] : SSet.{u}) := yonedaEquiv.symm (boundary.vertex n 0)
    have : Mono v := stdSimplex.isTerminalObj₀.mono_from v
    have := hf _ (monomorphisms.infer_property v)
    have sq₀ : CommSq (yonedaEquiv.symm x) v f τ₀ := ⟨by
      apply yonedaEquiv.injective
      simp [v, hτ₀]⟩
    have h₀ := congrArg yonedaEquiv sq₀.fac_left
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h₀
    obtain ⟨σ, hσ⟩ := h sq₀.lift h₀
    exact ⟨σ ≫ f, by rw [← sq₀.fac_right, hσ, Category.assoc]⟩

open MorphismProperty in
/-- A simplicial set has an initial vertex exactly when the target of a trivial fibration out of it
has one. -/
theorem exists_isInitialVertex_iff_of_rlp {f : X ⟶ Y} (hf : (monomorphisms SSet.{u}).rlp f) :
    (∃ x, X.IsInitialVertex x) ↔ ∃ y, Y.IsInitialVertex y := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, (isInitialVertex_app_iff_of_rlp_monomorphisms hf x).2 hx⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := exists_app_eq_of_rlp hf y
    exact ⟨x, (isInitialVertex_app_iff_of_rlp_monomorphisms hf x).1 hy⟩

section Transfer

open MorphismProperty

variable {Z A B Z' A' B' : SSet.{u}} {a : Z ⟶ A} {b : Z ⟶ B} {a' : Z' ⟶ A'} {b' : Z' ⟶ B'}
  {m : Z ⟶ Z'} {mA : A ⟶ A'} {mB : B ⟶ B'}

/-- One direction of `SSet.forall_isInitialVertex_app_iff_of_rlp`. -/
private lemma forall_isInitialVertex_app_of_rlp (ha : (monomorphisms SSet.{u}).rlp a)
    (hb : (monomorphisms SSet.{u}).rlp b) (ha' : (monomorphisms SSet.{u}).rlp a')
    (hb' : (monomorphisms SSet.{u}).rlp b') (hA : a ≫ mA = m ≫ a') (hB : b ≫ mB = m ≫ b')
    (h : ∀ x, A.IsInitialVertex x → A'.IsInitialVertex (mA.app _ x)) (y : B _⦋0⦌)
    (hy : B.IsInitialVertex y) : B'.IsInitialVertex (mB.app _ y) := by
  -- Lift `y` to an initial vertex `z` of `Z`; then `m z` is initial, detected through `a'`.
  obtain ⟨z, rfl⟩ := exists_app_eq_of_rlp hb y
  have hz := (isInitialVertex_app_iff_of_rlp_monomorphisms hb z).1 hy
  have hmz := h _ ((isInitialVertex_app_iff_of_rlp_monomorphisms ha z).2 hz)
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hA, NatTrans.comp_app,
    ConcreteCategory.comp_apply, isInitialVertex_app_iff_of_rlp_monomorphisms ha'] at hmz
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hB, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  exact (isInitialVertex_app_iff_of_rlp_monomorphisms hb' _).2 hmz

/-- **Transfer of preservation of initial vertices along trivial fibrations.** Let
`a : Z ⟶ A`, `b : Z ⟶ B`, `a' : Z' ⟶ A'` and `b' : Z' ⟶ B'` be trivial fibrations, and let
`m : Z ⟶ Z'`, `mA : A ⟶ A'` and `mB : B ⟶ B'` be maps with `a ≫ mA = m ≫ a'` and
`b ≫ mB = m ≫ b'`. Then `mA` sends initial vertices to initial vertices exactly when `mB` does.
For a map of quasicategories and a comparison of two diagrams through a simplicial set of cocones,
this says that the map preserves the colimits of one diagram exactly when it preserves those of the
other. -/
theorem forall_isInitialVertex_app_iff_of_rlp (ha : (monomorphisms SSet.{u}).rlp a)
    (hb : (monomorphisms SSet.{u}).rlp b) (ha' : (monomorphisms SSet.{u}).rlp a')
    (hb' : (monomorphisms SSet.{u}).rlp b') (hA : a ≫ mA = m ≫ a') (hB : b ≫ mB = m ≫ b') :
    (∀ x, A.IsInitialVertex x → A'.IsInitialVertex (mA.app _ x)) ↔
      ∀ y, B.IsInitialVertex y → B'.IsInitialVertex (mB.app _ y) :=
  ⟨forall_isInitialVertex_app_of_rlp ha hb ha' hb' hA hB,
    forall_isInitialVertex_app_of_rlp hb ha hb' ha' hB hA⟩

end Transfer

/-- Initiality is invariant under equivalence. Both evaluations from the quasicategory of
equivalences are trivial fibrations, so they detect initiality of the vertex given by the edge. -/
theorem Edge.IsEquivalence.isInitialVertex_iff [Quasicategory X]
    {x y : X _⦋0⦌} {e : Edge x y} (he : e.IsEquivalence) :
    X.IsInitialVertex x ↔ X.IsInitialVertex y := by
  let v : (isom X : SSet) _⦋0⦌ := ⟨(ihomObj₀Equiv Δ[1] X).symm (yonedaEquiv.symm e.edge), by
    rw [mem_isom_obj_zero_iff, Equiv.apply_symm_apply]
    apply (Edge.isEquivalence_iff_of_edge_eq (e' := e) ?_).2 he
    have h : stdSimplex.edge 1 0 1 (Fin.zero_le _) = yonedaEquiv (𝟙 Δ[1]) := by
      ext i
      fin_cases i <;> rfl
    rw [Edge.mk'_edge, h, ← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]⟩
  have h (i : Fin 2) := isInitialVertex_app_iff_of_rlp_monomorphisms (isom.rlp_evalAt i) v
  have hv (i : Fin 2) : X.IsInitialVertex
      ((yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm i)) ↔ IsInitialVertex v := by
    rw [← evalAt_app_ihomObj₀Equiv_symm]
    exact h i
  simpa only [e.yonedaEquiv_symm_edge_app_zero, e.yonedaEquiv_symm_edge_app_one] using
    (hv 0).trans (hv 1).symm

/-- **Cocones with a terminal cone point exist**: if `x` is a terminal vertex of `Y`, every diagram
`f : X ⟶ Y` has a cocone with cone point `x`. -/
theorem IsTerminalVertex.exists_coslice_π_app_eq {x : Y _⦋0⦌} (hx : Y.IsTerminalVertex x)
    (f : X ⟶ Y) : ∃ c : (coslice f) _⦋0⦌, (coslice.π f).app _ c = x := by
  -- A lift of `f` to the slice over `x` is a map `X ⋆ Δ[0] ⟶ Y`, which is also a cocone under `f`.
  have := isSplitEpi_of_rlp_monomorphisms ((isTerminalVertex_iff_rlp_monomorphisms_π x).1 hx)
  let τ := slice.homEquiv (f ≫ section_ (slice.π (yonedaEquiv.symm x)))
  have hτ : join.inl X Δ[0] ≫ τ.val = f := by
    rw [← slice.comp_π, Category.assoc, IsSplitEpi.id, Category.comp_id]
  refine ⟨coslice.objEquiv.symm ⟨τ.val, hτ⟩, ?_⟩
  rw [coslice.π_app, Equiv.apply_symm_apply, τ.property, Equiv.apply_symm_apply]

/-- **Cones with an initial cone point exist**: if `x` is an initial vertex of `Y`, every diagram
`f : X ⟶ Y` has a cone with cone point `x`. -/
theorem IsInitialVertex.exists_slice_π_app_eq {x : Y _⦋0⦌} (hx : Y.IsInitialVertex x)
    (f : X ⟶ Y) : ∃ c : (slice f) _⦋0⦌, (slice.π f).app _ c = x := by
  -- A lift of `f` to the coslice under `x` is a map `Δ[0] ⋆ X ⟶ Y`, which is also a cone over `f`.
  have := isSplitEpi_of_rlp_monomorphisms ((isInitialVertex_iff_rlp_monomorphisms_π x).1 hx)
  let τ := coslice.homEquiv (f ≫ section_ (coslice.π (yonedaEquiv.symm x)))
  have hτ : join.inr Δ[0] X ≫ τ.val = f := by
    rw [← coslice.comp_π, Category.assoc, IsSplitEpi.id, Category.comp_id]
  refine ⟨slice.objEquiv.symm ⟨τ.val, hτ⟩, ?_⟩
  rw [slice.π_app, Equiv.apply_symm_apply, τ.property, Equiv.apply_symm_apply]

namespace coslice

open MorphismProperty

/-- **Cocones under a span with an initial source.** Let `s : Λ[2, 0] ⟶ Y` be a span whose source,
the vertex `0`, is an initial vertex of `Y`. Then restricting cocones under `s` to pairs of
cocones under its other two vertices `1` and `2` with the same cone point is a trivial
fibration. -/
theorem rlp_lift_map_horn₂₀ {s : (Λ[2, 0] : SSet.{u}) ⟶ Y}
    (hs : Y.IsInitialVertex (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ s))) :
    (monomorphisms SSet.{u}).rlp (pullback.lift
      (map (q := stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ ≫ s) (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) (𝟙 Y) (by simp))
      (map (q := stdSimplex.δ 0 ≫ horn₂₀.ι₀₂ ≫ s) (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂) (𝟙 Y) (by simp))
      (by rw [map_π, map_π]) : coslice s ⟶ pullback (π (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ ≫ s))
        (π (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂ ≫ s))) := by
  set x : Δ[0] ⟶ Y := stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ s with hx_def
  have hx : (monomorphisms SSet.{u}).rlp (π x) := by
    rwa [isInitialVertex_iff_rlp_monomorphisms_π, Equiv.symm_apply_apply] at hs
  -- The two edges of the span, as maps `c₁ c₂ : Δ[0] ⋆ Δ[0] ⟶ Λ[2, 0]` out of the vertex `0`.
  set c₁ := (join.stdSimplexIso 0 0).hom ≫ horn₂₀.ι₀₁ with hc₁_def
  set c₂ := (join.stdSimplexIso 0 0).hom ≫ horn₂₀.ι₀₂ with hc₂_def
  have hl₁ : join.inl _ _ ≫ c₁ = stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ := by
    rw [hc₁_def, join.inl_comp_stdSimplexIso_zero_zero_hom_assoc]
  have hl₂ : join.inl _ _ ≫ c₂ = stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ := by
    rw [hc₂_def, join.inl_comp_stdSimplexIso_zero_zero_hom_assoc, horn₂₀.isPushout.w]
  have hr₁ : join.inr _ _ ≫ c₁ = stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ := by
    rw [hc₁_def, join.inr_comp_stdSimplexIso_zero_zero_hom_assoc]
  have hr₂ : join.inr _ _ ≫ c₂ = stdSimplex.δ 0 ≫ horn₂₀.ι₀₂ := by
    rw [hc₂_def, join.inr_comp_stdSimplexIso_zero_zero_hom_assoc]
  -- Cocones under `s` are pairs of cocones under its edges which agree on the vertex `0`, and
  -- cocones under an edge out of the initial vertex `x` are cocones under its target.
  have hP := isPullback_map_of_isPushout join.isPushout_horn₂₀ (p := s) (pB := c₁ ≫ s)
    (pD := c₂ ≫ s) (pA := x) (by rw [Category.comp_id]) (by rw [Category.comp_id])
    (by rw [Category.comp_id, reassoc_of% hl₁]) (by rw [Category.comp_id, reassoc_of% hl₂])
  let G₁ : coslice (c₁ ≫ s) ⟶ pullback (π x) (π (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ ≫ s)) :=
    pullback.lift (map (join.inl _ _) (𝟙 Y) (by rw [Category.comp_id, reassoc_of% hl₁]))
      (map (join.inr _ _) (𝟙 Y) (by rw [Category.comp_id, reassoc_of% hr₁]))
      (by rw [map_π, map_π])
  let G₂ : coslice (c₂ ≫ s) ⟶ pullback (π x) (π (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂ ≫ s)) :=
    pullback.lift (map (join.inl _ _) (𝟙 Y) (by rw [Category.comp_id, reassoc_of% hl₂]))
      (map (join.inr _ _) (𝟙 Y) (by rw [Category.comp_id, reassoc_of% hr₂]))
      (by rw [map_π, map_π])
  have F₁ : (monomorphisms SSet.{u}).rlp G₁ :=
    rlp_lift_map_inl_map_inr hx (c₁ ≫ s) (by rw [reassoc_of% hl₁]) (by rw [reassoc_of% hr₁])
  have F₂ : (monomorphisms SSet.{u}).rlp G₂ :=
    rlp_lift_map_inl_map_inr hx (c₂ ≫ s) (by rw [reassoc_of% hl₂]) (by rw [reassoc_of% hr₂])
  -- The restrictions of cocones under `s` to the vertices `1` and `2` factor through its edges.
  have f₁ : (map c₁ (𝟙 Y) (by rw [Category.comp_id]) : coslice s ⟶ coslice (c₁ ≫ s)) ≫
      map (join.inr _ _) (𝟙 Y) (by rw [Category.comp_id, reassoc_of% hr₁]) =
      map (q := stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ ≫ s) (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) (𝟙 Y) (by simp) :=
    map_comp_map_eq _ _ hr₁ (Category.id_comp _) _
  have f₂ : (map c₂ (𝟙 Y) (by rw [Category.comp_id]) : coslice s ⟶ coslice (c₂ ≫ s)) ≫
      map (join.inr _ _) (𝟙 Y) (by rw [Category.comp_id, reassoc_of% hr₂]) =
      map (q := stdSimplex.δ 0 ≫ horn₂₀.ι₀₂ ≫ s) (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂) (𝟙 Y) (by simp) :=
    map_comp_map_eq _ _ hr₂ (Category.id_comp _) _
  convert rlp_lift_of_isPullback hP hx ((map_π _ _ _).trans (map_π _ _ _).symm)
    ((map_π _ _ _).trans (map_π _ _ _).symm) F₁ F₂ using 1
  exact pullback.hom_ext (by rw [pullback.lift_fst, pullback.lift_fst, f₁])
    (by rw [pullback.lift_snd, pullback.lift_snd, f₂])

/-- For a span with initial source, restriction to its two targets induces a trivial fibration
of cocone simplicial sets. -/
theorem rlp_map_coprod_targets_of_isInitialVertex {s : (Λ[2, 0] : SSet.{u}) ⟶ Y}
    (hs : Y.IsInitialVertex (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ s))) :
    (monomorphisms SSet.{u}).rlp
      (map (p := s) (q := horn₂₀.ιTargets ≫ s) horn₂₀.ιTargets (𝟙 Y) (by simp)) := by
  let i₁ : Δ[0] ⟶ (Λ[2, 0] : SSet.{u}) := stdSimplex.δ 0 ≫ horn₂₀.ι₀₁
  let i₂ : Δ[0] ⟶ (Λ[2, 0] : SSet.{u}) := stdSimplex.δ 0 ≫ horn₂₀.ι₀₂
  let a := i₁ ≫ s
  let b := i₂ ≫ s
  let j := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
  let e := j ≫ a
  have h0 := isInitialOfNotNonempty (X := (⊥ : (Δ[0] : SSet.{u}).Subcomplex))
    Subcomplex.not_nonempty_bot
  have sq : IsPushout j j (coprod.inl : Δ[0] ⟶ (Δ[0] : SSet.{u}) ⨿ Δ[0]) coprod.inr :=
    IsPushout.of_isColimit (isPushoutOfIsInitialIsCoproduct _ _ j j h0 (coprodIsCoprod _ _))
  have h₁ : coprod.inl ≫ (horn₂₀.ιTargets ≫ s) ≫ 𝟙 Y = a := by simp [a, i₁]
  have h₂ : coprod.inr ≫ (horn₂₀.ιTargets ≫ s) ≫ 𝟙 Y = b := by simp [b, i₂]
  have hj₁ : j ≫ a ≫ 𝟙 Y = e := by simp [e]
  have hj₂ : j ≫ b ≫ 𝟙 Y = e := h0.hom_ext _ _
  have hp := isPullback_map_of_isPushout sq h₁ h₂ hj₁ hj₂
  have := isIso_π e Subcomplex.not_nonempty_bot
  have hh : IsPullback (map (p := horn₂₀.ιTargets ≫ s) (q := a) coprod.inl (𝟙 Y) h₁)
      (map (p := horn₂₀.ιTargets ≫ s) (q := b) coprod.inr (𝟙 Y) h₂) (π a) (π b) := by
    refine hp.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (π e)) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp only [Iso.refl_hom, asIso_hom, Category.id_comp, map_π, Category.comp_id]
    · simp only [Iso.refl_hom, asIso_hom, Category.id_comp, map_π, Category.comp_id]
  let r := map (p := s) (q := horn₂₀.ιTargets ≫ s) horn₂₀.ιTargets (𝟙 Y) (by simp)
  have hc : r ≫ hh.isoPullback.hom = pullback.lift
      (map i₁ (𝟙 Y) (q := a) (by simp [a])) (map i₂ (𝟙 Y) (q := b) (by simp [b]))
      (by simp only [map_π]) := by
    apply pullback.hom_ext <;>
      simp [r, Category.assoc, hh.isoPullback_hom_fst, hh.isoPullback_hom_snd, i₁, i₂, map_comp]
  have hr : (monomorphisms SSet.{u}).rlp (r ≫ hh.isoPullback.hom) := by
    rw [hc]
    exact rlp_lift_map_horn₂₀ hs
  exact (cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp _ _).1 hr

end coslice

/-- An initial vertex of the larger simplicial set lying in the section
is initial in the retract. -/
theorem IsInitialVertex.of_retract {X Y : SSet.{u}} {x : X _⦋0⦌}
    (f : X ⟶ Y) (r : Y ⟶ X) (w : f ≫ r = 𝟙 X)
    (h : Y.IsInitialVertex (f.app _ x)) : X.IsInitialVertex x :=
  IsTerminalVertex.of_retract (opFunctor.map f) (opFunctor.map r)
    (by rw [← Functor.map_comp, w, opFunctor.map_id]) h

namespace HomotopyCategory

/-- Parallel edges out of an initial vertex have the same class. -/
lemma edgeClass_eq_of_isInitialVertex {Q T : SSet.{u}} (q : Q ⟶ T) {a b b' : Q _⦋0⦌}
    (ha : IsInitialVertex a) (η : Q.Edge a b) (η' : Q.Edge a b') (hb : b = b') {z z' : T _⦋0⦌}
    (h h' h'') :
    (edgeClass q η h h' : mk z ⟶ mk z') = edgeClass q η' h h'' := by
  subst hb h h'
  obtain ⟨s⟩ := ha.nonempty_compStruct (.id a) η η'
  rw [← edgeClass_comp q s rfl rfl rfl, edgeClass_eq_id q _ _ (by
    rw [Edge.id_edge, σ_naturality_apply]), Category.id_comp]

end HomotopyCategory

namespace IsInitialVertex

open HomotopyCategory

variable {x : X _⦋0⦌}

/-- In the homotopy category, the class of an edge out of an initial vertex followed by a morphism
is the class of any edge from that vertex to its target. -/
private lemma homMk_comp_eq_homMk (hx : X.IsInitialVertex x) {a b : X.HomotopyCategory}
    (φ : a ⟶ b) (e : X.Edge x (objEquiv a)) (e' : X.Edge x (objEquiv b)) :
    homMk e ≫ φ = homMk e' := by
  -- The statement for all edges out of `x`, to argue by induction on morphisms.
  suffices ∀ {a b : X.HomotopyCategory} (φ : a ⟶ b) (e : X.Edge x (objEquiv a))
      (e' : X.Edge x (objEquiv b)), homMk e ≫ φ = homMk e' from this φ e e'
  intro a b φ
  induction φ using Truncated.HomotopyCategory.hom_rec with
  | homMk η => exact fun e e' ↦ homMk_comp_homMk (hx.nonempty_compStruct e η e').some
  | comp f g hf hg =>
    exact fun e e' ↦ (Category.assoc _ f g).symm.trans
      ((congrArg (· ≫ g) (hf e (hx.nonempty_edge _).some)).trans (hg _ e'))

/-- An initial vertex of a simplicial set is an initial object of its homotopy category. The
converse fails, since the homotopy category only sees the connected components of the mapping
spaces out of the vertex. -/
noncomputable def isInitialMk (hx : X.IsInitialVertex x) : IsInitial (mk x) :=
  IsInitial.ofUniqueHom (fun a ↦ homMk (hx.nonempty_edge (objEquiv a)).some) fun _ φ ↦ by
    rw [← Category.id_comp φ, ← homMk_id]
    exact homMk_comp_eq_homMk hx φ _ _

end IsInitialVertex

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

/-- A vertex of the universe lift of the nerve of a category is initial exactly when it is an
initial object of the category. -/
theorem isInitialVertex_uliftFunctorObjEquiv_iff {C : Type u} [Category.{v} C] (x : C) :
    (SSet.uliftFunctor.{w}.obj (nerve C)).IsInitialVertex
      ((nerve C).uliftFunctorObjEquiv _ (nerveEquiv.symm x)) ↔ Nonempty (IsInitial x) :=
  (SSet.isInitialVertex_uliftFunctorObjEquiv_iff _).trans (isInitialVertex_iff x)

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
