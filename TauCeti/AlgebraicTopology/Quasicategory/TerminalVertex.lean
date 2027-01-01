/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Limits.Preorder
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex
public import TauCeti.AlgebraicTopology.SimplicialSet.Slice.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.StrictSegal
public import TauCeti.AlgebraicTopology.SimplicialSet.ULift
import TauCeti.AlgebraicTopology.SimplicialSet.RelativeExtension

/-!
# Terminal vertices of simplicial sets

A vertex `x` of a simplicial set `X` is terminal (`SSet.IsTerminalVertex`) if, for every `n ≥ 1`,
every map `∂Δ[n] ⟶ X` whose last vertex is `x` extends to `Δ[n]`. This is Joyal's definition of
a terminal object of a quasicategory. By the universal property of the join, it says that the
projection `X_{/x} ⟶ X` from the slice over `x` is a trivial fibration
(`SSet.isTerminalVertex_iff_rlp_monomorphisms_π`): under `Δ[n] ⋆ Δ[0] ≅ Δ[n + 1]`, the boundary
`∂Δ[n + 1]` is the union of `∂Δ[n] ⋆ Δ[0]` and `Δ[n]`. For a quasicategory this is equivalent to
the contractibility of the mapping spaces into `x` (HTT Proposition 1.2.12.4). Limits of diagrams
in a quasicategory are the terminal vertices of its slices.

In dimension one the condition provides an edge from every vertex to `x`
(`SSet.IsTerminalVertex.nonempty_edge`), and in dimension two a `2`-simplex filling every triangle
ending at `x` (`SSet.IsTerminalVertex.nonempty_compStruct`), so that any two edges to `x` with the
same source are homotopic. Consequently every edge between terminal vertices is invertible
(`SSet.IsTerminalVertex.nonempty_invStruct`), and terminal vertices are unique up to equivalence. A
terminal vertex is a terminal object of the homotopy category
(`SSet.IsTerminalVertex.isTerminalMk`). For a strict Segal simplicial set only the conditions in
dimensions one and two matter (`SSet.isTerminalVertex_iff_of_isStrictSegal`). In particular, a
vertex of the nerve of a category is terminal exactly when it is a terminal object of the category
(`CategoryTheory.nerve.isTerminalVertex_iff`), and the last vertex of `Δ[n]` is terminal
(`SSet.stdSimplex.isTerminalVertex_last`). Terminality is invariant under universe lifts
(`SSet.isTerminalVertex_uliftFunctorObjEquiv_iff`), in particular for nerves
(`CategoryTheory.nerve.isTerminalVertex_uliftFunctorObjEquiv_iff`). Every vertex of a terminal
simplicial set, such as `Δ[0]`, is terminal (`SSet.isTerminalVertex_of_isTerminal`). Trivial
fibrations preserve and reflect terminal vertices
(`SSet.isTerminalVertex_iff_of_rlp_monomorphisms`). A map on `A ⋆ T ∪ S ⋆ B`
with terminal values at the vertices of `T` extends to `S ⋆ T`
(`SSet.exists_extension_unionJoin_of_isTerminalVertex`).

## References

* A. Joyal, *Quasi-categories and Kan complexes*, J. Pure Appl. Algebra 175 (2002), §4.
* J. Lurie, *Higher Topos Theory*, §1.2.12 (final objects), Proposition 1.2.12.4.
-/

public section

universe w v u

open CategoryTheory Limits Simplicial

namespace SSet

variable {X Y : SSet.{u}}

/-- A vertex `x` of a simplicial set `X` is *terminal* if, for every `n ≥ 1`, every map
`σ₀ : ∂Δ[n] ⟶ X` whose last vertex is `x` extends to `Δ[n]`. The last vertex of
`σ₀ : ∂Δ[n + 1] ⟶ X` is the last vertex of its face `0`, the face opposite to the vertex `0`. -/
def IsTerminalVertex (x : X _⦋0⦌) : Prop :=
  ∀ ⦃n : ℕ⦄ (σ₀ : (∂Δ[n + 1] : SSet) ⟶ X),
    X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op (yonedaEquiv (boundary.ι 0 ≫ σ₀)) = x →
      ∃ σ : Δ[n + 1] ⟶ X, σ₀ = ∂Δ[n + 1].ι ≫ σ

lemma isTerminalVertex_iff (x : X _⦋0⦌) :
    X.IsTerminalVertex x ↔ ∀ ⦃n : ℕ⦄ (σ₀ : (∂Δ[n + 1] : SSet) ⟶ X),
      X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op
          (yonedaEquiv (boundary.ι 0 ≫ σ₀)) = x →
        ∃ σ : Δ[n + 1] ⟶ X, σ₀ = ∂Δ[n + 1].ι ≫ σ :=
  Iff.rfl

/-- A vertex is terminal exactly when every simplex boundary whose last vertex is
that vertex extends across the simplex. -/
lemma isTerminalVertex_iff_last_vertex (x : X _⦋0⦌) :
    X.IsTerminalVertex x ↔ ∀ ⦃n : ℕ⦄ (σ₀ : (∂Δ[n + 1] : SSet) ⟶ X),
      σ₀.app _ (boundary.vertex n (Fin.last (n + 1))) = x →
        ∃ σ : Δ[n + 1] ⟶ X, σ₀ = ∂Δ[n + 1].ι ≫ σ := by
  rw [isTerminalVertex_iff]
  simp only [yonedaEquiv_comp, ← NatTrans.naturality_apply,
    boundary.map_const_yonedaEquiv_ι, Fin.succAbove_zero, Fin.succ_last]

open MonoidalCategory Subcomplex in
/-- A map from the boundary `∂Δ[n] × Δ[m] ∪ Δ[n] × ∂Δ[m]` of `Δ[n] × Δ[m]` that sends the corner
`(n, m)` to a terminal vertex extends to `Δ[n] × Δ[m]`: every simplex outside the boundary
projects onto both factors, so its last vertex is the corner. The argument applies the one for a
single factor in `SSet.exists_lift_pre_boundary_of_isTerminalVertex` to both coordinates. -/
lemma exists_extension_unionProd_of_isTerminalVertex {D : SSet.{u}} {n m : ℕ}
    (F : (unionProd ∂Δ[n] ∂Δ[m] : SSet) ⟶ D) {x : (unionProd ∂Δ[n] ∂Δ[m] : SSet) _⦋0⦌}
    (hx : x.val = (stdSimplex.obj₀Equiv.symm (Fin.last n), stdSimplex.obj₀Equiv.symm (Fin.last m)))
    (hF : D.IsTerminalVertex (F.app _ x)) :
    ∃ G : Δ[n] ⊗ Δ[m] ⟶ D, (unionProd ∂Δ[n] ∂Δ[m]).ι ≫ G = F := by
  refine exists_extension_of_boundary_at_vertex _ F (fun d ↦ Fin.last d) D.IsTerminalVertex
    (fun _ σ₀ h ↦ (isTerminalVertex_iff_last_vertex _).1 h σ₀ rfl) fun d e ↦ ⟨x, ?_, hF⟩
  have hz : e.simplex ∉ (unionProd ∂Δ[n] ∂Δ[m]).obj _ := fun h ↦ e.notMem ⟨⟨_, h⟩, rfl⟩
  rw [mem_unionProd_iff, not_or, mem_boundary_iff_notMem_range,
    mem_boundary_iff_notMem_range] at hz
  push Not at hz
  have hlast {k : ℕ} (s : (Δ[k] : SSet.{u}) _⦋d⦌) (hs : ∀ i, ∃ j, s j = i) :
      s (Fin.last d) = Fin.last k := by
    obtain ⟨j, hj⟩ := hs (Fin.last k)
    exact Fin.last_le_iff.mp (hj.symm.le.trans (stdSimplex.monotone_apply s (Fin.le_last j)))
  -- The inclusion of a subcomplex acts on each simplex by the subtype projection.
  change x.val = _
  rw [hx, ← hlast _ hz.2, ← hlast _ hz.1]
  apply Prod.ext <;> ext a <;> simp

/-- A map on `A ⋆ T ∪ S ⋆ B` extends to `S ⋆ T` if it takes a terminal vertex at each vertex of
the right factor `T` of `A ⋆ T`. -/
lemma exists_extension_unionJoin_of_isTerminalVertex {S T X : SSet.{u}} (A : S.Subcomplex)
    (B : T.Subcomplex)
    (f : (Subcomplex.unionJoin A B : SSet.{u}) ⟶ X)
    (hf : ∀ w : T _⦋0⦌, X.IsTerminalVertex
      (f.app _ ((Subcomplex.unionJoin.ι₁ A B).app _ ((join.inr (A : SSet.{u}) T).app _ w)))) :
    ∃ g : join S T ⟶ X, (Subcomplex.unionJoin A B).ι ≫ g = f := by
  refine exists_extension_of_boundary_at_vertex (Subcomplex.unionJoin A B).ι f Fin.last
    X.IsTerminalVertex (fun _ σ h ↦ (isTerminalVertex_iff_last_vertex _).1 h σ rfl) fun d z ↦ ?_
  have hz : z.simplex ∉ (Subcomplex.unionJoin A B).obj _ := by
    simpa only [← Subfunctor.range_obj, Subfunctor.range_ι] using z.notMem
  -- A simplex outside the union does not lie in `S`, so its last vertex lies in `T`.
  have hy : (join.π S T).app _ z.simplex (Fin.last d) = 1 := by
    refine Fin.eq_one_of_ne_zero _ fun h ↦ hz ?_
    have hl : z.simplex ∈ (Subcomplex.range (join.inl S T)).obj _ := by
      rw [join.range_inl, mem_joinFiber_iff]
      exact fun l ↦ Fin.le_zero_iff.1 (h ▸ stdSimplex.monotone_apply _ (Fin.le_last l))
    obtain ⟨w, hw⟩ := hl
    refine Subcomplex.range_join_map_id_ι_le_unionJoin A B _ ⟨(join.inl S B).app _ w, ?_⟩
    rw [← NatTrans.comp_app_apply, join.inl_map, Category.id_comp, hw]
  have hv : (join S T).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ (Fin.last d)).op z.simplex ∈
      (Subcomplex.range (join.inr S T)).obj _ := by
    rw [join.range_inr, mem_joinFiber_iff, NatTrans.naturality_apply]
    intro j
    rw [stdSimplex.map_apply]
    exact hy
  obtain ⟨w, hw⟩ := hv
  refine ⟨(Subcomplex.unionJoin.ι₁ A B).app _ ((join.inr A T).app _ w), ?_, hf w⟩
  rw [← hw, ← NatTrans.comp_app_apply, Subcomplex.unionJoin.ι₁_ι]
  rw [← NatTrans.comp_app_apply, join.inr_map, Category.id_comp]

namespace IsTerminalVertex

variable {x : X _⦋0⦌}

/-- Every vertex has an edge to a terminal vertex. -/
lemma nonempty_edge (hx : X.IsTerminalVertex x) (y : X _⦋0⦌) : Nonempty (X.Edge y x) := by
  let v : Fin 2 → X _⦋0⦌ := ![x, y]
  have hf : boundary.IsCompatible (fun j ↦ yonedaEquiv.symm (v j)) :=
    (boundary.isCompatible_zero_iff_true _).2 trivial
  obtain ⟨σ, hσ⟩ := hx hf.desc (by
    rw [hf.ι_desc, Equiv.apply_symm_apply, Fin.last_zero, SimplexCategory.const_eq_id, op_id,
      X.map_id, id_apply]
    rfl)
  have h (j : Fin 2) : X.δ j (yonedaEquiv σ) = v j := by
    rw [← (boundary.eq_ι_comp_iff _ _).1 hσ, hf.ι_desc, Equiv.apply_symm_apply]
  exact ⟨Edge.mk (yonedaEquiv σ) (h 1) (h 0)⟩

/-- Every triangle whose last vertex is terminal is filled by a `2`-simplex. In particular, any
two edges from a vertex to a terminal vertex are homotopic. -/
lemma nonempty_compStruct (hx : X.IsTerminalVertex x) {x₀ x₁ : X _⦋0⦌} (e₀₁ : X.Edge x₀ x₁)
    (e₁₂ : X.Edge x₁ x) (e₀₂ : X.Edge x₀ x) : Nonempty (Edge.CompStruct e₀₁ e₁₂ e₀₂) := by
  let v : Fin 3 → X _⦋1⦌ := ![e₁₂.edge, e₀₂.edge, e₀₁.edge]
  have hf : boundary.IsCompatible (fun j ↦ yonedaEquiv.symm (v j)) :=
    boundary.isCompatible_edges e₀₁ e₁₂ e₀₂
  obtain ⟨σ, hσ⟩ := hx hf.desc (by
    rw [hf.ι_desc, Equiv.apply_symm_apply, show (Fin.last 1 : Fin 2) = 1 by simp,
      ← SimplexCategory.δ_zero_eq_const]
    exact e₁₂.tgt_eq)
  have h (j : Fin 3) : X.δ j (yonedaEquiv σ) = v j := by
    rw [← (boundary.eq_ι_comp_iff _ _).1 hσ, hf.ι_desc, Equiv.apply_symm_apply]
  exact ⟨Edge.CompStruct.mk (yonedaEquiv σ) (h 2) (h 0) (h 1)⟩

/-- Every edge between terminal vertices is invertible. Thus terminal vertices are unique up to
equivalence. -/
lemma nonempty_invStruct (hx : X.IsTerminalVertex x) {x' : X _⦋0⦌}
    (hx' : X.IsTerminalVertex x') (e : X.Edge x x') : Nonempty e.InvStruct := by
  obtain ⟨e'⟩ := hx.nonempty_edge x'
  obtain ⟨h⟩ := hx.nonempty_compStruct e e' (.id x)
  obtain ⟨h'⟩ := hx'.nonempty_compStruct e' e (.id x')
  exact ⟨⟨e', h, h'⟩⟩

/-- Terminal vertices are preserved by isomorphisms of simplicial sets. -/
lemma map_iso (hx : X.IsTerminalVertex x) (e : X ≅ Y) : Y.IsTerminalVertex (e.hom.app _ x) := by
  intro n σ₀ hσ₀
  obtain ⟨σ, hσ⟩ := hx (σ₀ ≫ e.inv) (by
    rw [← Category.assoc, yonedaEquiv_comp, ← NatTrans.naturality_apply, hσ₀]
    simp)
  exact ⟨σ ≫ e.hom, by rw [← Category.assoc, ← hσ, Category.assoc, e.inv_hom_id,
    Category.comp_id]⟩

end IsTerminalVertex

/-- Terminal vertices correspond under isomorphisms of simplicial sets. -/
lemma isTerminalVertex_iff_of_iso (e : X ≅ Y) (x : X _⦋0⦌) :
    Y.IsTerminalVertex (e.hom.app _ x) ↔ X.IsTerminalVertex x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_iso e⟩
  simpa using h.map_iso e.symm

/-- Terminality of a vertex is invariant under universe lifts: a vertex of the universe lift of a
simplicial set `X` is terminal exactly when the corresponding vertex of `X` is. -/
theorem isTerminalVertex_uliftFunctorObjEquiv_iff (x : X _⦋0⦌) :
    (uliftFunctor.{w}.obj X).IsTerminalVertex (X.uliftFunctorObjEquiv _ x) ↔
      X.IsTerminalVertex x := by
  -- Boundaries are glued from their faces, and simplices of the lift are simplices of `X`.
  constructor <;> intro hx n σ₀ hσ₀
  · have hf : boundary.IsCompatible
        (fun j ↦ (uliftFunctorHomEquiv.{u, w} X ⦋n⦌).symm (boundary.ι j ≫ σ₀)) :=
      (boundary.isCompatible_uliftFunctorHomEquiv_iff _).1 (by simpa using .of_hom σ₀)
    obtain ⟨σ, hσ⟩ := hx hf.desc (by
      rw [hf.ι_desc, uliftFunctorHomEquiv_symm_apply, Equiv.apply_symm_apply,
        uliftFunctor_obj_map_uliftFunctorObjEquiv, hσ₀])
    refine ⟨uliftFunctorHomEquiv X _ σ, boundary.hom_ext fun j ↦ ?_⟩
    rw [boundary.ι_ι_assoc, ← uliftFunctorHomEquiv_δ_comp, ← boundary.ι_ι_assoc, ← hσ, hf.ι_desc,
      Equiv.apply_symm_apply]
  · have hf : boundary.IsCompatible
        (fun j ↦ uliftFunctorHomEquiv.{u, w} X ⦋n⦌ (boundary.ι j ≫ σ₀)) :=
      (boundary.isCompatible_uliftFunctorHomEquiv_iff _).2 (.of_hom σ₀)
    obtain ⟨σ, hσ⟩ := hx hf.desc (by
      rw [hf.ι_desc, yonedaEquiv_uliftFunctorHomEquiv, ← uliftFunctorObjEquiv_symm_eq_down,
        ← uliftFunctorObjEquiv_symm_map, hσ₀, Equiv.symm_apply_apply])
    refine ⟨(uliftFunctorHomEquiv X _).symm σ, boundary.hom_ext fun j ↦
      (uliftFunctorHomEquiv X _).injective ?_⟩
    rw [boundary.ι_ι_assoc, uliftFunctorHomEquiv_δ_comp, Equiv.apply_symm_apply,
      ← boundary.ι_ι_assoc, ← hσ, hf.ι_desc]

/-- A lift of a boundary square for the slice projection is precisely an extension of the
glued map from the union-join. The two restriction equations identify its cone and base parts. -/
private lemma hasLift_iff_extension_unionJoin {x : X _⦋0⦌} (n : ℕ)
    (g : (Subcomplex.unionJoin ∂Δ[n] ∂Δ[0] : SSet.{u}) ⟶ X)
    (a : (∂Δ[n] : SSet.{u}) ⟶ slice (yonedaEquiv.symm x)) (b : Δ[n] ⟶ X)
    (hg₁ : Subcomplex.unionJoin.ι₁ _ _ ≫ g = (slice.homEquiv a).val)
    (hg₂ : join.inl _ _ ≫ Subcomplex.unionJoin.ι₂ _ _ ≫ g = b)
    (sq : CommSq a ∂Δ[n].ι (slice.π (yonedaEquiv.symm x)) b) :
    sq.HasLift ↔ ∃ f : join Δ[n] Δ[0] ⟶ X, (Subcomplex.unionJoin ∂Δ[n] ∂Δ[0]).ι ≫ f = g := by
  have := join.isIso_inl (K := Δ[n]) not_nonempty_boundary_zero
  constructor
  · rintro ⟨⟨l, hl, hr⟩⟩
    refine ⟨(slice.homEquiv l).val, (Subcomplex.unionJoin.isPushout _ _).hom_ext ?_ ?_⟩
    · rw [Subcomplex.unionJoin.ι₁_ι_assoc, hg₁, ← slice.homEquiv_comp_coe, hl]
    · rw [Subcomplex.unionJoin.ι₂_ι_assoc, ← cancel_epi (join.inl Δ[n] ∂Δ[0]),
        join.inl_map_assoc, Category.id_comp, hg₂, ← slice.comp_π, hr]
  · rintro ⟨f, hf⟩
    have hinr : join.inr _ _ ≫ f = yonedaEquiv.symm x := by
      rw [← Category.id_comp (join.inr Δ[n] Δ[0]), ← join.inr_map ∂Δ[n].ι, Category.assoc,
        ← Subcomplex.unionJoin.ι₁_ι, Category.assoc, hf, hg₁]
      exact (slice.homEquiv a).property
    let l := slice.homEquiv.symm ⟨f, hinr⟩
    have hl : (slice.homEquiv l).val = f := by rw [Equiv.apply_symm_apply]
    refine ⟨⟨⟨l, slice.hom_ext ?_, ?_⟩⟩⟩
    · rw [slice.homEquiv_comp_coe, hl, ← Subcomplex.unionJoin.ι₁_ι, Category.assoc, hf, hg₁]
    · rw [slice.comp_π, hl, ← Category.id_comp (join.inl Δ[n] Δ[0]),
        ← join.inl_map (𝟙 _) (boundary.{u} 0).ι, Category.assoc, ← Subcomplex.unionJoin.ι₂_ι,
        Category.assoc, hf, hg₂]

/-- The last vertex of the boundary join with `Δ[0]` is its cone point. -/
private lemma const_last_comp_boundary_ι_comp_unionJoinIso_inv (n : ℕ) :
    stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) ≫ boundary.ι 0 ≫
      (Subcomplex.isoOfPreimageEq (join.stdSimplexIso.{u} n 0)
        (join.preimage_unionJoin_boundary_boundary n 0)).inv =
      join.inr _ _ ≫ Subcomplex.unionJoin.ι₁ ∂Δ[n] ∂Δ[0] := by
  simpa only [Nat.add_zero, Fin.last_zero, SimplexCategory.const_eq_id,
    CategoryTheory.Functor.map_id, Category.id_comp] using
    join.const_last_comp_boundary_ι_comp_isoOfPreimageEq_inv.{u} n 0

/-- If `x` is terminal, the projection `X_{/x} ⟶ X` lifts against `∂Δ[n] ⟶ Δ[n]`: a lifting
problem glues, on `(∂Δ[n] ⋆ Δ[0]) ∪ (Δ[n] ⋆ ∂Δ[0]) ≅ ∂Δ[n + 1]`, to a map with last vertex `x`. -/
private lemma hasLiftingProperty_π_of_isTerminalVertex {x : X _⦋0⦌} (hx : X.IsTerminalVertex x)
    (n : ℕ) : HasLiftingProperty ∂Δ[n].ι (slice.π (yonedaEquiv.symm x)) := by
  -- The boundary-gluing argument follows `SSet.IsTerminalVertex.rlp_monomorphisms_comma_const`.
  have := join.isIso_inl (K := Δ[n]) not_nonempty_boundary_zero
  have := join.isIso_inl (K := ∂Δ[n]) not_nonempty_boundary_zero
  refine ⟨fun {a b} sq ↦ ?_⟩
  -- Glue the cone `∂Δ[n] ⋆ Δ[0] ⟶ X` of `a` with `b` on `Δ[n] ≅ Δ[n] ⋆ ∂Δ[0]`.
  have hc : join.map (𝟙 _) (boundary.{u} 0).ι ≫ (slice.homEquiv a).val =
      join.map ∂Δ[n].ι (𝟙 _) ≫ inv (join.inl Δ[n] (boundary.{u} 0 : SSet.{u})) ≫ b := by
    rw [← cancel_epi (join.inl _ _), join.inl_map_assoc, Category.id_comp, join.inl_map_assoc,
      IsIso.hom_inv_id_assoc, ← slice.comp_π, sq.w]
  let U := Subcomplex.unionJoin ∂Δ[n] (boundary.{u} 0)
  let g := (Subcomplex.unionJoin.isPushout ∂Δ[n] (boundary.{u} 0)).desc
    (slice.homEquiv a).val (inv (join.inl Δ[n] (boundary.{u} 0 : SSet.{u})) ≫ b) hc
  have hg₁ : Subcomplex.unionJoin.ι₁ _ _ ≫ g = (slice.homEquiv a).val :=
    (Subcomplex.unionJoin.isPushout _ _).inl_desc _ _ _
  have hg₂ : Subcomplex.unionJoin.ι₂ _ _ ≫ g =
      inv (join.inl Δ[n] (boundary.{u} 0 : SSet.{u})) ≫ b :=
    (Subcomplex.unionJoin.isPushout _ _).inr_desc _ _ _
  let e := join.stdSimplexIso.{u} n 0
  have key : U.preimage e.inv = ∂Δ[n + 1] := join.preimage_unionJoin_boundary_boundary n 0
  let i := Subcomplex.isoOfPreimageEq e key
  have hlast := const_last_comp_boundary_ι_comp_unionJoinIso_inv.{u} n
  -- Extend the glued map, whose last vertex is `x`, to `Δ[n + 1] ≅ Δ[n] ⋆ Δ[0]`.
  obtain ⟨σ, hσ⟩ := hx (i.inv ≫ g) (by
    rw [yonedaEquiv_naturality,
      reassoc_of% hlast, hg₁,
      (slice.homEquiv a).property, Equiv.apply_symm_apply])
  have hσU : U.ι ≫ e.hom ≫ σ = g := by
    rw [← Subcomplex.isoOfPreimageEq_hom_ι_assoc e key, ← hσ, i.hom_inv_id_assoc]
  exact (hasLift_iff_extension_unionJoin n g a b hg₁
    (by rw [hg₂, IsIso.hom_inv_id_assoc]) sq).2 ⟨e.hom ≫ σ, hσU⟩

/-- If the projection `X_{/x} ⟶ X` lifts against all boundary inclusions, then `x` is terminal: a
map `∂Δ[n + 1] ≅ (∂Δ[n] ⋆ Δ[0]) ∪ (Δ[n] ⋆ ∂Δ[0]) ⟶ X` with last vertex `x` is a lifting problem
against the projection. -/
private lemma isTerminalVertex_of_hasLiftingProperty_π {x : X _⦋0⦌}
    (h : ∀ n : ℕ, HasLiftingProperty ∂Δ[n].ι (slice.π (yonedaEquiv.symm x))) :
    X.IsTerminalVertex x := by
  intro n σ₀ hσ₀
  let U := Subcomplex.unionJoin ∂Δ[n] ∂Δ[0]
  let e := join.stdSimplexIso.{u} n 0
  have key : U.preimage e.inv = ∂Δ[n + 1] := join.preimage_unionJoin_boundary_boundary n 0
  let i := Subcomplex.isoOfPreimageEq e key
  have hlast := const_last_comp_boundary_ι_comp_unionJoinIso_inv.{u} n
  let g : (U : SSet.{u}) ⟶ X := i.hom ≫ σ₀
  -- The map `g` on `U` is a cone `a` over `x` on `∂Δ[n]` and a simplex `b` on `Δ[n]`.
  have ha : join.inr _ _ ≫ Subcomplex.unionJoin.ι₁ _ _ ≫ g = yonedaEquiv.symm x := by
    rw [← reassoc_of% hlast,
      i.inv_hom_id_assoc, ← hσ₀]
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_naturality]
  let a := slice.homEquiv.symm ⟨Subcomplex.unionJoin.ι₁ _ _ ≫ g, ha⟩
  let b : Δ[n] ⟶ X := join.inl _ _ ≫ Subcomplex.unionJoin.ι₂ ∂Δ[n] ∂Δ[0] ≫ g
  have sq : CommSq a ∂Δ[n].ι (slice.π (yonedaEquiv.symm x)) b := ⟨by
    rw [slice.comp_π, Equiv.apply_symm_apply, ← join.inl_map_assoc ∂Δ[n].ι (𝟙 _),
      ← (Subcomplex.unionJoin.isPushout _ _).w_assoc, join.inl_map_assoc, Category.id_comp]⟩
  have hg₁ : Subcomplex.unionJoin.ι₁ _ _ ≫ g = (slice.homEquiv a).val := by
    rw [Equiv.apply_symm_apply]
  have hg₂ : join.inl _ _ ≫ Subcomplex.unionJoin.ι₂ _ _ ≫ g = b := rfl
  obtain ⟨f, hf⟩ := (hasLift_iff_extension_unionJoin n g a b hg₁ hg₂ sq).1 inferInstance
  refine ⟨e.inv ≫ f, ?_⟩
  rw [← cancel_epi i.hom, Subcomplex.isoOfPreimageEq_hom_ι_assoc e key,
    Iso.hom_inv_id_assoc, hf]

/-- **A vertex `x` is terminal exactly when the projection `X_{/x} ⟶ X` from the slice over `x` is
a trivial fibration**: it has the right lifting property with respect to all monomorphisms. Under
`Δ[n] ⋆ Δ[0] ≅ Δ[n + 1]`, the boundary `∂Δ[n + 1]` is the union of `∂Δ[n] ⋆ Δ[0]` and
`Δ[n] ≅ Δ[n] ⋆ ∂Δ[0]`, so that a map `∂Δ[n + 1] ⟶ X` with last vertex `x` is a lifting problem of
`∂Δ[n] ⟶ Δ[n]` against the projection. -/
theorem isTerminalVertex_iff_rlp_monomorphisms_π (x : X _⦋0⦌) :
    X.IsTerminalVertex x ↔
      (MorphismProperty.monomorphisms SSet.{u}).rlp (slice.π (yonedaEquiv.symm x)) := by
  rw [rlp_monomorphisms]
  exact ⟨fun hx _ _ _ ⟨n⟩ ↦ hasLiftingProperty_π_of_isTerminalVertex hx n,
    fun h ↦ isTerminalVertex_of_hasLiftingProperty_π fun n ↦
      h _ (modelCategoryQuillen.boundary_ι_mem_I n)⟩

/-- **Trivial fibrations preserve and reflect terminal vertices.** -/
theorem isTerminalVertex_iff_of_rlp_monomorphisms {p : X ⟶ Y}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) (x : X _⦋0⦌) :
    Y.IsTerminalVertex (p.app _ x) ↔ X.IsTerminalVertex x := by
  refine ⟨fun h n σ₀ hσ₀ ↦ ?_, fun h n σ₀ hσ₀ ↦ ?_⟩
  · -- Extend the image in `Y`, and lift the extension.
    obtain ⟨τ, hτ⟩ := h (σ₀ ≫ p) (by
      rw [← Category.assoc, yonedaEquiv_comp, ← NatTrans.naturality_apply, hσ₀])
    have := hp _ (MorphismProperty.monomorphisms.infer_property ∂Δ[n + 1].ι)
    have sq : CommSq σ₀ ∂Δ[n + 1].ι p τ := ⟨hτ⟩
    exact ⟨sq.lift, sq.fac_left.symm⟩
  · -- Lift the map on the boundary, with last vertex `x`, and extend the lift.
    let i : Δ[0] ⟶ (∂Δ[n + 1] : SSet) :=
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) ≫ boundary.ι 0
    have : Mono i := (stdSimplex.isTerminalObj₀.isSplitMono_from i).mono
    have := hp _ (MorphismProperty.monomorphisms.infer_property i)
    have sq : CommSq (yonedaEquiv.symm x) i p σ₀ := ⟨yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← hσ₀, Category.assoc, yonedaEquiv_naturality])⟩
    obtain ⟨τ, hτ⟩ := h sq.lift (by
      rw [yonedaEquiv_naturality, ← Category.assoc, sq.fac_left, Equiv.apply_symm_apply])
    exact ⟨τ ≫ p, by rw [← Category.assoc, ← hτ, sq.fac_right]⟩

/-- Every vertex of a terminal simplicial set, such as `Δ[0]`, is terminal. -/
lemma isTerminalVertex_of_isTerminal (hX : IsTerminal X) (x : X _⦋0⦌) : X.IsTerminalVertex x :=
  fun _ _ _ ↦ ⟨hX.from _, hX.hom_ext _ _⟩

/-- In a strict Segal simplicial set, such as the nerve of a category, a vertex `x` is terminal
exactly when every vertex has an edge to `x` and every triangle ending at `x` is filled: maps
from the boundaries of higher simplices always extend. -/
theorem isTerminalVertex_iff_of_isStrictSegal [X.IsStrictSegal] (x : X _⦋0⦌) :
    X.IsTerminalVertex x ↔ (∀ y, Nonempty (X.Edge y x)) ∧
      ∀ ⦃x₀ x₁ : X _⦋0⦌⦄ (e₀₁ : X.Edge x₀ x₁) (e₁₂ : X.Edge x₁ x) (e₀₂ : X.Edge x₀ x),
        Nonempty (Edge.CompStruct e₀₁ e₁₂ e₀₂) := by
  refine ⟨fun hx ↦ ⟨hx.nonempty_edge, fun _ _ ↦ hx.nonempty_compStruct⟩,
    fun ⟨h₁, h₂⟩ n σ₀ hσ₀ ↦ ?_⟩
  match n with
  | 0 =>
    -- The boundary of an edge consists of its two vertices.
    rw [Fin.last_zero, SimplexCategory.const_eq_id, op_id, X.map_id, id_apply] at hσ₀
    obtain ⟨e⟩ := h₁ (yonedaEquiv (boundary.ι 1 ≫ σ₀))
    refine ⟨yonedaEquiv.symm e.edge, (boundary.eq_ι_comp_iff _ _).2 fun j ↦ ?_⟩
    rw [Equiv.apply_symm_apply]
    fin_cases j
    · exact hσ₀.trans e.tgt_eq.symm
    · exact e.src_eq.symm
  | 1 =>
    -- The boundary of a triangle consists of three edges with matching endpoints.
    rw [show (Fin.last 1 : Fin 2) = 1 by simp, ← SimplexCategory.δ_zero_eq_const] at hσ₀
    have h₀₁ := congrArg yonedaEquiv ((boundary.IsCompatible.of_hom σ₀).δ_pred_comp 0 1)
    have h₀₂ := congrArg yonedaEquiv ((boundary.IsCompatible.of_hom σ₀).δ_pred_comp 0 2)
    have h₁₂ := congrArg yonedaEquiv ((boundary.IsCompatible.of_hom σ₀).δ_pred_comp 1 2)
    simp only [stdSimplex.yonedaEquiv_δ_comp] at h₀₁ h₀₂ h₁₂
    obtain ⟨c⟩ := h₂ (Edge.mk (yonedaEquiv (boundary.ι 2 ≫ σ₀)) rfl rfl)
      (Edge.mk (yonedaEquiv (boundary.ι 0 ≫ σ₀)) h₀₂ hσ₀)
      (Edge.mk (yonedaEquiv (boundary.ι 1 ≫ σ₀)) h₁₂ (h₀₁.symm.trans hσ₀))
    refine ⟨yonedaEquiv.symm c.simplex, (boundary.eq_ι_comp_iff _ _).2 fun j ↦ ?_⟩
    rw [Equiv.apply_symm_apply]
    fin_cases j
    · exact c.d₀.symm
    · exact c.d₁.symm
    · exact c.d₂.symm
  | n + 2 => exact IsStrictSegal.exists_boundary_extension σ₀

/-- A terminal vertex of the larger simplicial set lying in the section
is terminal in the retract. -/
theorem IsTerminalVertex.of_retract {X Y : SSet.{u}} {x : X _⦋0⦌}
    (f : X ⟶ Y) (r : Y ⟶ X) (w : f ≫ r = 𝟙 X)
    (h : Y.IsTerminalVertex (f.app _ x)) : X.IsTerminalVertex x := by
  rw [isTerminalVertex_iff_last_vertex] at h ⊢
  intro n σ₀ hσ₀
  obtain ⟨σ, hσ⟩ := h (σ₀ ≫ f) (by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hσ₀])
  refine ⟨σ ≫ r, ?_⟩
  rw [← Category.assoc, ← hσ, Category.assoc, w, Category.comp_id]

namespace HomotopyCategory

/-- Parallel edges into a terminal vertex have the same class. -/
lemma edgeClass_eq_of_isTerminalVertex {Q T : SSet.{u}} (q : Q ⟶ T) {a b b' : Q _⦋0⦌}
    (ha : IsTerminalVertex a) (η : Q.Edge b a) (η' : Q.Edge b' a) (hb : b = b') {z z' : T _⦋0⦌}
    (h h' h'') :
    (edgeClass q η h h' : mk z ⟶ mk z') = edgeClass q η' h'' h' := by
  subst hb h h'
  obtain ⟨s⟩ := ha.nonempty_compStruct η (.id a) η'
  rw [← edgeClass_comp q s rfl rfl rfl, edgeClass_eq_id q _ _ (by
    rw [Edge.id_edge, σ_naturality_apply]), Category.comp_id]

end HomotopyCategory

namespace IsTerminalVertex

open HomotopyCategory

variable {x : X _⦋0⦌}

/-- In the homotopy category, a morphism followed by the class of an edge into a terminal vertex is
the class of any edge from its source into that vertex. -/
private lemma comp_homMk_eq_homMk (hx : X.IsTerminalVertex x) {a b : X.HomotopyCategory}
    (φ : a ⟶ b) (e : X.Edge (objEquiv a) x) (e' : X.Edge (objEquiv b) x) :
    φ ≫ homMk e' = homMk e := by
  -- The statement for all edges into `x`, to argue by induction on morphisms.
  suffices ∀ {a b : X.HomotopyCategory} (φ : a ⟶ b) (e : X.Edge (objEquiv a) x)
      (e' : X.Edge (objEquiv b) x), φ ≫ homMk e' = homMk e from this φ e e'
  intro a b φ
  induction φ using Truncated.HomotopyCategory.hom_rec with
  | homMk η => exact fun e e' ↦ homMk_comp_homMk (hx.nonempty_compStruct η e' e).some
  | comp f g hf hg =>
    exact fun e e' ↦ (Category.assoc f g _).trans
      ((congrArg (f ≫ ·) (hg (hx.nonempty_edge _).some e')).trans (hf e _))

/-- A terminal vertex of a simplicial set is a terminal object of its homotopy category. The
converse fails, since the homotopy category only sees the connected components of the mapping
spaces into the vertex. -/
noncomputable def isTerminalMk (hx : X.IsTerminalVertex x) : IsTerminal (mk x) :=
  IsTerminal.ofUniqueHom (fun a ↦ homMk (hx.nonempty_edge (objEquiv a)).some) fun _ φ ↦ by
    rw [← Category.comp_id φ, ← homMk_id]
    exact comp_homMk_eq_homMk hx φ _ _

end IsTerminalVertex

end SSet

namespace CategoryTheory.nerve

open SSet

/-- A vertex of the nerve of a category is terminal exactly when it is a terminal object of the
category. -/
theorem isTerminalVertex_iff {C : Type u} [Category.{v} C] (x : C) :
    (nerve C).IsTerminalVertex (nerveEquiv.symm x) ↔ Nonempty (IsTerminal x) := by
  refine (isTerminalVertex_iff_of_isStrictSegal (X := nerve C) _).trans ⟨?_, ?_⟩
  · rintro ⟨h₁, h₂⟩
    have huniq {y : C} (f g : y ⟶ x) : f = g := by
      have c : Nonempty (Edge.CompStruct (edgeMk f) (edgeMk (𝟙 x)) (edgeMk g)) := by
        rw [edgeMk_id]
        exact h₂ _ _ _
      simpa using (nonempty_compStruct_iff _ _ _).1 c
    exact ⟨IsTerminal.ofUniqueHom
      (fun y ↦ (edgeMk_surjective (h₁ (nerveEquiv.symm y)).some).choose) fun _ _ ↦ huniq _ _⟩
  · rintro ⟨h⟩
    refine ⟨fun y ↦ ?_, fun x₀ x₁ e₀₁ e₁₂ e₀₂ ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
      exact ⟨edgeMk (h.from y)⟩
    · obtain ⟨x₀, rfl⟩ := nerveEquiv.symm.surjective x₀
      obtain ⟨x₁, rfl⟩ := nerveEquiv.symm.surjective x₁
      obtain ⟨f₀₁, rfl⟩ := edgeMk_surjective e₀₁
      obtain ⟨f₁₂, rfl⟩ := edgeMk_surjective e₁₂
      obtain ⟨f₀₂, rfl⟩ := edgeMk_surjective e₀₂
      exact (nonempty_compStruct_iff _ _ _).2 (h.hom_ext _ _)

/-- A vertex of the universe lift of the nerve of a category is terminal exactly when it is a
terminal object of the category. -/
theorem isTerminalVertex_uliftFunctorObjEquiv_iff {C : Type u} [Category.{v} C] (x : C) :
    (SSet.uliftFunctor.{w}.obj (nerve C)).IsTerminalVertex
      ((nerve C).uliftFunctorObjEquiv _ (nerveEquiv.symm x)) ↔ Nonempty (IsTerminal x) :=
  (SSet.isTerminalVertex_uliftFunctorObjEquiv_iff _).trans (isTerminalVertex_iff x)

end CategoryTheory.nerve

namespace SSet.stdSimplex

/-- The last vertex of the standard simplex `Δ[n]` is terminal. -/
theorem isTerminalVertex_last (n : ℕ) :
    (Δ[n] : SSet.{u}).IsTerminalVertex (obj₀Equiv.symm (Fin.last n)) := by
  rw [← isTerminalVertex_iff_of_iso (isoNerve n)]
  have : (isoNerve.{u} n).hom.app _ (obj₀Equiv.symm (Fin.last n)) =
      nerveEquiv.symm (ULift.up (Fin.last n)) :=
    ComposableArrows.ext₀ rfl
  rw [this, nerve.isTerminalVertex_iff]
  exact ⟨isTerminalTop⟩

end SSet.stdSimplex
