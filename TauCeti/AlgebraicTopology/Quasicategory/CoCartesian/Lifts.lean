/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration.Fiber

/-!
# The space of coCartesian lifts

Fix an edge of the base and a vertex over its source. The coCartesian lifts form a full
subcomplex of the fibre of the map of coslices. A positive-dimensional boundary of lifts
is a zeroth horn in the total space, with coCartesian initial edge. This gives
`SSet.coCartesianCoslice.hasLiftingProperty_boundary_succ` for any map of simplicial sets.
In dimension zero the lifting condition amounts to existence of coCartesian lifts.
For a coCartesian fibration the projection from the coCartesian coslice is therefore a
trivial fibration. Its fibre over the specified edge is a weakly contractible Kan complex
(`SSet.kanComplex_and_isWeaklyContractible_coCartesianLifts`).

## References

* J. Lurie, Higher Topos Theory, Remark 2.4.1.9 (Cartesian lifts as final objects in
  the fibre of a slice) and Proposition 1.2.12.9 (Joyal, contractibility of the
  nonempty space of final objects). We give a relative version of the dual boundary
  argument for coCartesian lifts.
* J. Lurie, Higher Topos Theory, Remark 2.4.1.4 (dual horn criterion).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite Simplicial

universe u

namespace SSet

variable {E B : SSet.{u}} (p : E ⟶ B) (x : E _⦋0⦌)

/-- The full subcategory of the coslice under `x` on edges coCartesian over `p`. -/
def coCartesianCoslice : (coslice (const x : Δ[0] ⟶ E)).Subcomplex :=
  fullEnhancedSubcategory _ fun v ↦ (coslice.toEdge v).IsCoCartesian p

/-- A simplex of the coCartesian coslice has coCartesian edges at all its vertices. -/
@[simp]
lemma mem_coCartesianCoslice_obj_iff {n : SimplexCategoryᵒᵖ}
    (v : (coslice (const x : Δ[0] ⟶ E)).obj n) :
    v ∈ (coCartesianCoslice p x).obj n ↔ ∀ i : ⦋0⦌ ⟶ n.unop,
      (coslice.toEdge ((coslice (const x : Δ[0] ⟶ E)).map i.op v)).IsCoCartesian p :=
  mem_fullEnhancedSubcategory_obj_iff _ _

/-- Vertices of the coCartesian coslice are coCartesian edges out of `x`. -/
@[simp high]
lemma mem_coCartesianCoslice_obj_zero_iff (v : (coslice (const x : Δ[0] ⟶ E)) _⦋0⦌) :
    v ∈ (coCartesianCoslice p x).obj (Opposite.op ⦋0⦌) ↔ (coslice.toEdge v).IsCoCartesian p :=
  mem_fullEnhancedSubcategory_obj_zero_iff _ _

namespace coCartesianCoslice

/-- Send a coCartesian arrow out of `x` to its image in the base. -/
noncomputable def projection :
    (coCartesianCoslice p x : SSet) ⟶ coslice (const (p.app _ x) : Δ[0] ⟶ B) :=
  (coCartesianCoslice p x).ι ≫ coslice.map (𝟙 Δ[0]) p (by rw [Category.id_comp, const_comp])

@[simp]
lemma projection_app {n : SimplexCategoryᵒᵖ} (v : (coCartesianCoslice p x : SSet).obj n) :
    (projection p x).app _ v =
      (coslice.map (𝟙 Δ[0]) p (by rw [Category.id_comp, const_comp]) :
        coslice (const x : Δ[0] ⟶ E) ⟶ coslice (const (p.app _ x) : Δ[0] ⟶ B)).app _ v.val := by
  rw [projection, NatTrans.comp_app, types_comp_apply]
  rfl

/-- Projecting a diagram of coCartesian arrows postcomposes its cone by `p`. -/
@[simp]
lemma homEquiv_comp_projection_coe {K : SSet.{u}} (a : K ⟶ (coCartesianCoslice p x : SSet)) :
    (coslice.homEquiv (a ≫ projection p x)).val =
      (coslice.homEquiv (a ≫ (coCartesianCoslice p x).ι)).val ≫ p := by
  rw [projection, ← Category.assoc, coslice.homEquiv_comp_map_coe, join.map_id,
    Category.id_comp]

/-- An edge out of `p x` has a coCartesian lift starting at `x`. -/
lemma surjective_projection [CoCartesianFibration p] :
    Function.Surjective ((projection p x).app (Opposite.op ⦋0⦌)) := by
  intro v
  obtain ⟨y, e, he, hv⟩ :=
    CoCartesianFibration.exists_isCoCartesian_lift (p := p) (x := x) (coslice.toEdge v)
  have hc : (coslice.toEdge (coslice.ofEdge e)).IsCoCartesian p :=
    he.of_edge_eq (coslice.toEdge_ofEdge_edge e).symm
  refine ⟨⟨coslice.ofEdge e, (mem_coCartesianCoslice_obj_zero_iff p x _).2 hc⟩, ?_⟩
  simp only [projection_app, coslice.map_ofEdge]
  exact ((coslice.ofEdge_eq_iff _ _).2 hv).trans (coslice.ofEdge_toEdge v)

private lemma liftCone {n : ℕ} (a : (∂Δ[n + 1] : SSet) ⟶ coslice (const x : Δ[0] ⟶ E))
    (b : join Δ[0] Δ[n + 1] ⟶ B)
    (w : (coslice.homEquiv a).val ≫ p = join.map (𝟙 Δ[0]) ∂Δ[n + 1].ι ≫ b)
    (ha : (coslice.toEdge (a.app _ (boundary.vertex n 0))).IsCoCartesian p) :
    ∃ l : join Δ[0] Δ[n + 1] ⟶ E,
      join.map (𝟙 Δ[0]) ∂Δ[n + 1].ι ≫ l = (coslice.homEquiv a).val ∧ l ≫ p = b := by
  let hornIso := join.boundaryConeIso.{u} (n + 1)
  let coneIso := join.stdSimplexIso.{u} 0 (n + 1)
  let hornMap := hornIso.inv ≫ (coslice.homEquiv a).val
  have hedge : hornMap.app _
      (horn.edge (0 + (n + 1) + 1) 0 0 1 (Fin.zero_le _) (by simp)) =
      (coslice.toEdge (a.app _ (boundary.vertex n 0))).edge := by
    rw [← join.boundaryConeIso_initial_edge, ← yonedaEquiv_comp, coslice.toEdge_edge,
      coslice.objEquiv_app_coe]
    simp only [hornMap, hornIso, Category.assoc, Iso.hom_inv_id_assoc]
  -- The horn criterion uses (0 + n) + 2, definitionally 0 + (n + 1) + 1.
  have hι : hornIso.hom ≫ Λ[0 + n + 2, 0].ι =
      join.map (𝟙 Δ[0]) ∂Δ[n + 1].ι ≫ coneIso.hom :=
    join.boundaryConeIso_hom_ι (n + 1)
  have hw : hornMap ≫ p = Λ[0 + n + 2, 0].ι ≫ coneIso.inv ≫ b := by
    rw [← cancel_epi hornIso.hom, reassoc_of% hι]
    simp only [hornMap, Iso.hom_inv_id_assoc, Category.assoc, w]
  obtain ⟨σ, hσ, hp⟩ := ha.exists_lift_horn_zero (n := 0 + n) hornMap hedge _ hw
  refine ⟨coneIso.hom ≫ σ, ?_, by rw [Category.assoc, hp, Iso.hom_inv_id_assoc]⟩
  rw [← Category.assoc, ← hι, Category.assoc, hσ]
  exact hornIso.hom_inv_id_assoc _

/-- For any map `p`, the projection from the coCartesian coslice lifts against every
positive-dimensional boundary inclusion `∂Δ[n + 1] ⟶ Δ[n + 1]`. -/
theorem hasLiftingProperty_boundary_succ (n : ℕ) :
    HasLiftingProperty ∂Δ[n + 1].ι (projection p x) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  let top := a ≫ (coCartesianCoslice p x).ι
  have hw : (coslice.homEquiv top).val ≫ p =
      join.map (𝟙 Δ[0]) ∂Δ[n + 1].ι ≫ (coslice.homEquiv b).val := by
    have h := congrArg (fun F ↦ (coslice.homEquiv F).val) sq.w
    rwa [homEquiv_comp_projection_coe, coslice.homEquiv_comp_coe _ b] at h
  -- A positive-dimensional boundary supplies the initial coCartesian edge of the horn.
  have ha : (coslice.toEdge (top.app _ (boundary.vertex n 0))).IsCoCartesian p :=
    (mem_coCartesianCoslice_obj_zero_iff p x _).1 (a.app _ (boundary.vertex n 0)).property
  obtain ⟨l, hl, hp⟩ := liftCone p x top (coslice.homEquiv b).val hw ha
  have hcone : join.inl _ _ ≫ l = const x := by
    have h := (coslice.homEquiv top).property
    rwa [← hl, join.inl_map_assoc, Category.id_comp] at h
  let filler := coslice.homEquiv.symm ⟨l, hcone⟩
  have htop : CommSq a ∂Δ[n + 1].ι (coCartesianCoslice p x).ι filler := by
    refine ⟨coslice.hom_ext ?_⟩
    rw [coslice.homEquiv_comp_coe _ filler]
    simp only [filler, Equiv.apply_symm_apply, hl, top]
  have : HasLiftingProperty ∂Δ[n + 1].ι (coCartesianCoslice p x).ι :=
    hasLiftingProperty_fullEnhancedSubcategory_ι _ _ fun v ↦
      ⟨⟨v, by rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩, rfl⟩
  refine ⟨⟨{ l := htop.lift, fac_left := htop.fac_left, fac_right := ?_ }⟩⟩
  apply coslice.hom_ext
  rw [homEquiv_comp_projection_coe, htop.fac_right]
  simpa only [filler, Equiv.apply_symm_apply] using hp

/-- The projection on coCartesian arrows out of a fixed vertex is a trivial fibration
exactly when every edge out of its image admits such a lift. -/
theorem rlp_projection_iff_surjective :
    (monomorphisms SSet.{u}).rlp (projection p x) ↔
      Function.Surjective ((projection p x).app (Opposite.op ⦋0⦌)) :=
  rlp_monomorphisms_iff_surjective_of_hasLiftingProperty_boundary_succ
    (hasLiftingProperty_boundary_succ p x)

end coCartesianCoslice

/-- The space of coCartesian lifts of `f` with source `x`. Its simplices are families
of coCartesian arrows in the coslice projecting to the constant family at `f`. -/
noncomputable def coCartesianLifts {t : B _⦋0⦌} (f : Edge (p.app _ x) t) :
    (coCartesianCoslice p x : SSet).Subcomplex :=
  fiber (coCartesianCoslice.projection p x) (coslice.ofEdge f)

/-- A vertex of the coCartesian coslice belongs to the lift space precisely when
its edge maps to the given edge. -/
@[simp]
lemma mem_coCartesianLifts_obj_zero_iff {t : B _⦋0⦌} (f : Edge (p.app _ x) t)
    (v : (coCartesianCoslice p x : SSet) _⦋0⦌) :
    v ∈ (coCartesianLifts p x f).obj (Opposite.op ⦋0⦌) ↔
      ((coslice.toEdge v.val).map p).edge = f.edge := by
  rw [coCartesianLifts, mem_fiber_iff, coCartesianCoslice.projection_app,
    SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id, types_id_apply,
    ← coslice.ofEdge_eq_iff, ← coslice.map_ofEdge, coslice.ofEdge_toEdge]

/-- For a coCartesian fibration, the coCartesian lifts of a fixed edge with a prescribed
source form a weakly contractible Kan complex. -/
theorem kanComplex_and_isWeaklyContractible_coCartesianLifts [CoCartesianFibration p]
    {t : B _⦋0⦌} (f : Edge (p.app _ x) t) :
    KanComplex (coCartesianLifts p x f : SSet) ∧
      IsWeaklyContractible (coCartesianLifts p x f : SSet) := by
  apply (rlp_monomorphisms_iff_kanComplex_and_isWeaklyContractible_of_isTerminal
    stdSimplex.isTerminalObj₀ (stdSimplex.isTerminalObj₀.from _)).mp
  exact (monomorphisms SSet.{u}).rlp.of_isPullback
    (fiber.isPullback (coCartesianCoslice.projection p x) (coslice.ofEdge f))
    ((coCartesianCoslice.rlp_projection_iff_surjective p x).2
      (coCartesianCoslice.surjective_projection p x))

end SSet
