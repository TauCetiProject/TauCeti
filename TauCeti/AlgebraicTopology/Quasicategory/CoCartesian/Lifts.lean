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

The horn criterion used here is the dual of Higher Topos Theory, Remark 2.4.1.4.
-/

public section

open CategoryTheory Limits MorphismProperty Simplicial

universe u

namespace SSet

namespace join

/-- The cone on the boundary of the standard simplex is the horn missing its base. -/
noncomputable def boundaryConeIso (n : ℕ) :
    join Δ[0] (∂Δ[n] : SSet.{u}) ≅ (Λ[0 + n + 1, 0] : SSet) :=
  asIso (Subcomplex.toRange (map (𝟙 Δ[0]) ∂Δ[n].ι)) ≪≫
    Subcomplex.isoOfPreimageEq (stdSimplexIso 0 n) (preimage_range_map_id_boundary_ι n)

/-- The inclusion of the horn is the cone on the boundary inclusion. -/
@[reassoc (attr := simp)]
lemma boundaryConeIso_hom_ι (n : ℕ) :
    (boundaryConeIso.{u} n).hom ≫ Λ[0 + n + 1, 0].ι =
      map (𝟙 Δ[0]) ∂Δ[n].ι ≫ (stdSimplexIso 0 n).hom := by
  rw [boundaryConeIso, Iso.trans_hom, Category.assoc, Subcomplex.isoOfPreimageEq_hom_ι,
    ← Category.assoc, asIso_hom, Subcomplex.toRange_ι]

/-- Coning the first vertex of the boundary gives the initial edge of the horn. -/
lemma boundaryConeIso_initial_edge (n : ℕ) :
    yonedaEquiv ((stdSimplexIso 0 0).inv ≫ map (𝟙 Δ[0]) (yonedaEquiv.symm
      (boundary.vertex n 0)) ≫ (boundaryConeIso.{u} (n + 1)).hom) =
      horn.edge (0 + n + 2) 0 0 1 (Fin.zero_le _) (by simp) := by
  apply Subtype.ext
  change (Λ[0 + (n + 1) + 1, 0].ι.app _ _) = stdSimplex.edge _ 0 1 (Fin.zero_le _)
  rw [← yonedaEquiv_comp, Category.assoc, Category.assoc, boundaryConeIso_hom_ι,
    ← map_comp_assoc, Category.id_comp, yonedaEquiv_symm_comp]
  have h : yonedaEquiv.symm (∂Δ[n + 1].ι.app _ (boundary.vertex n 0)) =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_map]
    exact (boundary.vertex_val n 0).trans (by apply stdSimplex.ext; intro i; fin_cases i; rfl)
  rw [h, ← Category.assoc, ← mkOfSucc_zero_comp_stdSimplexIso_inv,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, yonedaEquiv_map]
  exact stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl

end join

namespace coslice

variable {E B : SSet.{u}} {x y : E _⦋0⦌}

/-- An edge out of `x` determines a vertex of the coslice under `x`. -/
noncomputable def ofEdge (e : Edge x y) : (coslice (const x : Δ[0] ⟶ E)) _⦋0⦌ :=
  objEquiv.symm ⟨_, ((join.coneEdgeEquiv y x).symm e).property.1⟩

/-- The arrow out of the cone point represented by a vertex of the coslice. -/
noncomputable def toEdge (v : (coslice (const x : Δ[0] ⟶ E)) _⦋0⦌) :
    Edge x ((π (const x)).app _ v) :=
  join.coneEdgeEquiv _ _ ⟨(objEquiv v).val, (objEquiv v).property, by
    rw [π_app]
    exact ((Equiv.symm_apply_apply yonedaEquiv _).symm.trans (yonedaEquiv_symm_zero _))⟩

@[simp]
lemma toEdge_ofEdge_edge (e : Edge x y) : (toEdge (ofEdge e)).edge = e.edge := by
  rw [toEdge, join.coneEdgeEquiv_apply_edge]
  simp [ofEdge]

@[simp]
lemma ofEdge_toEdge (v : (coslice (const x : Δ[0] ⟶ E)) _⦋0⦌) :
    ofEdge (toEdge v) = v := by
  apply objEquiv.injective
  simp [ofEdge, toEdge]

/-- Edges with a common source and possibly different targets represent the same
coslice vertex precisely when their underlying simplices agree. -/
lemma ofEdge_eq_iff {z : E _⦋0⦌} (e : Edge x y) (e' : Edge x z) :
    ofEdge e = ofEdge e' ↔ e.edge = e'.edge := by
  constructor
  · intro h
    simpa using congrArg (fun v ↦ (toEdge v).edge) h
  · intro h
    apply objEquiv.injective
    apply Subtype.ext
    simp [ofEdge, h]

/-- The map of coslices sends the vertex of an edge to that of its image. -/
lemma map_ofEdge (p : E ⟶ B) (e : Edge x y) :
    (map (𝟙 Δ[0]) p (by rw [Category.id_comp, const_comp])).app _ (ofEdge e) =
      ofEdge (e.map p) := by
  apply objEquiv.injective
  apply Subtype.ext
  rw [objEquiv_map_app_coe, join.map_id, Category.id_comp]
  simp [ofEdge, yonedaEquiv_symm_comp]

end coslice

variable {E B : SSet.{u}} (p : E ⟶ B) (x : E _⦋0⦌)

/-- The full subcategory of the coslice under `x` on edges coCartesian over `p`. -/
def coCartesianCoslice : (coslice (const x : Δ[0] ⟶ E)).Subcomplex :=
  fullEnhancedSubcategory _ fun v ↦ (coslice.toEdge v).IsCoCartesian p

namespace coCartesianCoslice

/-- Send a coCartesian arrow out of `x` to its image in the base. -/
noncomputable def projection :
    (coCartesianCoslice p x : SSet) ⟶ coslice (const (p.app _ x) : Δ[0] ⟶ B) :=
  (coCartesianCoslice p x).ι ≫ coslice.map (𝟙 Δ[0]) p (by rw [Category.id_comp, const_comp])

/-- An edge out of `p x` has a coCartesian lift starting at `x`. -/
lemma surjective_projection [CoCartesianFibration p] :
    Function.Surjective ((projection p x).app (Opposite.op ⦋0⦌)) := by
  intro v
  obtain ⟨y, e, he, hv⟩ :=
    CoCartesianFibration.exists_isCoCartesian_lift (p := p) (x := x) (coslice.toEdge v)
  have hc : (coslice.toEdge (coslice.ofEdge e)).IsCoCartesian p :=
    he.of_edge_eq (coslice.toEdge_ofEdge_edge e).symm
  refine ⟨⟨coslice.ofEdge e, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hc⟩, ?_⟩
  change (coslice.map (𝟙 Δ[0]) p _).app _ (coslice.ofEdge e) = v
  rw [coslice.map_ofEdge]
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
  have hedge : hornMap.app _ (horn.edge (0 + n + 2) 0 0 1 (Fin.zero_le _) (by simp)) =
      (coslice.toEdge (a.app _ (boundary.vertex n 0))).edge := by
    rw [← join.boundaryConeIso_initial_edge, ← yonedaEquiv_comp, coslice.toEdge,
      join.coneEdgeEquiv_apply_edge, coslice.objEquiv_app_coe]
    simp only [hornMap, hornIso, Category.assoc, Iso.hom_inv_id_assoc]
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

/-- In positive dimensions the boundary already supplies the coCartesian edge
needed to fill the horn. No fibration hypothesis on `p` is required. -/
theorem hasLiftingProperty_boundary_succ (n : ℕ) :
    HasLiftingProperty ∂Δ[n + 1].ι (projection p x) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  let top := a ≫ (coCartesianCoslice p x).ι
  have hw : (coslice.homEquiv top).val ≫ p =
      join.map (𝟙 Δ[0]) ∂Δ[n + 1].ι ≫ (coslice.homEquiv b).val := by
    have h := congrArg (fun F ↦ (coslice.homEquiv F).val) sq.w
    unfold projection at h
    rwa [← Category.assoc, coslice.homEquiv_comp_map_coe, join.map_id,
      Category.id_comp, coslice.homEquiv_comp_coe _ b] at h
  have ha : (coslice.toEdge (top.app _ (boundary.vertex n 0))).IsCoCartesian p :=
    (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (a.app _ (boundary.vertex n 0)).property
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
  rw [projection, ← Category.assoc, htop.fac_right]
  apply coslice.hom_ext
  rw [coslice.homEquiv_comp_map_coe, join.map_id, Category.id_comp]
  simpa only [filler, Equiv.apply_symm_apply] using hp

/-- The projection on coCartesian arrows out of a fixed vertex is a trivial fibration
exactly when every edge out of its image admits such a lift. -/
theorem rlp_projection_iff_surjective :
    (monomorphisms SSet.{u}).rlp (projection p x) ↔
      Function.Surjective ((projection p x).app (Opposite.op ⦋0⦌)) := by
  refine ⟨fun h ↦ exists_app_eq_of_rlp h, fun h ↦ ?_⟩
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  cases n with
  | succ n => exact hasLiftingProperty_boundary_succ p x n
  | zero =>
    rw [boundary_zero]
    refine ⟨fun {a b} sq ↦ ?_⟩
    obtain ⟨v, hv⟩ := h (yonedaEquiv b)
    exact ⟨⟨{ l := yonedaEquiv.symm v
              fac_left := Subcomplex.isInitialBot.hom_ext _ _
              fac_right := by rw [yonedaEquiv_symm_comp, hv, Equiv.symm_apply_apply] }⟩⟩

end coCartesianCoslice

/-- The space of coCartesian lifts of `f` with source `x`. Its simplices are families
of coCartesian arrows in the coslice projecting to the constant family at `f`. -/
noncomputable def coCartesianLifts {t : B _⦋0⦌} (f : Edge (p.app _ x) t) :
    (coCartesianCoslice p x : SSet).Subcomplex :=
  fiber (coCartesianCoslice.projection p x) (coslice.ofEdge f)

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
