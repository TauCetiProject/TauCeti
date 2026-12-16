/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ShapePushout
import TauCeti.AlgebraicTopology.Quasicategory.VertexContraction
import TauCeti.AlgebraicTopology.SimplicialSet.CellAttachment

/-!
# Finite limits and colimits in quasicategories

A quasicategory with an initial vertex and pushouts of spans has colimits of all finite
simplicial diagrams. The proof attaches one nondegenerate simplex at a time, using the colimit
comparison for a pushout of shapes. The induction is on dimension and, within a dimension, on
the number of nondegenerate simplices of that dimension. By reversal, a terminal vertex and
pullbacks of cospans suffice for all finite limits. The empty diagram recovers the initial or
terminal vertex. A pushout under an initial vertex computes a binary coproduct, and a pullback
over a terminal vertex computes a binary product.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 4.4.2.4.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite Simplicial

universe u

namespace SSet

variable {C K : SSet.{u}}

namespace coslice

private lemma exists_isColimit_point [C.Quasicategory] (p : Δ[0] ⟶ C) :
    ∃ c, IsColimit p c := by
  obtain ⟨x, rfl⟩ := yonedaEquiv.symm.surjective p
  let e := cosliceModelIso x
  exact ⟨_, (isColimit_iff _).2 ((isInitialVertex_cosliceModelVertex x).map_iso e.symm)⟩

/-- Every diagram indexed by a standard simplex has a colimit. -/
theorem exists_isColimit_stdSimplex [C.Quasicategory] {n : ℕ} (p : Δ[n] ⟶ C) :
    ∃ c, IsColimit p c := by
  cases n with
  | zero => exact exists_isColimit_point p
  | succ n =>
    let e := join.stdSimplexIso.{u} n 0
    let q := e.hom ≫ p
    let j := (⊥ : (Δ[n] : SSet.{u}).Subcomplex).ι
    have : IsIso (join.inr (⊥ : (Δ[n] : SSet.{u}).Subcomplex) Δ[0]) :=
      join.isIso_inr Subcomplex.not_nonempty_bot
    -- The last vertex inclusion is the join of the empty inclusion with the identity of a point.
    have hv : rightAnodyneExtensions (join.inr (Δ[n] : SSet.{u}) Δ[0]) := by
      rw [← Category.id_comp (join.inr (Δ[n] : SSet.{u}) Δ[0]), ← join.inr_map j (𝟙 _)]
      exact rightAnodyneExtensions.comp_mem _ _ (MorphismProperty.of_isIso _ _)
        (join.rightAnodyneExtensions_map_id_stdSimplex_zero j)
    have hr := rlp_map_of_rightAnodyneExtensions q hv
    obtain ⟨c, hc⟩ := exists_isColimit_point (join.inr _ _ ≫ q)
    obtain ⟨d, hd⟩ := exists_app_eq_of_rlp hr c
    refine (exists_isColimit_iff_of_isIso (p := p) e.hom (𝟙 C) (by simp [q])).1 ⟨d, ?_⟩
    exact (isColimit_iff _).2 ((isInitialVertex_app_iff_of_rlp_monomorphisms hr d).1
      (hd ▸ (isColimit_iff _).1 hc))

/-- A cocone on a span from an initial vertex is a pushout cocone exactly when its restriction to
the two targets is a binary coproduct cocone. -/
theorem isColimit_iff_isColimit_coprod_targets_of_isInitialVertex
    {s : (Λ[2, 0] : SSet.{u}) ⟶ C}
    (hs : C.IsInitialVertex (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ s)))
    (c : (coslice s) _⦋0⦌) :
    IsColimit s c ↔ IsColimit (horn₂₀.ιTargets ≫ s)
      ((map (p := s) (q := horn₂₀.ιTargets ≫ s) horn₂₀.ιTargets (𝟙 C) (by simp)).app _ c) := by
  rw [isColimit_iff, isColimit_iff,
    isInitialVertex_app_iff_of_rlp_monomorphisms (rlp_map_coprod_targets_of_isInitialVertex hs)]

variable [C.Quasicategory]
  (hpush : ∀ q : (Λ[2, 0] : SSet.{u}) ⟶ C, ∃ c, IsColimit q c)
  (hinitial : ∃ x, C.IsInitialVertex x)

include hpush in
private lemma exists_isColimit_of_cellAttachment {B : SSet.{u}} {n : ℕ}
    {f : (∂Δ[n] : SSet.{u}) ⟶ B} {r : B ⟶ K} {b : Δ[n] ⟶ K}
    (sq : IsPushout f ∂Δ[n].ι r b) (p : K ⟶ C)
    (hB : ∃ c, IsColimit (r ≫ p) c) (hA : ∃ c, IsColimit (∂Δ[n].ι ≫ b ≫ p) c) :
    ∃ c, IsColimit p c := by
  obtain ⟨cB, hcB⟩ := hB
  obtain ⟨cA, hcA⟩ := hA
  obtain ⟨cΔ, hcΔ⟩ := exists_isColimit_stdSimplex (b ≫ p)
  obtain ⟨F, -, -, -, hF⟩ := exists_isColimit_iff_of_isPushout_boundary sq p hcB hcΔ hcA
  exact hF.2 (hpush F.pointSpan)

include hinitial hpush in
private theorem exists_isColimit_of_dimension (d : ℕ) :
    ∀ {K : SSet.{u}} [K.Finite] [K.HasDimensionLT d] (p : K ⟶ C), ∃ c, IsColimit p c := by
  induction d with
  | zero =>
    intro K _ hK p
    exact (exists_isColimit_iff_exists_isInitialVertex p
      ((K.notNonempty_iff_hasDimensionLT_zero).2 hK)).2 hinitial
  | succ n ih =>
    suffices ∀ (m : ℕ) {K : SSet.{u}} [K.Finite] [K.HasDimensionLT (n + 1)]
        (p : K ⟶ C), Nat.card (K.nonDegenerate n) = m → ∃ c, IsColimit p c from
      fun {K} _ _ p ↦ this _ p rfl
    intro m
    induction m using Nat.strong_induction_on with
    | ind m hm =>
      intro K _ _ p hp
      by_cases hn : Nonempty (K.nonDegenerate n)
      · obtain ⟨x⟩ := hn
        have hx : IsMax (N.mk x.val x.property) := by
          rw [isMax_iff_forall_not_lt]
          intro y hy
          exact (Nat.not_lt_of_ge (K.dim_le_of_nonDegenerate ⟨_, y.nonDegenerate⟩ n))
            (N.dim_lt_of_lt hy)
        obtain ⟨A, f, sq, hcard⟩ := exists_isPushout_boundary_of_isMax_card_lt x hx
        rw [hp] at hcard
        exact exists_isColimit_of_cellAttachment hpush sq p (hm _ hcard (A.ι ≫ p) rfl)
          (ih (∂Δ[n].ι ≫ yonedaEquiv.symm x.val ≫ p))
      · have : K.HasDimensionLT n := by
          refine ⟨fun i hi ↦ ?_⟩
          rcases hi.eq_or_lt with rfl | hi
          · exact Set.eq_univ_of_forall fun x ↦
              (K.mem_degenerate_iff_notMem_nonDegenerate x).2 (fun hx ↦ hn ⟨⟨x, hx⟩⟩)
          · exact K.degenerate_eq_univ_of_hasDimensionLT (n + 1) i hi
        exact ih p

include hpush hinitial in
/-- A quasicategory with an initial vertex and pushouts has colimits of all finite simplicial
diagrams. A pushout is the colimit of a span indexed by `Λ[2, 0]`. -/
theorem exists_isColimit_of_finite [K.Finite] (p : K ⟶ C) :
    ∃ c, IsColimit p c := by
  obtain ⟨d, _⟩ := K.hasDimensionLT_of_finite
  exact exists_isColimit_of_dimension hpush hinitial d p

end coslice

namespace horn₂₂

/-- The inclusion of the two sources `0` and `1` of the cospan `Λ[2, 2]`. -/
noncomputable def ιSources : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ (Λ[2, 2] : SSet.{u}) :=
  coprod.desc (stdSimplex.δ 1 ≫ ι₀₂) (stdSimplex.δ 1 ≫ ι₁₂)

@[reassoc (attr := simp)]
lemma inl_ιSources : coprod.inl ≫ ιSources.{u} = stdSimplex.δ 1 ≫ ι₀₂ :=
  coprod.inl_desc _ _

@[reassoc (attr := simp)]
lemma inr_ιSources : coprod.inr ≫ ιSources.{u} = stdSimplex.δ 1 ≫ ι₁₂ :=
  coprod.inr_desc _ _

end horn₂₂

namespace slice

/-- Every diagram in a quasicategory indexed by a standard simplex has a limit. -/
theorem exists_isLimit_stdSimplex [C.Quasicategory] {n : ℕ} (p : Δ[n] ⟶ C) :
    ∃ c, IsLimit p c := by
  let e := stdSimplex.opIso.{u} ⦋n⦌
  apply (exists_isLimit_iff_exists_isColimit_op p).2
  exact (coslice.exists_isColimit_iff_of_isIso e.inv (𝟙 C.op) (by simp)).1
    (coslice.exists_isColimit_stdSimplex (e.inv ≫ opFunctor.map p))

private lemma isLimit_op_iff_isLimit_op_coprod_targets_of_isTerminalVertex
    {s : (Λ[2, 0] : SSet.{u}) ⟶ C}
    (hs : C.op.IsTerminalVertex (opObjEquiv.symm
      (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ s))))
    (c : (slice (opFunctor.map s)) _⦋0⦌) :
    IsLimit (opFunctor.map s) c ↔ IsLimit (opFunctor.map (horn₂₀.ιTargets ≫ s))
      ((map (opFunctor.map horn₂₀.ιTargets) (𝟙 C.op) (by simp)).app _ c) := by
  let d : (coslice s) _⦋0⦌ := (coslice.opSliceIso s).inv.app _
    ((slice (opFunctor.map s)).opObjEquiv.symm c)
  have hd : (slice (opFunctor.map s)).opObjEquiv ((coslice.opSliceIso s).hom.app _ d) = c := by
    simp [d]
  have h₁ := coslice.isColimit_iff_isLimit_op d
  have h₂ := coslice.isColimit_map_iff_isLimit_op (p := s) (q := horn₂₀.ιTargets ≫ s)
    horn₂₀.ιTargets (𝟙 C) (by simp) (i' := opFunctor.map horn₂₀.ιTargets) (g' := 𝟙 C.op) rfl
    (by simp) d
  rw [hd] at h₁ h₂
  exact h₁.symm.trans ((coslice.isColimit_iff_isColimit_coprod_targets_of_isInitialVertex
    ((isInitialVertex_iff_isTerminalVertex_op _).2 hs) d).trans h₂)

private lemma op_horn₂₀_face_vertex
    (i : Fin 2) (j : Fin 3) (hj : j ≠ 0) (i' : Fin 2) (j' : Fin 3) (hj' : j' ≠ 2)
    (h : SimplexCategory.δ i ≫ SimplexCategory.δ j =
      SimplexCategory.rev.map (SimplexCategory.δ i' ≫ SimplexCategory.δ j')) :
    (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ i ≫ horn.ι 0 j hj) =
      stdSimplex.δ i' ≫ horn.ι 2 j' hj' ≫ (horn.opIso 2 0).inv := by
  -- The reversal of the horn `Λ[2, 0]` is the horn `Λ[2, 2]`, as `(0 : Fin 3).rev = 2`.
  have hι : (horn.opIso.{u} 2 0).inv ≫ opFunctor.map Λ[2, 0].ι =
      Λ[2, 2].ι ≫ (stdSimplex.opIso ⦋2⦌).inv :=
    horn.opIso_inv_opFunctor_map_ι 2 0
  apply (cancel_mono (opFunctor.map Λ[2, 0].ι)).1
  simp only [Category.assoc, ← Functor.map_comp, horn.ι_ι, hι, horn.ι_ι_assoc,
    CosimplicialObject.δ]
  rw [← Category.assoc, ← Functor.map_comp, stdSimplex.map_comp_opIso_inv, h]

/-- Reversal exchanges the vertices `0` and `2` and fixes the vertex `1`, so it carries the two
targets of the span `Λ[2, 0]` to the two sources of the cospan `Λ[2, 2]`, in swapped order. -/
private lemma coprodComparison_comp_opFunctor_map_ιTargets :
    ((coprod.braiding (Δ[0] : SSet.{u}) Δ[0]).hom ≫
      coprod.map (stdSimplex.opIso ⦋0⦌).inv (stdSimplex.opIso ⦋0⦌).inv ≫
        coprodComparison opFunctor (Δ[0] : SSet.{u}) Δ[0]) ≫ opFunctor.map horn₂₀.ιTargets =
      horn₂₂.ιSources ≫ (horn.opIso 2 0).inv := by
  apply coprod.hom_ext
  · simpa only [Category.assoc, coprod.braiding_hom, coprod.inl_desc_assoc, coprod.inr_map_assoc,
      inr_coprodComparison_assoc, ← Functor.map_comp, horn₂₀.inr_ιTargets,
      horn₂₂.inl_ιSources_assoc] using
        op_horn₂₀_face_vertex 0 1 (by decide) 1 1 (by decide) (by decide)
  · simpa only [Category.assoc, coprod.braiding_hom, coprod.inr_desc_assoc, coprod.inl_map_assoc,
      inl_coprodComparison_assoc, ← Functor.map_comp, horn₂₀.inl_ιTargets,
      horn₂₂.inr_ιSources_assoc] using
        op_horn₂₀_face_vertex 0 2 (by decide) 1 0 (by decide) (by decide)

/-- If the source `0` of the cospan `q` is a terminal vertex of `C`, then the source of the
corresponding span `s` in `Cᵒᵖ` is a terminal vertex of `Cᵒᵖᵒᵖ`. -/
private lemma isTerminalVertex_op_op_of_isTerminalVertex {q : (Λ[2, 2] : SSet.{u}) ⟶ C}
    {s : (Λ[2, 0] : SSet.{u}) ⟶ C.op}
    (hs : (horn.opIso 2 0).hom ≫ q ≫ (opFunctorCompOpFunctorIso.app C).inv = opFunctor.map s)
    (hq : C.IsTerminalVertex (yonedaEquiv (stdSimplex.δ 0 ≫ horn₂₂.ι₀₂ ≫ q))) :
    C.op.op.IsTerminalVertex
      (opObjEquiv.symm (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ s))) := by
  rw [← Category.assoc]
  let E : C.op.op ≅ C := opFunctorCompOpFunctorIso.app C
  let v : Δ[0] ⟶ (Λ[2, 0] : SSet.{u}) := stdSimplex.δ 1 ≫ horn₂₀.ι₀₁
  have hv : (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map v =
      stdSimplex.δ 0 ≫ horn₂₂.ι₀₂ ≫ (horn.opIso 2 0).inv :=
    op_horn₂₀_face_vertex 1 2 (by decide) 0 1 (by decide) (by decide)
  have hw : (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map (v ≫ s) ≫ E.hom =
      stdSimplex.δ 0 ≫ horn₂₂.ι₀₂ ≫ q := by
    simp only [Functor.map_comp, ← Category.assoc, hv, ← hs]
    simp [E]
  -- The vertex of `C` at the source of the cospan `q` is the image under `E` of the vertex of
  -- `Cᵒᵖᵒᵖ` at the source of the span `s`.
  have hvertex := yonedaEquiv_comp
    (yonedaEquiv.symm (opObjEquiv.symm (yonedaEquiv (v ≫ s)))) E.hom
  rw [Equiv.apply_symm_apply, ← stdSimplex.opIso_inv_comp_opFunctor_map_yonedaEquiv_symm,
    Equiv.symm_apply_apply, Category.assoc, hw] at hvertex
  exact (isTerminalVertex_iff_of_iso E _).1 (hvertex ▸ hq)

/-- A cone on a cospan over a terminal vertex is a pullback cone exactly when its restriction to
the two sources is a binary product cone. -/
theorem isLimit_iff_isLimit_coprod_sources_of_isTerminalVertex
    {q : (Λ[2, 2] : SSet.{u}) ⟶ C}
    (hq : C.IsTerminalVertex (yonedaEquiv (stdSimplex.δ 0 ≫ horn₂₂.ι₀₂ ≫ q)))
    (c : (slice q) _⦋0⦌) :
    IsLimit q c ↔
      IsLimit (horn₂₂.ιSources ≫ q) ((map horn₂₂.ιSources (𝟙 C) (by simp)).app _ c) := by
  let e : (Λ[2, 0] : SSet.{u}).op ≅ (Λ[2, 2] : SSet.{u}) := horn.opIso 2 0
  let E : C.op.op ≅ C := opFunctorCompOpFunctorIso.app C
  let s : (Λ[2, 0] : SSet.{u}) ⟶ C.op := opFunctor.preimage (e.hom ≫ q ≫ E.inv)
  have hs : e.hom ≫ q ≫ E.inv = opFunctor.map s := (Functor.map_preimage _ _).symm
  let e₀ := stdSimplex.opIso.{u} ⦋0⦌
  let k := (coprod.braiding (Δ[0] : SSet.{u}) Δ[0]).hom ≫
    coprod.map e₀.inv e₀.inv ≫ coprodComparison opFunctor (Δ[0] : SSet.{u}) Δ[0]
  have hk : k ≫ opFunctor.map horn₂₀.ιTargets = horn₂₂.ιSources ≫ e.inv :=
    coprodComparison_comp_opFunctor_map_ιTargets
  let d := (map e.hom E.inv hs).app _ c
  have h := isLimit_op_iff_isLimit_op_coprod_targets_of_isTerminalVertex
    (isTerminalVertex_op_op_of_isTerminalVertex hs hq) d
  have hr : k ≫ opFunctor.map (horn₂₀.ιTargets ≫ s) ≫ E.hom = horn₂₂.ιSources ≫ q := by
    rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, hk, ← hs]
    simp [e, E]
  have hm :
      map (opFunctor.map horn₂₀.ιTargets) (𝟙 _) (by simp) ≫ map k E.hom hr =
        map e.inv E.hom (p := opFunctor.map s) (q := q) (by simp [← hs]) ≫
          map horn₂₂.ιSources (𝟙 C) (by simp) := by
    simp [map_comp, hk]
  have hc : (map e.inv E.hom (by simp [← hs])).app _ d = c := by
    simp [d, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
  refine (isLimit_map_iff_of_isIso e.hom E.inv hs c).symm.trans (h.trans ?_)
  rw [← isLimit_map_iff_of_isIso k E.hom hr, ← ConcreteCategory.comp_apply,
    ← NatTrans.comp_app, hm, NatTrans.comp_app, ConcreteCategory.comp_apply, hc]

/-- A quasicategory with a terminal vertex and pullbacks has limits of all finite simplicial
diagrams. A pullback is the limit of a cospan indexed by `Λ[2, 2]`. -/
theorem exists_isLimit_of_finite [C.Quasicategory]
    (hpull : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsLimit q c)
    (hterminal : ∃ x, C.IsTerminalVertex x) [K.Finite] (p : K ⟶ C) :
    ∃ c, IsLimit p c := by
  have hi : ∃ x, C.op.IsInitialVertex x := by
    obtain ⟨x, hx⟩ := hterminal
    exact ⟨opObjEquiv.symm x, (isInitialVertex_op_iff x).2 hx⟩
  have hpush (q : (Λ[2, 0] : SSet.{u}) ⟶ C.op) : ∃ c, coslice.IsColimit q c := by
    let e := horn.opIsoLast.{u} 2
    let r := opFunctor.preimage (e.hom ≫ q)
    have h := (exists_isLimit_iff_exists_isColimit_op r).1 (hpull r)
    have hr : opFunctor.map r = e.hom ≫ q := Functor.map_preimage _ _
    rw [hr] at h
    exact (coslice.exists_isColimit_iff_of_isIso (p := q) (q := e.hom ≫ q)
      e.hom (𝟙 C.op) (by simp)).1 h
  exact (exists_isLimit_iff_exists_isColimit_op p).2
    (coslice.exists_isColimit_of_finite hpush hi (opFunctor.map p))

end slice

end SSet
