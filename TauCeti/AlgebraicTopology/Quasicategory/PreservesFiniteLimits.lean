/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.Stable
import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Finite
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ShapePushout
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.Slice

/-!
# Maps preserving finite limits and colimits

A map `F : C ⟶ D` of simplicial sets *preserves finite limits* (`SSet.PreservesFiniteLimits`) if it
sends limit cones over diagrams indexed by finite simplicial sets to limit cones, and dually it
*preserves finite colimits* (`SSet.PreservesFiniteColimits`). For quasicategories these properties
are detected by the simplest shapes: if `C` has an initial vertex and pushouts, `F` preserves finite
colimits exactly when it preserves initial vertices and pushout squares
(`SSet.preservesFiniteColimits_iff`), and dually (`SSet.preservesFiniteLimits_iff`).

In a stable quasicategory the initial and the terminal vertices agree, and so do the pushout and
the pullback squares. Hence **a map of stable quasicategories preserves finite limits exactly when
it preserves finite colimits**
(`SSet.IsStable.preservesFiniteLimits_iff_preservesFiniteColimits`). Such maps are called *exact*.

## Proof

By induction over the cells of the indexing simplicial set
(`SSet.finite_induction_cellAttachment`), every diagram has a colimit cocone which `F` preserves;
by uniqueness, `F` then preserves all colimit cocones. Every map preserves colimits indexed by
`Δ[n]`, which are detected by the edge at the last vertex. When a simplex is attached, the colimit
is the pushout of the span of the colimits of the pieces (HTT Proposition 4.4.2.2), and `F` sends
the comparison span computing it to one for the image diagram
(`SSet.coslice.ComparisonSpan.map`).

## References

* J. Lurie, *Higher Algebra*, Proposition 1.1.4.1.
* J. Lurie, *Higher Topos Theory*, Proposition 4.4.2.2 and Corollaries 4.4.2.4 and 4.4.2.5.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory Simplicial

namespace SSet

variable {C D E : SSet.{u}}

/-- A map `F : C ⟶ D` *preserves finite limits* if pushing cones forward along `F` sends limit
cones over diagrams indexed by finite simplicial sets to limit cones. -/
class PreservesFiniteLimits (F : C ⟶ D) : Prop where
  isLimit_map ⦃K : SSet.{u}⦄ [K.Finite] ⦃p : K ⟶ C⦄ ⦃q : K ⟶ D⦄ (h : 𝟙 _ ≫ p ≫ F = q)
    ⦃c : (slice p) _⦋0⦌⦄ (hc : slice.IsLimit p c) :
    slice.IsLimit q ((slice.map (𝟙 _) F h).app _ c)

/-- A map `F : C ⟶ D` *preserves finite colimits* if pushing cocones forward along `F` sends
colimit cocones under diagrams indexed by finite simplicial sets to colimit cocones. -/
class PreservesFiniteColimits (F : C ⟶ D) : Prop where
  isColimit_map ⦃K : SSet.{u}⦄ [K.Finite] ⦃p : K ⟶ C⦄ ⦃q : K ⟶ D⦄ (h : 𝟙 _ ≫ p ≫ F = q)
    ⦃c : (coslice p) _⦋0⦌⦄ (hc : coslice.IsColimit p c) :
    coslice.IsColimit q ((coslice.map (𝟙 _) F h).app _ c)

namespace coslice

variable {K : SSet.{u}} (F : C ⟶ D)

/-- The diagram `p` has a colimit cocone which `F` preserves. -/
private def HasPreservedColimit (p : K ⟶ C) : Prop :=
  ∃ c, IsColimit p c ∧ IsColimit (p ≫ F) ((map (𝟙 _) F (Category.id_comp _)).app _ c)

variable {F}

/-- If `F` preserves one colimit cocone under `p`, it preserves all of them, since colimit cocones
are unique up to equivalence. -/
private lemma HasPreservedColimit.isColimit_map [Quasicategory D] {p : K ⟶ C}
    (hp : HasPreservedColimit F p) {q : K ⟶ D} (h : 𝟙 _ ≫ p ≫ F = q) {c : (coslice p) _⦋0⦌}
    (hc : IsColimit p c) : IsColimit q ((map (𝟙 _) F h).app _ c) := by
  obtain rfl : p ≫ F = q := by simpa using h
  obtain ⟨c₀, hc₀, hF⟩ := hp
  obtain ⟨e⟩ := hc₀.nonempty_edge c
  exact (isColimit_iff _).2 (((hc₀.isEquivalence hc e).map
    (map (𝟙 _) F h)).isInitialVertex_iff.1 ((isColimit_iff _).1 hF))

/-- Every map preserves colimits of diagrams indexed by a standard simplex: they are detected by the
edge at the last vertex. -/
private lemma hasPreservedColimit_stdSimplex [Quasicategory C] [Quasicategory D] {n : ℕ}
    (p : Δ[n] ⟶ C) : HasPreservedColimit F p := by
  obtain ⟨c, hc⟩ := exists_isColimit_stdSimplex p
  have hn := stdSimplex.isTerminalVertex_last.{u} n
  refine ⟨c, hc, (hn.isColimit_iff_isEquivalence_edge _).2 ?_⟩
  refine (Edge.isEquivalence_iff_of_edge_eq (edge_map_app _ _ _ _ _)).2
    (((hn.isColimit_iff_isEquivalence_edge c).1 hc).map F)

/-- Preserved colimits pass to pushouts of shapes when `F` preserves pushouts. -/
private lemma hasPreservedColimit_of_isPushout [Quasicategory C] [Quasicategory D]
    (hF : ∀ s : (Λ[2, 0] : SSet.{u}) ⟶ C, HasPreservedColimit F s) {A B L : SSet.{u}}
    {t : A ⟶ B} {l : A ⟶ L} {r : B ⟶ K} {b : L ⟶ K} [Mono l] (sq : IsPushout t l r b) (p : K ⟶ C)
    (hB : HasPreservedColimit F (r ≫ p)) (hL : HasPreservedColimit F (b ≫ p))
    (hA : HasPreservedColimit F (l ≫ b ≫ p)) : HasPreservedColimit F p := by
  obtain ⟨cB, hcB, -⟩ := id hB
  obtain ⟨cL, hcL, -⟩ := id hL
  obtain ⟨cA, hcA, -⟩ := id hA
  obtain ⟨S, rfl, rfl, rfl⟩ := ComparisonSpan.exists_of_isColimit sq p cB cL hcA
  obtain ⟨c, hc, hFc⟩ := hF S.pointSpan
  obtain ⟨w, rfl⟩ := app_surjective_of_rlp_monomorphisms S.rlp_toCoslicePointSpan _ c
  refine ⟨S.toCoslice.app _ w, (S.isColimit_toCoslice_iff hcB hcL hcA w).2 hc, ?_⟩
  -- The images of the three colimit cocones form a comparison span for `p ≫ F`.
  have h := ((S.map F).isColimit_toCoslice_iff
    (by rw [S.map_coconeLeft]; exact hB.isColimit_map _ hcB)
    (by rw [S.map_coconeRight]; exact hL.isColimit_map _ hcL)
    (by
      have := hA.isColimit_map (q := l ≫ b ≫ p ≫ F) (by simp) hcA
      rwa [← yonedaEquiv_comp, Category.assoc, Category.assoc, ← ComparisonSpan.map_span] at this)
    ((S.mapCocones F).app _ w))
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, S.mapCocones_toCoslice,
    S.mapCocones_toCoslicePointSpan, NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h
  exact h.2 ((HasPreservedColimit.isColimit_map ⟨_, hc, hFc⟩) _ hc)

/-- A map of quasicategories preserving pushouts and initial vertices preserves all finite
colimits. -/
private lemma hasPreservedColimit_of_finite [Quasicategory C] [Quasicategory D]
    (hF : ∀ s : (Λ[2, 0] : SSet.{u}) ⟶ C, HasPreservedColimit F s)
    (h₀ : ∃ x, C.IsInitialVertex x ∧ D.IsInitialVertex (F.app _ x)) [K.Finite] (p : K ⟶ C) :
    HasPreservedColimit F p := by
  refine finite_induction_cellAttachment (P := fun _ p ↦ HasPreservedColimit F p)
    (fun K p hK ↦ ?_) (fun _ _ _ _ _ _ sq p hB hA ↦ hasPreservedColimit_of_isPushout hF sq p hB
      (hasPreservedColimit_stdSimplex _) hA) p
  have := isIso_π p hK
  obtain ⟨x, hx, hFx⟩ := h₀
  obtain ⟨c, rfl⟩ : ∃ c, (π p).app _ c = x := ⟨(inv (π p)).app _ x, by simp⟩
  refine ⟨c, (isColimit_iff_isInitialVertex_π p hK c).2 hx,
    (isColimit_iff_isInitialVertex_π _ hK _).2 ?_⟩
  rwa [← NatTrans.comp_app_apply, map_π, NatTrans.comp_app_apply]

end coslice

namespace PreservesFiniteColimits

variable (F : C ⟶ D)

/-- A map preserving all colimits indexed by simplicial sets of its universe preserves finite
colimits. -/
instance of_preservesColimitsOfSize [PreservesColimitsOfSize.{u, u} F] :
    PreservesFiniteColimits F where
  isColimit_map _ _ _ _ h _ hc := (preservesColimitsOfSize_iff_forall_isColimit_map F).1 ‹_› h hc

/-- A map preserving finite colimits preserves initial vertices, the colimits of empty diagrams. -/
lemma isInitialVertex_map [PreservesFiniteColimits F] {x : C _⦋0⦌} (hx : C.IsInitialVertex x) :
    D.IsInitialVertex (F.app _ x) := by
  have hK : ¬ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).Nonempty := by simp
  let p := (isInitialOfNotNonempty hK).to C
  have := coslice.isIso_π p hK
  obtain ⟨c, rfl⟩ : ∃ c, (coslice.π p).app _ c = x := ⟨(inv (coslice.π p)).app _ x, by simp⟩
  have hc := isColimit_map (F := F) rfl ((coslice.isColimit_iff_isInitialVertex_π p hK c).2 hx)
  rwa [coslice.isColimit_iff_isInitialVertex_π _ hK, ← NatTrans.comp_app_apply, coslice.map_π,
    NatTrans.comp_app_apply] at hc

variable {F} in
/-- A map preserving finite colimits preserves pushout squares. -/
lemma isPushoutSquare_comp [PreservesFiniteColimits F] {σ : Δ[1] ⊗ Δ[1] ⟶ C}
    (hσ : IsPushoutSquare σ) : IsPushoutSquare (σ ≫ F) :=
  (isPushoutSquare_comp_iff_isColimit σ F).2 (isColimit_map _ ((isPushoutSquare_iff σ).1 hσ))

end PreservesFiniteColimits

/-- **A map preserving initial vertices and pushout squares preserves finite colimits**, when its
source has an initial vertex and pushouts. -/
theorem preservesFiniteColimits_iff [Quasicategory C] [Quasicategory D] (F : C ⟶ D)
    (hpush : ∀ q : (Λ[2, 0] : SSet.{u}) ⟶ C, ∃ c, coslice.IsColimit q c)
    (hinitial : ∃ x, C.IsInitialVertex x) :
    PreservesFiniteColimits F ↔ (∀ x, C.IsInitialVertex x → D.IsInitialVertex (F.app _ x)) ∧
      ∀ σ, IsPushoutSquare σ → IsPushoutSquare (σ ≫ F) := by
  refine ⟨fun _ ↦ ⟨fun _ ↦ PreservesFiniteColimits.isInitialVertex_map F,
    fun _ ↦ PreservesFiniteColimits.isPushoutSquare_comp⟩, fun ⟨h₀, hF⟩ ↦ ⟨fun K _ p q h c hc ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := hinitial
  refine (coslice.hasPreservedColimit_of_finite (fun s ↦ ?_) ⟨x, hx, h₀ x hx⟩ p).isColimit_map h hc
  obtain ⟨c, hc⟩ := hpush s
  obtain ⟨σ, rfl, hσ⟩ := exists_isPushoutSquare_of_isColimit hc
  exact ⟨_, (isPushoutSquare_iff σ).1 hσ, (isPushoutSquare_comp_iff_isColimit σ F).1 (hF σ hσ)⟩

/-! ### Duality -/

namespace PreservesFiniteLimits

/-- A composite of maps preserving finite limits preserves finite limits. -/
instance comp (F : C ⟶ D) (G : D ⟶ E) [PreservesFiniteLimits F] [PreservesFiniteLimits G] :
    PreservesFiniteLimits (F ≫ G) where
  isLimit_map _ _ p q h c hc := by
    have := isLimit_map (F := G) (q := q) (by simpa using h) (isLimit_map (F := F) rfl hc)
    rwa [← NatTrans.comp_app_apply, slice.map_comp] at this

/-- A map preserving all limits indexed by simplicial sets of its universe preserves finite
limits. -/
instance of_preservesLimitsOfSize (F : C ⟶ D) [PreservesLimitsOfSize.{u, u} F] :
    PreservesFiniteLimits F where
  isLimit_map _ _ _ _ h _ hc := (preservesLimitsOfSize_iff_forall_isLimit_map F).1 ‹_› h hc

/-- An isomorphism preserves finite limits. -/
instance of_isIso (F : C ⟶ D) [IsIso F] : PreservesFiniteLimits F where
  isLimit_map _ _ _ _ h c hc := (slice.isLimit_map_iff_of_isIso (𝟙 _) F h c).2 hc

end PreservesFiniteLimits

/-- The opposite of a map preserves finite limits exactly when the map preserves finite colimits. -/
@[simp]
theorem preservesFiniteLimits_op_iff (F : C ⟶ D) :
    PreservesFiniteLimits (opFunctor.map F) ↔ PreservesFiniteColimits F := by
  refine ⟨fun _ ↦ ⟨fun K _ p q h c hc ↦ ?_⟩, fun _ ↦ ⟨fun K _ p q h c hc ↦ ?_⟩⟩
  · rw [coslice.isColimit_map_iff_isLimit_op (𝟙 _) F h (CategoryTheory.Functor.map_id _ _) rfl]
    exact PreservesFiniteLimits.isLimit_map _ ((coslice.isColimit_iff_isLimit_op c).1 hc)
  · -- Up to the isomorphism `Kᵒᵖᵒᵖ ≅ K`, the diagram `p` is the opposite of a diagram `p₀` in `C`.
    let f : K.op.op ≅ K := opFunctorCompOpFunctorIso.app K
    let p₀ : K.op ⟶ C := opFunctor.preimage (f.hom ≫ p)
    have hp₀ : f.hom ≫ p ≫ 𝟙 _ = opFunctor.map p₀ := by simp [p₀]
    let v := (slice.map f.hom (𝟙 _) hp₀).app _ c
    have hv : slice.IsLimit (opFunctor.map p₀) v :=
      (slice.isLimit_map_iff_of_isIso f.hom (𝟙 _) hp₀ c).2 hc
    let c₀ : (coslice p₀) _⦋0⦌ :=
      (coslice.opSliceIso p₀).inv.app _ ((slice (opFunctor.map p₀)).opObjEquiv.symm v)
    have hc₀ : coslice.IsColimit p₀ c₀ :=
      (coslice.isColimit_iff_isLimit_op c₀).2 (by simpa [c₀] using hv)
    have hF := (coslice.isColimit_map_iff_isLimit_op (𝟙 _) F rfl
      (CategoryTheory.Functor.map_id _ _) rfl c₀).1 (PreservesFiniteColimits.isColimit_map rfl hc₀)
    simp only [c₀, Iso.inv_hom_id_app_apply, Equiv.apply_symm_apply] at hF
    exact (slice.isLimit_map_map_iff f.hom (opFunctor.map F) hp₀ h (by simp) c).1 hF

/-- The opposite of a map preserves finite colimits exactly when the map preserves finite limits. -/
@[simp]
theorem preservesFiniteColimits_op_iff (F : C ⟶ D) :
    PreservesFiniteColimits (opFunctor.map F) ↔ PreservesFiniteLimits F := by
  rw [← preservesFiniteLimits_op_iff]
  -- The double opposite of `F` is `F`, up to the isomorphisms `Cᵒᵖᵒᵖ ≅ C` and `Dᵒᵖᵒᵖ ≅ D`.
  let eC : C.op.op ≅ C := opFunctorCompOpFunctorIso.app C
  let eD : D.op.op ≅ D := opFunctorCompOpFunctorIso.app D
  have hF : opFunctor.map (opFunctor.map F) = eC.hom ≫ F ≫ eD.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    -- The source functor `opFunctor ⋙ opFunctor` of this naturality square sends `F` to
    -- `opFunctor.map (opFunctor.map F)` by definition.
    exact opFunctorCompOpFunctorIso.hom.naturality F
  have hF' : F = eC.inv ≫ opFunctor.map (opFunctor.map F) ≫ eD.hom := by simp [hF]
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [hF']
    infer_instance
  · rw [hF]
    infer_instance

/-- **A map preserving terminal vertices and pullback squares preserves finite limits**, when its
source has a terminal vertex and pullbacks. -/
theorem preservesFiniteLimits_iff [Quasicategory C] [Quasicategory D] (F : C ⟶ D)
    (hpull : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c)
    (hterminal : ∃ x, C.IsTerminalVertex x) :
    PreservesFiniteLimits F ↔ (∀ x, C.IsTerminalVertex x → D.IsTerminalVertex (F.app _ x)) ∧
      ∀ σ, IsPullbackSquare σ → IsPullbackSquare (σ ≫ F) := by
  rw [← preservesFiniteColimits_op_iff,
    preservesFiniteColimits_iff _ (slice.exists_isColimit_span_op hpull)
      (hterminal.imp' opObjEquiv.symm fun x ↦ (isInitialVertex_op_iff x).2)]
  -- Vertices and squares of `Cᵒᵖ` are the opposites of those of `C`.
  let e := prodStdSimplex.opIso.{u} 1 1
  have he : Function.Surjective fun σ : Δ[1] ⊗ Δ[1] ⟶ C ↦ e.inv ≫ opFunctor.map σ :=
    fun τ ↦ ⟨opFunctor.preimage (e.hom ≫ τ), by simp⟩
  refine and_congr (opObjEquiv.symm.surjective.forall.trans (forall_congr' fun x ↦
    imp_congr (isInitialVertex_op_iff x) (isInitialVertex_op_iff (F.app _ x))))
    (he.forall.trans (forall_congr' fun σ ↦ ?_))
  rw [square.isPullbackSquare_iff_isPushoutSquare_op σ,
    square.isPullbackSquare_iff_isPushoutSquare_op (σ ≫ F), Functor.map_comp, Category.assoc]

/-- In a quasicategory with a zero vertex, the initial and the terminal vertices agree. -/
lemma HasZeroVertex.isInitialVertex_iff_isTerminalVertex [Quasicategory C] (hC : C.HasZeroVertex)
    (x : C _⦋0⦌) : C.IsInitialVertex x ↔ C.IsTerminalVertex x := by
  obtain ⟨o, ho⟩ := hasZeroVertex_iff.1 hC
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨e⟩ := hx.nonempty_edge o
    obtain ⟨I⟩ := hx.nonempty_invStruct ho.isInitialVertex e
    exact (isTerminalVertex_iff_of_isEquivalence e I.isEquivalence).2 ho.isTerminalVertex
  · obtain ⟨e⟩ := hx.nonempty_edge o
    obtain ⟨I⟩ := ho.isTerminalVertex.nonempty_invStruct hx e
    exact (isInitialVertex_iff_of_isEquivalence e I.isEquivalence).1 ho.isInitialVertex

/-- **A map of stable quasicategories preserves finite limits exactly when it preserves finite
colimits** (HA Proposition 1.1.4.1). -/
theorem IsStable.preservesFiniteLimits_iff_preservesFiniteColimits [Quasicategory C]
    [Quasicategory D] [C.IsStable] [D.IsStable] (F : C ⟶ D) :
    PreservesFiniteLimits F ↔ PreservesFiniteColimits F := by
  obtain ⟨o, ho⟩ := hasZeroVertex_iff.1 (IsStable.hasZeroVertex (X := C))
  rw [preservesFiniteLimits_iff F IsStable.exists_isLimit ⟨o, ho.isTerminalVertex⟩,
    preservesFiniteColimits_iff F IsStable.exists_isColimit ⟨o, ho.isInitialVertex⟩]
  simp only [HasZeroVertex.isInitialVertex_iff_isTerminalVertex IsStable.hasZeroVertex,
    IsStable.isPullbackSquare_iff_isPushoutSquare]

end SSet
