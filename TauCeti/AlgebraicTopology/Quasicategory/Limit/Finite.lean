/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ShapePushout
import TauCeti.AlgebraicTopology.Quasicategory.VertexContraction
import TauCeti.AlgebraicTopology.SimplicialSet.CellAttachment
import TauCeti.AlgebraicTopology.SimplicialSet.Op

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

/-- The empty diagram has a colimit exactly when the target has an initial vertex. -/
theorem exists_isColimit_iff_exists_isInitialVertex (p : K ⟶ C) (hK : ¬ K.Nonempty) :
    (∃ c, IsColimit p c) ↔ ∃ x, C.IsInitialVertex x := by
  have := isIso_π p hK
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨_, (isColimit_iff_isInitialVertex_π p hK c).1 hc⟩
  · rintro ⟨x, hx⟩
    refine ⟨(inv (π p)).app _ x, (isColimit_iff_isInitialVertex_π p hK _).2 ?_⟩
    simpa using hx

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

/-- For a span with initial source, restriction to its two targets induces a trivial fibration
of cocone simplicial sets. Thus a pushout over the initial vertex computes a binary coproduct. -/
theorem rlp_map_coprod_targets_of_isInitialVertex {s : (Λ[2, 0] : SSet.{u}) ⟶ C}
    (hs : C.IsInitialVertex (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ s))) :
    let i : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ (Λ[2, 0] : SSet.{u}) :=
      coprod.desc (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂)
    (monomorphisms SSet.{u}).rlp (map (p := s) (q := i ≫ s) i (𝟙 C) (by simp)) := by
  let i₁ : Δ[0] ⟶ (Λ[2, 0] : SSet.{u}) := stdSimplex.δ 0 ≫ horn₂₀.ι₀₁
  let i₂ : Δ[0] ⟶ (Λ[2, 0] : SSet.{u}) := stdSimplex.δ 0 ≫ horn₂₀.ι₀₂
  let i := coprod.desc i₁ i₂
  let a := i₁ ≫ s
  let b := i₂ ≫ s
  let j := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
  let e := j ≫ a
  have h0 := isInitialOfNotNonempty (X := (⊥ : (Δ[0] : SSet.{u}).Subcomplex))
    Subcomplex.not_nonempty_bot
  have sq : IsPushout j j (coprod.inl : Δ[0] ⟶ (Δ[0] : SSet.{u}) ⨿ Δ[0]) coprod.inr :=
    IsPushout.of_isColimit (isPushoutOfIsInitialIsCoproduct _ _ j j h0 (coprodIsCoprod _ _))
  have h₁ : coprod.inl ≫ (i ≫ s) ≫ 𝟙 C = a := by simp [i, a]
  have h₂ : coprod.inr ≫ (i ≫ s) ≫ 𝟙 C = b := by simp [i, b]
  have hj₁ : j ≫ a ≫ 𝟙 C = e := by simp [e]
  have hj₂ : j ≫ b ≫ 𝟙 C = e := h0.hom_ext _ _
  have hp := isPullback_map_of_isPushout sq h₁ h₂ hj₁ hj₂
  have := isIso_π e Subcomplex.not_nonempty_bot
  have hh : IsPullback (map (p := i ≫ s) (q := a) coprod.inl (𝟙 C) h₁)
      (map (p := i ≫ s) (q := b) coprod.inr (𝟙 C) h₂) (π a) (π b) := by
    refine hp.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (π e)) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp only [Iso.refl_hom, asIso_hom, Category.id_comp, map_π, Category.comp_id]
    · simp only [Iso.refl_hom, asIso_hom, Category.id_comp, map_π, Category.comp_id]
  let r := map (p := s) (q := i ≫ s) i (𝟙 C) (by simp)
  have hc : r ≫ hh.isoPullback.hom = pullback.lift
      (map i₁ (𝟙 C) (q := a) (by simp [a])) (map i₂ (𝟙 C) (q := b) (by simp [b]))
      (by simp only [map_π]) := by
    apply pullback.hom_ext <;>
      simp [r, Category.assoc, hh.isoPullback_hom_fst, hh.isoPullback_hom_snd, i, map_comp]
  have hr : (monomorphisms SSet.{u}).rlp (r ≫ hh.isoPullback.hom) := by
    rw [hc]
    exact rlp_lift_map_horn₂₀ hs
  exact (cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp _ _).1 hr

/-- A cocone on a span from an initial vertex is a pushout cocone exactly when its restriction to
the two targets is a binary coproduct cocone. -/
theorem isColimit_iff_isColimit_coprod_targets_of_isInitialVertex
    {s : (Λ[2, 0] : SSet.{u}) ⟶ C}
    (hs : C.IsInitialVertex (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ s)))
    (c : (coslice s) _⦋0⦌) :
    let i : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ (Λ[2, 0] : SSet.{u}) :=
      coprod.desc (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂)
    IsColimit s c ↔ IsColimit (i ≫ s) ((map (p := s) (q := i ≫ s) i (𝟙 C) (by simp)).app _ c) := by
  dsimp only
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
        obtain ⟨A, f, sq, hcard⟩ := exists_isPushout_boundary_of_isMax x hx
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

namespace slice

/-- The empty diagram has a limit exactly when the target has a terminal vertex. -/
theorem exists_isLimit_iff_exists_isTerminalVertex (p : K ⟶ C) (hK : ¬ K.Nonempty) :
    (∃ c, IsLimit p c) ↔ ∃ x, C.IsTerminalVertex x := by
  have := isIso_π p hK
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨_, (isLimit_iff_isTerminalVertex_π p hK c).1 hc⟩
  · rintro ⟨x, hx⟩
    refine ⟨(inv (π p)).app _ x, (isLimit_iff_isTerminalVertex_π p hK _).2 ?_⟩
    simpa using hx

/-- In the opposite simplicial set, a cone on a cospan over a terminal vertex is a pullback
cone exactly when its restriction to the two sources is a binary product cone. -/
theorem isLimit_op_iff_isLimit_op_coprod_targets_of_isTerminalVertex
    {s : (Λ[2, 0] : SSet.{u}) ⟶ C}
    (hs : C.op.IsTerminalVertex (opObjEquiv.symm
      (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ s))))
    (c : (slice (opFunctor.map s)) _⦋0⦌) :
    let i : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ (Λ[2, 0] : SSet.{u}) :=
      coprod.desc (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂)
    IsLimit (opFunctor.map s) c ↔ IsLimit (opFunctor.map (i ≫ s))
      ((map (opFunctor.map i) (𝟙 C.op) (by simp)).app _ c) := by
  let i : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ (Λ[2, 0] : SSet.{u}) :=
    coprod.desc (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂)
  let d : (coslice s) _⦋0⦌ := (coslice.opSliceIso s).inv.app _
    ((slice (opFunctor.map s)).opObjEquiv.symm c)
  have hd : (slice (opFunctor.map s)).opObjEquiv ((coslice.opSliceIso s).hom.app _ d) = c := by
    simp [d]
  have h₁ := coslice.isColimit_iff_isLimit_op d
  have h₂ := coslice.isColimit_map_iff_isLimit_op (p := s) (q := i ≫ s) i (𝟙 C) (by simp)
    (i' := opFunctor.map i) (g' := 𝟙 C.op) rfl (by simp) d
  rw [hd] at h₁ h₂
  exact h₁.symm.trans ((coslice.isColimit_iff_isColimit_coprod_targets_of_isInitialVertex
    ((isInitialVertex_iff_isTerminalVertex_op _).2 hs) d).trans h₂)

/-- A diagram has a limit exactly when its opposite has a colimit. -/
theorem exists_isLimit_iff_exists_isColimit_op (p : K ⟶ C) :
    (∃ c, IsLimit p c) ↔ ∃ c, coslice.IsColimit (opFunctor.map p) c := by
  rw [coslice.exists_isColimit_iff_exists_isLimit_op]
  exact exists_isLimit_iff_of_isIso (q := p) (p := opFunctor.map (opFunctor.map p))
    (opFunctorCompOpFunctorIso.inv.app K) (opFunctorCompOpFunctorIso.hom.app C)
    ((opFunctorCompOpFunctorIso.inv.naturality_assoc p _).symm.trans (by simp))

/-- A quasicategory with a terminal vertex and pullbacks has limits of all finite simplicial
diagrams. A pullback is the limit of a cospan indexed by `Λ[2, 2]`. -/
theorem exists_isLimit_of_finite [C.Quasicategory] [K.Finite] (p : K ⟶ C)
    (hpull : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsLimit q c)
    (hterminal : ∃ x, C.IsTerminalVertex x) :
    ∃ c, IsLimit p c := by
  have : K.op.Finite := ⟨Finite.of_equiv K.N N.opEquiv.symm.toEquiv⟩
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
