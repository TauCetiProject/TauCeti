/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import TauCeti.AlgebraicTopology.SimplicialSet.GraphFactorization
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Constructions

/-!
# Homotopy equivalences over a base and their restrictions to fibres

An `SSet.IsHomotopyEquivalenceOver` has an inverse over the same base with both
inverse laws witnessed by homotopies constant over the base. It is stable under base change
(`SSet.IsHomotopyEquivalenceOver.of_isPullback`), so it gives equivalences on fibres without
fibrancy assumptions. A weak homotopy equivalence over the base between Kan complexes which are
Kan fibrations over it is such an equivalence
(`SSet.isHomotopyEquivalenceOver_of_isWeakHomotopyEquivalence`), and therefore stays a weak
homotopy equivalence after any base change.

The section criterion `SSet.isHomotopyEquivalenceOver_of_section`, transfer of fibrewise
weak equivalences along a section, and the pullback-hom criterion
`SSet.isHomotopyEquivalenceOver_of_rlp_pullbackObjObjπ` feed the fibrewise Whitehead
theorems for left and right fibrations in `RightFibration/Whitehead.lean`.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 2.2.3.6, (b) ⇒ (a). The restriction of a
  homotopy inverse to each fibre works even without the right fibration hypotheses.
* J. Lurie, *Kerodon*, 4.2.5.4.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Simplicial Opposite HomotopicalAlgebra

universe u

namespace SSet

variable {X Y S : SSet.{u}}

variable {p : X ⟶ S} {q : Y ⟶ S} {f : X ⟶ Y}

/-- A simplicial homotopy equivalence over `S`. Both composites are homotopic to
identities by homotopies which are constant in the base. -/
structure IsHomotopyEquivalenceOver (p : X ⟶ S) (q : Y ⟶ S) (f : X ⟶ Y) : Prop where
  /-- The map lies over the base. -/
  w : f ≫ q = p
  /-- An inverse up to homotopies over the base exists. -/
  exists_inverse : ∃ (g : Y ⟶ X) (H : Homotopy (f ≫ g) (𝟙 X)) (K : Homotopy (g ≫ f) (𝟙 Y)),
    g ≫ p = q ∧ H.h ≫ p = fst X Δ[1] ≫ p ∧ K.h ≫ q = fst Y Δ[1] ≫ q

/-- A simplicial homotopy equivalence over `S` is a weak homotopy equivalence. -/
theorem IsHomotopyEquivalenceOver.isWeakHomotopyEquivalence
    (h : IsHomotopyEquivalenceOver p q f) : IsWeakHomotopyEquivalence f := by
  obtain ⟨-, g, H, K, -⟩ := h
  exact .of_homotopy f H K

/-- Homotopy equivalences over a base are stable under base change: if `f : X ⟶ Y` is a homotopy
equivalence over `S`, then so is its base change `f' : X' ⟶ Y'` along any map `u : S' ⟶ S`. -/
theorem IsHomotopyEquivalenceOver.of_isPullback (h : IsHomotopyEquivalenceOver p q f)
    {X' Y' S' : SSet.{u}} {u : S' ⟶ S} {a : X' ⟶ X} {p' : X' ⟶ S'} {b : Y' ⟶ Y} {q' : Y' ⟶ S'}
    (sqX : IsPullback a p' p u) (sqY : IsPullback b q' q u) {f' : X' ⟶ Y'}
    (hf : f' ≫ b = a ≫ f) (hf' : f' ≫ q' = p') : IsHomotopyEquivalenceOver p' q' f' := by
  obtain ⟨-, g, H, K, hg, hH, hK⟩ := h
  let g' : Y' ⟶ X' := sqX.lift (b ≫ g) q' (by rw [Category.assoc, hg, sqY.w])
  have hga : g' ≫ a = b ≫ g := sqX.lift_fst _ _ _
  have hgp : g' ≫ p' = q' := sqX.lift_snd _ _ _
  -- The two homotopies are the base changes of `H` and `K`, constant over `S'`.
  let H' : Homotopy (f' ≫ g') (𝟙 X') := .ofIsPullback sqX
    (.mk' (a ▷ Δ[1] ≫ H.h) (by simp [ι₀_comp_assoc, hga, reassoc_of% hf]) (by simp [ι₁_comp_assoc]))
    (.mk' (fst X' Δ[1] ≫ p') (by simp [hgp, hf']) (by simp)) (by simp [hH, sqX.w])
  let K' : Homotopy (g' ≫ f') (𝟙 Y') := .ofIsPullback sqY
    (.mk' (b ▷ Δ[1] ≫ K.h) (by simp [ι₀_comp_assoc, hf, reassoc_of% hga]) (by simp [ι₁_comp_assoc]))
    (.mk' (fst Y' Δ[1] ≫ q') (by simp [hgp, hf']) (by simp)) (by simp [hK, sqY.w])
  exact ⟨hf', g', H', K', hgp, by simp [H'], by simp [K']⟩

/-- A simplicial homotopy equivalence over `S` induces a weak homotopy equivalence
on each fibre, even without any fibrancy assumptions. -/
theorem IsHomotopyEquivalenceOver.isWeakHomotopyEquivalence_fiber_map
    (h : IsHomotopyEquivalenceOver p q f) (s : S _⦋0⦌) :
    IsWeakHomotopyEquivalence (fiber.map f h.w s) :=
  (h.of_isPullback (fiber.isPullback p s) (fiber.isPullback q s) (fiber.map_ι f h.w s)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)).isWeakHomotopyEquivalence

/-- A map recovered from a section of one leg of a span of trivial fibrations
over `S` is a homotopy equivalence over `S`. -/
theorem isHomotopyEquivalenceOver_of_section {T : SSet.{u}} (i : X ⟶ T) (a : T ⟶ X)
    (b : T ⟶ Y) (hia : i ≫ a = 𝟙 X) (hib : i ≫ b = f) (w : b ≫ q = a ≫ p)
    (ha : (monomorphisms SSet.{u}).rlp a) (hb : (monomorphisms SSet.{u}).rlp b) :
    IsHomotopyEquivalenceOver p q f := by
  have := isSplitEpi_of_rlp_monomorphisms hb
  let j := section_ b
  have hj : j ≫ b = 𝟙 Y := IsSplitEpi.id b
  have hf : f ≫ q = p := by rw [← hib, Category.assoc, w, ← Category.assoc, hia, Category.id_comp]
  have hg : (j ≫ a) ≫ p = q := by rw [Category.assoc, ← w, ← Category.assoc, hj, Category.id_comp]
  obtain ⟨H, hH⟩ := exists_homotopy_of_rlp_monomorphisms hb (f ≫ j) i
    (by rw [Category.assoc, hj, Category.comp_id, hib])
  obtain ⟨K, hK⟩ := exists_homotopy_of_rlp_monomorphisms ha ((j ≫ a) ≫ i) j
    (by rw [Category.assoc, hia, Category.comp_id])
  refine ⟨hf, j ≫ a, .mk' (H.h ≫ a) ?_ ?_, .mk' (K.h ≫ b) ?_ ?_, hg, ?_, ?_⟩
  · rw [H.h₀_assoc, Category.assoc]
  · rw [H.h₁_assoc, hia]
  · rw [K.h₀_assoc, Category.assoc, hib]
  · rw [K.h₁_assoc, hj]
  · rw [Homotopy.mk'_h, Category.assoc, ← w, reassoc_of% hH]
    simp [reassoc_of% hj, hf]
  · rw [Homotopy.mk'_h, Category.assoc, w, reassoc_of% hK]
    simp [reassoc_of% hia, ← Category.assoc, hg]

open modelCategoryQuillen in
/-- A weak homotopy equivalence over `S` between Kan complexes whose maps to `S` are Kan fibrations
is a homotopy equivalence over `S`. As in `RightFibration/Whitehead.lean`, the graph of the map is
factored to give a span of trivial fibrations. -/
theorem isHomotopyEquivalenceOver_of_isWeakHomotopyEquivalence [KanComplex X] [KanComplex Y]
    [Fibration p] [Fibration q] [IsWeakHomotopyEquivalence f] (hf : f ≫ q = p) :
    IsHomotopyEquivalenceOver p q f := by
  -- Factor the graph of `f` as an anodyne extension followed by a Kan fibration. Both projections
  -- are Kan fibrations, and weak homotopy equivalences by two out of three.
  obtain ⟨T, i, a, b, hia, hib, w, ha, hi, hb⟩ := exists_graph_factorization_of_wfs
    anodyneExtensions (fibrations SSet.{u}) (mem_fibrations p) (mem_fibrations q) hf
    fun a ha i hi hia ↦ by
      have : Fibration a := ⟨ha⟩
      have := hi.isWeakHomotopyEquivalence
      have : IsWeakHomotopyEquivalence (i ≫ a) := by rw [hia]; infer_instance
      exact (rlp_monomorphisms_iff_isWeakHomotopyEquivalence a).2 (.of_precomp i a)
  have : Fibration b := ⟨hb⟩
  have := hi.isWeakHomotopyEquivalence
  have : IsWeakHomotopyEquivalence (i ≫ b) := by rwa [hib]
  exact isHomotopyEquivalenceOver_of_section i a b hia hib w ha
    ((rlp_monomorphisms_iff_isWeakHomotopyEquivalence b).2 (.of_precomp i b))

/-- For a common replacement whose first leg is trivial, weak equivalence on
the fibres of `f` passes to the other leg. -/
theorem isWeakHomotopyEquivalence_fiber_map_of_retract_section {T : SSet.{u}} (i : X ⟶ T)
    (a : T ⟶ X) (b : T ⟶ Y) (hia : i ≫ a = 𝟙 X) (hib : i ≫ b = f)
    (w : b ≫ q = a ≫ p) (ha : (monomorphisms SSet.{u}).rlp a)
    (hf : f ≫ q = p) (s : S _⦋0⦌) (h : IsWeakHomotopyEquivalence (fiber.map f hf s)) :
    IsWeakHomotopyEquivalence (fiber.map b w s) := by
  have hi : i ≫ a ≫ p = p := by rw [← Category.assoc, hia, Category.id_comp]
  have hₐ : IsWeakHomotopyEquivalence (fiber.map a (q := a ≫ p) rfl s) :=
    isWeakHomotopyEquivalence_of_rlp_monomorphisms
      ((monomorphisms SSet.{u}).rlp.of_isPullback (fiber.isPullback_map a (q := a ≫ p) rfl s) ha)
  refine (isWeakHomotopyEquivalence_section_comp_iff
    (s := fiber.map a (q := a ≫ p) rfl s) _ (fiber.map i hi s) ?_).1 ?_
  · rw [← fiber.map_comp]
    simp [hia]
  · rw [← fiber.map_comp]
    simpa [hib] using h

/-- A map `f` over the base with the left lifting property against `p`, whose pullback-hom
against `q` is a trivial fibration, is a homotopy equivalence over the base. -/
theorem isHomotopyEquivalenceOver_of_rlp_pullbackObjObjπ
    (P : internalHom.PullbackObjObj f q) (hP : (monomorphisms SSet.{u}).rlp P.π)
    [HasLiftingProperty f p] (hf : f ≫ q = p) :
    IsHomotopyEquivalenceOver p q f := by
  have sq : CommSq (𝟙 X) f p q := ⟨by rw [hf, Category.id_comp]⟩
  obtain ⟨K, hK⟩ := exists_homotopy_of_rlp_pullbackObjObjπ P hP (sq.lift ≫ f) (𝟙 Y)
    (by rw [← Category.assoc, sq.fac_left, Category.id_comp, Category.comp_id])
    (by rw [Category.assoc, hf, sq.fac_right, Category.id_comp])
  exact ⟨hf, sq.lift, .mk' (fst X Δ[1]) (by rw [ι₀_fst, sq.fac_left]) (ι₁_fst _), K, sq.fac_right,
    by rw [Homotopy.mk'_h], by simpa [hf, sq.fac_right] using hK⟩

end SSet
