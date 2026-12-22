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

/-- A homotopy over `S` between maps `f g : X ⟶ Y` pulls back along `u : S' ⟶ S` to a homotopy
over `S'` between the base changes `f' g' : X' ⟶ Y'` of `f` and `g`. -/
private lemma exists_homotopy_of_isPullback {X' Y' S' : SSet.{u}} {g : X ⟶ Y} {u : S' ⟶ S}
    {a : X' ⟶ X} {p' : X' ⟶ S'} {b : Y' ⟶ Y} {q' : Y' ⟶ S'} (hp : a ≫ p = p' ≫ u)
    (sq : IsPullback b q' q u) {f' g' : X' ⟶ Y'} (hf : f' ≫ b = a ≫ f) (hf' : f' ≫ q' = p')
    (hg : g' ≫ b = a ≫ g) (hg' : g' ≫ q' = p') (H : Homotopy f g)
    (hH : H.h ≫ q = fst X Δ[1] ≫ p) :
    ∃ H' : Homotopy f' g', H'.h ≫ q' = fst X' Δ[1] ≫ p' :=
  ⟨.mk' (sq.lift (a ▷ Δ[1] ≫ H.h) (fst X' Δ[1] ≫ p') (by simp [hH, hp]))
    (sq.hom_ext (by simp [hf, ι₀_comp_assoc]) (by simp [hf']))
    (sq.hom_ext (by simp [hg, ι₁_comp_assoc]) (by simp [hg'])), by simp⟩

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
  obtain ⟨H', hH'⟩ := exists_homotopy_of_isPullback sqX.w sqX (f' := f' ≫ g') (g' := 𝟙 X')
    (by simp [hga, reassoc_of% hf]) (by simp [hgp, hf']) (by simp) (by simp) H hH
  obtain ⟨K', hK'⟩ := exists_homotopy_of_isPullback sqY.w sqY (f' := g' ≫ f') (g' := 𝟙 Y')
    (by simp [hf, reassoc_of% hga]) (by simp [hgp, hf']) (by simp) (by simp) K hK
  exact ⟨hf', g', H', K', hgp, hH', hK'⟩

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
is a homotopy equivalence over `S`. -/
theorem isHomotopyEquivalenceOver_of_isWeakHomotopyEquivalence [KanComplex X] [KanComplex Y]
    [Fibration p] [Fibration q] [IsWeakHomotopyEquivalence f] (hf : f ≫ q = p) :
    IsHomotopyEquivalenceOver p q f := by
  -- Factor the graph of `f` as an anodyne extension `d.i` followed by a Kan fibration `d.p`.
  let d := factorizationData anodyneExtensions (fibrations SSet.{u})
    (pullback.lift (𝟙 X) f ((Category.id_comp p).trans hf.symm))
  have : Fibration d.p := (fibration_iff _).2 d.hp
  have := d.hi.isWeakHomotopyEquivalence
  have ha : d.i ≫ d.p ≫ pullback.fst p q = 𝟙 X := by rw [d.fac_assoc, pullback.lift_fst]
  have hb : d.i ≫ d.p ≫ pullback.snd p q = f := by rw [d.fac_assoc, pullback.lift_snd]
  -- Both projections are Kan fibrations and weak homotopy equivalences by two out of three.
  have : IsWeakHomotopyEquivalence (d.i ≫ d.p ≫ pullback.fst p q) := by rw [ha]; infer_instance
  have : IsWeakHomotopyEquivalence (d.i ≫ d.p ≫ pullback.snd p q) := by rwa [hb]
  exact isHomotopyEquivalenceOver_of_section d.i _ _ ha hb
    (by simp only [Category.assoc, pullback.condition])
    ((rlp_monomorphisms_iff_isWeakHomotopyEquivalence _).2 (.of_precomp d.i _))
    ((rlp_monomorphisms_iff_isWeakHomotopyEquivalence _).2 (.of_precomp d.i _))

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
