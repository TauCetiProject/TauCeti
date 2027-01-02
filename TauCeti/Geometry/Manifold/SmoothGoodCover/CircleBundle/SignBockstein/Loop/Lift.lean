/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.SignBockstein.Loop.Pairing

/-!
# Actual path lifting along the original cyclic cover subdivision

The marked local deck changes are constant on each actual lifted subpath. Their ordered
junction bits telescope to the endpoint gauges, retaining the original cyclic cover indices.
-/

public noncomputable section

open CategoryTheory TopologicalSpace

namespace TauCeti.SignLine

variable {M E : Type} [TopologicalSpace M] [TopologicalSpace E]
  [MulAction ℤˣ E] {q : E → M} (hq : IsQuotientCoveringMap q ℤˣ)
  {ι : Type} {U : ι → Opens (_root_.TopCat.of M)} (f : ι → E)
  (hf : ∀ i, (U i : Set M) ⊆ (hq.isLocalHomeomorph.localInverseAt (f i)).source)
  {x : M} {γ : Path x x} (s : TopCat.OpenCoverLoopSubdivision U γ)
  (Γ : C(unitInterval, E)) (hΓ : ∀ t, q (Γ t) = γ t)

include hf hΓ in
/-- The actual finite local deck-bit sum is the difference of the two endpoint gauges. -/
theorem sum_deckBit_actualCyclicSubdivision :
    (∑ i : Fin s.n, deckBit hq (f (s.index i.castSucc)) (f (s.index i.succ))
      (γ (s.t i.succ))) =
      deckBit hq (f (s.index 0)) (Γ (s.t 0)) (γ (s.t 0)) -
        deckBit hq (f (s.index (Fin.last s.n))) (Γ (s.t (Fin.last s.n)))
          (γ (s.t (Fin.last s.n))) := by
  let g : Fin (s.n + 1) → ZMod 2 := fun j ↦
    deckBit hq (f (s.index j)) (Γ (s.t j)) (γ (s.t j))
  calc
    _ = ∑ i : Fin s.n, (g i.castSucc - g i.succ) := by
      apply Finset.sum_congr rfl
      intro i _
      let σ : C(unitInterval, unitInterval) :=
        ⟨Set.Icc.convexComb (s.t i.castSucc) (s.t i.succ),
          Set.Icc.continuous_convexComb _ _⟩
      have hl : ∀ t, q (Γ (σ t)) ∈
          (hq.isLocalHomeomorph.localInverseAt (f (s.index i.castSucc))).source := by
        intro t
        rw [hΓ]
        apply hf (s.index i.castSucc)
        exact s.subordinate i (Set.mem_range.mpr ⟨t, rfl⟩)
      have hh := deckBit_liftedPath_eq hq (f (s.index i.castSucc))
        (Γ.comp σ) hl 0 1
      have hσ₀ : σ 0 = s.t i.castSucc := Set.Icc.convexComb_zero _ _
      have hσ₁ : σ 1 = s.t i.succ := Set.Icc.convexComb_one _ _
      simp only [ContinuousMap.comp_apply, hσ₀, hσ₁, hΓ] at hh
      have hc := deckBit_add_deckBit hq (f (s.index i.castSucc)) (f (s.index i.succ))
        (Γ (s.t i.succ)) (x := γ (s.t i.succ))
        ⟨⟨hf _ (s.subordinate i (Set.mem_range.mpr
            ⟨1, (γ.subpath (s.t i.castSucc) (s.t i.succ)).target⟩)),
            hf _ (s.vertex i.succ)⟩, by
          rw [← hΓ]
          exact hq.isLocalHomeomorph.apply_self_mem_localInverseAt_source⟩
      exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (hc.trans hh.symm))
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      apply sub_eq_sub_iff_add_eq_add.mpr
      exact (Fin.sum_univ_castSucc g).symm.trans (Fin.sum_univ_succ g)

include hf in
/-- Cyclic closure cancels the initial-section gauge and reads the actual lifted-loop monodromy. -/
theorem sum_deckBit_actualCyclicLoop (a : q ⁻¹' {x}) :
    (∑ i : Fin s.n, deckBit hq (f (s.index i.castSucc)) (f (s.index i.succ))
      (γ (s.t i.succ))) =
      (monodromyBitHom hq a
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd := by
  obtain ⟨Γ, hLift, h₀⟩ := hq.isCoveringMap.exists_path_lifts γ.toContinuousMap (a : E)
    (γ.source.trans a.property.symm)
  have hΓ : ∀ t, q (Γ t) = γ t := fun t ↦ congr_fun hLift t
  have hs := sum_deckBit_actualCyclicSubdivision hq f hf s Γ hΓ
  rw [s.closed, s.initial, s.final, γ.source, γ.target] at hs
  have hlocal : x ∈ (hq.isLocalHomeomorph.localInverseAt (f (s.index 0))).source := by
    have h := hf (s.index 0) (s.vertex 0)
    rw [s.initial, γ.source] at h
    exact h
  have hbase₀ : q (Γ 0) = x := (hΓ 0).trans γ.source
  have hbase₁ : q (Γ 1) = x := (hΓ 1).trans γ.target
  have hc := deckBit_add_deckBit hq (f (s.index 0)) (Γ 0) (Γ 1) (x := x)
    ⟨⟨hlocal, by rw [← hbase₀]; exact
        hq.isLocalHomeomorph.apply_self_mem_localInverseAt_source⟩, by
      rw [← hbase₁]
      exact hq.isLocalHomeomorph.apply_self_mem_localInverseAt_source⟩
  have hd : deckBit hq (Γ 0) (Γ 1) x =
      (monodromyBitHom hq a
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd := by
    rw [h₀]
    exact deckBit_actualLift_eq_monodromy hq γ a Γ hΓ h₀
  rw [hs]
  calc
    _ = -deckBit hq (Γ 0) (Γ 1) x := by
      rw [hc.symm]
      abel
    _ = deckBit hq (Γ 0) (Γ 1) x := ZMod.neg_eq_self_mod_two _
    _ = _ := hd

include hf in
/-- The actual finite cyclic deck-change product is the original marked lifted-loop monodromy,
with the native opposite-action convention retained. -/
theorem prod_deckChange_actualCyclicLoop (a : q ⁻¹' {x}) :
    (∏ i : Fin s.n, hq.deckChange (f (s.index i.castSucc)) (f (s.index i.succ))
      (γ (s.t i.succ))) =
      (hq.fundamentalGroupToMulOpposite a
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).unop := by
  have hs := sum_deckBit_actualCyclicLoop hq f hf s a
  apply (AddEquiv.toMultiplicativeRight additiveIntUnitsAddEquiv).injective
  change Multiplicative.ofAdd (additiveIntUnitsAddEquiv (Additive.ofMul
    (∏ i : Fin s.n, hq.deckChange (f (s.index i.castSucc)) (f (s.index i.succ))
      (γ (s.t i.succ))))) = _
  rw [ofMul_prod, map_sum]
  exact congrArg Multiplicative.ofAdd hs

end TauCeti.SignLine
