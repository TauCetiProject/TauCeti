/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
public import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Local
public import TauCeti.MeasureTheory.Function.MemLpLoc

/-!
# Local Sobolev membership through global weak derivatives

A Banach-valued function belongs to `W^{k,p}` on every relatively compact open subdomain of `Ω`
if and only if it and all its weak directional derivatives through order `k` are locally `Lᵖ`
on `Ω`. The derivatives on the right are single functions defined on the whole domain. Thus the
criterion glues independently chosen derivatives from subdomains; it does not assume their
compatibility in advance. It applies to every order, every exponent, and arbitrary Borel measures
on finite-dimensional real normed spaces.

The single-derivative version concerns one iterated weak derivative without asking for any
intermediate derivatives. The Sobolev criterion applies it separately to every required order
and tuple of directions.

## References

* L. C. Evans, *Partial Differential Equations*, §5.2.1 (local weak derivatives).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, §2.5.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {μ : Measure E} {Ω : Opens E} {u : E → X} {p : ℝ≥0∞}

/-- A locally `Lᵖ` iterated weak derivative exists globally exactly when an `Lᵖ` derivative
exists on every relatively compact open subdomain. No intermediate derivatives are required,
and the local candidates need not be specified compatibly. -/
theorem exists_memLpLoc_hasWeakIteratedLineDerivOn_iff {n : ℕ} (v : Fin n → E) :
    (∃ g : E → X, MemLpLoc p Ω g μ ∧ HasWeakIteratedLineDerivOn μ Ω u g v) ↔
      ∀ V : Opens E, IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Ω →
        ∃ g : E → X, MemLp g p (μ.restrict V) ∧ HasWeakIteratedLineDerivOn μ V u g v := by
  constructor
  · rintro ⟨g, hg, hD⟩ V hVc hVΩ
    exact ⟨g, hg.memLp_restrict_of_isCompact_closure hVc hVΩ,
      hD.mono (subset_closure.trans hVΩ)⟩
  · intro h
    have := (h ⊥ (by simp) (by simp)).choose_spec.2.completeSpace
    -- Choose a relatively compact neighborhood of each point, then glue their derivatives.
    have hnbhd (x : Ω) : ∃ V : Opens E, x.val ∈ V ∧
        IsCompact (closure (V : Set E)) ∧ closure (V : Set E) ⊆ Ω := by
      obtain ⟨V, hVo, hxV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure
        isCompact_singleton Ω.isOpen (singleton_subset_iff.2 x.property)
      exact ⟨⟨V, hVo⟩, hxV (mem_singleton x.val), hVc, hVΩ⟩
    choose V hxV hVc hVΩ using hnbhd
    choose g hg hD using fun x ↦ h (V x) (hVc x) (hVΩ x)
    have hcover : (⨆ x, V x) = Ω := by
      apply le_antisymm
      · exact iSup_le fun x ↦ subset_closure.trans (hVΩ x)
      · intro x hx
        exact (le_iSup V ⟨x, hx⟩) (hxV ⟨x, hx⟩)
    obtain ⟨G, hG, hGg⟩ := exists_hasWeakIteratedLineDerivOn_iSup V g hD
    have hLp : MemLpLoc p (⨆ x, V x : Opens E) G μ := (memLpLoc_iSup_iff V).2 fun x ↦
      (hg x).memLpLoc.congr_ae (hGg x).symm
    exact ⟨G, hcover ▸ hLp, hcover ▸ hG⟩

/-- Sobolev membership of order `k` on every relatively compact open subdomain is equivalent
to local `Lᵖ` membership of the function and global locally `Lᵖ` weak derivatives through order
`k`. The equivalence includes order zero, empty domains and the exponent infinity. -/
theorem forall_isCompact_closure_memWkp_iff {k : ℕ} :
    (∀ V : Opens E, IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Ω →
      MemWkp k p V u μ) ↔
    MemLpLoc p Ω u μ ∧ ∀ n ≤ k, ∀ v : Fin n → E,
      ∃ g : E → X, MemLpLoc p Ω g μ ∧ HasWeakIteratedLineDerivOn μ Ω u g v := by
  constructor
  · intro h
    refine ⟨memLpLoc_of_forall_opens (fun V hVc hVΩ ↦
      ⟨u, (h V hVc hVΩ).memLp, Filter.EventuallyEq.rfl⟩), fun n hn v ↦ ?_⟩
    exact (exists_memLpLoc_hasWeakIteratedLineDerivOn_iff v).2 fun V hVc hVΩ ↦
      (h V hVc hVΩ).exists_hasWeakIteratedLineDerivOn hn v
  · rintro ⟨hu, hD⟩ V hVc hVΩ
    refine memWkp_iff.2 ⟨hu.memLp_restrict_of_isCompact_closure hVc hVΩ, fun n hn v ↦ ?_⟩
    obtain ⟨g, hg, hgv⟩ := hD n hn v
    exact ⟨g, hg.memLp_restrict_of_isCompact_closure hVc hVΩ,
      hgv.mono (subset_closure.trans hVΩ)⟩

end TauCeti
