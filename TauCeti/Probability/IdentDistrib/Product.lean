/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IdentDistrib.Conditional

/-!
# Independent copies given the joint past

Two identically distributed variables, each independent of its own past, form a
conditionally exchangeable pair on the product of their sample spaces. The conditioning
sigma-algebra contains both pasts, so predictable parameters may depend on both copies.
The sample spaces and target measurable space are arbitrary; no regular conditional
probability or standard Borel structure is needed.

This realizes the conditional symmetry used in decoupling independent increments.
Together with `TauCeti.CondIdentDistrib.comp_prodMk`, it permits applying the same
past-dependent measurable substitution to both increments before comparing their sums.

Equality of conditional laws also survives adjoining an independent factor to the sample space,
even when that factor is revealed in the conditioning
(`TauCeti.CondIdentDistrib.comp_fst_prod`). Independent auxiliary randomness may therefore
enlarge a filtration without changing the conditional laws of the original variables.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, Theorems 4.4.1–4.4.3, pp. 319–321.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace ProbabilityTheory.IdentDistrib

variable {Ω Ω' α : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
  {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} [MeasurableSpace α]
  {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ]
  {f : Ω → α} {g : Ω' → α}

/-- Independent realizations of the same law are conditionally exchangeable given the
joint past, provided each variable is independent of its own past. The two past
sigma-algebras and sample spaces may differ. -/
theorem condIdentDistrib_prod_swap (h : IdentDistrib f g μ ν)
    (hm : m ≤ mΩ) (hm' : m' ≤ mΩ')
    (hindf : Indep (MeasurableSpace.comap f inferInstance) m μ)
    (hindg : Indep (MeasurableSpace.comap g inferInstance) m' ν) :
    TauCeti.CondIdentDistrib (@Prod.instMeasurableSpace Ω Ω' m m')
      (fun ω ↦ (f ω.1, g ω.2)) (fun ω ↦ (g ω.2, f ω.1)) (μ.prod ν) := by
  have : IsFiniteMeasure ν := by
    have : IsFiniteMeasure (ν.map g) := by rw [← h.map_eq]; infer_instance
    exact Measure.isFiniteMeasure_of_map h.aemeasurable_snd
  have hle := MeasurableSpace.prod_mono hm hm'
  have hfg : AEMeasurable (fun ω : Ω × Ω' ↦ (f ω.1, g ω.2)) (μ.prod ν) :=
    h.aemeasurable_fst.prodMap h.aemeasurable_snd
  have hgf : AEMeasurable (fun ω : Ω × Ω' ↦ (g ω.2, f ω.1)) (μ.prod ν) :=
    (h.aemeasurable_snd.prodMap h.aemeasurable_fst).prod_swap
  rw [TauCeti.condIdentDistrib_iff]
  intro s hs
  refine ⟨hfg.restrict, hgf.restrict, ?_⟩
  apply Measure.ext_prod
  intro a b ha hb
  let A := (f ⁻¹' a) ×ˢ (g ⁻¹' b)
  let B := (f ⁻¹' b) ×ˢ (g ⁻¹' a)
  -- Equality on past rectangles determines the restricted measures on the joint past.
  have heq : ((μ.prod ν).restrict A).trim hle =
      ((μ.prod ν).restrict B).trim hle := by
    apply Measure.ext_prod
    intro t u ht hu
    rw [trim_measurableSet_eq hle (ht.prod hu),
      trim_measurableSet_eq hle (ht.prod hu),
      Measure.restrict_apply (hle _ (ht.prod hu)),
      Measure.restrict_apply (hle _ (ht.prod hu))]
    simp only [A, B, prod_inter_prod, Measure.prod_prod]
    rw [(Indep_iff _ _ _).1 hindf.symm t (f ⁻¹' a) ht ⟨a, ha, rfl⟩,
      (Indep_iff _ _ _).1 hindg.symm u (g ⁻¹' b) hu ⟨b, hb, rfl⟩,
      (Indep_iff _ _ _).1 hindf.symm t (f ⁻¹' b) ht ⟨b, hb, rfl⟩,
      (Indep_iff _ _ _).1 hindg.symm u (g ⁻¹' a) hu ⟨a, ha, rfl⟩,
      h.measure_mem_eq ha, h.measure_mem_eq hb]
    ring
  -- Evaluate that equality on the arbitrary past event from the conditional-law test.
  have heval := congrArg (fun ρ : @Measure (Ω × Ω')
    (@Prod.instMeasurableSpace Ω Ω' m m') ↦ ρ s) heq
  rw [trim_measurableSet_eq hle hs, trim_measurableSet_eq hle hs,
    Measure.restrict_apply (hle _ hs), Measure.restrict_apply (hle _ hs)] at heval
  simp only [Measure.map_apply_of_aemeasurable hfg.restrict (ha.prod hb),
    Measure.map_apply_of_aemeasurable hgf.restrict (ha.prod hb),
    Measure.restrict_apply' (hle _ hs)]
  have hA : (fun ω : Ω × Ω' ↦ (f ω.1, g ω.2)) ⁻¹' (a ×ˢ b) = A :=
    Set.prod_preimage_eq.symm
  have hB : (fun ω : Ω × Ω' ↦ (g ω.2, f ω.1)) ⁻¹' (a ×ˢ b) = B :=
    Set.preimage_swap_prod (g ⁻¹' a) (f ⁻¹' b)
  rw [hA, hB, inter_comm A s, inter_comm B s]
  exact heval

end ProbabilityTheory.IdentDistrib

namespace TauCeti.CondIdentDistrib

variable {S T α : Type*} {m mS : MeasurableSpace S} [mT : MeasurableSpace T] [MeasurableSpace α]
  {ρ : Measure S} {ν : Measure T} {X Y : S → α}

/-- **Adjoining an independent factor.** If `X` and `Y` have the same conditional law given `m`
under a finite measure `ρ`, then on the product with a finite measure `ν` they keep the same
conditional law given `m` on the first factor together with the whole second factor. -/
theorem comp_fst_prod [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (h : CondIdentDistrib m X Y ρ)
    (hm : m ≤ mS) (hX : Measurable X) (hY : Measurable Y) :
    CondIdentDistrib (m.comap Prod.fst ⊔ mT.comap Prod.snd) (X ∘ Prod.fst) (Y ∘ Prod.fst)
      (ρ.prod ν) := by
  have hjoint : CondIdentDistrib (m.comap Prod.fst) (fun q : S × T ↦ (X q.1, q.2))
      (fun q ↦ (Y q.1, q.2)) (ρ.prod ν) := by
    rw [TauCeti.condIdentDistrib_iff]
    rintro s ⟨t, ht, rfl⟩
    have hres : (ρ.prod ν).restrict (Prod.fst ⁻¹' t) = (ρ.restrict t).prod ν := by
      rw [← Set.prod_univ, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hres]
    refine ⟨(hX.prodMap measurable_id).aemeasurable, (hY.prodMap measurable_id).aemeasurable, ?_⟩
    rw [show (fun q : S × T ↦ (X q.1, q.2)) = Prod.map X id from rfl,
      show (fun q : S × T ↦ (Y q.1, q.2)) = Prod.map Y id from rfl,
      ← Measure.map_prod_map _ _ hX measurable_id, ← Measure.map_prod_map _ _ hY measurable_id,
      (TauCeti.condIdentDistrib_iff.1 h t ht).map_eq]
  exact hjoint.sup_comap ((MeasurableSpace.comap_mono hm).trans measurable_fst.comap_le)

end TauCeti.CondIdentDistrib
