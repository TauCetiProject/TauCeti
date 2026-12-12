/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Instances.AddCircle.Subtorus.Basic
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Haar probability on matrix-parametrized subtori

The image has full measure. Translation by its elements preserves the law and
two parametrizations of the same subgroup give the same probability measure.

## References

T. Tao, *Higher Order Fourier Analysis*, §1.1.2 and Exercise 1.1.22 for the
subtorus parametrization. The probability law here is the pushforward of Haar probability.
-/

public section

open MeasureTheory

namespace TauCeti.Subtorus

variable {d : Type*} (S : Subtorus d)

/-- Haar probability on the image, as a measure on the ambient torus. -/
noncomputable def haar : ProbabilityMeasure (UnitAddTorus d) :=
  ⟨volume.map S.toHom, (Measure.isProbabilityMeasure_map_iff
    S.measurable_toHom.aemeasurable).2 inferInstance⟩

@[simp] theorem coe_haar : (S.haar : Measure (UnitAddTorus d)) = volume.map S.toHom := (rfl)

private theorem map_full {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → Y} (hf : Measurable f)
    {A : Set Y} (h : f ⁻¹' A = Set.univ) : μ.map f A = 1 := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hf.aemeasurable).2 inferInstance
  have hl := Measure.le_map_apply (μ := μ) hf.aemeasurable A
  rw [h, measure_univ] at hl
  exact le_antisymm prob_le_one hl

/-- The image has full measure even when the ambient torus has uncountably many coordinates. -/
theorem haar_range : (S.haar : Measure (UnitAddTorus d)) (S.range : Set _) = 1 := by
  rw [coe_haar]
  exact map_full S.measurable_toHom (Set.eq_univ_of_forall S.toHom_mem_range)

/-- The Haar probability is invariant under translation by any element of the image. -/
theorem map_add_haar_of_mem
    {a : UnitAddTorus d} (ha : a ∈ S.range) :
    (S.haar : Measure (UnitAddTorus d)).map (fun z ↦ z + a) = S.haar := by
  obtain ⟨u, rfl⟩ := S.mem_range.mp ha
  rw [coe_haar, Measure.map_map (by fun_prop) S.measurable_toHom]
  have hcomp : (fun z ↦ z + S.toHom u) ∘ S.toHom =
      S.toHom ∘ (fun z ↦ z + u) := by
    funext z
    exact (S.toHom.map_add z u).symm
  rw [hcomp, ← Measure.map_map S.measurable_toHom (by fun_prop),
    Measure.IsAddRightInvariant.map_add_right_eq_self]

private theorem map_subtype (H : AddSubgroup (UnitAddTorus d))
    [MeasurableSpace H] [BorelSpace H] [CompactSpace H]
    (ν : Measure H) [ν.IsAddHaarMeasure] (hν : ν Set.univ = 1) (h : S.range = H) :
    ν.map H.subtype = (S.haar : Measure _) := by
  let f : UnitAddTorus (Fin S.n) →+ H :=
    S.toHom.codRestrict H fun x ↦ h ▸ S.toHom_mem_range x
  have hc : Continuous f := S.continuous_toHom.subtype_mk _
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨a, ha⟩ := S.mem_range.mp (show x.val ∈ S.range from h.symm ▸ x.property)
    exact ⟨a, Subtype.ext ha⟩
  have hm : Measurable H.subtype := measurable_unitAddTorus_of_continuous continuous_subtypeVal
  have he : H.subtype ∘ f = S.toHom := by funext x; rfl
  have hp := AddMonoidHom.measurePreserving (f := f) (μ := volume) (ν := ν) hc hs
    (by rw [measure_univ, hν])
  rw [← hp.map_eq, Measure.map_map hm hc.measurable, he, coe_haar]

/-- Changing the parametrization of the same subgroup leaves its Haar probability unchanged. -/
theorem haar_eq_of_range_eq {T : Subtorus d} (he : S.range = T.range) :
    S.haar = T.haar := by
  let : MeasurableSpace S.range := borel S.range
  have : BorelSpace S.range := ⟨rfl⟩
  have : CompactSpace S.range := isCompact_iff_compactSpace.mp S.isCompact_range
  let K : TopologicalSpace.PositiveCompacts S.range := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  have hν : Measure.addHaarMeasure K Set.univ = 1 := Measure.addHaarMeasure_self
  apply Subtype.ext
  exact (S.map_subtype S.range _ hν rfl).symm.trans (T.map_subtype S.range _ hν he.symm)

variable (d : Type*)

/-- The zero parametrization gives a point mass at zero. -/
@[simp] theorem haar_bot : (bot d).haar = ⟨Measure.dirac 0, inferInstance⟩ := by
  have h : (bot d).toHom = 0 := AddMonoidHom.range_eq_bot_iff.mp (by
    rw [← range_eq, range_bot])
  apply Subtype.ext
  refine (bot d).coe_haar.trans ?_
  have hz : ⇑(bot d).toHom = fun _ ↦ 0 := by rw [h]; rfl
  rw [hz]
  simp

/-- The full parametrization recovers ambient Haar probability. -/
@[simp] theorem haar_top [Fintype d] : (top d).haar = ⟨volume, inferInstance⟩ := by
  have hs : Function.Surjective (top d).toHom := AddMonoidHom.range_eq_top.mp (by
    rw [← range_eq, range_top])
  apply Subtype.ext
  refine (top d).coe_haar.trans ?_
  exact (AddMonoidHom.measurePreserving (f := (top d).toHom) (μ := volume) (ν := volume)
    (top d).continuous_toHom hs (by simp)).map_eq

end TauCeti.Subtorus
