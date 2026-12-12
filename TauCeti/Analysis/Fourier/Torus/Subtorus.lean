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
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Kronecker

/-!
# Haar probability on matrix-parametrized subtori

Pushing forward volume gives a probability measure supported on the image subgroup.
Corestricting the parametrization to that compact subgroup identifies the measure
independently of the matrix. Its Fourier transform is the indicator of the kernel of
the transposed matrix.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Matrix

namespace TauCeti.Subtorus

variable {d : Type*} (S : Subtorus d)

/-- Each output coordinate is measurable, even for an arbitrary ambient index type. -/
theorem measurable_toHom : Measurable S.toHom :=
  Measurable.of_eval fun i ↦ ((continuous_apply i).comp S.continuous_toHom).measurable

/-- Haar probability on the image, as a measure on the ambient torus. -/
noncomputable def haar : ProbabilityMeasure (UnitAddTorus d) :=
  ⟨volume.map S.toHom, (Measure.isProbabilityMeasure_map_iff
    S.measurable_toHom.aemeasurable).2 inferInstance⟩

/-- The image has full measure under its own Haar probability. -/
theorem haar_carrier : (S.haar : Measure (UnitAddTorus d)) (S.carrier : Set _) = 1 := by
  change (volume.map S.toHom) (S.carrier : Set _) = 1
  have h : S.toHom ⁻¹' (S.carrier : Set _) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ ⟨x, rfl⟩
  have := Measure.le_map_apply (μ := volume) S.measurable_toHom.aemeasurable
    (S.carrier : Set (UnitAddTorus d))
  rw [h, measure_univ] at this
  exact le_antisymm (prob_le_one (μ := (S.haar : Measure (UnitAddTorus d)))) this

/-- Translating the ambient pushforward Haar measure by an element of the image
amounts to translating the source torus by any lift of that element. -/
theorem map_add_haar_of_mem
    {a : UnitAddTorus d} (ha : a ∈ S.carrier) :
    (S.haar : Measure (UnitAddTorus d)).map (fun z ↦ z + a) = S.haar := by
  obtain ⟨u, rfl⟩ := ha
  change (volume.map S.toHom).map (fun z ↦ z + S.toHom u) = volume.map S.toHom
  rw [Measure.map_map (by fun_prop) S.measurable_toHom]
  have hcomp : (fun z ↦ z + S.toHom u) ∘ S.toHom =
      S.toHom ∘ (fun z ↦ z + u) := by
    funext z
    exact (S.toHom.map_add z u).symm
  rw [hcomp, ← Measure.map_map S.measurable_toHom (by fun_prop),
    Measure.IsAddRightInvariant.map_add_right_eq_self]

private theorem exists_haar_lift (H : AddSubgroup (UnitAddTorus d))
    [MeasurableSpace H] [BorelSpace H] (h : S.carrier = H) :
    ∃ μ : Measure H, IsProbabilityMeasure μ ∧ Measure.IsAddHaarMeasure μ ∧
      μ.map H.subtype = (S.haar : Measure _) := by
  let f : UnitAddTorus (Fin S.n) →+ H :=
    S.toHom.codRestrict H fun x ↦ h ▸ (show S.toHom x ∈ S.carrier from ⟨x, rfl⟩)
  have hc : Continuous f := S.continuous_toHom.subtype_mk _
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨a, ha⟩ := show x.val ∈ S.carrier from h.symm ▸ x.property
    exact ⟨a, Subtype.ext ha⟩
  refine ⟨volume.map f,
    (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).2 inferInstance,
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure volume f hc hs, ?_⟩
  have hm : Measurable H.subtype := Measurable.of_eval fun i ↦
    ((continuous_apply i).comp continuous_subtypeVal).measurable
  rw [Measure.map_map hm hc.measurable]
  rfl

/-- Changing the parametrization of the same subgroup leaves its Haar probability unchanged. -/
theorem haar_eq_of_carrier_eq {T : Subtorus d} (he : S.carrier = T.carrier) :
    S.haar = T.haar := by
  let : MeasurableSpace S.carrier := borel S.carrier
  have : BorelSpace S.carrier := ⟨rfl⟩
  let : CompactSpace S.carrier := isCompact_iff_compactSpace.mp S.isCompact_carrier
  obtain ⟨μ, hμ, hμ', hm⟩ := S.exists_haar_lift S.carrier rfl
  obtain ⟨ν, hν, hν', hn⟩ := T.exists_haar_lift S.carrier he.symm
  apply Subtype.ext
  exact hm.symm.trans ((congrArg (Measure.map S.carrier.subtype)
    (Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure μ ν)).trans hn)

variable [Fintype d]

/-- The character at frequency `k` integrates to one on the annihilator and zero elsewhere. -/
theorem integral_mFourier_haar (k : d → ℤ) :
    ∫ x, mFourier k x ∂(S.haar : Measure _) = if S.Mᵀ *ᵥ k = 0 then 1 else 0 := by
  change ∫ x, mFourier k x ∂(volume.map S.toHom) = _
  rw [integral_map S.measurable_toHom.aemeasurable
    (mFourier k).continuous.aestronglyMeasurable]
  change ∫ x, mFourier k (S.M.smulVecHom UnitAddCircle x) = _
  simp_rw [Matrix.mFourier_smulVecHom]
  exact UnitAddTorus.integral_mFourier _

/-- The annihilator of the image is the kernel of the transpose on integral frequencies. -/
theorem mFourier_eq_one_iff (k : d → ℤ) :
    (∀ x ∈ S.carrier, mFourier k x = 1) ↔ S.Mᵀ *ᵥ k = 0 := by
  have hp (x : UnitAddTorus (Fin S.n)) :
      mFourier k (S.toHom x) = mFourier (S.Mᵀ *ᵥ k) x :=
    S.M.mFourier_smulVecHom k x
  constructor
  · intro h
    have hc (x : UnitAddTorus (Fin S.n)) : mFourier (S.Mᵀ *ᵥ k) x = 1 :=
      (hp x).symm.trans (h _ ⟨x, rfl⟩)
    have hi := UnitAddTorus.integral_mFourier (S.Mᵀ *ᵥ k)
    by_contra hn
    simp [hc, hn] at hi
  · rintro h _ ⟨x, rfl⟩
    rw [hp, h, mFourier_zero, one_apply]

variable (d : Type*) [Fintype d]

/-- The full parametrization recovers ambient Haar probability. -/
theorem top_haar : ((top d).haar : Measure (UnitAddTorus d)) = volume := by
  have hs : Function.Surjective (top d).toHom := by
    intro x
    exact show x ∈ (top d).carrier by rw [top_carrier]; trivial
  have := Measure.isAddHaarMeasure_map_of_isFiniteMeasure volume (top d).toHom
    (top d).continuous_toHom hs
  have : IsProbabilityMeasure (volume.map (top d).toHom) := (top d).haar.property
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure (volume.map (top d).toHom) volume

omit [Fintype d] in
/-- The zero parametrization gives a point mass at zero. -/
theorem bot_haar : ((bot d).haar : Measure (UnitAddTorus d)) = Measure.dirac 0 := by
  have h : (bot d).toHom = 0 := AddMonoidHom.range_eq_bot_iff.mp (bot_carrier d)
  change volume.map (bot d).toHom = _
  rw [h]
  change volume.map (fun _ : UnitAddTorus (Fin 0) ↦ (0 : UnitAddTorus d)) = _
  simp

end TauCeti.Subtorus
