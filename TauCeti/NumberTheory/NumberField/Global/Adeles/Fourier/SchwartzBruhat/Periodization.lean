/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Vector
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Pi
import TauCeti.MeasureTheory.Group.FundamentalDomain.Unfolding
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.LatticeSum

/-!
# Periodization of Schwartz–Bruhat functions on `𝔸^ι`

Let `K` be a number field with adele ring `𝔸` and `ι` a finite type. The periodization
`x ↦ ∑_{γ ∈ K^ι} f (x + γ)` of a Schwartz–Bruhat function `f` on `𝔸^ι` is a continuous function
on `𝔸^ι / K^ι`, and its mean over this compact group is the integral of `f` for the self-dual Haar
measure, for which `𝔸^ι / K^ι` has volume one.

## Main results

* `TauCeti.GlobalNumberFields.continuous_tsum_comp_add_algebraMap`: continuity.
* `TauCeti.GlobalNumberFields.tsum_comp_add_algebraMap_add`: invariance under `K^ι`.
* `TauCeti.GlobalNumberFields.quotientMean_tsum_comp_add_algebraMap`: the mean is the integral.

## References

* J. T. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions*, in *Algebraic Number
  Theory* (Cassels–Fröhlich), Academic Press, 1967, §4.2.
-/

public section

noncomputable section

open MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] {f : (ι → 𝔸[K]) → ℂ}

/-- The periodization `x ↦ ∑_{γ ∈ K^ι} f (x + γ)` of `f ∈ S(𝔸^ι)` is continuous. -/
theorem continuous_tsum_comp_add_algebraMap (hf : f ∈ adelePiSchwartzBruhat K ι) :
    Continuous fun x : ι → 𝔸[K] ↦ ∑' γ : ι → K, f (x + fun i ↦ algebraMap K 𝔸[K] (γ i)) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨S, hS, hxS⟩ := exists_compact_mem_nhds x
  obtain ⟨u, hu, hfu⟩ := exists_summable_forall_norm_comp_linearEquiv_add_algebraMap_le
    (fun _ : Unit ↦ LinearEquiv.refl 𝔸[K] (ι → 𝔸[K])) (fun _ ↦ continuous_const) hf
    (isCompact_univ.prod hS)
  exact (continuousOn_tsum (fun γ ↦ ((continuous_of_mem_adelePiSchwartzBruhat hf).comp
    (continuous_add_const _)).continuousOn) hu fun γ y hy ↦ hfu γ ((), y) ⟨trivial, hy⟩)
    |>.continuousAt hxS

omit [Fintype ι] in
/-- The periodization `x ↦ ∑_{γ ∈ K^ι} f (x + γ)` is invariant under `K^ι`. No
summability is needed. -/
theorem tsum_comp_add_algebraMap_add (f : (ι → 𝔸[K]) → ℂ) (x : ι → 𝔸[K]) {h : ι → 𝔸[K]}
    (hh : h ∈ AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K) :
    ∑' γ : ι → K, f (x + h + fun i ↦ algebraMap K 𝔸[K] (γ i)) =
      ∑' γ : ι → K, f (x + fun i ↦ algebraMap K 𝔸[K] (γ i)) := by
  obtain ⟨ξ, rfl⟩ := (mem_pi_principalSubgroup_iff K).1 hh
  rw [← (Equiv.addLeft ξ).tsum_eq fun γ : ι → K ↦ f (x + fun i ↦ algebraMap K 𝔸[K] (γ i))]
  refine tsum_congr fun γ ↦ congrArg f ?_
  ext1 i
  simp [add_assoc]

/-- **Unfolding over `𝔸^ι / K^ι`**: for `f ∈ S(𝔸^ι)` the mean over `𝔸^ι / K^ι` of the periodization
`x ↦ ∑_{γ ∈ K^ι} f (x + γ)` is the integral of `f` for the self-dual Haar measure. -/
theorem quotientMean_tsum_comp_add_algebraMap (hf : f ∈ adelePiSchwartzBruhat K ι) :
    (AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K).quotientMean
        (fun x ↦ ∑' γ : ι → K, f (x + fun i ↦ algebraMap K 𝔸[K] (γ i))) =
      ∫ x, f x ∂Measure.pi fun _ : ι ↦ adeleSelfDualHaar K := by
  have hD := isAddFundamentalDomain_pi_adeleFundamentalDomain K (ι := ι)
    (Measure.pi fun _ : ι ↦ adeleSelfDualHaar K)
  let e : (ι → K) ≃ AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K :=
    Equiv.ofBijective (fun γ ↦ ⟨fun i ↦ algebraMap K 𝔸[K] (γ i),
      (mem_pi_principalSubgroup_iff K).2 ⟨γ, rfl⟩⟩) ⟨fun γ δ h ↦ funext fun i ↦
        (algebraMap K 𝔸[K]).injective (congrFun (congrArg Subtype.val h) i), fun ⟨x, hx⟩ ↦ by
          obtain ⟨ξ, rfl⟩ := (mem_pi_principalSubgroup_iff K).1 hx
          exact ⟨ξ, rfl⟩⟩
  rw [quotientMean_pi_principalSubgroup_eq_setAverage (Measure.pi fun _ : ι ↦ adeleSelfDualHaar K)
    (continuous_tsum_comp_add_algebraMap hf) (fun x _ h ↦ tsum_comp_add_algebraMap_add f x h),
    setAverage_eq, measureReal_def, Measure.pi_pi]
  simp only [adeleSelfDualHaar_adeleFundamentalDomain, Finset.prod_const_one, ENNReal.toReal_one,
    inv_one, one_smul]
  rw [hD.integral_eq_setIntegral_tsum (integrable_of_mem_adelePiSchwartzBruhat hf)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  beta_reduce
  rw [← e.tsum_eq]
  exact tsum_congr fun γ ↦ congrArg f (add_comm _ _)

end TauCeti.GlobalNumberFields
