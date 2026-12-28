/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.Lp.DenseSpan
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Extending Fourier multipliers from integrable frequency data

For `1 ≤ p < ∞`, inverse Fourier transforms of integrable frequency data which belong to
`Lᵖ` are dense in Bochner `Lᵖ`. A multiplier estimate on this full core therefore produces a
unique bounded operator with the same bound. Its action agrees with the inverse Fourier
integral on every core input, including inputs which are not spatially integrable.

`fourierInvLpDomain` keeps the integrable frequency datum, and `fourierInvLpDomain.toLp`
maps it to its inverse transform in `Lᵖ`. The extension uses this dense linear map directly;
no choice of a frequency datum for a spatial function is necessary.

For finite sums of inverse transforms with prescribed frequency supports, density in scalar
`Lᵖ` implies density in Bochner `Lᵖ` for every complex Banach space when `1 ≤ p < ∞`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public section

noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal NNReal SchwartzMap

namespace TauCeti

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {p : ℝ≥0∞}

/-- Integrable frequency data whose inverse Fourier transforms belong to `Lᵖ`. -/
def fourierInvLpDomain (V X : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (p : ℝ≥0∞) : Submodule ℂ (V → X) where
  carrier := {a | Integrable a volume ∧ MemLp (𝓕⁻ a) p volume}
  zero_mem' := by
    have hzero : 𝓕⁻ (0 : V → X) = 0 := by
      ext x
      simp [Real.fourierInv_eq]
    exact ⟨integrable_zero _ _ _, hzero.symm ▸ MemLp.zero⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, by rw [ha.1.fourierInv_add hb.1]; exact ha.2.add hb.2⟩
  smul_mem' c a ha :=
    ⟨ha.1.smul c, by simpa only [Real.fourierInv_const_smul] using ha.2.const_smul c⟩

/-- Membership in the inverse Fourier `Lᵖ` domain. -/
@[simp] theorem mem_fourierInvLpDomain {a : V → X} :
    a ∈ fourierInvLpDomain V X p ↔ Integrable a volume ∧ MemLp (𝓕⁻ a) p volume := Iff.rfl

namespace fourierInvLpDomain

/-- A datum in the inverse Fourier domain is integrable. -/
theorem integrable (a : fourierInvLpDomain V X p) : Integrable (a : V → X) volume :=
  (mem_fourierInvLpDomain.mp a.property).1

/-- The inverse transform of a datum in the domain belongs to `Lᵖ`. -/
theorem memLp (a : fourierInvLpDomain V X p) : MemLp (𝓕⁻ (a : V → X)) p volume :=
  (mem_fourierInvLpDomain.mp a.property).2

/-- Send an integrable frequency datum to the `Lᵖ` class of its inverse Fourier transform. -/
def toLp : fourierInvLpDomain V X p →ₗ[ℂ] Lp X p (volume : Measure V) where
  toFun a := (memLp a).toLp (𝓕⁻ (a : V → X))
  map_add' a b := by
    refine (MemLp.toLp_congr _ ((memLp a).add (memLp b)) ?_).trans
      ((memLp a).toLp_add (memLp b))
    exact Filter.Eventually.of_forall fun x ↦
      congrFun ((integrable a).fourierInv_add (integrable b)) x
  map_smul' c a := by
    refine (MemLp.toLp_congr _ ((memLp a).const_smul c) ?_).trans
      ((memLp a).toLp_const_smul c)
    exact Filter.Eventually.of_forall fun x ↦
      congrFun (Real.fourierInv_const_smul c (a : V → X)) x

/-- The representative of `toLp a` agrees almost everywhere with the inverse Fourier integral. -/
theorem toLp_ae (a : fourierInvLpDomain V X p) :
    (toLp a : V → X) =ᵐ[volume] 𝓕⁻ (a : V → X) := (memLp a).coeFn_toLp

/-- The inverse Fourier domain map sends a datum to the `Lᵖ` class of its inverse transform. -/
theorem toLp_def (a : fourierInvLpDomain V X p) :
    toLp a = (memLp a).toLp (𝓕⁻ (a : V → X)) := (rfl)

/-- For a finite exponent, the inverse Fourier image of integrable frequency data is dense
in Bochner `Lᵖ`. -/
theorem denseRange_toLp [CompleteSpace X] [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    DenseRange (toLp : fourierInvLpDomain V X p → Lp X p (volume : Measure V)) := by
  refine (SchwartzMap.denseRange_toLpCLM (F := X) hp).mono ?_
  rintro _ ⟨φ, rfl⟩
  have hφ : 𝓕⁻ (𝓕 (φ : V → X)) = (φ : V → X) := by
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]
  have hmem : MemLp (𝓕⁻ (𝓕 (φ : V → X))) p volume := by
    rw [hφ]
    exact φ.memLp p (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' volume
  refine ⟨⟨𝓕 (φ : V → X), ?_, hmem⟩, Lp.ext ?_⟩
  · rw [← SchwartzMap.fourier_coe]
    exact (𝓕 φ : 𝓢(V, X)).integrable
  · apply (toLp_ae _).trans
    rw [hφ]
    exact (φ.coeFn_toLp (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' volume).symm

end fourierInvLpDomain

open fourierInvLpDomain in
/-- Density of finite inverse Fourier sums with prescribed frequency supports transfers
from scalars to every complex Banach space for `1 ≤ p < ∞`. The sets may overlap. -/
theorem dense_sum_fourierInv_of_dense_scalar {ι : Type*} [CompleteSpace X] [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {Q : ι → Set V}
    (hd : Dense {f : Lp ℂ p (volume : Measure V) |
      ∃ (S : Finset ι) (a : S → fourierInvLpDomain V ℂ p),
        (∀ i : S, Function.support (a i : V → ℂ) ⊆ Q i.val) ∧
        f = ∑ i, fourierInvLpDomain.toLp (a i)}) :
    Dense {f : Lp X p (volume : Measure V) |
      ∃ (S : Finset ι) (a : S → fourierInvLpDomain V X p),
        (∀ i : S, Function.support (a i : V → X) ⊆ Q i.val) ∧
        f = ∑ i, fourierInvLpDomain.toLp (a i)} := by
  let M (i : ι) : Submodule ℂ (Lp X p (volume : Measure V)) :=
    ((Submodule.pi (Q i)ᶜ fun _ ↦ (⊥ : Submodule ℂ X)).comap
      (fourierInvLpDomain V X p).subtype).map fourierInvLpDomain.toLp
  have hmem (i : ι) (f) : f ∈ M i ↔ ∃ a : fourierInvLpDomain V X p,
      Function.support (a : V → X) ⊆ Q i ∧ toLp a = f := by
    simp only [M, Submodule.mem_map, Submodule.mem_comap, Submodule.mem_pi,
      Submodule.subtype_apply, Set.mem_compl_iff, Submodule.mem_bot, Function.support_subset_iff']
  have hM : Dense (↑(⨆ i, M i) : Set (Lp X p (volume : Measure V))) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff,
      ← Lp.topologicalClosure_span_compLp_toSpanSingleton_eq_top
        (𝕜 := ℂ) (E := X) (μ := (volume : Measure V)) hp]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨φ, x, rfl⟩
    let L := ContinuousLinearMap.toSpanSingleton ℂ x
    refine map_mem_closure (t := ↑(⨆ i, M i)) (L.compLpL p volume).continuous (hd φ) ?_
    rintro _ ⟨S, a, ha, rfl⟩
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i.val ?_
    let b : fourierInvLpDomain V X p :=
      ⟨fun ξ ↦ L ((a i : V → ℂ) ξ), mem_fourierInvLpDomain.mpr
        ⟨L.integrable_comp (integrable (a i)), by
          rw [funext (L.fourierInv_comp (integrable (a i)))]
          exact L.comp_memLp' (memLp (a i))⟩⟩
    refine (hmem _ _).mpr ⟨b, (Function.support_comp_subset (map_zero L) _).trans (ha i), ?_⟩
    apply Lp.ext
    refine (toLp_ae b).trans ?_
    filter_upwards [L.coeFn_compLpL (toLp (a i)), toLp_ae (a i)] with t ht ht'
    rw [ht, ht']
    exact L.fourierInv_comp (integrable (a i)) t
  refine hM.mono fun f hf ↦ ?_
  obtain ⟨g, hg, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp M f).mp hf
  choose a ha he using fun i ↦ (hmem i _).mp (hg i)
  refine ⟨g.support, fun i ↦ a i.val, fun i ↦ ha i.val, ?_⟩
  rw [Finsupp.sum, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun i _ ↦ (he i.val).symm

/-- A realization on integrable frequency data agrees with the Fourier multiplier formula
on Schwartz inputs. This requires neither a bound on the symbol nor a finite exponent. -/
theorem fourierMultiplier_apply_schwartz_of_frequency [CompleteSpace X] [Fact (1 ≤ p)]
    {m : V → X →L[ℂ] Y}
    {T : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V)}
    (hT : ∀ (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      (T (hap.toLp (𝓕⁻ a)) : V → Y) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m ξ (a ξ)))
    (f : 𝓢(V, X)) :
    (T (f.toLp p volume) : V → Y) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m ξ (𝓕 (f : V → X) ξ)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hF : 𝓕⁻ (𝓕 (f : V → X)) = (f : V → X) := by
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]
  have hf : MemLp (𝓕⁻ (𝓕 (f : V → X))) p volume := by
    rw [hF]
    exact f.memLp p hp0 volume
  have h := hT (𝓕 (f : V → X)) (by
    simpa only [SchwartzMap.fourier_coe] using (𝓕 f).integrable) hf
  simpa only [hF, ← SchwartzMap.toLp_of_ne_zero f hp0] using h

section Extension

variable [Fact (1 ≤ p)] {m : V → X →L[ℂ] Y} {C : ℝ≥0}

/-- A core estimate gives `Lᵖ` output for every integrable frequency datum in the core. -/
private theorem memLp_fourierInv_apply
    (hbound : ∀ a : V → X, Integrable a volume → MemLp (𝓕⁻ a) p volume →
      eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (a ξ))) p volume ≤ C * eLpNorm (𝓕⁻ a) p volume)
    (a : fourierInvLpDomain V X p) : MemLp (𝓕⁻ (fun ξ ↦ m ξ ((a : V → X) ξ))) p volume := by
  apply (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').2
  exact (hbound a (fourierInvLpDomain.integrable a) (fourierInvLpDomain.memLp a)).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (fourierInvLpDomain.memLp a).eLpNorm_lt_top)

private def multiplyCore
    (hint : ∀ a : V → X, Integrable a volume → MemLp (𝓕⁻ a) p volume →
      Integrable (fun ξ ↦ m ξ (a ξ)))
    (hbound : ∀ a : V → X, Integrable a volume → MemLp (𝓕⁻ a) p volume →
      eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (a ξ))) p volume ≤ C * eLpNorm (𝓕⁻ a) p volume) :
    fourierInvLpDomain V X p →ₗ[ℂ] fourierInvLpDomain V Y p where
  toFun a := ⟨fun ξ ↦ m ξ ((a : V → X) ξ),
    hint a (fourierInvLpDomain.integrable a) (fourierInvLpDomain.memLp a),
    memLp_fourierInv_apply hbound a⟩
  map_add' a b := Subtype.ext (by ext ξ; simp)
  map_smul' c a := Subtype.ext (by ext ξ; simp)

/-- A Fourier multiplier estimate on the full inverse Fourier `L¹` core extends uniquely
to Bochner `Lᵖ`, for `1 ≤ p < ∞`, without increasing the bound. The product integrability
hypothesis holds, in particular, for uniformly essentially bounded symbols strongly measurable
on each vector. No spatial integrability of the input is required. -/
theorem exists_fourierMultiplier_extension [CompleteSpace X] [CompleteSpace Y] (hp : p ≠ ∞)
    (hint : ∀ a : V → X, Integrable a volume → MemLp (𝓕⁻ a) p volume →
      Integrable (fun ξ ↦ m ξ (a ξ)))
    (hbound : ∀ a : V → X, Integrable a volume → MemLp (𝓕⁻ a) p volume →
      eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (a ξ))) p volume ≤ C * eLpNorm (𝓕⁻ a) p volume) :
    ∃ T : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V), ‖T‖ ≤ C ∧
      (∀ (a : V → X) (_ha : Integrable a volume) (hap : MemLp (𝓕⁻ a) p volume),
        (T (hap.toLp (𝓕⁻ a)) : V → Y) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m ξ (a ξ))) ∧
      ∀ S : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V),
        (∀ (a : V → X) (_ha : Integrable a volume) (hap : MemLp (𝓕⁻ a) p volume),
          (S (hap.toLp (𝓕⁻ a)) : V → Y) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m ξ (a ξ))) → S = T := by
  let e := fourierInvLpDomain.toLp (V := V) (X := X) (p := p)
  let f := fourierInvLpDomain.toLp.comp (multiplyCore hint hbound)
  have hd : DenseRange e := fourierInvLpDomain.denseRange_toLp hp
  have hf (a : fourierInvLpDomain V X p) :
      (f a : V → Y) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m ξ ((a : V → X) ξ)) :=
    fourierInvLpDomain.toLp_ae _
  have hnorm (a : fourierInvLpDomain V X p) : ‖f a‖ ≤ C * ‖e a‖ :=
    (memLp_fourierInv_apply hbound a).norm_toLp_le_of_eLpNorm_le
      (fourierInvLpDomain.toLp_ae a).symm
      (hbound a (fourierInvLpDomain.integrable a) (fourierInvLpDomain.memLp a))
  refine ⟨f.extendOfNorm e, LinearMap.opNorm_extendOfNorm_le hd C.val_nonneg hnorm,
    fun a ha hap ↦ ?_, fun S hS ↦ ?_⟩
  · exact (LinearMap.extendOfNorm_eq hd ⟨C, hnorm⟩ ⟨a, ha, hap⟩) ▸ hf ⟨a, ha, hap⟩
  · exact (LinearMap.extendOfNorm_unique hd C hnorm S (LinearMap.ext fun a ↦
      Lp.ext ((hS a (fourierInvLpDomain.integrable a)
        (fourierInvLpDomain.memLp a)).trans (hf a).symm))).symm

end Extension

end TauCeti

namespace ContinuousLinearMap

variable {V X Y Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Composing full-core Fourier multiplier realizations composes their symbols on the core,
provided the intermediate frequency datum is integrable. -/
theorem comp_apply_of_fourier
    (S : Lp Y p (volume : Measure V) →L[ℂ] Lp Z p (volume : Measure V))
    (T : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V))
    {m : V → X →L[ℂ] Y} {n : V → Y →L[ℂ] Z}
    (hT : ∀ (a : V → X) (_ha : Integrable a volume) (hap : MemLp (𝓕⁻ a) p volume),
      (T (hap.toLp (𝓕⁻ a)) : V → Y) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m ξ (a ξ)))
    (hS : ∀ (b : V → Y) (_hb : Integrable b volume) (hbp : MemLp (𝓕⁻ b) p volume),
      (S (hbp.toLp (𝓕⁻ b)) : V → Z) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ n ξ (b ξ)))
    (a : V → X) (ha : Integrable a volume) (hap : MemLp (𝓕⁻ a) p volume)
    (hint : Integrable (fun ξ ↦ m ξ (a ξ)) volume) :
    (S (T (hap.toLp (𝓕⁻ a))) : V → Z) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ n ξ (m ξ (a ξ))) := by
  have hTa := hT a ha hap
  have hbp := (Lp.memLp (T (hap.toLp (𝓕⁻ a)))).ae_eq hTa
  have hclass : T (hap.toLp (𝓕⁻ a)) = hbp.toLp _ :=
    Lp.ext (hTa.trans hbp.coeFn_toLp.symm)
  rw [hclass]
  exact hS _ hint hbp

end ContinuousLinearMap
