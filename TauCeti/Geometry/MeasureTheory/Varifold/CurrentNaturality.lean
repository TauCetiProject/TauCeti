/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Current
public import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Naturality of the varifold of a Euclidean current

Passing from a locally integral current to its unoriented varifold commutes with restriction
to a smaller open set and multiplication by a natural number. Reversing the orientation
leaves the varifold unchanged.
-/

public section

noncomputable section

open MeasureTheory Set TestFunction TopologicalSpace
open scoped Distributions ENNReal
open TauCeti

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω Ω' : Opens E} {k : ℕ}

local notation "G" => Euclidean.grassmannian ℝ E k
local notation "C(" U ")" => 𝓓(U, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ

/-- Restriction to a smaller open set acts on a frame current by keeping its multiplicity and
frame and changing the domain of its test forms. -/
theorem frameCurrent_comp_monoCLM {θ : E → ℝ} {τ : E → Fin k → E}
    (h : Ω' ≤ Ω) (hθ : LocallyIntegrableOn θ Ω μHE[k]) (hτ : Measurable τ)
    (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) :
    (frameCurrent θ τ : C(Ω)) ∘L (monoCLM ℝ : 𝓓(Ω', E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _) =
      (frameCurrent θ τ : C(Ω')) := by
  ext ω
  rw [ContinuousLinearMap.comp_apply, frameCurrent_apply hθ hτ hτo,
    frameCurrent_apply (hθ.mono_set h) hτ hτo]
  simp [monoCLM_apply, h]

/-- Restricting an integer-rectifiable current to a smaller open set preserves
integer rectifiability. -/
theorem IsIntegerRectifiable.comp_monoCLM {T : C(Ω)} (hT : IsIntegerRectifiable T)
    (h : Ω' ≤ Ω) :
    IsIntegerRectifiable
      (T ∘L (monoCLM ℝ : 𝓓(Ω', E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) := by
  obtain ⟨θ, τ, hθm, hτ, hS, hθ, hτo, hc, hTf⟩ := isIntegerRectifiable_iff.mp hT
  refine isIntegerRectifiable_iff.mpr
    ⟨θ, τ, hθm, hτ, hS, hθ.mono_set h, hτo, hc.mono (fun _ hx h'x ↦ hx (h h'x)), ?_⟩
  rw [hTf, frameCurrent_comp_monoCLM h hθ hτ]
  exact fun x hx ↦ hτo x (by exact_mod_cast hx)

/-- Restricting a locally integral current to a smaller open set preserves local integrality. -/
theorem IsLocallyIntegral.comp_monoCLM {T : C(Ω)} (hT : IsLocallyIntegral T) (h : Ω' ≤ Ω) :
    IsLocallyIntegral
      (T ∘L (monoCLM ℝ : 𝓓(Ω', E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) := by
  cases k with
  | zero =>
    exact isLocallyIntegral_finZero_iff.mpr
      ((isLocallyIntegral_finZero_iff.mp hT).comp_monoCLM h)
  | succ k =>
    obtain ⟨hT', hBoundary⟩ := isLocallyIntegral_succ_iff.mp hT
    refine isLocallyIntegral_succ_iff.mpr ⟨hT'.comp_monoCLM h, ?_⟩
    rw [ContinuousLinearMap.comp_monoCLM_comp_extDerivCLM]
    exact hBoundary.comp_monoCLM h

/-- Restricting the positions of a frame graph measure commutes with its construction. -/
theorem frameVarifold_comap_inclusion (μ : Measure Ω) {τ : E → Fin k → E}
    (hτ : Measurable τ) (h : Ω' ≤ Ω) :
    frameVarifold (μ.comap (inclusion h)) τ = Euclidean.restrictOpens (frameVarifold μ τ) h := by
  let i : Ω' → Ω := inclusion h
  let j : Ω' × G → Ω × G := Prod.map i id
  let e : Ω × G → Ω × (E →L[ℝ] E) := Prod.map id Subtype.val
  let e' : Ω' × G → Ω' × (E →L[ℝ] E) := Prod.map id Subtype.val
  have hi : MeasurableEmbedding i := Ω'.isOpen.measurableSet.measurableEmbedding_inclusion h
  have hj : MeasurableEmbedding j := Euclidean.measurableEmbedding_inclusion_prodMap h
  have he : MeasurableEmbedding e := measurableEmbedding_grassmann_inclusion
  have he' : MeasurableEmbedding e' := measurableEmbedding_grassmann_inclusion
  ext s hs
  rw [Euclidean.restrictOpens_apply h, frameVarifold_def, frameVarifold_def]
  change ((μ.comap i).map (frameLift τ)).comap e' s =
    (μ.map (frameLift τ)).comap e (j '' s)
  rw [he'.comap_apply, he.comap_apply,
    Measure.map_apply (measurable_frameLift hτ) (he'.measurableSet_image.mpr hs),
    Measure.map_apply (measurable_frameLift hτ)
      (he.measurableSet_image.mpr (hj.measurableSet_image.mpr hs)), hi.comap_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨p, hp, hEq⟩, rfl⟩
    refine ⟨j p, mem_image_of_mem j hp, ?_⟩
    simpa [i, j, e, e', Prod.map_apply'] using congrArg (Prod.map i id) hEq
  · rintro ⟨p, ⟨q, hq, rfl⟩, hEq⟩
    have hx : i q.1 = x := by simpa [e, j] using congrArg Prod.fst hEq
    refine ⟨q.1, ⟨q, hq, ?_⟩, hx⟩
    apply Prod.ext
    · simp [e']
    · simpa [i, e, j, e', ← hx] using congrArg Prod.snd hEq

/-- Forgetting the orientation commutes with restriction to a smaller open set. -/
theorem IsIntegerRectifiable.toVarifold_comp_monoCLM {T : C(Ω)} (hT : IsIntegerRectifiable T)
    (h : Ω' ≤ Ω) :
    (hT.comp_monoCLM h).toVarifold = Euclidean.restrictOpens hT.toVarifold h := by
  obtain ⟨θ, τ, hθm, hτ, hS, hθ, hτo, hc, hTf⟩ := isIntegerRectifiable_iff.mp hT
  have hθ' := hθ.mono_set h
  have hc' := hc.mono (fun _ hx h'x ↦ hx (h h'x))
  have hTf' : (T ∘L (monoCLM ℝ : 𝓓(Ω', E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) =
      (frameCurrent (fun x ↦ (θ x : ℝ)) τ : C(Ω')) := by
    rw [hTf]
    exact frameCurrent_comp_monoCLM h hθ hτ fun x hx ↦ hτo x (by exact_mod_cast hx)
  rw [(hT.comp_monoCLM h).toVarifold_eq_frameVarifold hθm hτ hS hθ' hτo hc' hTf',
    hT.toVarifold_eq_frameVarifold hθm hτ hS hθ hτo hc hTf,
    ← frameVarifold_comap_inclusion _ hτ h,
    hTf', hTf, massMeasure_frameCurrent_intCast hθ hτ hτo,
    massMeasure_frameCurrent_intCast hθ' hτ hτo]
  congr 1
  exact (Measure.comap_inclusion_comap_subtype_coe Ω.isOpen.measurableSet h _).symm

/-- Restricting a locally integral current restricts its varifold to the same open set. -/
theorem IsLocallyIntegral.toVarifold_comp_monoCLM {T : C(Ω)} (hT : IsLocallyIntegral T)
    (h : Ω' ≤ Ω) :
    (hT.comp_monoCLM h).toVarifold = Euclidean.restrictOpens hT.toVarifold h := by
  simpa only [IsLocallyIntegral.toVarifold] using
    hT.isIntegerRectifiable.toVarifold_comp_monoCLM h

/-- Reversing the orientation of a current gives the same unoriented varifold. -/
@[simp]
theorem IsIntegerRectifiable.toVarifold_neg {T : C(Ω)} (hT : IsIntegerRectifiable T) :
    hT.neg.toVarifold = hT.toVarifold := by
  obtain ⟨θ, τ, hθm, hτ, hS, hθ, hτo, hc, hTf⟩ := isIntegerRectifiable_iff.mp hT
  have hneg : -T = (frameCurrent (fun x ↦ (((-θ) x : ℤ) : ℝ)) τ : C(Ω)) := by
    rw [hTf, ← frameCurrent_neg]
    congr 1
    funext x
    simp
  have hθ' : LocallyIntegrableOn (fun x ↦ (((-θ) x : ℤ) : ℝ)) Ω μHE[k] := by
    convert hθ.neg using 1
    funext x
    simp
  rw [hT.toVarifold_eq_frameVarifold hθm hτ hS hθ hτo hc hTf,
    hT.neg.toVarifold_eq_frameVarifold hθm.neg hτ (by simpa using hS) hθ'
      (by simpa using hτo) (by simpa using hc) hneg, massMeasure_neg]

/-- Reversing the orientation of a locally integral current gives the same varifold. -/
@[simp]
theorem IsLocallyIntegral.toVarifold_neg {T : C(Ω)} (hT : IsLocallyIntegral T) :
    hT.neg.toVarifold = hT.toVarifold := by
  simpa only [IsLocallyIntegral.toVarifold] using hT.isIntegerRectifiable.toVarifold_neg

/-- Scaling the position measure scales its frame graph measure. -/
theorem frameVarifold_smul (μ : Measure Ω) {τ : E → Fin k → E}
    (hτ : Measurable τ) (a : ℝ≥0∞) :
    frameVarifold (a • μ) τ = a • frameVarifold μ τ := by
  rw [frameVarifold_def, frameVarifold_def,
    Measure.map_smul a (measurable_frameLift hτ).aemeasurable, Measure.comap_smul]

/-- Natural multiples of integer-rectifiable currents are integer-rectifiable. -/
theorem IsIntegerRectifiable.nsmul {T : C(Ω)} (hT : IsIntegerRectifiable T) (n : ℕ) :
    IsIntegerRectifiable (n • T) :=
  mem_integerRectifiableCurrents.mp
    ((integerRectifiableCurrents Ω ⊤ k).nsmul_mem (mem_integerRectifiableCurrents.mpr hT) n)

/-- Natural multiples of locally integral currents are locally integral. -/
theorem IsLocallyIntegral.nsmul {T : C(Ω)} (hT : IsLocallyIntegral T) (n : ℕ) :
    IsLocallyIntegral (n • T) :=
  mem_locallyIntegralCurrents.mp
    ((locallyIntegralCurrents Ω k).nsmul_mem (mem_locallyIntegralCurrents.mpr hT) n)

/-- The unoriented varifold scales by the same factor as the natural multiplicity of a current. -/
theorem IsIntegerRectifiable.toVarifold_nsmul {T : C(Ω)} (hT : IsIntegerRectifiable T) (n : ℕ) :
    (hT.nsmul n).toVarifold = (n : ℝ≥0∞) • hT.toVarifold := by
  obtain ⟨θ, τ, hθm, hτ, hS, hθ, hτo, hc, hTf⟩ := isIntegerRectifiable_iff.mp hT
  let θ' : E → ℤ := fun x ↦ (n : ℤ) * θ x
  have hθ'm : Measurable θ' := measurable_const.mul hθm
  have hθ' : LocallyIntegrableOn (fun x ↦ (θ' x : ℝ)) Ω μHE[k] := by
    convert hθ.smul (n : ℝ) using 1
    funext x
    simp [θ', smul_eq_mul]
  have hτo' (x : E) (hx : θ' x ≠ 0) : Orthonormal ℝ (τ x) :=
    hτo x fun hz ↦ hx (by simp [θ', hz])
  have hS' : CountablyRectifiable k {x | θ' x ≠ 0} := by
    by_cases hn : n = 0
    · simp [hn, θ', CountablyRectifiable.empty]
    · simpa [θ', hn] using hS
  have hc' : ∀ᵐ x ∂μHE[k], x ∈ Ω → θ' x ≠ 0 →
      DensityZeroOutsideCones k {y | θ' y ≠ 0} x (Submodule.span ℝ (range (τ x))) := by
    by_cases hn : n = 0
    · simp [hn, θ']
    · simpa [θ', hn] using hc
  have hT' : n • T = (frameCurrent (fun x ↦ (θ' x : ℝ)) τ : C(Ω)) := by
    ext ω
    rw [hTf, FunLike.coe_smul, Pi.smul_apply,
      frameCurrent_apply hθ hτ (fun x hx ↦ hτo x (by exact_mod_cast hx)),
      frameCurrent_apply hθ' hτ (fun x hx ↦ hτo' x (by exact_mod_cast hx))]
    simp only [θ', Int.cast_mul, Int.cast_natCast, nsmul_eq_mul, mul_assoc,
      integral_const_mul]
  rw [hT.toVarifold_eq_frameVarifold hθm hτ hS hθ hτo hc hTf,
    (hT.nsmul n).toVarifold_eq_frameVarifold hθ'm hτ hS' hθ' hτo' hc' hT',
    ← frameVarifold_smul _ hτ, hT', hTf, massMeasure_frameCurrent_intCast hθ' hτ hτo',
    massMeasure_frameCurrent_intCast hθ hτ hτo, ← Measure.comap_smul,
    ← withDensity_smul' (n : ℝ≥0∞) (fun x ↦ ((θ x).natAbs : ℝ≥0∞)) (by simp)]
  congr 3
  funext x
  simp [θ', Int.natAbs_mul, Nat.cast_mul, smul_eq_mul]

/-- Multiplying a locally integral current by a natural number multiplies its varifold by the same
number. -/
theorem IsLocallyIntegral.toVarifold_nsmul {T : C(Ω)} (hT : IsLocallyIntegral T) (n : ℕ) :
    (hT.nsmul n).toVarifold = (n : ℝ≥0∞) • hT.toVarifold := by
  simpa only [IsLocallyIntegral.toVarifold] using hT.isIntegerRectifiable.toVarifold_nsmul n

end Distribution
