/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Current.Basic
import TauCeti.Analysis.Distribution.Mass.Restriction

/-!
# Naturality of the varifold of a Euclidean current

Passing from a locally integral current to its unoriented varifold commutes with restriction
to a smaller open set and multiplication by an integer, using its absolute value on measures.
Reversing the orientation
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
  have he : MeasurableEmbedding e := measurableEmbedding_prodMap_id_subtypeVal
  have he' : MeasurableEmbedding e' := measurableEmbedding_prodMap_id_subtypeVal
  ext s hs
  rw [Euclidean.restrictOpens_apply h, frameVarifold_def, frameVarifold_def]
  -- Name the four product maps in the unfolded comap equation; only their coordinates differ.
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
    ← frameVarifold_comap_inclusion _ hτ h]
  congr 1
  -- The mass restriction theorem uses linear maps; the continuous compositions agree pointwise.
  rw [massMeasure_congr
    (S := (T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] ℝ).comp
      (monoCLM ℝ : 𝓓(Ω', E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _).toLinearMap)
    (by simp [ContinuousLinearMap.coe_comp]),
    massMeasure_congr (T := T) (ContinuousLinearMap.coe_coe _).symm]
  exact massMeasure_comp_monoCLM hT.hasLocallyFiniteMass h

/-- Restricting a locally integral current restricts its varifold to the same open set. -/
theorem IsLocallyIntegral.toVarifold_comp_monoCLM {T : C(Ω)} (hT : IsLocallyIntegral T)
    (h : Ω' ≤ Ω) :
    (hT.comp_monoCLM h).toVarifold = Euclidean.restrictOpens hT.toVarifold h := by
  simpa only [IsLocallyIntegral.toVarifold_def] using
    hT.isIntegerRectifiable.toVarifold_comp_monoCLM h

/-- Scaling the position measure scales its frame graph measure. -/
theorem frameVarifold_smul (μ : Measure Ω) {τ : E → Fin k → E}
    (hτ : Measurable τ) (a : ℝ≥0∞) :
    frameVarifold (a • μ) τ = a • frameVarifold μ τ := by
  rw [frameVarifold_def, frameVarifold_def,
    Measure.map_smul a (measurable_frameLift hτ).aemeasurable, Measure.comap_smul]

/-- The unoriented varifold scales by the absolute integer multiplicity of a current. -/
@[simp]
theorem IsIntegerRectifiable.toVarifold_zsmul {T : C(Ω)} (hT : IsIntegerRectifiable T) (n : ℤ) :
    (hT.zsmul n).toVarifold = (n.natAbs : ℝ≥0∞) • hT.toVarifold := by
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
    simp only [θ', Int.cast_mul, zsmul_eq_mul, mul_assoc,
      integral_const_mul]
  rw [hT.toVarifold_eq_frameVarifold hθm hτ hS hθ hτo hc hTf,
    (hT.zsmul n).toVarifold_eq_frameVarifold hθ'm hτ hS' hθ' hτo' hc' hT',
    ← frameVarifold_smul _ hτ, hT', hTf, massMeasure_frameCurrent_intCast hθ' hτ hτo',
    massMeasure_frameCurrent_intCast hθ hτ hτo, ← Measure.comap_smul,
    ← withDensity_smul' (n.natAbs : ℝ≥0∞) (fun x ↦ ((θ x).natAbs : ℝ≥0∞)) (by simp)]
  congr 3
  funext x
  simp [θ', Int.natAbs_mul, Nat.cast_mul, smul_eq_mul]

/-- Integer scaling multiplies the varifold by the absolute value of the scalar. -/
@[simp]
theorem IsLocallyIntegral.toVarifold_zsmul {T : C(Ω)} (hT : IsLocallyIntegral T) (n : ℤ) :
    (hT.zsmul n).toVarifold = (n.natAbs : ℝ≥0∞) • hT.toVarifold := by
  simpa only [IsLocallyIntegral.toVarifold_def] using hT.isIntegerRectifiable.toVarifold_zsmul n

/-- Reversing orientation preserves the associated varifold. -/
@[simp]
theorem IsIntegerRectifiable.toVarifold_neg {T : C(Ω)} (hT : IsIntegerRectifiable T) :
    hT.neg.toVarifold = hT.toVarifold := by
  simpa using hT.toVarifold_zsmul (-1)

/-- Reversing orientation preserves a locally integral current's varifold. -/
@[simp]
theorem IsLocallyIntegral.toVarifold_neg {T : C(Ω)} (hT : IsLocallyIntegral T) :
    hT.neg.toVarifold = hT.toVarifold := by
  simpa only [IsLocallyIntegral.toVarifold_def] using hT.isIntegerRectifiable.toVarifold_neg

/-- Natural scaling multiplies the associated varifold by the scalar. -/
@[simp]
theorem IsIntegerRectifiable.toVarifold_nsmul {T : C(Ω)} (hT : IsIntegerRectifiable T) (n : ℕ) :
    (hT.nsmul n).toVarifold = (n : ℝ≥0∞) • hT.toVarifold := by
  simpa using hT.toVarifold_zsmul (n : ℤ)

/-- Natural scaling multiplies a locally integral current's varifold by the scalar. -/
@[simp]
theorem IsLocallyIntegral.toVarifold_nsmul {T : C(Ω)} (hT : IsLocallyIntegral T) (n : ℕ) :
    (hT.nsmul n).toVarifold = (n : ℝ≥0∞) • hT.toVarifold := by
  simpa only [IsLocallyIntegral.toVarifold_def] using hT.isIntegerRectifiable.toVarifold_nsmul n

end Distribution
