/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation

import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ModuleCovolume

/-!
# Poisson summation on a power of the mixed space

Let `K` be a number field with mixed space `mixedSpace K = ℝ^r₁ × ℂ^r₂`, let `ι` be a finite type
and let `Lᵢ` be a full lattice of the mixed space for each `i : ι`. This file proves Poisson
summation for the product lattice `∏ᵢ Lᵢ` of `(mixedSpace K)^ι`, for the Euclidean pairing
`⟨u, m⟩ = ∑ᵢ mixedInner K uᵢ mᵢ` and the measure `volume`
(`tsum_pi_eq_tsum_pi_mixedDual`): for a Schwartz function `f` and `v ∈ (mixedSpace K)^ι`,

`∑_{ℓ ∈ ∏ Lᵢ} f (v + ℓ) = (∏ᵢ covolume Lᵢ)⁻¹ ∑_{m ∈ ∏ Lᵢ^∨} 𝓕 f (m) exp (2πi ⟨v, m⟩)`,

where `Lᵢ^∨ = mixedDual K Lᵢ` and `𝓕 f (m) = ∫ 𝐞 (-⟨u, m⟩) f u du`. Both sides converge
(`summable_pi_poisson_left`, `summable_pi_poisson_right`).

The space `(mixedSpace K)^ι` carries the sup norm, so Poisson summation for a lattice of a Euclidean
space (`SchwartzMap.tsum_eq_tsum_dual_fourier`) is applied in the Euclidean model
`PiLp 2 (fun _ ↦ euclidean.mixedSpace K)`, read on `(mixedSpace K)^ι` through Mathlib's
`euclidean.toMixed` in each coordinate. That map carries the inner product to `⟨·, ·⟩`, the
lattice spanned by the product of `ℤ`-bases of the `Lᵢ` to `∏ Lᵢ`, and its dual lattice to
`∏ Lᵢ^∨`. It carries `volume` to a multiple of `volume`, by uniqueness of Haar measure, and the
multiple cancels between the covolume and the transform. The covolume of `∏ Lᵢ` is `∏ᵢ covolume Lᵢ`,
since the fundamental parallelepiped of a product basis is the product of the parallelepipeds.

This is the archimedean input of Poisson summation on `𝔸_K^ι`, where the archimedean factor of a
Schwartz–Bruhat function is a Schwartz function on `(mixedSpace K)^ι` that need not be a product
of functions of the coordinates.

## Main statements

* `TauCeti.NumberField.mixedEmbedding.summable_pi_poisson_left`,
  `TauCeti.NumberField.mixedEmbedding.summable_pi_poisson_right`: the two sides converge.
* `TauCeti.NumberField.mixedEmbedding.tsum_pi_eq_tsum_pi_mixedDual`: Poisson summation over
  `∏ᵢ Lᵢ`.

## References

* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Ch. VII,
  Corollary 2.6.
-/

public section

open Complex MeasureTheory Module NumberField NumberField.mixedEmbedding
open scoped Real RealInnerProductSpace SchwartzMap FourierTransform

namespace TauCeti.NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]


/-! ### The Euclidean model of `(mixedSpace K)^ι` -/

open scoped Classical in
variable (K ι) in
/-- The Euclidean model `PiLp 2 (fun _ ↦ euclidean.mixedSpace K)` of `(mixedSpace K)^ι`. -/
private abbrev EucPi : Type _ := PiLp 2 (fun _ : ι ↦ euclidean.mixedSpace K)

open scoped Classical in
omit [Fintype ι] in
/-- The Euclidean model carries the Borel structure of the product; instance search does not find
it through the instances of the factors on its own. -/
private instance [Finite ι] : BorelSpace (EucPi K ι) :=
  PiLp.borelSpace 2

open scoped Classical in
variable (K ι) in
/-- The Euclidean model `PiLp 2 (fun _ ↦ euclidean.mixedSpace K)`, read on `(mixedSpace K)^ι`
through `euclidean.toMixed` in each coordinate. -/
private noncomputable def piToMixed : EucPi K ι ≃L[ℝ] (ι → mixedSpace K) :=
  (PiLp.continuousLinearEquiv 2 ℝ _).trans
    (ContinuousLinearEquiv.piCongrRight fun _ ↦ euclidean.toMixed K)

open scoped Classical in
omit [Fintype ι] in
private theorem piToMixed_apply (x : EucPi K ι) (i : ι) :
    piToMixed K ι x i = euclidean.toMixed K (x.ofLp i) :=
  rfl

open scoped Classical in
/-- The inner product of the Euclidean model is `∑ᵢ mixedInner K uᵢ mᵢ` on `(mixedSpace K)^ι`. -/
private theorem inner_eq_sum_mixedInner (x y : EucPi K ι) :
    ⟪x, y⟫ = ∑ i, mixedInner K (piToMixed K ι x i) (piToMixed K ι y i) := by
  simp [PiLp.inner_apply, piToMixed_apply]

/-! ### The product lattice -/

open scoped Classical in
/-- The product of the `ℝ`-bases of the mixed space given by `ℤ`-bases of the lattices `Lᵢ`. -/
private noncomputable def piBasis
    (L : ι → Submodule ℤ (mixedSpace K)) [∀ i, DiscreteTopology (L i)]
    [∀ i, IsZLattice (E := mixedSpace K) ℝ (L i)] :
    Basis (Σ i, Free.ChooseBasisIndex ℤ (L i)) ℝ (ι → mixedSpace K) :=
  Pi.basis fun i ↦ Basis.ofZLatticeBasis ℝ (L i) (Free.chooseBasis ℤ (L i))

open scoped Classical in
/-- The `ℤ`-span of the product basis is the product lattice `∏ᵢ Lᵢ`. -/
private theorem mem_span_piBasis
    (L : ι → Submodule ℤ (mixedSpace K)) [∀ i, DiscreteTopology (L i)]
    [∀ i, IsZLattice (E := mixedSpace K) ℝ (L i)] {x : ι → mixedSpace K} :
    x ∈ Submodule.span ℤ (Set.range (piBasis L)) ↔ ∀ i, x i ∈ L i := by
  simp_rw [Basis.mem_span_iff_repr_mem, Sigma.forall, piBasis, Pi.basis_repr]
  refine forall_congr' fun i ↦ ?_
  have h := Basis.mem_span_iff_repr_mem ℤ
    (Basis.ofZLatticeBasis ℝ (L i) (Free.chooseBasis ℤ (L i))) (x i)
  rw [Basis.ofZLatticeBasis_span] at h
  exact h.symm

open scoped Classical in
/-- The fundamental parallelepiped of the product basis is the product of the parallelepipeds. -/
private theorem fundamentalDomain_piBasis
    (L : ι → Submodule ℤ (mixedSpace K)) [∀ i, DiscreteTopology (L i)]
    [∀ i, IsZLattice (E := mixedSpace K) ℝ (L i)] :
    ZSpan.fundamentalDomain (piBasis L) =
      Set.univ.pi fun i ↦ ZSpan.fundamentalDomain
        (Basis.ofZLatticeBasis ℝ (L i) (Free.chooseBasis ℤ (L i))) := by
  ext x
  simp only [ZSpan.mem_fundamentalDomain, Set.mem_pi, Set.mem_univ, true_implies, Sigma.forall,
    piBasis, Pi.basis_repr]

open scoped Classical in
omit [Fintype ι] in
/-- The covolume of a full lattice of the mixed space is the volume of the parallelepiped of the
`ℝ`-basis given by a `ℤ`-basis of it. -/
private theorem covolume_eq_measureReal
    (L : ι → Submodule ℤ (mixedSpace K)) [∀ i, DiscreteTopology (L i)]
    [∀ i, IsZLattice (E := mixedSpace K) ℝ (L i)] (i : ι) :
    ZLattice.covolume (L i) = volume.real (ZSpan.fundamentalDomain
      (Basis.ofZLatticeBasis ℝ (L i) (Free.chooseBasis ℤ (L i)))) := by
  set b := Free.chooseBasis ℤ (L i)
  have hb : Subtype.val ∘ b = Basis.ofZLatticeBasis ℝ (L i) b :=
    funext fun j ↦ (Basis.ofZLatticeBasis_apply ℝ (L i) b j).symm
  rw [ZLattice.covolume_eq_det_mul_measureReal (L i) volume b (Basis.ofZLatticeBasis ℝ (L i) b), hb,
    Basis.det_self, abs_one, one_mul]

open scoped Classical in
/-- The product lattice `∏ᵢ Lᵢ`, pulled back to the Euclidean model. -/
private noncomputable abbrev piLattice
    (L : ι → Submodule ℤ (mixedSpace K)) [∀ i, DiscreteTopology (L i)]
    [∀ i, IsZLattice (E := mixedSpace K) ℝ (L i)] : Submodule ℤ (EucPi K ι) :=
  ZLattice.comap ℝ (Submodule.span ℤ (Set.range (piBasis L))) (piToMixed K ι).toLinearMap

open scoped Classical in
private theorem mem_piLattice
    (L : ι → Submodule ℤ (mixedSpace K)) [∀ i, DiscreteTopology (L i)]
    [∀ i, IsZLattice (E := mixedSpace K) ℝ (L i)] {x : EucPi K ι} :
    x ∈ piLattice L ↔ ∀ i, piToMixed K ι x i ∈ L i := by
  rw [ZLattice.mem_comap, ← mem_span_piBasis]
  rfl

open scoped Classical in
/-- **The dual of the product lattice is the product of the duals**. -/
private theorem mem_dual_piLattice
    (L : ι → Submodule ℤ (mixedSpace K)) [∀ i, DiscreteTopology (L i)]
    [∀ i, IsZLattice (E := mixedSpace K) ℝ (L i)] {m : EucPi K ι} :
    m ∈ ZLattice.dual (piLattice L) ↔ ∀ i, piToMixed K ι m i ∈ mixedDual K (L i) := by
  rw [ZLattice.mem_dual]
  refine ⟨fun h i ↦ mem_mixedDual.2 fun x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · -- Test against the point with coordinate `x` at `i` and `0` elsewhere.
    have hy : (piToMixed K ι).symm (Pi.single i x) ∈ piLattice L := by
      rw [mem_piLattice, ContinuousLinearEquiv.apply_symm_apply]
      intro j
      rcases eq_or_ne j i with rfl | hj
      · simpa using hx
      · simp [hj]
    obtain ⟨n, hn⟩ := h _ hy
    refine ⟨n, ?_⟩
    rw [← hn, inner_eq_sum_mixedInner, ContinuousLinearEquiv.apply_symm_apply,
      Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp), Pi.single_eq_same, mixedInner_comm]
    rw [Pi.single_eq_of_ne hj, ← mixedInnerBilin_apply, map_zero]
  · choose n hn using fun i ↦ mem_mixedDual.1 (h i) _ ((mem_piLattice L).1 hy i)
    refine ⟨∑ i, n i, ?_⟩
    rw [inner_eq_sum_mixedInner, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mixedInner_comm, hn]

open scoped Classical in
/-- The product lattice is `∏ᵢ Lᵢ`. -/
private noncomputable def piLatticeEquiv
    (L : ι → Submodule ℤ (mixedSpace K)) [∀ i, DiscreteTopology (L i)]
    [∀ i, IsZLattice (E := mixedSpace K) ℝ (L i)] : piLattice L ≃ ((i : ι) → L i) :=
  ((piToMixed K ι).toEquiv.subtypeEquiv (q := fun u ↦ ∀ i, u i ∈ L i)
    fun _ ↦ mem_piLattice L).trans Equiv.subtypePiEquivPi

open scoped Classical in
private theorem coe_piLatticeEquiv
    (L : ι → Submodule ℤ (mixedSpace K)) [∀ i, DiscreteTopology (L i)]
    [∀ i, IsZLattice (E := mixedSpace K) ℝ (L i)] (ℓ : piLattice L) (i : ι) :
    (piLatticeEquiv L ℓ i : mixedSpace K) = piToMixed K ι ℓ i :=
  rfl

open scoped Classical in
/-- The dual of the product lattice is `∏ᵢ Lᵢ^∨`. -/
private noncomputable def dualPiLatticeEquiv
    (L : ι → Submodule ℤ (mixedSpace K)) [∀ i, DiscreteTopology (L i)]
    [∀ i, IsZLattice (E := mixedSpace K) ℝ (L i)] :
    ZLattice.dual (piLattice L) ≃ ((i : ι) → mixedDual K (L i)) :=
  ((piToMixed K ι).toEquiv.subtypeEquiv (q := fun u ↦ ∀ i, u i ∈ mixedDual K (L i))
    fun _ ↦ mem_dual_piLattice L).trans Equiv.subtypePiEquivPi

open scoped Classical in
private theorem coe_dualPiLatticeEquiv
    (L : ι → Submodule ℤ (mixedSpace K)) [∀ i, DiscreteTopology (L i)]
    [∀ i, IsZLattice (E := mixedSpace K) ℝ (L i)] (m : ZLattice.dual (piLattice L)) (i : ι) :
    (dualPiLatticeEquiv L m i : mixedSpace K) = piToMixed K ι m i :=
  rfl

/-! ### Measures -/

open scoped Classical in
variable (K ι) in
/-- The ratio of the image of the volume of the Euclidean model to the volume of
`(mixedSpace K)^ι`. -/
private noncomputable def piScale : NNReal :=
  ((volume : Measure (EucPi K ι)).map (piToMixed K ι)).addHaarScalarFactor volume

open scoped Classical in
private instance : ((volume : Measure (EucPi K ι)).map (piToMixed K ι)).IsAddHaarMeasure :=
  (piToMixed K ι).isAddHaarMeasure_map volume

open scoped Classical in
private theorem map_volume_piToMixed :
    (volume : Measure (EucPi K ι)).map (piToMixed K ι) = piScale K ι • volume :=
  Measure.isAddLeftInvariant_eq_smul _ _

open scoped Classical in
private theorem piScale_ne_zero : (piScale K ι : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (NNReal.coe_ne_zero.2
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne')

open scoped Classical in
/-- The covolume of the product lattice in the Euclidean model. -/
private theorem covolume_piLattice
    (L : ι → Submodule ℤ (mixedSpace K)) [∀ i, DiscreteTopology (L i)]
    [∀ i, IsZLattice (E := mixedSpace K) ℝ (L i)] :
    ZLattice.covolume (piLattice L) = piScale K ι * ∏ i, ZLattice.covolume (L i) := by
  have he : MeasurePreserving (piToMixed K ι) volume
      ((volume : Measure (EucPi K ι)).map (piToMixed K ι)) :=
    (piToMixed K ι).continuous.measurable.measurePreserving _
  rw [ZLattice.covolume_comap _ _ _ he, ZLattice.covolume_eq_measure_fundamentalDomain _ _
    (ZSpan.isAddFundamentalDomain (piBasis L) _), map_volume_piToMixed,
    measureReal_nnreal_smul_apply,
    fundamentalDomain_piBasis, measureReal_def, volume_pi, Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [covolume_eq_measureReal L, measureReal_def]

open scoped Classical in
/-- The Euclidean transform read on `(mixedSpace K)^ι`: the change of variables carries the volume
of the Euclidean model to `piScale K ι` times the volume of `(mixedSpace K)^ι`. -/
private theorem fourier_comp_piToMixed (f : 𝓢(ι → mixedSpace K, ℂ)) (m : EucPi K ι) :
    𝓕 (fun x : EucPi K ι ↦ f (piToMixed K ι x)) m = (piScale K ι : ℂ) *
      ∫ u, 𝐞 (-∑ i, mixedInner K (u i) (piToMixed K ι m i)) • f u := by
  have he : MeasurePreserving (piToMixed K ι) volume
      ((volume : Measure (EucPi K ι)).map (piToMixed K ι)) :=
    (piToMixed K ι).continuous.measurable.measurePreserving _
  rw [Real.fourier_eq]
  simp_rw [inner_eq_sum_mixedInner]
  rw [he.integral_comp (piToMixed K ι).toHomeomorph.measurableEmbedding
    (fun u ↦ 𝐞 (-∑ i, mixedInner K (u i) (piToMixed K ι m i)) • f u), map_volume_piToMixed,
    integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

/-! ### Poisson summation -/

open scoped Classical in
/-- The summand of the dual side of Poisson summation in the Euclidean model, read on
`(mixedSpace K)^ι`. -/
private theorem fourier_mul_cexp_eq
    (L : ι → Submodule ℤ (mixedSpace K)) [∀ i, DiscreteTopology (L i)]
    [∀ i, IsZLattice (E := mixedSpace K) ℝ (L i)] (f : 𝓢(ι → mixedSpace K, ℂ))
    (v : ι → mixedSpace K)
    (m : ZLattice.dual (piLattice L)) :
    𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (piToMixed K ι) f : EucPi K ι → ℂ) m *
        cexp (2 * π * I * ⟪(piToMixed K ι).symm v, (m : EucPi K ι)⟫) =
      (piScale K ι : ℂ) * ((∫ u, 𝐞 (-∑ i, mixedInner K (u i) (dualPiLatticeEquiv L m i)) • f u) *
        cexp (2 * π * I * ∑ i, mixedInner K (v i) (dualPiLatticeEquiv L m i))) := by
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_def,
    coe_dualPiLatticeEquiv]
  rw [fourier_comp_piToMixed, inner_eq_sum_mixedInner, ContinuousLinearEquiv.apply_symm_apply,
    mul_assoc]

open scoped Classical in
/-- The left side of Poisson summation over `∏ᵢ Lᵢ` converges. -/
theorem summable_pi_poisson_left
    (L : ι → Submodule ℤ (mixedSpace K)) [∀ i, DiscreteTopology (L i)]
    [∀ i, IsZLattice (E := mixedSpace K) ℝ (L i)] (f : 𝓢(ι → mixedSpace K, ℂ))
    (v : ι → mixedSpace K) :
    Summable fun ℓ : (i : ι) → L i ↦ f (v + fun i ↦ (ℓ i : mixedSpace K)) := by
  have h := ZLattice.summable_poisson_left (piLattice L)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (piToMixed K ι) f) ((piToMixed K ι).symm v)
  refine ((piLatticeEquiv L).summable_iff
    (f := fun ℓ : (i : ι) → L i ↦ f (v + fun i ↦ (ℓ i : mixedSpace K)))).1 (h.congr fun ℓ ↦ ?_)
  simp only [Function.comp_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, map_add,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

open scoped Classical in
/-- The dual side of Poisson summation over `∏ᵢ Lᵢ` converges. -/
theorem summable_pi_poisson_right
    (L : ι → Submodule ℤ (mixedSpace K)) [∀ i, DiscreteTopology (L i)]
    [∀ i, IsZLattice (E := mixedSpace K) ℝ (L i)] (f : 𝓢(ι → mixedSpace K, ℂ))
    (v : ι → mixedSpace K) :
    Summable fun m : (i : ι) → mixedDual K (L i) ↦
      (∫ u, 𝐞 (-∑ i, mixedInner K (u i) (m i)) • f u) *
        cexp (2 * π * I * ∑ i, mixedInner K (v i) (m i)) := by
  have h := (ZLattice.summable_poisson_right (piLattice L)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (piToMixed K ι) f)
      ((piToMixed K ι).symm v)).mul_left (piScale K ι : ℂ)⁻¹
  simp only [fourier_mul_cexp_eq, inv_mul_cancel_left₀ piScale_ne_zero] at h
  exact ((dualPiLatticeEquiv L).summable_iff).1 h

open scoped Classical in
/-- **Poisson summation over a product of full lattices of the mixed space**: for full lattices
`Lᵢ` of the mixed space, a Schwartz function `f` on `(mixedSpace K)^ι` and `v ∈ (mixedSpace K)^ι`,
`∑_{ℓ ∈ ∏ Lᵢ} f (v + ℓ) = (∏ᵢ covolume Lᵢ)⁻¹ ∑_{m ∈ ∏ Lᵢ^∨} 𝓕 f (m) exp (2πi ⟨v, m⟩)`, with
`Lᵢ^∨ = mixedDual K Lᵢ`, `⟨v, m⟩ = ∑ᵢ mixedInner K vᵢ mᵢ` and
`𝓕 f (m) = ∫ 𝐞 (-⟨u, m⟩) f u du` for the volume of `(mixedSpace K)^ι`. -/
theorem tsum_pi_eq_tsum_pi_mixedDual
    (L : ι → Submodule ℤ (mixedSpace K)) [∀ i, DiscreteTopology (L i)]
    [∀ i, IsZLattice (E := mixedSpace K) ℝ (L i)] (f : 𝓢(ι → mixedSpace K, ℂ))
    (v : ι → mixedSpace K) :
    ∑' ℓ : (i : ι) → L i, f (v + fun i ↦ (ℓ i : mixedSpace K)) =
      (∏ i, (ZLattice.covolume (L i) : ℂ))⁻¹ *
        ∑' m : (i : ι) → mixedDual K (L i),
          (∫ u, 𝐞 (-∑ i, mixedInner K (u i) (m i)) • f u) *
            cexp (2 * π * I * ∑ i, mixedInner K (v i) (m i)) := by
  have h := SchwartzMap.tsum_eq_tsum_dual_fourier
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (piToMixed K ι) f) (piLattice L)
    ((piToMixed K ι).symm v)
  simp only [fourier_mul_cexp_eq, tsum_mul_left] at h
  rw [← (piLatticeEquiv L).tsum_eq, ← (dualPiLatticeEquiv L).tsum_eq]
  convert h using 1
  · refine tsum_congr fun ℓ ↦ ?_
    simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, map_add,
      ContinuousLinearEquiv.apply_symm_apply]
    rfl
  · rw [covolume_piLattice, Complex.ofReal_mul, Complex.ofReal_prod, mul_inv,
      mul_comm (piScale K ι : ℂ)⁻¹]
    simp only [mul_assoc, inv_mul_cancel_left₀ piScale_ne_zero]

end TauCeti.NumberField.mixedEmbedding
