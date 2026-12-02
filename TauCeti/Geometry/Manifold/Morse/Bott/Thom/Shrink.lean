/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.CharacteristicMap
public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
public import TauCeti.Topology.VectorBundle.Thom.Orientation.DiscSpherePair
public import TauCeti.Topology.VectorBundle.Thom.SegmentHomotopy

/-!
# Shrinking the negative disc bundle of a Morse–Bott characteristic map

Let `i : S → M` be a critical submanifold of `f` with critical value `c`, `g` a fibre metric on its
normal bundle, and `Θ` a Morse–Bott normal form, continuous on the negative disc bundle `D_ε` with
`f (Θ v) = c + ½ Hessₛ (v, v)` there. For every size `0 < ε' ≤ ε` the restriction of `Θ` to
`D_ε'` is a characteristic map
`χ_ε' : (D_ε', S_ε') ⟶ ({f ≤ c + ε'}, {f ≤ c - ε'})`
(`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscCharacteristicMap`), and crossing the
level is read through it. This file shows that the result does not depend on the size: the
characteristic maps of sizes `ε'` and `ε` are compatible with the inclusions of sublevel pairs
across the regular band between the levels `c - ε` and `c - ε'`.

Write `ρ_ε v = √(-½ Hessₛ (v, v) / ε)` for the gauge on the negative normal spaces `ν⁻` whose disc
and sphere bundles are `D_ε` and `S_ε`. Scaling by `√(ε / ε')` carries `ρ_ε` back to `ρ_ε'`
(`IsCriticalSubmanifold.negativeNormalGauge_sqrt_div_smul`), so it is a map of disc-sphere pairs
`φ : (D_ε', S_ε') ⟶ (D_ε, S_ε)` (`IsCriticalSubmanifold.negativeNormalGaugeRescale`). The straight
line from `v` to `√(ε / ε') • v`, read through `Θ`, stays below the level `c` and keeps `S_ε'` in
`{f ≤ c - ε'}`, so it is a homotopy of maps of pairs into `({f ≤ c + ε}, {f ≤ c - ε'})` between
`χ_ε'` followed by the inclusion `j` and `φ`, `χ_ε` and the inclusion `k`:

`(χ_ε')_* ≫ j_* = φ_* ≫ (χ_ε)_* ≫ k_*`

(`IsCriticalSubmanifold.singularHomologyMap_negativeDiscCharacteristicMap_comp_ofInclusionMap`, and
in cohomology `singularCohomologyMap_ofInclusionMap_comp_negativeDiscCharacteristicMap`). When the
bands `f⁻¹[c - ε, c - ε']` and `f⁻¹[c + ε', c + ε]` are compact and free of critical points, `j`
and `k` induce isomorphisms on relative homology, by the deformation across a regular band.

The disc-sphere pairs are compared with the Thom pair `(ν⁻, ν⁻₀)` of the negative normal bundle by
the inclusions `ι_ε : (D_ε, S_ε) ⟶ (ν⁻, ν⁻₀)` (`TauCeti.gaugeDiscSpherePairMap`), which induce
isomorphisms on homology, and `ι_ε ∘ φ` differs from `ι_ε'` by a positive rescaling of each vector.
So the identifications of the Thom pair homology with the homology across the level through the
two sizes agree:

`(ι_ε')_*⁻¹ ≫ (χ_ε')_* ≫ j_* = (ι_ε)_*⁻¹ ≫ (χ_ε)_* ≫ k_*`

(`inv_singularHomologyMap_comp_negativeDiscCharacteristicMap_comp_ofInclusionMap`, with its
cohomology counterpart). This is the compatibility of the Morse–Bott attachment with the
deformation across a regular band: the identification of the homology across a critical level
with that of the Thom pair of `ν⁻` through a characteristic map does not depend on the size of the
disc bundle.

Composed with the Thom isomorphism with coefficients in the orientation local system `o(ν⁻)`, which
does not see the size either, this says that the twisted readings
`Hₚ(S; o(ν⁻) ⊗ K) ≅ Hₚ₊ᵣ(D_δ, S_δ; K)` of the two sizes, followed by `χ_δ` and the inclusions,
agree, over every commutative ring `K` and with no orientation of `ν⁻`
(`gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_inv_comp_negativeDiscCharacteristicMap`).
For finitely many critical submanifolds on one level whose characteristic maps decompose the
homology across the level at both sizes, the resulting identifications
`Hₙ({f ≤ c + δ}, {f ≤ c - δ}; K) ≅ ⨁_{r j ≤ n} H_{n - r j}(S j; o(ν⁻ j) ⊗ K)` for `δ = ε'` and
`δ = ε` therefore agree after the inclusions into `({f ≤ c + ε}, {f ≤ c - ε'})`
(`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv_comp_ofInclusionMap`, in
the namespace `TauCeti.SmoothEmbedding`): Bott's twisted description of the homology across a
critical level does not depend on the size of the negative disc bundles.

## Main definitions

* `TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeNormalGaugeRescale`: the rescaling
  `(D_ε', S_ε') ⟶ (D_ε, S_ε)`, `v ↦ √(ε / ε') • v`.

## Main results

In the namespace `TauCeti.SmoothEmbedding.IsCriticalSubmanifold`:

* `singularHomologyMap_negativeDiscCharacteristicMap_comp_ofInclusionMap` and
  `singularCohomologyMap_ofInclusionMap_comp_negativeDiscCharacteristicMap`: the characteristic
  maps of sizes `ε'` and `ε` agree up to the rescaling and the inclusions of sublevel pairs.
* `inv_singularHomologyMap_comp_negativeDiscCharacteristicMap_comp_ofInclusionMap` and
  `singularCohomologyMap_ofInclusionMap_comp_negativeDiscCharacteristicMap_comp_inv`: read on the
  Thom pair of the negative normal bundle, they agree up to the inclusions.
* `gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_inv_comp_negativeDiscCharacteristicMap`:
  read on the homology of the base with orientation-twisted coefficients, they agree up to the
  inclusions.

In the namespace `TauCeti.SmoothEmbedding`:

* `singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv_comp_ofInclusionMap`: the
  twisted descriptions of the homology across a level with several critical submanifolds, through
  the characteristic maps of two sizes, agree up to the inclusions.

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* R. L. Cohen, K. Iga and P. Norbury, *Topics in Morse theory: lecture notes*, 2006,
  Theorem 15.4.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Set
open scoped ContDiff Manifold

universe u v w

namespace TauCeti.SmoothEmbedding.IsCriticalSubmanifold

variable {E M S : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] {E' H' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace S] [ChartedSpace H' S] {f : M → ℝ} {n : ℕ∞ω} {i : SmoothEmbedding J I n S M}
  {hn : n ≠ 0} {P : Type*} {h : i.IsCriticalSubmanifold f}
  {g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn} {F' : Type*}
  {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M} {c ε ε' : ℝ}

/-- Rescaling a negative normal vector by `√(ε / ε')` carries the gauge of the negative disc bundle
of size `ε` back to the gauge of size `ε'`: `ρ_ε (√(ε / ε') • v) = ρ_ε' v`. -/
theorem negativeNormalGauge_sqrt_div_smul (hε' : 0 < ε') (hε : 0 < ε)
    (v : TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s) :
    h.negativeNormalGauge hn g F' ε (TotalSpace.mk' F' v.proj (√(ε / ε') • v.snd)) =
      h.negativeNormalGauge hn g F' ε' v := by
  have ht : √(ε / ε') ^ 2 = ε / ε' := Real.sq_sqrt (div_nonneg hε.le hε'.le)
  simp only [negativeNormalGauge_apply, TotalSpace.mk', Submodule.coe_smul, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  congr 1
  field_simp
  rw [ht]
  field_simp

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold J 1 S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

variable (hn h g F') in
/-- **Rescaling the negative disc-sphere pair from size `ε'` to size `ε`.** Give the negative
normal spaces `ν⁻` the topology of a subspace of the normal bundle. For `ε, ε' > 0`, scaling every
vector by `√(ε / ε')` maps the disc-sphere pair `(D_ε', S_ε')` of the gauge
`IsCriticalSubmanifold.negativeNormalGauge` of size `ε'` onto that of size `ε`, since it carries
the one gauge to the other (`IsCriticalSubmanifold.negativeNormalGauge_sqrt_div_smul`). It is the
map of disc-sphere pairs `TauCeti.gaugeDiscSpherePairMapOfFiberwise` of this scalar
multiplication. -/
def negativeNormalGaugeRescale
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hε' : 0 < ε')
    (hε : 0 < ε) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    gaugeDiscSpherePair (h.negativeNormalGauge hn g F' ε') ⟶
      gaugeDiscSpherePair (h.negativeNormalGauge hn g F' ε) :=
  letI := i.normalSpaceFiberBundle hn hdim
  haveI := i.normalSpaceVectorBundle hn hdim
  letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id S)
    (φ := fun _ ↦ ContinuousLinearEquiv.smulLeft (Units.mk0 √(ε / ε')
      (Real.sqrt_pos.2 (div_pos hε hε')).ne'))
    ((continuous_smul_subbundle ℝ P F' (h.negativeNormalSpace hn g)).comp
      (continuous_const.prodMk continuous_id))
    (negativeNormalGauge_sqrt_div_smul hε' hε)

@[simp]
theorem coe_negativeNormalGaugeRescale_fst_apply
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hε' : 0 < ε')
    (hε : 0 < ε) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε'),
      (TopPair.Hom.fst (h.negativeNormalGaugeRescale hn g F' hdim hε' hε) v).val =
        TotalSpace.mk' F' v.val.proj (√(ε / ε') • v.val.snd) :=
  letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  coe_gaugeDiscSpherePairMapOfFiberwise_fst_apply _ _

@[simp]
theorem coe_negativeNormalGaugeRescale_snd_apply
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hε' : 0 < ε')
    (hε : 0 < ε) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ v : gaugeSphereBundle (h.negativeNormalGauge hn g F' ε'),
      (TopPair.Hom.snd (h.negativeNormalGaugeRescale hn g F' hdim hε' hε) v).val =
        TotalSpace.mk' F' v.val.proj (√(ε / ε') • v.val.snd) :=
  letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  coe_gaugeDiscSpherePairMapOfFiberwise_snd_apply _ _

/-! ### Comparing the characteristic maps of two sizes -/

/-- For `ε' ≤ ε` and `τ ∈ [0, 1]`, the factor `1 - τ + τ √(ε / ε')` lies between `1` and
`√(ε / ε')`. -/
private theorem one_le_shrinkFactor_and_le (hε' : 0 < ε') (hεε' : ε' ≤ ε) (τ : unitInterval) :
    1 ≤ 1 - (τ : ℝ) + τ * √(ε / ε') ∧ 1 - (τ : ℝ) + τ * √(ε / ε') ≤ √(ε / ε') := by
  have ht : 1 ≤ √(ε / ε') := Real.one_le_sqrt.2 ((one_le_div hε').2 hεε')
  obtain ⟨hτ0, hτ1⟩ := τ.property
  constructor <;> nlinarith

variable (hn h g F' ε ε') in
/-- The fibrewise straight line from `v` to `√(ε / ε') • v`, for `v` in the disc bundle of the
gauge of size `ε'`, as a path of normal vectors. -/
private def shrinkPath
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    C(unitInterval × gaugeDiscBundle (h.negativeNormalGauge hn g F' ε'),
      TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) :=
  letI := i.normalSpaceFiberBundle hn hdim
  haveI := i.normalSpaceVectorBundle hn hdim
  letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  ⟨fun p ↦ TotalSpace.mk' P p.2.val.proj
      (((1 - (p.1 : ℝ) + p.1 * √(ε / ε')) • p.2.val.snd : h.negativeNormalSpace hn g _) :
        i.isImmersion.NormalSpace _ hn),
    (isEmbedding_totalSpace_subbundle P F' (h.negativeNormalSpace hn g)).continuous.comp <|
      (continuous_smul_subbundle ℝ P F' (h.negativeNormalSpace hn g)).comp
        (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).add
          ((continuous_subtypeVal.comp continuous_fst).mul continuous_const)).prodMk
            (continuous_subtypeVal.comp continuous_snd))⟩

private theorem shrinkPath_apply
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ p, h.shrinkPath hn g F' ε ε' hdim p = TotalSpace.mk' P p.2.val.proj
      ((1 - (p.1 : ℝ) + p.1 * √(ε / ε')) • (p.2.val.snd : i.isImmersion.NormalSpace _ hn)) :=
  fun _ ↦ (rfl)

/-- Along the straight line from `v ∈ D_ε'` to `√(ε / ε') • v`, the vector stays in `D_ε`. -/
private theorem shrinkPath_mem_negativeDiscBundle
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hε' : 0 < ε')
    (hεε' : ε' ≤ ε) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ p, h.shrinkPath hn g F' ε ε' hdim p ∈ h.negativeDiscBundle hn P g ε := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  intro p
  have hfac := one_le_shrinkFactor_and_le hε' hεε' p.1
  exact mk_smul_mem_negativeDiscBundle hn (hε'.trans_le hεε').le
    ((abs_of_nonneg (zero_le_one.trans hfac.1)).trans_le hfac.2)
    ((mem_gaugeDiscBundle_negativeNormalGauge hn hε').1 p.2.property)

variable (hn h g F') in
/-- The straight line from `v` to `√(ε / ε') • v`, read through a Morse–Bott normal form `Θ` on
`D_ε`. It stays below the critical level, so in `{f ≤ c + ε}`. -/
private def shrinkHomotopyMap
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hε' : 0 < ε')
    (hεε' : ε' ≤ ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    C(unitInterval × gaugeDiscBundle (h.negativeNormalGauge hn g F' ε'), {y | f y ≤ c + ε}) :=
  letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  have hD := shrinkPath_mem_negativeDiscBundle (h := h) (F' := F') hdim hε' hεε'
  ⟨fun p ↦ ⟨Θ (h.shrinkPath hn g F' ε ε' hdim p),
      (apply_le_of_mem_negativeDiscBundle hΘf (hD p)).trans (by linarith [hε'.trans_le hεε'])⟩,
    (hΘc.comp_continuous (h.shrinkPath hn g F' ε ε' hdim).continuous hD).subtype_mk _⟩

@[simp]
private theorem coe_shrinkHomotopyMap_apply
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hε' : 0 < ε')
    (hεε' : ε' ≤ ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ p, (h.shrinkHomotopyMap hn g F' hdim hε' hεε' hΘc hΘf p : M) =
      Θ (h.shrinkPath hn g F' ε ε' hdim p) :=
  fun _ ↦ (rfl)

/-- The straight line from `v` to `√(ε / ε') • v`, read through the normal form, keeps the sphere
bundle `S_ε'` in the lower sublevel `{f ≤ c - ε'}`. -/
private theorem shrinkHomotopyMap_mem_sublevel
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hε' : 0 < ε')
    (hεε' : ε' ≤ ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ (τ : unitInterval) (v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε')),
      (v : TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s) ∈
          gaugeSphereBundle (h.negativeNormalGauge hn g F' ε') →
        ((h.shrinkHomotopyMap hn g F' hdim hε' hεε' hΘc hΘf (τ, v)) : M) ∈ {y | f y ≤ c - ε'} := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  intro τ v hv
  have hfac := one_le_shrinkFactor_and_le hε' hεε' τ
  have hq := ((mem_negativeSphereBundle hn).1
    ((mem_gaugeSphereBundle_negativeNormalGauge (P := P) hn hε').1 hv)).2
  have hfΘ := hΘf _ (shrinkPath_mem_negativeDiscBundle (h := h) (F' := F') hdim hε' hεε' (τ, v))
  rw [Set.mem_ofPred_eq, coe_shrinkHomotopyMap_apply, hfΘ, shrinkPath_apply]
  simp only [TotalSpace.mk', normalHessian_smul_smul]
  have ha2 : 1 ≤ (1 - (τ : ℝ) + τ * √(ε / ε')) ^ 2 := one_le_pow₀ hfac.1
  have hH : 2⁻¹ * h.normalHessian hn v.val.proj v.val.snd v.val.snd = -ε' := by
    simp only at hq
    linarith
  nlinarith [hH]

/-- **The characteristic maps of two sizes are homotopic up to the regular band.** For
`0 < ε' ≤ ε`, the characteristic map `χ_ε'` followed by the inclusion
`j : ({f ≤ c + ε'}, {f ≤ c - ε'}) ⟶ ({f ≤ c + ε}, {f ≤ c - ε'})` is homotopic, as a map of pairs,
to the rescaling `(D_ε', S_ε') ⟶ (D_ε, S_ε)` followed by `χ_ε` and the inclusion
`k : ({f ≤ c + ε}, {f ≤ c - ε}) ⟶ ({f ≤ c + ε}, {f ≤ c - ε'})`, through the straight line from `v`
to `√(ε / ε') • v` read through `Θ`. -/
private theorem nonempty_homotopy_negativeDiscCharacteristicMap
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hε' : 0 < ε')
    (hεε' : ε' ≤ ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    Nonempty (TopPair.Homotopy
      (h.negativeDiscCharacteristicMap hn g F' hε'
        (hΘc.mono (h.negativeDiscBundle_mono hn P g hεε'))
        (fun x hx ↦ hΘf x (h.negativeDiscBundle_mono hn P g hεε' hx)) ≫
      TopPair.ofInclusionMap (X := TopCat.of M) (Y := TopCat.of M)
        (sublevel_mono f (by linarith : c - ε' ≤ c + ε'))
        (sublevel_mono f (by linarith : c - ε' ≤ c + ε))
        (ContinuousMap.inclusion (sublevel_mono f (by linarith : c + ε' ≤ c + ε)))
        fun _ hx ↦ hx)
      (h.negativeNormalGaugeRescale hn g F' hdim hε' (hε'.trans_le hεε') ≫
      h.negativeDiscCharacteristicMap hn g F' (hε'.trans_le hεε') hΘc hΘf ≫
      TopPair.ofInclusionMap (X := TopCat.of M) (Y := TopCat.of M)
        (sublevel_mono f (by linarith : c - ε ≤ c + ε))
        (sublevel_mono f (by linarith : c - ε' ≤ c + ε))
        (ContinuousMap.inclusion (sublevel_mono f le_rfl))
        fun _ hx ↦ sublevel_mono f (by linarith : c - ε ≤ c - ε') hx)) := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  let H := h.shrinkHomotopyMap hn g F' hdim hε' hεε' hΘc hΘf
  let F : ContinuousMap.Homotopy (H.curry 0) (H.curry 1) := ⟨H, fun _ ↦ rfl, fun _ ↦ rfl⟩
  convert Nonempty.intro (TopPair.ofInclusionHomotopy
    (X := TopCat.of (TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s)) (Y := TopCat.of M)
    (hst := gaugeSphereBundle_subset_gaugeDiscBundle _)
    (hst' := sublevel_mono f (by linarith : c - ε' ≤ c + ε)) (F := F)
    (hF := h.shrinkHomotopyMap_mem_sublevel (F' := F') hdim hε' hεε' hΘc hΘf)) using 2
  -- Both maps of pairs are `Θ` of the straight line, at its ends `v` and `√(ε / ε') • v`.
  all_goals
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦ Subtype.ext ?_)
    simp only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
    -- Term mode, since `rw` and `simp` cannot match `ofInclusionMap` here: the inclusions are
    -- `sublevel_mono` facts stated as `≤`, so the goal only type-checks after unfolding to `⊆`.
    refine .trans ?_ ((congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply
      (X := TopCat.of (TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s)) (Y := TopCat.of M)
      _ _ v)).trans (coe_shrinkHomotopyMap_apply hdim hε' hεε' hΘc hΘf _)).symm
    refine (congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply _ _ _)).trans <|
      (Set.coe_inclusion (sublevel_mono f (by linarith)) _).trans <|
        (coe_negativeDiscCharacteristicMap_fst_apply hn _ _ _ _ _ _ _).trans (congrArg Θ ?_)
  · simp [shrinkPath_apply]
  · rw [coe_negativeNormalGaugeRescale_fst_apply hdim hε' (hε'.trans_le hεε') v]
    simp [shrinkPath_apply]

/-- **The characteristic maps of two sizes agree on homology up to the regular band.** Let `i` be a
critical submanifold of `f`, `g` a fibre metric on its normal bundle, and `Θ` continuous on the
negative disc bundle `D_ε` with `f (Θ v) = c + ½ Hessₛ (v, v)` there. Give the negative normal
spaces the topology of a subspace of the normal bundle. For `0 < ε' ≤ ε`, the characteristic map
`χ_ε'` of `Θ` on `D_ε'`, followed by the inclusion
`j : ({f ≤ c + ε'}, {f ≤ c - ε'}) ⟶ ({f ≤ c + ε}, {f ≤ c - ε'})`, induces on relative singular
homology the map induced by the rescaling `φ : (D_ε', S_ε') ⟶ (D_ε, S_ε)`, `v ↦ √(ε / ε') • v`,
followed by the characteristic map `χ_ε` of `Θ` on `D_ε` and the inclusion
`k : ({f ≤ c + ε}, {f ≤ c - ε}) ⟶ ({f ≤ c + ε}, {f ≤ c - ε'})`:
`(χ_ε')_* ≫ j_* = φ_* ≫ (χ_ε)_* ≫ k_*`. -/
theorem singularHomologyMap_negativeDiscCharacteristicMap_comp_ofInclusionMap
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hε' : 0 < ε')
    (hεε' : ε' ≤ ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (k : ℕ) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    TopPair.singularHomologyMap (h.negativeDiscCharacteristicMap hn g F' hε'
        (hΘc.mono (h.negativeDiscBundle_mono hn P g hεε'))
        fun x hx ↦ hΘf x (h.negativeDiscBundle_mono hn P g hεε' hx)) R k ≫
      TopPair.singularHomologyMap (TopPair.ofInclusionMap (X := TopCat.of M) (Y := TopCat.of M)
        (sublevel_mono f (by linarith : c - ε' ≤ c + ε'))
        (sublevel_mono f (by linarith : c - ε' ≤ c + ε))
        (ContinuousMap.inclusion (sublevel_mono f (by linarith : c + ε' ≤ c + ε)))
        fun _ hx ↦ hx) R k =
    TopPair.singularHomologyMap
        (h.negativeNormalGaugeRescale hn g F' hdim hε' (hε'.trans_le hεε')) R k ≫
      TopPair.singularHomologyMap
        (h.negativeDiscCharacteristicMap hn g F' (hε'.trans_le hεε') hΘc hΘf) R k ≫
      TopPair.singularHomologyMap (TopPair.ofInclusionMap (X := TopCat.of M) (Y := TopCat.of M)
        (sublevel_mono f (by linarith : c - ε ≤ c + ε))
        (sublevel_mono f (by linarith : c - ε' ≤ c + ε))
        (ContinuousMap.inclusion (sublevel_mono f le_rfl))
        fun _ hx ↦ sublevel_mono f (by linarith : c - ε ≤ c - ε') hx) R k := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  obtain ⟨H⟩ := nonempty_homotopy_negativeDiscCharacteristicMap (h := h) (F' := F') hdim hε' hεε'
    hΘc hΘf
  simp only [← TopPair.singularHomologyMap_comp]
  exact H.congr_singularHomologyMap R k

/-- **The characteristic maps of two sizes agree on cohomology up to the regular band.** Under the
hypotheses of `singularHomologyMap_negativeDiscCharacteristicMap_comp_ofInclusionMap`, on
relative singular cohomology `j^* ≫ (χ_ε')^* = k^* ≫ (χ_ε)^* ≫ φ^*`. -/
theorem singularCohomologyMap_ofInclusionMap_comp_negativeDiscCharacteristicMap
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hε' : 0 < ε')
    (hεε' : ε' ≤ ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (K : Type*) [Ring K]
    [Linear K C] (N : C) (k : ℕ) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
        (TopPair.ofInclusionMap (X := TopCat.of M) (Y := TopCat.of M)
          (sublevel_mono f (by linarith : c - ε' ≤ c + ε'))
          (sublevel_mono f (by linarith : c - ε' ≤ c + ε))
          (ContinuousMap.inclusion (sublevel_mono f (by linarith : c + ε' ≤ c + ε)))
          fun _ hx ↦ hx) k ≫
      TopPair.singularCohomologyMap (h.negativeDiscCharacteristicMap hn g F' hε'
        (hΘc.mono (h.negativeDiscBundle_mono hn P g hεε'))
        fun x hx ↦ hΘf x (h.negativeDiscBundle_mono hn P g hεε' hx)) k =
    TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
        (TopPair.ofInclusionMap (X := TopCat.of M) (Y := TopCat.of M)
          (sublevel_mono f (by linarith : c - ε ≤ c + ε))
          (sublevel_mono f (by linarith : c - ε' ≤ c + ε))
          (ContinuousMap.inclusion (sublevel_mono f le_rfl))
          fun _ hx ↦ sublevel_mono f (by linarith : c - ε ≤ c - ε') hx) k ≫
      TopPair.singularCohomologyMap
        (h.negativeDiscCharacteristicMap hn g F' (hε'.trans_le hεε') hΘc hΘf) k ≫
      TopPair.singularCohomologyMap
        (h.negativeNormalGaugeRescale hn g F' hdim hε' (hε'.trans_le hεε')) k := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  obtain ⟨H⟩ := nonempty_homotopy_negativeDiscCharacteristicMap (h := h) (F' := F') hdim hε' hεε'
    hΘc hΘf
  simp only [← TopPair.singularCohomologyMap_comp]
  exact H.congr_singularCohomologyMap R K N k

/-! ### Reading the characteristic maps on the Thom pair -/

/-- Followed by the inclusion into the Thom pair `(ν⁻, ν⁻₀)`, the rescaling
`(D_ε', S_ε') ⟶ (D_ε, S_ε)` induces on homology the inclusion of `(D_ε', S_ε')`: the two maps
into the Thom pair differ by a positive rescaling of each vector. -/
private theorem singularHomologyMap_negativeNormalGaugeRescale_comp_gaugeDiscSpherePairMap
    (hk : 1 ≤ n) (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) 2 f (i s))
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') {κ : Type*} [Finite κ]
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      HasLocalSubbundleFrames P κ (h.negativeNormalSpace hn g))
    (hε' : 0 < ε') (hε : 0 < ε) {C : Type v} [Category.{w} C] [HasCoproducts.{u} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (k : ℕ) :
    letI := Fintype.ofFinite κ
    letI := i.normalSpaceFiberBundle hn hdim
    haveI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g)
    letI := hV.fiberBundle
    haveI : VectorBundle ℝ (κ → ℝ) fun s ↦ h.negativeNormalSpace hn g s := hV.vectorBundle
    TopPair.singularHomologyMap (h.negativeNormalGaugeRescale hn g (κ → ℝ) hdim hε' hε) R k ≫
        TopPair.singularHomologyMap
          (gaugeDiscSpherePairMap
            (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε)) R k =
      TopPair.singularHomologyMap (gaugeDiscSpherePairMap
        (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε')) R k := by
  let := i.normalSpaceFiberBundle hn hdim
  have := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g)
  let := hV.fiberBundle
  have := Fintype.ofFinite κ
  have : VectorBundle ℝ (κ → ℝ) fun s ↦ h.negativeNormalSpace hn g s := hV.vectorBundle
  let D := gaugeDiscBundle (h.negativeNormalGauge hn g (κ → ℝ) ε')
  rw [← TopPair.singularHomologyMap_comp]
  refine (thomPair_singularHomologyMap_eq_of_forall_pos_smul (b := fun x : D ↦ x.val.proj)
    (s := fun x : D ↦ x.val.snd) (c := fun _ ↦ √(ε / ε'))
    (fun x ↦ gaugeDiscSpherePairMap_fst_apply _ x) (fun x ↦ ?_)
    (fun _ ↦ Real.sqrt_pos.2 (div_pos hε hε')) R k).symm
  rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  exact (gaugeDiscSpherePairMap_fst_apply _ _).trans
    (coe_negativeNormalGaugeRescale_fst_apply hdim hε' hε x)

/-- Followed by the inclusion into the Thom pair `(ν⁻, ν⁻₀)`, the rescaling
`(D_ε', S_ε') ⟶ (D_ε, S_ε)` induces on cohomology the inclusion of `(D_ε', S_ε')`. -/
private theorem singularCohomologyMap_gaugeDiscSpherePairMap_comp_negativeNormalGaugeRescale
    (hk : 1 ≤ n) (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) 2 f (i s))
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') {κ : Type*} [Finite κ]
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      HasLocalSubbundleFrames P κ (h.negativeNormalSpace hn g))
    (hε' : 0 < ε') (hε : 0 < ε) {C : Type v} [Category.{w} C] [HasCoproducts.{u} C]
    [Abelian C] (R : C) (K : Type*) [Ring K] [Linear K C] (N : C) (k : ℕ) :
    letI := Fintype.ofFinite κ
    letI := i.normalSpaceFiberBundle hn hdim
    haveI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g)
    letI := hV.fiberBundle
    haveI : VectorBundle ℝ (κ → ℝ) fun s ↦ h.negativeNormalSpace hn g s := hV.vectorBundle
    TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
        (gaugeDiscSpherePairMap
          (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε)) k ≫
        TopPair.singularCohomologyMap (h.negativeNormalGaugeRescale hn g (κ → ℝ) hdim hε' hε) k =
      TopPair.singularCohomologyMap (gaugeDiscSpherePairMap
        (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε')) k := by
  let := i.normalSpaceFiberBundle hn hdim
  have := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g)
  let := hV.fiberBundle
  have := Fintype.ofFinite κ
  have : VectorBundle ℝ (κ → ℝ) fun s ↦ h.negativeNormalSpace hn g s := hV.vectorBundle
  let D := gaugeDiscBundle (h.negativeNormalGauge hn g (κ → ℝ) ε')
  rw [← TopPair.singularCohomologyMap_comp]
  refine (thomPair_singularCohomologyMap_eq_of_forall_pos_smul (b := fun x : D ↦ x.val.proj)
    (s := fun x : D ↦ x.val.snd) (c := fun _ ↦ √(ε / ε'))
    (fun x ↦ gaugeDiscSpherePairMap_fst_apply _ x) (fun x ↦ ?_)
    (fun _ ↦ Real.sqrt_pos.2 (div_pos hε hε')) R K N k).symm
  rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  exact (gaugeDiscSpherePairMap_fst_apply _ _).trans
    (coe_negativeNormalGaugeRescale_fst_apply hdim hε' hε x)

/-- **The Thom-pair readings of the characteristic maps of two sizes agree.** Let `i` be a critical
submanifold of a function `f` which is `C²` along it, with a fibre metric `g` on its normal bundle,
and suppose that the negative normal spaces have continuous local frames indexed by `κ`, so that
they form a vector bundle `ν⁻`. Let `Θ` be continuous on the negative disc bundle `D_ε` with
`f (Θ v) = c + ½ Hessₛ (v, v)` there, and `0 < ε' ≤ ε`. The inclusions
`ι_ε : (D_ε, S_ε) ⟶ (ν⁻, ν⁻₀)` of the negative disc-sphere pairs into the Thom pair induce
isomorphisms on homology, and the identifications of `Hₖ(ν⁻, ν⁻₀)` with the homology across the
level through the characteristic maps `χ_ε'` and `χ_ε` agree in
`Hₖ({f ≤ c + ε}, {f ≤ c - ε'})`:

`(ι_ε')_*⁻¹ ≫ (χ_ε')_* ≫ j_* = (ι_ε)_*⁻¹ ≫ (χ_ε)_* ≫ k_*`,

where `j` and `k` are the inclusions of `({f ≤ c + ε'}, {f ≤ c - ε'})` and
`({f ≤ c + ε}, {f ≤ c - ε})` into `({f ≤ c + ε}, {f ≤ c - ε'})`. -/
theorem inv_singularHomologyMap_comp_negativeDiscCharacteristicMap_comp_ofInclusionMap
    (hk : 1 ≤ n) (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) 2 f (i s))
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') {κ : Type*} [Finite κ]
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      HasLocalSubbundleFrames P κ (h.negativeNormalSpace hn g))
    (hε' : 0 < ε') (hεε' : ε' ≤ ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (k : ℕ) :
    letI := Fintype.ofFinite κ
    letI := i.normalSpaceFiberBundle hn hdim
    haveI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g)
    letI := hV.fiberBundle
    haveI : VectorBundle ℝ (κ → ℝ) fun s ↦ h.negativeNormalSpace hn g s := hV.vectorBundle
    haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap
      (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε') R k
    haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap
      (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim (hε'.trans_le hεε')) R k
    inv (TopPair.singularHomologyMap (gaugeDiscSpherePairMap
        (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε')) R k) ≫
        TopPair.singularHomologyMap (h.negativeDiscCharacteristicMap hn g (κ → ℝ) hε'
          (hΘc.mono (h.negativeDiscBundle_mono hn P g hεε'))
          fun x hx ↦ hΘf x (h.negativeDiscBundle_mono hn P g hεε' hx)) R k ≫
        TopPair.singularHomologyMap (TopPair.ofInclusionMap (X := TopCat.of M) (Y := TopCat.of M)
          (sublevel_mono f (by linarith : c - ε' ≤ c + ε'))
          (sublevel_mono f (by linarith : c - ε' ≤ c + ε))
          (ContinuousMap.inclusion (sublevel_mono f (by linarith : c + ε' ≤ c + ε)))
          fun _ hx ↦ hx) R k =
      inv (TopPair.singularHomologyMap (gaugeDiscSpherePairMap
          (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim
            (hε'.trans_le hεε'))) R k) ≫
        TopPair.singularHomologyMap
          (h.negativeDiscCharacteristicMap hn g (κ → ℝ) (hε'.trans_le hεε') hΘc hΘf) R k ≫
        TopPair.singularHomologyMap (TopPair.ofInclusionMap (X := TopCat.of M) (Y := TopCat.of M)
          (sublevel_mono f (by linarith : c - ε ≤ c + ε))
          (sublevel_mono f (by linarith : c - ε' ≤ c + ε))
          (ContinuousMap.inclusion (sublevel_mono f le_rfl))
          fun _ hx ↦ sublevel_mono f (by linarith : c - ε ≤ c - ε') hx) R k := by
  let := i.normalSpaceFiberBundle hn hdim
  have := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g)
  let := hV.fiberBundle
  have := Fintype.ofFinite κ
  have : VectorBundle ℝ (κ → ℝ) fun s ↦ h.negativeNormalSpace hn g s := hV.vectorBundle
  rw [singularHomologyMap_negativeDiscCharacteristicMap_comp_ofInclusionMap hdim hε' hεε' hΘc hΘf,
    IsIso.inv_comp_eq,
    ← singularHomologyMap_negativeNormalGaugeRescale_comp_gaugeDiscSpherePairMap hk hf hdim hV hε'
      (hε'.trans_le hεε'), Category.assoc, IsIso.hom_inv_id_assoc]

/-- **The Thom-pair readings of the characteristic maps of two sizes agree in cohomology.** Under
the hypotheses of
`inv_singularHomologyMap_comp_negativeDiscCharacteristicMap_comp_ofInclusionMap`, the
inclusions `ι_ε : (D_ε, S_ε) ⟶ (ν⁻, ν⁻₀)` induce isomorphisms on cohomology, and
`j^* ≫ (χ_ε')^* ≫ (ι_ε')^*⁻¹ = k^* ≫ (χ_ε)^* ≫ (ι_ε)^*⁻¹` as maps
`Hᵏ({f ≤ c + ε}, {f ≤ c - ε'}) ⟶ Hᵏ(ν⁻, ν⁻₀)`. -/
theorem singularCohomologyMap_ofInclusionMap_comp_negativeDiscCharacteristicMap_comp_inv
    (hk : 1 ≤ n) (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) 2 f (i s))
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') {κ : Type*} [Finite κ]
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      HasLocalSubbundleFrames P κ (h.negativeNormalSpace hn g))
    (hε' : 0 < ε') (hεε' : ε' ≤ ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (K : Type*) [Ring K]
    [Linear K C] (N : C) (k : ℕ) :
    letI := Fintype.ofFinite κ
    letI := i.normalSpaceFiberBundle hn hdim
    haveI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g)
    letI := hV.fiberBundle
    haveI : VectorBundle ℝ (κ → ℝ) fun s ↦ h.negativeNormalSpace hn g s := hV.vectorBundle
    haveI := isIso_singularCohomologyMap_gaugeDiscSpherePairMap
      (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε') R K N k
    haveI := isIso_singularCohomologyMap_gaugeDiscSpherePairMap
      (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim (hε'.trans_le hεε'))
        R K N k
    TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
        (TopPair.ofInclusionMap (X := TopCat.of M) (Y := TopCat.of M)
          (sublevel_mono f (by linarith : c - ε' ≤ c + ε'))
          (sublevel_mono f (by linarith : c - ε' ≤ c + ε))
          (ContinuousMap.inclusion (sublevel_mono f (by linarith : c + ε' ≤ c + ε)))
          fun _ hx ↦ hx) k ≫
        TopPair.singularCohomologyMap (h.negativeDiscCharacteristicMap hn g (κ → ℝ) hε'
          (hΘc.mono (h.negativeDiscBundle_mono hn P g hεε'))
          fun x hx ↦ hΘf x (h.negativeDiscBundle_mono hn P g hεε' hx)) k ≫
        inv (TopPair.singularCohomologyMap (R := R) (k := K) (M := N) (gaugeDiscSpherePairMap
          (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε')) k) =
      TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
        (TopPair.ofInclusionMap (X := TopCat.of M) (Y := TopCat.of M)
          (sublevel_mono f (by linarith : c - ε ≤ c + ε))
          (sublevel_mono f (by linarith : c - ε' ≤ c + ε))
          (ContinuousMap.inclusion (sublevel_mono f le_rfl))
          fun _ hx ↦ sublevel_mono f (by linarith : c - ε ≤ c - ε') hx) k ≫
        TopPair.singularCohomologyMap
          (h.negativeDiscCharacteristicMap hn g (κ → ℝ) (hε'.trans_le hεε') hΘc hΘf) k ≫
        inv (TopPair.singularCohomologyMap (R := R) (k := K) (M := N) (gaugeDiscSpherePairMap
          (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim
            (hε'.trans_le hεε'))) k) := by
  let := i.normalSpaceFiberBundle hn hdim
  have := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g)
  let := hV.fiberBundle
  have := Fintype.ofFinite κ
  have : VectorBundle ℝ (κ → ℝ) fun s ↦ h.negativeNormalSpace hn g s := hV.vectorBundle
  have := isIso_singularCohomologyMap_gaugeDiscSpherePairMap
    (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε') R K N k
  have := isIso_singularCohomologyMap_gaugeDiscSpherePairMap
    (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim (hε'.trans_le hεε'))
      R K N k
  have hφ : TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
        (h.negativeNormalGaugeRescale hn g (κ → ℝ) hdim hε' (hε'.trans_le hεε')) k ≫
        inv (TopPair.singularCohomologyMap (R := R) (k := K) (M := N) (gaugeDiscSpherePairMap
          (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε')) k) =
      inv (TopPair.singularCohomologyMap (R := R) (k := K) (M := N) (gaugeDiscSpherePairMap
          (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim
            (hε'.trans_le hεε'))) k) := by
    rw [IsIso.comp_inv_eq,
      ← singularCohomologyMap_gaugeDiscSpherePairMap_comp_negativeNormalGaugeRescale hk hf hdim hV
        hε' (hε'.trans_le hεε'), IsIso.inv_hom_id_assoc]
  rw [← Category.assoc, singularCohomologyMap_ofInclusionMap_comp_negativeDiscCharacteristicMap
    hdim hε' hεε' hΘc hΘf, Category.assoc, Category.assoc, hφ]

/-! ### Reading the characteristic maps with orientation-twisted coefficients -/

/-- **The twisted readings of the characteristic maps of two sizes agree.** Let `i` be a critical
submanifold of a function `f` which is `C²` along it, with a fibre metric `g` on its normal bundle,
and suppose that the negative normal spaces have continuous local frames indexed by `κ`, so that
they form a vector bundle `ν⁻` of rank `r = |κ|`. Let `Θ` be continuous on the negative disc bundle
`D_ε` with `f (Θ v) = c + ½ Hessₛ (v, v)` there, `0 < ε' ≤ ε`, and `K` a commutative ring, for
instance `ℤ`. Read `Hₚ₊ᵣ(D_δ, S_δ; K)` as `Hₚ(S; o(ν⁻) ⊗ K)` for `δ = ε'` and `δ = ε`
(`TauCeti.VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology`).
Then the two resulting maps `Hₚ(S; o(ν⁻) ⊗ K) ⟶ Hₚ₊ᵣ({f ≤ c + ε}, {f ≤ c - ε'}; K)`, through the
characteristic maps `χ_ε'` and `χ_ε` followed by the inclusions `j` and `k` of
`({f ≤ c + ε'}, {f ≤ c - ε'})` and `({f ≤ c + ε}, {f ≤ c - ε})`, agree. No orientation of `ν⁻` is
assumed. -/
theorem
    gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_inv_comp_negativeDiscCharacteristicMap
    (hk : 1 ≤ n) (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) 2 f (i s))
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') {κ : Type u}
    [Fintype κ]
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      HasLocalSubbundleFrames P κ (h.negativeNormalSpace hn g))
    (hε' : 0 < ε') (hεε' : ε' ≤ ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (K : Type u) [CommRing K] (o : Orientation ℝ (κ → ℝ) (Fin (Fintype.card κ))) (p : ℕ) :
    letI := i.normalSpaceFiberBundle hn hdim
    haveI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g)
    letI := hV.fiberBundle
    haveI : VectorBundle ℝ (κ → ℝ) fun s ↦ h.negativeNormalSpace hn g s := hV.vectorBundle
    (VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology
        ((Fintype.card_fin _).trans (Module.finrank_fintype_fun_eq_card ℝ).symm) K o
        (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε') p).inv ≫
        TopPair.singularHomologyMap (h.negativeDiscCharacteristicMap hn g (κ → ℝ) hε'
          (hΘc.mono (h.negativeDiscBundle_mono hn P g hεε'))
          fun x hx ↦ hΘf x (h.negativeDiscBundle_mono hn P g hεε' hx)) (ModuleCat.of K K)
          (p + Module.finrank ℝ (κ → ℝ)) ≫
        TopPair.singularHomologyMap (TopPair.ofInclusionMap (X := TopCat.of M) (Y := TopCat.of M)
          (sublevel_mono f (by linarith : c - ε' ≤ c + ε'))
          (sublevel_mono f (by linarith : c - ε' ≤ c + ε))
          (ContinuousMap.inclusion (sublevel_mono f (by linarith : c + ε' ≤ c + ε)))
          fun _ hx ↦ hx) (ModuleCat.of K K) (p + Module.finrank ℝ (κ → ℝ)) =
      (VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology
          ((Fintype.card_fin _).trans (Module.finrank_fintype_fun_eq_card ℝ).symm) K o
          (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim
            (hε'.trans_le hεε')) p).inv ≫
        TopPair.singularHomologyMap
          (h.negativeDiscCharacteristicMap hn g (κ → ℝ) (hε'.trans_le hεε') hΘc hΘf)
          (ModuleCat.of K K) (p + Module.finrank ℝ (κ → ℝ)) ≫
        TopPair.singularHomologyMap (TopPair.ofInclusionMap (X := TopCat.of M) (Y := TopCat.of M)
          (sublevel_mono f (by linarith : c - ε ≤ c + ε))
          (sublevel_mono f (by linarith : c - ε' ≤ c + ε))
          (ContinuousMap.inclusion (sublevel_mono f le_rfl))
          fun _ hx ↦ sublevel_mono f (by linarith : c - ε ≤ c - ε') hx)
          (ModuleCat.of K K) (p + Module.finrank ℝ (κ → ℝ)) := by
  let := i.normalSpaceFiberBundle hn hdim
  have := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g)
  let := hV.fiberBundle
  have : VectorBundle ℝ (κ → ℝ) fun s ↦ h.negativeNormalSpace hn g s := hV.vectorBundle
  have hκ := (Fintype.card_fin (Fintype.card κ)).trans (Module.finrank_fintype_fun_eq_card ℝ).symm
  have hρ' := h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε'
  have hρ := h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim (hε'.trans_le hεε')
  have := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ (ModuleCat.of K K)
    (p + Module.finrank ℝ (κ → ℝ))
  have := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ' (ModuleCat.of K K)
    (p + Module.finrank ℝ (κ → ℝ))
  -- Both readings are the inclusion into the Thom pair `(ν⁻, ν⁻₀)` followed by one Thom
  -- isomorphism `T`, which does not see the size. So `T = (ι_ε)_*⁻¹ ≫ (reading at ε)`, and the
  -- claim becomes the Thom-pair comparison
  -- `inv_singularHomologyMap_comp_negativeDiscCharacteristicMap_comp_ofInclusionMap`.
  have hT := (IsIso.eq_inv_comp _).2
    (VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom hκ K
      o hρ p).symm
  rw [Iso.inv_comp_eq,
    VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom hκ K o
      hρ' p, hT, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← inv_singularHomologyMap_comp_negativeDiscCharacteristicMap_comp_ofInclusionMap hk hf hdim hV
      hε' hεε' hΘc hΘf, IsIso.hom_inv_id_assoc]

end TauCeti.SmoothEmbedding.IsCriticalSubmanifold

namespace TauCeti.SmoothEmbedding

open IsCriticalSubmanifold VectorBundleOrientationCover

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {ι : Type*} {F G P : ι → Type*} {S : ι → Type u}
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)] [∀ j, FiniteDimensional ℝ (F j)]
  [∀ j, TopologicalSpace (G j)] {J : ∀ j, ModelWithCorners ℝ (F j) (G j)}
  [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (G j) (S j)] [∀ j, IsManifold (J j) 1 (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  {f : M → ℝ} {n : ℕ∞ω} {i : ∀ j, SmoothEmbedding (J j) I n (S j) M} {hn : n ≠ 0}
  {h : ∀ j, (i j).IsCriticalSubmanifold f}
  {g : ∀ j, RiemannianMetric fun s ↦ (i j).isImmersion.NormalSpace s hn}
  {Θ : ∀ j, TotalSpace (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) → M} {c ε ε' : ℝ}

/-- **The twisted description of the homology across a Morse–Bott level does not depend on the size
of the negative disc bundles.** Let `i j : S j → M`, for `j` in a finite type, be critical
submanifolds on the level `f = c` of a function `f` which is `C²` along them, with fibre metrics
`g j` on their normal bundles, and suppose that their negative normal spaces have continuous local
frames indexed by `κ j`, so that they form vector bundles `ν⁻ j` of ranks `|κ j|`. Let `Θ j` be
continuous on the negative disc bundles `D_ε(ν⁻ j)` with `f (Θ j v) = c + ½ Hessₛ (v, v)` there,
`0 < ε' ≤ ε`, and `K` a commutative ring, for instance `ℤ`. Suppose that, in degree `d`, the
characteristic maps of the `Θ j` decompose both `H_d({f ≤ c + ε'}, {f ≤ c - ε'}; K)` and
`H_d({f ≤ c + ε}, {f ≤ c - ε}; K)` as the direct sums of the homologies of the disc-sphere pairs of
sizes `ε'` and `ε`, so that both are identified with
`⨁_{|κ j| ≤ d} H_{d - |κ j|}(S j; o(ν⁻ j) ⊗ K)`
(`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs`, in the namespace
`TauCeti.VectorBundleOrientationCover`).
Then the two maps from this direct sum to `H_d({f ≤ c + ε}, {f ≤ c - ε'}; K)` obtained from these
identifications, followed by the inclusions `j` and `k` of the two sublevel pairs, agree. No
orientation of the bundles `ν⁻ j` is assumed. -/
theorem singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv_comp_ofInclusionMap
    [Finite ι] (hk : 1 ≤ n) (hf : ∀ j s, ContMDiffAt I 𝓘(ℝ) 2 f (i j s))
    (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (F j))
    {κ : ι → Type u} [∀ j, Fintype (κ j)]
    (hV : ∀ j, letI := (i j).normalSpaceFiberBundle hn (hdim j)
      HasLocalSubbundleFrames (P j) (κ j) ((h j).negativeNormalSpace hn (g j)))
    (hε' : 0 < ε') (hεε' : ε' ≤ ε)
    (hΘc : ∀ j, ContinuousOn (Θ j) ((h j).negativeDiscBundle hn (P j) (g j) ε))
    (hΘf : ∀ j, ∀ x ∈ (h j).negativeDiscBundle hn (P j) (g j) ε,
      f (Θ j x) = c + 2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd)
    (K : Type u) [CommRing K] (o : ∀ j, Orientation ℝ (κ j → ℝ) (Fin (Fintype.card (κ j))))
    (d : ℕ)
    (hψ' : letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
          fun s ↦ (h j).negativeNormalSpace hn (g j) s) :=
        fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j))
      IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
        ((h j).negativeDiscCharacteristicMap hn (g j) (κ j → ℝ) hε'
          ((hΘc j).mono ((h j).negativeDiscBundle_mono hn (P j) (g j) hεε'))
          fun x hx ↦ hΘf j x ((h j).negativeDiscBundle_mono hn (P j) (g j) hεε' hx))
        (ModuleCat.of K K) d))
    (hψ : letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
          fun s ↦ (h j).negativeNormalSpace hn (g j) s) :=
        fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j))
      IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
        ((h j).negativeDiscCharacteristicMap hn (g j) (κ j → ℝ) (hε'.trans_le hεε') (hΘc j)
          (hΘf j))
        (ModuleCat.of K K) d)) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    haveI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j) s) :=
      fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j))
    letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦ (h j).negativeNormalSpace hn (g j) s :=
      fun j ↦ (hV j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦ (h j).negativeNormalSpace hn (g j) s :=
      fun j ↦ (hV j).vectorBundle
    haveI := hψ'
    haveI := hψ
    (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs
        (fun j ↦ (Fintype.card_fin _).trans (Module.finrank_fintype_fun_eq_card ℝ).symm) K o
        (fun j ↦ (h j).isFiberGauge_negativeNormalGauge (F' := κ j → ℝ) hn (g j) hk (hf j)
          (hdim j) hε')
        (fun _ ↦ Module.finrank_fintype_fun_eq_card ℝ)
        (fun j ↦ (h j).negativeDiscCharacteristicMap hn (g j) (κ j → ℝ) hε'
          ((hΘc j).mono ((h j).negativeDiscBundle_mono hn (P j) (g j) hεε'))
          fun x hx ↦ hΘf j x ((h j).negativeDiscBundle_mono hn (P j) (g j) hεε' hx)) d).inv ≫
        TopPair.singularHomologyMap (TopPair.ofInclusionMap (X := TopCat.of M) (Y := TopCat.of M)
          (sublevel_mono f (by linarith : c - ε' ≤ c + ε'))
          (sublevel_mono f (by linarith : c - ε' ≤ c + ε))
          (ContinuousMap.inclusion (sublevel_mono f (by linarith : c + ε' ≤ c + ε)))
          fun _ hx ↦ hx) (ModuleCat.of K K) d =
      (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs
          (fun j ↦ (Fintype.card_fin _).trans (Module.finrank_fintype_fun_eq_card ℝ).symm) K o
          (fun j ↦ (h j).isFiberGauge_negativeNormalGauge (F' := κ j → ℝ) hn (g j) hk (hf j)
            (hdim j) (hε'.trans_le hεε'))
          (fun _ ↦ Module.finrank_fintype_fun_eq_card ℝ)
          (fun j ↦ (h j).negativeDiscCharacteristicMap hn (g j) (κ j → ℝ) (hε'.trans_le hεε')
            (hΘc j) (hΘf j)) d).inv ≫
        TopPair.singularHomologyMap (TopPair.ofInclusionMap (X := TopCat.of M) (Y := TopCat.of M)
          (sublevel_mono f (by linarith : c - ε ≤ c + ε))
          (sublevel_mono f (by linarith : c - ε' ≤ c + ε))
          (ContinuousMap.inclusion (sublevel_mono f le_rfl))
          fun _ hx ↦ sublevel_mono f (by linarith : c - ε ≤ c - ε') hx) (ModuleCat.of K K) d := by
  let _ (j : ι) := (i j).normalSpaceFiberBundle hn (hdim j)
  have _ (j : ι) := (i j).normalSpaceVectorBundle hn (hdim j)
  let _ (j : ι) := subbundleTopology (P j) (F' := κ j → ℝ) ((h j).negativeNormalSpace hn (g j))
  let _ (j : ι) := (hV j).fiberBundle
  have _ (j : ι) := (hV j).vectorBundle
  have := hψ'
  have := hψ
  -- On the summand of `j`, both sides are the twisted readings of one piece, followed by
  -- `eqToHom` for `d = (d - |κ j|) + |κ j|`, which commutes past the maps induced in homology.
  refine biproduct.hom_ext' _ _ fun ⟨j, hj⟩ ↦ ?_
  have hd : d - Fintype.card (κ j) + Module.finrank ℝ (κ j → ℝ) = d := by
    rw [Module.finrank_fintype_fun_eq_card, Nat.sub_add_cancel hj]
  refine (ι_singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv_assoc
      (F := fun j ↦ κ j → ℝ) (E := fun j s ↦ (h j).negativeNormalSpace hn (g j) s)
      (r := fun j ↦ Fintype.card (κ j)) (k := K)
      (ψ := fun j ↦ (h j).negativeDiscCharacteristicMap hn (g j) (κ j → ℝ) hε'
        ((hΘc j).mono ((h j).negativeDiscBundle_mono hn (P j) (g j) hεε'))
        fun x hx ↦ hΘf j x ((h j).negativeDiscBundle_mono hn (P j) (g j) hεε' hx))
      _ _ _ _ _ j hj _).trans ?_
  symm
  refine (ι_singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv_assoc
      (F := fun j ↦ κ j → ℝ) (E := fun j s ↦ (h j).negativeNormalSpace hn (g j) s)
      (r := fun j ↦ Fintype.card (κ j)) (k := K)
      (ψ := fun j ↦ (h j).negativeDiscCharacteristicMap hn (g j) (κ j → ℝ) (hε'.trans_le hεε')
        (hΘc j) (hΘf j))
      _ _ _ _ _ j hj _).trans ?_
  -- The summands meet the twisted homology of the piece in degree `(d - |κ j|) + |κ j|`, which is
  -- `d` only propositionally; `hnat` carries the per-piece identity across that `eqToHom`.
  have hnat {A : ModuleCat.{u} K} {X X' Y : ℕ → ModuleCat.{u} K} (z : ∀ m, X m ⟶ Y m)
      (z' : ∀ m, X' m ⟶ Y m) {m m' : ℕ} (w : m = m') (u : A ⟶ X m) (v : A ⟶ X' m)
      (huv : u ≫ z m = v ≫ z' m) :
      u ≫ eqToHom (congrArg X w) ≫ z m' = v ≫ eqToHom (congrArg X' w) ≫ z' m' := by
    subst w
    simpa using huv
  exact hnat (X := fun m ↦ TopPair.singularHomology _ (ModuleCat.of K K) m)
    (X' := fun m ↦ TopPair.singularHomology _ (ModuleCat.of K K) m)
    (fun m ↦ TopPair.singularHomologyMap _ (ModuleCat.of K K) m ≫
      TopPair.singularHomologyMap _ (ModuleCat.of K K) m)
    (fun m ↦ TopPair.singularHomologyMap _ (ModuleCat.of K K) m ≫
      TopPair.singularHomologyMap _ (ModuleCat.of K K) m) hd _ _
    (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_inv_comp_negativeDiscCharacteristicMap
      hk (hf j) (hdim j) (hV j) hε' hεε' (hΘc j) (hΘf j) K (o j) (d - Fintype.card (κ j))).symm

end TauCeti.SmoothEmbedding
