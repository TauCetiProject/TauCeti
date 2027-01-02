/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.Lemmas
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Kernel.Finite

/-!
# Operations on the base of a composition-product

Mathlib's `MeasureTheory.Measure.compProd` records how `μ ⊗ₘ κ` reacts to operations on the
kernel, but not what happens when the *base* measure is pushed forward. In general nothing does:
`(μ ⊗ₘ κ).map (Prod.map f id)` cannot be read off `μ.map f`, because `κ` still sees the finer
information carried by the points of the source. It can when `κ` itself factors through `f`, and
that case is the main content of this file. It is the base-side counterpart of Mathlib's
`MeasureTheory.Measure.compProd_map`, which pushes the kernel side forward instead.

Restricting the base, by contrast, always commutes with the composition-product, and restricting
`μ ⊗ₘ κ` to a measurable set before projecting onto the first coordinate weights `μ` by the
kernel masses of the vertical sections. The composition-product is also monotone in the base and
in the kernel, and homogeneous in the base.

## Main statements

* `MeasureTheory.Measure.map_prodMap_compProd_comap` — for `f : W → Y` measurable and
  `κ : Kernel Y Z`, `(μ ⊗ₘ κ.comap f hf).map (Prod.map f id) = μ.map f ⊗ₘ κ`.
* `MeasureTheory.MeasurePreserving.compProd` — transport a composition-product by a pair of
  measure-preserving maps on the base and fibres.
* `MeasureTheory.Measure.map_prodMap_compProd_comap_prodMk` — if `g` has conditional law `κ`
  given `f` under `μ`, then forgetting `g` in `μ ⊗ₘ η.comap (f, g)` averages `η` over `κ`.
* `ProbabilityTheory.Kernel.comap_compProd` — pulling back the input of `κ ⊗ₖ η` pulls back the
  input of both factors.
* `ProbabilityTheory.Kernel.comap_compProd_comap_snd` — when `η` reads only the output of `κ`,
  pulling back the input of `κ ⊗ₖ η.comap Prod.snd` pulls back the input of `κ` alone.
* `MeasureTheory.Measure.compProd_comap_map` — pushing a kernel forward along `g` before pulling
  its input back along `f` pushes the composition-product forward along `Prod.map id g`.
* `MeasureTheory.Measure.map_map_swap_compProd_prodMkLeft` — given `y`, two independent draws
  from `c y` and `κ y` can be made in either order.
* `MeasureTheory.Measure.compProd_restrict_left` — restricting the base to `s` restricts the
  composition-product to `s ×ˢ univ`.
* `MeasurableEmbedding.comap_compProd` — pulling `μ ⊗ₘ κ` back along `Prod.map f id`, for a
  measurable embedding `f` of the base, pulls back `μ` and the input of `κ`.
* `MeasureTheory.Measure.sFinite_fst_of_compProd_fst_eq` — if some kernel `κ` satisfies
  `ρ.fst ⊗ₘ κ = ρ`, then `ρ.fst` is s-finite.
* `MeasureTheory.Measure.restrict_singleton_compProd`: over a point `a` of the base, `μ ⊗ₘ κ` is
  `μ {a}` times the row `κ a` on the fibre over `a`.
* `MeasureTheory.Measure.compProd_apply_preimage_fst_singleton_inter`: the part of any set `T`
  over a point `a` of the base has mass `μ {a}` times the `κ a`-mass of the section of `T` at `a`.
* `MeasureTheory.Measure.AbsolutelyContinuous.measureReal_compProd_preimage_fst_singleton_inter`
  gives the scaling factor `ν {j} / μ {j}` for real masses over `j` when `ν ≪ μ`.
* `MeasureTheory.Measure.map_fst_restrict_compProd_eq_withDensity` — restricting `μ ⊗ₘ κ` to `A`
  and projecting onto the first coordinate gives `μ.withDensity (fun x ↦ κ x (Prod.mk x ⁻¹' A))`.
* `MeasureTheory.Measure.sigmaFinite_compProd` — `μ ⊗ₘ κ` is σ-finite if `μ` is σ-finite and every
  `κ x` is finite.
* `MeasureTheory.Measure.setLIntegral_compProd_comp_fst_le` — for measurable sets `s` and `V` and
  a measurable `F : W → ℝ≥0∞`, if `κ a V ≤ M` for almost every `a ∈ s`, the integral of `F (p.1)`
  over `s ×ˢ V` against `μ ⊗ₘ κ` is at most `M` times that of `F` over `s`.
* `MeasureTheory.Measure.lintegral_map_sumElim_compProd`: for vectors indexed by `κ` and `ι`, the
  integral against the image of `μ ⊗ₘ η` in the vectors indexed by `ι ⊕ κ` is an iterated integral.
* `MeasureTheory.Measure.quasiMeasurePreserving_fst_compProd` — `Prod.fst` is quasi-measure
  preserving from `μ ⊗ₘ κ` to `μ` without finiteness or Markov hypotheses.
* `MeasureTheory.Measure.lintegral_compProd₀` — the integral of an almost everywhere measurable
  function against `μ ⊗ₘ κ` is an iterated integral.
* `AEMeasurable.lintegral_compProd` — the inner integrals of the iterated integral of an almost
  everywhere measurable function against `μ ⊗ₘ κ` are almost everywhere measurable for `μ`.
* `MeasureTheory.Measure.compProd_mono` — `μ ⊗ₘ κ` is monotone in `μ` and in `κ`.
* `MeasureTheory.Measure.compProd_smul_left'` — `(c • μ) ⊗ₘ κ = c • (μ ⊗ₘ κ)` without
  s-finiteness hypotheses.
* `MeasureTheory.Measure.fst_compProd_of_ae_apply_univ` — the first marginal of `μ ⊗ₘ κ` is `μ`
  as soon as `κ s` has mass one for `μ`-almost every `s`.
* `MeasureTheory.Measure.measureReal_compProd_singleton` and
  `MeasureTheory.Measure.measureReal_compProd_prod` — on finite spaces, `μ ⊗ₘ κ` gives the pair
  `(x, y)` the mass `μ {x} κ x {y}`, and a rectangle the sum of these masses over its pairs.
* `MeasureTheory.Measure.ae_compProd_measure_singleton_ne_zero` — on a countable space with
  measurable singletons, `μ ⊗ₘ κ`-almost every `(x, z)` has `κ x {z} ≠ 0`.
* `MeasureTheory.Measure.ae_compProd_of_ae_eq_dirac` — if `κ a = Measure.dirac (f a)` for
  `μ`-almost every `a` and `f` has countable range into a space with measurable singletons, then
  `μ ⊗ₘ κ`-almost every pair lies on the graph of `f`.
* `MeasureTheory.Measure.map_prod_eq_map_compProd_of_eq_sum` — an independent draw from `ν` and a
  noise of law `ρ`, updated jointly to `(g x, f (w, x))`, has the law `ρ.map g ⊗ₘ κ` if this holds
  on finitely many pieces of `ρ` on which `g` is constant.
* `ProbabilityTheory.Kernel.fst_const` — the first marginal of a constant kernel is the constant
  kernel of the first marginal.
* `ProbabilityTheory.Kernel.const_compProd_prodMkLeft` and
  `ProbabilityTheory.Kernel.const_compProd_prodMkLeft_apply` — bridging `μ ⊗ₘ κ` with
  `Kernel.const γ μ ⊗ₖ Kernel.prodMkLeft γ κ`.

## Provenance

`MeasureTheory.Measure.setLIntegral_compProd_comp_fst_le` is adapted from grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC), folder `grh`, file
`src/Lib/DiscreteSeries/Bruhat/FourierKernels.lean` (`New.Floors.setLIntegral_comp_fst_le`), with
the mass bound required only for almost every point of `s`.
-/

public section

noncomputable section

open ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ]

/-- Pulling back the input of a composition-product pulls back the input of both factors. -/
theorem comap_compProd (κ : Kernel α β) [IsSFiniteKernel κ] (η : Kernel (α × β) γ)
    [IsSFiniteKernel η] {f : δ → α} (hf : Measurable f) :
    (κ ⊗ₖ η).comap f hf = κ.comap f hf ⊗ₖ η.comap (Prod.map f id) (hf.prodMap measurable_id) := by
  ext x s hs
  rw [comap_apply, compProd_apply hs, compProd_apply hs]
  simp [comap_apply]

/-- Pulling back the input of `κ ⊗ₖ η.comap Prod.snd`, whose second factor reads only the output of
`κ`, pulls back the input of `κ` alone. -/
theorem comap_compProd_comap_snd (κ : Kernel α β) [IsSFiniteKernel κ] (η : Kernel β γ)
    [IsSFiniteKernel η] {f : δ → α} (hf : Measurable f) :
    (κ ⊗ₖ η.comap Prod.snd measurable_snd).comap f hf =
      κ.comap f hf ⊗ₖ η.comap Prod.snd measurable_snd := by
  rw [comap_compProd]
  -- `(η.comap Prod.snd).comap (Prod.map f id)` reads the second component, so it is
  -- definitionally `η.comap Prod.snd`.
  rfl

/-- Pulling back the input of a kernel commutes with forgetting the first output coordinate. -/
@[simp]
theorem snd_comap (κ : Kernel α (β × γ)) {f : δ → α} (hf : Measurable f) :
    (κ.comap f hf).snd = κ.snd.comap f hf := by
  ext x : 1
  rw [snd_apply, comap_apply, comap_apply, snd_apply]

end ProbabilityTheory.Kernel

namespace MeasureTheory.Measure

variable {W Y Z : Type*} [MeasurableSpace W] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Projecting a composition-product onto its first coordinate is quasi-measure preserving for any
measure `μ` and kernel `κ`, with no s-finiteness or Markov hypothesis. -/
@[fun_prop]
theorem quasiMeasurePreserving_fst_compProd (μ : Measure W) (κ : Kernel W Z) :
    QuasiMeasurePreserving Prod.fst (μ ⊗ₘ κ) μ := by
  refine ⟨measurable_fst.aemeasurable, AbsolutelyContinuous.mk fun s hs hμs ↦ ?_⟩
  by_cases hμ : SFinite μ
  swap
  · simp [compProd_of_not_sfinite _ _ hμ]
  by_cases hκ : IsSFiniteKernel κ
  swap
  · simp [compProd_of_not_isSFiniteKernel _ _ hκ]
  rw [map_apply measurable_fst hs, compProd_apply (measurable_fst hs)]
  exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (measurable_fst hs))).2
    ((measure_eq_zero_iff_ae_notMem.1 hμs).mono fun a ha ↦ by simp [Set.preimage, ha])

/-- The integral of an almost everywhere measurable function against `μ ⊗ₘ κ` is an iterated
integral. Mathlib's `MeasureTheory.Measure.lintegral_compProd` is the case of a measurable
function. -/
theorem lintegral_compProd₀ {μ : Measure W} [SFinite μ] {κ : Kernel W Z} [IsSFiniteKernel κ]
    {f : W × Z → ℝ≥0∞} (hf : AEMeasurable f (μ ⊗ₘ κ)) :
    ∫⁻ p, f p ∂(μ ⊗ₘ κ) = ∫⁻ x, ∫⁻ z, f (x, z) ∂κ x ∂μ := by
  rw [compProd, Kernel.lintegral_compProd₀ _ _ _ hf]
  simp

/-- If `f` is almost everywhere measurable for `μ ⊗ₘ κ`, then its integral over the kernel fibre is
almost everywhere measurable for `μ`. -/
theorem _root_.AEMeasurable.lintegral_compProd {μ : Measure W} [SFinite μ] {κ : Kernel W Z}
    [IsSFiniteKernel κ] {f : W × Z → ℝ≥0∞} (hf : AEMeasurable f (μ ⊗ₘ κ)) :
    AEMeasurable (fun x ↦ ∫⁻ z, f (x, z) ∂κ x) μ := by
  obtain ⟨g, hg, hfg⟩ := hf
  exact ⟨fun x ↦ ∫⁻ z, g (x, z) ∂κ x, hg.lintegral_kernel_prod_right',
    (ae_ae_of_ae_compProd hfg).mono fun x hx ↦ lintegral_congr_ae hx⟩

/-- The composition-product is monotone in the base measure and in the kernel. Only the larger base
measure and the larger kernel have to be s-finite. -/
theorem compProd_mono {μ ν : Measure W} [SFinite ν] {κ η : Kernel W Z} [IsSFiniteKernel η]
    (hμν : μ ≤ ν) (hκη : ∀ᵐ x ∂μ, κ x ≤ η x) : μ ⊗ₘ κ ≤ ν ⊗ₘ η := by
  have : SFinite μ := sfinite_of_absolutelyContinuous hμν.absolutelyContinuous
  by_cases hκ : IsSFiniteKernel κ
  swap
  · simp [hκ, Measure.zero_le]
  refine Measure.le_iff.2 fun C hC ↦ ?_
  rw [compProd_apply hC, compProd_apply hC]
  exact (lintegral_mono_ae (hκη.mono fun x hx ↦ hx _)).trans (lintegral_mono' hμν le_rfl)

/-- Scaling the base measure scales the composition-product. This is Mathlib's
`MeasureTheory.Measure.compProd_smul_left` without its finiteness hypotheses: if `μ` or `κ` is not
s-finite, then both sides are `0`. -/
theorem compProd_smul_left' (c : ℝ≥0∞) (μ : Measure W) (κ : Kernel W Z) :
    (c • μ) ⊗ₘ κ = c • (μ ⊗ₘ κ) := by
  by_cases hκ : IsSFiniteKernel κ
  swap
  · simp [hκ]
  by_cases hμ : SFinite μ
  · exact compProd_smul_left c
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hcμ : ¬ SFinite (c • μ) := fun _ ↦ hμ <|
    sfinite_of_absolutelyContinuous (Measure.absolutelyContinuous_smul hc)
  simp [hμ, hcμ]

/-- If a kernel factors through a measurable map `f : W → Y`, then pushing the base of the
composition-product forward along `f` gives back the composition-product over the pushed-forward
base: `(μ ⊗ₘ κ.comap f hf).map (Prod.map f id) = μ.map f ⊗ₘ κ`.

Without the factorization hypothesis the left-hand side genuinely depends on more than `μ.map f`,
so the `comap` on the left is not decoration. -/
theorem map_prodMap_compProd_comap (μ : Measure W) [SFinite μ] (κ : Kernel Y Z)
    [IsSFiniteKernel κ] {f : W → Y} (hf : Measurable f) :
    (μ ⊗ₘ κ.comap f hf).map (Prod.map f id) = μ.map f ⊗ₘ κ := by
  have hmap : Measurable (Prod.map f (id : Z → Z)) := hf.prodMap measurable_id
  ext s hs
  rw [map_apply hmap hs, compProd_apply (hs.preimage hmap), compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  simp [Set.preimage_preimage]

/-- A product map preserves composition-products if the base map preserves the base measures
and the fibre map is measurable and preserves the corresponding kernel laws almost everywhere
with respect to the source base measure. -/
theorem _root_.MeasureTheory.MeasurePreserving.compProd {T : Type*} [MeasurableSpace T]
    {μ : Measure W} {ν : Measure Y} [SFinite μ]
    {κ : Kernel W Z} {η : Kernel Y T} [IsSFiniteKernel κ] [IsSFiniteKernel η]
    {f : W → Y} {g : Z → T} (hf : MeasurePreserving f μ ν) (hg : Measurable g)
    (h : ∀ᵐ x ∂μ, MeasurePreserving g (κ x) (η (f x))) :
    MeasurePreserving (Prod.map f g) (μ ⊗ₘ κ) (ν ⊗ₘ η) := by
  have heq : κ.map g =ᵐ[μ] η.comap f hf.measurable := by
    filter_upwards [h] with x hx
    rw [Kernel.map_apply _ hg, Kernel.comap_apply, hx.map_eq]
  refine ⟨hf.measurable.prodMap hg, ?_⟩
  calc
    _ = (μ ⊗ₘ κ.map g).map (Prod.map f id) := by
      rw [compProd_map hg, map_map (hf.measurable.prodMap measurable_id) (measurable_id.prodMap hg)]
      simp only [Prod.map_comp_map, Function.comp_id, Function.id_comp]
    _ = (μ ⊗ₘ η.comap f hf.measurable).map (Prod.map f id) := by rw [compProd_congr heq]
    _ = ν ⊗ₘ η := by rw [map_prodMap_compProd_comap, hf.map_eq]

/-- After pairing each base coordinate with its fibre in a composition-product with a Markov
kernel, projecting onto both base coordinates recovers the original joint law. -/
@[simp]
theorem map_prodMap_fst_fst_map_compProd {X S T : Type*} [MeasurableSpace X]
    [MeasurableSpace S] [MeasurableSpace T] (π : Measure (X × Y)) [SFinite π]
    (ξ : Kernel (X × Y) (S × T)) [IsMarkovKernel ξ] :
    ((π ⊗ₘ ξ).map fun z ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2))).map
      (Prod.map Prod.fst Prod.fst) = π := by
  rw [map_map (measurable_fst.prodMap measurable_fst) (by fun_prop)]
  have hproj : Prod.map Prod.fst Prod.fst ∘
      (fun z : (X × Y) × S × T ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2))) = Prod.fst := rfl
  rw [hproj, ← Measure.fst, fst_compProd]

/-- Pushing a kernel forward along `g` before pulling its input back along `f` pushes the second
factor of the composition-product forward along `Prod.map id g`, with no s-finiteness assumption on
the base measure `μ`. -/
theorem compProd_comap_map {T : Type*} [MeasurableSpace T] (μ : Measure W)
    (κ : Kernel Y Z) [IsSFiniteKernel κ] {f : W → Y} (hf : Measurable f)
    {g : Z → T} (hg : Measurable g) :
    μ ⊗ₘ (κ.map g).comap f hf = (μ ⊗ₘ κ.comap f hf).map (Prod.map id g) := by
  by_cases hμ : SFinite μ
  swap
  · simp [compProd_of_not_sfinite _ _ hμ]
  rw [Kernel.comap_map_comm κ hf hg, compProd_map hg]

/-- Given `y`, drawing `w` from `c y` and `z` from `κ y` independently does not depend on the order
of the two draws: reordering `((w, y), z)` as `((y, z), w)` turns
`(ν ⊗ₘ c).map Prod.swap ⊗ₘ Kernel.prodMkLeft W κ` into `(ν ⊗ₘ κ) ⊗ₘ Kernel.prodMkRight Z c`. -/
theorem map_map_swap_compProd_prodMkLeft (ν : Measure Y) [SFinite ν] (c : Kernel Y W)
    [IsSFiniteKernel c] (κ : Kernel Y Z) [IsSFiniteKernel κ] :
    ((ν ⊗ₘ c).map Prod.swap ⊗ₘ Kernel.prodMkLeft W κ).map
        (MeasurableEquiv.prodAssoc.trans MeasurableEquiv.prodComm) =
      (ν ⊗ₘ κ) ⊗ₘ Kernel.prodMkRight Z c := by
  set e := (MeasurableEquiv.prodAssoc (α := W) (β := Y) (γ := Z)).trans MeasurableEquiv.prodComm
  ext s hs
  have hs' : MeasurableSet (e ⁻¹' s) := e.measurable hs
  have hm := (Kernel.measurable_kernel_prodMk_left hs' (κ := Kernel.prodMkLeft W κ)).comp
    measurable_swap
  simp only [Function.comp_def] at hm
  rw [map_apply e.measurable hs, compProd_apply hs', compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs') measurable_swap,
    lintegral_compProd hm, lintegral_compProd (Kernel.measurable_kernel_prodMk_left hs)]
  refine lintegral_congr fun y ↦ ?_
  -- Both inner integrals are the mass of one section of `s` under `c y ⊗ κ y`.
  have hsy : MeasurableSet {p : W × Z | ((y, p.2), p.1) ∈ s} := hs.preimage (by fun_prop)
  exact (prod_apply (μ := c y) (ν := κ y) hsy).symm.trans (prod_apply_symm hsy)

/-- **Integrating out a hidden variable.** Suppose that under `Q`, the variable `g` has conditional
law `κ` given the observed variable `f`. If a kernel `η` depends on both, then replacing `w` by
`f w` in `Q ⊗ₘ η.comap (f, g)`, which forgets `g` and keeps the output of `η`, leaves the
composition-product of the law of `f` with `η` averaged over `κ`.
This extends `map_prodMap_compProd_comap`, the case where `η` does not depend on `g`. -/
theorem map_prodMap_compProd_comap_prodMk {V β : Type*} [MeasurableSpace V] [MeasurableSpace β]
    (Q : Measure W) [SFinite Q] {f : W → V} {g : W → β}
    (hf : Measurable f) (hg : Measurable g) (κ : Kernel V β)
    (η : Kernel (V × β) Z) [IsSFiniteKernel η]
    (h : Q.map (fun w ↦ (f w, g w)) = Q.map f ⊗ₘ κ) :
    (Q ⊗ₘ η.comap (fun w ↦ (f w, g w)) (hf.prodMk hg)).map (Prod.map f id) =
      Q.map f ⊗ₘ (κ ⊗ₖ η).snd := by
  have hfg : Measurable fun w ↦ (f w, g w) := hf.prodMk hg
  calc (Q ⊗ₘ η.comap (fun w ↦ (f w, g w)) hfg).map (Prod.map f id)
      = ((Q ⊗ₘ η.comap (fun w ↦ (f w, g w)) hfg).map (Prod.map (fun w ↦ (f w, g w)) id)).map
          (Prod.map Prod.fst id) := by
        rw [map_map (by fun_prop) (by fun_prop)]
        rfl
    _ = ((Q.map f ⊗ₘ κ) ⊗ₘ η).map (Prod.map Prod.fst id) := by
        rw [map_prodMap_compProd_comap _ _ hfg, h]
    _ = ((Q.map f ⊗ₘ (κ ⊗ₖ η)).map MeasurableEquiv.prodAssoc.symm).map
          (Prod.map Prod.fst id) := by
        rw [compProd_assoc]
    _ = Q.map f ⊗ₘ (κ ⊗ₖ η).snd := by
        rw [map_map (by fun_prop) (by fun_prop), Kernel.snd_eq,
          compProd_map measurable_snd]
        refine congrArg (fun h ↦ Measure.map h _) (funext fun ⟨v, b, z⟩ ↦ ?_)
        simp [MeasurableEquiv.prodAssoc]

/-- Restricting the base of a composition-product to `s` restricts the product to `s ×ˢ univ`.
This is the measure counterpart of Mathlib's `ProbabilityTheory.Kernel.compProd_restrict_left`. -/
theorem compProd_restrict_left (μ : Measure W) [SFinite μ] (κ : Kernel W Z)
    {s : Set W} (hs : MeasurableSet s) :
    μ.restrict s ⊗ₘ κ = (μ ⊗ₘ κ).restrict (s ×ˢ Set.univ) := by
  by_cases hκ : IsSFiniteKernel κ
  swap
  · simp [compProd_of_not_isSFiniteKernel _ _ hκ]
  rw [compProd, compProd, ← Kernel.restrict_const hs, ← Kernel.restrict_apply _ (hs.prod .univ),
    Kernel.compProd_restrict_left]

/-- Pulling a composition-product back along a measurable embedding `f` of the base pulls back the
base measure and the input of the kernel. -/
theorem _root_.MeasurableEmbedding.comap_compProd {f : W → Y} (hf : MeasurableEmbedding f)
    (μ : Measure Y) [SFinite μ] (κ : Kernel Y Z) [IsSFiniteKernel κ] :
    (μ ⊗ₘ κ).comap (Prod.map f id) = μ.comap f ⊗ₘ κ.comap f hf.measurable := by
  have hF : MeasurableEmbedding (Prod.map f (id : Z → Z)) := hf.prodMap .id
  apply hF.map_injective
  rw [hF.map_comap, map_prodMap_compProd_comap, hf.map_comap,
    compProd_restrict_left _ _ hf.measurableSet_range, Set.range_prodMap, Set.range_id]

/-- Restricting the base of a composition-product to a point `a` leaves the row `κ a` on the fibre
over `a`, weighted by the mass `μ {a}`. -/
theorem restrict_singleton_compProd (μ : Measure W) (a : W)
    (κ : Kernel W Z) [IsSFiniteKernel κ] :
    μ.restrict {a} ⊗ₘ κ = μ {a} • (κ a).map (Prod.mk a) := by
  rw [restrict_singleton, compProd_smul_left, dirac_compProd]

/-- The part of an arbitrary set `T` in the fibre over a point `a` has mass `μ {a}` times the mass
of the section of `T` at `a` under the row `κ a`. No measurability of `T` is needed. -/
theorem compProd_apply_preimage_fst_singleton_inter [MeasurableSingletonClass W]
    (μ : Measure W) [SFinite μ] (κ : Kernel W Z) [IsSFiniteKernel κ] (a : W) (T : Set (W × Z)) :
    (μ ⊗ₘ κ) (Prod.fst ⁻¹' {a} ∩ T) = μ {a} * (κ a).map (Prod.mk a) T := by
  rw [Set.inter_comm, ← restrict_apply' (measurable_fst (measurableSet_singleton a)),
    ← Set.prod_univ, ← compProd_restrict_left μ κ (measurableSet_singleton a),
    restrict_singleton_compProd, smul_apply, smul_eq_mul]

/-- If `ν ≪ μ`, changing the base from `μ` to `ν` multiplies the real mass of the part of
any set `T` over `j` by the ratio of the singleton masses. -/
theorem AbsolutelyContinuous.measureReal_compProd_preimage_fst_singleton_inter
    [MeasurableSingletonClass W] {μ ν : Measure W} [SigmaFinite μ] [SFinite ν] {κ : Kernel W Z}
    (hac : ν ≪ μ) (j : W) (T : Set (W × Z)) :
    (ν ⊗ₘ κ).real (Prod.fst ⁻¹' {j} ∩ T) =
      ν.real {j} / μ.real {j} * (μ ⊗ₘ κ).real (Prod.fst ⁻¹' {j} ∩ T) := by
  by_cases hκ : IsSFiniteKernel κ
  swap
  · simp [compProd_of_not_isSFiniteKernel _ _ hκ]
  simp only [measureReal_def, compProd_apply_preimage_fst_singleton_inter, ENNReal.toReal_mul]
  rcases eq_or_ne (μ {j}) 0 with h | h
  · simp [hac h, h]
  · field_simp [ENNReal.toReal_ne_zero.mpr ⟨h, measure_singleton_lt_top.ne⟩]

/-- Restricting a composition-product `μ ⊗ₘ κ` to a measurable set `A` and projecting onto the
first coordinate weights the base measure `μ` by the kernel masses of the sections of `A`.
This generalizes the product-measure identity `map_fst_restrict_prod_eq_withDensity` to
location-dependent s-finite kernels. -/
theorem map_fst_restrict_compProd_eq_withDensity (μ : Measure W) [SFinite μ]
    (κ : Kernel W Z) [IsSFiniteKernel κ] {A : Set (W × Z)} (hA : MeasurableSet A) :
    ((μ ⊗ₘ κ).restrict A).map Prod.fst = μ.withDensity (fun x ↦ κ x (Prod.mk x ⁻¹' A)) := by
  ext s hs
  rw [map_apply measurable_fst hs, restrict_apply (hs.preimage measurable_fst),
    compProd_apply ((hs.preimage measurable_fst).inter hA),
    withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s <;> simp [Set.preimage_preimage, hx]

/-- The composition-product of a σ-finite measure and a kernel of finite measures is σ-finite. The
masses of the measures `κ x` need not be bounded uniformly in `x`. -/
instance sigmaFinite_compProd (μ : Measure W) [SigmaFinite μ] (κ : Kernel W Z)
    [∀ x, IsFiniteMeasure (κ x)] : SigmaFinite (μ ⊗ₘ κ) := by
  have := κ.isSFiniteKernel_of_isFiniteMeasure
  refine .of_map _ measurable_fst.aemeasurable ?_
  rw [← restrict_univ (μ := μ ⊗ₘ κ), map_fst_restrict_compProd_eq_withDensity μ κ .univ]
  exact .withDensity_of_ne_top' fun x ↦ measure_ne_top (κ x) _

/-- The first marginal of a measure that is disintegrated over it by some kernel is s-finite. The
kernel is not assumed to be s-finite. -/
theorem sFinite_fst_of_compProd_fst_eq {ρ : Measure (W × Z)} {κ : Kernel W Z}
    (hκ : ρ.fst ⊗ₘ κ = ρ) : SFinite ρ.fst := by
  by_contra h
  rw [compProd_of_not_sfinite _ _ h] at hκ
  exact h (by rw [← hκ, fst_zero]; infer_instance)

/-- The first marginal of `μ ⊗ₘ κ` is `μ` when `κ s` has mass one for `μ`-almost every `s`. -/
theorem fst_compProd_of_ae_apply_univ (μ : Measure W) [SFinite μ] (κ : Kernel W Z)
    [IsSFiniteKernel κ] (hκ : ∀ᵐ s ∂μ, κ s Set.univ = 1) :
    (μ ⊗ₘ κ).fst = μ := by
  have h := map_fst_restrict_compProd_eq_withDensity μ κ MeasurableSet.univ
  rw [restrict_univ] at h
  simp_rw [Set.preimage_univ] at h
  rw [fst, h]
  exact (withDensity_congr_ae hκ).trans withDensity_one

/-- The composition-product `μ ⊗ₘ κ` gives the pair `(x, y)` the mass `μ {x} κ x {y}`. -/
theorem measureReal_compProd_singleton [MeasurableSingletonClass W] [MeasurableSingletonClass Z]
    {μ : Measure W} [SFinite μ] {κ : Kernel W Z} [IsSFiniteKernel κ] (x : W) (y : Z) :
    (μ ⊗ₘ κ).real {(x, y)} = μ.real {x} * (κ x).real {y} := by
  rw [← Set.singleton_prod_singleton, measureReal_def,
    compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton y),
    lintegral_singleton, ENNReal.toReal_mul, mul_comm, measureReal_def, measureReal_def]

/-- On finite spaces, the mass of a rectangle `A ×ˢ B` under `μ ⊗ₘ κ` is the sum of the masses
`μ {x} κ x {y}` over the pairs with `x ∈ A` and `y ∈ B`. -/
theorem measureReal_compProd_prod [Fintype W] [Fintype Z] [MeasurableSingletonClass W]
    [MeasurableSingletonClass Z] {μ : Measure W} [IsFiniteMeasure μ] {κ : Kernel W Z}
    [IsFiniteKernel κ] (A : Set W) (B : Set Z) :
    (μ ⊗ₘ κ).real (A ×ˢ B) =
      ∑ x, ∑ y, A.indicator 1 x * B.indicator 1 y * (μ.real {x} * (κ x).real {y}) := by
  rw [measureReal_eq_sum_indicator_one_mul, Fintype.sum_prod_type]
  simp only [Set.indicator_prod_one, measureReal_compProd_singleton]

/-- On a countable space with measurable singletons, almost every point `(x, z)` of a
composition-product `μ ⊗ₘ κ` is an atom of the kernel row `κ x`: `κ x {z} ≠ 0`. -/
theorem ae_compProd_measure_singleton_ne_zero [Countable Z] [MeasurableSingletonClass Z]
    (μ : Measure W) (κ : Kernel W Z) : ∀ᵐ p ∂(μ ⊗ₘ κ), κ p.1 {p.2} ≠ 0 := by
  refine ae_compProd_of_ae_ae ?_ (ae_of_all _ fun _ ↦ ae_iff_of_countable.2 fun _ ↦ id)
  exact (measurableSet_eq_fun (measurable_from_prod_countable_left fun z ↦
    κ.measurable_coe (measurableSet_singleton z)) measurable_const).compl

/-- If a kernel `κ` agrees `μ`-almost everywhere with `Measure.dirac (f a)` for a function `f`
with countable range into a space with measurable singletons, then almost every pair drawn from
`μ ⊗ₘ κ` lies on the graph of `f`. -/
theorem ae_compProd_of_ae_eq_dirac [MeasurableSingletonClass Z]
    {μ : Measure W} {κ : Kernel W Z} {f : W → Z} (hf : (Set.range f).Countable)
    (hκ : ∀ᵐ a ∂μ, κ a = Measure.dirac (f a)) :
    ∀ᵐ x ∂(μ ⊗ₘ κ), x.2 = f x.1 := by
  -- Test each possible output separately, since the graph of f need not be measurable.
  have h : ∀ᵐ x ∂(μ ⊗ₘ κ), ∀ z ∈ Set.range f, κ x.1 {z} = 1 → x.2 = z := by
    refine (ae_ball_iff hf).2 fun z _ ↦ ae_compProd_of_ae_ae ?_ ?_
    · exact MeasurableSet.imp
        (((κ.measurable_coe (measurableSet_singleton z)).comp measurable_fst)
          (measurableSet_singleton 1))
        (measurable_snd (measurableSet_singleton z))
    filter_upwards [hκ] with w hw
    rw [hw, ae_dirac_eq, Filter.eventually_pure]
    simp [Set.indicator_eq_one_iff_mem]
  filter_upwards [h, (quasiMeasurePreserving_fst_compProd μ κ).ae hκ] with x hx hκx
  exact hx _ (Set.mem_range_self x.1) (by simp [hκx])

/-- **Checking a conditional law one piece of the noise at a time.** Let `w` have law `ν` and let
the noise `x` have law `ρ`, independently. Split `ρ` into finitely many pieces, on each of which
`g x` is almost surely constant. If on each piece the law of `f (w, x)` is the row of `κ` at that
constant, up to the mass of the piece, then `κ` is the conditional law of `f (w, x)` given
`g x`. -/
theorem map_prod_eq_map_compProd_of_eq_sum {X J : Type*} [MeasurableSpace X] {ν : Measure W}
    {ρ : Measure X} {s : Finset J} {η : J → Measure X} (hη : ∀ j ∈ s, SFinite (η j))
    {g : X → Y} {f : W × X → Z} {κ : Kernel Y Z} [IsSFiniteKernel κ] {e : J → Y}
    (hg : Measurable g) (hf : Measurable f) (hρ : ρ = ∑ j ∈ s, η j)
    (he : ∀ j ∈ s, ∀ᵐ x ∂η j, g x = e j)
    (hs : ∀ j ∈ s, (ν.prod (η j)).map f = η j Set.univ • κ (e j)) :
    (ν.prod ρ).map (fun p ↦ (g p.2, f p)) = ρ.map g ⊗ₘ κ := by
  have hF : Measurable fun p : W × X ↦ (g p.2, f p) := (hg.comp measurable_snd).prodMk hf
  have (j : s) : SFinite (η j) := hη j j.property
  -- On one piece `g` is the constant `e j`.
  have hpiece (j : s) :
      (ν.prod (η j)).map (fun p ↦ (g p.2, f p)) = (η j).map g ⊗ₘ κ := by
    have hae : (fun p : W × X ↦ (g p.2, f p)) =ᵐ[ν.prod (η j)] Prod.mk (e j) ∘ f := by
      filter_upwards [quasiMeasurePreserving_snd.ae (he j j.property)] with p hp
      rw [hp, Function.comp_apply]
    calc (ν.prod (η j)).map (fun p ↦ (g p.2, f p))
        = ((ν.prod (η j)).map f).map (Prod.mk (e j)) := by
          rw [map_congr hae, map_map measurable_prodMk_left hf]
      _ = η j Set.univ • (κ (e j)).map (Prod.mk (e j)) := by
          rw [hs j j.property, Measure.map_smul _ measurable_prodMk_left.aemeasurable]
      _ = (η j).map g ⊗ₘ κ := by
          rw [map_congr (he j j.property), map_const, compProd_smul_left, dirac_compProd]
  rw [hρ, ← sum_coe_finset, prod_sum_right, map_sum hF.aemeasurable, map_sum hg.aemeasurable,
    compProd_sum_left]
  exact congrArg sum (funext hpiece)

/-- Let `s` and `V` be measurable sets and `F` a measurable `ℝ≥0∞`-valued function of the first
variable. If almost every measure `κ a` with `a ∈ s` gives mass at most `M` to `V`, the integral of
`F (p.1)` over `s ×ˢ V` against `μ ⊗ₘ κ` is at most `M` times the integral of `F` over `s`. -/
theorem setLIntegral_compProd_comp_fst_le {μ : Measure W} [SFinite μ] {κ : Kernel W Z}
    [IsSFiniteKernel κ] {s : Set W} {V : Set Z} {M : ℝ≥0∞} {F : W → ℝ≥0∞} (hs : MeasurableSet s)
    (hV : MeasurableSet V) (hκ : ∀ᵐ a ∂μ, a ∈ s → κ a V ≤ M) (hF : Measurable F) :
    ∫⁻ p in s ×ˢ V, F p.1 ∂μ ⊗ₘ κ ≤ M * ∫⁻ a in s, F a ∂μ := by
  rw [Measure.setLIntegral_compProd (by fun_prop) hs hV, ← lintegral_const_mul M hF]
  refine lintegral_mono_ae (((ae_restrict_iff' hs).mpr hκ).mono fun a ha ↦ ?_)
  dsimp only
  rw [setLIntegral_const, mul_comm]
  exact mul_le_mul_left ha _

/-- Let `z` have distribution `μ` and, given `z`, let `x` have distribution `η z`. The integral of
`f` against the resulting measure of the joined vector `(x, z)` is the iterated integral. -/
theorem lintegral_map_sumElim_compProd {X ι κ : Type*} [MeasurableSpace X] {μ : Measure (κ → X)}
    [SFinite μ] {η : Kernel (κ → X) (ι → X)} [IsSFiniteKernel η] {f : (ι ⊕ κ → X) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂(μ ⊗ₘ η).map (fun p ↦ Sum.elim p.2 p.1) =
      ∫⁻ z, ∫⁻ x, f (Sum.elim x z) ∂η z ∂μ := by
  have h_join : Measurable fun p : (κ → X) × (ι → X) ↦ (Sum.elim p.2 p.1 : ι ⊕ κ → X) :=
    (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ κ ↦ X).symm.measurable.comp measurable_swap
  rw [lintegral_map hf h_join]
  exact lintegral_compProd (f := fun p ↦ f (Sum.elim p.2 p.1)) (hf.comp h_join)

end MeasureTheory.Measure

namespace ProbabilityTheory.Kernel

open MeasureTheory

variable {W Y Z : Type*} [MeasurableSpace W] [MeasurableSpace Y] [MeasurableSpace Z]

/-- The first marginal of a constant kernel is the constant kernel of the first marginal. -/
@[simp]
theorem fst_const (γ : Type*) [MeasurableSpace γ] (ρ : Measure (W × Y)) :
    (Kernel.const γ ρ).fst = Kernel.const γ ρ.fst := by
  rw [Measure.fst, Kernel.fst_eq, Kernel.map_const _ measurable_fst]

/-- Evaluating the composition-product of a constant kernel with `Kernel.prodMkLeft` gives the
measure-kernel composition-product `μ ⊗ₘ κ`. -/
theorem const_compProd_prodMkLeft_apply (γ : Type*) [MeasurableSpace γ] (μ : Measure W)
    (κ : Kernel W Z) (a : γ) :
    (Kernel.const γ μ ⊗ₖ Kernel.prodMkLeft γ κ) a = μ ⊗ₘ κ := by
  have : Nonempty γ := ⟨a⟩
  by_cases hμ : SFinite μ
  · by_cases hκ : IsSFiniteKernel κ
    · ext s hs
      simp [Kernel.compProd_apply hs, Measure.compProd_apply hs]
    · have hκ' : ¬ IsSFiniteKernel (Kernel.prodMkLeft γ κ) := by
        rwa [Kernel.isSFiniteKernel_prodMkLeft_iff]
      rw [Kernel.compProd_of_not_isSFiniteKernel_right _ _ hκ',
        Measure.compProd_of_not_isSFiniteKernel _ _ hκ, zero_apply]
  · have hμ' : ¬ IsSFiniteKernel (Kernel.const γ μ) := by
      rwa [Kernel.isSFiniteKernel_const]
    rw [Kernel.compProd_of_not_isSFiniteKernel_left _ _ hμ',
      Measure.compProd_of_not_sfinite _ _ hμ, zero_apply]

/-- Bridging the kernel composition-product `(Kernel.const γ μ) ⊗ₖ (Kernel.prodMkLeft γ κ)` with
the constant kernel of `μ ⊗ₘ κ`. -/
@[simp]
theorem const_compProd_prodMkLeft (γ : Type*) [MeasurableSpace γ] (μ : Measure W)
    (κ : Kernel W Z) :
    Kernel.const γ μ ⊗ₖ Kernel.prodMkLeft γ κ = Kernel.const γ (μ ⊗ₘ κ) := by
  ext a : 1
  rw [const_compProd_prodMkLeft_apply, Kernel.const_apply]

end ProbabilityTheory.Kernel
