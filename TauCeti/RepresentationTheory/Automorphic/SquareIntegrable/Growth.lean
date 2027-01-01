/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.QuotientMeasure.Growth
public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.KFinite
public import TauCeti.RepresentationTheory.Automorphic.SquareIntegrable.Basic
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Transitive
import TauCeti.Geometry.Lie.RealReductive.Polar
import TauCeti.Geometry.Lie.RealReductive.Unimodular
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Group.Action
import TauCeti.RepresentationTheory.Automorphic.ConvolutionIdentity
import TauCeti.Topology.Algebra.Group.Subgroup.LocallyCompact
import TauCeti.Topology.Algebra.GroupAction.CommutingAction

/-!
# Growth of functions in `Lᵖ(Δ \ (G × D))`

Let `G` be a real reductive group with maximal compact subgroup `K`, let `D` be a unimodular locally
compact group, for instance a group of finite adelic points, and let `Δ` be a closed subgroup of
`G × D` and `χ` a unitary character of `Δ`. Let `f` be a smooth function of finite level on `G × D`
which transforms by `χ` under `Δ` and is finite under `K` and the centre of the enveloping algebra.
Suppose that for every compact set `S` the volume of `Δ ∩ g S g⁻¹` is bounded by a power of the
height of `g`. This file shows that if `|f|` is in `Lᵖ(Δ \ (G × D))` for some `1 ≤ p ≤ ∞`, then `f`
and all its derivatives are bounded by multiples of one power of the height.

By Harish-Chandra's theorem `f` is a convolution `f * α` with a test function `α` on `G`. So
`|f(g)|` is bounded by the `Lᵖ` norm of `f` over a translate `g S` of a fixed compact set
(`TauCeti.adelicSmoothFunctions.exists_isCompact_forall_eNorm_le_eLpNorm`). That norm is at most the
norm of `f` in `Lᵖ(Δ \ (G × D))` times a power of the height of `g`, by the bound for the volume of
`Δ ∩ g S S⁻¹ g⁻¹`
(`TauCeti.GroupHeight.exists_forall_eLpNorm_comp_mk_mul_le`).

The condition on the volume holds for `Δ = Γ A`, where a negative power of the height is summable
over `Γ` and `A` is central, if some continuous homomorphism trivial on `Γ` restricts to a proper
map on `A`. If moreover `χ` is trivial on `Γ`, then `f` is an automorphic form for `Γ`.

## Main results

* `TauCeti.adelicSmoothFunctions.exists_isCompact_forall_eNorm_le_eLpNorm`: the value of `f` at `g`
  is bounded by an `Lᵖ` norm over `g S`.
* `TauCeti.adelicSmoothFunctions.exists_mem_uniformGrowth_of_memLp`: functions in
  `Lᵖ(Δ \ (G × D))` have moderate growth, with all their derivatives.
* `TauCeti.adelicSmoothFunctions.isAutomorphicForm_of_memLp_of_eq_sup`: if `Δ = Γ A` as above and
  `χ` is trivial on `Γ`, they are automorphic forms for `Γ`.

## References

* Harish-Chandra, *Automorphic forms on semisimple Lie groups*, Lecture Notes in Math. 62 (1968),
  Chapter I.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§4.3 and 4.4.
-/

public section

noncomputable section

open Asymptotics MeasureTheory MulAction Set
open scoped ContDiff ENNReal Manifold NNReal TensorProduct Topology

namespace TauCeti.adelicSmoothFunctions

open TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [LocallyCompactSpace D]
  [SecondCountableTopology D]
  {f : adelicSmoothFunctions I G D} (C : Lie.ReductiveCartanDatum I G)
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace D] [BorelSpace D]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

omit [SecondCountableTopology D] in
/-- The case `p = 1` of `exists_isCompact_forall_eNorm_le_eLpNorm`. -/
private theorem exists_isCompact_forall_eNorm_le_setLIntegral (μ : Measure G) [μ.IsHaarMeasure]
    (μ' : Measure D) [SFinite μ'] [IsFiniteMeasureOnCompacts μ'] [μ'.IsOpenPosMeasure]
    (hfK : Representation.IsGFinite ((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp C.fixedSubgroup.subtype)) f)
    (hfZ : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f) :
    ∃ (S : Set (G × D)) (c : ℝ≥0), IsCompact S ∧ ∀ g,
      ‖f.val g‖ₑ ≤ c * ∫⁻ z in S, ‖f.val (g * z)‖ₑ ∂μ.prod μ' := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  have := C.sigmaCompactSpace
  have := C.secondCountableTopology
  -- `f = f * α` for a test function `α` on `G`, and `f` is right invariant under an open subgroup
  -- `J` of `D`, which contains a compact neighbourhood `U` of `1`.
  obtain ⟨α, -, hα⟩ := exists_lieTestFunction_forall_integral_mul_eq C μ hfK hfZ
  obtain ⟨J, hJ⟩ := mem_iff.1 f.property
  obtain ⟨U, hU, hUJ, hUc, hUm⟩ :
      ∃ U ∈ 𝓝 (1 : D), U ⊆ J ∧ IsCompact U ∧ MeasurableSet U := by
    obtain ⟨V, hV, hVc, hVcl⟩ := exists_mem_nhds_isCompact_isClosed (1 : D)
    exact ⟨V ∩ J, Filter.inter_mem hV (J.isOpen.mem_nhds J.one_mem), inter_subset_right,
      hVc.inter_right J.isClosed, (hVcl.inter J.isClosed).measurableSet⟩
  have hU0 : μ' U ≠ 0 := (Measure.measure_pos_of_mem_nhds μ' hU).ne'
  obtain ⟨B, hB⟩ := α.hasCompactSupport.exists_bound_of_continuous α.continuous
  refine ⟨tsupport α ×ˢ U, (ENNReal.ofReal B / μ' U).toNNReal,
    α.hasCompactSupport.isCompact.prod hUc, fun ⟨x, t⟩ ↦ ?_⟩
  have hcont : Continuous fun z ↦ f.val ((x, t) * z) :=
    (adelicSmoothFunctions.continuous f).comp (continuous_const_mul _)
  have hJf (y : G) {u : D} (hu : u ∈ U) : f.val (x * y, t * u) = f.val (x * y, t) :=
    mem_rightTranslationStabilizer.1 ((mem_level_iff.1 hJ).2 (x * y) (hUJ hu)) t
  -- For `u ∈ U` the formula `f = f * α` bounds `|f (x, t)|` by an integral of `|f (x y, t u)|`.
  have hslice (u : D) (hu : u ∈ U) : ‖f.val (x, t)‖ₑ ≤
      ENNReal.ofReal B * ∫⁻ y in tsupport α, ‖f.val ((x, t) * (y, u))‖ₑ ∂μ := by
    calc ‖f.val (x, t)‖ₑ ≤ ∫⁻ y, ‖α y * f.val (x * y, t)‖ₑ ∂μ := by
          rw [← hα x t]
          exact eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ y in tsupport α, ‖α y * f.val (x * y, t)‖ₑ ∂μ :=
          (setLIntegral_eq_of_support_subset fun y hy ↦
            subset_tsupport _ fun h ↦ hy (by simp [h])).symm
      _ ≤ ∫⁻ y in tsupport α, ENNReal.ofReal B * ‖f.val ((x, t) * (y, u))‖ₑ ∂μ := by
          refine lintegral_mono fun y ↦ ?_
          rw [eNorm_mul, Prod.mk_mul_mk, hJf y hu, ← ofReal_norm (α y)]
          gcongr
          exact hB y
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- Integrate over `u ∈ U`.
  have hU : ‖f.val (x, t)‖ₑ * μ' U ≤ ENNReal.ofReal B *
      ∫⁻ z in tsupport α ×ˢ U, ‖f.val ((x, t) * z)‖ₑ ∂μ.prod μ' := by
    calc ‖f.val (x, t)‖ₑ * μ' U = ∫⁻ _ in U, ‖f.val (x, t)‖ₑ ∂μ' := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ u in U, ENNReal.ofReal B *
            ∫⁻ y in tsupport α, ‖f.val ((x, t) * (y, u))‖ₑ ∂μ ∂μ' := setLIntegral_mono' hUm hslice
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← Measure.prod_restrict,
            lintegral_prod_symm _ hcont.eNorm.measurable.aemeasurable]
  rw [ENNReal.coe_toNNReal (ENNReal.div_ne_top ENNReal.ofReal_ne_top hU0),
    ← ENNReal.mul_div_right_comm]
  exact (ENNReal.le_div_iff_mul_le (.inl hU0) (.inl hUc.measure_lt_top.ne)).2 hU

omit [SecondCountableTopology D] in
/-- **A local mean value inequality.** Let `f` be finite under `K` and the centre of the enveloping
algebra, and `1 ≤ p`. There are a compact set `S` and a constant `c` such that the value of `f` at
any point `g` is at most `c` times the `Lᵖ` norm over `S` of `z ↦ f (g z)`. -/
theorem exists_isCompact_forall_eNorm_le_eLpNorm (μ : Measure G) [μ.IsHaarMeasure]
    (μ' : Measure D) [SFinite μ'] [IsFiniteMeasureOnCompacts μ'] [μ'.IsOpenPosMeasure]
    (hfK : Representation.IsGFinite ((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp C.fixedSubgroup.subtype)) f)
    (hfZ : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ (S : Set (G × D)) (c : ℝ≥0), IsCompact S ∧ ∀ g,
      ‖f.val g‖ₑ ≤ c * eLpNorm (fun z ↦ f.val (g * z)) p ((μ.prod μ').restrict S) := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  have := C.secondCountableTopology
  obtain ⟨S, c, hS, hc⟩ := exists_isCompact_forall_eNorm_le_setLIntegral C μ μ' hfK hfZ
  obtain ⟨c', hc'⟩ := exists_eLpNorm_restrict_le_mul_eLpNorm_restrict (μ := μ.prod μ') (E := ℂ)
    hS.measure_lt_top.ne Subset.rfl hp
  refine ⟨S, c * c', hS, fun g ↦ (hc g).trans ?_⟩
  have hcont : Continuous fun z ↦ f.val (g * z) :=
    (adelicSmoothFunctions.continuous f).comp (continuous_const_mul g)
  rw [ENNReal.coe_mul, mul_assoc, ← eLpNorm_one_eq_lintegral_eNorm hcont.aestronglyMeasurable]
  gcongr
  exact hc' _

variable [T2Space D] {H : GroupHeight (G × D)} {Δ : Subgroup (G × D)} [IsClosed (Δ : Set (G × D))]
  {χ : Δ →* Circle}

/-- **Functions in `Lᵖ(Δ \ (G × D))` have moderate growth, with all their derivatives.** Let `f` be
finite under `K` and the centre of the enveloping algebra and transform by a unitary character under
the closed subgroup `Δ`. Suppose that for every compact set `S` the volume of `Δ ∩ g S g⁻¹` is
bounded by a power of the height of `g`. If `|f|` is in `Lᵖ` for a nonzero right invariant measure
on `Δ \ (G × D)`, with `1 ≤ p ≤ ∞`, then `f` and all its derivatives are `O(H ^ N)` for one `N`. -/
theorem exists_mem_uniformGrowth_of_memLp (μ' : Measure D) [μ'.IsHaarMeasure]
    [μ'.IsMulRightInvariant] (ν : Measure Δ) [ν.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν]
    [ν.IsOpenPosMeasure]
    (hν : ∀ S : Set (G × D), IsCompact S → ∃ (A : ℝ) (N : ℕ), ∀ g : G × D,
      ν {δ : Δ | g⁻¹ * δ * g ∈ S} ≤ ENNReal.ofReal (A * H g ^ N))
    {ρ : Measure (orbitRel.Quotient Δ (G × D))} [NeZero ρ]
    [SMulInvariantMeasure (G × D)ᵐᵒᵖ (orbitRel.Quotient Δ (G × D)) ρ]
    (hf : f ∈ leftEquivariant I (Circle.toUnits.comp χ))
    (hfK : Representation.IsGFinite ((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp C.fixedSubgroup.subtype)) f)
    (hfZ : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hfp : MemLp (fun q : orbitRel.Quotient Δ (G × D) ↦ ‖f.val q.out‖) p ρ) :
    ∃ N : ℕ, f ∈ uniformGrowth I H N := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  have := Manifold.locallyCompact_of_finiteDimensional (M := G) I
  have := C.secondCountableTopology
  let μ : Measure G := Measure.haar
  have := C.isMulRightInvariant μ
  -- If `f` is unbounded, then `ρ` is finite on compact sets.
  rcases exists_or_forall_not fun B : ℝ ↦ ∀ q : orbitRel.Quotient Δ (G × D), ‖f.val q.out‖ ≤ B with
    ⟨B, hB⟩ | hub
  · refine ⟨0, mem_uniformGrowth_of_isBigO C hfK hfZ <| isBigO_top.2 ⟨B, fun g ↦ ?_⟩⟩
    simpa [norm_apply_out_mk hf] using hB (Quotient.mk _ g)
  have : IsLocallyFiniteMeasure ρ := hfp.isLocallyFiniteMeasure_of_smulInvariant (G × D)ᵐᵒᵖ
    (one_pos.trans_le hp).ne' (continuous_norm_apply_out hf).eNorm.lowerSemicontinuous fun B ↦ by
      obtain ⟨q, hq⟩ := not_forall.1 (hub B)
      exact ⟨q, by simpa [← NNReal.coe_lt_coe] using hq⟩
  obtain ⟨S, c, hS, hc⟩ := exists_isCompact_forall_eNorm_le_eLpNorm C μ μ' hfK hfZ hp
  obtain ⟨A, N, hA0, hA⟩ :=
    GroupHeight.exists_forall_eLpNorm_comp_mk_mul_le Δ (μ.prod μ') ν ρ hν p hS ℝ
  set u : orbitRel.Quotient Δ (G × D) → ℝ := fun q ↦ ‖f.val q.out‖
  refine ⟨N, mem_uniformGrowth_of_isBigO C hfK hfZ <| isBigO_top.2
    ⟨c * (A * (eLpNorm u p ρ).toReal), fun g ↦ ?_⟩⟩
  have hg := H.nonneg g
  have h : ‖f.val g‖ₑ ≤ c * (ENNReal.ofReal (A * H g ^ N) * eLpNorm u p ρ) := by
    refine (hc g).trans (mul_le_mul_right ((eLpNorm_norm _ ?_).symm.trans_le ?_) _)
    · exact ((adelicSmoothFunctions.continuous f).comp
        (continuous_const_mul g)).aestronglyMeasurable
    · simpa only [u, norm_apply_out_mk hf] using hA u g
  calc ‖f.val g‖ ≤ c * (A * H g ^ N * (eLpNorm u p ρ).toReal) := by
        simpa [ENNReal.toReal_ofReal (mul_nonneg hA0 (pow_nonneg hg N))] using
          ENNReal.toReal_mono (by finiteness [hfp.eLpNorm_ne_top]) h
    _ = c * (A * (eLpNorm u p ρ).toReal) * ‖H g ^ (N : ℝ)‖ := by
        rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity)]
        ring

omit [IsClosed (Δ : Set (G × D))] in
/-- **Functions in `Lᵖ` modulo `Γ A` are automorphic forms.** Let `Γ` be a subgroup over which a
negative power of the height is summable, and `A` a central subgroup. Suppose that some continuous
homomorphism trivial on `Γ` restricts to a proper map on `A`. Let `f` be left `Γ`-invariant with a
unitary character under `A`, that is, `f` transforms under `Δ = Γ A` by a unitary character trivial
on `Γ`, and let `f` be finite under `K` and the centre of the enveloping algebra. If `|f|` is in
`Lᵖ` for a nonzero right invariant measure on `Δ \ (G × D)`, with `1 ≤ p ≤ ∞`, then `f` is an
automorphic form for `Γ`. -/
theorem isAutomorphicForm_of_memLp_of_eq_sup (μ' : Measure D) [μ'.IsHaarMeasure]
    [μ'.IsMulRightInvariant]
    {Γ A : Subgroup (G × D)} (hΔ : Δ = Γ ⊔ A) (hA : A ≤ Subgroup.center (G × D))
    (hΓ : (H.comp Γ.subtype Γ.continuous_subtype).HasIntegrableInvPow (Measure.count : Measure Γ))
    {P : Type*} [MulOneClass P] [TopologicalSpace P] {π : G × D →* P} (hπ : Continuous π)
    (hΓπ : Γ ≤ π.ker) (hAπ : IsProperMap fun a : A ↦ π a)
    {ρ : Measure (orbitRel.Quotient Δ (G × D))} [NeZero ρ]
    [SMulInvariantMeasure (G × D)ᵐᵒᵖ (orbitRel.Quotient Δ (G × D)) ρ]
    (hχ : ∀ γ : Δ, γ.val ∈ Γ → χ γ = 1) (hf : f ∈ leftEquivariant I (Circle.toUnits.comp χ))
    (hfK : Representation.IsGFinite ((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp C.fixedSubgroup.subtype)) f)
    (hfZ : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hfp : MemLp (fun q : orbitRel.Quotient Δ (G × D) ↦ ‖f.val q.out‖) p ρ) :
    IsAutomorphicForm Γ C.fixedSubgroup H f := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  have := Manifold.locallyCompact_of_finiteDimensional (M := G) I
  have := C.secondCountableTopology
  have := hΓ.discreteTopology
  have := Subgroup.normal_of_le_center hA
  have hΔc : IsClosed (Δ : Set (G × D)) :=
    hΔ ▸ Subgroup.isClosed_sup_of_isProperMap inferInstance hπ hΓπ hAπ
  have : LocallyCompactSpace Δ := hΔc.locallyCompactSpace
  obtain ⟨N, hN⟩ := exists_mem_uniformGrowth_of_memLp (H := H) C μ' (Measure.haar : Measure Δ).inv
    (fun S hS ↦ GroupHeight.exists_forall_measure_conj_mem_le_of_eq_sup hΔ hA hπ hΓπ hAπ hΓ hS)
    hf hfK hfZ hp hfp
  have hleft := (mem_leftEquivariant_iff_of_eq_sup hΔ hA fun γ hγ ↦ by
    rw [MonoidHom.comp_apply, hχ γ hγ, map_one]).1 hf
  exact (isAutomorphicForm_iff_mem_smoothAutomorphicForms_and_isGFinite C).2
    ⟨mem_smoothAutomorphicForms.2 ⟨(mem_uniformModerateGrowth H.one_le).2 ⟨hleft.1, N, hN⟩, hfZ⟩,
      hfK⟩

end TauCeti.adelicSmoothFunctions
