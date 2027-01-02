/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.OrbitalIntegral
public import TauCeti.MeasureTheory.Group.OrbitCutoff.OrbitSum
public import Mathlib.GroupTheory.GroupAction.ConjAct
import TauCeti.GroupTheory.Subgroup.Centralizer
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Group.OrbitCutoff.Stages
import TauCeti.MeasureTheory.Integral.Bochner.Fiberwise
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup

/-!
# Unfolding over a conjugacy class of a discrete subgroup

Let `Γ` be a discrete subgroup of a second countable locally compact Hausdorff group `G`, let
`γ ∈ Γ`, and let `G_γ` be the centralizer of `γ` in `G`. The sum of `f (x⁻¹ δ x)` over the
conjugates `δ` of `γ` in `Γ` is a left `Γ`-invariant function of `x`, and its integral over `Γ \ G`
unfolds to the integral of `f (x⁻¹ γ x)` over `(Γ ∩ G_γ) \ G`.

Let `H ⊂ G_γ` be a closed unimodular subgroup such that `Γ ∩ H` has finite index `c` in `Γ ∩ G_γ`.
The cover `(Γ ∩ H) \ G → (Γ ∩ G_γ) \ G` has degree `c`, and integration in stages along
`Γ ∩ H ⊂ H ⊂ G` gives

`∫_{Γ\G} ∑_δ f (x⁻¹ δ x) dx = c⁻¹ vol ((Γ ∩ H) \ H) ∫_{H\G} f (x⁻¹ γ x) dx`.

The last integral is the integral of `f` against the orbital measure
`MeasureTheory.Measure.orbitalMeasure`. If `Γ` is cocompact, then `(Γ ∩ H) \ H` is compact
(`Subgroup.compactSpace_quotient_subgroupOf_of_le_centralizer`), so its volume is finite and `H` is
automatically unimodular. One may take `H = G_γ`, with `c = 1`; in the trace formula for a
reductive group, `H` is the group of adelic points of the identity component of the centralizer.

A sum over all elements of a set of conjugacy classes is grouped into such sums over one class by
`MeasureTheory.hasSum_integral_tsum_conjugatesOf`.

## Main results

* `MeasureTheory.hasSum_integral_tsum_conjugatesOf`: an absolutely convergent integral of a sum over
  the elements of a set of conjugacy classes is the sum over the classes of the integrals of the
  sums over one class.
* `MonoidHom.integral_tsum_conjugatesOf_eq_integral_map_centralizer`: unfolding of the sum over a
  conjugacy class of a group embedded in `G` with discrete image.
* `Subgroup.integral_tsum_conjugatesOf_eq_integral_inf_centralizer`: the case of a discrete subgroup
  `Γ` and the conjugacy class of `γ ∈ Γ`.
* `Subgroup.integral_conj_inf_eq_covolume_smul_integral_orbitalMeasure`: integration in stages
  along `Γ ∩ H ⊂ H ⊂ G`.
* `Subgroup.integral_tsum_conjugatesOf_eq_smul_integral_orbitalMeasure`: the displayed formula.

## References

* J. Arthur, *An introduction to the trace formula*, in: Harmonic analysis, the trace formula, and
  Shimura varieties, Clay Math. Proc. 4 (2005), §1.

The unfolding step `MonoidHom.integral_tsum_conjugatesOf_eq_integral_map_centralizer` is adapted
from `New.Space.orbitalIntegral_unfold` in
`src/Lib/Adelic/TraceFormula/OrbitalUnfolding.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean). The grouping by conjugacy class,
`MeasureTheory.hasSum_integral_tsum_conjugatesOf`, is adapted from `New.Space.hasSum_classIntegral`
in the same file.
-/

public section

open MeasureTheory Measure MulAction Set

open scoped ENNReal

/-- **Grouping by conjugacy class.** Let `C` be a set of conjugacy classes of a countable monoid
`Λ`, with a representative `γ c` of each class `c ∈ C`, and let `F δ`, for `δ` in one of these
classes, be a.e. strongly measurable functions on a measure space. If the sum of `‖F δ x‖` over the
elements `δ` of the classes in `C` has finite integral, then the integral of the sum of `F δ x` over
these `δ` is the unconditionally convergent sum over `c ∈ C` of the integrals of the sums of `F δ x`
over the conjugates `δ` of `γ c`. -/
theorem MeasureTheory.hasSum_integral_tsum_conjugatesOf {Λ X E : Type*} [Monoid Λ] [Countable Λ]
    [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Λ → X → E}
    {C : Set (ConjClasses Λ)} {γ : C → Λ} (hγ : ∀ c, ConjClasses.mk (γ c) = c)
    (hF : ∀ δ, ConjClasses.mk δ ∈ C → AEStronglyMeasurable (F δ) μ)
    (h_fin : ∫⁻ x, ∑' δ : ConjClasses.mk ⁻¹' C, ‖F δ x‖ₑ ∂μ ≠ ∞) :
    HasSum (fun c ↦ ∫ x, ∑' δ : conjugatesOf (γ c), F δ x ∂μ)
      (∫ x, ∑' δ : ConjClasses.mk ⁻¹' C, F δ x ∂μ) := by
  refine (hasSum_integral_tsum_fiberwise_of_lintegral_tsum_enorm_ne_top
    (C.restrictPreimage ConjClasses.mk) (fun δ ↦ hF δ δ.property) h_fin).congr_fun fun c ↦ ?_
  -- the conjugates of `γ c` are the elements of the class `c`
  have h_class : conjugatesOf (γ c) =
      Subtype.val '' (C.restrictPreimage ConjClasses.mk ⁻¹' {c}) := by
    ext δ
    rw [conjugatesOf, mem_ofPred_eq, ← ConjClasses.mk_eq_mk_iff_isConj, hγ, eq_comm]
    simp +contextual [Subtype.ext_iff]
  exact integral_congr_ae <| .of_forall fun x ↦ (tsum_congr_set_coe (F · x) h_class).trans <|
    tsum_image (F · x) Subtype.val_injective.injOn

/-- **Unfolding over a conjugacy class of an embedded group.** Let `φ : Λ → G` be an injective
homomorphism with discrete image, and let `γ ∈ Λ` have centralizer `Λ_γ` in `Λ`. If the sum of
`‖f (x⁻¹ φ(δ) x)‖` over the conjugates `δ` of `γ` has finite integral over `φ(Λ) \ G`, then
`f (x⁻¹ φ(γ) x)` is integrable over `φ(Λ_γ) \ G`, the sum of `f (x⁻¹ φ(δ) x)` over the conjugates is
integrable over `φ(Λ) \ G`, and the two integrals are equal. -/
theorem MonoidHom.integral_tsum_conjugatesOf_eq_integral_map_centralizer {G Λ E : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] [Group Λ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (φ : Λ →* G) (hφ : Function.Injective φ) [DiscreteTopology φ.range]
    (μ : Measure G) [μ.IsHaarMeasure] {f : G → E} (hf : Measurable f) (γ : Λ)
    (h_fin : ∫⁻ x, ∑' δ : conjugatesOf γ, ‖f (x⁻¹ * φ δ * x)‖ₑ ∂φ.range.cutoffMeasure μ < ∞) :
    Integrable (fun x ↦ f (x⁻¹ * φ γ * x))
        (((Subgroup.centralizer {γ}).map φ).cutoffMeasure μ) ∧
      Integrable (fun x ↦ ∑' δ : conjugatesOf γ, f (x⁻¹ * φ δ * x)) (φ.range.cutoffMeasure μ) ∧
      ∫ x, ∑' δ : conjugatesOf γ, f (x⁻¹ * φ δ * x) ∂φ.range.cutoffMeasure μ =
        ∫ x, f (x⁻¹ * φ γ * x) ∂((Subgroup.centralizer {γ}).map φ).cutoffMeasure μ := by
  let i : ConjAct Λ →* G := φ.comp ConjAct.ofConjAct.toMonoidHom
  have hi_apply (ν : ConjAct Λ) : i ν = φ (ConjAct.ofConjAct ν) := by simp [i]
  have hi : Function.Injective i := hφ.comp ConjAct.ofConjAct.injective
  have h_range : i.range = φ.range :=
    MonoidHom.range_comp_of_surjective _ _ ConjAct.ofConjAct.surjective
  have : DiscreteTopology i.range := by rwa [h_range]
  -- the orbit of `γ` under conjugation is its conjugacy class, and its stabilizer the centralizer;
  -- `conjugatesOf γ` is by definition the set of `δ` with `IsConj γ δ`
  have h_orbit : orbit (ConjAct Λ) γ = conjugatesOf γ :=
    Set.ext fun _ ↦ ConjAct.mem_orbit_conjAct.trans isConj_comm
  have h_stab : (stabilizer (ConjAct Λ) γ).map i = (Subgroup.centralizer {γ}).map φ := by
    ext x
    simp only [Subgroup.mem_map, mem_stabilizer_iff, hi_apply, ConjAct.smul_def,
      Subgroup.mem_centralizer_singleton_iff, mul_inv_eq_iff_eq_mul]
    exact (ConjAct.ofConjAct.surjective.exists (p := fun a ↦ a * γ = γ * a ∧ φ a = x)).symm
  have h := i.integral_tsum_orbit_eq_integral_map_stabilizer hi (μ := μ) (y := γ)
    (k := fun δ x ↦ f (x⁻¹ * φ δ * x)) (by fun_prop) fun ν x ↦ by
      simp [hi_apply, ConjAct.smul_def, mul_assoc]
  rw [h_orbit, h_stab, h_range] at h
  obtain ⟨-, h_sum, h_int, h_eq⟩ := h (.inl h_fin)
  exact ⟨h_int, h_sum, h_eq⟩

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G) [μ.IsHaarMeasure]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {f : G → E}

/-- **Unfolding over a conjugacy class.** Let `γ ∈ Γ` have centralizer `G_γ` in `G`. If the sum of
`‖f (x⁻¹ δ x)‖` over the conjugates `δ` of `γ` in `Γ` has finite integral over `Γ \ G`, then
`f (x⁻¹ γ x)` is integrable over `(Γ ∩ G_γ) \ G`, and its integral is that of the sum of
`f (x⁻¹ δ x)` over `Γ \ G`. -/
theorem integral_tsum_conjugatesOf_eq_integral_inf_centralizer (hf : Measurable f) (γ : Γ)
    (h_fin : ∫⁻ x, ∑' δ : conjugatesOf γ, ‖f (x⁻¹ * δ * x)‖ₑ ∂Γ.cutoffMeasure μ < ∞) :
    Integrable (fun x ↦ f (x⁻¹ * γ * x)) ((Γ ⊓ centralizer {(γ : G)}).cutoffMeasure μ) ∧
      ∫ x, ∑' δ : conjugatesOf γ, f (x⁻¹ * δ * x) ∂Γ.cutoffMeasure μ =
        ∫ x, f (x⁻¹ * γ * x) ∂(Γ ⊓ centralizer {(γ : G)}).cutoffMeasure μ := by
  have h_cent : (centralizer {γ}).map Γ.subtype = Γ ⊓ centralizer {(γ : G)} := by
    rw [← comap_centralizer_image_of_injective Γ.subtype_injective, image_singleton, subtype_apply]
    exact (subgroupOf_map_subtype _ Γ).trans (inf_comm _ _)
  have : DiscreteTopology Γ.subtype.range := by rwa [range_subtype]
  have h := Γ.subtype.integral_tsum_conjugatesOf_eq_integral_map_centralizer Γ.subtype_injective μ
    hf γ
  simp only [h_cent, range_subtype, subtype_apply] at h
  exact ⟨(h h_fin).1, (h h_fin).2.2⟩

/-- **Integration in stages for a centralizer.** Let `H` be a closed subgroup of the centralizer of
`γ ∈ G`, with a Haar measure that is also right invariant. The integral of `f (x⁻¹ γ x)` over `(Γ ∩
H) \ G` is the volume of `(Γ ∩ H) \ H` times the integral of `f` against the orbital measure of `γ`
for `H`. If the volume is infinite or `f (x⁻¹ γ x)` is not integrable, both sides are zero. -/
theorem integral_conj_inf_eq_covolume_smul_integral_orbitalMeasure (hf : Measurable f)
    {γ : G} {H : Subgroup G} (hH : IsClosed (H : Set G)) (hHγ : H ≤ centralizer {γ})
    (η : Measure H) [η.IsHaarMeasure] [η.IsMulRightInvariant] :
    ∫ x, f (x⁻¹ * γ * x) ∂(Γ ⊓ H).cutoffMeasure μ =
      (covolume (Γ.subgroupOf H) H η).toReal • ∫ z, f z ∂μ.orbitalMeasure η hHγ := by
  have : IsClosed (H : Set G) := hH
  have : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have := (Γ.subgroupOf H).countable_of_discreteTopology
  have := (Γ.subgroupOf H).hasFundamentalDomain_mul_left η
  have h_map : (Γ.subgroupOf H).map H.subtype = Γ ⊓ H := subgroupOf_map_subtype Γ H
  have h_conj (a : H) (x : G) : (a * x : G)⁻¹ * γ * (a * x) = x⁻¹ * γ * x := by
    simpa only [Subgroup.smul_def, smul_eq_mul] using conj_smul_eq_of_le_centralizer hHγ a x
  have hF : Measurable fun x : G ↦ f (x⁻¹ * γ * x) := by fun_prop
  rw [integral_orbitalMeasure _ _ _ hf.aestronglyMeasurable, ← cutoffMeasure_univ_eq_covolume]
  by_cases h_int : Integrable (fun x ↦ f (x⁻¹ * γ * x)) ((Γ ⊓ H).cutoffMeasure μ)
  · have h := ((Γ.subgroupOf H).integral_cutoffMeasure_eq_integral_cosetMeasure μ η
      (i := H.subtype) hH.isClosedEmbedding_subtypeVal hF (fun a ha x ↦ ?_) (h_map ▸ h_int)).2
    · rw [h_map] at h
      simpa only [subtype_apply, h_conj, integral_const, integral_smul, cosetMeasure_subtype,
        measureReal_def] using h
    · rw [h_map] at ha
      exact congrArg f (h_conj ⟨a, ha.2⟩ x)
  -- without integrability, the volume is infinite or the orbital integral diverges
  have h := (Γ.subgroupOf H).lintegral_cutoffMeasure_eq_lintegral_cosetMeasure μ η
    (i := H.subtype) hH.isClosedEmbedding_subtypeVal hF.eNorm fun a x ↦
      congrArg (‖f ·‖ₑ) (h_conj a x)
  rw [h_map] at h
  simp only [subtype_apply, h_conj, lintegral_const, cosetMeasure_subtype] at h
  rw [lintegral_mul_const _ hF.eNorm] at h
  rw [integral_undef h_int]
  by_cases h_vol : (Γ.subgroupOf H).cutoffMeasure η univ = ∞
  · rw [h_vol, ENNReal.toReal_top, zero_smul]
  · rw [integral_undef fun h_orb ↦ h_int ⟨hF.aestronglyMeasurable, ?_⟩, smul_zero]
    rw [hasFiniteIntegral_def, h]
    exact ENNReal.mul_lt_top h_orb.hasFiniteIntegral (lt_top_iff_ne_top.2 h_vol)

/-- **The contribution of a conjugacy class.** Let `γ ∈ Γ`, and let `H` be a closed subgroup of the
centralizer `G_γ` of `γ` such that `Γ ∩ H` has finite index in `Γ ∩ G_γ`, with a Haar measure that
is also right invariant. If the sum of `‖f (x⁻¹ δ x)‖` over the conjugates `δ` of `γ` in `Γ` has
finite integral over `Γ \ G`, then the integral over `Γ \ G` of the sum of `f (x⁻¹ δ x)` is
`[Γ ∩ G_γ : Γ ∩ H]⁻¹ vol ((Γ ∩ H) \ H)` times the integral of `f` against the orbital measure of
`γ` for `H`. If the volume is infinite, both sides are zero. -/
theorem integral_tsum_conjugatesOf_eq_smul_integral_orbitalMeasure (hf : Measurable f) (γ : Γ)
    (h_fin : ∫⁻ x, ∑' δ : conjugatesOf γ, ‖f (x⁻¹ * δ * x)‖ₑ ∂Γ.cutoffMeasure μ < ∞)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) (hHγ : H ≤ centralizer {(γ : G)})
    [H.IsFiniteRelIndex (Γ ⊓ centralizer {(γ : G)})] (η : Measure H) [η.IsHaarMeasure]
    [η.IsMulRightInvariant] :
    ∫ x, ∑' δ : conjugatesOf γ, f (x⁻¹ * δ * x) ∂Γ.cutoffMeasure μ =
      (H.relIndex (Γ ⊓ centralizer {(γ : G)}) : ℝ)⁻¹ •
        (covolume (Γ.subgroupOf H) H η).toReal • ∫ z, f z ∂μ.orbitalMeasure η hHγ := by
  have h_eq := (Γ.integral_tsum_conjugatesOf_eq_integral_inf_centralizer μ hf γ h_fin).2
  have h_le : Γ ⊓ H ≤ Γ ⊓ centralizer {(γ : G)} := inf_le_inf_left Γ hHγ
  have h_inf : H ⊓ (Γ ⊓ centralizer {(γ : G)}) = Γ ⊓ H := by
    rw [inf_left_comm, inf_eq_left.2 hHγ]
  have h_index : (Γ ⊓ H).relIndex (Γ ⊓ centralizer {(γ : G)}) =
      H.relIndex (Γ ⊓ centralizer {(γ : G)}) := by
    rw [← h_inf, inf_relIndex_right]
  have : (Γ ⊓ H).IsFiniteRelIndex (Γ ⊓ centralizer {(γ : G)}) :=
    ⟨h_index ▸ IsFiniteRelIndex.relIndex_ne_zero⟩
  have : DiscreteTopology ↥(Γ ⊓ centralizer {(γ : G)}) :=
    .of_subset (s := (Γ : Set G)) inferInstance inf_le_left
  have hF : Measurable fun x : G ↦ f (x⁻¹ * γ * x) := by fun_prop
  have hF_inv : ∀ a ∈ Γ ⊓ centralizer {(γ : G)}, ∀ x,
      f ((a * x)⁻¹ * γ * (a * x)) = f (x⁻¹ * γ * x) := fun a ha x ↦
    congrArg f (conj_smul_eq_of_le_centralizer le_rfl ⟨a, ha.2⟩ x)
  rw [h_eq, ← Γ.integral_conj_inf_eq_covolume_smul_integral_orbitalMeasure μ hf hH hHγ η,
    integral_cutoffMeasure_eq_relIndex_smul h_le hF hF_inv, h_index, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 IsFiniteRelIndex.relIndex_ne_zero)]

end Subgroup
