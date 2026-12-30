/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.BorelSpace.OrbitQuotient
public import TauCeti.MeasureTheory.Group.Action
public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Basic
public import TauCeti.RepresentationTheory.Continuous.LpKoopman.RightTranslation
import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.LocallyIntegrable
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# The cuspidal subspace of `Lᵖ(Γ \ 𝒢)`

Let `𝒢` be a second countable locally compact Hausdorff group, `Γ` a closed subgroup, and `ν` a
nonzero right invariant measure on `Γ \ 𝒢`, finite on compact sets. Let `N` be a family of
subgroups of `𝒢` with `Γ ∩ N i` discrete and cocompact in `N i`. A class `u` in `Lᵖ(Γ \ 𝒢, ν)` is
*cuspidal* for the family `N` if its constant terms

`u_{N i}(g) = ∫ u (n g) dn`, over `(Γ ∩ N i) \ N i`,

vanish for every `i` and almost every `g` in `𝒢`. For the group of adelic points of a reductive
group over a number field, its rational points `Γ`, and the unipotent radicals of its proper
rational parabolic subgroups, this is the usual cuspidality of square-integrable functions on the
automorphic quotient.

An individual function in `Lᵖ` need not be integrable along any given coset `N i g`. The constant
term of a class is therefore defined almost everywhere only: the pullback of the class to `𝒢` is
locally integrable, and constant terms of locally integrable functions are bounded in `L¹` over
compact sets. The same bound shows that the cuspidal classes form a *closed* subspace. It is stable
under right translation, so `𝒢` acts on it.

Some hypothesis such as `ν ≠ 0` is needed: for `ν = 0` a class does not determine its pullback to
`𝒢` almost everywhere.

## Main definitions

* `Subgroup.cuspidalLp V p ν N 𝕜`: the cuspidal subspace of `Lᵖ(Γ \ 𝒢, ν; V)`.
* `Subgroup.cuspidalLpRightTranslation V p ν N 𝕜`: the representation of `𝒢` on it by right
  translation.

## Main results

* `Subgroup.mem_cuspidalLp_iff_of_continuous`: a class represented by a continuous function on `𝒢`
  is cuspidal exactly when the constant terms of that function vanish identically.
* `Subgroup.isClosed_cuspidalLp`: the cuspidal subspace is closed.
* `Subgroup.lpRightTranslation_mem_cuspidalLp`: it is stable under right translation.
* `Subgroup.cuspidalLp_le_of_conj`: it depends only on the `Γ`-conjugacy classes of the subgroups
  in the family.
* `Subgroup.isUnitary_cuspidalLpRightTranslation`,
  `Subgroup.continuous_cuspidalLpRightTranslation_apply`: right translation on the cuspidal
  subspace is unitary for `p = 2`, and strongly continuous for `p < ∞`.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*, Proc. Sympos. Pure
  Math. 33, Part 1 (1979), 189–202, §4.4.
* R. Godement, *The spectral decomposition of cusp-forms*, Proc. Sympos. Pure Math. 9 (1966),
  225–234.
-/

public section

noncomputable section

open MeasureTheory Measure MulAction Set TauCeti
open scoped ENNReal NNReal

namespace Subgroup

variable {𝒢 : Type*} [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [LocallyCompactSpace 𝒢]
  [SecondCountableTopology 𝒢] [T2Space 𝒢] [MeasurableSpace 𝒢] [BorelSpace 𝒢]
  (Γ : Subgroup 𝒢) [IsClosed (Γ : Set 𝒢)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ν : Measure (orbitRel.Quotient Γ 𝒢)} [IsFiniteMeasureOnCompacts ν]
  [NeZero ν] [SMulInvariantMeasure 𝒢ᵐᵒᵖ (orbitRel.Quotient Γ 𝒢) ν]

section Pullback

omit [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [LocallyCompactSpace 𝒢]
  [SecondCountableTopology 𝒢] [T2Space 𝒢] [MeasurableSpace 𝒢] [BorelSpace 𝒢]
  [IsClosed (Γ : Set 𝒢)] in
/-- The pullback to `𝒢` of a function on `Γ \ 𝒢` satisfies the invariance hypothesis of the lemmas
on constant terms along `N`. -/
private theorem comp_mk_mul_of_mem_inf (N : Subgroup 𝒢) {W : Type*}
    (u : orbitRel.Quotient Γ 𝒢 → W) :
    ∀ γ ∈ Γ ⊓ N, ∀ g, u (Quotient.mk (orbitRel Γ 𝒢) (γ * g)) = u (Quotient.mk (orbitRel Γ 𝒢) g) :=
  fun γ hγ _ ↦ by
    simpa only [smul_def, smul_eq_mul] using
      congrArg u (orbitRel.Quotient.quotient_smul_eq (g := (⟨γ, hγ.1⟩ : Γ)))

/-- The integral of the norm of the constant term of a class in `Lᵖ(Γ \ 𝒢)` over a compact subset of
`𝒢` is bounded by a multiple of the `Lᵖ` norm. -/
private theorem exists_setLIntegral_constantTerm_comp_mk_le (μ : Measure 𝒢) [μ.IsHaarMeasure]
    (N : Subgroup 𝒢) [LocallyCompactSpace N] [DiscreteTopology (Γ.subgroupOf N)]
    [CompactSpace (N ⧸ Γ.subgroupOf N)] {K : Set 𝒢} (hK : IsCompact K) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ u : Lp V p ν,
      ∫⁻ g in K, ‖Γ.constantTerm N (fun g ↦ u (Quotient.mk (orbitRel Γ 𝒢) g)) g‖ₑ ∂μ ≤
        c * ‖u‖ₑ := by
  obtain ⟨K', hK', h⟩ :=
    Γ.exists_isCompact_setLIntegral_eNorm_constantTerm_le (V := V) N μ hK
  obtain ⟨c, hc⟩ := Γ.exists_setLIntegral_comp_mk_le μ ν hK'
  have hν : ν (Quotient.mk (orbitRel Γ 𝒢) '' K') < ∞ :=
    (hK'.image isOpenQuotientMap_quotientMk.continuous).measure_lt_top
  have hp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    obtain rfl | h := eq_or_ne p ∞
    · simp
    · have : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono h (Fact.out : 1 ≤ p)
      simpa using inv_le_one_of_one_le₀ this
  refine ⟨c * ν (Quotient.mk (orbitRel Γ 𝒢) '' K') ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal),
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg hp hν.ne), fun u ↦ ?_⟩
  calc ∫⁻ g in K, ‖Γ.constantTerm N (fun g ↦ u (Quotient.mk (orbitRel Γ 𝒢) g)) g‖ₑ ∂μ
      ≤ ∫⁻ g in K', ‖u (Quotient.mk (orbitRel Γ 𝒢) g)‖ₑ ∂μ :=
        h (Γ.stronglyMeasurable_coeFn_Lp_comp_mk u) (Γ.comp_mk_mul_of_mem_inf N u)
    _ ≤ c * eLpNorm u 1 (ν.restrict (Quotient.mk (orbitRel Γ 𝒢) '' K')) := by
        rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u).restrict]
        exact hc (Lp.stronglyMeasurable u).eNorm
    _ ≤ c * (eLpNorm u p ν * ν (Quotient.mk (orbitRel Γ 𝒢) '' K') ^
          (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)) := by
        gcongr
        refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (Fact.out : 1 ≤ p) one_pos).trans ?_
        rw [Measure.restrict_apply_univ]
        gcongr
        exact Measure.restrict_le_self
    _ = _ := by rw [← Lp.eNorm_def, mul_comm ‖u‖ₑ, mul_assoc]

omit [Fact (1 ≤ p)] in
/-- If a class `u` in `Lᵖ(Γ \ 𝒢)` is represented by `F`, then the constant term of the pullback of
`u` to `𝒢` is almost everywhere that of the pullback of `F`. -/
private theorem constantTerm_comp_mk_congr_ae (μ : Measure 𝒢) [μ.IsHaarMeasure] (N : Subgroup 𝒢)
    [LocallyCompactSpace N] [DiscreteTopology (Γ.subgroupOf N)] [CompactSpace (N ⧸ Γ.subgroupOf N)]
    {u : Lp V p ν} {F : orbitRel.Quotient Γ 𝒢 → V} (hF : StronglyMeasurable F) (h : u =ᵐ[ν] F) :
    Γ.constantTerm N (fun g ↦ u (Quotient.mk (orbitRel Γ 𝒢) g)) =ᵐ[μ]
      Γ.constantTerm N fun g ↦ F (Quotient.mk (orbitRel Γ 𝒢) g) :=
  Γ.constantTerm_congr_ae N (Γ.stronglyMeasurable_coeFn_Lp_comp_mk u)
    (Γ.comp_mk_mul_of_mem_inf N _) (hF.comp_measurable measurable_quotient_mk'')
    (Γ.comp_mk_mul_of_mem_inf N _)
    ((Γ.quasiMeasurePreserving_quotient_mk_of_isHaarMeasure μ ν).ae_eq_comp h)

/-- The constant term of a sum of classes in `Lᵖ(Γ \ 𝒢)` is almost everywhere the sum of the
constant terms. -/
private theorem constantTerm_comp_mk_add_ae (μ : Measure 𝒢) [μ.IsHaarMeasure] (N : Subgroup 𝒢)
    [LocallyCompactSpace N] [DiscreteTopology (Γ.subgroupOf N)] [CompactSpace (N ⧸ Γ.subgroupOf N)]
    (u w : Lp V p ν) :
    Γ.constantTerm N (fun g ↦ (u + w : Lp V p ν) (Quotient.mk (orbitRel Γ 𝒢) g)) =ᵐ[μ]
      Γ.constantTerm N (fun g ↦ u (Quotient.mk (orbitRel Γ 𝒢) g)) +
        Γ.constantTerm N (fun g ↦ w (Quotient.mk (orbitRel Γ 𝒢) g)) :=
  (Γ.constantTerm_comp_mk_congr_ae μ N
    ((Lp.stronglyMeasurable u).add (Lp.stronglyMeasurable w)) (Lp.coeFn_add u w)).trans
  (Γ.constantTerm_add_ae N (Γ.stronglyMeasurable_coeFn_Lp_comp_mk u)
    (Γ.comp_mk_mul_of_mem_inf N _)
    (Γ.locallyIntegrable_coeFn_Lp_comp_mk μ u) (Γ.stronglyMeasurable_coeFn_Lp_comp_mk w)
    (Γ.comp_mk_mul_of_mem_inf N _) (Γ.locallyIntegrable_coeFn_Lp_comp_mk μ w))

end Pullback

variable {ι : Type*} (N : ι → Subgroup 𝒢) [∀ i, LocallyCompactSpace (N i)]
  [∀ i, DiscreteTopology (Γ.subgroupOf (N i))] [∀ i, CompactSpace (N i ⧸ Γ.subgroupOf (N i))]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V]

variable (𝕜 V p ν) in
/-- The **cuspidal subspace** of `Lᵖ(Γ \ 𝒢)` for a family `N` of subgroups: the classes `u` for
which `∫ u (n * g) dn`, over `(Γ ∩ N i) \ N i`, vanishes for every `i` and almost every `g` in
`𝒢`. -/
def cuspidalLp : Submodule 𝕜 (Lp V p ν) where
  carrier := {u | ∀ i, Γ.constantTerm (N i) (fun g ↦ u (Quotient.mk (orbitRel Γ 𝒢) g)) =ᵐ[haar] 0}
  zero_mem' i := by
    have h := Γ.constantTerm_comp_mk_congr_ae haar (N i) stronglyMeasurable_zero
      (Lp.coeFn_zero V p ν)
    simpa only [Pi.zero_apply, ← Pi.zero_def, constantTerm_zero] using h
  add_mem' {u w} hu hw i :=
    (Γ.constantTerm_comp_mk_add_ae haar (N i) u w).trans (by simpa using (hu i).add (hw i))
  smul_mem' c u hu i := by
    have : SMulCommClass ℝ 𝕜 V := (ContinuousConstSMul.smulCommClass_real 𝕜 V).symm
    refine (Γ.constantTerm_comp_mk_congr_ae haar (N i) ((Lp.stronglyMeasurable u).const_smul c)
      (Lp.coeFn_smul c u)).trans ?_
    simp only [Pi.smul_apply, ← Pi.smul_def, constantTerm_smul]
    simpa using (hu i).const_smul c

variable {N}

/-- Cuspidality can be tested with any Haar measure on `𝒢`. -/
theorem mem_cuspidalLp_iff (μ : Measure 𝒢) [μ.IsHaarMeasure] {u : Lp V p ν} :
    u ∈ Γ.cuspidalLp V p ν N 𝕜 ↔
      ∀ i, Γ.constantTerm (N i) (fun g ↦ u (Quotient.mk (orbitRel Γ 𝒢) g)) =ᵐ[μ] 0 :=
  forall_congr' fun _ ↦ ⟨fun h ↦ (absolutelyContinuous_isHaarMeasure μ haar).ae_eq h,
    fun h ↦ (absolutelyContinuous_isHaarMeasure haar μ).ae_eq h⟩

/-- Cuspidality of `u` can be tested on any strongly measurable left `Γ`-invariant function on `𝒢`
that represents `u`. -/
theorem mem_cuspidalLp_iff_of_ae_eq (μ : Measure 𝒢) [μ.IsHaarMeasure] {u : Lp V p ν} {f : 𝒢 → V}
    (hf : StronglyMeasurable f) (hinv : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x)
    (h : (fun g ↦ u (Quotient.mk (orbitRel Γ 𝒢) g)) =ᵐ[μ] f) :
    u ∈ Γ.cuspidalLp V p ν N 𝕜 ↔ ∀ i, Γ.constantTerm (N i) f =ᵐ[μ] 0 := by
  rw [Γ.mem_cuspidalLp_iff μ]
  exact forall_congr' fun i ↦ (Γ.constantTerm_congr_ae (N i)
    (Γ.stronglyMeasurable_coeFn_Lp_comp_mk u) (Γ.comp_mk_mul_of_mem_inf (N i) u) hf
    (fun γ hγ ↦ hinv γ hγ.1) h).congr_left

/-- If `u` is represented by a continuous left `Γ`-invariant function `f` on `𝒢`, then `u` is
cuspidal exactly when all constant terms of `f` vanish identically. -/
theorem mem_cuspidalLp_iff_of_continuous (μ : Measure 𝒢) [μ.IsHaarMeasure] {u : Lp V p ν}
    {f : 𝒢 → V} (hf : Continuous f) (hinv : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x)
    (h : (fun g ↦ u (Quotient.mk (orbitRel Γ 𝒢) g)) =ᵐ[μ] f) :
    u ∈ Γ.cuspidalLp V p ν N 𝕜 ↔ ∀ i, Γ.constantTerm (N i) f = 0 := by
  rw [Γ.mem_cuspidalLp_iff_of_ae_eq μ hf.stronglyMeasurable hinv h]
  refine forall_congr' fun i ↦ ?_
  have : SecondCountableTopology (N i) := TopologicalSpace.Subtype.secondCountableTopology _
  exact (Γ.continuous_constantTerm (N i) hf fun γ hγ ↦ hinv γ hγ.1).ae_eq_iff_eq μ
    continuous_zero

variable (N) in
/-- The cuspidal subspace is closed in `Lᵖ(Γ \ 𝒢)`. -/
theorem isClosed_cuspidalLp : IsClosed (Γ.cuspidalLp V p ν N 𝕜 : Set (Lp V p ν)) := by
  refine isClosed_of_closure_subset fun u hu ↦ (Γ.mem_cuspidalLp_iff (𝕜 := 𝕜) haar).2 fun i ↦ ?_
  have hum := Γ.stronglyMeasurable_constantTerm (N i) (Γ.stronglyMeasurable_coeFn_Lp_comp_mk u)
    (Γ.comp_mk_mul_of_mem_inf (N i) u)
  -- It suffices that the constant term of `u` has integral zero over every compact set.
  rw [Filter.EventuallyEq, ← Measure.restrict_univ (μ := haar), ← iUnion_compactCovering 𝒢,
    ae_restrict_iUnion_iff]
  intro k
  obtain ⟨c, hc, h⟩ := Γ.exists_setLIntegral_constantTerm_comp_mk_le (V := V) (p := p) (ν := ν) haar
    (N i) (isCompact_compactCovering 𝒢 k)
  suffices h0 : ∫⁻ g in compactCovering 𝒢 k,
      ‖Γ.constantTerm (N i) (fun g ↦ u (Quotient.mk (orbitRel Γ 𝒢) g)) g‖ₑ ∂haar = 0 by
    filter_upwards [(lintegral_eq_zero_iff hum.eNorm).1 h0] with g hg using by simpa using hg
  by_contra hne
  obtain ⟨δ, hδ, hlt⟩ := ENNReal.exists_pos_mul_lt hc hne
  obtain ⟨w, hw, huw⟩ := EMetric.mem_closure_iff.1 hu δ hδ
  -- The constant terms of `u` and of `u - w` agree, since `w` is cuspidal.
  have huw' := Γ.constantTerm_comp_mk_add_ae haar (N i) (u - w) w
  rw [sub_add_cancel] at huw'
  refine hlt.not_ge ?_
  calc _ = ∫⁻ g in compactCovering 𝒢 k, ‖Γ.constantTerm (N i)
        (fun g ↦ (u - w : Lp V p ν) (Quotient.mk (orbitRel Γ 𝒢) g)) g‖ₑ ∂haar := by
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [huw', (Γ.mem_cuspidalLp_iff haar).1 hw i] with g hg hg'
        rw [hg, Pi.add_apply, hg', Pi.zero_apply, add_zero]
    _ ≤ c * ‖u - w‖ₑ := h (u - w)
    _ ≤ δ * c := by
        rw [mul_comm]
        gcongr
        rw [← ofReal_norm, ← dist_eq_norm, ← edist_dist]
        exact huw.le

/-- The cuspidal subspace is complete if the values are taken in a complete space. -/
instance [CompleteSpace V] : CompleteSpace (Γ.cuspidalLp V p ν N 𝕜) :=
  (Γ.isClosed_cuspidalLp N).completeSpace_coe

/-- The cuspidal subspace is stable under right translation. -/
theorem lpRightTranslation_mem_cuspidalLp {u : Lp V p ν} (hu : u ∈ Γ.cuspidalLp V p ν N 𝕜) (y : 𝒢) :
    lpRightTranslation 𝒢 𝕜 V p ν y u ∈ Γ.cuspidalLp V p ν N 𝕜 := by
  have h : (fun g ↦ lpRightTranslation 𝒢 𝕜 V p ν y u (Quotient.mk (orbitRel Γ 𝒢) g)) =ᵐ[haar]
      fun g ↦ u (Quotient.mk (orbitRel Γ 𝒢) (g * y)) := by
    simpa only [Function.comp_def, orbitRel.Quotient.smul_mk, op_smul_eq_mul] using
      (Γ.quasiMeasurePreserving_quotient_mk_of_isHaarMeasure haar ν).ae_eq_comp
        (coeFn_lpRightTranslation (𝕜 := 𝕜) y u)
  refine (Γ.mem_cuspidalLp_iff_of_ae_eq (f := fun g ↦ u (Quotient.mk (orbitRel Γ 𝒢) (g * y))) haar
    ((Γ.stronglyMeasurable_coeFn_Lp_comp_mk u).comp_measurable (measurable_mul_const y))
    (fun γ hγ x ↦ by
      simpa only [smul_def, smul_eq_mul, mul_assoc] using
        congrArg u (orbitRel.Quotient.quotient_smul_eq (g := (⟨γ, hγ⟩ : Γ)) (a := x * y))) h).2
    fun i ↦ ?_
  rw [constantTerm_comp_mul_right Γ (N i) (fun g ↦ u (Quotient.mk (orbitRel Γ 𝒢) g)) y]
  exact (quasiMeasurePreserving_mul_right haar y).ae_eq_comp ((Γ.mem_cuspidalLp_iff haar).1 hu i)

variable (V p ν N 𝕜) in
/-- The representation of `𝒢` by right translation on the cuspidal subspace of `Lᵖ(Γ \ 𝒢)`. -/
def cuspidalLpRightTranslation : ContRepresentation 𝕜 𝒢 (Γ.cuspidalLp V p ν N 𝕜) :=
  (lpRightTranslation 𝒢 𝕜 V p ν).subrepresentation (Γ.cuspidalLp V p ν N 𝕜) fun y _ hu ↦
    Γ.lpRightTranslation_mem_cuspidalLp hu y

/-- The representation on the cuspidal subspace is a subrepresentation of right translation. -/
theorem cuspidalLpRightTranslation_eq_subrepresentation :
    Γ.cuspidalLpRightTranslation V p ν N 𝕜 = (lpRightTranslation 𝒢 𝕜 V p ν).subrepresentation
      (Γ.cuspidalLp V p ν N 𝕜) fun y _ hu ↦ Γ.lpRightTranslation_mem_cuspidalLp hu y :=
  (rfl)

/-- The action on the cuspidal subspace is the restriction of right translation. -/
@[simp]
theorem coe_cuspidalLpRightTranslation_apply (y : 𝒢) (u : Γ.cuspidalLp V p ν N 𝕜) :
    (Γ.cuspidalLpRightTranslation V p ν N 𝕜 y u : Lp V p ν) = lpRightTranslation 𝒢 𝕜 V p ν y u :=
  ContRepresentation.coe_subrepresentation_apply y u

/-- Right translation on the cuspidal subspace is strongly continuous for `p < ∞`. -/
theorem continuous_cuspidalLpRightTranslation_apply (hp : p ≠ ∞) (u : Γ.cuspidalLp V p ν N 𝕜) :
    Continuous fun y ↦ Γ.cuspidalLpRightTranslation V p ν N 𝕜 y u :=
  have : LocallyCompactSpace (orbitRel.Quotient Γ 𝒢) :=
    isOpenQuotientMap_quotientMk.locallyCompactSpace
  have : SecondCountableTopology (orbitRel.Quotient Γ 𝒢) :=
    ContinuousConstSMul.secondCountableTopology
  ContRepresentation.continuous_subrepresentation_apply
    (continuous_lpRightTranslation_apply hp) u

/-- Right translation on the cuspidal subspace of `L²(Γ \ 𝒢)` is unitary. -/
theorem isUnitary_cuspidalLpRightTranslation {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [NormedSpace ℝ V] :
    (Γ.cuspidalLpRightTranslation V 2 ν N 𝕜).IsUnitary :=
  isUnitary_lpRightTranslation.subrepresentation _

/-- Passing to a subfamily, or repeating members of the family, weakens the cuspidality
condition. -/
theorem cuspidalLp_le_comp {κ : Type*} (j : κ → ι) :
    Γ.cuspidalLp V p ν N 𝕜 ≤ Γ.cuspidalLp V p ν (fun k ↦ N (j k)) 𝕜 := fun _ hu ↦
  (Γ.mem_cuspidalLp_iff haar).2 fun k ↦ (Γ.mem_cuspidalLp_iff haar).1 hu (j k)

/-- For the empty family every class is cuspidal. -/
@[simp]
theorem cuspidalLp_eq_top_of_isEmpty [IsEmpty ι] : Γ.cuspidalLp V p ν N 𝕜 = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ (Γ.mem_cuspidalLp_iff haar).2 isEmptyElim

/-- **Cuspidality depends only on `Γ`-conjugacy classes.** If every member of the family `N'` is
conjugate under `Γ` to a member of `N`, then classes cuspidal for `N` are cuspidal for `N'`. -/
theorem cuspidalLp_le_of_conj {κ : Type*} {N' : κ → Subgroup 𝒢} [∀ k, LocallyCompactSpace (N' k)]
    [∀ k, DiscreteTopology (Γ.subgroupOf (N' k))] [∀ k, CompactSpace (N' k ⧸ Γ.subgroupOf (N' k))]
    (h : ∀ k, ∃ i, ∃ γ ∈ Γ, (N i).map (MulAut.conj γ) = N' k) :
    Γ.cuspidalLp V p ν N 𝕜 ≤ Γ.cuspidalLp V p ν N' 𝕜 := by
  borelize 𝒢 V
  refine fun u hu ↦ (Γ.mem_cuspidalLp_iff haar).2 fun k ↦ ?_
  obtain ⟨i, γ, hγ, hN⟩ := h k
  have : SecondCountableTopology (N i) := TopologicalSpace.Subtype.secondCountableTopology _
  filter_upwards [(measurePreserving_mul_left haar γ⁻¹).quasiMeasurePreserving.ae
    ((Γ.mem_cuspidalLp_iff haar).1 hu i)] with g hg
  have hinv (x : 𝒢) :
      u (Quotient.mk (orbitRel Γ 𝒢) (γ * x)) = u (Quotient.mk (orbitRel Γ 𝒢) x) := by
    simpa only [smul_def, smul_eq_mul] using
      congrArg u (orbitRel.Quotient.quotient_smul_eq (g := (⟨γ, hγ⟩ : Γ)) (a := x))
  have hfg := Γ.constantTerm_mul_left_of_map_conj_eq (N i) hγ hN
    (Γ.stronglyMeasurable_coeFn_Lp_comp_mk u).measurable hinv
    (Γ.comp_mk_mul_of_mem_inf (N' k) u) (γ⁻¹ * g)
  rw [mul_inv_cancel_left] at hfg
  exact hfg.trans hg

/-- If the family is nonempty, `V` is complete and `ν` is finite, the class of a constant function
is cuspidal only if the constant is zero. -/
@[simp]
theorem const_mem_cuspidalLp_iff [Nonempty ι] [CompleteSpace V] [IsFiniteMeasure ν] {c : V} :
    Lp.const p ν c ∈ Γ.cuspidalLp V p ν N 𝕜 ↔ c = 0 := by
  rw [Γ.mem_cuspidalLp_iff_of_continuous haar (continuous_const (y := c)) (fun _ _ _ ↦ rfl)
    ((Γ.quasiMeasurePreserving_quotient_mk_of_isHaarMeasure haar ν).ae_eq_comp
      (Lp.coeFn_const p ν c))]
  have (i : ι) : SecondCountableTopology (N i) := TopologicalSpace.Subtype.secondCountableTopology _
  simp [constantTerm_const, funext_iff]

end Subgroup
