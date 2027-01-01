/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Vector
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular
public import TauCeti.Topology.Instances.Matrix
import TauCeti.Algebra.Group.Units.Countable
import TauCeti.Data.Matrix.Countable
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Reduction
import TauCeti.MeasureTheory.Group.FundamentalDomain.Invariant
import TauCeti.MeasureTheory.Group.ModularCharacter.FiniteCovolume
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.Haar.Matrix.UpperUnitriangular
import TauCeti.MeasureTheory.Measure.Haar.Unimodular

/-!
# The adelic upper-unitriangular group modulo its rational points

Let `K` be a number field with adeles `𝔸`, and let `Uₙ` be the group of upper-unitriangular
matrices of size `n`, the unipotent radical of the upper triangular Borel subgroup of `GLₙ`. Let
`D = F × Ô` be the fundamental domain `TauCeti.GlobalNumberFields.adeleFundamentalDomain` of `K` in
`𝔸`. The matrices in `Uₙ(𝔸)` whose entries above the diagonal lie in `D` form a relatively compact
fundamental domain for left multiplication by `Uₙ(K)`. Hence `Uₙ(𝔸)` is unimodular, and the average
of a function on `Uₙ(K) \ Uₙ(𝔸)` depends neither on the fundamental domain nor on the Haar measure.

Splitting off the last column, `Uₙ₊₁(𝔸) = 𝔸ⁿ ⋊ Uₙ(𝔸)`, turns the average over
`Uₙ₊₁(K) \ Uₙ₊₁(𝔸)` into the average over `Uₙ(K) \ Uₙ(𝔸)` of the means over `𝔸ⁿ / Kⁿ`.

## Main definitions

* `TauCeti.GlobalNumberFields.principalUpperUnitriangularSubgroup`: `Uₙ(K)` inside `Uₙ(𝔸)`.
* `TauCeti.GlobalNumberFields.upperUnitriangularFundamentalDomain`: the matrices in `Uₙ(𝔸)` with
  entries above the diagonal in `D`.

## Main results

* `TauCeti.GlobalNumberFields.mem_principalUpperUnitriangularSubgroup`: membership in `Uₙ(K)`.
* `TauCeti.GlobalNumberFields.mem_map_subtype_principalUpperUnitriangularSubgroup`,
  `TauCeti.GlobalNumberFields.map_subtype_principalUpperUnitriangularSubgroup_le_range`: `Uₙ(K)` as
  a subgroup of `GLₙ(𝔸)`, contained in the image of `GLₙ(K)`.
* `TauCeti.GlobalNumberFields.isFundamentalDomain_upperUnitriangularFundamentalDomain`: the
  matrices with entries above the diagonal in `D` are a fundamental domain for left multiplication
  by `Uₙ(K)`.
* `TauCeti.GlobalNumberFields.exists_isCompact_upperUnitriangularFundamentalDomain_subset`: it is
  relatively compact.
* `TauCeti.GlobalNumberFields.isMulRightInvariant_upperUnitriangularGroup`: `Uₙ(𝔸)` is unimodular.
* `MeasureTheory.IsFundamentalDomain.setAverage_eq_upperUnitriangularFundamentalDomain`: averages
  over `Uₙ(K) \ Uₙ(𝔸)` are independent of the choices.
* `TauCeti.GlobalNumberFields.setAverage_upperUnitriangularFundamentalDomain_succ`: the average over
  `Uₙ₊₁(K) \ Uₙ₊₁(𝔸)` as an iterated average.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for `GLₙ`*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 4.
-/

public section

noncomputable section

open Matrix NumberField MeasureTheory MeasureTheory.Measure
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-- The group of upper-unitriangular matrices over `K`, as a subgroup of the group of
upper-unitriangular matrices over the adeles. -/
def principalUpperUnitriangularSubgroup (m : Type*) [Fintype m] [LinearOrder m] :
    Subgroup (upperUnitriangularGroup m 𝔸[K]) :=
  (UpperUnitriangularGroup.map (algebraMap K 𝔸[K])).range

/-- The upper-unitriangular matrices over `K` form the range of the entrywise map to the
upper-unitriangular matrices over the adeles. -/
theorem principalUpperUnitriangularSubgroup_def (m : Type*) [Fintype m] [LinearOrder m] :
    principalUpperUnitriangularSubgroup K m =
      (UpperUnitriangularGroup.map (algebraMap K 𝔸[K])).range :=
  (rfl)

/-- An adelic upper-unitriangular matrix lies in `Uₙ(K)` exactly when it is the entrywise image of
an upper-unitriangular matrix over `K`. -/
@[simp]
theorem mem_principalUpperUnitriangularSubgroup {m : Type*} [Fintype m] [LinearOrder m]
    {u : upperUnitriangularGroup m 𝔸[K]} :
    u ∈ principalUpperUnitriangularSubgroup K m ↔
      ∃ γ, UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ = u := by
  rw [principalUpperUnitriangularSubgroup_def, MonoidHom.mem_range]

/-- `Uₙ(K)`, as a subgroup of `GLₙ(𝔸)`, consists of the images of the upper-unitriangular matrices
over `K`. -/
theorem mem_map_subtype_principalUpperUnitriangularSubgroup {m : Type*} [Fintype m] [LinearOrder m]
    {g : GL m 𝔸[K]} :
    g ∈ (principalUpperUnitriangularSubgroup K m).map (upperUnitriangularGroup m 𝔸[K]).subtype ↔
      ∃ γ ∈ upperUnitriangularGroup m K, GeneralLinearGroup.map (algebraMap K 𝔸[K]) γ = g := by
  simp only [Subgroup.mem_map, mem_principalUpperUnitriangularSubgroup, Subgroup.coe_subtype]
  constructor
  · rintro ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ⟨γ, γ.property, (UpperUnitriangularGroup.coe_map _ _).symm⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨_, ⟨⟨γ, hγ⟩, rfl⟩, UpperUnitriangularGroup.coe_map _ _⟩

/-- `Uₙ(K)` is contained in the image of `GLₙ(K)` in `GLₙ(𝔸)`. -/
theorem map_subtype_principalUpperUnitriangularSubgroup_le_range (m : Type*) [Fintype m]
    [LinearOrder m] :
    (principalUpperUnitriangularSubgroup K m).map (upperUnitriangularGroup m 𝔸[K]).subtype ≤
      (GeneralLinearGroup.map (n := m) (algebraMap K 𝔸[K])).range := fun _ hg ↦
  let ⟨γ, _, hγ⟩ := (mem_map_subtype_principalUpperUnitriangularSubgroup K).1 hg
  ⟨γ, hγ⟩

/-- The upper-unitriangular matrices over `K` act by left multiplication. This is the action of a
subgroup, `Subgroup.instMulActionSubtypeMem`, stated as a shortcut: without it, instance search
tries the additive and scalar actions on matrices first, which exhausts its default budget. -/
instance instSMulPrincipalUpperUnitriangularSubgroup (m : Type*) [Fintype m] [LinearOrder m] :
    SMul (principalUpperUnitriangularSubgroup K m) (upperUnitriangularGroup m 𝔸[K]) :=
  Subgroup.instMulActionSubtypeMem.toSemigroupAction.toSMul

/-- An upper-unitriangular matrix over `K` acts by left multiplication by its image over the
adeles. -/
theorem principalUpperUnitriangularSubgroup_smul_def {m : Type*} [Fintype m] [LinearOrder m]
    (γ : principalUpperUnitriangularSubgroup K m) (u : upperUnitriangularGroup m 𝔸[K]) :
    γ • u = (γ : upperUnitriangularGroup m 𝔸[K]) * u :=
  (Subgroup.smul_def γ u).trans (smul_eq_mul _ _)

/-- There are countably many upper-unitriangular matrices over `K`. -/
instance countable_principalUpperUnitriangularSubgroup (m : Type*) [Fintype m] [LinearOrder m] :
    Countable (principalUpperUnitriangularSubgroup K m) := by
  rw [principalUpperUnitriangularSubgroup_def]
  exact (UpperUnitriangularGroup.map (algebraMap K 𝔸[K])).rangeRestrict_surjective.countable

/-- The adelic upper-unitriangular matrices all of whose entries above the diagonal lie in the
fundamental domain `F × Ô` of `K` in its adeles. -/
def upperUnitriangularFundamentalDomain (m : Type*) [Fintype m] [LinearOrder m] :
    Set (upperUnitriangularGroup m 𝔸[K]) :=
  {u | ∀ p, upperUnitriangularEntries u p ∈ adeleFundamentalDomain K}

variable {K}

/-- An adelic upper-unitriangular matrix lies in the fundamental domain exactly when its entries
above the diagonal lie in `F × Ô`. -/
@[simp]
theorem mem_upperUnitriangularFundamentalDomain_iff {m : Type*} [Fintype m] [LinearOrder m]
    {u : upperUnitriangularGroup m 𝔸[K]} :
    u ∈ upperUnitriangularFundamentalDomain K m ↔
      ∀ p, upperUnitriangularEntries u p ∈ adeleFundamentalDomain K :=
  Iff.rfl

/-- Splitting off the last column, the fundamental domain for size `n + 1` is the product of the one
for size `n` and of `(F × Ô)ⁿ`. -/
theorem preimage_lastColumnHomeomorph_upperUnitriangularFundamentalDomain (n : ℕ) :
    UpperUnitriangularGroup.lastColumnHomeomorph ⁻¹'
        upperUnitriangularFundamentalDomain K (Fin (n + 1)) =
      upperUnitriangularFundamentalDomain K (Fin n) ×ˢ
        Set.univ.pi fun _ ↦ adeleFundamentalDomain K := by
  ext p
  rw [Set.mem_preimage, UpperUnitriangularGroup.coe_lastColumnHomeomorph,
    mem_upperUnitriangularFundamentalDomain_iff,
    UpperUnitriangularGroup.forall_upperUnitriangularEntries_lastColumnEquiv_iff
      (P := (· ∈ adeleFundamentalDomain K))]
  simp only [Set.mem_prod, mem_upperUnitriangularFundamentalDomain_iff, Set.mem_univ_pi]

variable (K)

/-- Every adelic upper-unitriangular matrix has exactly one left translate by an
upper-unitriangular matrix over `K` in the fundamental domain. -/
theorem existsUnique_smul_mem_upperUnitriangularFundamentalDomain {m : Type*} [Fintype m]
    [LinearOrder m] (u : upperUnitriangularGroup m 𝔸[K]) :
    ∃! γ : principalUpperUnitriangularSubgroup K m,
      γ • u ∈ upperUnitriangularFundamentalDomain K m := by
  simp only [principalUpperUnitriangularSubgroup_smul_def,
    mem_upperUnitriangularFundamentalDomain_iff]
  refine UpperUnitriangularGroup.existsUnique_forall_upperUnitriangularEntries_coe_mul_mem _
    (AdeleRing.principalSubgroup (𝓞 K) K).toAddSubmonoid (fun r ↦ ?_) ?_ ?_ u
  · obtain ⟨ξ, hξ, hξu⟩ := existsUnique_sub_algebraMap_mem_adeleFundamentalDomain K r
    refine ⟨⟨algebraMap K 𝔸[K] (-ξ), -ξ, rfl⟩, by simpa [← sub_eq_add_neg] using hξ, ?_⟩
    rintro ⟨_, η, rfl⟩ hη
    obtain rfl : -η = ξ := hξu _ (by simpa using hη)
    simp
  · rintro i j hij _ ⟨ξ, rfl⟩
    refine (mem_principalUpperUnitriangularSubgroup K).2
      ⟨UpperUnitriangularGroup.transvection hij ξ, Subtype.ext ?_⟩
    rw [UpperUnitriangularGroup.coe_map, UpperUnitriangularGroup.coe_transvection,
      UpperUnitriangularGroup.coe_transvection, map_transvectionUnit]
  · rintro ⟨u, hu⟩ p
    obtain ⟨γ, rfl⟩ := (mem_principalUpperUnitriangularSubgroup K).1 hu
    rw [upperUnitriangularEntries_apply, UpperUnitriangularGroup.map_apply]
    exact ⟨_, rfl⟩

/-- The fundamental domain of the upper-unitriangular matrices over `K` is measurable. -/
theorem measurableSet_upperUnitriangularFundamentalDomain (m : Type*) [Fintype m] [LinearOrder m] :
    MeasurableSet (upperUnitriangularFundamentalDomain K m) := by
  have hc (p : {p : m × m // p.1 < p.2}) :
      Continuous fun u : upperUnitriangularGroup m 𝔸[K] ↦ upperUnitriangularEntries u p := by
    simp only [upperUnitriangularEntries_apply]
    exact (Units.continuous_val.comp continuous_subtypeVal).matrix_elem _ _
  rw [upperUnitriangularFundamentalDomain, Set.ofPred_forall]
  exact .iInter fun p ↦ (measurableSet_adeleFundamentalDomain K).preimage (hc p).measurable

/-- **A fundamental domain for `Uₙ(K)` in `Uₙ(𝔸)`**: the matrices with entries above the diagonal in
`F × Ô` are a fundamental domain for left multiplication by `Uₙ(K)`, for every measure. -/
theorem isFundamentalDomain_upperUnitriangularFundamentalDomain {m : Type*} [Fintype m]
    [LinearOrder m] (μ : Measure (upperUnitriangularGroup m 𝔸[K])) :
    IsFundamentalDomain (principalUpperUnitriangularSubgroup K m)
      (upperUnitriangularFundamentalDomain K m) μ :=
  .mk' (measurableSet_upperUnitriangularFundamentalDomain K m).nullMeasurableSet
    (existsUnique_smul_mem_upperUnitriangularFundamentalDomain K)

/-- The fundamental domain of `Uₙ(K)` in `Uₙ(𝔸)` is contained in a compact set. -/
theorem exists_isCompact_upperUnitriangularFundamentalDomain_subset (m : Type*) [Fintype m]
    [LinearOrder m] : ∃ C, IsCompact C ∧ upperUnitriangularFundamentalDomain K m ⊆ C :=
  ⟨_, (isCompact_univ_pi fun _ ↦ isCompact_closure_adeleFundamentalDomain K).image
      continuous_upperUnitriangularOfEntries,
    fun u hu ↦ ⟨upperUnitriangularEntries u, fun p _ ↦ subset_closure (hu p),
      upperUnitriangularOfEntries_upperUnitriangularEntries u⟩⟩

/-- The fundamental domain of `Uₙ(K)` in `Uₙ(𝔸)` has finite measure. -/
theorem measure_upperUnitriangularFundamentalDomain_ne_top {m : Type*} [Fintype m] [LinearOrder m]
    (μ : Measure (upperUnitriangularGroup m 𝔸[K])) [IsFiniteMeasureOnCompacts μ] :
    μ (upperUnitriangularFundamentalDomain K m) ≠ ⊤ :=
  let ⟨_, hC, hsub⟩ := exists_isCompact_upperUnitriangularFundamentalDomain_subset K m
  measure_ne_top_of_subset hsub hC.measure_ne_top

/-- **`Uₙ(𝔸)` is unimodular**: every Haar measure is also right invariant, since the lattice `Uₙ(K)`
has finite covolume. -/
instance isMulRightInvariant_upperUnitriangularGroup {m : Type*} [Fintype m] [LinearOrder m]
    (μ : Measure (upperUnitriangularGroup m 𝔸[K])) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant :=
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts
  have : μ.Regular := .of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have h𝓕 := isFundamentalDomain_upperUnitriangularFundamentalDomain K μ
  h𝓕.isMulRightInvariant_of_measure_ne_top
    (measure_upperUnitriangularFundamentalDomain_ne_top K μ)

variable {K}

/-- **Averages over `Uₙ(K) \ Uₙ(𝔸)` are well defined**: for a function invariant under left
multiplication by `Uₙ(K)`, the average over any fundamental domain with respect to any Haar measure
is the average over the matrices with entries above the diagonal in `F × Ô`. -/
theorem _root_.MeasureTheory.IsFundamentalDomain.setAverage_eq_upperUnitriangularFundamentalDomain
    {m : Type*} [Fintype m] [LinearOrder m] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ ν : Measure (upperUnitriangularGroup m 𝔸[K])) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    {s : Set (upperUnitriangularGroup m 𝔸[K])}
    (hs : IsFundamentalDomain (principalUpperUnitriangularSubgroup K m) s μ)
    {f : upperUnitriangularGroup m 𝔸[K] → E}
    (hf : ∀ (γ : upperUnitriangularGroup m K) u,
      f (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * u) = f u) :
    ⨍ u in s, f u ∂μ = ⨍ u in upperUnitriangularFundamentalDomain K m, f u ∂ν := by
  have h𝓕 := isFundamentalDomain_upperUnitriangularFundamentalDomain K μ
  rw [hs.setAverage_eq h𝓕 (by
    rintro ⟨v, hv⟩ u
    obtain ⟨γ, rfl⟩ := (mem_principalUpperUnitriangularSubgroup K).1 hv
    rw [principalUpperUnitriangularSubgroup_smul_def, hf])]
  exact setAverage_eq_of_isMulRightInvariant ν μ (h𝓕.measure_ne_zero (NeZero.ne μ))
    (measure_upperUnitriangularFundamentalDomain_ne_top K μ) f

/-- **Averages over `Uₙ₊₁(K) \ Uₙ₊₁(𝔸)` as iterated averages.** For a continuous function `f` on
`Uₙ₊₁(𝔸)` such that `y ↦ f [[v, y], [0, 1]]` is invariant under `Kⁿ` for every `v`, the average of
`f` over the fundamental domain is the average over `v` in the fundamental domain of size `n` of the
means over `𝔸ⁿ / Kⁿ` of these functions. -/
theorem setAverage_upperUnitriangularFundamentalDomain_succ {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (upperUnitriangularGroup (Fin (n + 1)) 𝔸[K])) [μ.IsHaarMeasure]
    (ν : Measure (upperUnitriangularGroup (Fin n) 𝔸[K])) [ν.IsHaarMeasure]
    {f : upperUnitriangularGroup (Fin (n + 1)) 𝔸[K] → E} (hc : Continuous f)
    (hf : ∀ v x, ∀ h ∈ AddSubgroup.pi Set.univ fun _ : Fin n ↦ AdeleRing.principalSubgroup (𝓞 K) K,
      f (UpperUnitriangularGroup.lastColumnEquiv (v, x + h)) =
        f (UpperUnitriangularGroup.lastColumnEquiv (v, x))) :
    ⨍ u in upperUnitriangularFundamentalDomain K (Fin (n + 1)), f u ∂μ =
      ⨍ v in upperUnitriangularFundamentalDomain K (Fin n),
        (AddSubgroup.pi Set.univ fun _ : Fin n ↦ AdeleRing.principalSubgroup (𝓞 K) K).quotientMean
          (fun x ↦ f (UpperUnitriangularGroup.lastColumnEquiv (v, x))) ∂ν := by
  set Φ := UpperUnitriangularGroup.lastColumnHomeomorph (R := 𝔸[K]) (n := n)
  have hΦ : ⇑Φ = UpperUnitriangularGroup.lastColumnEquiv :=
    UpperUnitriangularGroup.coe_lastColumnHomeomorph
  simp only [← hΦ] at hf ⊢
  set 𝓕 := upperUnitriangularFundamentalDomain K (Fin n)
  set 𝓓 : Set (Fin n → 𝔸[K]) := Set.univ.pi fun _ ↦ adeleFundamentalDomain K
  let lam : Measure (Fin n → 𝔸[K]) := addHaar
  let ρ := (ν.prod lam).map Φ
  have h𝓓 := isAddFundamentalDomain_pi_adeleFundamentalDomain (ι := Fin n) K lam
  have h𝓓c : IsCompact (Set.univ.pi fun _ : Fin n ↦ closure (adeleFundamentalDomain K)) :=
    isCompact_univ_pi fun _ ↦ isCompact_closure_adeleFundamentalDomain K
  have h𝓓sub : 𝓓 ⊆ Set.univ.pi fun _ : Fin n ↦ closure (adeleFundamentalDomain K) :=
    Set.pi_mono fun _ _ ↦ subset_closure
  have hinv : ρ.IsMulRightInvariant :=
    UpperUnitriangularGroup.isMulRightInvariant_map_lastColumnHomeomorph ν lam
  have hmeas : MeasurableSet (upperUnitriangularFundamentalDomain K (Fin (n + 1))) :=
    measurableSet_upperUnitriangularFundamentalDomain K _
  have hpre : Φ ⁻¹' upperUnitriangularFundamentalDomain K (Fin (n + 1)) = 𝓕 ×ˢ 𝓓 :=
    preimage_lastColumnHomeomorph_upperUnitriangularFundamentalDomain n
  have hρ : ρ (upperUnitriangularFundamentalDomain K (Fin (n + 1))) = ν 𝓕 * lam 𝓓 := by
    rw [map_apply Φ.measurable hmeas, hpre, prod_prod]
  have hν1 := measure_upperUnitriangularFundamentalDomain_ne_top K ν
  have hl1 : lam 𝓓 ≠ ⊤ := measure_ne_top_of_subset h𝓓sub h𝓓c.measure_ne_top
  rw [← setAverage_eq_of_isMulRightInvariant μ ρ
      (by
        rw [hρ]
        exact mul_ne_zero ((isFundamentalDomain_upperUnitriangularFundamentalDomain K
          ν).measure_ne_zero (NeZero.ne ν)) (h𝓓.measure_ne_zero (NeZero.ne lam)))
      (hρ ▸ ENNReal.mul_ne_top hν1 hl1) f,
    setAverage_map Φ.measurable.aemeasurable hc.aestronglyMeasurable hmeas, hpre, setAverage_prod]
  · congr with v
    exact (quotientMean_pi_principalSubgroup_eq_setAverage lam
      (hc.comp (Φ.continuous.comp (.prodMk_right v))) (hf v)).symm
  · obtain ⟨C, hC, hsub⟩ := exists_isCompact_upperUnitriangularFundamentalDomain_subset K (Fin n)
    exact ((hc.comp Φ.continuous).continuousOn.integrableOn_compact (hC.prod h𝓓c)).mono_set
      (Set.prod_mono hsub h𝓓sub)

end TauCeti.GlobalNumberFields
