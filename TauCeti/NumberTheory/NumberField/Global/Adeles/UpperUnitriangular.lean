/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.VectorQuotient
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular
import TauCeti.Algebra.Group.Units.Countable
import TauCeti.Data.Matrix.Countable
import TauCeti.MeasureTheory.Group.FundamentalDomain.Invariant
import TauCeti.MeasureTheory.Group.ModularCharacter.FiniteCovolume
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables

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

* `TauCeti.GlobalNumberFields.isFundamentalDomain_upperUnitriangularFundamentalDomain`: it is a
  fundamental domain for left multiplication by `Uₙ(K)`.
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
abbrev principalUpperUnitriangularSubgroup (m : Type*) [Fintype m] [LinearOrder m] :
    Subgroup (upperUnitriangularGroup m 𝔸[K]) :=
  (UpperUnitriangularGroup.map (algebraMap K 𝔸[K])).range

/-- The upper-unitriangular matrices over `K` act by left multiplication. This is the action of a
subgroup, `Subgroup.instMulActionSubtypeMem`, stated as a shortcut: without it, instance search
tries the additive and scalar actions on matrices first, which exhausts its default budget. -/
instance instSMulPrincipalUpperUnitriangularSubgroup (m : Type*) [Fintype m] [LinearOrder m] :
    SMul (principalUpperUnitriangularSubgroup K m) (upperUnitriangularGroup m 𝔸[K]) :=
  Subgroup.instMulActionSubtypeMem.toSemigroupAction.toSMul

/-- There are countably many upper-unitriangular matrices over `K`. -/
instance countable_principalUpperUnitriangularSubgroup (m : Type*) [Fintype m] [LinearOrder m] :
    Countable (principalUpperUnitriangularSubgroup K m) := by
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
theorem existsUnique_map_mul_mem_upperUnitriangularFundamentalDomain {n : ℕ}
    (u : upperUnitriangularGroup (Fin n) 𝔸[K]) :
    ∃! γ : upperUnitriangularGroup (Fin n) K,
      UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * u ∈
        upperUnitriangularFundamentalDomain K (Fin n) := by
  -- Induction on `n`: `γ` is determined by the block of size `n`, then `ξ` by the last column.
  induction n with
  | zero => exact ⟨1, fun p ↦ p.val.1.elim0, fun _ _ ↦ Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨⟨v, x⟩, rfl⟩ := UpperUnitriangularGroup.lastColumnEquiv.surjective u
    have key (γ : upperUnitriangularGroup (Fin n) K) (ξ : Fin n → K) :
        UpperUnitriangularGroup.map (algebraMap K 𝔸[K])
            (UpperUnitriangularGroup.lastColumnEquiv (γ, ξ)) *
              UpperUnitriangularGroup.lastColumnEquiv (v, x) ∈
            upperUnitriangularFundamentalDomain K (Fin (n + 1)) ↔
          UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * v ∈
              upperUnitriangularFundamentalDomain K (Fin n) ∧
            (fun i ↦ (((UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ : GL (Fin n) 𝔸[K]) :
                Matrix (Fin n) (Fin n) 𝔸[K]) *ᵥ x) i - algebraMap K 𝔸[K] ((-ξ) i)) ∈
              Set.univ.pi fun _ ↦ adeleFundamentalDomain K := by
      rw [UpperUnitriangularGroup.map_lastColumnEquiv, UpperUnitriangularGroup.lastColumnEquiv_mul,
        mem_upperUnitriangularFundamentalDomain_iff,
        UpperUnitriangularGroup.forall_upperUnitriangularEntries_lastColumnEquiv_iff
          (P := (· ∈ adeleFundamentalDomain K))]
      simp [-mem_adeleFundamentalDomain_iff]
    obtain ⟨γ, hγ, hγu⟩ := ih v
    obtain ⟨ξ, hξ, hξu⟩ := existsUnique_sub_algebraMap_mem_pi_adeleFundamentalDomain K
      (((UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ : GL (Fin n) 𝔸[K]) :
        Matrix (Fin n) (Fin n) 𝔸[K]) *ᵥ x)
    refine ⟨UpperUnitriangularGroup.lastColumnEquiv (γ, -ξ),
      (key _ _).2 ⟨hγ, by simpa only [neg_neg] using hξ⟩, fun δ hδ ↦ ?_⟩
    obtain ⟨⟨γ', ξ'⟩, rfl⟩ := UpperUnitriangularGroup.lastColumnEquiv.surjective δ
    obtain ⟨h1, h2⟩ := (key _ _).1 hδ
    obtain rfl := hγu _ h1
    rw [← hξu _ h2, neg_neg]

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
theorem isFundamentalDomain_upperUnitriangularFundamentalDomain {n : ℕ}
    (μ : Measure (upperUnitriangularGroup (Fin n) 𝔸[K])) :
    IsFundamentalDomain (principalUpperUnitriangularSubgroup K (Fin n))
      (upperUnitriangularFundamentalDomain K (Fin n)) μ := by
  refine .mk' (measurableSet_upperUnitriangularFundamentalDomain K _).nullMeasurableSet fun u ↦ ?_
  obtain ⟨γ, hγ, hγu⟩ := existsUnique_map_mul_mem_upperUnitriangularFundamentalDomain K u
  refine ⟨⟨_, γ, rfl⟩, hγ, ?_⟩
  rintro ⟨_, δ, rfl⟩ hδ
  exact congrArg (UpperUnitriangularGroup.map (algebraMap K 𝔸[K])).rangeRestrict (hγu δ hδ)

/-- The fundamental domain of `Uₙ(K)` in `Uₙ(𝔸)` is contained in a compact set. -/
theorem exists_isCompact_upperUnitriangularFundamentalDomain_subset (n : ℕ) :
    ∃ C, IsCompact C ∧ upperUnitriangularFundamentalDomain K (Fin n) ⊆ C := by
  induction n with
  | zero => exact ⟨Set.univ, Set.toFinite _ |>.isCompact, Set.subset_univ _⟩
  | succ n ih =>
    obtain ⟨C, hC, hsub⟩ := ih
    refine ⟨_, (hC.prod (isCompact_univ_pi fun _ : Fin n ↦
      isCompact_closure_adeleFundamentalDomain K)).image
        UpperUnitriangularGroup.lastColumnHomeomorph.continuous, ?_⟩
    rw [← Set.image_preimage_eq (upperUnitriangularFundamentalDomain K (Fin (n + 1)))
      UpperUnitriangularGroup.lastColumnHomeomorph.surjective,
      preimage_lastColumnHomeomorph_upperUnitriangularFundamentalDomain]
    exact Set.image_mono (Set.prod_mono hsub (Set.pi_mono fun _ _ ↦ subset_closure))

/-- The adelic upper-unitriangular group is locally compact. -/
instance locallyCompactSpace_upperUnitriangularGroup (m : Type*) [Fintype m] [LinearOrder m] :
    LocallyCompactSpace (upperUnitriangularGroup m 𝔸[K]) :=
  (isClosed_upperUnitriangularGroup m 𝔸[K]).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- The fundamental domain of `Uₙ(K)` in `Uₙ(𝔸)` has finite measure. -/
theorem measure_upperUnitriangularFundamentalDomain_ne_top {n : ℕ}
    (μ : Measure (upperUnitriangularGroup (Fin n) 𝔸[K])) [IsFiniteMeasureOnCompacts μ] :
    μ (upperUnitriangularFundamentalDomain K (Fin n)) ≠ ⊤ :=
  let ⟨_, hC, hsub⟩ := exists_isCompact_upperUnitriangularFundamentalDomain_subset K n
  measure_ne_top_of_subset hsub hC.measure_ne_top

/-- **`Uₙ(𝔸)` is unimodular**: every Haar measure is also right invariant, since the lattice `Uₙ(K)`
has finite covolume. -/
instance isMulRightInvariant_upperUnitriangularGroup {n : ℕ}
    (μ : Measure (upperUnitriangularGroup (Fin n) 𝔸[K])) [μ.IsHaarMeasure] :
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
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ ν : Measure (upperUnitriangularGroup (Fin n) 𝔸[K])) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    {s : Set (upperUnitriangularGroup (Fin n) 𝔸[K])}
    (hs : IsFundamentalDomain (principalUpperUnitriangularSubgroup K (Fin n)) s μ)
    {f : upperUnitriangularGroup (Fin n) 𝔸[K] → E}
    (hf : ∀ (γ : upperUnitriangularGroup (Fin n) K) u,
      f (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * u) = f u) :
    ⨍ u in s, f u ∂μ = ⨍ u in upperUnitriangularFundamentalDomain K (Fin n), f u ∂ν := by
  have h𝓕 := isFundamentalDomain_upperUnitriangularFundamentalDomain K μ
  rw [hs.setAverage_eq h𝓕 (by rintro ⟨_, γ, rfl⟩ u; exact hf γ u)]
  exact setAverage_eq_of_isMulRightInvariant ν μ (h𝓕.measure_ne_zero (NeZero.ne μ))
    (measure_upperUnitriangularFundamentalDomain_ne_top K μ) f

/-- Splitting off the last column maps the product of a right invariant measure on `Uₙ(𝔸)` and a
translation invariant measure on `𝔸ⁿ` to a right invariant measure on `Uₙ₊₁(𝔸)`: right
multiplication by `L(w, z)` translates `v` by `w` and, for fixed `v`, the last column by `v z`. -/
private theorem isMulRightInvariant_map_lastColumnHomeomorph {n : ℕ}
    (ν : Measure (upperUnitriangularGroup (Fin n) 𝔸[K])) [SFinite ν] [ν.IsMulRightInvariant]
    (lam : Measure (Fin n → 𝔸[K])) [SFinite lam] [lam.IsAddLeftInvariant] :
    ((ν.prod lam).map UpperUnitriangularGroup.lastColumnHomeomorph).IsMulRightInvariant :=
  ⟨fun u ↦ by
  obtain ⟨⟨w, z⟩, rfl⟩ := UpperUnitriangularGroup.lastColumnEquiv.surjective u
  set Φ := UpperUnitriangularGroup.lastColumnHomeomorph (R := 𝔸[K]) (n := n)
  have hskew : MeasurePreserving (fun p : upperUnitriangularGroup (Fin n) 𝔸[K] × (Fin n → 𝔸[K]) ↦
      (p.1 * w, ((p.1 : GL (Fin n) 𝔸[K]) : Matrix (Fin n) (Fin n) 𝔸[K]) *ᵥ z + p.2))
      (ν.prod lam) (ν.prod lam) := by
    refine (measurePreserving_mul_right ν w).skew_product
      (g := fun v x ↦ ((v : GL (Fin n) 𝔸[K]) : Matrix (Fin n) (Fin n) 𝔸[K]) *ᵥ z + x) ?_
        (.of_forall fun v ↦ map_add_left_eq_self lam _)
    exact Continuous.measurable (((Units.continuous_val.comp continuous_subtypeVal).comp
      continuous_fst).matrix_mulVec continuous_const |>.add continuous_snd)
  have hcomp : (· * UpperUnitriangularGroup.lastColumnEquiv (w, z)) ∘ Φ = Φ ∘ fun p ↦
      (p.1 * w, ((p.1 : GL (Fin n) 𝔸[K]) : Matrix (Fin n) (Fin n) 𝔸[K]) *ᵥ z + p.2) :=
    funext fun p ↦ by
      simp only [Φ, Function.comp_apply, UpperUnitriangularGroup.coe_lastColumnHomeomorph,
        UpperUnitriangularGroup.lastColumnEquiv_mul]
  rw [map_map (measurable_mul_const _) Φ.measurable, hcomp,
    ← map_map Φ.measurable hskew.measurable, hskew.map_eq]⟩

/-- **Averages over `Uₙ₊₁(K) \ Uₙ₊₁(𝔸)` as iterated averages.** For a continuous function `f` on
`Uₙ₊₁(𝔸)` such that `y ↦ f [[v, y], [0, 1]]` is invariant under `Kⁿ` for every `v`, the average of
`f` over the fundamental domain is the average over `v` in the fundamental domain of size `n` of the
means over `𝔸ⁿ / Kⁿ` of these functions. -/
theorem setAverage_upperUnitriangularFundamentalDomain_succ {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (upperUnitriangularGroup (Fin (n + 1)) 𝔸[K])) [μ.IsHaarMeasure]
    (ν : Measure (upperUnitriangularGroup (Fin n) 𝔸[K])) [ν.IsHaarMeasure]
    {f : upperUnitriangularGroup (Fin (n + 1)) 𝔸[K] → E} (hc : Continuous f)
    (hf : ∀ v x, ∀ h ∈ principalVectorSubgroup K (Fin n),
      f (UpperUnitriangularGroup.lastColumnEquiv (v, x + h)) =
        f (UpperUnitriangularGroup.lastColumnEquiv (v, x))) :
    ⨍ u in upperUnitriangularFundamentalDomain K (Fin (n + 1)), f u ∂μ =
      ⨍ v in upperUnitriangularFundamentalDomain K (Fin n),
        (principalVectorSubgroup K (Fin n)).quotientMean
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
  have hinv : ρ.IsMulRightInvariant := isMulRightInvariant_map_lastColumnHomeomorph ν lam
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
    exact (quotientMean_principalVectorSubgroup_eq_setAverage lam
      (hc.comp (Φ.continuous.comp (.prodMk_right v))) (hf v)).symm
  · obtain ⟨C, hC, hsub⟩ := exists_isCompact_upperUnitriangularFundamentalDomain_subset K n
    exact ((hc.comp Φ.continuous).continuousOn.integrableOn_compact (hC.prod h𝓓c)).mono_set
      (Set.prod_mono hsub h𝓓sub)

end TauCeti.GlobalNumberFields
