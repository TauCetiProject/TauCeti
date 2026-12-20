/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.Generating
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.ConditionalLabel
import TauCeti.Dynamics.Ergodic.MeasureEntropy.TwoSidedGenerator

/-!
# A future partition inside contracting leaves computes total entropy

A countable observation of finite entropy gives an increasing partition
by its future labels. If those atoms lie on contracting leaves, its
two-sided labels generate by recurrence. The Kolmogorov–Sinai theorem
then identifies its conditional entropy with total entropy.
-/

@[expose] public section

open MeasureTheory MeasurableSpace MulAction Set
open scoped Topology ENNReal

namespace TauCeti

variable {X G Z : Type*} [MeasurableSpace X] [mZ : MeasurableSpace Z]
  (T : X ≃ᵐ X) {b : X → Z}

omit [MeasurableSpace Z] in
private theorem twoSidedLabel_shift (b : X → Z) (x : X) (k : ℤ) :
    b ((T.toEquiv ^ k) (T x)) = b ((T.toEquiv ^ (k + 1)) x) := by
  rw [zpow_add, zpow_one]
  rfl

private theorem measurable_twoSidedLabel (hb : Measurable b) :
    Measurable fun x k ↦ b ((T.toEquiv ^ (k : ℤ)) x) := by
  apply measurable_pi_iff.mpr
  intro k
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow]
    exact hb.comp (T.measurable.iterate n)
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow, Equiv.Perm.coe_inv]
    exact hb.comp (T.symm.measurable.iterate _)

variable [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [OpensMeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [Group G] [TopologicalSpace G] [MulAction G X] {V : Subgroup G} [ContinuousSMul V X]
  {μ : Measure X} [IsProbabilityMeasure μ] (A : ExpandingAction μ V)
  [Countable Z] [MeasurableSingletonClass Z]

/-- Future labels determine the contracting orbit on a conull set.
Then the two-sided itinerary generates up to null sets. -/
theorem ExpandingAction.measureEntropy_eq_partitionEntropyRate_of_support (hb : Measurable b)
    (hfin : TauCeti.countablePartitionEntropy μ b ≠ ∞)
    {u : Set X} (hu : ∀ᵐ x ∂μ, x ∈ u)
    (ho : ∀ x ∈ u, ∀ y ∈ u,
      futureLabel A.T.symm b y = futureLabel A.T.symm b x → y ∈ orbit V x) :
    TauCeti.measureEntropy μ A.T.symm = TauCeti.partitionEntropyRate μ A.T.symm b := by
  let a (x : X) (k : ℤ) := b ((A.T.symm.toEquiv ^ k) x)
  have hi (x y : X) : a (A.T.symm y) = a (A.T.symm x) ↔ a y = a x := by
    simp only [funext_iff, a, twoSidedLabel_shift]
    exact ⟨fun h k ↦ by simpa using h (k - 1), fun h k ↦ h (k + 1)⟩
  have hs : ∀ x ∈ u, ∀ y ∈ u, a y = a x → y ∈ orbit V x := by
    intro x hx y hy h
    apply ho x hx y hy
    apply funext
    intro n
    have he := congrFun h ((n + 1 : ℕ) : ℤ)
    simp only [a, zpow_natCast, Equiv.Perm.coe_pow] at he
    rw [futureLabel_apply, futureLabel_apply]
    exact he
  have he : MeasurableSpace.comap a inferInstance = ⨆ k : ℤ,
      mZ.comap (fun x ↦ b ((A.T.symm.toEquiv ^ k) x)) := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]
    rfl
  apply TauCeti.measureEntropy_eq_partitionEntropyRate_of_twoSidedGenerator
    A.T.symm A.preserving_symm hb hfin
  rw [← he]
  exact A.generating_of_orbit (measurable_twoSidedLabel A.T.symm hb) hi hu hs

/-- The two-sided itinerary generates if the future atoms lie on leaves. -/
theorem ExpandingAction.measureEntropy_eq_partitionEntropyRate (hb : Measurable b)
    (hfin : TauCeti.countablePartitionEntropy μ b ≠ ∞)
    (ho : ∀ᵐ x ∂μ, futureLabel A.T.symm b ⁻¹' {futureLabel A.T.symm b x} ⊆ orbit V x) :
    TauCeti.measureEntropy μ A.T.symm = TauCeti.partitionEntropyRate μ A.T.symm b := by
  let u := {x | futureLabel A.T.symm b ⁻¹' {futureLabel A.T.symm b x} ⊆ orbit V x}
  exact A.measureEntropy_eq_partitionEntropyRate_of_support hb hfin (u := u) ho
    (fun _ hx _ _ hy ↦ hx hy)

/-- The positive-time partition computes the Kolmogorov–Sinai entropy. -/
theorem ExpandingAction.conditionalLabelEntropy_future_eq_measureEntropy [Nonempty Z]
    (hb : Measurable b)
    (hfin : TauCeti.countablePartitionEntropy μ b ≠ ∞)
    (ho : ∀ᵐ x ∂μ, futureLabel A.T.symm b ⁻¹' {futureLabel A.T.symm b x} ⊆ orbit V x) :
    conditionalLabelEntropy μ (futureLabel A.T.symm b ∘ A.T) (futureLabel A.T.symm b) =
      TauCeti.measureEntropy μ A.T.symm := by
  rw [A.measureEntropy_eq_partitionEntropyRate hb hfin ho]
  exact (partitionEntropyRate_eq_conditionalLabelEntropy_futureLabel_comp_symm
    A.T.symm A.preserving_symm hb hfin).symm

/-- A finite-entropy observation with bounded future atoms and leaf
interiors gives an increasing subordinate partition of full entropy. -/
theorem ExpandingAction.exists_subordinate_of_future [Nonempty Z] (hb : Measurable b)
    (hfin : TauCeti.countablePartitionEntropy μ b ≠ ∞)
    (hk : ∀ᵐ x ∂μ, ∃ K : Set V, IsCompact K ∧
      futureLabel A.T.symm b ⁻¹' {futureLabel A.T.symm b x} ⊆
      (fun v : V ↦ v • x) '' K)
    (hu : ∀ᵐ x ∂μ, leafSet V (futureLabel A.T.symm b) x ∈ 𝓝 1) :
    ∃ η : SubordinatePartition G μ V (ℕ → Z), η.Increasing A.T ∧
      conditionalLabelEntropy μ (η.label ∘ A.T) η.label = TauCeti.measureEntropy μ A.T.symm := by
  let η : SubordinatePartition G μ V (ℕ → Z) :=
    by
      refine ⟨futureLabel A.T.symm b, measurable_futureLabel A.T.symm.measurable hb, ?_⟩
      filter_upwards [hk, hu] with x hx hux
      obtain ⟨U, hU, ho, h1⟩ := mem_nhds_iff.mp hux
      refine isSubordinateAt_iff.mpr ⟨hx, U, ho, h1, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact (mem_leafSet (v := v)).mp (hU hv)
  refine ⟨η, ?_, A.conditionalLabelEntropy_future_eq_measureEntropy hb hfin
    η.ae_atom_subset_orbit⟩
  rw [SubordinatePartition.increasing_iff]
  refine Filter.Eventually.of_forall fun x ↦ ?_
  exact (preimage_futureLabel_comp_symm_singleton A.T.symm b x).trans_subset
    Set.inter_subset_right

end TauCeti
