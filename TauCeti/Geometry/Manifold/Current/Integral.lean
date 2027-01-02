/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integral.Basic
public import TauCeti.Geometry.Manifold.Current.IntegerRectifiable
public import TauCeti.Geometry.Manifold.Current.Normal

/-!
# Locally integral and integral currents on a manifold

Let `M` be a smooth manifold without boundary, Hausdorff and Lindelöf. A `k`-current `T` on `M` is
*locally integral* (`TauCeti.Current.IsLocallyIntegral`) if `T` and its boundary `∂T` are both
integer-rectifiable (`TauCeti.Current.IsIntegerRectifiable`). In degree zero the boundary is zero,
so this is integer rectifiability of `T`. No metric is needed.

For a Riemannian metric on `M`, an *integral current* (`TauCeti.Current.IsIntegralCurrent`) is a
locally integral current that is normal, that is, `T` and `∂T` have finite mass. As in the Euclidean
case no support condition is imposed; Federer's integral currents, which have compact support, are
the *compactly supported integral currents*
(`TauCeti.Current.IsCompactlySupportedIntegralCurrent`). A locally integral current is locally
normal for every continuous Riemannian metric, so with compact support it is integral
(`TauCeti.Current.IsLocallyIntegral.isCompactlySupportedIntegralCurrent`).

The three classes are additive subgroups of the currents and are preserved by the boundary. On an
open subset of the model space they agree with the Euclidean classes
`Distribution.IsLocallyIntegral`, `Distribution.IsIntegralCurrent` and
`Distribution.IsCompactlySupportedIntegralCurrent`.

## Main declarations

* `TauCeti.Current.IsLocallyIntegral`, `TauCeti.Current.IsIntegralCurrent`,
  `TauCeti.Current.IsCompactlySupportedIntegralCurrent`: the three classes of currents.
* `TauCeti.Current.locallyIntegralCurrents`, `TauCeti.Current.integralCurrents`,
  `TauCeti.Current.compactlySupportedIntegralCurrents`: their additive groups.
* `TauCeti.Current.IsLocallyIntegral.boundaryCLM`, `TauCeti.Current.IsIntegralCurrent.boundaryCLM`,
  `TauCeti.Current.IsCompactlySupportedIntegralCurrent.boundaryCLM`: boundary preservation.
* `TauCeti.Current.isLocallyIntegral_euclideanEquiv_iff`,
  `TauCeti.Current.isIntegralCurrent_euclideanEquiv_iff`,
  `TauCeti.Current.isCompactlySupportedIntegralCurrent_euclideanEquiv_iff`: agreement with the
  Euclidean notions.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.24 (integral currents).
* H. Federer and W. H. Fleming, *Normal and integral currents*, Ann. of Math. **72** (1960),
  458–520.
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §3.
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff Distributions Topology

namespace TauCeti.Current

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [LindelofSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

section LocallyIntegral

/-- A `k`-current `T` on a manifold without boundary is **locally integral** if `T` and its
boundary are both integer-rectifiable. The boundary of a `0`-current is zero, so in degree zero this
is integer rectifiability of `T`. -/
def IsLocallyIntegral : {k : ℕ} → Current I M k → Prop
  | 0, T => IsIntegerRectifiable T
  | _ + 1, T => IsIntegerRectifiable T ∧ IsIntegerRectifiable (boundaryCLM T)

/-- In degree zero, locally integral currents are the integer-rectifiable ones. -/
@[simp]
theorem isLocallyIntegral_finZero_iff {T : Current I M 0} :
    IsLocallyIntegral T ↔ IsIntegerRectifiable T :=
  Iff.rfl

/-- Unfolds `TauCeti.Current.IsLocallyIntegral` in positive degree. -/
theorem isLocallyIntegral_succ_iff {T : Current I M (k + 1)} :
    IsLocallyIntegral T ↔ IsIntegerRectifiable T ∧ IsIntegerRectifiable (boundaryCLM T) :=
  Iff.rfl

variable {T S : Current I M k}

/-- A locally integral current is integer-rectifiable. -/
theorem IsLocallyIntegral.isIntegerRectifiable (hT : IsLocallyIntegral T) :
    IsIntegerRectifiable T := by
  cases k with
  | zero => exact hT
  | succ k => exact hT.1

/-- The zero current is locally integral. -/
@[simp]
theorem isLocallyIntegral_zero : IsLocallyIntegral (0 : Current I M k) := by
  cases k with
  | zero => exact isIntegerRectifiable_zero
  | succ k => exact ⟨isIntegerRectifiable_zero, by rw [map_zero]; exact isIntegerRectifiable_zero⟩

/-- The sum of two locally integral currents is locally integral. -/
theorem IsLocallyIntegral.add (hT : IsLocallyIntegral T) (hS : IsLocallyIntegral S) :
    IsLocallyIntegral (T + S) := by
  cases k with
  | zero => exact IsIntegerRectifiable.add hT hS
  | succ k => exact ⟨hT.1.add hS.1, by rw [map_add]; exact hT.2.add hS.2⟩

/-- The opposite of a locally integral current is locally integral. -/
theorem IsLocallyIntegral.neg (hT : IsLocallyIntegral T) : IsLocallyIntegral (-T) := by
  cases k with
  | zero => exact IsIntegerRectifiable.neg hT
  | succ k => exact ⟨hT.1.neg, by rw [map_neg]; exact hT.2.neg⟩

variable (I M k) in
/-- The **locally integral currents** of degree `k` on `M`, an additive subgroup of the currents. -/
def locallyIntegralCurrents : AddSubgroup (Current I M k) where
  carrier := {T | IsLocallyIntegral T}
  zero_mem' := isLocallyIntegral_zero
  add_mem' := IsLocallyIntegral.add
  neg_mem' := IsLocallyIntegral.neg

/-- Membership in `TauCeti.Current.locallyIntegralCurrents`. -/
@[simp]
theorem mem_locallyIntegralCurrents : T ∈ locallyIntegralCurrents I M k ↔ IsLocallyIntegral T :=
  Iff.rfl

/-- The difference of two locally integral currents is locally integral. -/
theorem IsLocallyIntegral.sub (hT : IsLocallyIntegral T) (hS : IsLocallyIntegral S) :
    IsLocallyIntegral (T - S) :=
  (locallyIntegralCurrents I M k).sub_mem hT hS

/-- An integer multiple of a locally integral current is locally integral. -/
theorem IsLocallyIntegral.zsmul (hT : IsLocallyIntegral T) (m : ℤ) : IsLocallyIntegral (m • T) :=
  (locallyIntegralCurrents I M k).zsmul_mem hT m

/-- Locally integral currents are integer-rectifiable, as an inclusion of additive groups. -/
theorem locallyIntegralCurrents_le_integerRectifiableCurrents :
    locallyIntegralCurrents I M k ≤ integerRectifiableCurrents I M k :=
  fun _ hT ↦ mem_integerRectifiableCurrents.2 (IsLocallyIntegral.isIntegerRectifiable hT)

/-- The boundary of a locally integral current is locally integral. -/
theorem IsLocallyIntegral.boundaryCLM {T : Current I M (k + 1)} (hT : IsLocallyIntegral T) :
    IsLocallyIntegral (Current.boundaryCLM T) := by
  cases k with
  | zero => exact hT.2
  | succ k => exact ⟨hT.2, by rw [boundaryCLM_boundaryCLM]; exact isIntegerRectifiable_zero⟩

/-- On a nonempty open subset `Ω` of the model space, a current is locally integral exactly when the
Euclidean current on `Ω` it corresponds to is. -/
@[simp]
theorem isLocallyIntegral_euclideanEquiv_iff (Ω : Opens E) [Nonempty Ω]
    (T : Current 𝓘(ℝ, E) Ω k) :
    Distribution.IsLocallyIntegral (euclideanEquiv Ω k T) ↔ IsLocallyIntegral T := by
  cases k with
  | zero =>
    rw [Distribution.isLocallyIntegral_finZero_iff, isLocallyIntegral_finZero_iff,
      isIntegerRectifiable_euclideanEquiv_iff]
  | succ k =>
    rw [Distribution.isLocallyIntegral_succ_iff, isLocallyIntegral_succ_iff,
      ← euclideanEquiv_boundaryCLM, isIntegerRectifiable_euclideanEquiv_iff,
      isIntegerRectifiable_euclideanEquiv_iff]

end LocallyIntegral

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section Integral

/-- A current on a Riemannian manifold without boundary is an **integral current** if it is locally
integral and normal: it and its boundary are integer-rectifiable and have finite mass. No support
condition is imposed. -/
def IsIntegralCurrent (T : Current I M k) : Prop :=
  IsLocallyIntegral T ∧ IsNormal T

/-- An integral current is **compactly supported** if its support is compact. These are the integral
currents of Federer. -/
def IsCompactlySupportedIntegralCurrent (T : Current I M k) : Prop :=
  IsIntegralCurrent T ∧ IsCompact (BundleTest.dsupport T)

variable {T S : Current I M k}

/-- Unfolds `TauCeti.Current.IsIntegralCurrent`. -/
theorem isIntegralCurrent_iff : IsIntegralCurrent T ↔ IsLocallyIntegral T ∧ IsNormal T :=
  Iff.rfl

/-- Unfolds `TauCeti.Current.IsCompactlySupportedIntegralCurrent`. -/
theorem isCompactlySupportedIntegralCurrent_iff :
    IsCompactlySupportedIntegralCurrent T ↔
      IsIntegralCurrent T ∧ IsCompact (BundleTest.dsupport T) :=
  Iff.rfl

/-- An integral current is locally integral. -/
theorem IsIntegralCurrent.isLocallyIntegral (hT : IsIntegralCurrent T) : IsLocallyIntegral T :=
  hT.1

/-- An integral current is normal. -/
theorem IsIntegralCurrent.isNormal (hT : IsIntegralCurrent T) : IsNormal T :=
  hT.2

/-- A compactly supported integral current is integral. -/
theorem IsCompactlySupportedIntegralCurrent.isIntegralCurrent
    (hT : IsCompactlySupportedIntegralCurrent T) : IsIntegralCurrent T :=
  hT.1

/-- A compactly supported integral current has compact support. -/
theorem IsCompactlySupportedIntegralCurrent.isCompact_dsupport
    (hT : IsCompactlySupportedIntegralCurrent T) : IsCompact (BundleTest.dsupport T) :=
  hT.2

/-- A locally integral current is locally normal for every continuous Riemannian metric. -/
theorem IsLocallyIntegral.isLocallyNormal
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (hT : IsLocallyIntegral T) :
    IsLocallyNormal T := by
  cases k with
  | zero => exact isLocallyNormal_finZero_iff.2 hT.isIntegerRectifiable.hasLocallyFiniteMass
  | succ k =>
    exact isLocallyNormal_succ_iff.2 ⟨hT.1.hasLocallyFiniteMass, hT.2.hasLocallyFiniteMass⟩

/-- **A locally integral current with compact support is an integral current.** -/
theorem IsLocallyIntegral.isCompactlySupportedIntegralCurrent
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (hT : IsLocallyIntegral T)
    (hc : IsCompact (BundleTest.dsupport T)) : IsCompactlySupportedIntegralCurrent T :=
  ⟨⟨hT, hT.isLocallyNormal.isNormal hc⟩, hc⟩

/-- For a current with compact support on a manifold with a continuous Riemannian metric, being
integral is being locally integral. -/
theorem isCompactlySupportedIntegralCurrent_iff_isLocallyIntegral_of_isCompact_dsupport
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hc : IsCompact (BundleTest.dsupport T)) :
    IsCompactlySupportedIntegralCurrent T ↔ IsLocallyIntegral T :=
  ⟨fun hT ↦ hT.isIntegralCurrent.isLocallyIntegral,
    fun hT ↦ hT.isCompactlySupportedIntegralCurrent hc⟩

/-- The zero current is integral. -/
@[simp]
theorem isIntegralCurrent_zero : IsIntegralCurrent (0 : Current I M k) :=
  ⟨isLocallyIntegral_zero, isNormal_zero⟩

/-- The sum of two integral currents is integral. -/
theorem IsIntegralCurrent.add (hT : IsIntegralCurrent T) (hS : IsIntegralCurrent S) :
    IsIntegralCurrent (T + S) :=
  ⟨hT.1.add hS.1, hT.2.add hS.2⟩

/-- The opposite of an integral current is integral. -/
theorem IsIntegralCurrent.neg (hT : IsIntegralCurrent T) : IsIntegralCurrent (-T) :=
  ⟨hT.1.neg, hT.2.neg⟩

variable (I M k) in
/-- The **integral currents** of degree `k` on `M`, an additive subgroup of the currents. -/
def integralCurrents : AddSubgroup (Current I M k) where
  carrier := {T | IsIntegralCurrent T}
  zero_mem' := isIntegralCurrent_zero
  add_mem' := IsIntegralCurrent.add
  neg_mem' := IsIntegralCurrent.neg

/-- Membership in `TauCeti.Current.integralCurrents`. -/
@[simp]
theorem mem_integralCurrents : T ∈ integralCurrents I M k ↔ IsIntegralCurrent T :=
  Iff.rfl

/-- The difference of two integral currents is integral. -/
theorem IsIntegralCurrent.sub (hT : IsIntegralCurrent T) (hS : IsIntegralCurrent S) :
    IsIntegralCurrent (T - S) :=
  (integralCurrents I M k).sub_mem hT hS

/-- An integer multiple of an integral current is integral. -/
theorem IsIntegralCurrent.zsmul (hT : IsIntegralCurrent T) (m : ℤ) : IsIntegralCurrent (m • T) :=
  (integralCurrents I M k).zsmul_mem hT m

/-- The zero current is a compactly supported integral current. -/
@[simp]
theorem isCompactlySupportedIntegralCurrent_zero :
    IsCompactlySupportedIntegralCurrent (0 : Current I M k) :=
  ⟨isIntegralCurrent_zero, by rw [dsupport_zero]; exact isCompact_empty⟩

variable (I M k) in
/-- The **compactly supported integral currents** of degree `k` on `M`, an additive subgroup of the
currents. -/
def compactlySupportedIntegralCurrents : AddSubgroup (Current I M k) where
  carrier := {T | IsCompactlySupportedIntegralCurrent T}
  zero_mem' := isCompactlySupportedIntegralCurrent_zero
  add_mem' {T S} hT hS := ⟨hT.1.add hS.1, (hT.2.union hS.2).of_isClosed_subset
    (BundleTest.isClosed_dsupport _) (dsupport_add_subset T S)⟩
  neg_mem' {T} hT := ⟨hT.1.neg, by rw [dsupport_neg]; exact hT.2⟩

/-- Membership in `TauCeti.Current.compactlySupportedIntegralCurrents`. -/
@[simp]
theorem mem_compactlySupportedIntegralCurrents :
    T ∈ compactlySupportedIntegralCurrents I M k ↔ IsCompactlySupportedIntegralCurrent T :=
  Iff.rfl

/-- The sum of two compactly supported integral currents is one. -/
theorem IsCompactlySupportedIntegralCurrent.add (hT : IsCompactlySupportedIntegralCurrent T)
    (hS : IsCompactlySupportedIntegralCurrent S) : IsCompactlySupportedIntegralCurrent (T + S) :=
  (compactlySupportedIntegralCurrents I M k).add_mem hT hS

/-- The opposite of a compactly supported integral current is one. -/
theorem IsCompactlySupportedIntegralCurrent.neg (hT : IsCompactlySupportedIntegralCurrent T) :
    IsCompactlySupportedIntegralCurrent (-T) :=
  (compactlySupportedIntegralCurrents I M k).neg_mem hT

/-- The difference of two compactly supported integral currents is one. -/
theorem IsCompactlySupportedIntegralCurrent.sub (hT : IsCompactlySupportedIntegralCurrent T)
    (hS : IsCompactlySupportedIntegralCurrent S) : IsCompactlySupportedIntegralCurrent (T - S) :=
  (compactlySupportedIntegralCurrents I M k).sub_mem hT hS

/-- An integer multiple of a compactly supported integral current is one. -/
theorem IsCompactlySupportedIntegralCurrent.zsmul
    (hT : IsCompactlySupportedIntegralCurrent T) (m : ℤ) :
    IsCompactlySupportedIntegralCurrent (m • T) :=
  (compactlySupportedIntegralCurrents I M k).zsmul_mem hT m

/-- Compactly supported integral currents are integral, as an inclusion of additive groups. -/
theorem compactlySupportedIntegralCurrents_le_integralCurrents :
    compactlySupportedIntegralCurrents I M k ≤ integralCurrents I M k :=
  fun _ hT ↦ IsCompactlySupportedIntegralCurrent.isIntegralCurrent hT

/-- Integral currents are locally integral, as an inclusion of additive groups. -/
theorem integralCurrents_le_locallyIntegralCurrents :
    integralCurrents I M k ≤ locallyIntegralCurrents I M k :=
  fun _ hT ↦ IsIntegralCurrent.isLocallyIntegral hT

/-- The boundary of an integral current is integral. -/
theorem IsIntegralCurrent.boundaryCLM {T : Current I M (k + 1)} (hT : IsIntegralCurrent T) :
    IsIntegralCurrent (Current.boundaryCLM T) :=
  ⟨hT.1.boundaryCLM, hT.2.boundaryCLM⟩

/-- The boundary of a compactly supported integral current is one. -/
theorem IsCompactlySupportedIntegralCurrent.boundaryCLM {T : Current I M (k + 1)}
    (hT : IsCompactlySupportedIntegralCurrent T) :
    IsCompactlySupportedIntegralCurrent (Current.boundaryCLM T) :=
  ⟨hT.1.boundaryCLM, hT.2.of_isClosed_subset (BundleTest.isClosed_dsupport _)
    (dsupport_boundaryCLM_subset T)⟩

end Integral

section Euclidean

variable (Ω : Opens E) [Nonempty Ω]

/-- On a nonempty open subset `Ω` of the model space with the Euclidean metric, a current is
integral exactly when the Euclidean current on `Ω` it corresponds to is. -/
@[simp]
theorem isIntegralCurrent_euclideanEquiv_iff (T : Current 𝓘(ℝ, E) Ω k) :
    Distribution.IsIntegralCurrent (euclideanEquiv Ω k T) ↔ IsIntegralCurrent T := by
  rw [Distribution.isIntegralCurrent_iff, isIntegralCurrent_iff,
    isLocallyIntegral_euclideanEquiv_iff, isNormal_euclideanEquiv_iff]

/-- On a nonempty open subset `Ω` of the model space with the Euclidean metric, a current is a
compactly supported integral current exactly when the Euclidean current on `Ω` it corresponds to
is. -/
@[simp]
theorem isCompactlySupportedIntegralCurrent_euclideanEquiv_iff (T : Current 𝓘(ℝ, E) Ω k) :
    Distribution.IsCompactlySupportedIntegralCurrent (euclideanEquiv Ω k T) ↔
      IsCompactlySupportedIntegralCurrent T := by
  rw [Distribution.isCompactlySupportedIntegralCurrent_iff, isCompactlySupportedIntegralCurrent_iff,
    isIntegralCurrent_euclideanEquiv_iff, ← preimage_dsupport_euclideanEquiv]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hc, hΩ⟩ ↦ ?_, fun hc ↦ ?_⟩
  · refine Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    rwa [image_preimage_eq_of_subset fun y hy ↦ ⟨⟨y, hΩ hy⟩, rfl⟩]
  · -- The Euclidean current vanishes off the image `K` of the support, so its support is `K`.
    have hK := hc.image (continuous_subtypeVal (p := (· ∈ Ω)))
    have hvan : Distribution.IsVanishingOn (euclideanEquiv Ω k T)
        (Subtype.val ''
          (Subtype.val ⁻¹' Distribution.dsupport (euclideanEquiv Ω k T) : Set Ω))ᶜ := by
      rw [isVanishingOn_euclideanEquiv_iff, preimage_compl,
        preimage_image_eq _ Subtype.val_injective, preimage_dsupport_euclideanEquiv]
      exact BundleTest.isVanishingOn_compl_dsupport T
    have hsub := hvan.dsupport_subset hK.isClosed
    exact ⟨hK.of_isClosed_subset Distribution.isClosed_dsupport hsub,
      hsub.trans (Subtype.coe_image_subset _ _)⟩

end Euclidean

end TauCeti.Current
