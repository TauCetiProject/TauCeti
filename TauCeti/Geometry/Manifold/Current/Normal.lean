/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.Boundary
public import TauCeti.Geometry.Manifold.Current.Dirac
public import TauCeti.Geometry.Manifold.Current.Mass

/-!
# Normal and locally normal currents on a Riemannian manifold

Let `M` be a smooth boundaryless manifold, Hausdorff and Lindelöf, with a Riemannian metric on
its tangent bundle. A `k`-current `T` on `M` (`TauCeti.Current I M k`) has a boundary
`∂T = T ∘ d` when `k = j + 1` (`TauCeti.Current.boundaryCLM`); the boundary of a `0`-current is
zero. The current `T` is

* *locally normal* (`TauCeti.Current.IsLocallyNormal`) if `T` and `∂T` both have locally finite
  mass (`TauCeti.Current.HasLocallyFiniteMass`), that is, satisfy order-zero comass bounds on the
  tests supported in each compact set;
* *normal* (`TauCeti.Current.IsNormal`) if `T` and `∂T` both have finite mass
  (`TauCeti.Current.mass`).

Neither notion includes a support condition: unlike Federer's normal currents, a normal current
here need not have compact support, and a current whose support is compact is normal exactly when
it is locally normal (`TauCeti.Current.isNormal_iff_isLocallyNormal_of_isCompact_dsupport`). Both
classes are real vector spaces (`TauCeti.Current.locallyNormalCurrentSubmodule`,
`TauCeti.Current.normalCurrentSubmodule`) stable under the boundary, since `∂∂ = 0`. Degree-zero
point currents are normal.

These are the manifold counterparts of `Distribution.IsLocallyNormal` and `Distribution.IsNormal`
on open subsets of a normed space (`TauCeti/Analysis/Distribution/Mass/Normal.lean`).

## Main declarations

* `TauCeti.Current.IsLocallyNormal`, `TauCeti.Current.IsNormal`: locally normal and normal
  currents.
* `TauCeti.Current.IsNormal.isLocallyNormal`: normal currents are locally normal.
* `TauCeti.Current.IsLocallyNormal.boundaryCLM`, `TauCeti.Current.IsNormal.boundaryCLM`: the
  boundary of a (locally) normal current is (locally) normal.
* `TauCeti.Current.isNormal_iff_isLocallyNormal_of_isCompact_dsupport`: for a current with
  compact support, normality is local normality.
* `TauCeti.Current.locallyNormalCurrentSubmodule`, `TauCeti.Current.normalCurrentSubmodule`: the
  subspaces of locally normal and normal `k`-currents.
* `TauCeti.Current.compactlySupportedNormalCurrentSubmodule`: the subspace of compactly supported
  normal `k`-currents.
* `TauCeti.Current.isNormal_dirac`: degree-zero point currents are normal.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7 (normal and locally normal currents).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §2.
-/

public section

open Bundle Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti

namespace Current

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [T2Space M] [LindelofSpace M] {k : ℕ}

section Defs

/-- A `k`-current `T` on `M` is *locally normal* if both `T` and its boundary `∂T = T ∘ d` have
locally finite mass. The boundary of a `0`-current is zero, so in degree zero this is local
finiteness of the mass of `T`. No support condition is imposed. -/
def IsLocallyNormal : {k : ℕ} → Current I M k → Prop
  | 0, T => HasLocallyFiniteMass T
  | _ + 1, T => HasLocallyFiniteMass T ∧ HasLocallyFiniteMass (boundaryCLM T)

/-- A `k`-current `T` on `M` is *normal* if both `T` and its boundary `∂T = T ∘ d` have finite
mass. The boundary of a `0`-current is zero, so in degree zero this is finiteness of the mass of
`T`. No support condition is imposed. -/
def IsNormal : {k : ℕ} → Current I M k → Prop
  | 0, T => mass T ≠ ⊤
  | _ + 1, T => mass T ≠ ⊤ ∧ mass (boundaryCLM T) ≠ ⊤

/-- A `0`-current is locally normal exactly when it has locally finite mass. -/
@[simp]
theorem isLocallyNormal_finZero_iff {T : Current I M 0} :
    IsLocallyNormal T ↔ HasLocallyFiniteMass T :=
  Iff.rfl

/-- A `(k + 1)`-current is locally normal exactly when it and its boundary have locally finite
mass. -/
theorem isLocallyNormal_succ_iff {T : Current I M (k + 1)} :
    IsLocallyNormal T ↔ HasLocallyFiniteMass T ∧ HasLocallyFiniteMass (boundaryCLM T) :=
  Iff.rfl

/-- A `0`-current is normal exactly when it has finite mass. -/
@[simp]
theorem isNormal_finZero_iff {T : Current I M 0} : IsNormal T ↔ mass T ≠ ⊤ :=
  Iff.rfl

/-- A `(k + 1)`-current is normal exactly when it and its boundary have finite mass. -/
theorem isNormal_succ_iff {T : Current I M (k + 1)} :
    IsNormal T ↔ mass T ≠ ⊤ ∧ mass (boundaryCLM T) ≠ ⊤ :=
  Iff.rfl

end Defs

section Basic

variable {T S : Current I M k}

/-- A locally normal current has locally finite mass. -/
theorem IsLocallyNormal.hasLocallyFiniteMass (hT : IsLocallyNormal T) :
    HasLocallyFiniteMass T := by
  cases k with
  | zero => exact hT
  | succ k => exact hT.1

/-- A normal current has finite mass. -/
theorem IsNormal.mass_ne_top (hT : IsNormal T) : mass T ≠ ⊤ := by
  cases k with
  | zero => exact hT
  | succ k => exact hT.1

/-- A normal current is locally normal. -/
theorem IsNormal.isLocallyNormal (hT : IsNormal T) : IsLocallyNormal T := by
  cases k with
  | zero => exact hasLocallyFiniteMass_of_mass_ne_top hT
  | succ k =>
    exact ⟨hasLocallyFiniteMass_of_mass_ne_top hT.1, hasLocallyFiniteMass_of_mass_ne_top hT.2⟩

/-- The zero current is locally normal. -/
@[simp]
theorem isLocallyNormal_zero : IsLocallyNormal (0 : Current I M k) := by
  cases k with
  | zero => exact hasLocallyFiniteMass_zero
  | succ k => exact ⟨hasLocallyFiniteMass_zero, by simp [hasLocallyFiniteMass_zero]⟩

/-- Locally normal currents are closed under addition. -/
theorem IsLocallyNormal.add (hT : IsLocallyNormal T) (hS : IsLocallyNormal S) :
    IsLocallyNormal (T + S) := by
  cases k with
  | zero => exact HasLocallyFiniteMass.add hT hS
  | succ k => exact ⟨hT.1.add hS.1, by simpa only [map_add] using hT.2.add hS.2⟩

/-- Locally normal currents are closed under real scalar multiplication. -/
theorem IsLocallyNormal.smul (hT : IsLocallyNormal T) (a : ℝ) : IsLocallyNormal (a • T) := by
  cases k with
  | zero => exact HasLocallyFiniteMass.smul hT a
  | succ k => exact ⟨hT.1.smul a, by simpa only [map_smul] using hT.2.smul a⟩

/-- Locally normal currents are closed under negation. -/
theorem IsLocallyNormal.neg (hT : IsLocallyNormal T) : IsLocallyNormal (-T) := by
  simpa using hT.smul (-1)

/-- Locally normal currents are closed under subtraction. -/
theorem IsLocallyNormal.sub (hT : IsLocallyNormal T) (hS : IsLocallyNormal S) :
    IsLocallyNormal (T - S) := by
  simpa only [sub_eq_add_neg] using hT.add hS.neg

/-- The zero current is normal. -/
@[simp]
theorem isNormal_zero : IsNormal (0 : Current I M k) := by
  cases k with
  | zero => exact mass_zero.trans_ne ENNReal.zero_ne_top
  | succ k => exact ⟨mass_zero.trans_ne ENNReal.zero_ne_top, by simp [mass_zero]⟩

/-- A `k`-current is normal when `k` exceeds the dimension. -/
theorem isNormal_of_finrank_lt (h : Module.finrank ℝ E < k) (T : Current I M k) : IsNormal T := by
  rw [eq_zero_of_finrank_lt h T]
  exact isNormal_zero

/-- Normal currents are closed under addition. -/
theorem IsNormal.add (hT : IsNormal T) (hS : IsNormal S) : IsNormal (T + S) := by
  cases k with
  | zero => exact mass_add_ne_top hT hS
  | succ k =>
    exact ⟨mass_add_ne_top hT.1 hS.1, by simpa only [map_add] using mass_add_ne_top hT.2 hS.2⟩

/-- Normal currents are closed under real scalar multiplication. -/
theorem IsNormal.smul (hT : IsNormal T) (a : ℝ) : IsNormal (a • T) := by
  cases k with
  | zero => exact mass_smul_ne_top hT a
  | succ k =>
    exact ⟨mass_smul_ne_top hT.1 a, by simpa only [map_smul] using mass_smul_ne_top hT.2 a⟩

/-- Normal currents are closed under negation. -/
theorem IsNormal.neg (hT : IsNormal T) : IsNormal (-T) := by
  simpa using hT.smul (-1)

/-- Normal currents are closed under subtraction. -/
theorem IsNormal.sub (hT : IsNormal T) (hS : IsNormal S) : IsNormal (T - S) := by
  simpa only [sub_eq_add_neg] using hT.add hS.neg

end Basic

section Boundary

/-- The boundary of a locally normal current is locally normal, since `∂∂ = 0`. -/
theorem IsLocallyNormal.boundaryCLM {T : Current I M (k + 1)} (hT : IsLocallyNormal T) :
    IsLocallyNormal (Current.boundaryCLM T) := by
  cases k with
  | zero => exact hT.2
  | succ k =>
    exact ⟨hT.2, by simpa only [boundaryCLM_boundaryCLM] using hasLocallyFiniteMass_zero⟩

/-- The boundary of a normal current is normal, since `∂∂ = 0`. -/
theorem IsNormal.boundaryCLM {T : Current I M (k + 1)} (hT : IsNormal T) :
    IsNormal (Current.boundaryCLM T) := by
  cases k with
  | zero => exact hT.2
  | succ k => exact ⟨hT.2, by simp [boundaryCLM_boundaryCLM, mass_zero]⟩

end Boundary

section CompactSupport

variable {T : Current I M k}

/-- A locally normal current with compact support is normal. -/
theorem IsLocallyNormal.isNormal (hT : IsLocallyNormal T)
    (hc : IsCompact (BundleTest.dsupport T)) : IsNormal T := by
  cases k with
  | zero => exact (hasLocallyFiniteMass_iff_mass_ne_top_of_isCompact_dsupport hc).1 hT
  | succ k =>
    have hc' : IsCompact (BundleTest.dsupport (Current.boundaryCLM T)) :=
      hc.of_isClosed_subset (BundleTest.isClosed_dsupport _) (dsupport_boundaryCLM_subset T)
    exact ⟨(hasLocallyFiniteMass_iff_mass_ne_top_of_isCompact_dsupport hc).1 hT.1,
      (hasLocallyFiniteMass_iff_mass_ne_top_of_isCompact_dsupport hc').1 hT.2⟩

/-- For a current with compact support, normality is local normality. -/
theorem isNormal_iff_isLocallyNormal_of_isCompact_dsupport
    (hc : IsCompact (BundleTest.dsupport T)) : IsNormal T ↔ IsLocallyNormal T :=
  ⟨IsNormal.isLocallyNormal, fun hT ↦ hT.isNormal hc⟩

end CompactSupport

section Submodules

variable (I M k)

/-- The real vector space of locally normal `k`-currents on `M`. -/
def locallyNormalCurrentSubmodule : Submodule ℝ (Current I M k) where
  carrier := {T | IsLocallyNormal T}
  add_mem' hT hS := IsLocallyNormal.add hT hS
  zero_mem' := isLocallyNormal_zero
  smul_mem' a _ hT := IsLocallyNormal.smul hT a

/-- The real vector space of normal `k`-currents on `M`. -/
def normalCurrentSubmodule : Submodule ℝ (Current I M k) where
  carrier := {T | IsNormal T}
  add_mem' hT hS := IsNormal.add hT hS
  zero_mem' := isNormal_zero
  smul_mem' a _ hT := IsNormal.smul hT a

variable {I M k}

/-- Membership in `TauCeti.Current.locallyNormalCurrentSubmodule`. -/
@[simp]
theorem mem_locallyNormalCurrentSubmodule {T : Current I M k} :
    T ∈ locallyNormalCurrentSubmodule I M k ↔ IsLocallyNormal T :=
  Iff.rfl

/-- Membership in `TauCeti.Current.normalCurrentSubmodule`. -/
@[simp]
theorem mem_normalCurrentSubmodule {T : Current I M k} :
    T ∈ normalCurrentSubmodule I M k ↔ IsNormal T :=
  Iff.rfl

/-- Normal currents are locally normal. -/
theorem normalCurrentSubmodule_le_locallyNormalCurrentSubmodule :
    normalCurrentSubmodule I M k ≤ locallyNormalCurrentSubmodule I M k :=
  fun _ hT ↦ IsNormal.isLocallyNormal hT

/-- The boundary maps locally normal `(k + 1)`-currents into locally normal `k`-currents. -/
theorem map_boundaryCLM_locallyNormalCurrentSubmodule_le :
    (locallyNormalCurrentSubmodule I M (k + 1)).map
        (boundaryCLM : Current I M (k + 1) →L[ℝ] _).toLinearMap ≤
      locallyNormalCurrentSubmodule I M k := by
  rintro _ ⟨T, hT, rfl⟩
  exact IsLocallyNormal.boundaryCLM hT

/-- The boundary maps normal `(k + 1)`-currents into normal `k`-currents. -/
theorem map_boundaryCLM_normalCurrentSubmodule_le :
    (normalCurrentSubmodule I M (k + 1)).map
        (boundaryCLM : Current I M (k + 1) →L[ℝ] _).toLinearMap ≤
      normalCurrentSubmodule I M k := by
  rintro _ ⟨T, hT, rfl⟩
  exact IsNormal.boundaryCLM hT

end Submodules

section CompactlySupported

variable (I M k)

/-- The real vector space of normal `k`-currents on `M` with compact support. -/
def compactlySupportedNormalCurrentSubmodule : Submodule ℝ (Current I M k) where
  carrier := {T | IsNormal T ∧ IsCompact (BundleTest.dsupport T)}
  add_mem' {T S} hT hS := ⟨hT.1.add hS.1, (hT.2.union hS.2).of_isClosed_subset
    (BundleTest.isClosed_dsupport _) (BundleTest.dsupport_add_subset T S)⟩
  zero_mem' := ⟨isNormal_zero, by simp [BundleTest.dsupport_zero]⟩
  smul_mem' a T hT := ⟨hT.1.smul a, hT.2.of_isClosed_subset (BundleTest.isClosed_dsupport _)
    (BundleTest.dsupport_smul_subset a T)⟩

variable {I M k} {T : Current I M k}

/-- Membership in `TauCeti.Current.compactlySupportedNormalCurrentSubmodule`. -/
@[simp]
theorem mem_compactlySupportedNormalCurrentSubmodule :
    T ∈ compactlySupportedNormalCurrentSubmodule I M k ↔
      IsNormal T ∧ IsCompact (BundleTest.dsupport T) :=
  Iff.rfl

/-- A current with compact support is a compactly supported normal current exactly when it is
locally normal. -/
theorem mem_compactlySupportedNormalCurrentSubmodule_iff_isLocallyNormal :
    T ∈ compactlySupportedNormalCurrentSubmodule I M k ↔
      IsLocallyNormal T ∧ IsCompact (BundleTest.dsupport T) :=
  ⟨fun h ↦ ⟨h.1.isLocallyNormal, h.2⟩, fun h ↦ ⟨h.1.isNormal h.2, h.2⟩⟩

/-- Compactly supported normal currents are normal. -/
theorem compactlySupportedNormalCurrentSubmodule_le_normalCurrentSubmodule :
    compactlySupportedNormalCurrentSubmodule I M k ≤ normalCurrentSubmodule I M k :=
  fun _ hT ↦ mem_normalCurrentSubmodule.2 hT.1

/-- The boundary maps compactly supported normal `(k + 1)`-currents into compactly supported
normal `k`-currents. -/
theorem map_boundaryCLM_compactlySupportedNormalCurrentSubmodule_le :
    (compactlySupportedNormalCurrentSubmodule I M (k + 1)).map
        (boundaryCLM : Current I M (k + 1) →L[ℝ] _).toLinearMap ≤
      compactlySupportedNormalCurrentSubmodule I M k := by
  rintro _ ⟨T, hT, rfl⟩
  exact ⟨hT.1.boundaryCLM, hT.2.of_isClosed_subset (BundleTest.isClosed_dsupport _)
    (dsupport_boundaryCLM_subset T)⟩

end CompactlySupported

/-- Degree-zero point currents are normal: `δ_x` has mass at most one. -/
theorem isNormal_dirac (x : M) : IsNormal (dirac (I := I) x) :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (mass_dirac_le_one x)

/-- Degree-zero point currents are locally normal. -/
theorem isLocallyNormal_dirac (x : M) : IsLocallyNormal (dirac (I := I) x) :=
  (isNormal_dirac x).isLocallyNormal

end Current

end TauCeti
