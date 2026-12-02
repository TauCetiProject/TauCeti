/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import TauCeti.RingTheory.Perfect.Basic

/-!
# Near-zero submodules and radical near-zero ideals

Let `A` be a commutative ring, `I` an ideal of `A`, and `φ : ∀ i, A →+* B i` a family of ring
homomorphisms. For any family of `S`-submodules `κ i` of an `S`-module `X`, the *near-zero
submodule* `TauCeti.nearZeros I φ κ` consists of those `x : X` for which there exists `a ∈ I`
such that `x ∈ κ i` whenever `φ i (1 - a)` is a unit. Geometrically, `φ i (1 - a)` being a unit
means `Spec (B i)` lands in the basic open neighbourhood `D(1 - a)` of `V(I)` in `Spec A`. Closure
under addition follows from `1 - (a + (1 - a) * b) = (1 - a) * (1 - b)`.

When `κ i = RingHom.ker (ψ i)` for ring homomorphisms `ψ i : R →+* C i` into reduced semirings,
`TauCeti.nearZeros I φ (fun i ↦ RingHom.ker (ψ i))` is a radical ideal of `R`; if `R` is a perfect
ring of exponential characteristic `p`, the quotient by this ideal is again perfect. By right
exactness of tensor products, the kernel of right tensoring with the quotient map lands inside the
near-zero submodule of the tensored kernels.

## Main definitions

* `TauCeti.nearZeros`: the submodule of elements lying in `κ i` whenever `φ i (1 - a)` is a unit
  for some `a ∈ I`.

## Main results

* `TauCeti.mem_nearZeros`, `TauCeti.nearZeros_mono`, `TauCeti.iInf_le_nearZeros`,
  `TauCeti.restrictScalars_nearZeros`: membership, monotonicity, infimum bound, and scalar
  restriction for `nearZeros`.
* `TauCeti.nearZeros_le_of_le_ker`: if `I ≤ RingHom.ker (φ i)`, then `nearZeros I φ κ ≤ κ i`.
* `TauCeti.isRadical_nearZeros_ker`: for homomorphisms `ψ i` into reduced semirings, the near-zero
  ideal of their kernels is radical.
* `TauCeti.perfectRing_quotient_nearZeros_ker`: the quotient of a perfect ring of exponential
  characteristic `p` by the near-zero ideal of kernels into reduced semirings is perfect.
* `TauCeti.ker_rTensor_mkQ_nearZeros_le`, `TauCeti.ker_rTensor_mkₐ_nearZeros_le`: compatibility
  of near-zero kernels with right tensoring.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` (`New.Variety.PadicTest.nearZeros`,
`New.Variety.PadicTest.tiltNearZeros`, `New.Variety.PadicTest.perfectRing_quotient_tiltNearZeros`,
`New.Variety.PadicTest.mem_nearZeros_of_rTensor_eq_zero`).
-/

public section

namespace TauCeti

variable {A : Type*} [CommRing A] {ι : Sort*} {B : ι → Type*} [∀ i, Semiring (B i)]

section Basic

variable {S X : Type*} [Semiring S] [AddCommMonoid X] [Module S X]

/-- Given an ideal `I` of a commutative ring `A`, ring homomorphisms `φ : ∀ i, A →+* B i`, and
`S`-submodules `κ i` of `X`, the *near-zero submodule* consists of all `x : X` for which there
exists `a ∈ I` such that `x ∈ κ i` whenever `φ i (1 - a)` is a unit. -/
def nearZeros (I : Ideal A) (φ : ∀ i : ι, A →+* B i) (κ : ι → Submodule S X) : Submodule S X where
  carrier := {x : X | ∃ a ∈ I, ∀ i, IsUnit (φ i (1 - a)) → x ∈ κ i}
  zero_mem' := ⟨0, I.zero_mem, fun i _ ↦ (κ i).zero_mem⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a + (1 - a) * b, I.add_mem ha (I.mul_mem_left _ hb), fun i hi ↦ ?_⟩
    rw [← sub_sub, ← mul_one_sub, map_mul,
      ((Commute.all (1 - a) (1 - b)).map (φ i)).isUnit_mul_iff] at hi
    exact (κ i).add_mem (hx i hi.left) (hy i hi.right)
  smul_mem' s x := fun ⟨a, ha, hx⟩ ↦ ⟨a, ha, fun i hi ↦ (κ i).smul_mem s (hx i hi)⟩

@[simp]
theorem mem_nearZeros {I : Ideal A} {φ : ∀ i : ι, A →+* B i} {κ : ι → Submodule S X} {x : X} :
    x ∈ nearZeros I φ κ ↔ ∃ a ∈ I, ∀ i, IsUnit (φ i (1 - a)) → x ∈ κ i :=
  Iff.rfl

/-- `nearZeros` is monotone in both the ideal `I` and the submodule family `κ`. -/
theorem nearZeros_mono {I I' : Ideal A} {φ : ∀ i : ι, A →+* B i} {κ κ' : ι → Submodule S X}
    (hI : I ≤ I') (hκ : ∀ i, κ i ≤ κ' i) : nearZeros I φ κ ≤ nearZeros I' φ κ' :=
  fun _ ⟨a, ha, hx⟩ ↦ ⟨a, hI ha, fun i hi ↦ hκ i (hx i hi)⟩

/-- Every element in the intersection of all `κ i` lies in `nearZeros I φ κ`. -/
theorem iInf_le_nearZeros (I : Ideal A) (φ : ∀ i : ι, A →+* B i) (κ : ι → Submodule S X) :
    ⨅ i, κ i ≤ nearZeros I φ κ :=
  fun _ hx ↦ ⟨0, I.zero_mem, fun i _ ↦ iInf_le κ i hx⟩

/-- If `φ i` vanishes on `I`, then `nearZeros I φ κ ≤ κ i`. -/
theorem nearZeros_le_of_le_ker {I : Ideal A} {φ : ∀ i : ι, A →+* B i} {κ : ι → Submodule S X}
    {i : ι} (hi : I ≤ RingHom.ker (φ i)) : nearZeros I φ κ ≤ κ i := by
  rintro x ⟨a, ha, hx⟩
  have h1 : φ i (1 - a) = 1 := by
    have hadd : φ i (1 - a) + φ i a = φ i 1 := by rw [← map_add, sub_add_cancel]
    rwa [RingHom.mem_ker.mp (hi ha), add_zero, map_one] at hadd
  exact hx i (h1.symm ▸ isUnit_one)

/-- Restricting scalars commutes with `nearZeros`. -/
@[simp]
theorem restrictScalars_nearZeros (R : Type*) [Semiring R] [Module R X] [SMul R S]
    [IsScalarTower R S X] (I : Ideal A) (φ : ∀ i : ι, A →+* B i) (κ : ι → Submodule S X) :
    (nearZeros I φ κ).restrictScalars R = nearZeros I φ fun i ↦ (κ i).restrictScalars R := by
  ext x
  simp

end Basic

section Ideal

/-- For ring homomorphisms `ψ i : R →+* C i` into reduced semirings, the near-zero ideal
`nearZeros I φ (fun i ↦ RingHom.ker (ψ i))` is radical. -/
theorem isRadical_nearZeros_ker {R : Type*} [CommSemiring R] {C : ι → Type*}
    [∀ i, Semiring (C i)] [∀ i, IsReduced (C i)]
    (I : Ideal A) (φ : ∀ i : ι, A →+* B i) (ψ : ∀ i : ι, R →+* C i) :
    Ideal.IsRadical (nearZeros I φ fun i ↦ RingHom.ker (ψ i)) := by
  rintro x ⟨n, a, ha, hx⟩
  refine ⟨a, ha, fun i hi ↦ RingHom.mem_ker.mpr ?_⟩
  exact IsNilpotent.eq_zero ⟨n, by
    rw [← map_pow]
    exact RingHom.mem_ker.mp (hx i hi)⟩

/-- If `R` is a perfect ring of exponential characteristic `p` and `ψ i : R →+* C i` are ring
homomorphisms into reduced semirings, then the quotient of `R` by
`nearZeros I φ (fun i ↦ RingHom.ker (ψ i))` is perfect. -/
theorem perfectRing_quotient_nearZeros_ker {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]
    [PerfectRing R p] {C : ι → Type*} [∀ i, Semiring (C i)] [∀ i, IsReduced (C i)]
    (I : Ideal A) (φ : ∀ i : ι, A →+* B i) (ψ : ∀ i : ι, R →+* C i) :
    PerfectRing (R ⧸ nearZeros I φ fun i ↦ RingHom.ker (ψ i)) p :=
  (isRadical_nearZeros_ker I φ ψ).perfectRing_quotient p

end Ideal

section TensorProduct

variable {k : Type*} [CommRing k]

/-- For `k`-linear maps `ψ i : N →ₗ[k] C i` and a `k`-module `M`, the kernel of
`(nearZeros I φ (fun i ↦ LinearMap.ker (ψ i))).mkQ.rTensor M` lies in
`nearZeros I φ (fun i ↦ LinearMap.ker ((ψ i).rTensor M))`. -/
theorem ker_rTensor_mkQ_nearZeros_le {N M : Type*} [AddCommGroup N] [Module k N]
    [AddCommGroup M] [Module k M] {C : ι → Type*} [∀ i, AddCommGroup (C i)]
    [∀ i, Module k (C i)] (I : Ideal A) (φ : ∀ i : ι, A →+* B i) (ψ : ∀ i : ι, N →ₗ[k] C i) :
    LinearMap.ker ((nearZeros I φ fun i ↦ LinearMap.ker (ψ i)).mkQ.rTensor M) ≤
      nearZeros I φ fun i ↦ LinearMap.ker ((ψ i).rTensor M) := by
  rw [rTensor_mkQ]
  rintro _ ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | tmul y m =>
    obtain ⟨a, ha, hy⟩ := y.property
    refine ⟨a, ha, fun i hi ↦ ?_⟩
    simp [LinearMap.mem_ker, LinearMap.mem_ker.mp (hy i hi)]
  | add _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy

/-- Algebra-quotient form of `ker_rTensor_mkQ_nearZeros_le`: for `k`-algebra homomorphisms
`ψ i : R →ₐ[k] C i` and a `k`-module `M`, the kernel of right tensoring the quotient map
`R →ₐ[k] R ⧸ nearZeros I φ (fun i ↦ RingHom.ker (ψ i).toRingHom)` with `M` lies in
`nearZeros I φ (fun i ↦ LinearMap.ker ((ψ i).toLinearMap.rTensor M))`. -/
theorem ker_rTensor_mkₐ_nearZeros_le {R M : Type*} [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module k M] {C : ι → Type*} [∀ i, Ring (C i)]
    [∀ i, Algebra k (C i)] (I : Ideal A) (φ : ∀ i : ι, A →+* B i) (ψ : ∀ i : ι, R →ₐ[k] C i) :
    LinearMap.ker ((Ideal.Quotient.mkₐ k
      (nearZeros I φ fun i ↦ RingHom.ker (ψ i).toRingHom)).toLinearMap.rTensor M) ≤
      nearZeros I φ fun i ↦ LinearMap.ker ((ψ i).toLinearMap.rTensor M) :=
  ker_rTensor_mkQ_nearZeros_le I φ fun i ↦ (ψ i).toLinearMap

end TensorProduct

end TauCeti
