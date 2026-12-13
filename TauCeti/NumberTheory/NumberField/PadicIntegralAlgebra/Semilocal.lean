/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Integers
public import TauCeti.NumberTheory.NumberField.PadicIntegralAlgebra.Basic
public import TauCeti.RingTheory.Ideal.PrimesOver
import Mathlib.Algebra.Divisibility.Prod
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
import TauCeti.RingTheory.NormTrace.Pi
import TauCeti.Topology.Algebra.Group.Units

/-!
# The local factors of the integral `p`-adic algebra

For a number field `K`, `semilocalEquiv` identifies `ℤ_[p] ⊗[ℤ] 𝓞 K` with the product
of the completed integer rings at primes above `p`, as topological `ℤ_[p]`-algebras.
At a completely split prime, `semilocalEquivPiPadicInt` identifies each factor with `ℤ_[p]`.

Geometric Hilbert weights are continuous characters of the units of this algebra
(Birkbeck, Heuer and Williams, *Overconvergent Hilbert modular forms via perfectoid modular
varieties*, Ann. Inst. Fourier 73 (2023), §6.1). The coordinates of `unitsSemilocalEquiv`
preserve the topology. A unit in `principalUnits K p r` has local depth at least
`e(w ∣ p) * r` at each `w`, and these local conditions suffice.

The tensor and unit comparisons adapt the construction of the Tau Ceti contributors in
[TauCeti #56803](https://github.com/TauCetiProject/TauCeti/pull/56803), using
`IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersSemilocalEquiv` and
Mathlib's `PadicInt.adicCompletionIntegersEquiv` to change the base.
-/

public section

open IsDedekindDomain
open scoped AdicCompletionExtension NumberField TensorProduct

namespace TauCeti.NumberField.PadicIntegralAlgebra

variable (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]

local notation "vₚ" => Equiv.symm (Rat.HeightOneSpectrum.primesEquiv (R := ℤ))
  (Subtype.mk p Fact.out)
local notation "Primes" => {w : HeightOneSpectrum (𝓞 K) //
  Ideal.LiesOver (HeightOneSpectrum.asIdeal w) (HeightOneSpectrum.asIdeal vₚ)}
local notation "Integers" w => (HeightOneSpectrum.adicCompletionIntegers K (Subtype.val w))

private noncomputable def semilocalRingEquiv :
    PadicIntegralAlgebra K p ≃+* (∀ w : Primes, Integers w) :=
  let e := RingEquiv.ofClass (PadicInt.adicCompletionIntegersEquiv ℤ ⟨p, Fact.out⟩)
  -- The two tensor products use the integer-cast algebra structure on their left factors.
  letI : Algebra ℤ ((vₚ).adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  let f := Algebra.TensorProduct.congr e.toIntAlgEquiv (AlgEquiv.refl : 𝓞 K ≃ₐ[ℤ] 𝓞 K)
  (tensorProductEquiv K p).symm.toRingEquiv.trans <| f.toRingEquiv.trans
    ((vₚ).adicCompletionIntegersSemilocalEquiv ℚ (𝓞 K) K).toRingEquiv

private theorem semilocalRingEquiv_tmul (a : ℤ_[p]) (x : 𝓞 K) (w : Primes) :
    semilocalRingEquiv K p (tensorProductEquiv K p (a ⊗ₜ x)) w =
      algebraMap ℤ_[p] (Integers w) a * algebraMap (𝓞 K) (Integers w) x := by
  simp [-tensorProductEquiv_tmul, semilocalRingEquiv,
    HeightOneSpectrum.algebraMap_padicInt_adicCompletionIntegers]

/-- The integral `p`-adic algebra, with its module topology, is the product of the completed
integer rings above `p`, with their valuation topologies. -/
noncomputable def semilocalEquiv :
    PadicIntegralAlgebra K p ≃A[ℤ_[p]] (∀ w : Primes, Integers w) := by
  let e : PadicIntegralAlgebra K p ≃ₐ[ℤ_[p]] (∀ w : Primes, Integers w) :=
    AlgEquiv.ofCommutes (semilocalRingEquiv K p) fun a ↦ funext fun w ↦ by
      rw [← tensorProductEquiv_tmul_one, semilocalRingEquiv_tmul]
      simp
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  exact ⟨e, he, he.continuous_symm_of_equiv_compact_to_t2⟩

/-- Each coordinate of a scalar is its image under the local scalar map. Together with
`semilocalEquiv_algebraMap` this evaluates pure tensors by simplification. -/
@[simp]
theorem semilocalEquiv_algebraMap_padicInt (a : ℤ_[p]) (w : Primes) :
    semilocalEquiv K p (algebraMap ℤ_[p] (PadicIntegralAlgebra K p) a) w =
      algebraMap ℤ_[p] (Integers w) a := by
  rw [AlgHomClass.commutes, Pi.algebraMap_apply]

/-- The right tensor inclusion sends a global integer to its image at each place. -/
@[simp]
theorem semilocalEquiv_algebraMap (x : 𝓞 K) (w : Primes) :
    semilocalEquiv K p (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) x) w =
      algebraMap (𝓞 K) (Integers w) x := by
  rw [← tensorProductEquiv_one_tmul]
  rw [← ContinuousAlgEquiv.coe_toAlgEquiv]
  simp [semilocalEquiv, -tensorProductEquiv_tmul, AlgEquiv.ofCommutes_apply,
    semilocalRingEquiv_tmul]

/-- The inverse comparison sends a diagonal global integer to its right tensor inclusion. -/
@[simp]
theorem semilocalEquiv_symm_algebraMap (x : 𝓞 K) :
    (semilocalEquiv K p).symm (fun w : Primes ↦ algebraMap (𝓞 K) (Integers w) x) =
      algebraMap (𝓞 K) (PadicIntegralAlgebra K p) x := by
  rw [ContinuousAlgEquiv.symm_apply_eq]
  exact funext fun w ↦ (semilocalEquiv_algebraMap K p x w).symm

/-- The determinant norm is the product of the integral local norms, including at ramified
primes. -/
theorem norm_eq_finprod_norm_semilocalEquiv (x : PadicIntegralAlgebra K p) :
    Algebra.norm ℤ_[p] x = ∏ᶠ w : Primes, Algebra.norm ℤ_[p] (semilocalEquiv K p x w) := by
  let : Fintype Primes := Fintype.ofFinite _
  rw [← Algebra.norm_eq_of_algEquiv (semilocalEquiv K p).toAlgEquiv, TauCeti.Algebra.norm_pi,
    finprod_eq_prod_of_fintype, ContinuousAlgEquiv.coe_toAlgEquiv]

/-- The topological product decomposition on units. Mathlib's `ContinuousMulEquiv.piUnits`
identifies the units of the product with the product of the local unit groups. -/
noncomputable def unitsSemilocalEquiv :
    (PadicIntegralAlgebra K p)ˣ ≃ₜ* (∀ w : Primes, (Integers w)ˣ) :=
  let e : PadicIntegralAlgebra K p ≃ₜ* (∀ w : Primes, Integers w) :=
    { (semilocalEquiv K p).toAlgEquiv.toMulEquiv, (semilocalEquiv K p).toHomeomorph with }
  (Units.mapContinuousMulEquiv e).trans ContinuousMulEquiv.piUnits

/-- The value of a local unit coordinate is the corresponding coordinate of the underlying
integer. -/
@[simp]
theorem val_unitsSemilocalEquiv_apply (u : (PadicIntegralAlgebra K p)ˣ) (w : Primes) :
    (unitsSemilocalEquiv K p u w : Integers w) = semilocalEquiv K p u.val w := by
  simp [unitsSemilocalEquiv]

/-- Assembling local units gives the integer assembled from their underlying values. -/
@[simp]
theorem val_unitsSemilocalEquiv_symm_apply (u : ∀ w : Primes, (Integers w)ˣ) :
    ((unitsSemilocalEquiv K p).symm u : PadicIntegralAlgebra K p) =
      (semilocalEquiv K p).symm (fun w ↦ (u w).val) := by
  rw [ContinuousAlgEquiv.eq_symm_apply]
  funext w
  rw [← val_unitsSemilocalEquiv_apply, ContinuousMulEquiv.apply_symm_apply]

/-- Depth `r` means congruence to one modulo `p ^ r` in every completed integer ring. -/
theorem mem_principalUnits_iff_forall_dvd (r : ℕ) (u : (PadicIntegralAlgebra K p)ˣ) :
    u ∈ principalUnits K p r ↔
      ∀ w : Primes, (p : Integers w) ^ r ∣ (unitsSemilocalEquiv K p u w : Integers w) - 1 := by
  rw [mem_principalUnits_iff, ← map_dvd_iff (semilocalEquiv K p).toAlgEquiv, pi_dvd_iff]
  simp

/-- In powers of the local maximal ideal, global depth `r` corresponds to depth
`e(w ∣ p) * r` at `w`. -/
theorem mem_principalUnits_iff_forall_sub_mem_maximalIdeal_pow (r : ℕ)
    (u : (PadicIntegralAlgebra K p)ˣ) :
    u ∈ principalUnits K p r ↔ ∀ w : Primes,
      (unitsSemilocalEquiv K p u w : Integers w) - 1 ∈
        IsLocalRing.maximalIdeal (Integers w) ^ (w.val.asIdeal.ramificationIdx ℤ * r) := by
  rw [mem_principalUnits_iff_forall_dvd]
  refine forall_congr' fun w ↦ ?_
  rw [pow_mul, ← w.val.span_natCast_adicCompletionIntegers_eq_maximalIdeal_pow p,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]

/-- At a completely split prime, each local degree is one and the integral algebra is a
product of copies of `ℤ_[p]`, indexed by the primes above `p`. -/
noncomputable def semilocalEquivPiPadicInt
    (h : ∀ w : Primes, w.val.asIdeal.ramificationIdx ℤ * w.val.asIdeal.inertiaDeg ℤ = 1) :
    PadicIntegralAlgebra K p ≃A[ℤ_[p]] (Primes → ℤ_[p]) := by
  let f (w : Primes) : ℤ_[p] ≃ₐ[ℤ_[p]] Integers w :=
    AlgEquiv.ofBijective (Algebra.ofId _ _) (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
      ((w.val.finrank_padicInt_adicCompletionIntegers p).trans (h w)))
  let e := (semilocalEquiv K p).toAlgEquiv.trans (AlgEquiv.piCongrRight fun w ↦ (f w).symm)
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  exact ⟨e, he, he.continuous_symm_of_equiv_compact_to_t2⟩

/-- The split coordinates are characterized by their images in the local factors. -/
@[simp]
theorem algebraMap_semilocalEquivPiPadicInt_apply
    (h : ∀ w : Primes, w.val.asIdeal.ramificationIdx ℤ * w.val.asIdeal.inertiaDeg ℤ = 1)
    (x : PadicIntegralAlgebra K p) (w : Primes) :
    algebraMap ℤ_[p] (Integers w) (semilocalEquivPiPadicInt K p h x w) =
      semilocalEquiv K p x w := by
  rw [← ContinuousAlgEquiv.coe_toAlgEquiv]
  simp only [semilocalEquivPiPadicInt, AlgEquiv.trans_apply, AlgEquiv.piCongrRight_apply,
    ContinuousAlgEquiv.coe_toAlgEquiv]
  exact AlgEquiv.ofBijective_apply_symm_apply (Algebra.ofId ℤ_[p] (Integers w)) _ _

/-- The inverse split comparison assembles the given scalars in their respective factors. -/
@[simp]
theorem semilocalEquiv_semilocalEquivPiPadicInt_symm_apply
    (h : ∀ w : Primes, w.val.asIdeal.ramificationIdx ℤ * w.val.asIdeal.inertiaDeg ℤ = 1)
    (a : Primes → ℤ_[p]) (w : Primes) :
    semilocalEquiv K p ((semilocalEquivPiPadicInt K p h).symm a) w =
      algebraMap ℤ_[p] (Integers w) (a w) := by
  rw [← algebraMap_semilocalEquivPiPadicInt_apply K p h, ContinuousAlgEquiv.apply_symm_apply]

end TauCeti.NumberField.PadicIntegralAlgebra
