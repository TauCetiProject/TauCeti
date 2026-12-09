/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.NumberTheory.NumberField.PadicIntegralAlgebra.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegersExtension
public import TauCeti.RingTheory.Ideal.PrimesOver
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
import TauCeti.Topology.Algebra.Group.Units

/-!
# Local factors of the integral `p`-adic algebra

For a number field `K`, the integral `p`-adic algebra `ℤ_p ⊗[ℤ] 𝓞 K` is the product of the
completed integer rings `𝓞_{K_w}` at the primes `w` over `p`. This specializes the integral
decomposition `IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersSemilocalEquiv`
using `PadicInt.adicCompletionIntegersEquiv`. The comparison is a homeomorphism from the module
topology to the product of the valuation topologies. At a completely split prime every factor
is `ℤ_p`.

On units it gives the local coordinates for continuous characters of `(ℤ_p ⊗[ℤ] 𝓞 K)ˣ`, the
weight group of Birkbeck, Heuer and Williams, *Overconvergent Hilbert modular forms via
perfectoid modular varieties*, Ann. Inst. Fourier 73 (2023), §6.1. A unit is principal at depth
`r` exactly when each coordinate is congruent to `1` modulo `p ^ r` in its local integer ring.
Measured in powers of the local maximal ideal, this is depth `e(w ∣ p) * r`.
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

private noncomputable def semilocalAlgEquiv :
    PadicIntegralAlgebra K p ≃ₐ[ℤ] (∀ w : Primes, Integers w) :=
  let e := RingEquiv.ofClass (PadicInt.adicCompletionIntegersEquiv ℤ ⟨p, Fact.out⟩)
  -- Use the integer-cast algebra structure required by the tensor product comparison.
  letI : Algebra ℤ ((vₚ).adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  let f := Algebra.TensorProduct.congr e.toIntAlgEquiv (AlgEquiv.refl : 𝓞 K ≃ₐ[ℤ] 𝓞 K)
  ((tensorProductEquiv K p).symm.toRingEquiv.trans <| f.toRingEquiv.trans
    ((vₚ).adicCompletionIntegersSemilocalEquiv ℚ (𝓞 K) K).toRingEquiv).toIntAlgEquiv

private theorem semilocalAlgEquiv_tmul (a : ℤ_[p]) (x : 𝓞 K) (w : Primes) :
    semilocalAlgEquiv K p (tensorProductEquiv K p (a ⊗ₜ x)) w =
      (vₚ).adicCompletionIntegersExtension ℚ K w.val (PadicInt.adicCompletionIntegersEquiv ℤ
        ⟨p, Fact.out⟩ a) * algebraMap (𝓞 K) (Integers w) x := by
  simp [-tensorProductEquiv_tmul, semilocalAlgEquiv]

private theorem continuous_semilocalAlgEquiv : Continuous (semilocalAlgEquiv K p) := by
  refine continuous_pi fun w ↦ ?_
  let scalar : ℤ_[p] →+* Integers w :=
    ((vₚ).adicCompletionIntegersExtension ℚ K w.val).comp
      (RingEquiv.ofClass (PadicInt.adicCompletionIntegersEquiv ℤ ⟨p, Fact.out⟩)).toRingHom
  have hscalar : Continuous scalar := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    simpa only [scalar, Function.comp_def, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.coe_ofClass, Homeomorph.coe_ofClass,
      HeightOneSpectrum.coe_adicCompletionIntegersExtension] using
      ((vₚ).continuous_adicCompletionExtension ℚ K w.val).comp
        (continuous_subtypeVal.comp
          (Homeomorph.ofClass (PadicInt.adicCompletionIntegersEquiv ℤ ⟨p, Fact.out⟩)).continuous)
  let : Algebra ℤ_[p] (Integers w) := scalar.toAlgebra
  let : ContinuousSMul ℤ_[p] (Integers w) := continuousSMul_of_algebraMap _ _ hscalar
  let f := liftEquiv K p (Integers w) (algebraMap (𝓞 K) (Integers w))
  have hf (x : PadicIntegralAlgebra K p) : f x = semilocalAlgEquiv K p x w := by
    obtain ⟨y, rfl⟩ := (tensorProductEquiv K p).surjective x
    induction y using TensorProduct.inductionOn with
    | tmul a x =>
        rw [liftEquiv_apply_tensorProductEquiv_tmul, semilocalAlgEquiv_tmul]
        simp [RingHom.algebraMap_toAlgebra, scalar]
    | add x y hx hy => simp [hx, hy]
  exact (IsModuleTopology.continuous_of_linearMap f.toLinearMap).congr hf

/-- The integral `p`-adic algebra in its module topology is the topological product of the
integer rings of the completions at the primes above `p`. -/
noncomputable def semilocalEquiv :
    PadicIntegralAlgebra K p ≃A[ℤ] (∀ w : Primes, Integers w) where
  toAlgEquiv := semilocalAlgEquiv K p
  continuous_toFun := continuous_semilocalAlgEquiv K p
  continuous_invFun := (continuous_semilocalAlgEquiv K p).continuous_symm_of_equiv_compact_to_t2

/-- In local coordinates, `a ⊗ x` is the product of the images of `a` and `x`. -/
theorem semilocalEquiv_tmul (a : ℤ_[p]) (x : 𝓞 K) (w : Primes) :
    semilocalEquiv K p (tensorProductEquiv K p (a ⊗ₜ x)) w =
      (vₚ).adicCompletionIntegersExtension ℚ K w.val (PadicInt.adicCompletionIntegersEquiv ℤ
        ⟨p, Fact.out⟩ a) * algebraMap (𝓞 K) (Integers w) x :=
  semilocalAlgEquiv_tmul K p a x w

/-- A scalar `a ∈ ℤ_p` maps into each factor by the completed extension map. -/
@[simp]
theorem semilocalEquiv_algebraMap_padicInt (a : ℤ_[p]) (w : Primes) :
    semilocalEquiv K p (algebraMap ℤ_[p] (PadicIntegralAlgebra K p) a) w =
      (vₚ).adicCompletionIntegersExtension ℚ K w.val
        (PadicInt.adicCompletionIntegersEquiv ℤ ⟨p, Fact.out⟩ a) := by
  rw [← tensorProductEquiv_tmul_one, semilocalEquiv_tmul]
  simp

/-- The global integer `x` maps to its images in the completed integer rings. -/
@[simp]
theorem semilocalEquiv_algebraMap (x : 𝓞 K) (w : Primes) :
    semilocalEquiv K p (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) x) w =
      algebraMap (𝓞 K) (Integers w) x := by
  rw [← tensorProductEquiv_one_tmul, semilocalEquiv_tmul]
  simp

/-- The integral semilocal comparison identifies units with the product of the local unit
groups, with their unit-group topologies. -/
noncomputable def unitsSemilocalEquiv :
    (PadicIntegralAlgebra K p)ˣ ≃ₜ* (∀ w : Primes, (Integers w)ˣ) :=
  let e : PadicIntegralAlgebra K p ≃ₜ* (∀ w : Primes, Integers w) :=
    { (semilocalEquiv K p).toAlgEquiv.toMulEquiv, (semilocalEquiv K p).toHomeomorph with }
  (Units.mapContinuousMulEquiv e).trans ContinuousMulEquiv.piUnits

/-- The value of a local unit coordinate is the corresponding coordinate of the underlying
integer. -/
@[simp]
theorem coe_unitsSemilocalEquiv_apply (u : (PadicIntegralAlgebra K p)ˣ) (w : Primes) :
    (unitsSemilocalEquiv K p u w : Integers w) = semilocalEquiv K p u.val w := by
  simp [unitsSemilocalEquiv]

/-- The depth-`r` principal-unit condition is exactly the depth-`r` congruence modulo `p ^ r`
in each completed integer ring. The modulus here is the rational prime to the power `r`. -/
theorem mem_principalUnits_iff_forall_dvd (r : ℕ) (u : (PadicIntegralAlgebra K p)ˣ) :
    u ∈ principalUnits K p r ↔
      ∀ w : Primes, (p : Integers w) ^ r ∣ (unitsSemilocalEquiv K p u w : Integers w) - 1 := by
  rw [mem_principalUnits_iff, ← map_dvd_iff (semilocalEquiv K p).toAlgEquiv, pi_dvd_iff]
  simp

/-- In the valuation topology of a local factor, global depth `r` is depth `e(w ∣ p) * r`,
where `e(w ∣ p)` is the ramification index. -/
theorem mem_principalUnits_iff_forall_sub_mem_maximalIdeal_pow (r : ℕ)
    (u : (PadicIntegralAlgebra K p)ˣ) :
    u ∈ principalUnits K p r ↔ ∀ w : Primes,
      (unitsSemilocalEquiv K p u w : Integers w) - 1 ∈
        IsLocalRing.maximalIdeal (Integers w) ^ (w.val.asIdeal.ramificationIdx ℤ * r) := by
  rw [mem_principalUnits_iff_forall_dvd]
  refine forall_congr' fun w ↦ ?_
  let e := RingEquiv.ofClass (PadicInt.adicCompletionIntegersEquiv ℤ ⟨p, Fact.out⟩)
  have hbase : IsLocalRing.maximalIdeal ((vₚ).adicCompletionIntegers ℚ) =
      Ideal.span {(p : (vₚ).adicCompletionIntegers ℚ)} := by
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal e, PadicInt.maximalIdeal_eq_span_p,
      Ideal.map_span, Set.image_singleton, map_natCast]
  have hlocal := (vₚ).map_maximalIdeal_adicCompletionIntegers_eq_pow (K := ℚ) (L := K) w.val
  rw [hbase, Ideal.map_span, Set.image_singleton, map_natCast] at hlocal
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, hlocal, ← pow_mul]

/-- At a completely split prime every completed integer factor is `ℤ_p`. The condition is
that each local degree `e(w ∣ p) * f(w ∣ p)` is one. -/
noncomputable def semilocalEquivPiPadicInt
    (h : ∀ w : Primes, w.val.asIdeal.ramificationIdx ℤ * w.val.asIdeal.inertiaDeg ℤ = 1) :
    PadicIntegralAlgebra K p ≃A[ℤ_[p]] (Primes → ℤ_[p]) := by
  let f (w : Primes) : ℤ_[p] →+* Integers w :=
    (Pi.evalRingHom (fun w : Primes ↦ Integers w) w).comp
      ((semilocalEquiv K p).toAlgEquiv.toRingEquiv.toRingHom.comp
        (algebraMap ℤ_[p] (PadicIntegralAlgebra K p)))
  have hf (w : Primes) (a : ℤ_[p]) : f w a =
      (vₚ).adicCompletionIntegersExtension ℚ K w.val
        (PadicInt.adicCompletionIntegersEquiv ℤ ⟨p, Fact.out⟩ a) := by
    simpa only [f, RingHom.comp_apply, Pi.evalRingHom_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, ContinuousAlgEquiv.coe_toAlgEquiv] using
      semilocalEquiv_algebraMap_padicInt K p a w
  have hbij (w : Primes) : Function.Bijective (f w) := by
    have hdegree := ((vₚ).finrank_adicCompletion_of_finite (K := ℚ) (L := K) w.val).trans (h w)
    have hsurj := ((vₚ).adicCompletionExtension_bijective_of_finrank_eq_one w.val hdegree).2
    rw [funext (hf w)]
    let c := RingEquiv.ofClass (PadicInt.adicCompletionIntegersEquiv ℤ ⟨p, Fact.out⟩)
    exact ⟨((vₚ).adicCompletionIntegersExtension_injective ℚ K w.val).comp c.injective,
      ((vₚ).adicCompletionIntegersExtension_surjective_of_surjective ℚ K w.val hsurj).comp
        c.surjective⟩
  let e (w : Primes) : ℤ_[p] ≃+* Integers w := RingEquiv.ofBijective (f w) (hbij w)
  have he (w : Primes) : Continuous (e w) :=
    (continuous_apply w).comp <| (semilocalEquiv K p).continuous.comp (continuous_algebraMap _ _)
  let g := (semilocalEquiv K p : PadicIntegralAlgebra K p ≃+* _).trans
    (RingEquiv.piCongrRight fun w ↦ (e w).symm)
  let homeo := (semilocalEquiv K p).toHomeomorph.trans <|
    Homeomorph.piCongrRight fun w ↦ (he w).homeoOfEquivCompactToT2.symm
  exact
    { toAlgEquiv := AlgEquiv.ofCommutes g fun a ↦ funext fun w ↦ (e w).symm_apply_apply a
      continuous_toFun := homeo.continuous
      continuous_invFun := homeo.symm.continuous }

/-- Under the inverse split comparison, the `w`-coordinate is the image of the `w`-th `p`-adic
integer in the corresponding local factor. -/
@[simp]
theorem semilocalEquiv_semilocalEquivPiPadicInt_symm_apply
    (h : ∀ w : Primes, w.val.asIdeal.ramificationIdx ℤ * w.val.asIdeal.inertiaDeg ℤ = 1)
    (a : Primes → ℤ_[p]) (w : Primes) :
    semilocalEquiv K p ((semilocalEquivPiPadicInt K p h).symm a) w =
      semilocalEquiv K p (algebraMap ℤ_[p] (PadicIntegralAlgebra K p) (a w)) w := by
  let e := semilocalEquiv K p
  let b (i : Primes) := e (algebraMap ℤ_[p] (PadicIntegralAlgebra K p) (a i)) i
  -- The inverse maps the scalars into their local factors, then applies the semilocal inverse.
  have hinv : (semilocalEquivPiPadicInt K p h).symm a = e.symm b := rfl
  rw [hinv]
  exact congrFun (e.apply_symm_apply b) w

end TauCeti.NumberField.PadicIntegralAlgebra
