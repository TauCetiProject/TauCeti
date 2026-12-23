/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalUnits.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Residue.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal.Units
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Divisibility
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Group.Profinite.Limit

/-!
# Reduction of local units above a rational integer

For a number field `K` and a nonzero natural number `p`, extend a tuple of local units by one
off the primes dividing `p`. Reducing the resulting integral adele by `integralAdelesToQuotient`
gives compatible surjections onto the residue units modulo `pⁿ`. A tuple reduces to the class
of an integer precisely when it is congruent to that integer at every prime dividing `p`.

The kernels are preimages of principal unit groups and form a neighbourhood basis at one.
Thus the images at all finite levels detect membership in the closure of any diagonal
subgroup of global units, in particular the units congruent to one modulo a fixed base ideal
in the ray class tower.

The reduction and congruence arguments are adapted from Tau Ceti PR #65190. Surjectivity
here follows by restricting a lift given by `units_map_integralAdelesToQuotient_surjective`.
-/

public noncomputable section

open NumberField IsDedekindDomain FiniteAdeleRing
open Topology

namespace TauCeti.GlobalNumberFields

namespace LocalUnitsAt

section

variable (K : Type*) [Field K] [NumberField K] (p : ℕ) [NeZero p]

/-- Reduction modulo `pⁿ` of the local units above `p`. -/
def reduction (n : ℕ) :
    LocalUnitsAt (𝓞 K) K p →* (𝓞 K ⧸ (Modulus.spanNat K (p ^ n)).finitePart)ˣ :=
  (Units.map (integralAdelesToQuotient K
    (Modulus.spanNat K (p ^ n)).finitePart_ne_bot).toMonoidHom).comp
      (toIntegralAdelesUnits (𝓞 K) K p)

@[simp] theorem coe_reduction (n : ℕ) (u : LocalUnitsAt (𝓞 K) K p) :
    (reduction K p n u).val = integralAdelesToQuotient K
      (Modulus.spanNat K (p ^ n)).finitePart_ne_bot (toIntegralAdelesUnits (𝓞 K) K p u).val := by
  simp only [reduction, MonoidHom.comp_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass]

@[simp] theorem finiteUnitsMap_reduction {m n : ℕ}
    (h : (Modulus.spanNat K (p ^ m)).finitePart ∣ (Modulus.spanNat K (p ^ n)).finitePart)
    (u : LocalUnitsAt (𝓞 K) K p) :
    finiteUnitsMap h (reduction K p n u) = reduction K p m u := by
  apply Units.ext
  rw [coe_finiteUnitsMap, coe_reduction, factor_integralAdelesToQuotient, coe_reduction]

/-- Reduction agrees with an integer exactly when each component is congruent to it. -/
theorem coe_reduction_eq_mk_iff (n : ℕ) (u : LocalUnitsAt (𝓞 K) K p) (a : 𝓞 K) :
    (reduction K p n u).val = Ideal.Quotient.mk _ a ↔ ∀ v : PrimesDividingNat (𝓞 K) p,
      (p : v.val.adicCompletionIntegers K) ^ n ∣
        (u v).val - algebraMap (𝓞 K) (v.val.adicCompletionIntegers K) a := by
  rw [coe_reduction, ← integralAdelesToQuotient_algebraMap (K := K)
    (Modulus.spanNat K (p ^ n)).finitePart_ne_bot, integralAdelesToQuotient_eq_iff]
  rw [Modulus.spanNat_finitePart, completedIdeal_span_natCast, Ideal.mem_span_singleton,
    dvd_iff_forall_integralProj_dvd]
  simp only [map_pow, map_natCast, Nat.cast_pow, map_sub, integralProj_algebraMap]
  constructor
  · intro h v
    simpa only [integralProj_toIntegralAdelesUnits_of_dvd _ _ v.property] using h v.val
  intro h v
  by_cases hv : v.asIdeal ∣ Ideal.span {(p : 𝓞 K)}
  · rw [integralProj_toIntegralAdelesUnits_of_dvd _ _ hv]
    exact h ⟨v, hv⟩
  · rw [Ideal.dvd_span_singleton] at hv
    exact (((v.isUnit_natCast_adicCompletionIntegers_iff p).mpr hv).pow n).dvd

/-- A tuple agreeing with an integer at all primes over `p` has its residue at every level. -/
theorem coe_reduction_eq_mk (n : ℕ) (u : LocalUnitsAt (𝓞 K) K p) (a : 𝓞 K)
    (h : ∀ v, (u v).val = algebraMap (𝓞 K) (v.val.adicCompletionIntegers K) a) :
    (reduction K p n u).val = Ideal.Quotient.mk _ a := by
  rw [coe_reduction_eq_mk_iff]
  simp [h]

@[simp] theorem reduction_diagonal (n : ℕ) (u : (𝓞 K)ˣ) :
    reduction K p n (diagonal (𝓞 K) K p u) =
      Units.map (Ideal.Quotient.mk (Modulus.spanNat K (p ^ n)).finitePart) u := by
  rw [Units.ext_iff, Units.coe_map, MonoidHom.coe_ofClass,
    coe_reduction_eq_mk K p n _ u.val (diagonal_apply u)]

@[simp] theorem reduction_neg (n : ℕ) (u : LocalUnitsAt (𝓞 K) K p) :
    reduction K p n (-u) = -reduction K p n u := by
  rw [← neg_one_mul u, ← diagonal_neg_one, map_mul]
  rw [reduction_diagonal, Units.map_neg_one, neg_one_mul]

/-- Every residue unit lifts, including at level zero where the quotient ring is zero. -/
theorem reduction_surjective (n : ℕ) : Function.Surjective (reduction K p n) := by
  intro u
  obtain ⟨x, hx⟩ := units_map_integralAdelesToQuotient_surjective K
    (Modulus.spanNat K (p ^ n)).finitePart_ne_bot u
  refine ⟨fun v ↦ Units.map (integralProj K v.val).toMonoidHom x, Units.ext ?_⟩
  rw [coe_reduction, ← hx, Units.coe_map, MonoidHom.coe_ofClass]
  refine integralAdelesToQuotient_eq_of_forall_integralProj_eq _ fun v hv ↦ ?_
  rw [Modulus.spanNat_pow_finitePart] at hv
  have hd := Ideal.dvd_iff_le.mpr (Ideal.IsPrime.le_of_pow_le hv)
  rw [integralProj_toIntegralAdelesUnits_of_dvd _ _ hd]
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

/-- The kernel is the preimage of the principal unit group of the completed ideal `(pⁿ)`. -/
theorem ker_reduction (n : ℕ) :
    (reduction K p n).ker =
      (completedIdeal K (Modulus.spanNat K (p ^ n)).finitePart).principalUnitGroup.comap
        (toIntegralAdelesUnits (𝓞 K) K p) := by
  rw [reduction, ← MonoidHom.comap_ker, ← Ideal.principalUnitGroup_ker,
    ker_integralAdelesToQuotient]

/-- Reduction modulo the unit ideal is trivial. -/
-- Keep this as a rewrite: simplifying the dependent codomain also rewrites `p ^ 0`.
theorem reduction_zero (u : LocalUnitsAt (𝓞 K) K p) : reduction K p 0 u = 1 := by
  rw [← MonoidHom.mem_ker, ker_reduction]
  simp

/-- Each finite-level congruence kernel is open. -/
theorem isOpen_ker_reduction (n : ℕ) :
    IsOpen ((reduction K p n).ker : Set (LocalUnitsAt (𝓞 K) K p)) := by
  rw [ker_reduction, Subgroup.coe_comap]
  exact (Ideal.isOpen_principalUnitGroup (isOpen_completedIdeal K
    (Modulus.spanNat K (p ^ n)).finitePart_ne_bot)).preimage continuous_toIntegralAdelesUnits

/-- Congruence kernels decrease as the exponent grows. -/
theorem antitone_ker_reduction : Antitone fun n ↦ (reduction K p n).ker := by
  intro m n h u hu
  have hd : Modulus.spanNat K (p ^ m) ∣ Modulus.spanNat K (p ^ n) :=
    Modulus.spanNat_dvd_spanNat_iff.mpr (pow_dvd_pow p h)
  rw [MonoidHom.mem_ker, ← finiteUnitsMap_reduction K p (Modulus.dvd_iff.mp hd).1,
    MonoidHom.mem_ker.mp hu, map_one]

/-- The reductions separate local units. -/
theorem eq_one_of_forall_reduction_eq_one (u : LocalUnitsAt (𝓞 K) K p)
    (h : ∀ n, reduction K p n u = 1) : u = 1 := by
  funext v
  apply Units.ext
  have hv : Ideal.span {(p : v.val.adicCompletionIntegers K)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top, v.val.isUnit_natCast_adicCompletionIntegers_iff, not_not]
    exact Ideal.dvd_span_singleton.mp v.property
  rw [Pi.one_apply, Units.val_one, ← sub_eq_zero, ← Ideal.mem_bot,
    ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ hv, Submodule.mem_iInf]
  intro n
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  simpa only [map_one] using (coe_reduction_eq_mk_iff K p n u 1).mp (by simp [h]) v

/-- Congruence kernels give the product topology at the identity. -/
theorem hasBasis_nhds_one_ker_reduction :
    (𝓝 (1 : LocalUnitsAt (𝓞 K) K p)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ ((reduction K p n).ker : Set (LocalUnitsAt (𝓞 K) K p)) := by
  refine (hasAntitoneBasis_nhds_one_of_iInf_eq_bot (antitone_ker_reduction K p)
    (isOpen_ker_reduction K p) ?_).toHasBasis
  simp only [Subgroup.eq_bot_iff_forall, Subgroup.mem_iInf, MonoidHom.mem_ker]
  exact eq_one_of_forall_reduction_eq_one K p

/-- The closure of a diagonal subgroup consists of the tuples lying in its image
at every finite level. -/
theorem mem_topologicalClosure_map_diagonal_iff (H : Subgroup (𝓞 K)ˣ) (u : LocalUnitsAt (𝓞 K) K p) :
    u ∈ (H.map (diagonal (𝓞 K) K p)).topologicalClosure ↔
      ∀ n, reduction K p n u ∈
        H.map (Units.map (Ideal.Quotient.mk (Modulus.spanNat K (p ^ n)).finitePart)) := by
  rw [Subgroup.mem_topologicalClosure_iff_forall_mem_map_of_hasBasis_ker _
    (hasBasis_nhds_one_ker_reduction K p)]
  simp only [forall_const, Subgroup.map_map, Subgroup.mem_map, MonoidHom.comp_apply,
    reduction_diagonal]

end

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (p : ℕ)

/-- Extension by one reduces to one modulo every nonzero ideal prime to `(p)`. -/
theorem integralAdelesToQuotient_toIntegralAdelesUnits_eq_one_of_isCoprime
    {I : Ideal R} (hI : I ≠ ⊥) (hc : IsCoprime I (Ideal.span {(p : R)}))
    (u : LocalUnitsAt R K p) :
    integralAdelesToQuotient K hI (toIntegralAdelesUnits R K p u).val = 1 := by
  rw [← map_one (integralAdelesToQuotient K hI)]
  refine integralAdelesToQuotient_eq_of_forall_integralProj_eq _ fun v hv ↦ ?_
  rw [map_one]
  exact integralProj_toIntegralAdelesUnits_of_not_dvd _ _ fun h ↦
    v.prime.not_isUnit (hc.isUnit_of_dvd' (Ideal.dvd_iff_le.mpr hv) h)

end LocalUnitsAt

end TauCeti.GlobalNumberFields
