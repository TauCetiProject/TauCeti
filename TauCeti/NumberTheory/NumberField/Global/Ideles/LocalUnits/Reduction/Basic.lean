/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalUnits.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Residue.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal.Units
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Divisibility
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Reduction of local units above a rational integer

Let `R` be a Dedekind domain with fraction field `K`, and let `p` be a natural number
nonzero in `R`. Extend a tuple of local units by one off the primes dividing `p`.
Reducing the resulting integral adele gives surjections onto the residue units modulo `pⁿ`.
The residue equals the class of `a : R` exactly when each component above `p` is congruent
to `a` modulo `pⁿ` in its local ring of integers.

The kernels are preimages of principal unit groups. They decrease with the exponent and
form a basis of open neighbourhoods at one, so the reductions separate local units.
Residues at all levels detect membership in the closure of the diagonal image of a subgroup of `Rˣ`.
For a number field this applies to units congruent to one modulo the base ideal of a ray
class tower, where reduction commutes with the transition maps `finiteUnitsMap`.

The reduction and congruence arguments are adapted from Tau Ceti PR #65190. Surjectivity
here follows by restricting a lift given by `units_map_integralAdelesToQuotient_surjective`.
-/

public noncomputable section

open NumberField IsDedekindDomain FiniteAdeleRing Filter Topology

namespace TauCeti.GlobalNumberFields.LocalUnitsAt

section

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (p : ℕ) [NeZero (p : R)]

/-- Reduction modulo `pⁿ` of the local units above `p`. -/
def reduction (n : ℕ) :
    LocalUnitsAt R K p →* (R ⧸ Ideal.span {((p ^ n : ℕ) : R)})ˣ :=
  (Units.map (integralAdelesToQuotient K
    (N := Ideal.span {((p ^ n : ℕ) : R)}) (by simp [NeZero.ne (p : R)])).toMonoidHom).comp
      (toIntegralAdelesUnits R K p)

/-- The underlying residue is that of the integral adele obtained by extension by one. -/
@[simp] theorem coe_reduction (n : ℕ) (u : LocalUnitsAt R K p) :
    (reduction R K p n u).val = integralAdelesToQuotient K
      (N := Ideal.span {((p ^ n : ℕ) : R)}) (by simp [NeZero.ne (p : R)])
      (toIntegralAdelesUnits R K p u).val := by
  simp only [reduction, MonoidHom.comp_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass]

/-- The residue is the class of `a` iff each component is congruent to `a` modulo `pⁿ`. -/
theorem coe_reduction_eq_mk_iff (n : ℕ) (u : LocalUnitsAt R K p) (a : R) :
    (reduction R K p n u).val = Ideal.Quotient.mk _ a ↔ ∀ v : PrimesDividingNat R p,
      (p : v.val.adicCompletionIntegers K) ^ n ∣
        (u v).val - algebraMap R (v.val.adicCompletionIntegers K) a := by
  rw [coe_reduction, ← integralAdelesToQuotient_algebraMap (K := K)
    (N := Ideal.span {((p ^ n : ℕ) : R)}) (by simp [NeZero.ne (p : R)]),
    integralAdelesToQuotient_eq_iff]
  rw [completedIdeal_span_natCast, Ideal.mem_span_singleton,
    dvd_iff_forall_integralProj_dvd]
  simp only [map_pow, map_natCast, Nat.cast_pow, map_sub, integralProj_algebraMap]
  constructor
  · intro h v
    simpa only [integralProj_toIntegralAdelesUnits_of_dvd _ _ v.property] using h v.val
  intro h v
  by_cases hv : v.asIdeal ∣ Ideal.span {(p : R)}
  · rw [integralProj_toIntegralAdelesUnits_of_dvd _ _ hv]
    exact h ⟨v, hv⟩
  · rw [Ideal.dvd_span_singleton] at hv
    exact (((v.isUnit_natCast_adicCompletionIntegers_iff p).mpr hv).pow n).dvd

/-- Agreement with an element of `R` at all primes over `p` gives its residue at every level. -/
theorem coe_reduction_eq_mk (n : ℕ) (u : LocalUnitsAt R K p) (a : R)
    (h : ∀ v, (u v).val = algebraMap R (v.val.adicCompletionIntegers K) a) :
    (reduction R K p n u).val = Ideal.Quotient.mk _ a := by
  rw [coe_reduction_eq_mk_iff]
  simp [h]

/-- A diagonal unit reduces to its class modulo `pⁿ`. -/
@[simp] theorem reduction_diagonal (n : ℕ) (u : Rˣ) :
    reduction R K p n (diagonal R K p u) =
      Units.map (Ideal.Quotient.mk (Ideal.span {((p ^ n : ℕ) : R)})) u := by
  rw [Units.ext_iff, Units.coe_map, MonoidHom.coe_ofClass,
    coe_reduction_eq_mk R K p n _ u.val (diagonal_apply u)]

/-- Negating every component negates the residue modulo `pⁿ`. -/
@[simp] theorem reduction_neg (n : ℕ) (u : LocalUnitsAt R K p) :
    reduction R K p n (-u) = -reduction R K p n u := by
  rw [← neg_one_mul u, ← diagonal_neg_one, map_mul]
  rw [reduction_diagonal, Units.map_neg_one, neg_one_mul]

/-- Every residue unit lifts, including at level zero where the quotient ring is zero. -/
theorem reduction_surjective (n : ℕ) : Function.Surjective (reduction R K p n) := by
  intro u
  obtain ⟨x, hx⟩ := units_map_integralAdelesToQuotient_surjective K
    (N := Ideal.span {((p ^ n : ℕ) : R)}) (by simp [NeZero.ne (p : R)]) u
  refine ⟨fun v ↦ Units.map (integralProj K v.val).toMonoidHom x, Units.ext ?_⟩
  rw [coe_reduction, ← hx, Units.coe_map, MonoidHom.coe_ofClass]
  refine integralAdelesToQuotient_eq_of_forall_integralProj_eq _ fun v hv ↦ ?_
  rw [Nat.cast_pow, ← Ideal.span_singleton_pow] at hv
  have hd := Ideal.dvd_iff_le.mpr (Ideal.IsPrime.le_of_pow_le hv)
  rw [integralProj_toIntegralAdelesUnits_of_dvd _ _ hd]
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

/-- The kernel is the preimage of the principal unit group of the completed ideal `(pⁿ)`. -/
theorem ker_reduction (n : ℕ) :
    (reduction R K p n).ker =
      (completedIdeal K (Ideal.span {((p ^ n : ℕ) : R)})).principalUnitGroup.comap
        (toIntegralAdelesUnits R K p) := by
  rw [reduction, ← MonoidHom.comap_ker, ← Ideal.principalUnitGroup_ker,
    ker_integralAdelesToQuotient]

/-- Reduction modulo the unit ideal is trivial. -/
-- Keep this as a rewrite: simplifying the dependent codomain also rewrites `p ^ 0`.
theorem reduction_zero (u : LocalUnitsAt R K p) : reduction R K p 0 u = 1 := by
  rw [← MonoidHom.mem_ker, ker_reduction]
  simp

/-- Each finite-level congruence kernel is open. -/
theorem isOpen_ker_reduction (n : ℕ) :
    IsOpen ((reduction R K p n).ker : Set (LocalUnitsAt R K p)) := by
  rw [ker_reduction, Subgroup.coe_comap]
  exact (Ideal.isOpen_principalUnitGroup (isOpen_completedIdeal K
    (N := Ideal.span {((p ^ n : ℕ) : R)}) (by simp [NeZero.ne (p : R)]))).preimage
      continuous_toIntegralAdelesUnits

/-- Congruence kernels decrease as the exponent grows. -/
theorem ker_reduction_antitone : Antitone fun n ↦ (reduction R K p n).ker := by
  intro m n h
  simp only [ker_reduction, ↓completedIdeal_span_natCast, Nat.cast_pow, ← Ideal.span_singleton_pow]
  exact Subgroup.comap_mono (Ideal.principalUnitGroup_pow_antitone _ h)

/-- Congruence kernels form a neighbourhood basis at one in the product of local units. -/
theorem hasBasis_nhds_one_ker_reduction :
    (𝓝 (1 : LocalUnitsAt R K p)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ ((reduction R K p n).ker : Set (LocalUnitsAt R K p)) := by
  have hb := hasBasis_iInf_principal (SetLike.coe_mono.comp_antitone
    (ker_reduction_antitone R K p)).directed_ge
  refine (𝓝 _).basis_sets.to_hasBasis' (hb.le_iff.mp ?_) fun n _ ↦
    (isOpen_ker_reduction R K p n).mem_nhds (one_mem _)
  -- Test convergence along the kernel filter in each local ring of integers.
  refine tendsto_id'.mp (tendsto_pi_nhds.mpr fun v ↦ ?_)
  have hv := v.val.isAdic_maximalIdeal_adicCompletionIntegers (K := K)
  have := IsOpenUnits.of_isAdic hv (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge
  rw [IsOpenUnits.isOpenEmbedding_unitsVal.tendsto_nhds_iff, Pi.one_apply, Units.val_one,
    ← tendsto_sub_nhds_zero_iff]
  refine (hb.tendsto_iff hv.hasBasis_nhds_zero).mpr fun n _ ↦ ⟨n, trivial, fun u hu ↦ ?_⟩
  have hp := Ideal.dvd_span_singleton.mp v.property
  rw [← v.val.under_maximalIdeal_adicCompletionIntegers (K := K), Ideal.mem_under,
    map_natCast] at hp
  refine Ideal.mem_of_dvd _ ?_ (Ideal.pow_mem_pow hp n)
  simpa only [Function.comp_apply, id_eq, map_one] using (coe_reduction_eq_mk_iff R K p n u 1).mp
    (by simp [MonoidHom.mem_ker.mp hu]) v

/-- The reductions separate local units. -/
theorem eq_one_of_forall_reduction_eq_one (u : LocalUnitsAt R K p)
    (h : ∀ n, reduction R K p n u = 1) : u = 1 :=
  pure_le_nhds_iff.mp <| (hasBasis_nhds_one_ker_reduction R K p).ge_iff.mpr
    fun n _ ↦ mem_pure.mpr (MonoidHom.mem_ker.mpr (h n))

/-- A tuple belongs to the closure of a diagonal subgroup exactly when its residue lies
in the subgroup's image at every level. -/
theorem mem_topologicalClosure_map_diagonal_iff (H : Subgroup Rˣ) (u : LocalUnitsAt R K p) :
    u ∈ (H.map (diagonal R K p)).topologicalClosure ↔
      ∀ n, reduction R K p n u ∈
        H.map (Units.map (Ideal.Quotient.mk (Ideal.span {((p ^ n : ℕ) : R)}))) := by
  rw [Subgroup.mem_topologicalClosure_iff_forall_mem_map_of_hasBasis_ker _
    (hasBasis_nhds_one_ker_reduction R K p)]
  simp only [forall_const, Subgroup.map_map, Subgroup.mem_map, MonoidHom.comp_apply,
    reduction_diagonal]

end

variable (K : Type*) [Field K] [NumberField K] (p : ℕ) [NeZero p] in
/-- For number fields, the transition from residue units modulo `pⁿ` to those modulo `pᵐ`
sends reduction at level `n` to reduction at level `m`. -/
@[simp] theorem finiteUnitsMap_reduction {m n : ℕ}
    (h : (Modulus.spanNat K (p ^ m)).finitePart ∣ (Modulus.spanNat K (p ^ n)).finitePart)
    (u : LocalUnitsAt (𝓞 K) K p) :
    finiteUnitsMap h (reduction (𝓞 K) K p n u) = reduction (𝓞 K) K p m u := by
  apply Units.ext
  refine (coe_finiteUnitsMap h _).trans ?_
  rw [coe_reduction, coe_reduction]
  -- The finite part of each spanNat modulus is definitionally the corresponding span.
  exact factor_integralAdelesToQuotient (Ideal.le_of_dvd h)
    (Modulus.spanNat K (p ^ n)).finitePart_ne_bot _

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

end TauCeti.GlobalNumberFields.LocalUnitsAt
