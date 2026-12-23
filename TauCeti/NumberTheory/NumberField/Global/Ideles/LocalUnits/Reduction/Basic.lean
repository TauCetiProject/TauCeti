/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalUnits.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Residue.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Divisibility
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Group.Profinite.Limit

/-!
# Reduction of local units above a rational integer

For a nonzero natural number `p`, extend a tuple of local units by one off the primes dividing `p`.
Reduction of this integral adele by `integralAdelesToQuotient` gives compatible surjections onto the
residue units modulo `pⁿ`. Equality to an integer residue is congruence at each place over
`p`. The kernels form a neighbourhood basis at one. The closure of the diagonal image
of a subgroup of global units is determined by its images at all finite levels.
-/

public noncomputable section

open NumberField IsDedekindDomain FiniteAdeleRing
open Topology

namespace TauCeti.GlobalNumberFields

namespace LocalUnitsAt

section

variable (K : Type*) [Field K] [NumberField K] (p : ℕ) [NeZero p]

/-- Reduction modulo `pⁿ` of the local units above `p`. -/
def reduction (n : ℕ) : LocalUnitsAt K p →* (𝓞 K ⧸ (Modulus.spanNat K (p ^ n)).finitePart)ˣ :=
  (Units.map (integralAdelesToQuotient K
    (Modulus.spanNat K (p ^ n)).finitePart_ne_bot).toMonoidHom).comp (toIntegralAdeles K p)

@[simp] theorem coe_reduction (n : ℕ) (u : LocalUnitsAt K p) :
    (reduction K p n u).val = integralAdelesToQuotient K
      (Modulus.spanNat K (p ^ n)).finitePart_ne_bot (toIntegralAdeles K p u).val := by
  simp only [reduction, MonoidHom.comp_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass]

@[simp] theorem finiteUnitsMap_reduction {m n : ℕ}
    (h : (Modulus.spanNat K (p ^ m)).finitePart ∣ (Modulus.spanNat K (p ^ n)).finitePart)
    (u : LocalUnitsAt K p) : finiteUnitsMap h (reduction K p n u) = reduction K p m u := by
  ext
  simp

/-- Reduction agrees with an integer exactly when each component is congruent to it. -/
theorem coe_reduction_eq_mk_iff (n : ℕ) (u : LocalUnitsAt K p) (a : 𝓞 K) :
    (reduction K p n u).val = Ideal.Quotient.mk _ a ↔ ∀ v : Places K p,
      (p : v.val.adicCompletionIntegers K) ^ n ∣
        (u v).val - algebraMap (𝓞 K) (v.val.adicCompletionIntegers K) a := by
  rw [coe_reduction, ← integralAdelesToQuotient_algebraMap (K := K)
    (Modulus.spanNat K (p ^ n)).finitePart_ne_bot, integralAdelesToQuotient_eq_iff,
    Modulus.spanNat_finitePart, completedIdeal_span_natCast, Ideal.mem_span_singleton,
    dvd_iff_forall_integralProj_dvd]
  have he (v : Places K p) : integralProj K v.val (toIntegralAdeles K p u).val = (u v).val :=
    Subtype.ext (by rw [coe_integralProj_apply, toIntegralAdeles_apply_of_dvd _ _ v.property])
  simp only [map_pow, map_natCast, Nat.cast_pow, map_sub, integralProj_algebraMap]
  refine ⟨fun h v ↦ he v ▸ h v.val, fun h v ↦ ?_⟩
  by_cases hv : v.asIdeal ∣ Ideal.span {(p : 𝓞 K)}
  · simpa only [← he] using h ⟨v, hv⟩
  · rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hv
    exact (((v.isUnit_natCast_adicCompletionIntegers_iff p).mpr hv).pow n).dvd

/-- A tuple agreeing with an integer at all primes over `p` has its residue at every level. -/
theorem coe_reduction_eq_mk (n : ℕ) (u : LocalUnitsAt K p) (a : 𝓞 K)
    (h : ∀ v, (u v).val = algebraMap (𝓞 K) (v.val.adicCompletionIntegers K) a) :
    (reduction K p n u).val = Ideal.Quotient.mk _ a := by
  rw [coe_reduction_eq_mk_iff]
  simp [h]

@[simp] theorem reduction_diagonal (n : ℕ) (u : (𝓞 K)ˣ) :
    reduction K p n (diagonal K p u) =
      Units.map (Ideal.Quotient.mk (Modulus.spanNat K (p ^ n)).finitePart) u := by
  rw [Units.ext_iff, Units.coe_map, MonoidHom.coe_ofClass,
    coe_reduction_eq_mk K p n _ u.val (diagonal_apply u)]

@[simp] theorem reduction_neg (n : ℕ) (u : LocalUnitsAt K p) :
    reduction K p n (-u) = -reduction K p n u := by
  rw [← neg_one_mul u, ← diagonal_neg_one, map_mul, reduction_diagonal, Units.map_neg_one,
    neg_one_mul]

/-- Every residue unit lifts, including at level zero where the quotient ring is zero. -/
theorem reduction_surjective (n : ℕ) : Function.Surjective (reduction K p n) := by
  by_cases hn : n = 0
  · subst n
    have := Ideal.Quotient.subsingleton_iff.mpr
      (by simp : (Modulus.spanNat K (p ^ 0)).finitePart = ⊤)
    exact Function.surjective_to_subsingleton _
  intro u
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective u.val
  have hv (v : LocalUnitsAt.Places K p) :
      IsUnit (algebraMap (𝓞 K) (v.val.adicCompletionIntegers K) a) := by
    refine v.val.isUnit_algebraMap_adicCompletionIntegers_of_isUnit_mk
      (I := (Modulus.spanNat K (p ^ n)).finitePart) ?_ (ha.symm ▸ u.isUnit)
    rw [Modulus.spanNat_pow_finitePart]
    exact Ideal.le_of_dvd (v.property.trans (dvd_pow_self _ hn))
  exact ⟨fun v ↦ (hv v).unit, Units.ext ((coe_reduction_eq_mk K p n _ a
    (fun v ↦ (hv v).unit_spec)).trans ha)⟩

theorem mem_ker_reduction_iff (n : ℕ) (u : LocalUnitsAt K p) :
    u ∈ (reduction K p n).ker ↔ (toIntegralAdeles K p u).val - 1 ∈
      completedIdeal K (Modulus.spanNat K (p ^ n)).finitePart := by
  simp only [MonoidHom.mem_ker, Units.ext_iff, coe_reduction, Units.val_one,
    ← integralAdelesToQuotient_eq_iff (Modulus.spanNat K (p ^ n)).finitePart_ne_bot, map_one]

/-- Reduction modulo the unit ideal is trivial. -/
-- The dependent codomain contains `p ^ 0`, which simplifies before the application.
theorem reduction_zero (u : LocalUnitsAt K p) : reduction K p 0 u = 1 := by
  rw [← MonoidHom.mem_ker, mem_ker_reduction_iff]
  simp

theorem isOpen_ker_reduction (n : ℕ) :
    IsOpen ((reduction K p n).ker : Set (LocalUnitsAt K p)) := by
  have ho := (isOpen_completedIdeal K (Modulus.spanNat K (p ^ n)).finitePart_ne_bot).preimage
    ((continuous_val_toIntegralAdeles (K := K) (p := p)).sub (continuous_const (y := 1)))
  exact (congrArg IsOpen (Set.ext (mem_ker_reduction_iff K p n))).mpr ho

theorem antitone_ker_reduction : Antitone fun n ↦ (reduction K p n).ker := by
  intro m n h u hu
  rw [MonoidHom.mem_ker, ← finiteUnitsMap_reduction K p
    (Modulus.dvd_iff.mp (Modulus.spanNat_pow_dvd_spanNat_pow p h)).1, MonoidHom.mem_ker.mp hu,
    map_one]

/-- The reductions separate local units. -/
theorem eq_one_of_forall_reduction_eq_one (u : LocalUnitsAt K p)
    (h : ∀ n, reduction K p n u = 1) : u = 1 := by
  funext v
  apply Units.ext
  have hv : Ideal.span {(p : v.val.adicCompletionIntegers K)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top, v.val.isUnit_natCast_adicCompletionIntegers_iff, not_not]
    exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.le_of_dvd v.property)
  rw [Pi.one_apply, Units.val_one, ← sub_eq_zero, ← Ideal.mem_bot,
    ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ hv, Submodule.mem_iInf]
  intro n
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  simpa only [map_one] using (coe_reduction_eq_mk_iff K p n u 1).mp (by simp [h]) v

/-- Congruence kernels give the product topology at the identity. -/
theorem hasBasis_nhds_one_ker_reduction :
    (𝓝 (1 : LocalUnitsAt K p)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ ((reduction K p n).ker : Set (LocalUnitsAt K p)) := by
  refine (hasAntitoneBasis_nhds_one_of_iInf_eq_bot (antitone_ker_reduction K p)
    (isOpen_ker_reduction K p) ?_).toHasBasis
  simp only [Subgroup.eq_bot_iff_forall, Subgroup.mem_iInf, MonoidHom.mem_ker]
  exact eq_one_of_forall_reduction_eq_one K p

/-- The closure of a diagonal subgroup consists of the tuples lying in its image
at every finite level. -/
theorem mem_topologicalClosure_map_diagonal_iff (H : Subgroup (𝓞 K)ˣ) (u : LocalUnitsAt K p) :
    u ∈ (H.map (diagonal K p)).topologicalClosure ↔
      ∀ n, reduction K p n u ∈
        H.map (Units.map (Ideal.Quotient.mk (Modulus.spanNat K (p ^ n)).finitePart)) := by
  rw [Subgroup.mem_topologicalClosure_iff_forall_mem_map_of_hasBasis_ker _
    (hasBasis_nhds_one_ker_reduction K p)]
  simp only [forall_const, Subgroup.map_map, Subgroup.mem_map, MonoidHom.comp_apply,
    reduction_diagonal]

end

variable (K : Type*) [Field K] [IsDedekindDomain (𝓞 K)] [IsFractionRing (𝓞 K) K] (p : ℕ)

/-- Extension by one reduces to one modulo every nonzero ideal prime to `(p)`. -/
theorem integralAdelesToQuotient_toIntegralAdeles_eq_one_of_isCoprime
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hc : IsCoprime I (Ideal.span {(p : 𝓞 K)}))
    (u : LocalUnitsAt K p) : integralAdelesToQuotient K hI (toIntegralAdeles K p u).val = 1 := by
  rw [← map_one (integralAdelesToQuotient K hI)]
  refine integralAdelesToQuotient_eq_of_forall_integralProj_eq _ fun v hv ↦ Subtype.ext ?_
  rw [coe_integralProj_apply, map_one, OneMemClass.coe_one]
  exact toIntegralAdeles_apply_of_not_dvd _ _ fun h ↦
    v.prime.not_isUnit (hc.isUnit_of_dvd' (Ideal.dvd_iff_le.mpr hv) h)

end LocalUnitsAt

end TauCeti.GlobalNumberFields
