/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CharP.Lemmas
public import TauCeti.NumberTheory.LocalField.Unramified.Completion
public import TauCeti.RingTheory.RootsOfUnity.TateModule
import TauCeti.NumberTheory.LocalField.RootsOfUnity.AlgebraicClosure
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
import TauCeti.Topology.Algebra.Valued.RootsOfUnity

/-!
# Reduction of prime-to-residue-characteristic roots of unity

Every root of unity in the algebraic closure whose order is prime to the residue characteristic
lies in the maximal unramified extension. Reduction identifies these roots with the roots of
unity of the same order in the residue field of that extension.
-/

public section

noncomputable section

open ValuativeRel IsLocalRing

namespace TauCeti.MaxUnramifiedCompletion

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private theorem isUnit_natCast_unramified {m : ℕ} (hm : m.Coprime (ringChar 𝓀[K])) :
    IsUnit (m : 𝒪[Unramified K]) := by
  have hu := (isUnit_natCast_iff_not_dvd (R := 𝒪[K])).2
    ((CharP.prime_ringChar 𝓀[K]).coprime_iff_not_dvd.1 hm.symm)
  simpa only [map_natCast] using hu.map (algebraMap 𝒪[K] 𝒪[Unramified K])

/-- The maximal unramified extension contains a primitive root of each order prime to
the residue characteristic. -/
theorem primitiveRoots_nonempty_unramified {m : ℕ}
    (hm : m.Coprime (ringChar 𝓀[K])) : (primitiveRoots m (Unramified K)).Nonempty := by
  have : NeZero m := ⟨ne_zero_of_coprime_ringChar hm⟩
  have := hasEnoughRootsOfUnity_algebraicClosure_of_coprime_ringChar K hm
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) m
  have hmem := mem_maximalUnramifiedExtension_of_pow_eq_one
    (K := K) ((CharP.prime_ringChar 𝓀[K]).coprime_iff_not_dvd.1 hm.symm) hz.pow_eq_one
  let ζ : Unramified K := ⟨z, hmem⟩
  refine ⟨ζ, (mem_primitiveRoots (NeZero.pos m)).2 ?_⟩
  exact IsPrimitiveRoot.of_map_of_injective (f := algebraMap (Unramified K) (AlgebraicClosure K))
    hz (algebraMap (Unramified K) (AlgebraicClosure K)).injective

/-- The inclusion of the maximal unramified extension identifies its roots of unity of
prime-to-residue-characteristic order with those in the algebraic closure. -/
def rootsOfUnityEquivAlgebraicClosure {m : ℕ} (hm : m.Coprime (ringChar 𝓀[K])) :
    rootsOfUnity m (Unramified K) ≃* rootsOfUnity m (AlgebraicClosure K) :=
  have : NeZero m := ⟨ne_zero_of_coprime_ringChar hm⟩
  rootsOfUnityEquivOfPrimitiveRoots (algebraMap (Unramified K) (AlgebraicClosure K)).injective
    (primitiveRoots_nonempty_unramified hm)

/-- The forward equivalence sends a root of unity to its image in the algebraic closure. -/
@[simp] theorem coe_rootsOfUnityEquivAlgebraicClosure_apply {m : ℕ}
    (hm : m.Coprime (ringChar 𝓀[K])) (ζ : rootsOfUnity m (Unramified K)) :
    ((rootsOfUnityEquivAlgebraicClosure hm ζ : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) =
      (((ζ : (Unramified K)ˣ) : Unramified K) : AlgebraicClosure K) := by
  have : NeZero m := ⟨ne_zero_of_coprime_ringChar hm⟩
  exact val_rootsOfUnityEquivOfPrimitiveRoots_apply_coe
    (algebraMap (Unramified K) (AlgebraicClosure K)).injective
    (primitiveRoots_nonempty_unramified hm) ζ

/-- The inverse equivalence sends a root of unity to the same element in the maximal
unramified extension. -/
@[simp] theorem coe_rootsOfUnityEquivAlgebraicClosure_symm_apply {m : ℕ}
    (hm : m.Coprime (ringChar 𝓀[K])) (ζ : rootsOfUnity m (AlgebraicClosure K)) :
    ((((rootsOfUnityEquivAlgebraicClosure hm).symm ζ : (Unramified K)ˣ) :
      Unramified K) : AlgebraicClosure K) = ((ζ : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) := by
  have : NeZero m := ⟨ne_zero_of_coprime_ringChar hm⟩
  rw [← IntermediateField.algebraMap_apply]
  exact rootsOfUnityEquivOfPrimitiveRoots_symm_apply
    (algebraMap (Unramified K) (AlgebraicClosure K)).injective
    (primitiveRoots_nonempty_unramified hm) ζ

/-- The valued structure uses the valuation of the existing valuative relation, so the two
integer rings coincide. -/
local instance : Valued (Unramified K) (ValueGroupWithZero (Unramified K)) :=
  Valued.mk' (valuation (Unramified K))

local instance : HenselianLocalRing (Valued.integer (Unramified K)) :=
  unramifiedHenselianLocalRing

/-- Prime-to-residue-characteristic roots of unity in the algebraic closure reduce
isomorphically to roots of unity in the residue field of the maximal unramified extension. -/
def rootsOfUnityReduction {m : ℕ} (hm : m.Coprime (ringChar 𝓀[K])) :
    rootsOfUnity m (AlgebraicClosure K) ≃* rootsOfUnity m 𝓀[Unramified K] :=
  (rootsOfUnityEquivAlgebraicClosure hm).symm.trans
    (Valued.rootsOfUnityResidueEquiv (isUnit_natCast_unramified hm))

/-- Reduction of a root of unity is the residue of any integer of the maximal unramified
extension with that image in the algebraic closure. -/
theorem coe_rootsOfUnityReduction_apply_of_algebraMap_eq {m : ℕ}
    (hm : m.Coprime (ringChar 𝓀[K])) (ζ : rootsOfUnity m (AlgebraicClosure K))
    {z : 𝒪[Unramified K]}
    (hz : algebraMap (Unramified K) (AlgebraicClosure K) (z : Unramified K) =
      ((ζ : (AlgebraicClosure K)ˣ) : AlgebraicClosure K)) :
    ((rootsOfUnityReduction hm ζ : 𝓀[Unramified K]ˣ) : 𝓀[Unramified K]) =
      residue 𝒪[Unramified K] z := by
  unfold rootsOfUnityReduction
  rw [MulEquiv.trans_apply]
  apply Valued.coe_rootsOfUnityResidueEquiv_apply_of_coe_eq
  exact (algebraMap (Unramified K) (AlgebraicClosure K)).injective
    (hz.trans (coe_rootsOfUnityEquivAlgebraicClosure_symm_apply hm ζ).symm)

/-- Reduction evaluates as the residue of the integral representative of a root of unity. -/
theorem coe_rootsOfUnityReduction_apply {m : ℕ} (hm : m.Coprime (ringChar 𝓀[K]))
    (ζ : rootsOfUnity m (AlgebraicClosure K)) :
    ((rootsOfUnityReduction hm ζ : 𝓀[Unramified K]ˣ) : 𝓀[Unramified K]) =
      letI : NeZero m := ⟨ne_zero_of_coprime_ringChar hm⟩
      residue 𝒪[Unramified K]
        ((rootsOfUnityMulEquiv 𝒪[Unramified K] (Unramified K) m).symm
          ((rootsOfUnityEquivAlgebraicClosure hm).symm ζ) : 𝒪[Unramified K]ˣ) := by
  have : NeZero m := ⟨ne_zero_of_coprime_ringChar hm⟩
  unfold rootsOfUnityReduction
  rw [MulEquiv.trans_apply, Valued.coe_rootsOfUnityResidueEquiv_apply]
  -- The local valued structure uses the valuation of the existing valuative relation.
  rfl

/-- Reduction of a prime-to-residue-characteristic root of unity commutes with the power
map between divisible orders. -/
theorem rootsOfUnityReduction_rootsOfUnityPowOfDvd {m n : ℕ}
    (hm : m.Coprime (ringChar 𝓀[K])) (hn : n.Coprime (ringChar 𝓀[K]))
    (h : n ∣ m) (ζ : rootsOfUnity m (AlgebraicClosure K)) :
    rootsOfUnityReduction hn (rootsOfUnityPowOfDvd h ζ) =
      rootsOfUnityPowOfDvd h (rootsOfUnityReduction hm ζ) := by
  apply Subtype.ext
  apply Units.ext
  rw [coe_rootsOfUnityPowOfDvd_apply, Units.val_pow_eq_pow_val,
    coe_rootsOfUnityReduction_apply, coe_rootsOfUnityReduction_apply, ← map_pow]
  congr 1
  apply IsFractionRing.injective 𝒪[Unramified K] (Unramified K)
  apply (algebraMap (Unramified K) (AlgebraicClosure K)).injective
  simp only [map_pow, algebraMap_rootsOfUnityMulEquiv_symm_apply,
    IntermediateField.algebraMap_apply, coe_rootsOfUnityEquivAlgebraicClosure_symm_apply,
    coe_rootsOfUnityPowOfDvd_apply, Units.val_pow_eq_pow_val]

/-- Reduction preserves the power relation between divisible levels of the tame Tate module. -/
theorem coe_rootsOfUnityReduction_proj_pow_div
    (x : PrimeToPTateModule (ringChar 𝓀[K]) (AlgebraicClosure K))
    {m n : {m : ℕ // m ≠ 0 ∧ m.Coprime (ringChar 𝓀[K])}} (h : (n : ℕ) ∣ (m : ℕ)) :
    ((rootsOfUnityReduction m.property.2 (PrimeToPTateModule.proj m x) : 𝓀[Unramified K]ˣ) :
      𝓀[Unramified K]) ^ ((m : ℕ) / n) =
    ((rootsOfUnityReduction n.property.2 (PrimeToPTateModule.proj n x) : 𝓀[Unramified K]ˣ) :
      𝓀[Unramified K]) := by
  have hproj : rootsOfUnityPowOfDvd h (PrimeToPTateModule.proj m x) =
      PrimeToPTateModule.proj n x :=
    Subtype.ext ((coe_rootsOfUnityPowOfDvd_apply h _).trans (PrimeToPTateModule.proj_pow_div x h))
  rw [← Units.val_pow_eq_pow_val, ← coe_rootsOfUnityPowOfDvd_apply h,
    ← rootsOfUnityReduction_rootsOfUnityPowOfDvd m.property.2 n.property.2 h, hproj]

end TauCeti.MaxUnramifiedCompletion
