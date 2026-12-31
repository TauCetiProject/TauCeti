/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CharP.Lemmas
public import TauCeti.NumberTheory.LocalField.Unramified.Completion
public import TauCeti.RingTheory.RootsOfUnity.TateModule
import TauCeti.NumberTheory.LocalField.NatCastValuation
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
import TauCeti.Topology.Algebra.Valued.RootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Reduction of prime-to-residue-characteristic roots of unity

In any field extension, the maximal unramified subextension contains all roots of unity
of order prime to the residue characteristic. For the algebraic closure, reduction identifies
these roots with the roots of unity of the same order in the unramified residue field.
-/

public section

noncomputable section

open ValuativeRel IsLocalRing

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

section

variable (Ω : Type*) [Field Ω] [Algebra K Ω]

variable [IsSepClosed Ω] in
/-- Inside a separably closed extension, the maximal unramified extension contains a primitive
root of each order prime to the residue characteristic. -/
theorem primitiveRoots_nonempty_unramified {m : ℕ} (hm : m.Coprime (ringChar 𝓀[K])) :
    (primitiveRoots m (maximalUnramifiedExtension K Ω)).Nonempty := by
  have : NeZero m := ⟨ne_zero_of_coprime_ringChar hm⟩
  have : NeZero (m : Ω) := ⟨by
    rw [← map_natCast (algebraMap K Ω)]
    exact (map_ne_zero (algebraMap K Ω)).2 (natCast_ne_zero_of_coprime_ringChar hm)⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω m
  have hmem := mem_maximalUnramifiedExtension_of_pow_eq_one
    (K := K) ((CharP.prime_ringChar 𝓀[K]).coprime_iff_not_dvd.1 hm.symm) hz.pow_eq_one
  let ζ : maximalUnramifiedExtension K Ω := ⟨z, hmem⟩
  refine ⟨ζ, (mem_primitiveRoots (NeZero.pos m)).2 ?_⟩
  exact IsPrimitiveRoot.of_map_of_injective
    (f := algebraMap (maximalUnramifiedExtension K Ω) Ω)
    hz (algebraMap (maximalUnramifiedExtension K Ω) Ω).injective

/-- Inclusion into a field extension identifies the prime-to-residue-characteristic
roots of unity of its maximal unramified subextension with those of the ambient field. -/
def maximalUnramifiedRootsOfUnityEquiv {m : ℕ} (hm : m.Coprime (ringChar 𝓀[K])) :
    rootsOfUnity m (maximalUnramifiedExtension K Ω) ≃* rootsOfUnity m Ω := by
  have : NeZero m := ⟨ne_zero_of_coprime_ringChar hm⟩
  let f := algebraMap (maximalUnramifiedExtension K Ω) Ω
  refine MulEquiv.ofBijective (restrictRootsOfUnity f m)
    ⟨restrictRootsOfUnity_injective f m f.injective, ?_⟩
  intro ζ
  have hζ := (mem_rootsOfUnity' m (ζ : Ωˣ)).1 ζ.property
  have hmem := mem_maximalUnramifiedExtension_of_pow_eq_one
    (K := K) ((CharP.prime_ringChar 𝓀[K]).coprime_iff_not_dvd.1 hm.symm) hζ
  let z : maximalUnramifiedExtension K Ω := ⟨(ζ : Ωˣ), hmem⟩
  have hz : z ^ m = 1 := f.injective (by
    rw [map_pow, map_one]
    exact hζ)
  refine ⟨rootsOfUnity.mkOfPowEq z hz, Subtype.ext (Units.ext ?_)⟩
  rw [restrictRootsOfUnity_coe_apply, rootsOfUnity.coe_mkOfPowEq]
  rfl

/-- The forward equivalence sends a root of unity to its image in the ambient field. -/
@[simp] theorem coe_maximalUnramifiedRootsOfUnityEquiv_apply {m : ℕ}
    (hm : m.Coprime (ringChar 𝓀[K])) (ζ : rootsOfUnity m (maximalUnramifiedExtension K Ω)) :
    ((maximalUnramifiedRootsOfUnityEquiv Ω hm ζ : Ωˣ) : Ω) =
      (((ζ : (maximalUnramifiedExtension K Ω)ˣ) : maximalUnramifiedExtension K Ω) : Ω) := by
  rfl

/-- The inverse equivalence sends a root of unity to the same element in the maximal
unramified extension. -/
@[simp] theorem coe_maximalUnramifiedRootsOfUnityEquiv_symm_apply {m : ℕ}
    (hm : m.Coprime (ringChar 𝓀[K])) (ζ : rootsOfUnity m Ω) :
    ((((maximalUnramifiedRootsOfUnityEquiv Ω hm).symm ζ : (maximalUnramifiedExtension K Ω)ˣ) :
      maximalUnramifiedExtension K Ω) : Ω) = ((ζ : Ωˣ) : Ω) := by
  rw [← coe_maximalUnramifiedRootsOfUnityEquiv_apply Ω hm, MulEquiv.apply_symm_apply]

end

namespace MaxUnramifiedCompletion

private theorem isUnit_natCast_unramified {m : ℕ} (hm : m.Coprime (ringChar 𝓀[K])) :
    IsUnit (m : 𝒪[Unramified K]) := by
  have hu := (isUnit_natCast_iff_not_dvd (R := 𝒪[K])).2
    ((CharP.prime_ringChar 𝓀[K]).coprime_iff_not_dvd.1 hm.symm)
  simpa only [map_natCast] using hu.map (algebraMap 𝒪[K] 𝒪[Unramified K])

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
  (maximalUnramifiedRootsOfUnityEquiv (AlgebraicClosure K) hm).symm.trans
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
    (hz.trans (coe_maximalUnramifiedRootsOfUnityEquiv_symm_apply (AlgebraicClosure K) hm ζ).symm)

/-- Reduction evaluates as the residue of the integral representative of a root of unity. -/
theorem coe_rootsOfUnityReduction_apply {m : ℕ} (hm : m.Coprime (ringChar 𝓀[K]))
    (ζ : rootsOfUnity m (AlgebraicClosure K)) :
    ((rootsOfUnityReduction hm ζ : 𝓀[Unramified K]ˣ) : 𝓀[Unramified K]) =
      letI : NeZero m := ⟨ne_zero_of_coprime_ringChar hm⟩
      residue 𝒪[Unramified K]
        ((rootsOfUnityMulEquiv 𝒪[Unramified K] (Unramified K) m).symm
          ((maximalUnramifiedRootsOfUnityEquiv (AlgebraicClosure K) hm).symm ζ) :
          𝒪[Unramified K]ˣ) := by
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
    IntermediateField.algebraMap_apply, coe_maximalUnramifiedRootsOfUnityEquiv_symm_apply,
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

end MaxUnramifiedCompletion

end TauCeti
