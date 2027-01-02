/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.QuantumGroups.UqSl2.TypeOne.Closure

/-!
# Positive and negative parts of native quantum group representations

Integral weights of a fixed sign span a submodule: E and F shift their exponents by two,
and K and K⁻¹ preserve each weight space. At a generic parameter the two parts of a
finite-dimensional representation give its internal direct sum decomposition.

## References

* J. C. Jantzen, Lectures on Quantum Groups, Sections 5.2--5.4.
-/

public noncomputable section

namespace TauCeti.UqSl2

open Submodule BialgebraModule

variable (q : ℂ) [Fact (q ≠ 0)] (V : Type*) [AddCommGroup V] [Module ℂ V]
  [Module (UqSl2 q) V] [IsScalarTower ℂ (UqSl2 q) V]

/-- The native submodule spanned by weight spaces of a fixed sign. Its underlying complex
subspace is exactly the sum of those weight spaces. -/
@[expose]
def signedWeightSubmodule (ε : ℤˣ) : Submodule (UqSl2 q) V where
  carrier := (⨆ n : ℤ, weightSpace q V (ε * q ^ n) : Submodule ℂ V)
  zero_mem' := zero_mem _
  add_mem' := add_mem
  smul_mem' a v hv := by
    let U := ⨆ n : ℤ, weightSpace q V (ε * q ^ n)
    have hE : U ≤ U.comap (Algebra.lsmul ℂ ℂ V (e q)) := by
      refine iSup_le fun n v hv => ?_
      change e q • v ∈ U
      exact (le_iSup (fun n : ℤ => weightSpace q V (ε * q ^ n)) (n + 2))
        (by simpa only [zpow_add₀ (Fact.out : q ≠ 0), zpow_ofNat,
          mul_assoc, mul_comm, mul_left_comm] using e_smul_mem_weightSpace hv)
    have hF : U ≤ U.comap (Algebra.lsmul ℂ ℂ V (f q)) := by
      refine iSup_le fun n v hv => ?_
      change f q • v ∈ U
      exact (le_iSup (fun n : ℤ => weightSpace q V (ε * q ^ n)) (n - 2))
        (by simpa only [zpow_sub₀ (Fact.out : q ≠ 0), zpow_ofNat, div_eq_mul_inv, inv_pow,
          mul_assoc, mul_comm, mul_left_comm] using f_smul_mem_weightSpace hv)
    have hK : U ≤ U.comap (Algebra.lsmul ℂ ℂ V (k q)) := by
      refine iSup_le fun n v hv => ?_
      change k q • v ∈ U
      rw [mem_weightSpace_iff.mp hv]
      exact U.smul_mem _ ((le_iSup (fun n : ℤ => weightSpace q V (ε * q ^ n)) n) hv)
    have hI : U ≤ U.comap (Algebra.lsmul ℂ ℂ V (kInv q)) := by
      refine iSup_le fun n v hv => ?_
      change kInv q • v ∈ U
      rw [kInv_smul_of_mem_weightSpace hv]
      exact U.smul_mem _ ((le_iSup (fun n : ℤ => weightSpace q V (ε * q ^ n)) n) hv)
    exact U.smul_mem_of_uqSl2_generators
      (fun _ hx => hE hx) (fun _ hx => hF hx)
      (fun _ hx => hK hx) (fun _ hx => hI hx) a hv

/-- Restricting the scalar ring recovers exactly the span of the signed integral weight spaces. -/
@[simp]
theorem signedWeightSubmodule_restrictScalars (ε : ℤˣ) :
    (signedWeightSubmodule q V ε).restrictScalars ℂ =
      ⨆ n : ℤ, weightSpace q V (ε * q ^ n) := by
  ext v
  rfl

/-- A signed part is a weight module with precisely the prescribed sign of integral weights. -/
theorem isWeightModule_signedWeightSubmodule (ε : ℤˣ) :
    IsWeightModule q (signedWeightSubmodule q V ε) (Set.range fun n : ℤ => ε * q ^ n) := by
  let N := signedWeightSubmodule q V ε
  let A := ⨆ n : ℤ, weightSpace q N (ε * q ^ n)
  let φ := N.subtype.restrictScalars ℂ
  have hle (n : ℤ) : weightSpace q V (ε * q ^ n) ≤
      (weightSpace q N (ε * q ^ n)).map φ := by
    intro v hv
    have hvN : v ∈ N := by
      change v ∈ ⨆ n : ℤ, weightSpace q V (ε * q ^ n)
      exact (le_iSup (fun n : ℤ => weightSpace q V (ε * q ^ n)) n) hv
    refine ⟨⟨v, hvN⟩, ?_, rfl⟩
    exact mem_weightSpace_iff.mpr (Subtype.ext (mem_weightSpace_iff.mp hv))
  have hs : N.restrictScalars ℂ ≤ A.map φ := by
    rw [signedWeightSubmodule_restrictScalars]
    exact iSup_le fun n => (hle n).trans
      (Submodule.map_mono (le_iSup (fun n : ℤ => weightSpace q N (ε * q ^ n)) n))
  refine isWeightModule_iff.mpr ?_
  rw [iSup_range]
  apply top_unique
  intro v _
  obtain ⟨w, hw, he⟩ := hs v.property
  exact (Subtype.ext he : w = v) ▸ hw

omit [Fact (q ≠ 0)] in
/-- Maps in either direction between positive and negative weight modules vanish at generic q. -/
theorem linearMap_eq_zero_of_positive_negative {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Module (UqSl2 q) W] [IsScalarTower ℂ (UqSl2 q) W]
    (hq : IsGenericQuantumParameter q) (hV : IsTypeOne q V)
    (hW : IsWeightModule q W (Set.range fun n : ℤ => -q ^ n))
    (φ : V →ₗ[UqSl2 q] W) (ψ : W →ₗ[UqSl2 q] V) : φ = 0 ∧ ψ = 0 :=
  ⟨hV.linearMap_eq_zero hW (disjoint_positive_negative_weights hq) φ,
    hW.linearMap_eq_zero hV (disjoint_positive_negative_weights hq).symm ψ⟩

/-- The positive and negative native submodules have zero intersection at a generic parameter. -/
theorem disjoint_signedWeightSubmodule (hq : IsGenericQuantumParameter q) :
    Disjoint (signedWeightSubmodule q V 1) (signedWeightSubmodule q V (-1)) := by
  let P := signedWeightSubmodule q V 1
  let N := signedWeightSubmodule q V (-1)
  have hP : IsTypeOne q P := by
    simpa using isWeightModule_signedWeightSubmodule q V 1
  have hN : IsWeightModule q N (Set.range fun n : ℤ => -q ^ n) := by
    simpa using isWeightModule_signedWeightSubmodule q V (-1)
  let I := N.comap P.subtype
  let φ : I →ₗ[UqSl2 q] N :=
    (P.subtype.comp I.subtype).codRestrict N (fun x => x.property)
  have hφ := (hP.submodule I).linearMap_eq_zero hN
    (disjoint_positive_negative_weights hq) φ
  refine Submodule.disjoint_def.mpr fun v hvP hvN => ?_
  exact congrArg Subtype.val (LinearMap.congr_fun hφ (⟨⟨v, hvP⟩, hvN⟩ : I))

/-- A signed weight module is the sum of its positive and negative native submodules. -/
theorem sup_signedWeightSubmodule (hV : IsSignedTypeOne q V) :
    signedWeightSubmodule q V 1 ⊔ signedWeightSubmodule q V (-1) = ⊤ := by
  apply top_unique
  intro v _
  have hv : v ∈ ⨆ (ε : ℤˣ) (n : ℤ), weightSpace q V (ε * q ^ n) :=
    (isSignedTypeOne_iff.mp hV) ▸ mem_top
  have hle : (⨆ (ε : ℤˣ) (n : ℤ), weightSpace q V (ε * q ^ n)) ≤
      (signedWeightSubmodule q V 1 ⊔ signedWeightSubmodule q V (-1)).restrictScalars ℂ := by
    refine iSup₂_le fun ε n => ?_
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact (le_iSup (fun n : ℤ => weightSpace q V ((1 : ℤˣ) * q ^ n)) n).trans
        ((signedWeightSubmodule q V 1).restrictScalars_mono ℂ le_sup_left)
    · exact (le_iSup (fun n : ℤ => weightSpace q V ((-1 : ℤˣ) * q ^ n)) n).trans
        ((signedWeightSubmodule q V (-1)).restrictScalars_mono ℂ le_sup_right)
  exact hle hv

/-- Every finite-dimensional native module is the direct sum of its positive and negative parts
at a generic parameter, witnessed by complementary UqSl2-submodules. -/
theorem isCompl_signedWeightSubmodule [FiniteDimensional ℂ V]
    (hq : IsGenericQuantumParameter q) :
    IsCompl (signedWeightSubmodule q V 1) (signedWeightSubmodule q V (-1)) := by
  have hV : IsSignedTypeOne q V :=
    ((isSignedTypeOne_and_forall_exists_pow_smul_eq_zero_iff_isLocallyFiniteModule hq).mpr
      inferInstance).1
  exact ⟨disjoint_signedWeightSubmodule q V hq,
    codisjoint_iff.mpr (sup_signedWeightSubmodule q V hV)⟩

end TauCeti.UqSl2
