/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Antisymmetrization
public import TauCeti.RingTheory.Kaehler.DualNumber

/-!
# The antisymmetrization map is not surjective on the dual numbers

For a nonzero commutative ring `k` and `A = k[ε] = k[x] ⧸ (x²)`, the module `Ω[A⁄k]` is generated
by `dε`, so `Ω²_{A/k} = ⋀² Ω[A⁄k]` is zero. But `HH_2(A/k)` is nonzero: the normalized cochain
`ψ(a₀, a₁, a₂) = a₀' a₁' a₂'`, where `a'` is the `ε`-coefficient of `a`, kills every Hochschild
boundary and takes the value `1` on the cycle `ε ⊗ ε ⊗ ε`. So `ε_2 : Ω²_{A/k} → HH_2(A/k)` is
not surjective, and Hochschild homology is not given by differential forms for this non-smooth
algebra.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits DualNumber TauCeti.normalizedHochschildChains
open scoped KaehlerDifferential

namespace TauCeti.Examples.HKRDualNumbers

variable (k : Type*) [CommRing k]

/-- The normalized Hochschild `2`-cochain `ψ(a₀, a₁, a₂) = a₀' a₁' a₂'` of `k[ε]`, where `a'` is
the `ε`-coefficient of `a`. It is normalized since the `ε`-coefficient of `1` is zero. -/
def epsCochain : normalizedHochschildCochains k k[ε] k 2 :=
  ⟨(MultilinearMap.mkPiAlgebra k (Fin 3) k).compLinearMap fun _ ↦ TrivSqZeroExt.sndHom k k,
    mem_normalizedHochschildCochains_iff.2 fun a i _ ha ↦
      by
        rw [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ha])⟩

/-- The cochain `ψ` is the product of the `ε`-coefficients of its arguments. -/
theorem epsCochain_apply (a : Fin 3 → k[ε]) :
    (epsCochain k).val a = (a 0).snd * (a 1).snd * (a 2).snd := by
  simp [epsCochain, Fin.prod_univ_three]

/-- The cochain `ψ` kills every Hochschild boundary. -/
theorem lift_epsCochain_comp_b : lift (epsCochain k) ∘ₗ b k k[ε] 2 = 0 := by
  refine hom_ext fun a ↦ ?_
  rw [LinearMap.comp_apply, b_tensor, map_sum, LinearMap.zero_apply]
  have hc (x : k[ε]) (f : Fin 2 → k[ε]) : (Fin.cons x f : Fin 3 → k[ε]) 2 = f 1 := by
    rw [← Fin.succ_one_eq_two, Fin.cons_succ]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hochschildFace_last]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, map_zsmul, lift_tensor, epsCochain_apply,
    hochschildFace_castSucc, hc]
  simp [Fin.contractNth_apply_of_lt, Fin.contractNth_apply_of_eq, Fin.contractNth_apply_of_gt]
  ring

/-- The cochain `ψ` takes the value `1` on `ε ⊗ ε ⊗ ε`. -/
theorem lift_epsCochain_tensor_eps : lift (epsCochain k) (tensor k k[ε] 2 fun _ ↦ ε) = 1 := by
  simp [epsCochain_apply]

/-- `ε ⊗ ε ⊗ ε` is a normalized Hochschild cycle, since `ε² = 0`. -/
theorem b_tensor_eps : b k k[ε] 1 (tensor k k[ε] 2 fun _ ↦ ε) = 0 := by
  have h : (fun _ : Fin 3 ↦ (ε : k[ε])) = Fin.cons ε (Fin.cons ε fun _ : Fin 1 ↦ ε) := by
    funext i
    fin_cases i <;> rfl
  have h0 : tensor k k[ε] 1 (Fin.cons 0 fun _ ↦ ε) = 0 := (tensor k k[ε] 1).map_coord_zero 0 rfl
  have h1 : tensor k k[ε] 1 (Fin.cons ε fun _ ↦ 0) = 0 := (tensor k k[ε] 1).map_coord_zero 1 rfl
  rw [h, b_tensor_pair, eps_mul_eps, h0, h1, sub_zero, add_zero]

private theorem d_tensor_eps (j : ℕ) :
    (chainComplex k k[ε]).d 2 j ((chainComplexXIso k k[ε] 2).inv (tensor k k[ε] 2 fun _ ↦ ε)) =
      0 := by
  by_cases h : j = 1
  · subst h
    rw [← (chainComplexXIso k k[ε] 1).toLinearEquiv.map_eq_zero_iff, Iso.toLinearEquiv_apply,
      chainComplex_d_apply, Iso.inv_hom_id_apply]
    exact b_tensor_eps k
  · rw [(chainComplex k k[ε]).shape _ _ (by simp; omega)]
    simp

/-- The cycle `ε ⊗ ε ⊗ ε` of the normalized Hochschild complex of `k[ε]`. -/
def epsCycle : (chainComplex k k[ε]).cycles 2 :=
  ((chainComplex k k[ε]).sc 2).moduleCatCyclesIso.inv
    ⟨(chainComplexXIso k k[ε] 2).inv (tensor k k[ε] 2 fun _ ↦ ε),
      LinearMap.mem_ker.mpr (d_tensor_eps k _)⟩

/-- The underlying chain of `epsCycle` is `ε ⊗ ε ⊗ ε`. -/
theorem iCycles_epsCycle :
    (chainComplexXIso k k[ε] 2).hom ((chainComplex k k[ε]).iCycles 2 (epsCycle k)) =
      tensor k k[ε] 2 fun _ ↦ ε := by
  rw [epsCycle, HomologicalComplex.iCycles, ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
  simp

private theorem toCycles_comp_lift_epsCochain :
    ((chainComplex k k[ε]).sc 2).toCycles ≫ (chainComplex k k[ε]).iCycles 2 ≫
      (chainComplexXIso k k[ε] 2).hom ≫ ModuleCat.ofHom (lift (epsCochain k)) = 0 := by
  rw [← Category.assoc, HomologicalComplex.iCycles, ShortComplex.toCycles_i,
    HomologicalComplex.shortComplexFunctor_obj_f]
  have h (i : ℕ) : (chainComplex k k[ε]).d i 2 ≫ (chainComplexXIso k k[ε] 2).hom ≫
      ModuleCat.ofHom (lift (epsCochain k)) = 0 := by
    by_cases hi : i = 3
    · subst hi
      rw [chainComplex_d_assoc, ← ModuleCat.ofHom_comp, lift_epsCochain_comp_b]
      simp
    · rw [(chainComplex k k[ε]).shape _ _ (fun h ↦ hi (by simpa using h.symm)), zero_comp]
  exact h _

/-- The functional on `HH_2(k[ε]/k)` induced by `ψ`. -/
def epsHomology : (chainComplex k k[ε]).homology 2 ⟶ ModuleCat.of k k :=
  ((chainComplex k k[ε]).sc 2).descHomology
    ((chainComplex k k[ε]).iCycles 2 ≫ (chainComplexXIso k k[ε] 2).hom ≫
      ModuleCat.ofHom (lift (epsCochain k)))
    (toCycles_comp_lift_epsCochain k)

/-- The functional induced by `ψ` takes the value `1` on the class of `ε ⊗ ε ⊗ ε`. -/
theorem epsHomology_homologyπ_epsCycle :
    epsHomology k ((chainComplex k k[ε]).homologyπ 2 (epsCycle k)) = 1 := by
  have h := ConcreteCategory.congr_hom
    (((chainComplex k k[ε]).sc 2).π_descHomology _ (toCycles_comp_lift_epsCochain k)) (epsCycle k)
  simp only [ConcreteCategory.comp_apply] at h
  rw [epsHomology, HomologicalComplex.homologyπ, h]
  exact (congrArg (lift (epsCochain k)) (iCycles_epsCycle k)).trans (lift_epsCochain_tensor_eps k)

/-- **`HH_2(k[ε]/k) ≠ 0`** for a nonzero ring `k`: the class of `ε ⊗ ε ⊗ ε` is nonzero. -/
theorem homologyπ_epsCycle_ne_zero [Nontrivial k] :
    (chainComplex k k[ε]).homologyπ 2 (epsCycle k) ≠ 0 := fun h ↦ by
  simpa [h] using epsHomology_homologyπ_epsCycle k

/-- **`ε_2` is not surjective on the dual numbers**: `Ω²_{k[ε]/k} = 0` while
`HH_2(k[ε]/k) ≠ 0`. -/
theorem not_surjective_hkrAntisymmetrization [Nontrivial k] :
    ¬Function.Surjective (hkrAntisymmetrization k k[ε] 2) := fun hs ↦ by
  have := TauCeti.DualNumber.subsingleton_exteriorPower_kaehlerDifferential k le_rfl
  obtain ⟨ω, hω⟩ := hs ((chainComplex k k[ε]).homologyπ 2 (epsCycle k))
  rw [Subsingleton.elim ω 0, map_zero] at hω
  exact homologyπ_epsCycle_ne_zero k hω.symm

end TauCeti.Examples.HKRDualNumbers
