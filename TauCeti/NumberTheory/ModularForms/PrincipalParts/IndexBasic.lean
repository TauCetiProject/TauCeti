/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.PrincipalParts.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.RingTheory.Finiteness.Finsupp
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.LinearMap.DomRestrict
import TauCeti.LinearAlgebra.Prod

/-!
# The index under a single exponent shift

Increasing the exponent in row `j` shifts the principal part in that row by one pole
degree and inserts the old coefficient at degree one as the new constant term.
Dropping the new constant term and shifting back yields a surjection on cokernels.
Together with the degree-one coefficient on the old kernel, this gives the exact
sequence relating the two kernels and cokernels. In finite dimension the index
decreases by one.

The index convention and additivity theorem are Mathlib's `LinearMap.index` and
`LinearMap.index_comp`. The middle exactness results specialize the kernel–cokernel
sequence of a composition from `TauCeti.LinearAlgebra.Exact`.
For the exponent-raising argument see T. Gannon,
*The theory of vector-valued modular forms for the modular group* (arXiv:1310.4458),
Theorem 3.2 and its proof.
-/

public noncomputable section

open Function LinearMap Module Submodule
open Matrix (GeneralLinearGroup)
open scoped MatrixGroups

namespace TauCeti.PrincipalPartsOfVectorValuedModularForms

variable {ι : Type*} [DecidableEq ι]

/-- Insert a constant principal part in row `j`. -/
def principalPartConstant (j : ι) : ℂ →ₗ[ℂ] (ι → ℕ →₀ ℂ) :=
  (LinearMap.single ℂ (fun _ : ι ↦ ℕ →₀ ℂ) j).comp (Finsupp.lsingle 0)

/-- Multiply row `j` of a principal part by `q⁻¹`, leaving every other row fixed. -/
def raisePoleDegree (j : ι) : (ι → ℕ →₀ ℂ) →ₗ[ℂ] (ι → ℕ →₀ ℂ) :=
  LinearMap.piMap fun i ↦ if i = j then Finsupp.lmapDomain ℂ ℂ Nat.succ else LinearMap.id

/-- Multiply row `j` by `q` and keep only nonpositive powers, leaving every other row fixed. -/
def lowerPoleDegree (j : ι) : (ι → ℕ →₀ ℂ) →ₗ[ℂ] (ι → ℕ →₀ ℂ) :=
  LinearMap.piMap fun i ↦
    if i = j then Finsupp.lcomapDomain Nat.succ Nat.succ_injective else LinearMap.id

/-- The constant principal part has exactly the chosen row and constant degree. -/
theorem principalPartConstant_apply (j : ι) (t : ℂ) :
    principalPartConstant j t = Pi.single j (Finsupp.single 0 t) := (rfl)

@[simp]
theorem principalPartConstant_apply_same (j : ι) (t : ℂ) :
    principalPartConstant j t j = Finsupp.single 0 t := by
  simp [principalPartConstant_apply]

@[simp]
theorem principalPartConstant_apply_ne {i j : ι} (h : i ≠ j) (t : ℂ) :
    principalPartConstant j t i = 0 := by
  simp [principalPartConstant_apply, h]

@[simp]
theorem raisePoleDegree_apply_same_zero (j : ι) (p : ι → ℕ →₀ ℂ) :
    raisePoleDegree j p j 0 = 0 := by
  simp only [raisePoleDegree, LinearMap.coe_piMap, Pi.map_apply, ite_eq_left,
    Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by
    rintro ⟨n, hn⟩
    exact Nat.succ_ne_zero n hn)

@[simp]
theorem raisePoleDegree_apply_same_succ (j : ι) (p : ι → ℕ →₀ ℂ) (n : ℕ) :
    raisePoleDegree j p j n.succ = p j n := by
  simp [raisePoleDegree, Finsupp.mapDomain_apply_of_injective Nat.succ_injective]

@[simp]
theorem raisePoleDegree_apply_ne {i j : ι} (h : i ≠ j) (p : ι → ℕ →₀ ℂ) :
    raisePoleDegree j p i = p i := by
  simp [raisePoleDegree, h]

@[simp]
theorem lowerPoleDegree_apply_same (j : ι) (p : ι → ℕ →₀ ℂ) (n : ℕ) :
    lowerPoleDegree j p j n = p j n.succ := by
  simp [lowerPoleDegree, Finsupp.comapDomain_apply]

@[simp]
theorem lowerPoleDegree_apply_ne {i j : ι} (h : i ≠ j) (p : ι → ℕ →₀ ℂ) :
    lowerPoleDegree j p i = p i := by
  simp [lowerPoleDegree, h]

@[simp]
theorem lowerPoleDegree_raisePoleDegree (j : ι) (p : ι → ℕ →₀ ℂ) :
    lowerPoleDegree j (raisePoleDegree j p) = p := by
  funext i
  by_cases h : i = j
  · subst i
    simpa [lowerPoleDegree, raisePoleDegree] using
      Finsupp.comapDomain_mapDomain Nat.succ Nat.succ_injective (p j)
  · simp [h]

@[simp]
theorem lowerPoleDegree_principalPartConstant (j : ι) (t : ℂ) :
    lowerPoleDegree j (principalPartConstant j t) = 0 := by
  funext i
  by_cases h : i = j
  · subst i
    simp only [lowerPoleDegree, LinearMap.coe_piMap, Pi.map_apply, ite_eq_left,
      Finsupp.lcomapDomain_apply, principalPartConstant_apply_same, Pi.zero_apply]
    exact Finsupp.comapDomain_single_of_notMem_range (by simp) t Nat.succ_injective.injOn
  · simp [h]

/-- A principal part decomposes into the constant term of row `j` and the shifted-back
output of `lowerPoleDegree j`. -/
theorem raisePoleDegree_lowerPoleDegree_add (j : ι) (p : ι → ℕ →₀ ℂ) :
    raisePoleDegree j (lowerPoleDegree j p) + principalPartConstant j (p j 0) = p := by
  funext i
  by_cases h : i = j
  · subst i
    have herase : Finsupp.mapDomain Nat.succ
        (Finsupp.comapDomain Nat.succ (p j) Nat.succ_injective.injOn) = (p j).erase 0 :=
      Finsupp.mapDomain_comapDomain_nat_add_one (p j)
    simp [raisePoleDegree, lowerPoleDegree, herase, Finsupp.erase_add_single]
  · simp [h]

/-- The kernel of the pole-degree lowering map consists of the constants in the chosen row. -/
theorem ker_lowerPoleDegree (j : ι) :
    ker (lowerPoleDegree j) = range (principalPartConstant j) := by
  ext p
  constructor
  · intro hp
    refine ⟨p j 0, ?_⟩
    simpa [mem_ker.mp hp] using raisePoleDegree_lowerPoleDegree_add j p
  · rintro ⟨t, rfl⟩
    exact mem_ker.mpr (lowerPoleDegree_principalPartConstant j t)

/-- The constant principal part determines the inserted coefficient. -/
theorem principalPartConstant_injective (j : ι) :
    Injective (principalPartConstant j) := by
  intro t u h
  simpa using congrArg (fun p : ι → ℕ →₀ ℂ ↦ p j 0) h

private def principalPartConstantEquiv (j : ι) : ℂ ≃ₗ[ℂ] ker (lowerPoleDegree j) :=
  (show Exact (principalPartConstant j) (lowerPoleDegree j) from
    LinearMap.exact_iff.mpr (ker_lowerPoleDegree j)).linearEquivOfInjective
      (principalPartConstant_injective j)

variable [Fintype ι] {k : ℤ} {ρ : SL(2, ℤ) →* GeneralLinearGroup ι ℂ} {η : ι → ℂ}

/-- Increasing a single coordinate of an exponent by one preserves its translation law. -/
theorem IsExponent.add_single_one (hη : IsExponent ρ η) (j : ι) :
    IsExponent ρ (η + Pi.single j 1) := by
  convert hη.add_intCast (Pi.single j 1) using 2
  simpa only [Int.cast_one] using
    Pi.single_op (fun _ ↦ Int.cast (R := ℂ)) (fun _ ↦ Int.cast_zero) j (1 : ℤ)

variable (hη : IsExponent ρ η) (j : ι)

local notation "P" => gaugePrincipalMap k ρ η hη
local notation "P'" => gaugePrincipalMap k ρ (η + Pi.single j 1) (hη.add_single_one j)
local notation "a₁" => gaugeCoeffLinearMap k ρ η hη j 1

/-- A one-entry exponent shift raises the pole degree in that row and adds the old
degree-one Laurent coefficient as its new constant term. -/
theorem gaugePrincipalMap_add_single_one (F : vectorWeakForms k ρ) :
    P' F = raisePoleDegree j (P F) + principalPartConstant j (a₁ F) := by
  have hcast : (fun i ↦ (((Pi.single j 1 : ι → ℤ) i) : ℂ)) = Pi.single j 1 := by
    simpa only [Int.cast_one] using
      (Pi.single_op (fun _ ↦ Int.cast (R := ℂ)) (fun _ ↦ Int.cast_zero) j (1 : ℤ)).symm
  have hshift (i : ι) (n : ℕ) :
      P' F i n = gaugeCoeff η F i ((Pi.single j 1 : ι → ℤ) i - n) := by
    simpa only [coe_gaugePrincipalMap, hcast] using
      gaugePrincipalMap_add_intCast_apply hη (Pi.single j 1) F i n
  ext i n
  rw [hshift]
  by_cases h : i = j
  · subst i
    cases n with
    | zero => simp [principalPartConstant_apply]
    | succ n =>
      have hn : (1 : ℤ) - (n.succ : ℤ) = -(n : ℤ) := by omega
      rw [Pi.single_eq_same, hn]
      simp only [Pi.add_apply, add_apply, raisePoleDegree_apply_same_succ,
        principalPartConstant_apply, Pi.single_eq_same,
        Finsupp.single_eq_of_ne (Nat.succ_ne_zero n), add_zero, gaugePrincipalMap_apply]
  · simp only [Pi.single_eq_of_ne h, zero_sub, Pi.add_apply,
      raisePoleDegree_apply_ne h, principalPartConstant_apply, add_zero,
      gaugePrincipalMap_apply]

/-- Lowering the pole degree in the shifted row recovers the original principal-part map. -/
theorem lowerPoleDegree_comp_gaugePrincipalMap_add_single_one :
    (lowerPoleDegree j).comp P' = P := by
  ext F : 1
  rw [LinearMap.comp_apply, gaugePrincipalMap_add_single_one hη j]
  simp only [map_add, lowerPoleDegree_raisePoleDegree,
    lowerPoleDegree_principalPartConstant, add_zero]

/-- The shifted kernel consists of the old kernel elements whose degree-one coefficient
in the chosen row vanishes. -/
theorem ker_gaugePrincipalMap_add_single_one :
    ker P' = ker P ⊓ ker a₁ := by
  have hcomp := lowerPoleDegree_comp_gaugePrincipalMap_add_single_one (k := k) hη j
  ext F
  simp only [mem_inf, mem_ker]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [← hcomp, LinearMap.comp_apply, h, map_zero]
  · rw [gaugePrincipalMap_add_single_one hη j] at h
    simpa [principalPartConstant_apply] using congrArg (fun p : ι → ℕ →₀ ℂ ↦ p j 0) h
  · rintro ⟨hP, ha⟩
    rw [gaugePrincipalMap_add_single_one hη j, hP, ha, map_zero, map_zero, add_zero]

/-- The degree-one coefficient restricted to the old principal-part kernel. -/
def gaugeKernelCoeff : ker P →ₗ[ℂ] ℂ :=
  (a₁).domRestrict (ker P)

@[simp]
theorem gaugeKernelCoeff_apply (F : ker P) :
    gaugeKernelCoeff hη j F = gaugeCoeff η F.val j 1 := by
  rw [gaugeKernelCoeff, domRestrict_apply, gaugeCoeffLinearMap_apply]

/-- The cokernel map induced by lowering the pole degree in row `j`. -/
def gaugeCokernelLower :
    ((ι → ℕ →₀ ℂ) ⧸ range P') →ₗ[ℂ] ((ι → ℕ →₀ ℂ) ⧸ range P) :=
  (range P').mapQ (range P) (lowerPoleDegree j) (by
    rw [← map_le_iff_le_comap, ← range_comp,
      lowerPoleDegree_comp_gaugePrincipalMap_add_single_one hη j])

@[simp]
theorem gaugeCokernelLower_mk (p : ι → ℕ →₀ ℂ) :
    gaugeCokernelLower (k := k) hη j (Submodule.Quotient.mk p) =
      Submodule.Quotient.mk (lowerPoleDegree j p) :=
  mapQ_apply ..

/-- The map from the shifted cokernel to the old cokernel is surjective. -/
theorem gaugeCokernelLower_surjective :
    Surjective (gaugeCokernelLower (k := k) hη j) := by
  unfold gaugeCokernelLower Submodule.mapQ
  exact surjective_range_liftQ _
    ((range P).mkQ_surjective.comp (LeftInverse.surjective (lowerPoleDegree_raisePoleDegree j)))

/-- The kernel inclusion associated with increasing one exponent. -/
theorem ker_gaugePrincipalMap_add_single_one_le :
    ker P' ≤ ker P := by
  rw [ker_gaugePrincipalMap_add_single_one hη j]
  exact inf_le_left

/-- Exactness at the old kernel for the inclusion of the shifted kernel. -/
theorem exact_inclusion_gaugeKernelCoeff :
    Exact (inclusion (ker_gaugePrincipalMap_add_single_one_le (k := k) hη j))
      (gaugeKernelCoeff hη j) := by
  rw [LinearMap.exact_iff, range_inclusion, ker_gaugePrincipalMap_add_single_one hη j]
  simpa only [range_inclusion, gaugeKernelCoeff] using
    (exact_inclusion_inf_ker_domRestrict (ker P) a₁).linearMap_ker_eq

/-- Exactness at the degree-one coefficient line. A constant is realizable in the
shifted gauge precisely when it comes from the chosen coefficient of an old kernel element. -/
theorem exact_gaugeKernelCoeff_principalPartConstant :
    Exact (gaugeKernelCoeff (k := k) hη j) ((range P').mkQ.comp (principalPartConstant j)) := by
  let e := principalPartConstantEquiv j
  let eKer := LinearEquiv.ofEq _ _
    (congrArg ker (lowerPoleDegree_comp_gaugePrincipalMap_add_single_one (k := k) hη j)).symm
  have hCoeff :
      kerCompToKer P' (lowerPoleDegree j) ∘ₗ (eKer : ker P →ₗ[ℂ] _) =
        (e : ℂ →ₗ[ℂ] _) ∘ₗ gaugeKernelCoeff hη j := by
    ext F : 1
    apply Subtype.ext
    simpa [e, principalPartConstantEquiv, eKer, gaugeKernelCoeff_apply,
      gaugeCoeffLinearMap_apply, mem_ker.mp F.property] using
      gaugePrincipalMap_add_single_one hη j F.val
  have hConstant : kerToCoker P' (lowerPoleDegree j) ∘ₗ (e : ℂ →ₗ[ℂ] _) =
      (range P').mkQ.comp (principalPartConstant j) := by
    apply LinearMap.ext
    intro t
    simp [e, principalPartConstantEquiv]
  exact (Exact.iff_of_ladder_linearEquiv (e₃ := LinearEquiv.refl _ _) hCoeff
    (by simpa using hConstant)).mp (exact_kerCompToKer_kerToCoker P' (lowerPoleDegree j))

/-- Exactness at the shifted cokernel. A class mapping to zero is represented by
a constant in the shifted row. -/
theorem exact_principalPartConstant_gaugeCokernelLower :
    Exact ((range P').mkQ.comp (principalPartConstant j)) (gaugeCokernelLower hη j) := by
  let e := principalPartConstantEquiv j
  let eCoker := Submodule.quotEquivOfEq _ _
    (congrArg range (lowerPoleDegree_comp_gaugePrincipalMap_add_single_one (k := k) hη j))
  refine Exact.of_ladder_linearEquiv_of_exact
    (e₁ := e.symm) (e₂ := LinearEquiv.refl _ _) (e₃ := eCoker) ?_ ?_
    (exact_kerToCoker_cokerToCokerComp P' (lowerPoleDegree j))
  · ext p : 1
    simp [e, principalPartConstantEquiv]
  · apply (range P').quot_hom_ext
    intro p
    simp [eCoker]

/-- The shifted kernel is finite dimensional exactly when the old kernel is. -/
theorem finiteDimensional_ker_gaugePrincipalMap_add_single_one_iff :
    FiniteDimensional ℂ (ker P') ↔ FiniteDimensional ℂ (ker P) := by
  constructor
  · intro hker
    have : FiniteDimensional ℂ (ker (lowerPoleDegree j)) := by
      rw [ker_lowerPoleDegree]
      infer_instance
    rw [← lowerPoleDegree_comp_gaugePrincipalMap_add_single_one hη j, ker_comp]
    infer_instance
  · intro hker
    exact finiteDimensional_of_le (ker_gaugePrincipalMap_add_single_one_le hη j)

/-- The shifted cokernel is finite dimensional exactly when the old cokernel is. -/
theorem finiteDimensional_coker_gaugePrincipalMap_add_single_one_iff :
    FiniteDimensional ℂ ((ι → ℕ →₀ ℂ) ⧸ range P') ↔
      FiniteDimensional ℂ ((ι → ℕ →₀ ℂ) ⧸ range P) := by
  constructor
  · intro hcoker
    exact Module.Finite.of_surjective _ (gaugeCokernelLower_surjective hη j)
  · intro hcoker
    exact Module.Finite.of_exact (exact_principalPartConstant_gaugeCokernelLower hη j)
      (gaugeCokernelLower_surjective hη j)

/-- Increasing one exponent subtracts one from the index if the old kernel and
cokernel are finite dimensional. -/
theorem index_gaugePrincipalMap_add_single_one
    [FiniteDimensional ℂ (ker P)] [FiniteDimensional ℂ ((ι → ℕ →₀ ℂ) ⧸ range P)] :
    (P').index = (P).index - 1 := by
  have hker := (finiteDimensional_ker_gaugePrincipalMap_add_single_one_iff (k := k) hη j).2
    inferInstance
  have hcoker := (finiteDimensional_coker_gaugePrincipalMap_add_single_one_iff (k := k) hη j).2
    inferInstance
  have : FiniteDimensional ℂ (ker (lowerPoleDegree j)) := by
    rw [ker_lowerPoleDegree]
    infer_instance
  have hsurj : Surjective (lowerPoleDegree j) :=
    LeftInverse.surjective (lowerPoleDegree_raisePoleDegree j)
  have : FiniteDimensional ℂ ((ι → ℕ →₀ ℂ) ⧸ range (lowerPoleDegree j)) := by
    rw [range_eq_top.mpr hsurj]
    infer_instance
  have hindex : (lowerPoleDegree j).index = 1 := by
    rw [index_of_surjective hsurj, ker_lowerPoleDegree,
      finrank_range_of_inj (principalPartConstant_injective j), finrank_self]
    rfl
  have := index_comp (lowerPoleDegree j) P'
  rw [lowerPoleDegree_comp_gaugePrincipalMap_add_single_one hη j, hindex] at this
  omega

/-- After raising a single exponent, surjectivity requires the old map to be onto
and its kernel to realize every degree-one coefficient in the shifted row. -/
theorem gaugePrincipalMap_add_single_one_surjective_iff :
    Surjective P' ↔ Surjective P ∧ Surjective (gaugeKernelCoeff (k := k) hη j) := by
  constructor
  · intro hs
    refine ⟨?_, fun t ↦ ?_⟩
    · rw [← lowerPoleDegree_comp_gaugePrincipalMap_add_single_one hη j]
      exact (LeftInverse.surjective (lowerPoleDegree_raisePoleDegree j)).comp hs
    · apply (exact_gaugeKernelCoeff_principalPartConstant (k := k) hη j t).mp
      rw [LinearMap.comp_apply, mkQ_apply, Quotient.mk_eq_zero, range_eq_top.mpr hs]
      exact mem_top
  · intro h p
    obtain ⟨F, hF⟩ := (surjective_prod_iff (f := P) (g := a₁)).mpr h
      (lowerPoleDegree j p, p j 0)
    have hP : P F = lowerPoleDegree j p := congrArg Prod.fst hF
    have ha : a₁ F = p j 0 := congrArg Prod.snd hF
    exact ⟨F, by
      rw [gaugePrincipalMap_add_single_one hη j, hP, ha]
      exact raisePoleDegree_lowerPoleDegree_add j p⟩

/-- A nonzero degree-one coefficient in the old kernel allows the exponent
shift to preserve surjectivity and remove one dimension from the kernel. -/
theorem gaugePrincipalMap_add_single_one_surjective_and_finrank
    [FiniteDimensional ℂ (ker P)] (hs : Surjective P) (H : ker P)
    (hH : gaugeCoeff η H.val j 1 ≠ 0) :
    Surjective P' ∧ finrank ℂ (ker P') = finrank ℂ (ker P) - 1 := by
  have hc : Surjective (gaugeKernelCoeff (k := k) hη j) := by
    apply LinearMap.surjective
    intro heq
    apply hH
    rw [← gaugeKernelCoeff_apply hη j, heq, LinearMap.zero_apply]
  have hs' := (gaugePrincipalMap_add_single_one_surjective_iff (k := k) hη j).2 ⟨hs, hc⟩
  have : FiniteDimensional ℂ ((ι → ℕ →₀ ℂ) ⧸ range P) := by
    rw [range_eq_top.mpr hs]
    infer_instance
  have hindex := index_gaugePrincipalMap_add_single_one (k := k) hη j
  rw [index_of_surjective hs, index_of_surjective hs'] at hindex
  exact ⟨hs', by omega⟩

end TauCeti.PrincipalPartsOfVectorValuedModularForms
