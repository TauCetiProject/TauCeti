/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.QuantumGroups.UqSl2.TypeOne
public import TauCeti.QuantumGroups.UqSl2.TensorProduct
public import TauCeti.QuantumGroups.UqSl2.Dual.Basic
public import TauCeti.Algebra.HopfAlgebra.Module.LeftDual
public import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Closure of type-1 quantum group representations

The native coproduct, counit and contragredient actions preserve the prescribed weight sets.
The tensor and submodule results apply to arbitrary modules.

## References

* J. C. Jantzen, Lectures on Quantum Groups, Sections 3.9--3.10 and 5.1--5.4.
-/

public noncomputable section

namespace TauCeti.UqSl2

open Submodule BialgebraModule

variable {q : ℂ} [Fact (q ≠ 0)]
  {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (UqSl2 q) V] [IsScalarTower ℂ (UqSl2 q) V]
  [AddCommGroup W] [Module ℂ W] [Module (UqSl2 q) W]
  [IsScalarTower ℂ (UqSl2 q) W] {S T : Set ℂ}

omit [Fact (q ≠ 0)] in
/-- A module map between weight modules with disjoint weight sets vanishes. -/
theorem IsWeightModule.linearMap_eq_zero (hV : IsWeightModule q V S)
    (hW : IsWeightModule q W T) (hST : Disjoint S T) (φ : V →ₗ[UqSl2 q] W) : φ = 0 := by
  have key {μ : ℂ} (hμ : μ ∈ S) {v : V} (hv : v ∈ weightSpace q V μ) : φ v = 0 := by
    by_contra h0
    have hw := map_weightSpace_le φ μ ⟨v, hv, rfl⟩
    exact Set.disjoint_left.mp hST hμ (hW.mem_of_mem_weightSpace hw h0)
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨆ μ ∈ S, weightSpace q V μ := hV.iSup_eq_top ▸ mem_top
  have hle : ⨆ μ ∈ S, weightSpace q V μ ≤ LinearMap.ker (φ.restrictScalars ℂ) :=
    iSup₂_le fun μ hμ v hv => key hμ hv
  exact hle hv

omit [Fact (q ≠ 0)] in
/-- A submodule of a weight module has the same prescribed weight set, in arbitrary dimension.
An equivariant retraction for the semisimple weight operator carries its eigenspaces onto
spanning eigenspaces of the submodule. -/
theorem IsWeightModule.submodule (hV : IsWeightModule q V S) (N : Submodule (UqSl2 q) V) :
    IsWeightModule q N S := by
  let F := Algebra.lsmul ℂ ℂ V (k q)
  have hf : (⨆ μ : ℂ, F.eigenspace μ) = ⊤ := by
    apply top_unique
    rw [← hV.iSup_eq_top]
    exact iSup₂_le fun μ _ => (weightSpace_def μ).le.trans (le_iSup _ μ)
  have hd : N.restrictScalars ℂ ∈ F.invtSubmodule := fun v hv => N.smul_mem _ hv
  obtain ⟨π, hπ, hc⟩ := (isSemisimple_of_iSup_eigenspace_eq_top hf).exists_equivariant_retraction hd
  let p : V →ₗ[ℂ] N := π
  have hp : Function.Surjective p := fun v => ⟨v, LinearMap.congr_fun hπ v⟩
  have hle (μ : ℂ) : (weightSpace q V μ).map p ≤ weightSpace q N μ := by
    rw [weightSpace_def, weightSpace_def]
    exact Module.End.map_genEigenspace_le p
      (LinearMap.ext fun v => Subtype.ext (hc v).symm) μ 1
  refine isWeightModule_iff.mpr (eq_top_iff.mpr ?_)
  rw [← LinearMap.range_eq_top.mpr hp, LinearMap.range_eq_map, ← hV.iSup_eq_top,
    Submodule.map_iSup]
  simp_rw [Submodule.map_iSup]
  exact iSup₂_le fun μ hμ => (hle μ).trans
    (le_iSup₂ (f := fun μ (_ : μ ∈ S) => weightSpace q N μ) μ hμ)

omit [Fact (q ≠ 0)] in
/-- Finite products of native weight modules retain their prescribed weight set. -/
theorem IsWeightModule.pi {ι : Type*} [Finite ι] {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module ℂ (N i)] [∀ i, Module (UqSl2 q) (N i)]
    [∀ i, IsScalarTower ℂ (UqSl2 q) (N i)] (h : ∀ i, IsWeightModule q (N i) S) :
    IsWeightModule q (Π i, N i) S := by
  classical
  let := Fintype.ofFinite ι
  let φ (i : ι) := LinearMap.single (UqSl2 q) N i
  refine IsWeightModule.of_iSup_range_eq_top φ ?_ h
  apply top_unique
  intro v _
  have hv : v = ∑ i, Pi.single i (v i) := by ext j; simp
  rw [hv]
  exact Submodule.sum_mem _ fun i _ => mem_iSup_of_mem i ⟨v i, rfl⟩

/-- The finite-dimensional antipode contragredient has reciprocal weights. -/
theorem IsWeightModule.dual [FiniteDimensional ℂ V] (hV : IsWeightModule q V S) :
    IsWeightModule q (Dual ℂ (UqSl2 q) V) (Inv.inv '' S) := by
  classical
  obtain ⟨b, wt, hb⟩ := hV.exists_basis_mem_weightSpace
  let c := b.dualBasis.map (dualEquiv ℂ (UqSl2 q) V).symm
  have hc (i : Fin (Module.finrank ℂ V)) :
      c i ∈ weightSpace q (Dual ℂ (UqSl2 q) V) (wt i)⁻¹ := by
    rw [mem_weightSpace_iff]
    apply (dualEquiv ℂ (UqSl2 q) V).injective
    rw [(dualEquiv ℂ (UqSl2 q) V).map_smul]
    apply b.ext
    intro j
    simp only [dualEquiv_smul_apply, antipode_k]
    rw [kInv_smul_of_mem_weightSpace (hb j), map_smul]
    simp only [c, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
      LinearMap.smul_apply, smul_eq_mul]
    by_cases h : i = j
    · subst j; simp
    · simp [h]
  refine isWeightModule_iff.mpr ?_
  rw [eq_top_iff, ← c.span_eq, span_le]
  rintro _ ⟨i, rfl⟩
  exact mem_iSup_of_mem (wt i)⁻¹ (mem_iSup_of_mem
    ⟨wt i, hV.mem_of_mem_weightSpace (hb i) (b.ne_zero i), rfl⟩ (hc i))

/-- Finite-dimensional type-1 modules are closed under the antipode contragredient. -/
theorem IsTypeOne.dual [FiniteDimensional ℂ V] (hV : IsTypeOne q V) :
    IsTypeOne q (Dual ℂ (UqSl2 q) V) := by
  refine (IsWeightModule.dual hV).mono ?_
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact ⟨-n, by simp⟩

/-- Finite-dimensional signed type-1 modules are closed under the antipode contragredient. -/
theorem IsSignedTypeOne.dual [FiniteDimensional ℂ V] (hV : IsSignedTypeOne q V) :
    IsSignedTypeOne q (Dual ℂ (UqSl2 q) V) := by
  refine (IsWeightModule.dual hV).mono ?_
  rintro _ ⟨_, ⟨⟨ε, n⟩, rfl⟩, rfl⟩
  exact ⟨(ε, -n), (units_mul_zpow_inv q ε n).symm⟩

/-- The inverse-antipode contragredient has the same reciprocal weight set as the right dual.
The native pivotal comparison implements the transport with the actual inverse-antipode action. -/
theorem IsWeightModule.leftDual [FiniteDimensional ℂ V] (hV : IsWeightModule q V S) :
    IsWeightModule q (LeftDual ℂ (UqSl2 q) V (antipode_bijective q)) (Inv.inv '' S) := by
  let e := unitLeftDualEquivDual ℂ (UqSl2 q) V (antipode_bijective q) (kUnit q)⁻¹
    (antipode_antipode_eq_kUnit_inv_conj q)
  exact (IsWeightModule.dual hV).of_surjective e.symm.toLinearMap e.symm.surjective

omit [Fact (q ≠ 0)] in
/-- At a generic parameter positive and negative integral powers are disjoint. -/
theorem disjoint_positive_negative_weights (hq : IsGenericQuantumParameter q) :
    Disjoint (Set.range fun n : ℤ => q ^ n) (Set.range fun n : ℤ => -q ^ n) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  have h := hq.eq_one_of_units_mul_zpow_eq_zpow
    (ε := (-1 : ℤˣ)) (m := b) (n := a) (by simpa using hb)
  norm_num at h

/-- A finite-dimensional type-1 representation at a generic parameter is a finite direct sum
of positive ladder modules, presented by the native finite product of modules. -/
theorem IsTypeOne.exists_linearEquiv_pi_ladderModule [FiniteDimensional ℂ V]
    (hq : IsGenericQuantumParameter q) (hV : IsTypeOne q V) :
    ∃ (n : ℕ) (m : Fin n → ℕ), Nonempty (V ≃ₗ[UqSl2 q] Π i, LadderModule q (m i) 1) := by
  classical
  obtain ⟨n, m, ε, ⟨e⟩⟩ := TauCeti.UqSl2.exists_linearEquiv_pi_ladderModule hq (V := V)
  have hε : ε = fun _ => 1 := by
    funext i
    exact hV.eq_one_of_injective hq
      (e.symm.toLinearMap.comp (LinearMap.single (UqSl2 q) (fun j => LadderModule q (m j) (ε j)) i))
      (e.symm.injective.comp (by intro x y h; simpa using congr_fun h i))
  subst ε
  exact ⟨n, m, ⟨e⟩⟩

/-- Pure tensors multiply their weights for the native coproduct action. -/
theorem tmul_mem_weightSpace {μ ν : ℂ} {v : V} {w : W}
    (hv : v ∈ weightSpace q V μ) (hw : w ∈ weightSpace q W ν) :
    tmul ℂ (UqSl2 q) v w ∈ weightSpace q (Tensor ℂ (UqSl2 q) V W) (μ * ν) := by
  rw [mem_weightSpace_iff, k_smul_tmul, mem_weightSpace_iff.mp hv,
    mem_weightSpace_iff.mp hw, ← smul_tmul', tmul_smul, smul_smul, mul_comm]

/-- Tensor products of weight modules have weights in the product of the weight sets.
No finiteness assumption is used. -/
theorem IsWeightModule.tensor (hV : IsWeightModule q V S) (hW : IsWeightModule q W T) :
    IsWeightModule q (Tensor ℂ (UqSl2 q) V W) (Set.image2 (· * ·) S T) := by
  let U := ⨆ μ ∈ Set.image2 (· * ·) S T,
    weightSpace q (Tensor ℂ (UqSl2 q) V W) μ
  have key (v : V) (w : W) : tmul ℂ (UqSl2 q) v w ∈ U := by
    induction (hV.iSup_eq_top ▸ mem_top : v ∈ ⨆ μ ∈ S, weightSpace q V μ)
        using iSup_induction' with
    | mem μ v hv =>
      induction hv using iSup_induction' with
      | mem hμ v hv =>
        induction (hW.iSup_eq_top ▸ mem_top : w ∈ ⨆ ν ∈ T, weightSpace q W ν)
            using iSup_induction' with
        | mem ν w hw =>
          induction hw using iSup_induction' with
          | mem hν w hw =>
            exact mem_iSup_of_mem (μ * ν) (mem_iSup_of_mem
              ⟨μ, hμ, ν, hν, rfl⟩ (tmul_mem_weightSpace hv hw))
          | zero => simp [U]
          | add x y _ _ hx hy => simpa using U.add_mem hx hy
        | zero => simp [U]
        | add x y _ _ hx hy => simpa using U.add_mem hx hy
      | zero => simp [U]
      | add x y _ _ hx hy => simpa using U.add_mem hx hy
    | zero => simp [U]
    | add x y _ _ hx hy => simpa using U.add_mem hx hy
  refine isWeightModule_iff.mpr (eq_top_iff.mpr fun x _ => ?_)
  exact Tensor.inductionOn x key (fun _ _ hx hy => U.add_mem hx hy)

/-- The coproduct tensor product preserves type 1 for arbitrary native modules. -/
theorem IsTypeOne.tensor (hV : IsTypeOne q V) (hW : IsTypeOne q W) :
    IsTypeOne q (Tensor ℂ (UqSl2 q) V W) := by
  refine (IsWeightModule.tensor hV hW).mono ?_
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  exact ⟨a + b, zpow_add₀ (Fact.out : q ≠ 0) a b⟩

/-- The coproduct tensor product preserves signed type 1 for arbitrary native modules. -/
theorem IsSignedTypeOne.tensor (hV : IsSignedTypeOne q V) (hW : IsSignedTypeOne q W) :
    IsSignedTypeOne q (Tensor ℂ (UqSl2 q) V W) := by
  refine (IsWeightModule.tensor hV hW).mono ?_
  rintro _ ⟨_, ⟨⟨ε, a⟩, rfl⟩, _, ⟨⟨δ, b⟩, rfl⟩, rfl⟩
  refine ⟨(ε * δ, a + b), ?_⟩
  simp only [Units.val_mul, Int.cast_mul, zpow_add₀ (Fact.out : q ≠ 0)]
  ring

/-- The counit module has weights in any set containing 1. -/
theorem isWeightModule_trivial (hS : (1 : ℂ) ∈ S) :
    IsWeightModule q (Trivial ℂ (UqSl2 q)) S := by
  refine isWeightModule_iff.mpr (eq_top_iff.mpr fun v _ => ?_)
  refine mem_iSup_of_mem 1 (mem_iSup_of_mem hS (mem_weightSpace_iff.mpr ?_))
  apply (trivialEquiv ℂ (UqSl2 q)).injective
  simp

end TauCeti.UqSl2
