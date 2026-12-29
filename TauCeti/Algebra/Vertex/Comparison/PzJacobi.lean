/-
Copyright (c) 2026 Leonardo Rastelli and Fedor K. Popov. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Comparison.PzJacobi.Derivative
public import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-! # Specialization to the actual native module field -/

public section

noncomputable section

open TauCeti.FormalVertexAxioms.WeakModule
open scoped BigOperators DirectSum VertexOperator

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [HasUniqueDiv V] [AddCommGroup M] [Module ℂ M]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  (B : A.WeakModule M)

/-- The generalized weights of the adjoint module are honest eigenspaces. -/
theorem adjointWeight_eq_weightSpace (a : ℂ) :
    Weight A.adjointWeakModule a = A.adjointWeakModule.weightSpace a := by
  have htop := A.isOrdinary_adjointWeakModule.iSup_weightSpace_eq_top
  simp only [weightSpace_def] at htop
  rw [weightSpace_def]
  exact (TauCeti.isSemisimple_of_iSup_eigenspace_eq_top htop).isFinitelySemisimple
    |>.maxGenEigenspace_eq_eigenspace a

theorem adjointWeight_intCast (d : ℤ) :
    Weight A.adjointWeakModule (d : ℂ) = A.grading d :=
  (adjointWeight_eq_weightSpace (A := A) (d : ℂ)).trans
    (A.weightSpace_adjointWeakModule_intCast d)

theorem adjointWeight_eq_bot_of_not_integer (a : ℂ) (ha : ∀ d : ℤ, (d : ℂ) ≠ a) :
    Weight A.adjointWeakModule a = ⊥ :=
  (adjointWeight_eq_weightSpace (A := A) a).trans (A.weightSpace_adjointWeakModule_eq_bot ha)

variable [DecidableEq ℂ] (hB : DirectSum.IsInternal (Weight B))

/-- The projected coefficient of the actual native field at an integer mode. -/
def nativeFieldBlock (a b c : ℂ) (r : ℤ) :
    Weight A.adjointWeakModule a →ₗ[ℂ] Weight B b →ₗ[ℂ] Weight B c :=
  LinearMap.mk₂ ℂ (fun v x ↦ projection B c (toCompletion hB (((B.field (v : V))[[r]]) x)))
    (fun v v' x ↦ by simp [map_add])
    (fun q v x ↦ by simp [map_smul])
    (fun v x x' ↦ by simp [map_add])
    (fun q v x ↦ by simp [map_smul])

/-- The actual field as a log family. An integer mode contributes only in degree zero. -/
def nativeModuleFieldBlocks : Blocks A.adjointWeakModule B B := by
  classical
  exact fun a b c ↦ Finsupp.single 0
    (if h : ∃ r : ℤ, (r : ℂ) = a + b - c - 1 then nativeFieldBlock B hB a b c h.choose else 0)

theorem nativeModuleFieldBlocks_pos (a b c : ℂ) {k : ℕ} (hk : k ≠ 0) :
    nativeModuleFieldBlocks B hB a b c k = 0 := by
  classical
  simp [nativeModuleFieldBlocks, hk]

theorem nativeModuleFieldBlocks_zero_noninteger (a b c : ℂ)
    (hr : ¬ ∃ r : ℤ, (r : ℂ) = a + b - c - 1) :
    nativeModuleFieldBlocks B hB a b c 0 = 0 := by
  classical
  simp [nativeModuleFieldBlocks, hr]

theorem nativeModuleFieldBlocks_zero_int (a b c : ℂ) (r : ℤ)
    (hr : (r : ℂ) = a + b - c - 1) :
    nativeModuleFieldBlocks B hB a b c 0 = nativeFieldBlock B hB a b c r := by
  classical
  let h : ∃ n : ℤ, (n : ℂ) = a + b - c - 1 := ⟨r, hr⟩
  rw [nativeModuleFieldBlocks, Finsupp.single_eq_same, dite_eq_left h]
  have he : (h.choose : ℂ) = (r : ℂ) := h.choose_spec.trans hr.symm
  congr 1
  exact_mod_cast he

/-- The actual mode is recovered on its prescribed output projection. -/
theorem coe_nativeModuleFieldBlocks_int (d r : ℤ) (b c : ℂ)
    (hr : (r : ℂ) = (d : ℂ) + b - c - 1)
    (v : Weight A.adjointWeakModule (d : ℂ)) (x : Weight B b) :
    (↑(nativeModuleFieldBlocks B hB (d : ℂ) b c 0 v x) : M) =
      ((B.field (v : V))[[r]]) x := by
  have hvc : (v : V) ∈ A.grading d := by
    rw [← adjointWeight_intCast (A := A) d]
    exact v.property
  have hc : c = b + ((d - r - 1 : ℤ) : ℂ) := by push_cast; rw [hr]; ring
  let y := weightModeAt B hvc r b c hc x
  have hmode : (y : M) = ((B.field (v : V))[[r]]) x :=
    coe_weightModeAt_apply B hvc r b c hc x
  rw [nativeModuleFieldBlocks_zero_int B hB _ _ _ r hr]
  change (↑(toCompletion hB (((B.field (v : V))[[r]]) x) c) : M) = _
  rw [← hmode, toCompletion_weight, Pi.single_eq_same]

omit [DecidableEq ℂ] in
private theorem adjointWeight_coe_eq_zero (a : ℂ)
    (ha : ¬ ∃ d : ℤ, (d : ℂ) = a) (v : Weight A.adjointWeakModule a) : (v : V) = 0 := by
  have he := adjointWeight_eq_bot_of_not_integer (A := A) a (fun d hd ↦ ha ⟨d, hd⟩)
  have hv := (congrArg (fun S : Submodule ℂ V ↦ (v : V) ∈ S) he).mp v.property
  simpa using hv

/-- The projected coefficient formula also holds on the zero spaces of noninteger weights. -/
theorem coe_nativeModuleFieldBlocks_of_int (a b c : ℂ) (r : ℤ)
    (hr : (r : ℂ) = a + b - c - 1) (v : Weight A.adjointWeakModule a) (x : Weight B b) :
    (↑(nativeModuleFieldBlocks B hB a b c 0 v x) : M) =
      ((B.field (v : V))[[r]]) x := by
  by_cases ha : ∃ d : ℤ, (d : ℂ) = a
  · obtain ⟨d, rfl⟩ := ha
    exact coe_nativeModuleFieldBlocks_int B hB d r b c hr v x
  · have hv : v = 0 := Subtype.ext (adjointWeight_coe_eq_zero a ha v)
    simp [hv]

/-- The cosetwise tail follows from truncation of the original module field. -/
theorem nativeModuleFieldBlocks_truncated (a b : ℂ) (v : Weight A.adjointWeakModule a)
    (x : Weight B b) (g : ℂ) :
    ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k,
      nativeModuleFieldBlocks B hB a b (g - (i : ℂ)) k v x = 0 := by
  by_cases hr : ∃ r : ℤ, (r : ℂ) = a + b - g - 1
  · obtain ⟨r, hr⟩ := hr
    obtain ⟨T, hT⟩ := (B.field (v : V)).exists_forall_ncoeff_add_apply_eq_zero (x : M) r
    refine ⟨T, fun i hi k ↦ ?_⟩
    by_cases hk : k = 0
    · subst k
      apply Subtype.ext
      rw [coe_nativeModuleFieldBlocks_of_int B hB a b (g - (i : ℂ)) (r + i) (by push_cast; rw [hr]; ring)]
      exact hT i hi
    · simp only [nativeModuleFieldBlocks_pos B hB _ _ _ hk, LinearMap.zero_apply]
  · refine ⟨0, fun i _ k ↦ ?_⟩
    by_cases hk : k = 0
    · subst k
      have h : ¬ ∃ r : ℤ, (r : ℂ) = a + b - (g - (i : ℂ)) - 1 := by
        rintro ⟨r, he⟩
        apply hr
        refine ⟨r - (i : ℤ), ?_⟩
        push_cast
        rw [he]
        ring
      simp only [nativeModuleFieldBlocks_zero_noninteger B hB _ _ _ h, LinearMap.zero_apply]
    · simp only [nativeModuleFieldBlocks_pos B hB _ _ _ hk, LinearMap.zero_apply]

omit [DecidableEq ℂ] in
private theorem adjoint_nilpotentPart_zero (a : ℂ) (v : Weight A.adjointWeakModule a) :
    nilpotentPart A.adjointWeakModule a v = 0 := by
  have he : Weight A.adjointWeakModule a = (A.adjointWeakModule.L 0).eigenspace a := by
    rw [adjointWeight_eq_weightSpace, weightSpace_def]
  have hv := Module.End.mem_eigenspace_iff.mp
    ((congrArg (fun S : Submodule ℂ V ↦ (v : V) ∈ S) he).mp v.property)
  apply Subtype.ext
  simp only [coe_nilpotentPart_apply, hv, sub_self, Submodule.coe_zero]

/-- Native coefficients have no logarithmic defect. -/
theorem nativeModuleFieldBlocks_hasWeightRecurrence :
    HasWeightRecurrence (nativeModuleFieldBlocks B hB) := by
  intro a b c k
  rw [nativeModuleFieldBlocks_pos B hB a b c (Nat.succ_ne_zero k), smul_zero]
  by_cases hk : k = 0
  · subst k
    by_cases hr : ∃ r : ℤ, (r : ℂ) = a + b - c - 1
    · obtain ⟨r, hr⟩ := hr
      apply LinearMap.ext
      intro v
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      simp only [LinearMap.zero_apply, Submodule.coe_zero, weightDefect, bilinearDefect_apply,
        adjoint_nilpotentPart_zero, map_zero, LinearMap.zero_apply, sub_zero, Submodule.coe_sub]
      by_cases ha : ∃ d : ℤ, (d : ℂ) = a
      · obtain ⟨d, rfl⟩ := ha
        have hv : (v : V) ∈ A.grading d := by
          rw [← adjointWeight_intCast (A := A) d]
          exact v.property
        have hc : c = b + ((d - r - 1 : ℤ) : ℂ) := by push_cast; rw [hr]; ring
        have hm (w : Weight B b) :
            nativeModuleFieldBlocks B hB (d : ℂ) b c 0 v w = weightModeAt B hv r b c hc w :=
          Subtype.ext ((coe_nativeModuleFieldBlocks_int B hB d r b c hr v w).trans
            (coe_weightModeAt_apply B hv r b c hc w).symm)
        rw [hm, hm, nilpotentPart_weightModeAt, sub_self]
      · have hv : v = 0 := Subtype.ext (adjointWeight_coe_eq_zero a ha v)
        simp [hv]
    · rw [nativeModuleFieldBlocks_zero_noninteger B hB _ _ _ hr, map_zero]
  · rw [nativeModuleFieldBlocks_pos B hB _ _ _ hk, map_zero]

omit [DecidableEq ℂ] [HasUniqueDiv V] in
/-- The native full Borcherds equation as a zero residual with complex scalars. -/
private theorem nativeBorcherds_residual (u v : V) (x : M) (m n r : ℤ) :
    (∑ᶠ i : ℕ, (
        ((-1 : ℂ) ^ i * Ring.choose n i) •
          ((B.field u)[[m + n - (i : ℤ)]]) (((B.field v)[[r + (i : ℤ)]]) x) -
        (Ring.choose m i : ℂ) • (((B.field (((A.field u)[[n + (i : ℤ)]]) v))[[m + r - (i : ℤ)]]) x) -
        ((-1 : ℂ) ^ (n + (i : ℤ)) * Ring.choose n i) •
          ((B.field v)[[n + r - (i : ℤ)]]) (((B.field u)[[m + (i : ℤ)]]) x))) = 0 := by
  let I (i : ℕ) : M := Ring.choose m i •
    ((B.field (((A.field u)[[n + (i : ℤ)]]) v))[[m + r - (i : ℤ)]]) x
  let C (i : ℕ) : M := ((-1 : ℤ) ^ i * Ring.choose n i) •
    (((B.field u)[[m + n - (i : ℤ)]]) (((B.field v)[[r + (i : ℤ)]]) x) -
      (n.negOnePow : ℤ) • ((B.field v)[[n + r - (i : ℤ)]]) (((B.field u)[[m + (i : ℤ)]]) x))
  obtain ⟨i₀, hi⟩ := (A.field u).exists_forall_ncoeff_add_apply_eq_zero v n
  obtain ⟨o₀, ho⟩ := (B.field v).exists_forall_ncoeff_add_apply_eq_zero x r
  obtain ⟨r₀, hr⟩ := (B.field u).exists_forall_ncoeff_add_apply_eq_zero x m
  have hI : Function.HasFiniteSupport I := TauCeti.hasFiniteSupport_of_forall_eq_zero i₀ fun i h ↦ by
    simp [I, hi i h]
  have hC : Function.HasFiniteSupport C := TauCeti.hasFiniteSupport_of_forall_eq_zero (max o₀ r₀) fun i h ↦ by
    simp [C, ho i ((le_max_left _ _).trans h), hr i ((le_max_right _ _).trans h)]
  calc
    _ = ∑ᶠ i : ℕ, (C i - I i) := by
      apply finsum_congr
      intro i
      have hs : (-1 : ℂ) ^ (n + (i : ℤ)) =
          (-1 : ℂ) ^ i * (n.negOnePow : ℂ) := by
        rw [Int.cast_negOnePow, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, mul_comm]
      rw [hs, TauCeti.Ring.choose_intCast]
      simp only [C, I, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, smul_sub, smul_smul]
      have hp : (-1 : ℂ) ^ i * (n.negOnePow : ℂ) * (↑(Ring.choose n i : ℤ) : ℂ) =
          ((-1 : ℂ) ^ i * (↑(Ring.choose n i : ℤ) : ℂ)) * (n.negOnePow : ℂ) := by ring
      rw [hp]
      abel
    _ = 0 := by
      rw [finsum_sub_distrib hC hI]
      exact sub_eq_zero.mpr (B.jacobi u v x m n r).symm

omit [DecidableEq ℂ] in
theorem adjointWeight_finiteDimensional (a : ℂ) :
    FiniteDimensional ℂ (Weight A.adjointWeakModule a) := by
  rw [adjointWeight_eq_weightSpace]
  exact A.isOrdinary_adjointWeakModule.finiteDimensional_weightSpace a

theorem adjointWeight_isInternal : DirectSum.IsInternal (Weight A.adjointWeakModule) := by
  rw [show Weight A.adjointWeakModule = A.adjointWeakModule.weightSpace from
    funext (adjointWeight_eq_weightSpace (A := A))]
  exact A.isOrdinary_adjointWeakModule.isInternal

variable [∀ b, FiniteDimensional ℂ (Weight B b)]

private theorem nativeModuleFieldBlocks_logJacobi_zero {d : ℤ} {u : V}
    (hu : u ∈ A.grading d) (a b c : ℂ) (m n : ℤ) :
    logJacobiCoeff hu n (nativeModuleFieldBlocks B hB) a b c m 0 = 0 := by
  let _ := adjointWeight_finiteDimensional (A := A) a
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [LinearMap.zero_apply, Submodule.coe_zero]
  rw [coe_logJacobiCoeff_apply hu n _ a b c m v x (nativeModuleFieldBlocks_truncated B hB a b)]
  let r₀ : ℂ := (d : ℂ) + a + b - m - n - c - 2
  by_cases hr₀ : ∃ r : ℤ, (r : ℂ) = r₀
  · obtain ⟨r, hr⟩ := hr₀
    refine (finsum_congr fun i ↦ ?_).trans (nativeBorcherds_residual B u v x m n r)
    dsimp only
    rw [coe_nativeModuleFieldBlocks_of_int B hB a b _ (r + i) (by
          push_cast; rw [hr]; dsimp [r₀]; ring),
        coe_nativeModuleFieldBlocks_of_int B hB _ b c (m + r - i) (by
          push_cast; rw [hr]; dsimp [r₀]; ring),
        coe_nativeModuleFieldBlocks_of_int B hB a _ c (n + r - i) (by
          push_cast; rw [hr]; dsimp [r₀]; ring)]
    simp only [coe_weightMode_apply, TauCeti.FormalVertexAxioms.adjointWeakModule_field]
  · apply finsum_eq_zero_of_forall_eq_zero
    intro i
    dsimp only
    have hO : ¬ ∃ j : ℤ, (j : ℂ) =
        a + b - (c - ((d - (m + n - (i : ℤ)) - 1 : ℤ) : ℂ)) - 1 := by
      rintro ⟨j, hj⟩
      refine hr₀ ⟨j - (i : ℤ), ?_⟩
      push_cast at hj ⊢
      rw [hj]; dsimp [r₀]; ring
    have hI : ¬ ∃ j : ℤ, (j : ℂ) =
        (a + ((d - (n + (i : ℤ)) - 1 : ℤ) : ℂ)) + b - c - 1 := by
      rintro ⟨j, hj⟩
      refine hr₀ ⟨j - m + (i : ℤ), ?_⟩
      push_cast at hj ⊢
      rw [hj]; dsimp [r₀]; ring
    have hR : ¬ ∃ j : ℤ, (j : ℂ) =
        a + (b + ((d - (m + (i : ℤ)) - 1 : ℤ) : ℂ)) - c - 1 := by
      rintro ⟨j, hj⟩
      refine hr₀ ⟨j - n + (i : ℤ), ?_⟩
      push_cast at hj ⊢
      rw [hj]; dsimp [r₀]; ring
    simp only [nativeModuleFieldBlocks_zero_noninteger B hB _ _ _ hO,
      nativeModuleFieldBlocks_zero_noninteger B hB _ _ _ hI,
      nativeModuleFieldBlocks_zero_noninteger B hB _ _ _ hR, LinearMap.zero_apply,
      Submodule.coe_zero, map_zero, smul_zero, sub_zero]

/-- The usual module Jacobi equation supplies every logarithmic coefficient. -/
theorem nativeModuleFieldBlocks_logJacobi {d : ℤ} {u : V} (hu : u ∈ A.grading d)
    (a b c : ℂ) (m n : ℤ) (k : ℕ) :
    logJacobiCoeff hu n (nativeModuleFieldBlocks B hB) a b c m k = 0 := by
  let _ := adjointWeight_finiteDimensional (A := A) a
  by_cases hk : k = 0
  · subst k
    exact nativeModuleFieldBlocks_logJacobi_zero B hB hu a b c m n
  · apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [LinearMap.zero_apply, Submodule.coe_zero]
    rw [coe_logJacobiCoeff_apply hu n _ a b c m v x (nativeModuleFieldBlocks_truncated B hB a b)]
    exact finsum_eq_zero_of_forall_eq_zero fun i ↦ by
      simp only [nativeModuleFieldBlocks_pos B hB _ _ _ hk, LinearMap.zero_apply,
        Submodule.coe_zero, map_zero, smul_zero, sub_zero]

attribute [local instance] adjointWeight_finiteDimensional

/-- The actual weak-module field satisfies the completed Jacobi equation at every branch. -/
theorem nativeModuleField_completedJacobi (n m : ℤ) (l z : ℂ) (hz : Complex.exp l = z)
    (u : V) (c : ℂ) :
    let hA := adjointWeight_isInternal (A := A)
    stateJacobiCoeff hA hB (nativeModuleFieldBlocks B hB) n m l z c
      (nativeModuleFieldBlocks_hasWeightRecurrence B hB) hz
      (nativeModuleFieldBlocks_truncated B hB) u = 0 := by
  apply stateJacobiCoeff_eq_zero_of_homogeneous
  intro d v hv
  apply (nativeJacobiCoeff_eq_zero_iff hv n _ c m _ hB l z
    (nativeModuleFieldBlocks_hasWeightRecurrence B hB) hz
    (nativeModuleFieldBlocks_truncated B hB)).mpr
  exact fun a b k ↦ nativeModuleFieldBlocks_logJacobi B hB hv a b c m n k

omit [∀ b, FiniteDimensional ℂ (Weight B b)] in
/-- At each integral mode the completed native field carries the ordinary Laurent power. -/
theorem coe_evaluateCompleted_nativeModuleField (l z : ℂ) (hz : Complex.exp l = z)
    (a b c : ℂ) (r : ℤ) (hr : (r : ℂ) = a + b - c - 1)
    (v : Weight A.adjointWeakModule a) (x : Weight B b) :
    (↑(evaluateCompleted (adjointWeight_isInternal (A := A)) hB
      (nativeModuleFieldBlocks B hB) l (v : V) (x : M) c) : M) =
      z ^ (-r - 1) • (((B.field (v : V))[[r]]) x) := by
  rw [evaluateCompleted_weight, evaluateWeightBlock_eq_sum _ _ _ _ _ 1
    (fun k hk ↦ nativeModuleFieldBlocks_pos B hB _ _ _ (by omega : k ≠ 0))]
  simp only [Finset.sum_range_one, pow_zero, one_smul, LinearMap.smul_apply, Submodule.coe_smul]
  rw [coe_nativeModuleFieldBlocks_of_int B hB a b c r hr]
  have hpow : l * (c - a - b) = ((-r - 1 : ℤ) : ℂ) * l := by push_cast; rw [hr]; ring
  rw [hpow, Complex.exp_intCast_mul, hz]

omit [∀ b, FiniteDimensional ℂ (Weight B b)] in
/-- At P(1), the completed native field is literally the original Laurent mode on each
prescribed output projection. -/
theorem coe_evaluateCompleted_nativeModuleField_one
    (a b c : ℂ) (r : ℤ) (hr : (r : ℂ) = a + b - c - 1)
    (v : Weight A.adjointWeakModule a) (x : Weight B b) :
    (↑(evaluateCompleted (adjointWeight_isInternal (A := A)) hB
      (nativeModuleFieldBlocks B hB) 0 (v : V) (x : M) c) : M) =
      ((B.field (v : V))[[r]]) x := by
  simpa using coe_evaluateCompleted_nativeModuleField B hB 0 1 Complex.exp_zero a b c r hr v x

/-- The actual weak-module field satisfies the literal P(1) completed Jacobi equation. -/
theorem nativeModuleField_completedJacobi_one (n m : ℤ) (u : V) (c : ℂ) :
    let hA := adjointWeight_isInternal (A := A)
    stateJacobiCoeff hA hB (nativeModuleFieldBlocks B hB) n m 0 1 c
      (nativeModuleFieldBlocks_hasWeightRecurrence B hB) Complex.exp_zero
      (nativeModuleFieldBlocks_truncated B hB) u = 0 :=
  nativeModuleField_completedJacobi B hB n m 0 1 Complex.exp_zero u c

end TauCeti.VertexOperator.WeightCompletion
