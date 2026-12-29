/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, Jin-Cheng Guu, The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Field.NegOnePow
import TauCeti.Algebra.BigOperators.NatAntidiagonal
public import TauCeti.Algebra.Vertex.Comparison.P1LogarithmicReconstruction.CompatibleCarrier
public import TauCeti.Algebra.Vertex.Comparison.P1LogarithmicReconstruction.Jacobi
public import TauCeti.Algebra.Vertex.Comparison.P1LogarithmicReconstruction.PairedCompatibility

/-!
# P(1) compatible logarithmic reconstruction: RestrictedBidual

This module is part of the natural reconstruction equivalence from full P(1)-compatible maps to
logarithmic intertwining fields. The construction follows Huang--Lepowsky--Zhang I--IV and retains
the Apache-2.0 Popov--Rastelli source-port attribution.
-/

/- Restricted evaluation and native opposite modes, after HLZ I (2.98). -/

public section

noncomputable section

open scoped BigOperators DirectSum VertexOperator
open TauCeti.VertexOperator.P1

namespace TauCeti.VertexOperator.WeightCompletion

variable {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V} {D : A.WeakModule P} [DecidableEq ℂ]

/-- The original module's evaluation on its actual restricted dual. -/
@[expose] def restrictedEvaluation (hD : DirectSum.IsInternal (Weight D)) :
    P →ₗ[ℂ] Module.Dual ℂ (RestrictedDual D) :=
  (pairing D).comp (toCompletion hD)

/-- A native homogeneous mode at a completed projection only uses the uniquely shifted input. -/
theorem toCompletion_mode_weight (hD : DirectSum.IsInternal (Weight D))
    {d : ℤ} {u : V} (hu : u ∈ A.grading d) (n : ℤ) (e c : ℂ)
    (hc : c = e + ((d - n - 1 : ℤ) : ℂ)) (x : P) :
    toCompletion hD (((D.field u)[[n]]) x) c =
      weightModeAt D hu n e c hc (toCompletion hD x e) := by
  have hx : x ∈ ⨆ w, Weight D w := by rw [hD.submodule_iSup_eq_top]; trivial
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | mem b x hx =>
    let y : Weight D b := ⟨x, hx⟩
    let a := b + ((d - n - 1 : ℤ) : ℂ)
    let z : Weight D a := weightMode D hu n b y
    have hz : (z : P) = ((D.field u)[[n]]) x := coe_weightMode_apply D hu n b y
    rw [← hz]
    change toCompletion hD (z : P) c = weightModeAt D hu n e c hc (toCompletion hD (y : P) e)
    rw [toCompletion_weight hD a z, toCompletion_weight hD b y]
    by_cases he : b = e
    · subst b
      have ha : c = a := hc
      subst c
      dsimp only [a]
      simp only [Pi.single_eq_same]
      apply Subtype.ext
      rw [coe_weightModeAt_apply]
      exact hz
    · have ha : c ≠ a := by
        intro h
        exact he (add_right_cancel (h.symm.trans hc))
      rw [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne (Ne.symm he), map_zero]

/-- The weightwise transpose pairs with the genuine original native mode. -/
theorem restrictedEvaluation_transposeWeightMode (hD : DirectSum.IsInternal (Weight D))
    {d : ℤ} {u : V} (hu : u ∈ A.grading d) (n : ℤ) (c : ℂ)
    (f : Module.Dual ℂ (Weight D c)) (x : P) :
    restrictedEvaluation hD x (transposeWeightMode hu n c f) =
      restrictedEvaluation hD (((D.field u)[[n]]) x)
        (DirectSum.lof ℂ ℂ (fun b ↦ Module.Dual ℂ (Weight D b)) c f) := by
  simp only [restrictedEvaluation, LinearMap.comp_apply, transposeWeightMode, pairing_lof]
  congr 1
  exact (toCompletion_mode_weight hD hu n _ c (by ring) x).symm

/-- On a finite restricted vector the defining formula is the opposite-mode adjunction. -/
theorem restrictedEvaluation_oppositeMode (hD : DirectSum.IsInternal (Weight D))
    (D' : A.WeakModule (RestrictedDual D)) (hD' : HasOppositeTransposeModes D D')
    {d : ℤ} {u : V} (hu : u ∈ A.grading d) (n : ℤ) (K : ℕ)
    (hK : ∀ j : ℕ, K ≤ j → (A.L 1 ^ j) u = 0) (x : P) (g : RestrictedDual D) :
    restrictedEvaluation hD x (((D'.field u)[[n]]) g) =
      (-1 : ℂ) ^ d • ∑ j ∈ Finset.range K, (j.factorial : ℂ)⁻¹ •
        restrictedEvaluation hD
          (((D.field ((A.L 1 ^ j) u))[[2 * d - n - 2 - j]]) x) g := by
  induction g using DirectSum.induction_on with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, hf, hg, smul_add, Finset.sum_add_distrib]
  | of c f =>
    rw [← DirectSum.lof_eq_of ℂ, hD' d u hu n c f K hK]
    simp only [map_smul, map_sum, restrictedEvaluation_transposeWeightMode hD]

end TauCeti.VertexOperator.WeightCompletion

/- The full twice-transposed mode on actual restricted evaluation. -/

public section

noncomputable section

open Finset
open scoped BigOperators DirectSum VertexOperator
open TauCeti.VertexOperator.P1

namespace TauCeti.VertexOperator.WeightCompletion

private theorem sum_signed_inverse_factorials (r : ℕ) :
    (∑ ij ∈ antidiagonal r,
      (-1 : ℂ) ^ ij.1 * (ij.1.factorial : ℂ)⁻¹ * (ij.2.factorial : ℂ)⁻¹) =
      if r = 0 then 1 else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hf (i : ℕ) (hi : i ∈ range (r + 1)) :
      (-1 : ℂ) ^ i * (i.factorial : ℂ)⁻¹ * ((r - i).factorial : ℂ)⁻¹ =
        ((-1 : ℂ) ^ i * (r.choose i : ℂ)) * (r.factorial : ℂ)⁻¹ := by
    have hle : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hfac : (r.choose i : ℂ) * (i.factorial : ℂ) * ((r - i).factorial : ℂ) =
        (r.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hi0 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    have hj0 : ((r-i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r-i)
    have hr0 : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
    field_simp
    rw [← hfac]
    ring
  rw [sum_congr rfl hf, ← sum_mul]
  have hbin : ∑ i ∈ range (r + 1), (-1 : ℂ) ^ i * (r.choose i : ℂ) = (0 : ℂ) ^ r := by
    simpa only [one_pow, mul_one, neg_add_cancel] using (add_pow (-1 : ℂ) 1 r).symm
  rw [hbin]
  by_cases hr : r = 0
  · simp [hr]
  · simp [hr, zero_pow hr]

private theorem signed_tower_sum {X : Type*} [AddCommMonoid X] [Module ℂ X]
    (K : ℕ) (F : ℕ → X) (hF : ∀ r : ℕ, K ≤ r → F r = 0) :
    (∑ i ∈ range K, ∑ j ∈ range K,
      ((-1 : ℂ) ^ i * (i.factorial : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹) • F (i + j)) = F 0 := by
  let G (i j : ℕ) := ((-1 : ℂ) ^ i * (i.factorial : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹) • F (i+j)
  change (∑ i ∈ range K, ∑ j ∈ range K, G i j) = _
  rw [Finset.Nat.sum_range_sum_range_eq_add G (L := K) le_rfl le_rfl]
  have htail : ∑ i ∈ range K, ∑ j ∈ range (K - (K - i)), G i (K-i+j) = 0 := by
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    simp [G, hF _ (by omega : K ≤ i + (K-i+j))]
  rw [htail, add_zero, ← Finset.Nat.sum_range_sum_antidiagonal G]
  have hrow (r : ℕ) : (∑ ij ∈ antidiagonal r, G ij.1 ij.2) = if r = 0 then F 0 else 0 := by
    calc
      _ = (∑ ij ∈ antidiagonal r,
          (-1 : ℂ) ^ ij.1 * (ij.1.factorial : ℂ)⁻¹ * (ij.2.factorial : ℂ)⁻¹) • F r := by
        rw [sum_smul]
        exact sum_congr rfl fun ij hij ↦ by simp only [G, HasAntidiagonal.mem_antidiagonal.mp hij]
      _ = _ := by rw [sum_signed_inverse_factorials]; split <;> simp_all
  simp_rw [hrow]
  by_cases hK : 0 < K
  · rw [sum_eq_single_of_mem 0 (mem_range.mpr hK)]
    · simp
    · intro n _ hn
      simp [hn]
  · have hzero : K = 0 := by omega
    simp [hzero, hF 0 (by omega)]

variable {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V} {D : A.WeakModule P} [DecidableEq ℂ]

/-- Applying the weight-shifted opposite transform again evaluates to the original native mode. -/
theorem restrictedEvaluation_doubleOpposite (hD : DirectSum.IsInternal (Weight D))
    (D' : A.WeakModule (RestrictedDual D)) (hD' : HasOppositeTransposeModes D D')
    {d : ℤ} {u : V} (hu : u ∈ A.grading d) (n : ℤ) (K : ℕ)
    (hK : ∀ j : ℕ, K ≤ j → (A.L 1 ^ j) u = 0) (x : P) (g : RestrictedDual D) :
    (-1 : ℂ) ^ d • ∑ j ∈ range K, (j.factorial : ℂ)⁻¹ •
      restrictedEvaluation hD x (((D'.field ((A.L 1 ^ j) u))[[2 * d - n - 2 - j]]) g) =
    restrictedEvaluation hD (((D.field u)[[n]]) x) g := by
  let F (r : ℕ) := restrictedEvaluation hD (((D.field ((A.L 1 ^ r) u))[[n - r]]) x) g
  have hF (r : ℕ) (hr : K ≤ r) : F r = 0 := by simp [F, hK r hr]
  have h0 : F 0 = restrictedEvaluation hD (((D.field u)[[n]]) x) g := by simp [F]
  rw [← h0, ← signed_tower_sum K F hF]
  rw [smul_sum]
  apply sum_congr rfl
  intro j _
  have hK' (k : ℕ) (hk : K ≤ k) : (A.L 1 ^ k) ((A.L 1 ^ j) u) = 0 := by
    rw [← mul_apply_eq_comp, ← pow_add]
    exact hK _ (by omega)
  rw [restrictedEvaluation_oppositeMode hD D' hD' (L_one_pow_mem hu j) _ K hK']
  simp only [Finset.smul_sum]
  apply sum_congr rfl
  intro k _
  simp only [F, ← mul_apply_eq_comp, ← pow_add, smul_smul]
  have hidx : 2 * (d - j) - (2 * d - n - 2 - j) - 2 - k = n - ((j + k : ℕ) : ℤ) := by omega
  rw [hidx, Nat.add_comm k j]
  have hsign : (-1 : ℂ) ^ d * (-1 : ℂ) ^ (d - (j : ℤ)) = (-1 : ℂ) ^ j := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← zpow_natCast]
    have ht : d + (d - (j : ℤ)) = 2 * (d - (j : ℤ)) + (j : ℤ) := by omega
    rw [ht, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
    norm_num
  congr 1
  calc
    _ = ((-1 : ℂ) ^ d * (-1 : ℂ) ^ (d - (j : ℤ))) *
        (j.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹ := by ring
    _ = _ := by rw [hsign]

end TauCeti.VertexOperator.WeightCompletion

/- The canonical all-mode evaluation on the restricted double dual. -/

public section

noncomputable section

open scoped BigOperators DirectSum VertexOperator
open TauCeti.VertexOperator.P1

namespace TauCeti.VertexOperator.WeightCompletion

variable {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V} {D : A.WeakModule P} [DecidableEq ℂ]

/-- On a homogeneous original vector restricted evaluation reads the matching dual component. -/
theorem restrictedEvaluation_weight (hD : DirectSum.IsInternal (Weight D))
    (c : ℂ) (x : Weight D c) (g : RestrictedDual D) :
    restrictedEvaluation hD (x : P) g = g c x := by
  classical
  rw [restrictedEvaluation, LinearMap.comp_apply, toCompletion_weight hD c x, pairing_eq_sum]
  rw [Finset.sum_eq_single c]
  · rw [Pi.single_eq_same]
  · intro w _ hw
    rw [Pi.single_eq_of_ne hw, map_zero]
  · intro hc
    rw [DFinsupp.notMem_support_iff.mp hc, LinearMap.zero_apply]

/-- Evaluation separates actual finitely supported dual vectors. -/
theorem restrictedEvaluation_separates (hD : DirectSum.IsInternal (Weight D))
    {f g : RestrictedDual D}
    (h : ∀ x : P, restrictedEvaluation hD x f = restrictedEvaluation hD x g) : f = g := by
  apply DFinsupp.ext
  intro c
  apply LinearMap.ext
  intro x
  simpa only [restrictedEvaluation_weight] using h (x : P)

variable [∀ c, FiniteDimensional ℂ (Weight D c)]
  (hD : DirectSum.IsInternal (Weight D)) (D' : A.WeakModule (RestrictedDual D))
  (piece : ∀ c, Weight D' c ≃ₗ[ℂ] Module.Dual ℂ (Weight D c))

/-- Assemble the genuine finite-dimensional evaluations on the matching actual pieces. -/
def restrictedBidualEquiv : P ≃ₗ[ℂ] RestrictedDual D' :=
  (weightSumEquiv hD).symm.trans (DFinsupp.mapRange.linearEquiv fun c ↦
    (Module.evalEquiv ℂ (Weight D c)).trans (piece c).dualMap)

/-- The assembled double-dual equivalence realizes evaluation on every supported vector. -/
theorem restrictedBidualEquiv_pairing (hD' : DirectSum.IsInternal (Weight D'))
    (hpiece : ∀ (c : ℂ) (g : Weight D' c),
      (g : RestrictedDual D) =
        DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) c (piece c g))
    (x : P) (g : RestrictedDual D) :
    restrictedEvaluation hD' g (restrictedBidualEquiv hD D' piece x) =
      restrictedEvaluation hD x g := by
  have hg : g ∈ ⨆ c, Weight D' c := by rw [hD'.submodule_iSup_eq_top]; trivial
  induction hg using Submodule.iSup_induction' with
  | zero => simp
  | add g k _ _ hg hk => simp only [map_add, LinearMap.add_apply, hg, hk]
  | mem c g hg =>
    let z : Weight D' c := ⟨g, hg⟩
    change restrictedEvaluation hD' (z : RestrictedDual D) (restrictedBidualEquiv hD D' piece x) =
      restrictedEvaluation hD x (z : RestrictedDual D)
    rw [restrictedEvaluation_weight hD' c z, hpiece c z]
    rw [restrictedEvaluation, LinearMap.comp_apply, pairing_lof, toCompletion_apply]
    rw [restrictedBidualEquiv, LinearEquiv.trans_apply]
    rfl

/-- The canonical restricted-bidual evaluation commutes with every genuine native mode. -/
theorem restrictedBidualEquiv_map_mode (D'' : A.WeakModule (RestrictedDual D'))
    (hop : HasOppositeTransposeModes D D') (hop' : HasOppositeTransposeModes D' D'')
    (hD' : DirectSum.IsInternal (Weight D'))
    (hpiece : ∀ (c : ℂ) (g : Weight D' c),
      (g : RestrictedDual D) =
        DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) c (piece c g))
    (v : V) (n : ℤ) (x : P) :
    restrictedBidualEquiv hD D' piece (((D.field v)[[n]]) x) =
      ((D''.field v)[[n]]) (restrictedBidualEquiv hD D' piece x) := by
  have hv : v ∈ ⨆ d, A.grading d := by rw [A.isInternal_grading.submodule_iSup_eq_top]; trivial
  induction hv using Submodule.iSup_induction' with
  | zero => simp
  | add u v _ _ hu hv =>
    simp only [map_add, Pi.add_apply, LinearMap.add_apply, hu, hv]
  | mem d u hu =>
    apply restrictedEvaluation_separates hD'
    intro g
    let K := (d - A.grading_bounded_below.choose + 1).toNat
    have hK (j : ℕ) (hj : K ≤ j) : (A.L 1 ^ j) u = 0 :=
      oppositeTower_zero A.grading_bounded_below.choose_spec hu j (by dsimp [K] at hj; omega)
    rw [restrictedBidualEquiv_pairing hD D' piece hD' hpiece,
      restrictedEvaluation_oppositeMode hD' D'' hop' hu n K hK]
    simp only [restrictedBidualEquiv_pairing hD D' piece hD' hpiece]
    exact (restrictedEvaluation_doubleOpposite hD D' hop hu n K hK x g).symm

/-- Evaluation is a native weak-module morphism on the actual restricted double dual. -/
def restrictedBidualHom (D'' : A.WeakModule (RestrictedDual D'))
    (hop : HasOppositeTransposeModes D D') (hop' : HasOppositeTransposeModes D' D'')
    (hD' : DirectSum.IsInternal (Weight D'))
    (hpiece : ∀ (c : ℂ) (g : Weight D' c),
      (g : RestrictedDual D) =
        DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) c (piece c g)) :
    D.Hom D'' where
  toLinearMap := (restrictedBidualEquiv hD D' piece).toLinearMap
  map_ncoeff_field_apply' := restrictedBidualEquiv_map_mode hD D' piece D'' hop hop' hD' hpiece

/-- The inverse of restricted-bidual evaluation also commutes with all native modes. -/
def restrictedBidualInverseHom (D'' : A.WeakModule (RestrictedDual D'))
    (hop : HasOppositeTransposeModes D D') (hop' : HasOppositeTransposeModes D' D'')
    (hD' : DirectSum.IsInternal (Weight D'))
    (hpiece : ∀ (c : ℂ) (g : Weight D' c),
      (g : RestrictedDual D) =
        DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) c (piece c g)) :
    D''.Hom D where
  toLinearMap := (restrictedBidualEquiv hD D' piece).symm.toLinearMap
  map_ncoeff_field_apply' v n g := by
    apply (restrictedBidualEquiv hD D' piece).injective
    change restrictedBidualEquiv hD D' piece
      ((restrictedBidualEquiv hD D' piece).symm (((D''.field v)[[n]]) g)) =
      restrictedBidualEquiv hD D' piece
        (((D.field v)[[n]]) ((restrictedBidualEquiv hD D' piece).symm g))
    rw [LinearEquiv.apply_symm_apply,
      restrictedBidualEquiv_map_mode hD D' piece D'' hop hop' hD' hpiece,
      LinearEquiv.apply_symm_apply]

/-- Evaluation after the inverse native morphism is the identity. -/
theorem restrictedBidualHom_inverse_apply (D'' : A.WeakModule (RestrictedDual D'))
    (hop : HasOppositeTransposeModes D D') (hop' : HasOppositeTransposeModes D' D'')
    (hD' : DirectSum.IsInternal (Weight D'))
    (hpiece : ∀ (c : ℂ) (g : Weight D' c),
      (g : RestrictedDual D) =
        DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) c (piece c g))
    (f : RestrictedDual D') :
    (restrictedBidualHom hD D' piece D'' hop hop' hD' hpiece).toFun
      ((restrictedBidualInverseHom hD D' piece D'' hop hop' hD' hpiece).toFun f) = f :=
  (restrictedBidualEquiv hD D' piece).apply_symm_apply f

/-- The inverse native morphism after evaluation is the identity. -/
theorem restrictedBidualInverseHom_forward_apply (D'' : A.WeakModule (RestrictedDual D'))
    (hop : HasOppositeTransposeModes D D') (hop' : HasOppositeTransposeModes D' D'')
    (hD' : DirectSum.IsInternal (Weight D'))
    (hpiece : ∀ (c : ℂ) (g : Weight D' c),
      (g : RestrictedDual D) =
        DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) c (piece c g))
    (x : P) :
    (restrictedBidualInverseHom hD D' piece D'' hop hop' hD' hpiece).toFun
      ((restrictedBidualHom hD D' piece D'' hop hop' hD' hpiece).toFun x) = x :=
  (restrictedBidualEquiv hD D' piece).symm_apply_apply x

end TauCeti.VertexOperator.WeightCompletion

/- Native restricted transpose and its evaluation adjunction, after HLZ I (2.102). -/

public section

noncomputable section

open scoped BigOperators DirectSum VertexOperator
open TauCeti.VertexOperator.P1
open TauCeti.FormalVertexAxioms.WeakModule

namespace TauCeti.VertexOperator.WeightCompletion

variable {V P Q : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
  [AddCommGroup Q] [Module ℂ Q] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {D : A.WeakModule P} {E : A.WeakModule Q} [DecidableEq ℂ]
  (hD : DirectSum.IsInternal (Weight D)) (hE : DirectSum.IsInternal (Weight E))

/-- The transpose of a native morphism pairs with the original morphism on arbitrary vectors. -/
theorem restrictedEvaluation_restrictedDualMap (f : D.Hom E) (x : P) (g : RestrictedDual E) :
    restrictedEvaluation hD x (restrictedDualMap f g) = restrictedEvaluation hE (f.toFun x) g := by
  simp only [restrictedEvaluation, LinearMap.comp_apply]
  change _ = pairing E (toCompletion hE (f x)) g
  rw [← completionMap_toCompletion f hD hE, pairing_completionMap]

include hD hE in
/-- The weightwise restricted transpose intertwines all actual opposite modes. -/
theorem restrictedDualMap_map_mode (D' : A.WeakModule (RestrictedDual D))
    (E' : A.WeakModule (RestrictedDual E)) (hop : HasOppositeTransposeModes D D')
    (hop' : HasOppositeTransposeModes E E') (f : D.Hom E) (v : V) (n : ℤ)
    (g : RestrictedDual E) :
    restrictedDualMap f (((E'.field v)[[n]]) g) =
      ((D'.field v)[[n]]) (restrictedDualMap f g) := by
  have hv : v ∈ ⨆ d, A.grading d := by rw [A.isInternal_grading.submodule_iSup_eq_top]; trivial
  induction hv using Submodule.iSup_induction' with
  | zero => simp
  | add u v _ _ hu hv => simp only [map_add, Pi.add_apply, LinearMap.add_apply, hu, hv]
  | mem d u hu =>
    apply restrictedEvaluation_separates hD
    intro x
    let K := (d - A.grading_bounded_below.choose + 1).toNat
    have hK (j : ℕ) (hj : K ≤ j) : (A.L 1 ^ j) u = 0 :=
      oppositeTower_zero A.grading_bounded_below.choose_spec hu j (by dsimp [K] at hj; omega)
    rw [restrictedEvaluation_restrictedDualMap hD hE,
      restrictedEvaluation_oppositeMode hE E' hop' hu n K hK,
      restrictedEvaluation_oppositeMode hD D' hop hu n K hK]
    simp only [restrictedEvaluation_restrictedDualMap hD hE, f.map_ncoeff_field_apply']

/-- The genuine restricted transpose is a native contravariant weak-module morphism. -/
def restrictedTransposeHom (D' : A.WeakModule (RestrictedDual D))
    (E' : A.WeakModule (RestrictedDual E)) (hop : HasOppositeTransposeModes D D')
    (hop' : HasOppositeTransposeModes E E') (f : D.Hom E) : E'.Hom D' where
  toLinearMap := restrictedDualMap f
  map_ncoeff_field_apply' := restrictedDualMap_map_mode hD hE D' E' hop hop' f

/-- The restricted transpose retains the canonical evaluation adjunction. -/
theorem restrictedTransposeHom_pair (D' : A.WeakModule (RestrictedDual D))
    (E' : A.WeakModule (RestrictedDual E)) (hop : HasOppositeTransposeModes D D')
    (hop' : HasOppositeTransposeModes E E') (f : D.Hom E) (x : P) (g : RestrictedDual E) :
    restrictedEvaluation hD x ((restrictedTransposeHom hD hE D' E' hop hop' f).toFun g) =
      restrictedEvaluation hE (f.toFun x) g :=
  restrictedEvaluation_restrictedDualMap hD hE f x g

variable {M N M₁ N₁ : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup N₁] [Module ℂ N₁]
  {B : A.WeakModule M} {C : A.WeakModule N} {B₁ : A.WeakModule M₁} {C₁ : A.WeakModule N₁}

open scoped TensorProduct

/-- Precompose both inputs and apply the restricted transpose in the target slot. -/
def pairedMapTransport (l : B₁.Hom B) (r : C₁.Hom C) (f : D.Hom E)
    (J : PairedMap (M := M) (N := N) D) : PairedMap (M := M₁) (N := N₁) E :=
  (TensorProduct.map l.toLinearMap r.toLinearMap).dualMap.comp (J.comp (restrictedDualMap f))

variable [∀ c, FiniteDimensional ℂ (Weight D c)] [∀ c, FiniteDimensional ℂ (Weight E c)]
  [∀ c, FiniteDimensional ℂ (Weight B c)] [∀ c, FiniteDimensional ℂ (Weight C c)]
  [∀ c, FiniteDimensional ℂ (Weight B₁ c)] [∀ c, FiniteDimensional ℂ (Weight C₁ c)]

/-- Completed reconstruction at unit point is natural in the three native module maps. -/
theorem evaluateCompleted_pairedMapTransport (l : B₁.Hom B) (r : C₁.Hom C) (f : D.Hom E)
    (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
    (hB₁ : DirectSum.IsInternal (Weight B₁)) (hC₁ : DirectSum.IsInternal (Weight C₁))
    (J : PairedMap (M := M) (N := N) D) (x : M₁) (y : N₁) :
    evaluateCompleted hB₁ hC₁ (pairedLogBlocks (pairedMapTransport l r f J)) 0 x y =
      completionMap f (evaluateCompleted hB hC (pairedLogBlocks J) 0 (l x) (r y)) := by
  rw [evaluateCompleted_pairedLogBlocks, evaluateCompleted_pairedLogBlocks]
  simpa only [TensorProduct.map_tmul, Hom.coe_toLinearMap] using
    fromTensorDual_natural D J l.toLinearMap r.toLinearMap f
      (pairedMapTransport l r f J) (fun _ _ ↦ rfl) (x ⊗ₜ[ℂ] y)

end TauCeti.VertexOperator.WeightCompletion

/- Unit-point reconstruction on the actual compatible module and weight blocks. -/

public section

noncomputable section

open scoped DirectSum TensorProduct VertexOperator
open TauCeti.VertexOperator.P1
open TauCeti.FormalVertexAxioms.WeakModule

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

section Native

variable (D' : A.WeakModule (RestrictedDual D))

/-- Forget the compatible subtype while retaining the original native morphism's map. -/
def pairedMapOfHom (H : D'.Hom (compatibleCarrierWeakModule B C)) :
    PairedMap (M := M) (N := N) D :=
  (compatibleCarrier B C).subtype.comp H.toLinearMap

theorem pairedMapOfHom_mem (H : D'.Hom (compatibleCarrierWeakModule B C))
    (f : RestrictedDual D) : pairedMapOfHom D' H f ∈ compatibleCarrier B C :=
  (H f).property

theorem pairedMapOfHom_intertwines (H : D'.Hom (compatibleCarrierWeakModule B C)) :
    PairedOppositeIntertwines (B := B) (C := C) D' (pairedMapOfHom D' H) := by
  intro u n f
  change oppositeModes B C n u (H f) =
    (H (((D'.field u)[[n]]) f) : Module.Dual ℂ (M ⊗[ℂ] N))
  rw [H.map_ncoeff_field_apply, compatibleCarrierWeakModule_ncoeff_coe]

end Native

variable [DecidableEq ℂ]
  [∀ c, FiniteDimensional ℂ (Weight D c)]
  [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))

/-- The full Jacobi and weight recurrence conditions on finite logarithmic blocks. -/
structure P1LogBlockLaws (F : Blocks B C D) : Prop where
  recurrence : HasWeightRecurrence F
  jacobi : ∀ n m (u : V) (r : ℂ) (k : ℕ), stateLogJacobiCoeff hB hC F n m u r k = 0

variable (D' : A.WeakModule (RestrictedDual D))
  (hop : HasOppositeTransposeModes D D') (hD : WeightCosetsLowerTruncated D)

/-- Reconstruct every coefficient of a logarithmic field from a native morphism. -/
def logBlocksOfCompatibleHom (H : D'.Hom (compatibleCarrierWeakModule B C)) :
    {F : Blocks B C D // P1LogBlockLaws hB hC F} := by
  let J := pairedMapOfHom D' H
  have hr := pairedCoproductIntertwines_of_opposite D' hop J (pairedMapOfHom_intertwines D' H)
  have hm f := (mem_compatibleCarrier_iff B C (J f)).mp (pairedMapOfHom_mem D' H f)
  refine ⟨pairedLogBlocks J, pairedLogBlocks_recurrence J, fun n m u r k ↦ ?_⟩
  exact paired_logJacobi J hr (pairedGradingRestricted_of_weightCosets hD J)
    (fun f ↦ (hm f).1) (fun f ↦ (hm f).2) hB hC m n u r k

/-- Pair a recurrent full Jacobi family with arbitrary supported dual vectors. -/
def compatibleHomOfLogBlocks (F : {F : Blocks B C D // P1LogBlockLaws hB hC F}) :
    D'.Hom (compatibleCarrierWeakModule B C) := by
  let J := tensorDualOfBlocks hB hC F.val
  have he : pairedLogBlocks J = F.val :=
    pairedLogBlocks_tensorDualOfBlocks hB hC F.val F.property.recurrence
  refine pairedCompatibleHom D' hop hD J hB hC (fun n m ↦ ?_)
  apply (stateJacobi_eq_zero_iff hB hC (pairedLogBlocks J) n m 0 1
    (pairedLogBlocks_recurrence J) Complex.exp_zero
    (pairedLogBlocks_pointwise_truncated J (pairedGradingRestricted_of_weightCosets hD J))).mpr
  simpa only [he] using F.property.jacobi n m

theorem pairedMapOfHom_compatibleHomOfLogBlocks
    (F : {F : Blocks B C D // P1LogBlockLaws hB hC F}) :
    pairedMapOfHom D' (compatibleHomOfLogBlocks hB hC D' hop hD F) =
      tensorDualOfBlocks hB hC F.val := by
  apply LinearMap.ext
  intro f
  unfold pairedMapOfHom compatibleHomOfLogBlocks pairedCompatibleHom
  rfl

/-- The two actual constructions are inverse on the full block and compatible morphism carriers. -/
def compatibleHomLogBlocksEquiv :
    D'.Hom (compatibleCarrierWeakModule B C) ≃ {F : Blocks B C D // P1LogBlockLaws hB hC F} where
  toFun := logBlocksOfCompatibleHom hB hC D' hop hD
  invFun := compatibleHomOfLogBlocks hB hC D' hop hD
  left_inv H := by
    apply Hom.ext
    intro f
    apply Subtype.ext
    change pairedMapOfHom D' (compatibleHomOfLogBlocks hB hC D' hop hD
      (logBlocksOfCompatibleHom hB hC D' hop hD H)) f = pairedMapOfHom D' H f
    rw [pairedMapOfHom_compatibleHomOfLogBlocks]
    change tensorDualOfBlocks hB hC (pairedLogBlocks (pairedMapOfHom D' H)) f = _
    rw [tensorDualOfBlocks_pairedLogBlocks]
  right_inv F := by
    apply Subtype.ext
    change pairedLogBlocks (pairedMapOfHom D' (compatibleHomOfLogBlocks hB hC D' hop hD F)) = F.val
    rw [pairedMapOfHom_compatibleHomOfLogBlocks]
    exact pairedLogBlocks_tensorDualOfBlocks hB hC F.val F.property.recurrence

end TauCeti.VertexOperator.WeightCompletion

/- The actual bidual identifies the original source of the compatible map. -/

public section

noncomputable section

open scoped BigOperators DirectSum
open TauCeti.VertexOperator.P1
open TauCeti.FormalVertexAxioms.WeakModule

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P} [DecidableEq ℂ]
  [∀ c, FiniteDimensional ℂ (Weight D c)]
  [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))

/-- The whole logarithmic tail vanishes past a common integer-translate bound. -/
theorem P1LogBlockLaws.truncated (hD : WeightCosetsLowerTruncated D)
    {F : Blocks B C D} (hF : P1LogBlockLaws hB hC F) (a b g : ℂ) :
    ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k, F a b (g - (i : ℂ)) k = 0 := by
  let J := tensorDualOfBlocks hB hC F
  have he : pairedLogBlocks J = F :=
    pairedLogBlocks_tensorDualOfBlocks hB hC F hF.recurrence
  simpa only [he] using
    pairedLogBlocks_truncated (B := B) (C := C) J (pairedGradingRestricted_of_weightCosets hD J) a b g

/-- The full logarithmic Jacobi equations imply actual translation in every log degree. -/
theorem P1LogBlockLaws.derivative (hD : WeightCosetsLowerTruncated D)
    {F : Blocks B C D} (hF : P1LogBlockLaws hB hC F) (a b c : ℂ) (k : ℕ) :
    let T := weightMode B A.conformalVector_mem_grading_two 0 a
    (F (a + ((2 - 0 - 1 : ℤ) : ℂ)) b c k).comp T =
      (-(a + b - c)) • F a b c k + ((k : ℂ) + 1) • F a b c (k + 1) := by
  apply logarithmicDerivative_of_jacobi hB hC F hF.recurrence _ a b c k (hF.jacobi 0 1)
  intro a b x y g
  obtain ⟨K, hK⟩ := hF.truncated hB hC hD a b g
  refine ⟨K, fun i hi j ↦ ?_⟩
  rw [hK i hi j, LinearMap.zero_apply, LinearMap.zero_apply]

/-- Uniform tail truncation also holds after evaluating the block on any two inputs. -/
theorem P1LogBlockLaws.pointwiseTruncated (hD : WeightCosetsLowerTruncated D)
    {F : Blocks B C D} (hF : P1LogBlockLaws hB hC F)
    (a b : ℂ) (x : Weight B a) (y : Weight C b) (g : ℂ) :
    ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k, F a b (g - (i : ℂ)) k x y = 0 := by
  obtain ⟨T, hT⟩ := hF.truncated hB hC hD a b g
  refine ⟨T, fun i hi k ↦ ?_⟩
  rw [hT i hi k, LinearMap.zero_apply, LinearMap.zero_apply]

/-- Chosen-branch Jacobi on the completed target is equivalent to the full log Jacobi laws. -/
theorem completedJacobi_iff_p1LogBlockLaws (hD : WeightCosetsLowerTruncated D)
    (F : Blocks B C D) (hF : HasWeightRecurrence F) {l z : ℂ} (hz : Complex.exp l = z) :
    (∀ n m u c, stateJacobiCoeff hB hC F n m l z c hF hz
      (fun a b x y g ↦ by
        let J := tensorDualOfBlocks hB hC F
        have he : pairedLogBlocks J = F := pairedLogBlocks_tensorDualOfBlocks hB hC F hF
        simpa only [he] using pairedLogBlocks_pointwise_truncated J
          (pairedGradingRestricted_of_weightCosets hD J) a b x y g) u = 0) ↔
    P1LogBlockLaws hB hC F := by
  constructor
  · intro h
    exact ⟨hF, fun n m ↦ (stateJacobi_eq_zero_iff hB hC F n m l z hF hz _).mp (h n m)⟩
  · intro h n m
    exact (stateJacobi_eq_zero_iff hB hC F n m l z hF hz _).mpr (h.jacobi n m)

/-- The actual conformal brackets hold at each chosen-point weight projection. -/
theorem P1LogBlockLaws.conformalBracket (hD : WeightCosetsLowerTruncated D)
    {F : Blocks B C D} (hF : P1LogBlockLaws hB hC F) {l z : ℂ} (hz : Complex.exp l = z)
    (c : ℂ) (p : ℕ) (x : M) (y : N) :
    let I := evaluateCompleted hB hC F l
    D.L ((p : ℤ) - 1) (I x y (c + ((p : ℤ) - 1 : ℤ)) : P) =
      (I x (C.L ((p : ℤ) - 1) y) c : P) +
      ∑ t ∈ Finset.range (p + 1),
        ((p.choose t : ℂ) * z ^ t) • (I (B.L ((p : ℤ) - 1 - t) x) y c : P) := by
  apply completed_conformalBracket hB hC F l z c hF.recurrence hz
    (hF.pointwiseTruncated hB hC hD) p x y
  exact (completedJacobi_iff_p1LogBlockLaws hB hC hD F hF.recurrence hz).mpr
    hF 0 p A.conformalVector c

variable (D' : A.WeakModule (RestrictedDual D)) (D'' : A.WeakModule (RestrictedDual D'))
  (hop : HasOppositeTransposeModes D D') (hop' : HasOppositeTransposeModes D' D'')
  (hD : DirectSum.IsInternal (Weight D)) (hD' : DirectSum.IsInternal (Weight D'))
  (piece : ∀ c, Weight D' c ≃ₗ[ℂ] Module.Dual ℂ (Weight D c))
  (hpiece : ∀ (c : ℂ) (g : Weight D' c), (g : RestrictedDual D) =
    DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) c (piece c g))

/-- Precomposing with the actual restricted-bidual comparison preserves the native Hom carrier. -/
def compatibleHomBidualEquiv :
    D.Hom (compatibleCarrierWeakModule B C) ≃ D''.Hom (compatibleCarrierWeakModule B C) where
  toFun H := H.comp (restrictedBidualInverseHom hD D' piece D'' hop hop' hD' hpiece)
  invFun H := H.comp (restrictedBidualHom hD D' piece D'' hop hop' hD' hpiece)
  left_inv H := by
    apply Hom.ext
    intro x
    simp only [Hom.comp_apply]
    congr 1
    exact restrictedBidualInverseHom_forward_apply hD D' piece D'' hop hop' hD' hpiece x
  right_inv H := by
    apply Hom.ext
    intro x
    simp only [Hom.comp_apply]
    congr 1
    exact restrictedBidualHom_inverse_apply hD D' piece D'' hop hop' hD' hpiece x

/-- The unit-point correspondence uses the original module as the source of the compatible map
and reconstructs full logarithmic blocks in its actual contragredient. -/
def compatibleHomLogBlocksOfOriginalEquiv
    [∀ c, FiniteDimensional ℂ (Weight D' c)] (hcoset : WeightCosetsLowerTruncated D') :
    D.Hom (compatibleCarrierWeakModule B C) ≃ {F : Blocks B C D' // P1LogBlockLaws hB hC F} :=
  (compatibleHomBidualEquiv D' D'' hop hop' hD hD' piece hpiece).trans
    (compatibleHomLogBlocksEquiv hB hC D'' hop' hcoset)

end TauCeti.VertexOperator.WeightCompletion

/- Exact recovery on the actual product completion at any chosen logarithm. -/

public section

noncomputable section

open scoped DirectSum TensorProduct

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P} [DecidableEq ℂ]
  [∀ c, FiniteDimensional ℂ (Weight D c)]
  [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))

private theorem moduleExp_cancel (s : ℂ) (x : M) :
    exponentialModule B hB s (exponentialModule B hB (-s) x) = x := by
  change (exponentialModule B hB s * exponentialModule B hB (-s)) x = x
  rw [← exponentialModule_add, add_neg_cancel]
  apply toCompletion_injective hB
  rw [toCompletion_exponentialModule]
  funext c
  rw [exponentialCompletion_apply, exponentialWeight_zero, one_apply_eq_self]

omit [DecidableEq ℂ] in
private theorem completionExp_cancel (s : ℂ) (x : Completion D) :
    exponentialCompletion D s (exponentialCompletion D (-s) x) = x := by
  change (exponentialCompletion D s * exponentialCompletion D (-s)) x = x
  rw [← exponentialCompletion_add, add_neg_cancel]
  funext c
  rw [exponentialCompletion_apply, exponentialWeight_zero, one_apply_eq_self]

/-- Recover the finite log blocks from any bilinear map to the actual product completion. -/
def recoverCompletedBranch (l : ℂ) (I : M →ₗ[ℂ] N →ₗ[ℂ] Completion D) : Blocks B C D :=
  pairedLogBlocks (toTensorDual D (TensorProduct.lift
    ((I.compl₁₂ (exponentialModule B hB l) (exponentialModule C hC l)).compr₂
      (exponentialCompletion D (-l)))))

/-- The recovered blocks have the original weight recurrence. -/
theorem recoverCompletedBranch_recurrence (l : ℂ) (I : M →ₗ[ℂ] N →ₗ[ℂ] Completion D) :
    HasWeightRecurrence (recoverCompletedBranch hB hC l I) := by
  unfold recoverCompletedBranch
  exact pairedLogBlocks_recurrence _

/-- Evaluation recovers the supplied completed map on all input vectors. -/
theorem evaluateCompleted_recoverCompletedBranch (l : ℂ)
    (I : M →ₗ[ℂ] N →ₗ[ℂ] Completion D) :
    evaluateCompleted hB hC (recoverCompletedBranch hB hC l I) l = I := by
  let T := TensorProduct.lift
    ((I.compl₁₂ (exponentialModule B hB l) (exponentialModule C hC l)).compr₂
      (exponentialCompletion D (-l)))
  let J := toTensorDual D T
  have he : fromTensorDual D J = T := by
    apply LinearMap.ext
    intro t
    apply pairing_injective (B := D)
    apply LinearMap.ext
    intro f
    rw [pairing_fromTensorDual, toTensorDual_apply]
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have hs := evaluateCompleted_shift hB hC (recoverCompletedBranch hB hC l I)
    (recoverCompletedBranch_recurrence hB hC l I) 0 l x y
  rw [zero_add] at hs
  rw [hs]
  change exponentialCompletion D l (evaluateCompleted hB hC (pairedLogBlocks J) 0
    (exponentialModule B hB (-l) x) (exponentialModule C hC (-l) y)) = I x y
  rw [evaluateCompleted_pairedLogBlocks, he]
  dsimp only [T]
  rw [TensorProduct.lift.tmul]
  change exponentialCompletion D l (exponentialCompletion D (-l)
    (I (exponentialModule B hB l (exponentialModule B hB (-l) x))
      (exponentialModule C hC l (exponentialModule C hC (-l) y)))) = I x y
  rw [completionExp_cancel, moduleExp_cancel hB l x, moduleExp_cancel hC l y]

/-- A chosen logarithm gives a genuine bijection, with explicit inverse on the full completion. -/
def completedBranchEquiv (l : ℂ) :
    {F : Blocks B C D // HasWeightRecurrence F} ≃ (M →ₗ[ℂ] N →ₗ[ℂ] Completion D) where
  toFun F := evaluateCompleted hB hC F.val l
  invFun I := ⟨recoverCompletedBranch hB hC l I, recoverCompletedBranch_recurrence hB hC l I⟩
  left_inv F := (evaluateCompleted_injective hB hC l)
    (evaluateCompleted_recoverCompletedBranch hB hC l (evaluateCompleted hB hC F.val l))
  right_inv := evaluateCompleted_recoverCompletedBranch hB hC l

end TauCeti.VertexOperator.WeightCompletion

/- The completed P(z) Jacobi equations on the actual product-valued bilinear maps. -/

public section

noncomputable section

open scoped BigOperators DirectSum VertexOperator

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

/-- The projected coefficient of the three actual delta products, in a single summand. -/
def completedPointJacobiTerm (I : M →ₗ[ℂ] N →ₗ[ℂ] Completion D) (n m : ℤ)
    (z c : ℂ) (u : V) (i : ℕ) (x : M) (y : N) : P :=
  let p : ℤ := m + n - i
  (((-1 : ℂ) ^ i * Ring.choose n i) * z ^ (i : ℤ)) •
    (∑ d ∈ stateSupport A u, ((D.field (stateComponents A u d : V))[[p]])
      (I x y (c - ((d - p - 1 : ℤ) : ℂ)) : P)) -
  (((-1 : ℂ) ^ i * Ring.choose ((i : ℤ) - m - 1 : ℤ) i) * z ^ (m - (i : ℤ))) •
    (I (((B.field u)[[n + (i : ℤ)]]) x) y c : P) -
  (((-1 : ℂ) ^ (n + (i : ℤ)) * Ring.choose n i) * z ^ (n - (i : ℤ))) •
    (I x (((C.field u)[[m + (i : ℤ)]]) y) c : P)

/-- Full completed P(z) Jacobi requires actual finite support and zero sum at every projection. -/
def CompletedPointJacobi (z : ℂ) (I : M →ₗ[ℂ] N →ₗ[ℂ] Completion D) : Prop :=
  ∀ n m u c x y,
    (Function.support (fun i ↦ completedPointJacobiTerm (B := B) (C := C) I n m z c u i x y)).Finite ∧
    (∑ᶠ i, completedPointJacobiTerm (B := B) (C := C) I n m z c u i x y) = 0

variable [DecidableEq ℂ] [∀ c, FiniteDimensional ℂ (Weight D c)]
  [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
  (hD : WeightCosetsLowerTruncated D)

include hD in
/-- Chosen-branch evaluation satisfies the completed delta-product laws exactly when the
underlying recurrent family satisfies all logarithmic Jacobi coefficients. -/
theorem completedPointJacobi_evaluate_iff (F : Blocks B C D) (hF : HasWeightRecurrence F)
    {l z : ℂ} (hz : Complex.exp l = z) :
    CompletedPointJacobi (B := B) (C := C) z (evaluateCompleted hB hC F l) ↔
      P1LogBlockLaws hB hC F := by
  rw [← completedJacobi_iff_p1LogBlockLaws hB hC hD F hF hz]
  let htr : ∀ a b (x : Weight B a) (y : Weight C b) (g : ℂ),
      ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k, F a b (g - (i : ℂ)) k x y = 0 := fun a b x y g ↦ by
    let J := tensorDualOfBlocks hB hC F
    have he : pairedLogBlocks J = F := pairedLogBlocks_tensorDualOfBlocks hB hC F hF
    simpa only [he] using pairedLogBlocks_pointwise_truncated J
      (pairedGradingRestricted_of_weightCosets hD J) a b x y g
  have hsum (n m : ℤ) (u : V) (c : ℂ) (x : M) (y : N) :
      let t i := completedPointJacobiTerm (B := B) (C := C)
        (evaluateCompleted hB hC F l) n m z c u i x y
      (Function.support t).Finite ∧ (∑ᶠ i, t i) =
        (stateJacobiCoeff hB hC F n m l z c hF hz htr u x y : P) := by
    obtain ⟨K, hK, he⟩ := stateJacobiCoeff_eq_finsum hB hC F n m l z c hF hz htr u x y
    have ht (i : ℕ) : completedPointJacobiTerm (B := B) (C := C)
        (evaluateCompleted hB hC F l) n m z c u i x y =
          (stateJacobiTerm hB hC F n m l z c u i x y : P) :=
      (coe_stateJacobiTerm_apply hB hC F n m l z c u i x y).symm
    have hs := TauCeti.hasFiniteSupport_of_forall_eq_zero K hK
    constructor
    · exact TauCeti.hasFiniteSupport_of_forall_eq_zero K fun i hi ↦ by
        rw [ht, hK i hi, Submodule.coe_zero]
    · rw [finsum_congr ht]
      exact (map_finsum (Weight D c).subtype hs).symm.trans
        (congrArg (fun q : Weight D c ↦ (q : P)) he)
  constructor
  · intro h n m u c
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    rw [LinearMap.zero_apply, LinearMap.zero_apply, Submodule.coe_zero,
      ← (hsum n m u c x y).2]
    exact (h n m u c x y).2
  · intro h n m u c x y
    refine ⟨(hsum n m u c x y).1, ?_⟩
    rw [(hsum n m u c x y).2, h n m u c, LinearMap.zero_apply, LinearMap.zero_apply,
      Submodule.coe_zero]

/-- The chosen branch identifies full logarithmic blocks with the actual completed P(z) maps. -/
def completedPointEquiv {l z : ℂ} (hz : Complex.exp l = z) :
    {F : Blocks B C D // P1LogBlockLaws hB hC F} ≃
      {I : M →ₗ[ℂ] N →ₗ[ℂ] Completion D // CompletedPointJacobi (B := B) (C := C) z I} where
  toFun F := ⟨evaluateCompleted hB hC F.val l,
    (completedPointJacobi_evaluate_iff hB hC hD F.val F.property.recurrence hz).mpr F.property⟩
  invFun I := ⟨recoverCompletedBranch hB hC l I.val,
    (completedPointJacobi_evaluate_iff hB hC hD _ (recoverCompletedBranch_recurrence hB hC l I.val)
      hz).mp (by rw [evaluateCompleted_recoverCompletedBranch]; exact I.property)⟩
  left_inv F := by
    apply Subtype.ext
    let T := evaluateCompleted hB hC F.val l
    have he : (⟨recoverCompletedBranch hB hC l T, recoverCompletedBranch_recurrence hB hC l T⟩ :
        {G : Blocks B C D // HasWeightRecurrence G}) = ⟨F.val, F.property.recurrence⟩ :=
      (evaluateCompleted_injective hB hC l) (evaluateCompleted_recoverCompletedBranch hB hC l T)
    exact congrArg (fun G : {G : Blocks B C D // HasWeightRecurrence G} ↦ G.val) he
  right_inv I := Subtype.ext (evaluateCompleted_recoverCompletedBranch hB hC l I.val)

include hB hC hD in
/-- Every completed P(z) map has the genuine conformal brackets on the original inputs. -/
theorem completedPoint_conformalBracket {l z : ℂ} (hz : Complex.exp l = z)
    (I : M →ₗ[ℂ] N →ₗ[ℂ] Completion D) (hI : CompletedPointJacobi (B := B) (C := C) z I)
    (c : ℂ) (p : ℕ) (x : M) (y : N) :
    D.L ((p : ℤ) - 1) (I x y (c + ((p : ℤ) - 1 : ℤ)) : P) =
      (I x (C.L ((p : ℤ) - 1) y) c : P) +
      ∑ t ∈ Finset.range (p + 1),
        ((p.choose t : ℂ) * z ^ t) • (I (B.L ((p : ℤ) - 1 - t) x) y c : P) := by
  let F := recoverCompletedBranch hB hC l I
  have he : evaluateCompleted hB hC F l = I := evaluateCompleted_recoverCompletedBranch hB hC l I
  have hF := (completedPointJacobi_evaluate_iff hB hC hD F
    (recoverCompletedBranch_recurrence hB hC l I) hz).mp (he.symm ▸ hI)
  simpa only [he] using hF.conformalBracket hB hC hD hz c p x y

end TauCeti.VertexOperator.WeightCompletion

/- All logarithmic coefficients transport along the three native module morphisms. -/

public section

noncomputable section

open scoped DirectSum
open TauCeti.FormalVertexAxioms.WeakModule

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P M₁ N₁ Q : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup N₁] [Module ℂ N₁] [AddCommGroup Q] [Module ℂ Q]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}
  {B₁ : A.WeakModule M₁} {C₁ : A.WeakModule N₁} {E : A.WeakModule Q}

private theorem weightMap_nilpotentPart (f : D.Hom E) (c : ℂ) (x : Weight D c) :
    weightMap f c (nilpotentPart D c x) = nilpotentPart E c (weightMap f c x) := by
  apply Subtype.ext
  simp only [weightMap_coe, coe_nilpotentPart_apply, map_sub, map_smul, Hom.map_L_apply]

variable [DecidableEq ℂ]
  [∀ c, FiniteDimensional ℂ (Weight D c)] [∀ c, FiniteDimensional ℂ (Weight E c)]
  [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  [∀ a, FiniteDimensional ℂ (Weight B₁ a)] [∀ b, FiniteDimensional ℂ (Weight C₁ b)]
  (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
  (hB₁ : DirectSum.IsInternal (Weight B₁)) (hC₁ : DirectSum.IsInternal (Weight C₁))

include hB hC hB₁ hC₁ in
/-- Naturality on all coefficients, with the two input morphisms and the original output morphism. -/
theorem pairedLogBlocks_transport (l : B₁.Hom B) (r : C₁.Hom C) (f : D.Hom E)
    (J : PairedMap (M := M) (N := N) D) (a b c : ℂ) (k : ℕ)
    (x : Weight B₁ a) (y : Weight C₁ b) :
    pairedLogBlocks (pairedMapTransport l r f J) a b c k x y =
      weightMap f c (pairedLogBlocks J a b c k (weightMap l a x) (weightMap r b y)) := by
  let F := pairedLogBlocks (B := B) (C := C) J
  let G := pairedLogBlocks (B := B₁) (C := C₁) (pairedMapTransport l r f J)
  change G a b c k x y = weightMap f c (F a b c k (weightMap l a x) (weightMap r b y))
  induction k generalizing x y with
  | zero =>
    have he := congrFun (evaluateCompleted_pairedMapTransport l r f hB hC hB₁ hC₁ J
      (x : M₁) (y : N₁)) c
    rw [completionMap_apply, ← weightMap_coe l a x, ← weightMap_coe r b y,
      evaluateCompleted_weight, evaluateCompleted_weight, evaluateWeightBlock_zero,
      evaluateWeightBlock_zero] at he
    exact he
  | succ k ih =>
    let q : ℂ := (k : ℂ) + 1
    have hq : q ≠ 0 := by dsimp [q]; exact_mod_cast Nat.succ_ne_zero k
    let X := weightMap l a x
    let Y := weightMap r b y
    have hG := congrArg
      (fun T : Weight B₁ a →ₗ[ℂ] Weight C₁ b →ₗ[ℂ] Weight E c ↦ T x y)
      (pairedLogBlocks_recurrence (pairedMapTransport l r f J) a b c k)
    have hF := congrArg
      (fun T : Weight B a →ₗ[ℂ] Weight C b →ₗ[ℂ] Weight D c ↦ weightMap f c (T X Y))
      (pairedLogBlocks_recurrence J a b c k)
    change q • G a b c (k + 1) x y = weightDefect a b c (G a b c k) x y at hG
    change weightMap f c (q • F a b c (k + 1) X Y) =
      weightMap f c (weightDefect a b c (F a b c k) X Y) at hF
    rw [map_smul] at hF
    have he : q • G a b c (k + 1) x y =
        q • weightMap f c (F a b c (k + 1) X Y) := by
      rw [hG, hF]
      simp only [weightDefect, bilinearDefect_apply, ih, map_sub, weightMap_nilpotentPart, X, Y]
    have hn := congrArg (q⁻¹ • ·) he
    simpa only [inv_smul_smul₀ hq] using hn

/-- The same three native maps commute with evaluation at every chosen branch. -/
theorem evaluateCompleted_pairedTransport (l : B₁.Hom B) (r : C₁.Hom C) (f : D.Hom E)
    (J : PairedMap (M := M) (N := N) D) (l₀ : ℂ) (x : M₁) (y : N₁) :
    evaluateCompleted hB₁ hC₁ (pairedLogBlocks (pairedMapTransport l r f J)) l₀ x y =
      completionMap f (evaluateCompleted hB hC (pairedLogBlocks J) l₀ (l x) (r y)) :=
  evaluateCompleted_natural hB hC hB₁ hC₁ _ _ l r f
    (pairedLogBlocks_transport hB hC hB₁ hC₁ l r f J) l₀ x y

end TauCeti.VertexOperator.WeightCompletion
