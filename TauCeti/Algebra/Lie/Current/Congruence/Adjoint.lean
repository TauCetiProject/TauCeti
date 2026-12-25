/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Exponential.Basic
public import TauCeti.Algebra.Lie.Current.AdjointLift.Positive
public import TauCeti.Algebra.Lie.Current.Congruence.Tangent
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Exponential.BCH
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Exponential.Gauge
import TauCeti.Algebra.Lie.AdjointAction.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Exponential series for the adjoint action of the congruence subgroups

Let `G` be the affine group over a commutative `ℚ`-algebra `R` with commutative coordinate Hopf
algebra `H`, whose cotangent space at the identity is finite projective, and let `𝔤` be its Lie
algebra. For `N ≥ 1` the exponential identifies the tangent vectors `t ^ N 𝔤⟦t⟧` with the congruence
subgroup `K_N(R)` of `G(R⟦t⟧)`. This file expresses the action of the loop `exp d` on the formal
currents, and on their residue central extension, through the current `u` of `d`, in the order
topology:

* `Ad (exp d) w = ∑ₙ (n!)⁻¹ (ad u)ⁿ w` for every current `w`;
* the logarithmic derivative of `exp d` is `∑ₙ ((n + 1)!)⁻¹ (ad u)ⁿ u'`;
* on the central extension by the residue cocycle of an invariant symmetric form `Φ`, the lift of
  `exp d` is `∑ₙ (n!)⁻¹ (ad (u, 0))ⁿ`. The residue of the logarithmic derivative in the lift is the
  central coordinate of this series.

The lift is defined for the loops whose adjoint action preserves `Φ`. The first series shows that
the loops in `K_N(R)` do so for every form which is invariant under the bracket.

## Main results

* `TauCeti.CurrentAlgebra.hasSum_loopAdjoint_congruenceLoopExpEquiv`: the series for the adjoint
  action.
* `TauCeti.CurrentAlgebra.hasSum_loopLogDeriv_congruenceLoopExpEquiv`: the series for the
  logarithmic derivative.
* `TauCeti.CurrentAlgebra.congruenceSubgroup_le_positiveLoopFormStabilizer`: the congruence
  subgroups preserve invariant forms.
* `TauCeti.CurrentAlgebra.hasSum_loopLift_congruenceLoopExpEquiv`: the series for the lift to the
  central extension.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.1 and §1.3.4–1.3.6.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct Nat Topology
open PowerSeries Finset Filter WithConv TauCeti.Bialgebra TauCeti.HopfAlgebra LieAlgebra
open LieAlgebra.ofTwoCocycle (centralElement)

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (CotangentSpace R H)] [Module.Projective R (CotangentSpace R H)]

local notation "𝔤" => Module.Dual R (CotangentSpace R H)
local notation "C" => currentAlgebra R 𝔤
local notation "𝔩[" N "]" => congruenceTangent R H (Ideal.span {(X : R⟦X⟧) ^ N})
local notation "K[" N "]" => congruenceSubgroup R H (Ideal.span {(X : R⟦X⟧) ^ N})
local notation "loop" => AlgHom.mapValue (R := R) (H := H) (HahnSeries.ofPowerSeriesAlg ℤ R)

/-- The adjoint action of a positive loop `g` on the current of a tangent vector `d` over `R⟦t⟧` is
the current of `Ad g d`. -/
theorem loopAdjoint_mapValue_tangentToCurrent (g : WithConv (H →ₐ[R] R⟦X⟧))
    (d : Derivation R H (CounitAlgebra R H R⟦X⟧)) :
    loopAdjoint R H (loop g) (tangentToCurrent R H d) =
      tangentToCurrent R H
        (Derivation.adDerivation R⟦X⟧ ((CounitAlgebra.pointsMulEquiv R H R⟦X⟧).symm g) d) := by
  apply (Derivation.tangentScalarExtensionEquiv (R := R) (A := H) (B := R⸨X⸩)).injective
  rw [tangentScalarExtensionEquiv_loopAdjoint, tangentScalarExtensionEquiv_tangentToCurrent,
    tangentScalarExtensionEquiv_tangentToCurrent, Derivation.mapValue_adDerivation,
    CounitAlgebra.mapValue_pointsMulEquiv_symm_apply]

/-- The logarithmic derivative of a positive loop is the current of its logarithmic derivative as a
point over `R⟦t⟧`. -/
theorem loopLogDeriv_mapValue (g : WithConv (H →ₐ[R] R⟦X⟧)) :
    loopLogDeriv R H (loop g) = tangentToCurrent R H (d⁄dX.pointRightLogDeriv g) := by
  apply (Derivation.tangentScalarExtensionEquiv (R := R) (A := H) (B := R⸨X⸩)).injective
  rw [tangentScalarExtensionEquiv_loopLogDeriv, tangentScalarExtensionEquiv_tangentToCurrent,
    Derivation.mapValue_pointRightLogDeriv _ _ _
      (relativeLaurentSeriesDerivation_ofPowerSeriesAlg R R)]

/-- The derivative `d/dt` of the current of a tangent vector `d` over `R⟦t⟧` is the current of the
coefficientwise derivative of `d`. -/
theorem vectorFieldDerivation_one_tangentToCurrent
    (d : Derivation R H (CounitAlgebra R H R⟦X⟧)) :
    vectorFieldDerivation R 𝔤 1 (tangentToCurrent R H d) =
      tangentToCurrent R H (d⁄dX.tangentDeriv d) := by
  apply (Derivation.tangentScalarExtensionEquiv (R := R) (A := H) (B := R⸨X⸩)).injective
  rw [tangentScalarExtensionEquiv_vectorFieldDerivation_one,
    tangentScalarExtensionEquiv_tangentToCurrent, tangentScalarExtensionEquiv_tangentToCurrent,
    Derivation.mapValue_tangentDeriv _ _ _ (relativeLaurentSeriesDerivation_ofPowerSeriesAlg R R)]

variable [Algebra ℚ R] {N : ℕ}

omit [Algebra ℚ R] in
/-- A series of tangent vectors over `R⟦t⟧` which converges `t`-adically gives a convergent series
of currents. -/
private theorem hasSum_tangentToCurrent {f : ℕ → Derivation R H (CounitAlgebra R H R⟦X⟧)}
    {d : Derivation R H (CounitAlgebra R H R⟦X⟧)}
    (h : ∀ M : ℕ, ∃ K, ∀ n ≥ K, f n ∈ 𝔩[M] ∧ d - ∑ i ∈ range n, f i ∈ 𝔩[M]) :
    HasSum (fun n ↦ tangentToCurrent R H (f n)) (tangentToCurrent R H d) := by
  refine hasSum_of_forall_exists_mem_orderSubmodule fun P ↦ (h P.toNat).imp fun K hK n hn ↦ ?_
  have hP := orderSubmodule_antitone R 𝔤 (Int.self_le_toNat P)
  rw [← map_sum, ← map_sub]
  exact ⟨hP (tangentToCurrent_mem_orderSubmodule_iff.2 (hK n hn).1),
    hP (tangentToCurrent_mem_orderSubmodule_iff.2 (hK n hn).2)⟩

/-- **The adjoint action of an exponential.** For a tangent vector `d` divisible by `t ^ N`, `N ≥
1`, with current `u`, the loop `exp d` acts on every current `w` by the convergent series `∑ₙ (n!)⁻¹
(ad u)ⁿ w`. -/
theorem hasSum_loopAdjoint_congruenceLoopExpEquiv (hN : N ≠ 0) (d : 𝔩[N]) (w : C) :
    HasSum (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ •
        (LieAlgebra.ad R C (tangentToCurrent R H d) ^ n) w)
      (loopAdjoint R H (loop (congruenceLoopExpEquiv R H R hN d : WithConv (H →ₐ[R] R⟦X⟧))) w) := by
  -- Multiplication by a power of `t` reduces the claim to currents of nonnegative order.
  obtain ⟨P, hw⟩ := exists_mem_orderSubmodule R 𝔤 w
  have hw' : HahnSeries.single (-P) (1 : R) • w ∈ orderSubmodule R 𝔤 0 := by
    simpa using smul_mem_orderSubmodule R 𝔤 (M := -P) HahnSeries.orderTop_single_le hw
  rw [← range_tangentToCurrent] at hw'
  obtain ⟨e, he⟩ := hw'
  have hwe : w = HahnSeries.single P (1 : R) • tangentToCurrent R H e := by
    rw [← LieHom.coe_toLinearMap, he, smul_smul, HahnSeries.single_mul_single]
    simp
  have key : HasSum (fun n ↦ tangentToCurrent R H (algebraMap ℚ R (n ! : ℚ)⁻¹ •
      (LieAlgebra.ad R _ (d : Derivation R H (CounitAlgebra R H R⟦X⟧)) ^ n) e))
      (loopAdjoint R H (loop (congruenceLoopExpEquiv R H R hN d : WithConv (H →ₐ[R] R⟦X⟧)))
        (tangentToCurrent R H e)) := by
    rw [loopAdjoint_mapValue_tangentToCurrent]
    refine hasSum_tangentToCurrent fun M ↦ ⟨M, fun n hn ↦ ?_⟩
    have hM := hn.trans (Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hN))
    exact ⟨Submodule.smul_of_tower_mem (𝔩[M]).toSubmodule _
      (ad_pow_apply_mem_congruenceTangent_span_X_pow hM d _),
        adDerivation_congruenceLoopExpEquiv_sub_mem hN d e hM⟩
  rw [hwe, loopAdjoint_smul]
  convert HasSum.const_smul (HahnSeries.single P (1 : R)) key using 2 with n
  rw [LieAlgebra.ad_pow_apply_smul, map_smul (tangentToCurrent R H), LieHom.map_ad_pow, smul_comm]

/-- **The logarithmic derivative of an exponential.** For a tangent vector `d` divisible by `t ^ N`,
`N ≥ 1`, with current `u`, the logarithmic derivative of the loop `exp d` is the convergent series
`∑ₙ ((n + 1)!)⁻¹ (ad u)ⁿ u'`. -/
theorem hasSum_loopLogDeriv_congruenceLoopExpEquiv (hN : N ≠ 0) (d : 𝔩[N]) :
    HasSum (fun n ↦ algebraMap ℚ R ((n + 1)! : ℚ)⁻¹ •
        (LieAlgebra.ad R C (tangentToCurrent R H d) ^ n)
          (vectorFieldDerivation R 𝔤 1 (tangentToCurrent R H d)))
      (loopLogDeriv R H
        (loop (congruenceLoopExpEquiv R H R hN d : WithConv (H →ₐ[R] R⟦X⟧)))) := by
  rw [loopLogDeriv_mapValue, vectorFieldDerivation_one_tangentToCurrent]
  simp only [← LieHom.map_ad_pow, ← map_smul (tangentToCurrent R H)]
  refine hasSum_tangentToCurrent fun M ↦ ⟨M, fun n hn ↦ ?_⟩
  have hM := hn.trans (Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hN))
  exact ⟨Submodule.smul_of_tower_mem (𝔩[M]).toSubmodule _
    (ad_pow_apply_mem_congruenceTangent_span_X_pow hM d _),
      pointRightLogDeriv_congruenceLoopExpEquiv_sub_mem _ hN d hM⟩

-- The local notation `𝔤` does not elaborate in a `variable` binder, so the type is spelled out.
variable {Φ : LinearMap.BilinForm R (Module.Dual R (CotangentSpace R H))}

/-- The loop `exp d` preserves the residue product pairing of an invariant form: moving it to the
other variable inverts it. -/
theorem residueProductPairing_loopAdjoint_congruenceLoopExpEquiv
    (hΦ : Φ.lieInvariant (Module.Dual R (CotangentSpace R H))) [NeZero N] (d : 𝔩[N]) (u v : C) :
    residueProductPairing R 𝔤 Φ (loopAdjoint R H
        (loop (congruenceLoopExpEquiv R H R (NeZero.ne N) d : WithConv (H →ₐ[R] R⟦X⟧))) u) v =
      residueProductPairing R 𝔤 Φ u (loopAdjoint R H
        (loop (congruenceLoopExpEquiv R H R (NeZero.ne N) d : WithConv (H →ₐ[R] R⟦X⟧)))⁻¹ v) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hinv := hasSum_loopAdjoint_congruenceLoopExpEquiv (NeZero.ne N) (-d) v
  rw [congruenceLoopExpEquiv_neg, Subgroup.coe_inv, map_inv] at hinv
  refine ((hasSum_loopAdjoint_congruenceLoopExpEquiv (NeZero.ne N) d u).map
    (LinearMap.flip (residueProductPairing R 𝔤 Φ) v)
    (isLocallyConstant_residueProductPairing_left R 𝔤 Φ v).continuous).unique ?_
  convert hinv.map (residueProductPairing R 𝔤 Φ u)
    (isLocallyConstant_residueProductPairing R 𝔤 Φ u).continuous using 1
  funext n
  have h := LinearMap.BilinForm.apply_toEnd_pow_apply_of_lieInvariant
    (lieInvariant_residueProductPairing R 𝔤 hΦ) (tangentToCurrent R H d) n u v
  rw [← LieAlgebra.ad] at h
  rw [Function.comp_apply, Function.comp_apply, LinearMap.flip_apply, map_smul,
    LinearMap.smul_apply, h, map_smul, LieSubmodule.coe_neg, map_neg, map_neg]
  rcases n.even_or_odd with hn | hn <;> simp [hn.neg_pow]

/-- **The congruence subgroups preserve invariant forms.** Over a `ℚ`-algebra, every loop in
`K_N(R)`, `N ≥ 1`, preserves every form on the Lie algebra which is invariant under the bracket. No
hypothesis of connectedness is needed. -/
theorem congruenceSubgroup_le_positiveLoopFormStabilizer
    (hΦ : Φ.lieInvariant (Module.Dual R (CotangentSpace R H))) (hN : N ≠ 0) :
    K[N] ≤ positiveLoopFormStabilizer R H Φ := by
  intro g hg
  have : NeZero N := ⟨hN⟩
  obtain ⟨d, hd⟩ := (congruenceLoopExpEquiv R H R hN).surjective ⟨g, hg⟩
  obtain rfl : (congruenceLoopExpEquiv R H R hN d : WithConv (H →ₐ[R] R⟦X⟧)) = g :=
    congrArg Subtype.val hd
  set g := loop (congruenceLoopExpEquiv R H R hN d : WithConv (H →ₐ[R] R⟦X⟧))
  refine mem_positiveLoopFormStabilizer_iff.2 (mem_loopFormStabilizer_iff.2 fun u v ↦ ?_)
  ext n
  have hcoeff (x y : C) : (LinearMap.BilinForm.baseChange R⸨X⸩ Φ x y).coeff n =
      residueProductPairing R 𝔤 Φ (HahnSeries.single (-1 - n) (1 : R) • x) y := by
    rw [residueProductPairing_apply_eq_coeff_baseChange, map_smul, LinearMap.smul_apply,
      smul_eq_mul, HahnSeries.coeff_single_mul]
    simp
  rw [hcoeff, hcoeff, ← loopAdjoint_smul,
    residueProductPairing_loopAdjoint_congruenceLoopExpEquiv hΦ, loopAdjoint_inv_apply_loopAdjoint]

variable (hΦ : Φ.lieInvariant (Module.Dual R (CotangentSpace R H))) (hΦs : Φ.IsSymm)

local notation "c" => twoCocycleOfBilinear R 𝔤 Φ hΦ hΦs
local notation "Z" => TrivialLieModule R C R

omit [Module.Finite R (CotangentSpace R H)] [Module.Projective R (CotangentSpace R H)]
  [Algebra ℚ R] in
/-- The iterated brackets by `(u, 0)` in the central extension. -/
private theorem ad_pow_succ_ofProd (u w : C) (z : Z) (n : ℕ) :
    (LieAlgebra.ad R (ofTwoCocycle c) (ofProd c (u, 0)) ^ (n + 1)) (ofProd c (w, z)) =
      ofProd c ((LieAlgebra.ad R C u ^ (n + 1)) w, (TrivialLieModule.equiv R C R).symm
        (residuePairing R 𝔤 Φ u ((LieAlgebra.ad R C u ^ n) w))) := by
  have hone (w : C) (z : Z) : ⁅ofProd c (u, 0), ofProd c (w, z)⁆ =
      ofProd c (⁅u, w⁆, (TrivialLieModule.equiv R C R).symm (residuePairing R 𝔤 Φ u w)) := by
    rw [bracket_ofTwoCocycle]
    simp [twoCocycleOfBilinear_coe, trivial_lie_zero]
  induction n with
  | zero => simp [hone]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LieAlgebra.ad_apply, hone, pow_succ' _ (n + 1),
      mul_apply_eq_comp, LieAlgebra.ad_apply]

include hΦ hΦs in
/-- The central coordinate of the action of `exp d` on the central extension, as a series. -/
private theorem hasSum_residuePairing_ad_pow [TopologicalSpace R] [NeZero N] (d : 𝔩[N]) (w : C) :
    HasSum (fun n ↦ algebraMap ℚ R ((n + 1)! : ℚ)⁻¹ * residuePairing R 𝔤 Φ (tangentToCurrent R H d)
        ((LieAlgebra.ad R C (tangentToCurrent R H d) ^ n) w))
      (-residueProductPairing R 𝔤 Φ
        (loopLogDeriv R H
          (loop (congruenceLoopExpEquiv R H R (NeZero.ne N) d : WithConv (H →ₐ[R] R⟦X⟧))))
        (loopAdjoint R H
          (loop (congruenceLoopExpEquiv R H R (NeZero.ne N) d : WithConv (H →ₐ[R] R⟦X⟧))) w)) := by
  have hg := mem_positiveLoopFormStabilizer_iff.1 <|
    congruenceSubgroup_le_positiveLoopFormStabilizer hΦ (NeZero.ne N)
      (congruenceLoopExpEquiv R H R (NeZero.ne N) d).property
  have h := hasSum_loopLogDeriv_congruenceLoopExpEquiv (NeZero.ne N) (-d)
  rw [congruenceLoopExpEquiv_neg, Subgroup.coe_inv, map_inv] at h
  rw [residueProductPairing_loopLogDeriv_loopAdjoint hg, map_neg, LinearMap.neg_apply, neg_neg,
    ← LinearMap.flip_apply]
  convert h.map (LinearMap.flip (residueProductPairing R 𝔤 Φ) w)
    (isLocallyConstant_residueProductPairing_left R 𝔤 Φ w).continuous using 1
  funext n
  have h := LinearMap.BilinForm.apply_toEnd_pow_apply_of_lieInvariant
    (lieInvariant_residueProductPairing R 𝔤 hΦ) (tangentToCurrent R H d) n
      (vectorFieldDerivation R 𝔤 1 (tangentToCurrent R H d)) w
  rw [← LieAlgebra.ad] at h
  rw [residuePairing_eq_neg_swap R 𝔤 hΦs, residuePairing_eq_residueProductPairing,
    (isSymm_residueProductPairing R 𝔤 hΦs).eq]
  simp only [Function.comp_apply, LinearMap.flip_apply, LieSubmodule.coe_neg, map_smul,
    map_neg]
  rcases n.even_or_odd with hn | hn <;> simp [hn.neg_pow, h]

/-- **The action of an exponential on the central extension.** For a tangent vector `d` divisible by
`t ^ N`, `N ≥ 1`, with current `u`, the lift of the loop `exp d` to the residue central extension is
the convergent series `x ↦ ∑ₙ (n!)⁻¹ (ad (u, 0))ⁿ x`. The central coordinate of the series accounts
for the residue of the logarithmic derivative in the lift. -/
theorem hasSum_loopLift_congruenceLoopExpEquiv [NeZero N] (d : 𝔩[N])
    (x : ofTwoCocycle c) :
    HasSum (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ •
        (LieAlgebra.ad R (ofTwoCocycle c) (ofProd c (tangentToCurrent R H d, 0)) ^ n) x)
      (loopLift hΦ hΦs (positiveLoopHom R H Φ (Subgroup.inclusion
        (congruenceSubgroup_le_positiveLoopFormStabilizer hΦ (NeZero.ne N))
          (congruenceLoopExpEquiv R H R (NeZero.ne N) d))) x) := by
  obtain ⟨⟨w, z⟩, rfl⟩ := (ofProd c).surjective x
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  let : TopologicalSpace Z := ⊥
  have : DiscreteTopology Z := ⟨rfl⟩
  have h1 := hasSum_loopAdjoint_congruenceLoopExpEquiv (NeZero.ne N) d w
  have h2 := ((hasSum_residuePairing_ad_pow hΦ hΦs d w).map (TrivialLieModule.equiv R C R).symm
    continuous_of_discreteTopology)
  rw [loopLift_ofProd, coe_positiveLoopHom, Subgroup.coe_inclusion, ← hasSum_nat_add_iff' 1]
  have h1' := (hasSum_nat_add_iff' 1).mpr h1
  have h := (h1'.prodMk h2).map (ofTwoCocycle.ofProdContinuousLinearEquiv c)
    (ofTwoCocycle.ofProdContinuousLinearEquiv c).continuous
  convert h using 1
  · funext n
    rw [ad_pow_succ_ofProd, ← of_smul, Prod.smul_mk,
      ← (TrivialLieModule.equiv R C R).symm.map_smul, smul_eq_mul, Function.comp_apply,
      Function.comp_apply, ofTwoCocycle.coe_ofProdContinuousLinearEquiv]
  · simp only [range_one, sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one, map_one,
      one_smul, pow_zero, one_apply_eq_self, ← coe_ofProdLinearEquiv,
      ofTwoCocycle.coe_ofProdContinuousLinearEquiv, ← map_sub, Prod.mk_sub_mk, add_sub_cancel_left]

end TauCeti.CurrentAlgebra
