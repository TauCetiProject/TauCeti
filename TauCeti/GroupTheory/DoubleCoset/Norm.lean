/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Nat.Cast.Order.Field
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Norm bounds for weighted class sums

A uniform bound on the values of a function bounds its stabiliser-weighted class sum by the
mass of the class set times that bound. Since each stabiliser has reciprocal order at most one,
the number of double cosets gives a coarser bound. Infinite stabilisers contribute zero, so no
finiteness assumption on stabilisers is needed. Only the class set must be finite.

These estimates apply in particular to algebraic modular forms and to their values after a
field embedding: use `TauCeti.map_doubleCosetClassSum` to move an additive map through the sum
before estimating the norm. Bounds at the chosen representatives suffice; invariance of the
function is not required for the estimates themselves.

The cardinality bound is the archimedean class-sum estimate of [ShortProof],
`New.sqrt_weylNormSq_classSum_le` in `src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic PBC).
The proof here uses the triangle inequality directly and also gives the sharper mass bound.

For an ultrametric norm the class sum is integral up to the orders of the stabilisers
(`RingHom.norm_map_natCast_mul_mul_doubleCosetClassSum_le_one`): if `A` is a common multiple of
the orders of all stabilisers and `‖ι (c f(g))‖ ≤ 1` for every `g`, then
`‖ι (A c S_{Γ,K}(f))‖ ≤ 1`. It is adapted from the integrality of class sums in
`New.Data.norm_mul_modKernelStdSpace_one_le_one`, in
`src/New/OneLift/ComparisonOperator/FirstFactors.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).

For a rational Gram matrix `Q` positive semidefinite over an `RCLike` field `𝕜` and a ring
endomorphism `σ : 𝕜 →+* 𝕜`, Cauchy–Schwarz bounds the norm of `σ` applied to the weighted class
sum of Gram pairings `star (u g) ⬝ᵥ (Q *ᵥ v g)` by the product of the square roots of the
class sums of the `σ`- and `(conj ∘ σ ∘ conj)`-conjugated Gram self-pairings
(`TauCeti.norm_map_doubleCosetClassSum_star_dotProduct_mulVec_le`).
-/

public section

open Matrix MulAction
open scoped ComplexOrder

namespace TauCeti

variable {G W : Type*} [Group G] [SeminormedAddCommGroup W] [NormedSpace ℚ W]
  {Γ K : Subgroup G} [Finite (DoubleCoset.Quotient (Γ : Set G) K)]

/-- A uniform bound at representatives bounds the weighted class sum by the mass of the
class set times that bound. Infinite stabilisers are allowed and have weight zero. -/
theorem norm_doubleCosetClassSum_le_mass_mul {f : G → W} {B : ℝ}
    (hf : ∀ q : DoubleCoset.Quotient (Γ : Set G) K, ‖f q.out‖ ≤ B) :
    ‖doubleCosetClassSum Γ K f‖ ≤ (orbitMass K (G ⧸ Γ) : ℝ) * B := by
  classical
  let := Fintype.ofFinite (DoubleCoset.Quotient (Γ : Set G) K)
  rw [orbitMass_eq_finsum_doubleCoset (fun q ↦ q.out) DoubleCoset.out_eq',
    doubleCosetClassSum_def, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine (norm_sum_smul_le_sum_norm_mul fun q _ ↦ hf q).trans_eq ?_
  simp only [norm_inv, ← Rat.norm_cast_real, Rat.cast_natCast, Real.norm_natCast, Rat.cast_sum,
    Rat.cast_inv]

/-- A uniform bound at representatives bounds the weighted class sum by the number of double
cosets times that bound. No finiteness assumption on the stabilisers is needed. -/
theorem norm_doubleCosetClassSum_le_natCard_mul {f : G → W} {B : ℝ}
    (hf : ∀ q : DoubleCoset.Quotient (Γ : Set G) K, ‖f q.out‖ ≤ B) :
    ‖doubleCosetClassSum Γ K f‖ ≤
      Nat.card (DoubleCoset.Quotient (Γ : Set G) K) * B := by
  classical
  let := Fintype.ofFinite (DoubleCoset.Quotient (Γ : Set G) K)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf (DoubleCoset.mk Γ K 1))
  refine (norm_doubleCosetClassSum_le_mass_mul hf).trans ?_
  apply mul_le_mul_of_nonneg_right _ hB
  rw [orbitMass_eq_finsum_doubleCoset (fun q ↦ q.out) DoubleCoset.out_eq',
    finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  calc
    ∑ q : DoubleCoset.Quotient (Γ : Set G) K,
        (Nat.card (mackeySubgroup q.out K Γ) : ℝ)⁻¹ ≤ ∑ _q :
          DoubleCoset.Quotient (Γ : Set G) K, (1 : ℝ) := by
      exact Finset.sum_le_sum fun q _ ↦ Nat.cast_inv_le_one _
    _ = _ := by simp

omit [Finite (DoubleCoset.Quotient (Γ : Set G) K)] in
/-- **Integrality of class sums for an ultrametric norm.** Let `ι : R →+* F` be a ring map from a
`ℚ`-algebra to an ultrametric seminormed ring, `A` a common multiple of the orders of the
stabilisers `Γ ∩ g K g⁻¹`, and `c` a scalar with `‖ι (c f(g))‖ ≤ 1` for every `g`. Then
`‖ι (A c S_{Γ,K}(f))‖ ≤ 1`. -/
theorem _root_.RingHom.norm_map_natCast_mul_mul_doubleCosetClassSum_le_one {R F : Type*} [Ring R]
    [Algebra ℚ R] [SeminormedRing F] [IsUltrametricDist F] (ι : R →+* F) {A : ℕ}
    (hA : ∀ g, Nat.card (mackeySubgroup g K Γ) ∣ A) {c : R} {f : G → R}
    (hf : ∀ g, ‖ι (c * f g)‖ ≤ 1) :
    ‖ι (A * c * doubleCosetClassSum Γ K f)‖ ≤ 1 := by
  -- The `z` with `‖ι (c z)‖ ≤ 1` are the preimage of the closed unit ball of `F`, which is an
  -- additive subgroup by the ultrametric inequality.
  let T : AddSubmonoid R :=
    (IsUltrametricDist.closedBall_openAddSubgroup F one_pos).toAddSubgroup.toAddSubmonoid.comap
      (ι.toAddMonoidHom.comp (AddMonoidHom.mulLeft c))
  have hT (z : R) : z ∈ T ↔ ‖ι (c * z)‖ ≤ 1 := mem_closedBall_zero_iff
  have h := (hT _).1 (T.nsmul_doubleCosetClassSum_mem hA fun g ↦ (hT _).2 (hf g))
  rwa [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_comm] at h

/-- **Cauchy–Schwarz for conjugates of class sums of rational Gram pairings.** Let `Q` be a
rational matrix that is positive semidefinite over `𝕜`, and let `σ : 𝕜 →+* 𝕜` be a ring
endomorphism. Over a pair of subgroups with finitely many double cosets,
`‖σ (S_{Γ,K}(g ↦ star (u g) ⬝ᵥ (Q *ᵥ v g)))‖` is bounded by the product of the square roots of the
class sums of `re (star (σ ∘ v g) ⬝ᵥ (Q *ᵥ (σ ∘ v g)))` and
`re (star ((conj ∘ σ ∘ conj) ∘ u g) ⬝ᵥ (Q *ᵥ ((conj ∘ σ ∘ conj) ∘ u g)))`. -/
theorem norm_map_doubleCosetClassSum_star_dotProduct_mulVec_le {J 𝕜 : Type*} [Fintype J]
    [RCLike 𝕜] (Q : Matrix J J ℚ) (hQ : (Q.map (algebraMap ℚ 𝕜)).PosSemidef)
    (σ : 𝕜 →+* 𝕜) (u v : G → (J → 𝕜)) :
    ‖σ (doubleCosetClassSum Γ K fun g ↦
        star (u g) ⬝ᵥ (Q.map (algebraMap ℚ 𝕜) *ᵥ v g))‖ ≤
      √(doubleCosetClassSum Γ K fun g ↦
          RCLike.re (star (σ ∘ v g) ⬝ᵥ (Q.map (algebraMap ℚ 𝕜) *ᵥ (σ ∘ v g)))) *
        √(doubleCosetClassSum Γ K fun g ↦
          RCLike.re (star ((((starRingEnd 𝕜).comp σ).comp (starRingEnd 𝕜)) ∘ u g) ⬝ᵥ
            (Q.map (algebraMap ℚ 𝕜) *ᵥ
              ((((starRingEnd 𝕜).comp σ).comp (starRingEnd 𝕜)) ∘ u g)))) := by
  classical
  let : Fintype (DoubleCoset.Quotient (Γ : Set G) K) := Fintype.ofFinite _
  let τ : 𝕜 →+* 𝕜 := ((starRingEnd 𝕜).comp σ).comp (starRingEnd 𝕜)
  let w : DoubleCoset.Quotient (Γ : Set G) K → ℝ :=
    fun q ↦ (Nat.card (mackeySubgroup q.out K Γ) : ℝ)⁻¹
  let normAt (α : 𝕜 →+* 𝕜) (f : G → (J → 𝕜)) (q : DoubleCoset.Quotient (Γ : Set G) K) : ℝ :=
    RCLike.re (star (α ∘ f q.out) ⬝ᵥ (Q.map (algebraMap ℚ 𝕜) *ᵥ (α ∘ f q.out)))
  have hw (q : DoubleCoset.Quotient (Γ : Set G) K) : 0 ≤ w q := by positivity
  have hnorm_nonneg (α : 𝕜 →+* 𝕜) (f : G → (J → 𝕜))
      (q : DoubleCoset.Quotient (Γ : Set G) K) : 0 ≤ normAt α f q :=
    (RCLike.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg _)).1
  have hsum_eq :
      σ (doubleCosetClassSum Γ K fun g ↦ star (u g) ⬝ᵥ (Q.map (algebraMap ℚ 𝕜) *ᵥ v g)) =
        ∑ q : DoubleCoset.Quotient (Γ : Set G) K,
          (w q : 𝕜) * (star (τ ∘ u q.out) ⬝ᵥ (Q.map (algebraMap ℚ 𝕜) *ᵥ (σ ∘ v q.out))) := by
    rw [← AddMonoidHom.coe_ofClass σ, ← RingHom.toAddMonoidHom_eq_coe,
      map_doubleCosetClassSum σ.toAddMonoidHom, doubleCosetClassSum_def, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Rat.smul_def, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, Rat.cast_inv, Rat.cast_natCast, w, RCLike.ofReal_inv,
      RCLike.ofReal_natCast]
    rw [σ.map_star_dotProduct_map_rat_mulVec Q]
  have hcs_pt (q : DoubleCoset.Quotient (Γ : Set G) K) :
      ‖(w q : 𝕜) * (star (τ ∘ u q.out) ⬝ᵥ (Q.map (algebraMap ℚ 𝕜) *ᵥ (σ ∘ v q.out)))‖ ≤
        √(w q * normAt σ v q) * √(w q * normAt τ u q) := by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hw q),
      Real.sqrt_mul (hw q), Real.sqrt_mul (hw q)]
    calc w q * ‖star (τ ∘ u q.out) ⬝ᵥ (Q.map (algebraMap ℚ 𝕜) *ᵥ (σ ∘ v q.out))‖
        ≤ w q * (√(normAt τ u q) * √(normAt σ v q)) :=
          mul_le_mul_of_nonneg_left
            (by simpa only [normAt] using hQ.norm_star_dotProduct_mulVec_le _ _) (hw q)
      _ = √(w q) * √(normAt σ v q) * (√(w q) * √(normAt τ u q)) := by
          rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw q), mul_comm (√(normAt σ v q))]
  have hnorm_sum (α : 𝕜 →+* 𝕜) (f : G → (J → 𝕜)) :
      (doubleCosetClassSum Γ K fun g ↦
          RCLike.re (star (α ∘ f g) ⬝ᵥ (Q.map (algebraMap ℚ 𝕜) *ᵥ (α ∘ f g)))) =
        ∑ q : DoubleCoset.Quotient (Γ : Set G) K, w q * normAt α f q := by
    simp only [doubleCosetClassSum_def, finsum_eq_sum_of_fintype,
      Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, w, normAt]
  rw [hsum_eq, hnorm_sum σ v, hnorm_sum τ u]
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ hcs_pt q)).trans
    (Real.sum_sqrt_mul_sqrt_le Finset.univ
      (fun q ↦ mul_nonneg (hw q) (hnorm_nonneg σ v q))
      (fun q ↦ mul_nonneg (hw q) (hnorm_nonneg τ u q)))

end TauCeti
