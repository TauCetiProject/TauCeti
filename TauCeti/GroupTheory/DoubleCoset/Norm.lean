/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Data.Nat.Cast.Order.Field
import TauCeti.Analysis.Normed.Module.Basic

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
-/

public section

open MulAction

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

end TauCeti
