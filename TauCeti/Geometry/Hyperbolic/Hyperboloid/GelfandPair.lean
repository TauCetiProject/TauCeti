/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hyperbolic.Hyperboloid.CartanDecomposition
public import TauCeti.MeasureTheory.Constructions.BorelSpace.SpecialLinearGroup
public import TauCeti.MeasureTheory.Group.Convolution.GelfandPair
public import TauCeti.MeasureTheory.Group.ModularCharacter.SymmetricPair
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Basic

/-!
# `(SO₀(n, 1), SO(n))` is a Gel'fand pair

The group `G = SO₀(n, 1)` is closed in `SL(n + 1, ℝ)`, hence locally compact. Its rotation subgroup
`K ≅ SO(n)` is compact, the Cartan involution `θ(g) = (g⁻¹)ᵀ` fixes `K` pointwise, and `G = K P`
with `P = {p | θ(p) = p⁻¹}`. Therefore `G` is unimodular, and `(G, K)` is a Gel'fand pair for every
Haar measure of `G`: the convolution of continuous compactly supported functions on `G` that are
invariant under left and right translation by `K` is commutative. Here `G` carries the σ-algebra
induced from the Borel σ-algebra of `SL(n + 1, ℝ)`, which is its own Borel σ-algebra.

The subgroup `K` is needed for this. The group `G` is commutative exactly for `n ≤ 1`, where it
consists of the boosts, so `(G, {1})` is a Gel'fand pair exactly for `n ≤ 1`.

## Main results

* `TauCeti.RealHyperbolic.isClosed_lorentzGroup`: `G` is closed in `SL(n + 1, ℝ)`; hence `G` is a
  locally compact and σ-compact space.
* `TauCeti.RealHyperbolic.modularCharacter_lorentzGroup`: `G` is unimodular; every Haar measure of
  `G` is right invariant.
* `TauCeti.RealHyperbolic.isGelfandPair_lorentzGroup`: `(G, K)` is a Gel'fand pair.
* `TauCeti.RealHyperbolic.forall_lorentzGroup_mul_comm_iff`,
  `TauCeti.RealHyperbolic.isGelfandPair_lorentzGroup_bot_iff`: `G` is commutative, equivalently
  `(G, {1})` is a Gel'fand pair, exactly for `n ≤ 1`.

## References

* A. Wawrzyńczyk, *Group Representations and Special Functions*, D. Reidel, 1984, §5.3,
  Theorem 5.3.3, pp. 220–225, and §11.2, pp. 394–398.
-/

public section

open MeasureTheory MeasureTheory.Measure Matrix
open scoped NNReal

namespace TauCeti.RealHyperbolic

/-! ### The topology of `SO₀(n, 1)` -/

/-- `SO₀(n, 1)` is a closed subgroup of `SL(n + 1, ℝ)`. -/
theorem isClosed_lorentzGroup (n : ℕ) :
    IsClosed (lorentzGroup n : Set (SpecialLinearGroup (Fin (n + 1)) ℝ)) := by
  -- among the form-preserving matrices, `G` is given by the closed condition `(g o)₀ ≥ 1`
  have h : (lorentzGroup n : Set (SpecialLinearGroup (Fin (n + 1)) ℝ)) =
      {g | g.valᵀ * lorentzMatrix n * g.val = lorentzMatrix n} ∩
        {g | 1 ≤ (g.val *ᵥ basePoint n) 0} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_ofPred_eq,
      ← forall_lorentz_mulVec_eq_iff]
    refine ⟨fun hg ↦ ⟨(mem_lorentzGroup_iff.mp hg).1, ?_⟩,
      fun hg ↦ mem_lorentzGroup_of_lorentz_mulVec hg.1 (one_pos.trans_le hg.2)⟩
    simpa only [orbitMap_def, lorentz_basePoint_left] using
      one_le_lorentz (basePoint_mem_hyperboloid n) (orbitMap_mem_hyperboloid n ⟨g, hg⟩)
  rw [h]
  have hval : Continuous fun g : SpecialLinearGroup (Fin (n + 1)) ℝ ↦ g.val :=
    SpecialLinearGroup.isClosedEmbedding_val.continuous
  exact (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_le continuous_const
    ((continuous_apply 0).comp (hval.matrix_mulVec continuous_const)))

/-- `SO₀(n, 1)` is locally compact. -/
instance (n : ℕ) : LocallyCompactSpace (lorentzGroup n) :=
  (isClosed_lorentzGroup n).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- `SO₀(n, 1)` is σ-compact. -/
instance (n : ℕ) : SigmaCompactSpace (lorentzGroup n) :=
  (isClosed_lorentzGroup n).isClosedEmbedding_subtypeVal.sigmaCompactSpace

/-! ### Unimodularity and the Gel'fand pair -/

/-- **`SO₀(n, 1)` is unimodular.** -/
theorem modularCharacter_lorentzGroup (n : ℕ) :
    (modularCharacter : lorentzGroup n →* ℝ≥0) = 1 :=
  modularCharacter_eq_one_of_forall_exists_mul (cartanInvolution n)
    (isCompact_iff_compactSpace.mpr <| inferInstanceAs <| CompactSpace (rotationSubgroup n))
    (exists_eq_mul_cartanInvolution_eq_inv n)

variable {n : ℕ}

/-- Every Haar measure of `SO₀(n, 1)` is right invariant. -/
instance (μ : Measure (lorentzGroup n)) [μ.IsHaarMeasure] : μ.IsMulRightInvariant :=
  (modularCharacter_eq_one_iff_isMulRightInvariant μ).mp (modularCharacter_lorentzGroup n)

variable (n) in
/-- **`(SO₀(n, 1), SO(n))` is a Gel'fand pair** for every Haar measure of `SO₀(n, 1)`: the
convolution of continuous compactly supported functions that are invariant under left and right
translation by the rotation subgroup is commutative. -/
theorem isGelfandPair_lorentzGroup (μ : Measure (lorentzGroup n)) [μ.IsHaarMeasure] :
    μ.IsGelfandPair (rotationSubgroup n) :=
  isGelfandPair_of_involution μ _ (θ := (cartanInvolution n : lorentzGroup n →* lorentzGroup n))
    (cartanInvolution n).continuous cartanInvolution_cartanInvolution
    (fun _ ↦ cartanInvolution_eq_self_iff.mpr) (exists_eq_mul_cartanInvolution_eq_inv n)

/-! ### The trivial subgroup -/

/-- `SO₀(n, 1)` is commutative exactly for `n ≤ 1`. -/
theorem forall_lorentzGroup_mul_comm_iff :
    (∀ g h : lorentzGroup n, g * h = h * g) ↔ n ≤ 1 := by
  constructor
  · intro hcomm
    by_contra! hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    -- a rotation `k` maps `a₁ o` to `a₋₁ o`; if `k` commutes with `a₁`, then it fixes `a₁ o`
    obtain ⟨k, hk, hko⟩ := exists_smul_orbitMap_boost_hyperbolicDist_eq n
      (orbitMap_mem_hyperboloid (n + 1 + 1) (boost (n + 1) (-1)))
    have hko' : k • basePoint (n + 1 + 1) = basePoint (n + 1 + 1) := by
      rw [lorentzGroup_smul_eq_mulVec, mem_rotationSubgroup_iff.mp hk]
    rw [hyperbolicDist_basePoint_orbitMap_boost, abs_neg, abs_one] at hko
    have h := calc
      orbitMap (n + 1 + 1) (boost (n + 1) (-1)) =
          k • boost (n + 1) 1 • basePoint (n + 1 + 1) := by rw [← hko, orbitMap_eq_smul]
      _ = boost (n + 1) 1 • k • basePoint (n + 1 + 1) := by rw [← mul_smul, hcomm, mul_smul]
      _ = orbitMap (n + 1 + 1) (boost (n + 1) 1) := by rw [hko', ← orbitMap_eq_smul]
    have h1 : -Real.sinh 1 = Real.sinh 1 := by simpa [orbitMap_boost] using congrFun h 1
    linarith [Real.sinh_pos_iff.mpr one_pos]
  · intro hn g h
    have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
    have hK (k : lorentzGroup n) (hk : k ∈ rotationSubgroup n) : k = 1 :=
      congrArg Subtype.val <|
        (rotationEquiv n).symm.toEquiv.subsingleton.elim (⟨k, hk⟩ : rotationSubgroup n) 1
    cases n with
    | zero =>
      have hG (g : lorentzGroup 0) : g = 1 :=
        hK g (mem_rotationSubgroup_iff_forall_orbitMap_succ_eq_zero.mpr fun i ↦ i.elim0)
      rw [hG g, hG h]
    | succ n =>
      -- every element is a boost
      have hG (g : lorentzGroup (n + 1)) : ∃ t, g = boost n t := by
        obtain ⟨k₁, hk₁, t, k₂, hk₂, hg⟩ := exists_eq_mul_boost_mul n g
        exact ⟨t, by rw [hg, hK k₁ hk₁, hK k₂ hk₂, one_mul, mul_one]⟩
      obtain ⟨s, rfl⟩ := hG g
      obtain ⟨t, rfl⟩ := hG h
      rw [← boost_add, add_comm s, boost_add]

/-- For a Haar measure of `SO₀(n, 1)`, the trivial subgroup gives a Gel'fand pair exactly for
`n ≤ 1`. -/
theorem isGelfandPair_lorentzGroup_bot_iff {μ : Measure (lorentzGroup n)} [μ.IsHaarMeasure] :
    μ.IsGelfandPair ⊥ ↔ n ≤ 1 :=
  isGelfandPair_bot_iff.trans forall_lorentzGroup_mul_comm_iff

end TauCeti.RealHyperbolic
