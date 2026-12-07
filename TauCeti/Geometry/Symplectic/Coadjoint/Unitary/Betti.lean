/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary.EulerCharacteristic
public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary.GroupRootPlane
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.GroupTheory.Perm.Poincare

/-!
# Betti numbers of the coadjoint orbits of `U(n)`

Every coadjoint orbit of the unitary group `U(n) = unitary (Matrix (Fin n) (Fin n) ℂ)` passes
through a diagonal covector `ν_s = ⟨diag(s), ·⟩`, `s ∈ ℝⁿ` (`TauCeti.unitaryTorusDualInclusion`),
read on the Lie algebra of `U(n)` through `TauCeti.unitaryLieAlgebraEquiv`. This file computes the
Betti numbers of the orbit manifold `O_s = U(n) ⧸ U(n)_s` over every division ring `k`, by
specializing Bott's computation for compact Lie groups
(`bettiNumber_quotient_stabilizer_coadjointRepresentation_two_mul_eq_ncard` and its companions, in
the namespace `TauCeti.IsRootPlaneDecomposition`) to `U(n)`. For `θ : Fin n → ℝ` write `N(θ)` for
the number of pairs `a < b` inverted by `θ`, that is, with `θ b < θ a`.

* The Betti number `b_{2j}(O_s; k)` is the number of distinct rearrangements `θ` of `s` with
  `N(θ) = j`
  (`TauCeti.bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_two_mul_eq_ncard`).
* If the entries of `s` take the distinct values `a` with multiplicities `m_a`, then
  `(∏_a m_a!) b_j(O_s; k)` is the number of permutations `σ` with `2 N(s ∘ σ) = j`, and the
  Poincaré polynomial satisfies `(∏_a m_a!) Σ_j b_j(O_s; k) tʲ = Σ_{σ ∈ Sₙ} t^{2 N(s ∘ σ)}`.
* For `s` with distinct entries the orbit is the full flag manifold `U(n) / T`. If `τ` sorts `s`
  increasingly, `N(s ∘ σ)` is the number of inversions of `τ⁻¹ σ`, its Coxeter length, so
  `b_j(U(n) / T; k)` is the number of permutations `σ` with `2 ℓ(σ) = j`, and the Poincaré
  polynomial is `Σ_{σ ∈ Sₙ} t^{2 ℓ(σ)}`. For `U(3)` it is `1 + 2 t² + 2 t⁴ + t⁶`.
* The orbit of `s = E_i`, a rank-one diagonal projector, is `ℂPⁿ⁻¹`, with `b_j = 1` for even
  `j < 2 n` and `b_j = 0` otherwise.

The odd Betti numbers of every coadjoint orbit vanish
(`Module.Dual.bettiNumber_quotient_stabilizer_coadjointRepresentation_eq_zero_of_odd`), and the
answers do not depend on `k`.

To apply Bott's theorem we use the root-plane decomposition of the Lie algebra of `U(n)` for the
trace form `B(X, Y) = Re tr(X Yᴴ)` (`TauCeti.isRootPlaneDecomposition_unitaryGroupTraceForm`). It is
one over the Lie algebra of the diagonal torus (`TauCeti.map_lieSubalgebraOfSubgroup_unitaryTorus`),
with roots `α_(a b)(i diag(θ)) = θ_a - θ_b`, `a < b`. The form `B` identifies `i diag(s)` with
`ν_s` (`TauCeti.unitaryGroupTraceForm_symm_unitaryTorusLieMap`). The Weyl group element with
coordinate permutation `σ` sends `i diag(s)` to `i diag(s ∘ σ⁻¹)`
(`TauCeti.unitaryAdjointRepresentation_permutationUnitary_unitaryTorusLieMap`). Finally, for the
regular element `X = i diag(0, -1, …, -(n - 1))`, the roots with `α(p) α(X) > 0` at
`p = i diag(θ)` are those of the pairs inverted by `θ`, so the Morse index of the height of `X` at
`p` is `2 N(θ)`. For injective `s`, `N(s ∘ σ)` is a Coxeter length
(`TauCeti.card_filter_lt_and_comp_lt_eq_permCoxeterSystem_length`), and the rearrangements of
`E_i` are the `E_l`, inverting `n - 1 - l` pairs (`TauCeti.card_filter_lt_and_single_lt`).

## Main results

All declarations are in the namespace `TauCeti`.

* `bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_two_mul_eq_ncard`:
  `b_{2j}(O_s)` counts the rearrangements of `s` inverting `j` pairs.
* `prod_smul_sum_monomial_bettiNumber_unitaryTorusDualInclusion_comp_eq_sum_X_pow`:
  the Poincaré polynomial of `O_s`.
* `prod_mul_bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_eq_ncard`:
  `(∏_a m_a!) b_j(O_s) = #{σ | 2 N(s ∘ σ) = j}`.
* `bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_eq_ncard_of_injective`,
  `bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_eq_coeff_of_injective`:
  the Betti numbers and Poincaré polynomial `Σ_σ t^{2 ℓ(σ)}` of the full flag manifold.
* `bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_fin_three`: the full flag
  manifold of `U(3)` has Poincaré polynomial `1 + 2 t² + 2 t⁴ + t⁶`.
* `bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_single_comp`: the Betti
  numbers of `ℂPⁿ⁻¹`.

## References

* R. Bott, *An application of the Morse theory to the topology of Lie-groups*, Bull. Soc. Math.
  France 84 (1956), 251–281, Theorem III and Proposition 11.4.
* M. Audin, *Torus Actions on Symplectic Manifolds*, 2nd ed., Progress in Mathematics 93,
  Birkhäuser, 2004, Chapter II (coadjoint orbits of `U(n)` and their height functions).
-/

public section

noncomputable section

open Manifold Module Matrix Polynomial
open scoped Matrix.Norms.L2Operator Finset

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

section Weyl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The point `i diag(s)` of the Lie algebra of the diagonal torus of `U(n)`, as a left-invariant
derivation. -/
private abbrev torusLiePoint (s : ι → ℝ) :
    (Lie.lieSubalgebraOfSubgroup (I := Unitary.model (Matrix ι ι ℂ))
      (unitaryTorus ι)).toSubmodule :=
  ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩

/-- The trace form identifies `i diag(s)` with the covector `⟨diag(s), ·⟩`. -/
private theorem unitaryGroupTraceForm_torusLiePoint (s : ι → ℝ) :
    unitaryGroupTraceForm ι
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := Unitary.model (Matrix ι ι ℂ))
          (G := unitary (Matrix ι ι ℂ)) BoundarylessManifold.isInteriorPoint (torusLiePoint s)) =
      unitaryTorusDualInclusion ι s ∘ₗ (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap :=
  (congrArg _ (LieEquiv.apply_symm_apply _ _)).trans
    (unitaryGroupTraceForm_symm_unitaryTorusLieMap s)

/-- The Weyl group class of a normalizer element `g` acts on `i diag(s)` by conjugation by `g`. -/
private theorem coe_weylOrbitPoint_normalizerQuotientMk (s : ι → ℝ)
    (g : Subgroup.normalizer (unitaryTorus ι : Set (unitaryGroup ι ℂ))) :
    (Lie.weylOrbitPoint (map_lieSubalgebraOfSubgroup_unitaryTorus (ι := ι)).symm
        (torusLiePoint s) (Subgroup.normalizerQuotientMk (unitaryTorus ι) g)).val =
      (unitaryLieAlgebraEquiv ι).symm
        (unitaryAdjointRepresentation ι g (unitaryTorusLieMap ι s)) := by
  -- The Weyl action is the adjoint action `Ad_g`, which is conjugation by `g` on `𝔲(n)`.
  rw [Subgroup.normalizerQuotientMk_apply, Lie.coe_weylOrbitPoint,
    Subgroup.coe_weylAdjointRepresentation_mk_apply,
    Lie.leftInvariantDerivationLieEquivGroupLieAlgebra_Ad, LieEquiv.apply_symm_apply,
    Lie.tangentAd_apply, ← Lie.adjointRepresentation_apply (𝕜 := ℝ), LieEquiv.eq_symm_apply,
    unitaryLieAlgebraEquiv_adjointRepresentation, LieEquiv.apply_symm_apply]

end Weyl

section Fin

variable {n : ℕ}

private theorem weylOrbitPoint_eq_unitaryGroupTorusPoint (s : Fin n → ℝ)
    (w : (unitaryTorus (Fin n)).normalizerQuotient) :
    Lie.weylOrbitPoint map_lieSubalgebraOfSubgroup_unitaryTorus.symm (torusLiePoint s) w =
      unitaryGroupTorusPoint (s ∘ ⇑(unitaryTorusNormalizerQuotientMulEquivPerm w)⁻¹) := by
  obtain ⟨σ, rfl⟩ := unitaryTorusNormalizerQuotientMulEquivPerm.symm.surjective w
  rw [MulEquiv.apply_symm_apply, unitaryTorusNormalizerQuotientMulEquivPerm_symm_apply]
  exact Subtype.ext ((coe_weylOrbitPoint_normalizerQuotientMk s _).trans (by simp))

/-- The regular element `X = i diag(0, -1, …, -(n - 1))` of the Lie algebra of the torus. -/
private abbrev regularPoint (n : ℕ) : unitaryGroupTorusLieSubspace (Fin n) :=
  unitaryGroupTorusPoint fun j : Fin n ↦ -(j : ℝ)

private theorem unitaryGroupRoot_regularPoint_pos (p : {p : Fin n × Fin n // p.1 < p.2}) :
    0 < unitaryGroupRoot p.val.1 p.val.2 (regularPoint n) := by
  rw [unitaryGroupRoot_unitaryGroupTorusPoint, neg_sub_neg, sub_pos]
  exact_mod_cast p.property

/-- At `i diag(θ)`, the roots `e_j - e_k`, `j < k`, with the sign they have at the regular
element are the pairs inverted by `θ`. -/
private theorem card_filter_unitaryGroupRoot_mul_pos (θ : Fin n → ℝ) :
    #{p : {p : Fin n × Fin n // p.1 < p.2} |
        0 < unitaryGroupRoot p.val.1 p.val.2 (unitaryGroupTorusPoint θ) *
          unitaryGroupRoot p.val.1 p.val.2 (regularPoint n)} =
      #{p : Fin n × Fin n | p.1 < p.2 ∧ θ p.2 < θ p.1} := by
  refine Finset.card_bij' (fun q _ ↦ q.val) (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2.1⟩)
    (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q _ ↦ rfl) (fun p _ ↦ rfl)
  · rw [Finset.mem_filter] at hq ⊢
    rw [mul_pos_iff_of_pos_right (unitaryGroupRoot_regularPoint_pos q),
      unitaryGroupRoot_unitaryGroupTorusPoint, sub_pos] at hq
    exact ⟨Finset.mem_univ _, q.property, hq.2⟩
  · rw [Finset.mem_filter] at hp ⊢
    rw [mul_pos_iff_of_pos_right (unitaryGroupRoot_regularPoint_pos ⟨p, hp.2.1⟩),
      unitaryGroupRoot_unitaryGroupTorusPoint, sub_pos]
    exact ⟨Finset.mem_univ _, hp.2.2⟩

/-- **Betti numbers of a coadjoint orbit of `U(n)` count rearrangements.** The Betti number
`b_{2j}(O_s; k)` of the coadjoint orbit of `U(n)` through `⟨diag(s), ·⟩`, over any division ring
`k`, is the number of distinct rearrangements `θ = s ∘ σ` of `s` that invert exactly `j` pairs
`a < b`, that is, with `θ b < θ a`. -/
theorem bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_two_mul_eq_ncard
    (k : Type) [DivisionRing k] (s : Fin n → ℝ) (j : ℕ) :
    bettiNumber k (unitary (Matrix (Fin n) (Fin n) ℂ) ⧸
        (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
          (unitaryTorusDualInclusion (Fin n) s ∘ₗ
            (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)) (2 * j) =
      {θ : Fin n → ℝ | θ ∈ Set.range (fun σ : Equiv.Perm (Fin n) ↦ s ∘ σ) ∧
        #{p : Fin n × Fin n | p.1 < p.2 ∧ θ p.2 < θ p.1} = j}.ncard := by
  have h := isRootPlaneDecomposition_unitaryGroupTraceForm
    |>.bettiNumber_quotient_stabilizer_coadjointRepresentation_two_mul_eq_ncard k
    isMaximalTorus_unitaryTorus isInvariantForm_unitaryGroupTraceForm
    separatingLeft_unitaryGroupTraceForm (fun p ↦ finrank_unitaryGroupRootPlane p.property.ne)
    map_lieSubalgebraOfSubgroup_unitaryTorus.symm (torusLiePoint s)
    (fun p ↦ (unitaryGroupRoot_regularPoint_pos p).ne') j
  rw [unitaryGroupTraceForm_torusLiePoint] at h
  rw [h, ← Set.ncard_image_of_injective _ unitaryGroupTorusPoint_injective]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨⟨w, rfl⟩, hp⟩
    rw [weylOrbitPoint_eq_unitaryGroupTorusPoint, card_filter_unitaryGroupRoot_mul_pos] at hp
    rw [weylOrbitPoint_eq_unitaryGroupTorusPoint]
    exact ⟨_, ⟨⟨_, rfl⟩, hp⟩, rfl⟩
  · rintro ⟨θ, ⟨⟨σ, rfl⟩, hθ⟩, rfl⟩
    obtain ⟨w, hw⟩ := unitaryTorusNormalizerQuotientMulEquivPerm.surjective σ⁻¹
    refine ⟨⟨w, by rw [weylOrbitPoint_eq_unitaryGroupTorusPoint, hw, inv_inv]⟩, ?_⟩
    rwa [card_filter_unitaryGroupRoot_mul_pos]

/-- **The Poincaré polynomial of a coadjoint orbit of `U(n)`.** If the entries of `s ∈ ℝⁿ` take
the distinct values `a` with multiplicities `m_a`, the Poincaré polynomial `Σ_j b_j(O_s; k) tʲ` of
the coadjoint orbit of `U(n)` through `⟨diag(s), ·⟩`, multiplied by `∏_a m_a!`, is
`Σ_σ t^{2 N(s ∘ σ)}`, where `N(θ)` is the number of pairs `a < b` with `θ b < θ a`. The sum over
`j` runs up to the dimension of the orbit, above which the Betti numbers vanish. -/
theorem prod_smul_sum_monomial_bettiNumber_unitaryTorusDualInclusion_comp_eq_sum_X_pow
    (k : Type) [DivisionRing k] (s : Fin n → ℝ) :
    (∏ a ∈ Finset.univ.image s, (Fintype.card {i // s i = a}).factorial) •
        ∑ j ∈ Finset.range (finrank ℝ (Subgroup.QuotientModelSpace
          (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
            (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
            (unitaryTorusDualInclusion (Fin n) s ∘ₗ
              (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap))) + 1),
          monomial j (bettiNumber k (unitary (Matrix (Fin n) (Fin n) ℂ) ⧸
            (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
              (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
              (unitaryTorusDualInclusion (Fin n) s ∘ₗ
                (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)) j) =
      ∑ σ : Equiv.Perm (Fin n),
        (X : ℕ[X]) ^ (2 * #{p : Fin n × Fin n | p.1 < p.2 ∧ s (σ p.2) < s (σ p.1)}) := by
  -- Reindex the Weyl group by `w ↦ σ = w⁻¹`, read in the symmetric group.
  let E := unitaryTorusNormalizerQuotientMulEquivPerm.toEquiv.trans (Equiv.inv (Equiv.Perm (Fin n)))
  let : Fintype (unitaryTorus (Fin n)).normalizerQuotient := Fintype.ofEquiv _ E.symm
  have h := isRootPlaneDecomposition_unitaryGroupTraceForm
    |>.card_stabilizer_smul_sum_monomial_bettiNumber_eq_sum_X_pow k
    isMaximalTorus_unitaryTorus isInvariantForm_unitaryGroupTraceForm
    separatingLeft_unitaryGroupTraceForm (fun p ↦ finrank_unitaryGroupRootPlane p.property.ne)
    map_lieSubalgebraOfSubgroup_unitaryTorus.symm (torusLiePoint s)
    (fun p ↦ (unitaryGroupRoot_regularPoint_pos p).ne')
  rw [unitaryGroupTraceForm_torusLiePoint,
    natCard_stabilizer_weylAdjointRepresentation_unitaryTorus] at h
  rw [h]
  exact Fintype.sum_equiv E _ _ fun w ↦ by
    rw [weylOrbitPoint_eq_unitaryGroupTorusPoint, card_filter_unitaryGroupRoot_mul_pos]
    simp [E]

/-- **Betti numbers of a coadjoint orbit of `U(n)` from the symmetric group.** If the entries of
`s ∈ ℝⁿ` take the distinct values `a` with multiplicities `m_a`, then the Betti number
`b_j(O_s; k)` of the coadjoint orbit of `U(n)` through `⟨diag(s), ·⟩`, multiplied by `∏_a m_a!`, is
the number of permutations `σ` such that `s ∘ σ` inverts exactly `j / 2` pairs `a < b`, and there
are none for odd `j`. -/
theorem prod_mul_bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_eq_ncard
    (k : Type) [DivisionRing k] (s : Fin n → ℝ) (j : ℕ) :
    (∏ a ∈ Finset.univ.image s, (Fintype.card {i // s i = a}).factorial) *
        bettiNumber k (unitary (Matrix (Fin n) (Fin n) ℂ) ⧸
          (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
            (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
            (unitaryTorusDualInclusion (Fin n) s ∘ₗ
              (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)) j =
      {σ : Equiv.Perm (Fin n) |
        2 * #{p : Fin n × Fin n | p.1 < p.2 ∧ s (σ p.2) < s (σ p.1)} = j}.ncard := by
  -- Compare the coefficients of `tʲ` in the Poincaré polynomial.
  have h := congrArg (fun p : ℕ[X] ↦ p.coeff j)
    (prod_smul_sum_monomial_bettiNumber_unitaryTorusDualInclusion_comp_eq_sum_X_pow k s)
  rw [AddMonoidAlgebra.coeff_smul_apply, finsetSum_coeff, finsetSum_coeff] at h
  simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', coeff_X_pow,
    Finset.sum_boole, @eq_comm _ j, smul_eq_mul, Nat.cast_id] at h
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, ← h]
  split_ifs with hj
  · rfl
  · -- Above the dimension of the orbit the Betti numbers vanish.
    rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hj
    rw [bettiNumber_eq_zero_of_finrank_lt _ 𝓘(ℝ, _) k hj, mul_zero]

/-- For injective `s`, sorted increasingly by `τ = Tuple.sort s`, the composite `s ∘ τ` is strictly
monotone. -/
private theorem strictMono_comp_sort {s : Fin n → ℝ} (hs : Function.Injective s) :
    StrictMono (s ∘ Tuple.sort s) :=
  (Tuple.monotone_sort s).strictMono_of_injective (hs.comp (Tuple.sort s).injective)

/-- **Betti numbers of the full flag manifold of `U(n)`.** For `s ∈ ℝⁿ` with distinct entries,
the coadjoint orbit of `U(n)` through `⟨diag(s), ·⟩` is the full flag manifold `U(n) / T`, and its
Betti number `b_j(U(n) / T; k)` is the number of permutations whose Coxeter length, the number of
inversions, is `j / 2`; there are none for odd `j`. -/
theorem bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_eq_ncard_of_injective
    (k : Type) [DivisionRing k] {s : Fin n → ℝ} (hs : Function.Injective s) (j : ℕ) :
    bettiNumber k (unitary (Matrix (Fin n) (Fin n) ℂ) ⧸
        (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
          (unitaryTorusDualInclusion (Fin n) s ∘ₗ
            (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)) j =
      {σ : Equiv.Perm (Fin n) | 2 * (permCoxeterSystem n).length σ = j}.ncard := by
  have h :=
    prod_mul_bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_eq_ncard k s j
  -- An injective `s` takes each value once, so the Weyl stabilizer of `i diag(s)` is trivial.
  rw [← natCard_stabilizer_weylAdjointRepresentation_unitaryTorus,
    stabilizer_weylAdjointRepresentation_unitaryTorus_eq_bot hs, Subgroup.card_bot, one_mul] at h
  -- Left multiplication by the sorting permutation matches the two sets.
  rw [h, ← Set.ncard_image_of_injective _ (mul_right_injective (Tuple.sort s)⁻¹)]
  congr 1
  ext ρ
  simp only [Set.mem_image, Set.mem_ofPred_eq,
    card_filter_lt_and_comp_lt_eq_permCoxeterSystem_length (strictMono_comp_sort hs)]
  exact ⟨fun ⟨_, hσ, hρ⟩ ↦ hρ ▸ hσ, fun hρ ↦ ⟨Tuple.sort s * ρ, by rwa [inv_mul_cancel_left],
    inv_mul_cancel_left _ _⟩⟩

/-- **The Poincaré polynomial of the full flag manifold of `U(n)`.** For `s ∈ ℝⁿ` with distinct
entries, the Betti numbers of the full flag manifold `U(n) / T`, the coadjoint orbit of `U(n)`
through `⟨diag(s), ·⟩`, are the coefficients of `Σ_{σ ∈ Sₙ} t^{2 ℓ(σ)}`, with `ℓ` the Coxeter
length. -/
theorem bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_eq_coeff_of_injective
    (k : Type) [DivisionRing k] {s : Fin n → ℝ} (hs : Function.Injective s) (j : ℕ) :
    bettiNumber k (unitary (Matrix (Fin n) (Fin n) ℂ) ⧸
        (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
          (unitaryTorusDualInclusion (Fin n) s ∘ₗ
            (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)) j =
      (∑ σ : Equiv.Perm (Fin n), (X : ℕ[X]) ^ (2 * (permCoxeterSystem n).length σ)).coeff j := by
  rw [bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_eq_ncard_of_injective k hs,
    finsetSum_coeff, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp only [coeff_X_pow, eq_comm]

/-- **The Poincaré polynomial of the full flag manifold of `U(3)` is `1 + 2 t² + 2 t⁴ + t⁶`.** For
`s ∈ ℝ³` with distinct entries, the Betti numbers of the coadjoint orbit of `U(3)` through
`⟨diag(s), ·⟩` are the coefficients of `1 + 2 t² + 2 t⁴ + t⁶`, over any division ring. -/
theorem bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_fin_three
    (k : Type) [DivisionRing k] {s : Fin 3 → ℝ} (hs : Function.Injective s) (j : ℕ) :
    bettiNumber k (unitary (Matrix (Fin 3) (Fin 3) ℂ) ⧸
        (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
          (unitary (Matrix (Fin 3) (Fin 3) ℂ))).stabilizer
          (unitaryTorusDualInclusion (Fin 3) s ∘ₗ
            (unitaryLieAlgebraEquiv (Fin 3)).toLinearEquiv.toLinearMap)) j =
      (1 + 2 * X ^ 2 + 2 * X ^ 4 + X ^ 6 : ℕ[X]).coeff j := by
  -- The length generating function of `S₃` is `(1 + x) (1 + x + x²)`, at `x = t²`.
  rw [bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_eq_coeff_of_injective k hs]
  refine congrArg (fun p : ℕ[X] ↦ p.coeff j) ?_
  simp only [pow_mul, sum_pow_permCoxeterSystem_length]
  simp [Finset.prod_Icc_succ_top, Finset.sum_range_succ]
  ring

/-- **The Betti numbers of `ℂPⁿ⁻¹`.** The coadjoint orbit of `U(n)` through the covector
`⟨E_(i i), ·⟩` of a rank-one diagonal projector, the complex projective space `ℂPⁿ⁻¹`, has Betti
number `b_j = 1` for even `j < 2 n` and `b_j = 0` otherwise, over any division ring. -/
theorem bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_single_comp
    (k : Type) [DivisionRing k] (i : Fin n) (j : ℕ) :
    bettiNumber k (unitary (Matrix (Fin n) (Fin n) ℂ) ⧸
        (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
          (unitaryTorusDualInclusion (Fin n) (Pi.single i 1) ∘ₗ
            (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)) j =
      if Even j ∧ j < 2 * n then 1 else 0 := by
  obtain ⟨m, rfl⟩ | hj := Nat.even_or_odd j
  · rw [← two_mul, bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_two_mul_eq_ncard]
    -- The rearrangements of `E_i` are the indicators `E_l`, and `E_l` inverts `n - 1 - l` pairs.
    have hset : {θ : Fin n → ℝ | θ ∈ Set.range (fun σ : Equiv.Perm (Fin n) ↦
          (Pi.single i 1 : Fin n → ℝ) ∘ σ) ∧
          #{p : Fin n × Fin n | p.1 < p.2 ∧ θ p.2 < θ p.1} = m} =
        (fun l : Fin n ↦ (Pi.single l 1 : Fin n → ℝ)) '' {l | n - 1 - (l : ℕ) = m} := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_range, Set.mem_image, Pi.single_comp_equiv]
      constructor
      · rintro ⟨⟨σ, rfl⟩, hθ⟩
        exact ⟨_, by rwa [card_filter_lt_and_single_lt zero_lt_one] at hθ, rfl⟩
      · rintro ⟨l, hl, rfl⟩
        exact ⟨⟨Equiv.swap i l, by rw [Equiv.symm_swap, Equiv.swap_apply_left]⟩,
          by rw [card_filter_lt_and_single_lt zero_lt_one, hl]⟩
    rw [hset, Set.ncard_image_of_injective _ (Pi.single_left_injective one_ne_zero)]
    by_cases hm : m < n
    · rw [ite_eq_left ⟨even_two_mul m, by omega⟩, Set.ncard_eq_one]
      refine ⟨⟨n - 1 - m, by omega⟩, Set.ext fun l ↦ ?_⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff]
      omega
    · rw [ite_eq_right fun h ↦ hm (by omega), Set.ncard_eq_zero]
      exact Set.eq_empty_of_forall_notMem fun l (hl : n - 1 - (l : ℕ) = m) ↦ hm (by omega)
  · rw [ite_eq_right fun h ↦ (Nat.not_even_iff_odd.mpr hj) h.1]
    exact Module.Dual.bettiNumber_quotient_stabilizer_coadjointRepresentation_eq_zero_of_odd _ k hj

end Fin

end TauCeti
