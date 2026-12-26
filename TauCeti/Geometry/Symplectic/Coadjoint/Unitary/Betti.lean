/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary.EulerCharacteristic
public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary.GroupRootPlane
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Data.Fin.Tuple.Sort
import TauCeti.Data.Finset.Inversions
import TauCeti.Geometry.Manifold.Morse.BettiNumber
import TauCeti.GroupTheory.Perm.Poincare
import TauCeti.GroupTheory.Perm.Rearrangement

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
* In general the orbit `O_s` is a partial flag manifold, and its Poincaré polynomial is the
  Gaussian multinomial coefficient in `t²`. Listing the distinct entries `a₁ < ⋯ < a_r` of `s`
  with multiplicities `m_a` and cumulative counts `M_a = #{i | s i ≤ a}`,
  `Σ_j b_j(O_s; k) tʲ = ∏_a [M_a m_a]_{t²}`, a product of Gaussian binomials.
* If `s` takes only two values, with `m` entries equal to the smaller one, the orbit is the
  Grassmannian of `m`-planes in `ℂⁿ`, and its Poincaré polynomial is the Gaussian binomial
  `[n m]_{t²}`.

The odd Betti numbers of every coadjoint orbit vanish
(`Module.Dual.bettiNumber_quotient_stabilizer_coadjointRepresentation_eq_zero_of_odd`), and the
answers do not depend on `k`.

To apply Bott's theorem we use the root-plane decomposition of the Lie algebra of `U(n)` for the
trace form `B(X, Y) = Re tr(X Yᴴ)` (`TauCeti.isRootPlaneDecomposition_unitaryGroupTraceForm`). It is
one over the Lie algebra of the diagonal torus
(`TauCeti.unitaryGroupTorusLieSubspace_eq_map_lieSubalgebraOfSubgroup`),
with roots `α_(a b)(i diag(θ)) = θ_a - θ_b`, `a < b`. The form `B` identifies `i diag(s)` with
`ν_s` (`TauCeti.unitaryGroupTraceForm_symm_unitaryTorusLieMap`). The Weyl group element with
coordinate permutation `σ` sends `i diag(s)` to `i diag(s ∘ σ⁻¹)`
(`TauCeti.weylOrbitPoint_eq_unitaryGroupTorusPoint`,
`TauCeti.unitaryAdjointRepresentation_permutationUnitary_unitaryTorusLieMap`). Finally, for the
regular element `X = i diag(0, -1, …, -(n - 1))`, the roots with `α(p) α(X) > 0` at
`p = i diag(θ)` are those of the pairs inverted by `θ`, so the Morse index of the height of `X` at
`p` is `2 N(θ)`. For injective `s`, `N(s ∘ σ)` is a Coxeter length
(`TauCeti.card_filter_lt_and_comp_lt_eq_permCoxeterSystem_length`), and the rearrangements of
`E_i` are the `E_l`, inverting `n - 1 - l` pairs (`Finset.card_univ_inversions_single`). For
general `s`, MacMahon's theorem `Σ_σ t^{N(s ∘ σ)} = (∏_a m_a!) ∏_a [M_a m_a]_t`
(`TauCeti.sum_pow_card_inversions_comp`) evaluates the Poincaré polynomial.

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
* `bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_eq_coeff_prod`:
  the Poincaré polynomial of every orbit is the product `∏_a [M_a m_a]_{t²}` of Gaussian binomials.
* `bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_eq_coeff_gaussianBinomial`:
  the Poincaré polynomial of a Grassmannian orbit is the Gaussian binomial `[n m]_{t²}`.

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

section Fin

variable {n : ℕ}

/-- The regular element `X = i diag(0, -1, …, -(n - 1))` of the Lie algebra of the torus. -/
private abbrev regularPoint (n : ℕ) : unitaryGroupTorusLieSubspace (Fin n) :=
  unitaryGroupTorusPoint fun j : Fin n ↦ -(j : ℝ)

private theorem unitaryGroupRoot_regularPoint_pos (p : {p : Fin n × Fin n // p.1 < p.2}) :
    0 < unitaryGroupRoot p.val.1 p.val.2 (regularPoint n) := by
  rw [unitaryGroupRoot_unitaryGroupTorusPoint, neg_sub_neg, sub_pos]
  exact_mod_cast p.property

/-- At `i diag(θ)`, the roots `e_j - e_k`, `j < k`, with the sign they have at the regular
element are the pairs inverted by `θ`. -/
private theorem card_filter_unitaryGroupRoot_mul_regularPoint_pos (θ : Fin n → ℝ) :
    #{p : {p : Fin n × Fin n // p.1 < p.2} |
        0 < unitaryGroupRoot p.val.1 p.val.2 (unitaryGroupTorusPoint θ) *
          unitaryGroupRoot p.val.1 p.val.2 (regularPoint n)} =
      #{p : Fin n × Fin n | p.1 < p.2 ∧ θ p.2 < θ p.1} := by
  rw [card_filter_unitaryGroupRoot_mul_pos]
  refine congrArg Finset.card (Finset.filter_congr fun p _ ↦ and_congr_right fun hp ↦ ?_)
  rw [mul_pos_iff_of_pos_right (by rw [neg_sub_neg, sub_pos]; exact_mod_cast hp), sub_pos]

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
    isTorus_unitaryTorus isInvariantForm_unitaryGroupTraceForm
    separatingLeft_unitaryGroupTraceForm (fun p ↦ finrank_unitaryGroupRootPlane p.property.ne)
    unitaryGroupTorusLieSubspace_eq_map_lieSubalgebraOfSubgroup (unitaryTorusLieSubalgebraPoint s)
    (fun p ↦ (unitaryGroupRoot_regularPoint_pos p).ne') j
  rw [unitaryGroupTraceForm_unitaryTorusLieSubalgebraPoint] at h
  rw [h, range_weylOrbitPoint_unitaryTorusLieSubalgebraPoint,
    ← Set.ncard_image_of_injective _ unitaryGroupTorusPoint_injective]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨⟨σ, rfl⟩, hp⟩
    rw [card_filter_unitaryGroupRoot_mul_regularPoint_pos] at hp
    exact ⟨_, ⟨⟨σ, rfl⟩, hp⟩, rfl⟩
  · rintro ⟨θ, ⟨⟨σ, rfl⟩, hθ⟩, rfl⟩
    exact ⟨⟨σ, rfl⟩, by rwa [card_filter_unitaryGroupRoot_mul_regularPoint_pos]⟩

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
    isTorus_unitaryTorus isInvariantForm_unitaryGroupTraceForm
    separatingLeft_unitaryGroupTraceForm (fun p ↦ finrank_unitaryGroupRootPlane p.property.ne)
    unitaryGroupTorusLieSubspace_eq_map_lieSubalgebraOfSubgroup (unitaryTorusLieSubalgebraPoint s)
    (fun p ↦ (unitaryGroupRoot_regularPoint_pos p).ne')
  rw [unitaryGroupTraceForm_unitaryTorusLieSubalgebraPoint,
    natCard_stabilizer_weylAdjointRepresentation_unitaryTorus] at h
  rw [h]
  exact Fintype.sum_equiv E _ _ fun w ↦ by
    rw [weylOrbitPoint_eq_unitaryGroupTorusPoint,
      card_filter_unitaryGroupRoot_mul_regularPoint_pos]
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
    card_filter_lt_and_comp_lt_eq_permCoxeterSystem_length (Tuple.strictMono_comp_sort hs)]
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
        exact ⟨_, by rwa [← Finset.inversions_univ,
          Finset.card_univ_inversions_single zero_lt_one] at hθ, rfl⟩
      · rintro ⟨l, hl, rfl⟩
        exact ⟨⟨Equiv.swap i l, by rw [Equiv.symm_swap, Equiv.swap_apply_left]⟩,
          by rw [← Finset.inversions_univ, Finset.card_univ_inversions_single zero_lt_one, hl]⟩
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

/-- **The Poincaré polynomial of a coadjoint orbit of `U(n)` is a Gaussian multinomial
coefficient.** If the entries of `s ∈ ℝⁿ` take the distinct values `a` with multiplicities
`m_a = #{i | s i = a}`, and `M_a = #{i | s i ≤ a}` entries are at most `a`, then the Betti
numbers of the coadjoint orbit of `U(n)` through `⟨diag(s), ·⟩`, a partial flag manifold, are the
coefficients of the product of Gaussian binomials `∏_a [M_a m_a]_{t²}`, over any division ring. -/
theorem bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_eq_coeff_prod
    (k : Type) [DivisionRing k] (s : Fin n → ℝ) (j : ℕ) :
    bettiNumber k (unitary (Matrix (Fin n) (Fin n) ℂ) ⧸
        (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
          (unitaryTorusDualInclusion (Fin n) s ∘ₗ
            (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)) j =
      (∏ a ∈ Finset.univ.image s,
        gaussianBinomial (X ^ 2 : ℕ[X]) #{i | s i ≤ a} #{i | s i = a}).coeff j := by
  -- MacMahon's theorem at `t²` evaluates the Poincaré polynomial times `∏_a m_a!`.
  have h := prod_smul_sum_monomial_bettiNumber_unitaryTorusDualInclusion_comp_eq_sum_X_pow k s
  have hinv (σ : Equiv.Perm (Fin n)) : #{p : Fin n × Fin n | p.1 < p.2 ∧ s (σ p.2) < s (σ p.1)} =
      #(Finset.univ.inversions (s ∘ σ)) := by
    simp [Finset.inversions_univ]
  simp only [Fintype.card_subtype, pow_mul, hinv] at h
  rw [sum_pow_card_inversions_comp] at h
  replace h := congrArg (fun p : ℕ[X] ↦ p.coeff j) (nsmul_right_injective
    (Finset.prod_ne_zero_iff.2 fun a _ ↦ Nat.factorial_ne_zero _) h)
  simp only [finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq,
    Finset.mem_range] at h
  rw [← h]
  split_ifs with hj
  · rfl
  · -- Above the dimension of the orbit the Betti numbers vanish.
    rw [not_lt, Nat.succ_le_iff] at hj
    exact bettiNumber_eq_zero_of_finrank_lt _ 𝓘(ℝ, _) k hj

/-- **The Poincaré polynomial of a Grassmannian is a Gaussian binomial.** If every entry of
`s ∈ ℝⁿ` is `a` or `b`, the coadjoint orbit of `U(n)` through `⟨diag(s), ·⟩` is the Grassmannian
of `m`-planes in `ℂⁿ`, for `m = #{i | s i = a}`, and its Betti numbers are the coefficients of the
Gaussian binomial `[n m]_{t²}`, over any division ring. -/
theorem bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_eq_coeff_gaussianBinomial
    (k : Type) [DivisionRing k] {s : Fin n → ℝ} {a b : ℝ} (hs : ∀ i, s i = a ∨ s i = b)
    (j : ℕ) :
    bettiNumber k (unitary (Matrix (Fin n) (Fin n) ℂ) ⧸
        (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
          (unitaryTorusDualInclusion (Fin n) s ∘ₗ
            (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)) j =
      (gaussianBinomial (X ^ 2 : ℕ[X]) n #{i | s i = a}).coeff j := by
  -- For two distinct values, the entries not equal to one are equal to the other.
  have hcard {a b : ℝ} (hab : a ≠ b) (hs : ∀ i, s i = a ∨ s i = b) :
      #{i | s i = b} = n - #{i | s i = a} := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i : Fin n ↦ s i = a
    rw [Finset.card_univ, Fintype.card_fin] at h
    have hne : #{i | ¬s i = a} = #{i | s i = b} := congrArg Finset.card
      (Finset.filter_congr fun i _ ↦ ⟨(hs i).resolve_left, fun h ↦ h ▸ hab.symm⟩)
    omega
  have hm (a : ℝ) : #{i | s i = a} ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  -- It suffices to treat `a < b`: a constant `s` also takes the value `a + 1` nowhere, and for
  -- `b < a` the Gaussian binomial is symmetric.
  suffices key : ∀ {a b : ℝ}, a < b → (∀ i, s i = a ∨ s i = b) →
      (∏ v ∈ Finset.univ.image s,
        gaussianBinomial (X ^ 2 : ℕ[X]) #{i | s i ≤ v} #{i | s i = v}) =
      gaussianBinomial (X ^ 2 : ℕ[X]) n #{i | s i = a} by
    rw [bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_eq_coeff_prod]
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [key hab hs]
    · rw [key (lt_add_one a) fun i ↦ Or.inl ((hs i).elim id id)]
    · rw [key hba fun i ↦ (hs i).symm, hcard hba.ne' hs, gaussianBinomial_symm _ (hm a)]
  intro a b hab hs
  -- The factor of a value that does not occur is `[M 0] = 1`, so the product may run over `{a, b}`.
  rw [Finset.prod_subset (s₂ := {a, b}) (fun v hv ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      rcases hs i with h | h <;> simp [h])
    fun v _ hv ↦ by
      rw [Finset.mem_image, not_exists] at hv
      rw [Finset.filter_false_of_mem fun i _ hi ↦ hv i ⟨Finset.mem_univ i, hi⟩, Finset.card_empty,
        gaussianBinomial_zero_right],
    Finset.prod_pair hab.ne]
  -- At `a` the factor is `[m m] = 1`; at `b` it is `[n n-m] = [n m]`.
  have hle : #{i | s i ≤ a} = #{i | s i = a} := congrArg Finset.card (Finset.filter_congr
    fun i _ ↦ ⟨fun h ↦ (hs i).resolve_right fun h' ↦ (h' ▸ h).not_gt hab, le_of_eq⟩)
  have hn : #{i | s i ≤ b} = n := by
    rw [Finset.filter_true_of_mem fun i _ ↦ (hs i).elim (fun h ↦ h ▸ hab.le) le_of_eq,
      Finset.card_univ, Fintype.card_fin]
  rw [hle, gaussianBinomial_self, one_mul, hn, hcard hab.ne hs, gaussianBinomial_symm _ (hm a)]

end Fin

end TauCeti
