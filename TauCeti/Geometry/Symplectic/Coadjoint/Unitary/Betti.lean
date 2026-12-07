/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary.EulerCharacteristic
public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary.RootPlane
import TauCeti.Algebra.Lie.Unitary.Adjoint
import TauCeti.Analysis.CStarAlgebra.Basic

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

To apply Bott's theorem we give the Lie algebra of `U(n)` an explicit root-plane decomposition. The
trace form `B(X, Y) = Re tr(X Yᴴ)` of `𝔲(n)` is invariant under conjugation, and the root-plane
decomposition of `𝔲(n)` for `B` (`TauCeti.isRootPlaneDecomposition_unitaryLieAlgebra`), carried
along `TauCeti.unitaryLieAlgebraEquiv` (`TauCeti.IsRootPlaneDecomposition.map`), is one over the
Lie algebra of the diagonal torus (`TauCeti.map_lieSubalgebraOfSubgroup_unitaryTorus`), with roots
`α_(a b)(i diag(θ)) = θ_a - θ_b`, `a < b`. The form `B` identifies `i diag(s)` with `ν_s`
(`TauCeti.reTraceForm_unitaryTorusLieMap`). The Weyl group element with coordinate permutation `σ`
sends `i diag(s)` to `i diag(s ∘ σ⁻¹)`
(`TauCeti.unitaryAdjointRepresentation_permutationUnitary_unitaryTorusLieMap`). Finally, for the
regular element `X = i diag(0, -1, …, -(n - 1))`, the roots with `α(p) α(X) > 0` at
`p = i diag(θ)` are those of the pairs inverted by `θ`, so the Morse index of the height of `X` at
`p` is `2 N(θ)`.

## Main results

All declarations are in the namespace `TauCeti`.

* `bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_two_mul_eq_ncard`:
  `b_{2j}(O_s)` counts the rearrangements of `s` inverting `j` pairs.
* `prod_mul_bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_eq_ncard`:
  `(∏_a m_a!) b_j(O_s) = #{σ | 2 N(s ∘ σ) = j}`.
* `prod_smul_sum_monomial_bettiNumber_unitaryTorusDualInclusion_comp_eq_sum_X_pow`:
  the Poincaré polynomial of `O_s`.
* `bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_of_injective`,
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

section TraceForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- The trace form `Re tr(X Yᴴ)` of `𝔲(n)`, read on the Lie algebra of the Lie group `U(n)`. -/
private abbrev groupTraceForm :
    LinearMap.BilinForm ℝ
      (GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))) :=
  (unitaryLieAlgebra ι).reTraceForm.compl₁₂
    (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap
    (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap

private theorem isInvariantForm_groupTraceForm :
    Representation.IsInvariantForm
      (Lie.adjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ)))
      (groupTraceForm ι) :=
  Representation.isInvariantForm_iff_isIsometry.mpr fun U ↦
    BilinForm.isIsometry_iff.mpr fun x y ↦ by
      simp only [groupTraceForm, LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap,
        LieEquiv.coe_toLinearEquiv, unitaryLieAlgebraEquiv_adjointRepresentation]
      exact (isIsometry_reTraceForm_unitaryAdjointRepresentation U).apply _ _

private theorem separatingLeft_groupTraceForm : (groupTraceForm ι).SeparatingLeft := by
  intro x hx
  by_contra h
  have h' : unitaryLieAlgebraEquiv ι x ≠ 0 := by simpa using h
  exact ((unitaryLieAlgebra ι).posDef_reTraceForm _ h').ne' (by simpa using hx x)

variable (ι) in
/-- The Lie algebra of the diagonal torus, read on the Lie algebra of `U(n)`. -/
private abbrev groupTorusLie :
    Submodule ℝ (GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))) :=
  (unitaryTorusLieSubspace ι).map (unitaryLieAlgebraEquiv ι).symm.toLinearEquiv.toLinearMap

/-- The point `i diag(θ)` of the Lie algebra of the diagonal torus. -/
private def groupTorusPoint (θ : ι → ℝ) : groupTorusLie ι :=
  ⟨(unitaryLieAlgebraEquiv ι).symm (unitaryTorusLieMap ι θ),
    Submodule.mem_map_of_mem (LinearMap.mem_range_self _ θ)⟩

private theorem coe_groupTorusPoint (θ : ι → ℝ) :
    (groupTorusPoint θ :
        GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))) =
      (unitaryLieAlgebraEquiv ι).symm (unitaryTorusLieMap ι θ) :=
  (rfl)

private theorem groupTorusPoint_injective :
    Function.Injective (groupTorusPoint (ι := ι)) := fun _ _ h ↦
  unitaryTorusLieMap_injective ((unitaryLieAlgebraEquiv ι).symm.injective (congrArg Subtype.val h))

/-- The root `α_(j k)` on the Lie algebra of the diagonal torus of `U(n)`. -/
private def groupRoot (j k : ι) : Dual ℝ (groupTorusLie ι) :=
  unitaryRoot j k ∘ₗ ((unitaryLieAlgebraEquiv ι).symm.toLinearEquiv.submoduleMap
    (unitaryTorusLieSubspace ι)).symm.toLinearMap

private theorem groupRoot_groupTorusPoint (j k : ι) (θ : ι → ℝ) :
    groupRoot j k (groupTorusPoint θ) = θ j - θ k := by
  have : ((unitaryLieAlgebraEquiv ι).symm.toLinearEquiv.submoduleMap
      (unitaryTorusLieSubspace ι)).symm (groupTorusPoint θ) =
      ⟨unitaryTorusLieMap ι θ, LinearMap.mem_range_self _ θ⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (by simp [coe_groupTorusPoint])
  rw [groupRoot, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this, unitaryRoot_mk]

private theorem exists_isRootPlaneDecomposition_groupTraceForm [LinearOrder ι] :
    ∃ (F : {p : ι × ι // p.1 < p.2} → Submodule ℝ
        (GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))))
      (J : ∀ p, Module.End ℝ (F p)),
      IsRootPlaneDecomposition (groupTraceForm ι) (groupTorusLie ι)
        (fun p ↦ groupRoot p.val.1 p.val.2) F J ∧ ∀ p, finrank ℝ (F p) = 2 := by
  refine ⟨_, _, isRootPlaneDecomposition_unitaryLieAlgebra.map (unitaryLieAlgebraEquiv ι).symm
    fun x y ↦ by simp [groupTraceForm], fun p ↦ ?_⟩
  rw [LinearEquiv.finrank_map_eq]
  exact finrank_range_unitaryRootVector p.property.ne

end TraceForm

section Fin

variable {n : ℕ}

private theorem weylOrbitPoint_eq_groupTorusPoint (s : Fin n → ℝ)
    (w : (unitaryTorus (Fin n)).normalizerQuotient) :
    Lie.weylOrbitPoint map_lieSubalgebraOfSubgroup_unitaryTorus.symm
        ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩ w =
      groupTorusPoint (s ∘ ⇑(unitaryTorusNormalizerQuotientMulEquivPerm w)⁻¹) := by
  obtain ⟨σ, rfl⟩ := unitaryTorusNormalizerQuotientMulEquivPerm.symm.surjective w
  rw [MulEquiv.apply_symm_apply, unitaryTorusNormalizerQuotientMulEquivPerm_symm_apply,
    Subgroup.normalizerQuotientMk_apply]
  refine Subtype.ext ?_
  rw [Lie.coe_weylOrbitPoint, coe_groupTorusPoint, Subgroup.coe_weylAdjointRepresentation_mk_apply,
    Lie.leftInvariantDerivationLieEquivGroupLieAlgebra_Ad, LieEquiv.apply_symm_apply,
    Lie.tangentAd_apply,
    LieEquiv.eq_symm_apply, ← Lie.adjointRepresentation_apply (𝕜 := ℝ),
    unitaryLieAlgebraEquiv_adjointRepresentation, LieEquiv.apply_symm_apply]
  exact unitaryAdjointRepresentation_permutationUnitary_unitaryTorusLieMap σ s

/-- The regular element `X = i diag(0, -1, …, -(n - 1))` of the Lie algebra of the torus. -/
private abbrev regularPoint (n : ℕ) : groupTorusLie (Fin n) :=
  groupTorusPoint fun j : Fin n ↦ -(j : ℝ)

private theorem groupRoot_regularPoint_pos (p : {p : Fin n × Fin n // p.1 < p.2}) :
    0 < groupRoot p.val.1 p.val.2 (regularPoint n) := by
  rw [groupRoot_groupTorusPoint, neg_sub_neg, sub_pos]
  exact_mod_cast p.property

/-- At `i diag(θ)`, the roots `e_j - e_k`, `j < k`, with the sign they have at the regular
element are the pairs inverted by `θ`. -/
private theorem card_filter_groupRoot_mul_pos (θ : Fin n → ℝ) :
    #{p : {p : Fin n × Fin n // p.1 < p.2} |
        0 < groupRoot p.val.1 p.val.2 (groupTorusPoint θ) *
          groupRoot p.val.1 p.val.2 (regularPoint n)} =
      #{p : Fin n × Fin n | p.1 < p.2 ∧ θ p.2 < θ p.1} := by
  refine Finset.card_bij' (fun q _ ↦ q.val) (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2.1⟩)
    (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q _ ↦ rfl) (fun p _ ↦ rfl)
  · rw [Finset.mem_filter] at hq ⊢
    rw [mul_pos_iff_of_pos_right (groupRoot_regularPoint_pos q), groupRoot_groupTorusPoint,
      sub_pos] at hq
    exact ⟨Finset.mem_univ _, q.property, hq.2⟩
  · rw [Finset.mem_filter] at hp ⊢
    rw [mul_pos_iff_of_pos_right (groupRoot_regularPoint_pos ⟨p, hp.2.1⟩),
      groupRoot_groupTorusPoint, sub_pos]
    exact ⟨Finset.mem_univ _, hp.2.2⟩

/-- The trace form identifies `i diag(s)` with the covector `⟨diag(s), ·⟩`, read on the Lie
algebra of `U(n)`. -/
private theorem groupTraceForm_symm_symm_unitaryTorusLieMap (s : Fin n → ℝ) :
    groupTraceForm (Fin n)
        (leftInvariantDerivationLieEquivGroupLieAlgebra
          (I := Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (G := unitary (Matrix (Fin n) (Fin n) ℂ)) BoundarylessManifold.isInteriorPoint
          ((⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩ :
            (Lie.lieSubalgebraOfSubgroup (I := Unitary.model (Matrix (Fin n) (Fin n) ℂ))
              (unitaryTorus (Fin n))).toSubmodule) : LeftInvariantDerivation _ _)) =
      unitaryTorusDualInclusion (Fin n) s ∘ₗ
        (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap := by
  ext ξ
  simp [groupTraceForm, reTraceForm_unitaryTorusLieMap]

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
  obtain ⟨F, J, hD, hF⟩ := exists_isRootPlaneDecomposition_groupTraceForm (ι := Fin n)
  have h := hD.bettiNumber_quotient_stabilizer_coadjointRepresentation_two_mul_eq_ncard k
    isMaximalTorus_unitaryTorus isInvariantForm_groupTraceForm separatingLeft_groupTraceForm hF
    map_lieSubalgebraOfSubgroup_unitaryTorus.symm
    ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩
    (fun p ↦ (groupRoot_regularPoint_pos p).ne') j
  rw [groupTraceForm_symm_symm_unitaryTorusLieMap] at h
  rw [h, ← Set.ncard_image_of_injective _ groupTorusPoint_injective]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨⟨w, rfl⟩, hp⟩
    rw [weylOrbitPoint_eq_groupTorusPoint, card_filter_groupRoot_mul_pos] at hp
    rw [weylOrbitPoint_eq_groupTorusPoint]
    exact ⟨_, ⟨⟨_, rfl⟩, hp⟩, rfl⟩
  · rintro ⟨θ, ⟨⟨σ, rfl⟩, hθ⟩, rfl⟩
    obtain ⟨w, hw⟩ := unitaryTorusNormalizerQuotientMulEquivPerm.surjective σ⁻¹
    refine ⟨⟨w, by rw [weylOrbitPoint_eq_groupTorusPoint, hw, inv_inv]⟩, ?_⟩
    rwa [card_filter_groupRoot_mul_pos]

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
  obtain ⟨F, J, hD, hF⟩ := exists_isRootPlaneDecomposition_groupTraceForm (ι := Fin n)
  have h :=
    hD.card_stabilizer_mul_bettiNumber_quotient_stabilizer_coadjointRepresentation_eq_ncard k
      isMaximalTorus_unitaryTorus isInvariantForm_groupTraceForm separatingLeft_groupTraceForm hF
      map_lieSubalgebraOfSubgroup_unitaryTorus.symm
      ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩
      (fun p ↦ (groupRoot_regularPoint_pos p).ne') j
  rw [groupTraceForm_symm_symm_unitaryTorusLieMap,
    natCard_stabilizer_weylAdjointRepresentation_unitaryTorus] at h
  -- Reindex the Weyl group by `w ↦ σ = w⁻¹`, read in the symmetric group.
  let E := unitaryTorusNormalizerQuotientMulEquivPerm.toEquiv.trans (Equiv.inv (Equiv.Perm (Fin n)))
  rw [h, ← Set.ncard_image_of_injective _ E.injective]
  congr 1
  ext σ
  simp only [Set.mem_image, Set.mem_ofPred_eq, weylOrbitPoint_eq_groupTorusPoint,
    card_filter_groupRoot_mul_pos]
  refine ⟨?_, fun hσ ↦ ⟨E.symm σ, ?_, E.apply_symm_apply σ⟩⟩
  · rintro ⟨w, hw, rfl⟩
    simpa [E] using hw
  · have hE : (unitaryTorusNormalizerQuotientMulEquivPerm (E.symm σ))⁻¹ = σ :=
      E.apply_symm_apply σ
    rwa [hE]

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
  obtain ⟨F, J, hD, hF⟩ := exists_isRootPlaneDecomposition_groupTraceForm (ι := Fin n)
  -- Reindex the Weyl group by `w ↦ σ = w⁻¹`, read in the symmetric group.
  let E := unitaryTorusNormalizerQuotientMulEquivPerm.toEquiv.trans (Equiv.inv (Equiv.Perm (Fin n)))
  let : Fintype (unitaryTorus (Fin n)).normalizerQuotient := Fintype.ofEquiv _ E.symm
  have h := hD.card_stabilizer_smul_sum_monomial_bettiNumber_eq_sum_X_pow k
    isMaximalTorus_unitaryTorus isInvariantForm_groupTraceForm separatingLeft_groupTraceForm hF
    map_lieSubalgebraOfSubgroup_unitaryTorus.symm
    ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩
    (fun p ↦ (groupRoot_regularPoint_pos p).ne')
  rw [groupTraceForm_symm_symm_unitaryTorusLieMap,
    natCard_stabilizer_weylAdjointRepresentation_unitaryTorus] at h
  rw [h]
  exact Fintype.sum_equiv E _ _ fun w ↦ by
    rw [weylOrbitPoint_eq_groupTorusPoint, card_filter_groupRoot_mul_pos]
    simp [E]

/-- An injective `s` takes each of its values once, so the product of the factorials of the
multiplicities, the order of the Weyl stabilizer of `i diag(s)`, is `1`. -/
private theorem prod_factorial_card_eq_one_of_injective {s : Fin n → ℝ}
    (hs : Function.Injective s) :
    ∏ a ∈ Finset.univ.image s, (Fintype.card {i // s i = a}).factorial = 1 := by
  rw [← natCard_stabilizer_weylAdjointRepresentation_unitaryTorus,
    stabilizer_weylAdjointRepresentation_unitaryTorus_eq_bot hs, Subgroup.card_bot]

/-- For injective `s`, sorted by the permutation `τ = Tuple.sort s`, the pairs inverted by `s ∘ σ`
are the inversions of `τ⁻¹ σ`, whose number is its Coxeter length. -/
private theorem card_filter_lt_and_comp_lt_eq_length {s : Fin n → ℝ} (hs : Function.Injective s)
    (σ : Equiv.Perm (Fin n)) :
    #{p : Fin n × Fin n | p.1 < p.2 ∧ s (σ p.2) < s (σ p.1)} =
      (permCoxeterSystem n).length ((Tuple.sort s)⁻¹ * σ) := by
  have hmono : StrictMono (s ∘ Tuple.sort s) :=
    (Tuple.monotone_sort s).strictMono_of_injective (hs.comp (Tuple.sort s).injective)
  rw [permCoxeterSystem_length_eq_card_inversion]
  refine congrArg Finset.card (Finset.filter_congr fun p _ ↦ and_congr_right fun _ ↦ ?_)
  rw [← hmono.lt_iff_lt]
  simp

/-- **Betti numbers of the full flag manifold of `U(n)`.** For `s ∈ ℝⁿ` with distinct entries,
the coadjoint orbit of `U(n)` through `⟨diag(s), ·⟩` is the full flag manifold `U(n) / T`, and its
Betti number `b_j(U(n) / T; k)` is the number of permutations whose Coxeter length, the number of
inversions, is `j / 2`; there are none for odd `j`. -/
theorem bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_of_injective
    (k : Type) [DivisionRing k] {s : Fin n → ℝ} (hs : Function.Injective s) (j : ℕ) :
    bettiNumber k (unitary (Matrix (Fin n) (Fin n) ℂ) ⧸
        (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
          (unitaryTorusDualInclusion (Fin n) s ∘ₗ
            (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)) j =
      {σ : Equiv.Perm (Fin n) | 2 * (permCoxeterSystem n).length σ = j}.ncard := by
  have h :=
    prod_mul_bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_eq_ncard k s j
  rw [prod_factorial_card_eq_one_of_injective hs, one_mul] at h
  -- Left multiplication by the sorting permutation matches the two sets.
  rw [h, ← Set.ncard_image_of_injective _ (mul_right_injective (Tuple.sort s)⁻¹)]
  congr 1
  ext ρ
  simp only [Set.mem_image, Set.mem_ofPred_eq, card_filter_lt_and_comp_lt_eq_length hs]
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
  rw [bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_of_injective k hs,
    finsetSum_coeff, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp only [coeff_X_pow, eq_comm]

/-- The Coxeter lengths of the six permutations of three letters are `0, 1, 1, 2, 2, 3`. -/
private theorem sum_X_pow_two_mul_length_fin_three :
    ∑ σ : Equiv.Perm (Fin 3), (X : ℕ[X]) ^ (2 * (permCoxeterSystem 3).length σ) =
      1 + 2 * X ^ 2 + 2 * X ^ 4 + X ^ 6 := by
  simp only [permCoxeterSystem_length_eq_card_inversion]
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 3))).val.map (fun σ ↦ 2 *
      (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card) =
      {0, 2, 2, 4, 4, 6} := by
    decide
  have h' := congrArg (fun M ↦ (M.map fun m ↦ (X : ℕ[X]) ^ m).sum) h
  simp only [Multiset.map_map, Function.comp_def] at h'
  rw [Finset.sum_eq_multiset_sum, h']
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, pow_zero]
  ring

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
  rw [bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_eq_coeff_of_injective k hs,
    sum_X_pow_two_mul_length_fin_three]

/-- The pairs `a < b` inverted by the indicator `E_l` of `l` are the pairs `(l, b)`, `l < b`. -/
private theorem card_filter_lt_and_single_lt (l : Fin n) :
    #{p : Fin n × Fin n | p.1 < p.2 ∧ (Pi.single l 1 : Fin n → ℝ) p.2 <
        (Pi.single l 1 : Fin n → ℝ) p.1} = n - 1 - l := by
  rw [← Fin.card_Ioi]
  have hcount (p : Fin n × Fin n) :
      (p.1 < p.2 ∧ (Pi.single l 1 : Fin n → ℝ) p.2 < (Pi.single l 1 : Fin n → ℝ) p.1) ↔
        p.1 = l ∧ l < p.2 := by
    by_cases h₁ : p.1 = l
    · subst h₁
      by_cases h₂ : p.2 = p.1
      · simp [h₂]
      · simp [h₂]
    · by_cases h₂ : p.2 = l <;> simp [h₁, h₂]
  rw [Finset.filter_congr fun p _ ↦ hcount p]
  refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p hp q hq hpq ↦ ?_) fun b hb ↦ ?_
  · rw [Finset.mem_filter] at hp
    exact Finset.mem_Ioi.mpr hp.2.2
  · rw [Finset.mem_filter] at hp hq
    exact Prod.ext (hp.2.1.trans hq.2.1.symm) hpq
  · exact ⟨(l, b), by simpa using Finset.mem_Ioi.mp hb, rfl⟩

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
        exact ⟨_, by rwa [card_filter_lt_and_single_lt] at hθ, rfl⟩
      · rintro ⟨l, hl, rfl⟩
        exact ⟨⟨Equiv.swap i l, by rw [Equiv.symm_swap, Equiv.swap_apply_left]⟩,
          by rw [card_filter_lt_and_single_lt, hl]⟩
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
