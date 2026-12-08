/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary.Betti
public import TauCeti.Geometry.Symplectic.Coadjoint.Height.Perfect
public import TauCeti.Geometry.Symplectic.Coadjoint.Height.RootPlane
import TauCeti.Analysis.CStarAlgebra.Basic

/-!
# Morse indices of heights on the coadjoint orbits of `U(n)`

Let `U(n) = unitary (Matrix ι ι ℂ)`, for a finite linearly ordered index type `ι`, and read
covectors on the Lie algebra of `U(n)` through `TauCeti.unitaryLieAlgebraEquiv`. Write
`ν_θ = ⟨diag(θ), ·⟩` for the diagonal covector of `θ : ι → ℝ`
(`TauCeti.unitaryTorusDualInclusion`), and `f_x = ⟨μ, X⟩` for the height of
`X = i diag(x)` (`TauCeti.unitaryGroupTorusPoint`) on a coadjoint orbit `O = U(n) ⧸ U(n)_ν`, with
orbit map `μ`. This file computes the Morse data of these heights as statements about the orbit
manifold, by specializing the root-plane computations for compact Lie groups
(`TauCeti.Geometry.Symplectic.Coadjoint.Height.RootPlane`) to the root-plane decomposition of the
Lie algebra of `U(n)` for the trace form (`TauCeti.isRootPlaneDecomposition_unitaryGroupTraceForm`),
whose roots are `α_(a b)(i diag(θ)) = θ_a - θ_b` for `a < b`.

* **The index formula.** At a point `y` of any coadjoint orbit with `μ y = ν_θ`, the Morse index of
  `f_x` is `2 #{a < b | (θ_a - θ_b) (x_a - x_b) > 0}`, for every `x`
  (`TauCeti.manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_two_mul_card`).
* **Regular heights.** If `x` has distinct entries, the critical points of `f_x` are exactly the
  points lying over diagonal covectors
  (`TauCeti.criticalPoints_orbitMap_unitaryGroupTorusPoint`), and `f_x` is a Morse function on every
  coadjoint orbit (`TauCeti.isMorse_orbitMap_unitaryGroupTorusPoint`).
* **The diagonal covectors of an orbit.** For `ι = Fin n`, the orbit of `ν_s` contains `ν_θ`
  exactly when `θ = s ∘ σ` is a rearrangement of `s`
  (`TauCeti.exists_orbitMap_unitaryTorusDualInclusion_comp_eq_iff`). So the critical points of a
  regular height on the orbit of `ν_s` are the points over the rearrangements of `s`
  (`TauCeti.mem_criticalPoints_orbitMap_unitaryGroupTorusPoint_iff`).
* **The full flag manifold.** For `s` and `x` strictly increasing, the index of `f_x` at the
  point over `s ∘ σ` is `n (n - 1) - 2 ℓ(σ)`, the dimension of `U(n) / T` minus twice the Coxeter
  length of `σ`
  (`TauCeti.manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_add_two_mul_length_of_strictMono`),
  and for `x` strictly decreasing it is `2 ℓ(σ)`
  (`TauCeti.manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_two_mul_length_of_strictAnti`).
  For every regular `s` and `x`, the number of critical points of index `j` is the number of
  permutations with `2 ℓ(σ) = j`
  (`TauCeti.ncard_setOf_manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_of_injective`); for
  `U(3)` the indices are `6, 4, 4, 2, 2, 0`, counted by `1 + 2 t² + 2 t⁴ + t⁶`
  (`TauCeti.ncard_setOf_manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_fin_three`).
* **Projective space.** At the point over the rank-one projector `ν_(E_l)` the index of `f_x` is
  `2 #{k | x_k < x_l}`
  (`TauCeti.manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_two_mul_card_single`). On the
  orbit `ℂPⁿ⁻¹` of `ν_(E_i)`, a regular height has exactly one critical point of each index
  `0, 2, …, 2n - 2`
  (`TauCeti.ncard_setOf_manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_single`).

All indices are those of Tau Ceti's intrinsic `TauCeti.manifoldMorseIndex` on the orbit manifold.
The counts of critical points by index use that heights on coadjoint orbits are perfect Morse
functions (`Module.Dual.bettiNumber_quotient_stabilizer_coadjointRepresentation_eq_ncard`) and the
Betti numbers of the orbits of `U(n)` in `TauCeti.Geometry.Symplectic.Coadjoint.Unitary.Betti`.

## References

* R. Bott, *An application of the Morse theory to the topology of Lie-groups*, Bull. Soc. Math.
  France 84 (1956), 251–281, Proposition 11.4 and Theorem III.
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

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {ν : Dual ℝ (GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ)))}

/-- **The Morse index of a height on a coadjoint orbit of `U(n)`.** Let `y` be a point of a
coadjoint orbit of `U(n)` lying over the diagonal covector `⟨diag(θ), ·⟩`. For every `x`, the
Morse index of the height `f_x = ⟨·, i diag(x)⟩` at `y` is twice the number of pairs `a < b` with
`(θ_a - θ_b) (x_a - x_b) > 0`. -/
theorem manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_two_mul_card
    {y : unitary (Matrix ι ι ℂ) ⧸ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
      (unitary (Matrix ι ι ℂ))).stabilizer ν} {θ : ι → ℝ}
    (hy : (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
      (unitary (Matrix ι ι ℂ))).orbitMap ν y =
        unitaryTorusDualInclusion ι θ ∘ₗ (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap)
    (x : ι → ℝ) :
    manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix ι ι ℂ))
          ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
            (unitary (Matrix ι ι ℂ))).stabilizer ν))
        (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
          (unitary (Matrix ι ι ℂ))).orbitMap ν y (unitaryGroupTorusPoint x)) y =
      2 * #{p : ι × ι | p.1 < p.2 ∧ 0 < (θ p.1 - θ p.2) * (x p.1 - x p.2)} := by
  rw [← unitaryGroupTraceForm_unitaryGroupTorusPoint] at hy
  rw [isRootPlaneDecomposition_unitaryGroupTraceForm
      |>.manifoldMorseIndex_orbitMap_coadjointRepresentation_apply_eq_two_mul_card
      (Lie.lieInvariant_of_isInvariantForm_adjointRepresentation
        isInvariantForm_unitaryGroupTraceForm)
      (fun p ↦ finrank_unitaryGroupRootPlane p.property.ne) hy,
    card_filter_unitaryGroupRoot_mul_pos]

/-- A height `f_x` with `x` injective is regular: no root of `U(n)` vanishes at `i diag(x)`. -/
private theorem unitaryGroupRoot_unitaryGroupTorusPoint_ne_zero {x : ι → ℝ}
    (hx : Function.Injective x) (p : {p : ι × ι // p.1 < p.2}) :
    unitaryGroupRoot p.val.1 p.val.2 (unitaryGroupTorusPoint x) ≠ 0 := by
  rw [unitaryGroupRoot_unitaryGroupTorusPoint, sub_ne_zero]
  exact hx.ne p.property.ne

/-- **The critical points of a regular height on a coadjoint orbit of `U(n)`.** If `x` has distinct
entries, the critical points of the height `f_x = ⟨·, i diag(x)⟩` on a coadjoint orbit of `U(n)`
are the points lying over diagonal covectors `⟨diag(θ), ·⟩`. -/
theorem criticalPoints_orbitMap_unitaryGroupTorusPoint {x : ι → ℝ} (hx : Function.Injective x) :
    criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix ι ι ℂ))
          ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
            (unitary (Matrix ι ι ℂ))).stabilizer ν))
        (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
          (unitary (Matrix ι ι ℂ))).orbitMap ν y (unitaryGroupTorusPoint x)) =
      {y | ∃ θ : ι → ℝ, (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
        (unitary (Matrix ι ι ℂ))).orbitMap ν y =
          unitaryTorusDualInclusion ι θ ∘ₗ
            (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap} := by
  rw [isRootPlaneDecomposition_unitaryGroupTraceForm
      |>.criticalPoints_eq_preimage_orbitMap_coadjointRepresentation
      (Lie.lieInvariant_of_isInvariantForm_adjointRepresentation
        isInvariantForm_unitaryGroupTraceForm)
      separatingLeft_unitaryGroupTraceForm (unitaryGroupRoot_unitaryGroupTorusPoint_ne_zero hx)]
  ext y
  simp only [Set.mem_preimage, Set.mem_image, SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq, hy⟩
    obtain ⟨θ, hθ⟩ := unitaryGroupTorusPoint_surjective (⟨q, hq⟩ : unitaryGroupTorusLieSubspace ι)
    refine ⟨θ, hy ▸ ?_⟩
    rw [← unitaryGroupTraceForm_unitaryGroupTorusPoint, hθ]
  · rintro ⟨θ, hy⟩
    exact ⟨_, (unitaryGroupTorusPoint θ).property,
      hy ▸ unitaryGroupTraceForm_unitaryGroupTorusPoint θ⟩

/-- **Regular heights on coadjoint orbits of `U(n)` are Morse functions.** If `x` has distinct
entries, the height `f_x = ⟨·, i diag(x)⟩` is a Morse function on every coadjoint orbit of
`U(n)`. -/
theorem isMorse_orbitMap_unitaryGroupTorusPoint {x : ι → ℝ} (hx : Function.Injective x) :
    IsMorse
      𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix ι ι ℂ))
        ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
          (unitary (Matrix ι ι ℂ))).stabilizer ν))
      fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
        (unitary (Matrix ι ι ℂ))).orbitMap ν y (unitaryGroupTorusPoint x) :=
  isRootPlaneDecomposition_unitaryGroupTraceForm.isMorse_orbitMap_coadjointRepresentation_apply
    (Lie.lieInvariant_of_isInvariantForm_adjointRepresentation
      isInvariantForm_unitaryGroupTraceForm)
    separatingLeft_unitaryGroupTraceForm (unitaryGroupRoot_unitaryGroupTorusPoint_ne_zero hx)

omit [Fintype ι] in
/-- A pair `a < b` is ordered the same way by the indicator `E_l` and by `x` exactly when it is
`(l, b)` with `x_b < x_l` or `(a, l)` with `x_a < x_l`. -/
private theorem lt_and_single_mul_pos_iff (x : ι → ℝ) {l a b : ι} :
    a < b ∧ 0 < ((Pi.single l 1 : ι → ℝ) a - (Pi.single l 1 : ι → ℝ) b) * (x a - x b) ↔
      a < b ∧ (a = l ∧ x b < x l ∨ b = l ∧ x a < x l) := by
  by_cases ha : a = l <;> by_cases hb : b = l
  · simp [ha, hb]
  all_goals simp [ha, hb]

/-- The pairs `a < b` on which the indicator `E_l` and `x` are ordered the same way are the pairs
`{k, l}` with `x_k < x_l`. -/
private theorem card_filter_lt_and_single_mul_pos (x : ι → ℝ) (l : ι) :
    #{p : ι × ι | p.1 < p.2 ∧
        0 < ((Pi.single l 1 : ι → ℝ) p.1 - (Pi.single l 1 : ι → ℝ) p.2) * (x p.1 - x p.2)} =
      #{k | x k < x l} := by
  -- Send a pair to its entry other than `l`, and `k` back to the pair `{k, l}` in order.
  refine Finset.card_bij' (fun p _ ↦ if p.1 = l then p.2 else p.1)
    (fun k _ ↦ if l < k then (l, k) else (k, l)) (fun p hp ↦ ?_) (fun k hk ↦ ?_)
    (fun p hp ↦ ?_) (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_and_single_mul_pos_iff] at hp ⊢
    obtain ⟨hlt, ⟨h₁, h⟩ | ⟨h₂, h⟩⟩ := hp
    · simpa [h₁] using h
    · simpa [show p.1 ≠ l from h₂ ▸ hlt.ne] using h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_and_single_mul_pos_iff] at hk ⊢
    have hkl : k ≠ l := by
      rintro rfl
      exact lt_irrefl _ hk
    split_ifs with h
    · exact ⟨h, Or.inl ⟨rfl, hk⟩⟩
    · exact ⟨lt_of_le_of_ne (not_lt.mp h) hkl, Or.inr ⟨rfl, hk⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_and_single_mul_pos_iff] at hp
    obtain ⟨hlt, ⟨h₁, -⟩ | ⟨h₂, -⟩⟩ := hp
    · have h : l < p.2 := h₁ ▸ hlt
      ext <;> simp [h₁, h]
    · have h₁ : p.1 ≠ l := h₂ ▸ hlt.ne
      have h : ¬l < p.1 := not_lt.mpr (h₂ ▸ hlt).le
      ext <;> simp [h₁, h, h₂]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hkl : k ≠ l := by
      rintro rfl
      exact lt_irrefl _ hk
    by_cases h : l < k <;> simp [h, hkl]

/-- **The Morse index of a height at a point over a rank-one projector.** At a point of a coadjoint
orbit of `U(n)` lying over the covector `⟨E_(l l), ·⟩` of the diagonal projector `E_(l l)`, such as
a critical point of a height on the orbit `ℂPⁿ⁻¹` of `⟨E_(i i), ·⟩`, the Morse index of the height
`f_x = ⟨·, i diag(x)⟩` is twice the number of `k` with `x_k < x_l`. -/
theorem manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_two_mul_card_single
    {y : unitary (Matrix ι ι ℂ) ⧸ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
      (unitary (Matrix ι ι ℂ))).stabilizer ν} {l : ι}
    (hy : (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
      (unitary (Matrix ι ι ℂ))).orbitMap ν y =
        unitaryTorusDualInclusion ι (Pi.single l 1) ∘ₗ
          (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap)
    (x : ι → ℝ) :
    manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix ι ι ℂ))
          ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
            (unitary (Matrix ι ι ℂ))).stabilizer ν))
        (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
          (unitary (Matrix ι ι ℂ))).orbitMap ν y (unitaryGroupTorusPoint x)) y =
      2 * #{k | x k < x l} := by
  rw [manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_two_mul_card hy,
    card_filter_lt_and_single_mul_pos]

end General

section Fin

variable {n : ℕ}

/-- **The diagonal covectors of a coadjoint orbit of `U(n)`.** The coadjoint orbit of `U(n)`
through `⟨diag(s), ·⟩` contains the diagonal covector `⟨diag(θ), ·⟩` exactly when `θ = s ∘ σ` is
a rearrangement of `s`. -/
theorem exists_orbitMap_unitaryTorusDualInclusion_comp_eq_iff (s θ : Fin n → ℝ) :
    (∃ y, (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
        (unitary (Matrix (Fin n) (Fin n) ℂ))).orbitMap
          (unitaryTorusDualInclusion (Fin n) s ∘ₗ
            (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap) y =
        unitaryTorusDualInclusion (Fin n) θ ∘ₗ
          (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap) ↔
      ∃ σ : Equiv.Perm (Fin n), θ = s ∘ σ := by
  have h := Lie.orbitRel_coadjointRepresentation_iff_mem_range_weylOrbitPoint
    isMaximalTorus_unitaryTorus isInvariantForm_unitaryGroupTraceForm
    separatingLeft_unitaryGroupTraceForm unitaryGroupTorusLieSubspace_eq_map_lieSubalgebraOfSubgroup
    (unitaryTorusLieSubalgebraPoint s) (unitaryGroupTorusPoint θ)
  rw [unitaryGroupTraceForm_unitaryTorusLieSubalgebraPoint,
    unitaryGroupTraceForm_unitaryGroupTorusPoint] at h
  rw [← Set.mem_range, Representation.range_orbitMap]
  refine (Iff.trans ?_ h).trans ?_
  · -- The orbit relation is symmetric.
    refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
    · obtain ⟨g, hg⟩ := Set.mem_range.mp hg
      exact (Representation.orbitRel _).iseqv.symm ((Representation.orbitRel_apply _).mpr ⟨g, hg⟩)
    · obtain ⟨g, hg⟩ := (Representation.orbitRel_apply _).mp
        ((Representation.orbitRel _).iseqv.symm hg)
      exact Set.mem_range.mpr ⟨g, hg⟩
  · -- The Weyl orbit points of `i diag(s)` are the `i diag(s ∘ σ)`.
    simp only [Set.mem_range, weylOrbitPoint_eq_unitaryGroupTorusPoint,
      unitaryGroupTorusPoint_injective.eq_iff]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨_, hw.symm⟩
    · rintro ⟨σ, rfl⟩
      obtain ⟨w, hw⟩ := unitaryTorusNormalizerQuotientMulEquivPerm.surjective σ⁻¹
      exact ⟨w, by rw [hw, inv_inv]⟩

/-- **The critical points of a regular height on a coadjoint orbit of `U(n)`.** If `x` has distinct
entries, a point `y` of the coadjoint orbit of `U(n)` through `⟨diag(s), ·⟩` is a critical point of
the height `f_x = ⟨·, i diag(x)⟩` exactly when it lies over `⟨diag(s ∘ σ), ·⟩` for a permutation
`σ`. -/
theorem mem_criticalPoints_orbitMap_unitaryGroupTorusPoint_iff (s : Fin n → ℝ) {x : Fin n → ℝ}
    (hx : Function.Injective x)
    (y : unitary (Matrix (Fin n) (Fin n) ℂ) ⧸
      (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
        (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
        (unitaryTorusDualInclusion (Fin n) s ∘ₗ
          (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)) :
    y ∈ criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
            (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
            (unitaryTorusDualInclusion (Fin n) s ∘ₗ
              (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)))
        (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (unitary (Matrix (Fin n) (Fin n) ℂ))).orbitMap
            (unitaryTorusDualInclusion (Fin n) s ∘ₗ
              (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap) y
            (unitaryGroupTorusPoint x)) ↔
      ∃ σ : Equiv.Perm (Fin n),
        (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (unitary (Matrix (Fin n) (Fin n) ℂ))).orbitMap
            (unitaryTorusDualInclusion (Fin n) s ∘ₗ
              (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap) y =
          unitaryTorusDualInclusion (Fin n) (s ∘ σ) ∘ₗ
            (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap := by
  rw [criticalPoints_orbitMap_unitaryGroupTorusPoint hx, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨θ, hy⟩
    obtain ⟨σ, rfl⟩ := (exists_orbitMap_unitaryTorusDualInclusion_comp_eq_iff s θ).mp ⟨y, hy⟩
    exact ⟨σ, hy⟩
  · rintro ⟨σ, hy⟩
    exact ⟨_, hy⟩

/-- **Morse indices on the full flag manifold of `U(n)`, decreasing height.** Let `s` and `x` be
strictly increasing and strictly decreasing respectively. On the full flag manifold `U(n) / T`,
the coadjoint orbit of `U(n)` through `⟨diag(s), ·⟩`, the Morse index of the height
`f_x = ⟨·, i diag(x)⟩` at the critical point over `⟨diag(s ∘ σ), ·⟩` is twice the Coxeter length
`ℓ(σ)` of `σ`. -/
theorem manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_two_mul_length_of_strictAnti
    {ν : Dual ℝ (GroupLieAlgebra (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
      (unitary (Matrix (Fin n) (Fin n) ℂ)))} {s x : Fin n → ℝ} (hs : StrictMono s)
    (hx : StrictAnti x) {σ : Equiv.Perm (Fin n)}
    {y : unitary (Matrix (Fin n) (Fin n) ℂ) ⧸
      (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
        (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer ν}
    (hy : (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
      (unitary (Matrix (Fin n) (Fin n) ℂ))).orbitMap ν y =
        unitaryTorusDualInclusion (Fin n) (s ∘ σ) ∘ₗ
          (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap) :
    manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
            (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer ν))
        (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (unitary (Matrix (Fin n) (Fin n) ℂ))).orbitMap ν y (unitaryGroupTorusPoint x)) y =
      2 * (permCoxeterSystem n).length σ := by
  rw [manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_two_mul_card hy,
    permCoxeterSystem_length_eq_card_inversion]
  -- For `a < b`, `x_a - x_b > 0`, so the sign condition says that `σ` inverts `a, b`.
  congr 2
  refine Finset.filter_congr fun p _ ↦ and_congr_right fun hp ↦ ?_
  rw [mul_pos_iff_of_pos_right (sub_pos.mpr (hx hp)), Function.comp_apply, Function.comp_apply,
    sub_pos, hs.lt_iff_lt]

/-- **Morse indices on the full flag manifold of `U(n)`, increasing height.** Let `s` and `x` be
strictly increasing. On the full flag manifold `U(n) / T`, the coadjoint orbit of `U(n)` through
`⟨diag(s), ·⟩`, of dimension `n (n - 1)`, the Morse index of the height `f_x = ⟨·, i diag(x)⟩` at
the critical point over `⟨diag(s ∘ σ), ·⟩` is `n (n - 1) - 2 ℓ(σ)`, where `ℓ(σ)` is the Coxeter
length of `σ`. -/
theorem manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_add_two_mul_length_of_strictMono
    {ν : Dual ℝ (GroupLieAlgebra (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
      (unitary (Matrix (Fin n) (Fin n) ℂ)))} {s x : Fin n → ℝ} (hs : StrictMono s)
    (hx : StrictMono x) {σ : Equiv.Perm (Fin n)}
    {y : unitary (Matrix (Fin n) (Fin n) ℂ) ⧸
      (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
        (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer ν}
    (hy : (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
      (unitary (Matrix (Fin n) (Fin n) ℂ))).orbitMap ν y =
        unitaryTorusDualInclusion (Fin n) (s ∘ σ) ∘ₗ
          (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap) :
    manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
            (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer ν))
        (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (unitary (Matrix (Fin n) (Fin n) ℂ))).orbitMap ν y (unitaryGroupTorusPoint x)) y +
        2 * (permCoxeterSystem n).length σ =
      n * (n - 1) := by
  rw [manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_two_mul_card hy,
    permCoxeterSystem_length_eq_card_inversion, ← mul_add]
  -- For `a < b`, `x_a - x_b < 0`, so the sign condition says that `σ` does not invert `a, b`; the
  -- pairs that `σ` keeps in order and those it inverts make up all `n.choose 2` pairs `a < b`.
  have hfilter : (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ 0 < ((s ∘ σ) p.1 - (s ∘ σ) p.2) * (x p.1 - x p.2)) =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).filter
        fun p ↦ ¬ σ p.2 < σ p.1 := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun p _ ↦ and_congr_right fun hp ↦ ?_
    rw [← neg_mul_neg, mul_pos_iff_of_pos_right (neg_pos.mpr (sub_neg.mpr (hx hp))), neg_pos,
      Function.comp_apply, Function.comp_apply, sub_neg, hs.lt_iff_lt, not_lt]
    exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (σ.injective.ne hp.ne)⟩
  have hinv : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1) =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).filter fun p ↦ σ p.2 < σ p.1 := by
    rw [Finset.filter_filter]
  rw [hfilter, hinv, add_comm, Finset.card_filter_add_card_filter_not,
    Fintype.card_product_filter_lt, Fintype.card_fin, Nat.choose_two_right,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]

/-- **Critical points of a regular height on the full flag manifold of `U(n)`, by index.** Let
`s` and `x` have distinct entries. On the full flag manifold `U(n) / T`, the coadjoint orbit of
`U(n)` through `⟨diag(s), ·⟩`, the number of critical points of index `j` of the height
`f_x = ⟨·, i diag(x)⟩` is the number of permutations `σ` with `2 ℓ(σ) = j`, where `ℓ` is the
Coxeter length. -/
theorem ncard_setOf_manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_of_injective
    {s x : Fin n → ℝ} (hs : Function.Injective s) (hx : Function.Injective x) (j : ℕ) :
    {y ∈ criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
            (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
            (unitaryTorusDualInclusion (Fin n) s ∘ₗ
              (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)))
        (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (unitary (Matrix (Fin n) (Fin n) ℂ))).orbitMap
            (unitaryTorusDualInclusion (Fin n) s ∘ₗ
              (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap) y
            (unitaryGroupTorusPoint x)) |
        manifoldMorseIndex
          𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
            ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
              (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
              (unitaryTorusDualInclusion (Fin n) s ∘ₗ
                (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)))
          (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
            (unitary (Matrix (Fin n) (Fin n) ℂ))).orbitMap
              (unitaryTorusDualInclusion (Fin n) s ∘ₗ
                (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap) y
              (unitaryGroupTorusPoint x)) y = j}.ncard =
      {σ : Equiv.Perm (Fin n) | 2 * (permCoxeterSystem n).length σ = j}.ncard := by
  rw [← Module.Dual.bettiNumber_quotient_stabilizer_coadjointRepresentation_eq_ncard _ ℚ
      (isMorse_orbitMap_unitaryGroupTorusPoint hx),
    bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_eq_ncard_of_injective ℚ hs]

/-- **The Morse indices of a regular height on the full flag manifold of `U(3)`.** Let `s` and `x`
have distinct entries. On the full flag manifold `U(3) / T`, the coadjoint orbit of `U(3)` through
`⟨diag(s), ·⟩`, the height `f_x = ⟨·, i diag(x)⟩` has six critical points, of Morse indices
`0, 2, 2, 4, 4, 6`: the number of critical points of index `j` is the coefficient of `tʲ` in
`1 + 2 t² + 2 t⁴ + t⁶`. -/
theorem ncard_setOf_manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_fin_three
    {s x : Fin 3 → ℝ} (hs : Function.Injective s) (hx : Function.Injective x) (j : ℕ) :
    {y ∈ criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
          ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
            (unitary (Matrix (Fin 3) (Fin 3) ℂ))).stabilizer
            (unitaryTorusDualInclusion (Fin 3) s ∘ₗ
              (unitaryLieAlgebraEquiv (Fin 3)).toLinearEquiv.toLinearMap)))
        (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
          (unitary (Matrix (Fin 3) (Fin 3) ℂ))).orbitMap
            (unitaryTorusDualInclusion (Fin 3) s ∘ₗ
              (unitaryLieAlgebraEquiv (Fin 3)).toLinearEquiv.toLinearMap) y
            (unitaryGroupTorusPoint x)) |
        manifoldMorseIndex
          𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
            ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
              (unitary (Matrix (Fin 3) (Fin 3) ℂ))).stabilizer
              (unitaryTorusDualInclusion (Fin 3) s ∘ₗ
                (unitaryLieAlgebraEquiv (Fin 3)).toLinearEquiv.toLinearMap)))
          (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
            (unitary (Matrix (Fin 3) (Fin 3) ℂ))).orbitMap
              (unitaryTorusDualInclusion (Fin 3) s ∘ₗ
                (unitaryLieAlgebraEquiv (Fin 3)).toLinearEquiv.toLinearMap) y
              (unitaryGroupTorusPoint x)) y = j}.ncard =
      (1 + 2 * X ^ 2 + 2 * X ^ 4 + X ^ 6 : ℕ[X]).coeff j := by
  rw [← Module.Dual.bettiNumber_quotient_stabilizer_coadjointRepresentation_eq_ncard _ ℚ
      (isMorse_orbitMap_unitaryGroupTorusPoint hx),
    bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_comp_fin_three ℚ hs]

/-- **The Morse indices of a regular height on `ℂPⁿ⁻¹`.** Let `x` have distinct entries. On the
coadjoint orbit `ℂPⁿ⁻¹` of `U(n)` through the covector `⟨E_(i i), ·⟩` of a rank-one diagonal
projector, the height `f_x = ⟨·, i diag(x)⟩` has exactly one critical point of each index
`0, 2, …, 2n - 2`, and none of any other index. -/
theorem ncard_setOf_manifoldMorseIndex_orbitMap_unitaryGroupTorusPoint_eq_single (i : Fin n)
    {x : Fin n → ℝ} (hx : Function.Injective x) (j : ℕ) :
    {y ∈ criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
            (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
            (unitaryTorusDualInclusion (Fin n) (Pi.single i 1) ∘ₗ
              (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)))
        (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (unitary (Matrix (Fin n) (Fin n) ℂ))).orbitMap
            (unitaryTorusDualInclusion (Fin n) (Pi.single i 1) ∘ₗ
              (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap) y
            (unitaryGroupTorusPoint x)) |
        manifoldMorseIndex
          𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
            ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
              (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
              (unitaryTorusDualInclusion (Fin n) (Pi.single i 1) ∘ₗ
                (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)))
          (fun y ↦ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
            (unitary (Matrix (Fin n) (Fin n) ℂ))).orbitMap
              (unitaryTorusDualInclusion (Fin n) (Pi.single i 1) ∘ₗ
                (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap) y
              (unitaryGroupTorusPoint x)) y = j}.ncard =
      if Even j ∧ j < 2 * n then 1 else 0 := by
  rw [← Module.Dual.bettiNumber_quotient_stabilizer_coadjointRepresentation_eq_ncard _ ℚ
      (isMorse_orbitMap_unitaryGroupTorusPoint hx),
    bettiNumber_quotient_stabilizer_unitaryTorusDualInclusion_single_comp ℚ i]

end Fin

end TauCeti
