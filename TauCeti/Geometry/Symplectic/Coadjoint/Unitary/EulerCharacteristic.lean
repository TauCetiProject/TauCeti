/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.DomMulAct
public import TauCeti.Analysis.Matrix.UnitaryGroup.MaximalTorus
public import TauCeti.Analysis.Matrix.UnitaryGroup.Weyl
public import TauCeti.Geometry.Symplectic.Coadjoint.Height.Poincare
public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary.Stabilizer
import TauCeti.Analysis.CStarAlgebra.Basic

/-!
# The Euler characteristic of the coadjoint orbits of `U(n)`

Every coadjoint orbit of the unitary group `U(n) = unitary (Matrix (Fin n) (Fin n) ℂ)` passes
through a diagonal covector `ν_s = ⟨diag(s), ·⟩`, `s ∈ ℝⁿ` (`TauCeti.unitaryTorusDualInclusion`),
read on the Lie algebra of `U(n)` through `TauCeti.unitaryLieAlgebraEquiv`. This file computes the
Euler characteristic of the orbit manifold `O_s = U(n) ⧸ U(n)_s`: if the entries of `s` take the
distinct values `a` with multiplicities `m_a`, then

`χ(O_s) · ∏_a m_a! = n!`

(`TauCeti.eulerChar_quotient_stabilizer_unitaryTorusDualInclusion_comp_mul_prod`), that is,
`χ(O_s)` is the number `n! / ∏_a m_a!` of distinct rearrangements of `s`. In particular the full
flag manifold, the orbit of an `s` with distinct entries, has `χ = n!`
(`TauCeti.eulerChar_quotient_stabilizer_unitaryTorusDualInclusion_comp_of_injective`), and the
projective space `ℂPⁿ⁻¹`, the orbit of a rank-one diagonal projector such as `diag(1, 0, …, 0)`,
has `χ = n` (`TauCeti.eulerChar_quotient_stabilizer_unitaryTorusDualInclusion_single_comp`). For
`U(3)` these give `χ(ℂP²) = 3 = |S₃ / (S₁ × S₂)|` and `χ(U(3) / T) = 6 = |S₃|`.

The statements take the finite CW type of the orbit as an instance argument, as Bott's theorem
does; a compact manifold has one (`TauCeti.FiniteCWType.of_isManifold`).

The computation specializes Bott's theorem `χ(O_μ) = [W : W_μ]` for a compact Lie group
(`TauCeti.Lie.eulerChar_quotient_stabilizer_coadjointRepresentation_eq_index`) to `U(n)`, with its
diagonal maximal torus `T` (`TauCeti.isMaximalTorus_unitaryTorus`) and its Weyl group
`W = N(T) / T ≅ Sₙ` (`TauCeti.unitaryTorusNormalizerQuotientMulEquivPerm`). Three facts connect
the two sides.

* **The adjoint stabilizer of `i diag(s)`.** A unitary matrix `U` fixes `ξ_s = i diag(s)` under
  the adjoint action exactly when `U_(j k) = 0` whenever `s_j ≠ s_k`
  (`TauCeti.mem_stabilizer_adjointRepresentation_symm_unitaryTorusLieMap_iff`). This is also
  the condition for `U` to fix `ν_s`
  (`TauCeti.mem_stabilizer_coadjointRepresentation_unitaryTorusDualInclusion_comp_iff`), so the
  coadjoint stabilizer of `ν_s` is the adjoint stabilizer of `ξ_s`
  (`TauCeti.stabilizer_coadjointRepresentation_unitaryTorusDualInclusion_comp_eq`), which is the
  coadjoint stabilizer of the covector of `ξ_s` under any invariant inner product.
* **`ξ_s` lies in the Lie algebra of the torus.** Diagonal matrices commute with `diag(s)`, so `T`
  fixes `ξ_s`, the one-parameter subgroup of `ξ_s` commutes with `T`, and it lies in `T` because
  `T` is its own centralizer (`TauCeti.centralizer_unitaryTorus`)
  (`symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus`,
  in the namespace `TauCeti`). Since the stabilizer of `ξ_s` for `s` with distinct entries is `T`,
  the Lie algebra of `T` has dimension `n`, so it consists exactly of the `ξ_s`
  (`TauCeti.map_lieSubalgebraOfSubgroup_unitaryTorus`).
* **The Weyl stabilizer is the stabilizer of `s` in `Sₙ`.** A normalizer element is a monomial
  matrix `diag(z) P`, whose row `k` has its single nonzero entry in the column `σ⁻¹ k`, where
  `σ` is its coordinate permutation. So it fixes `ξ_s` exactly when `s ∘ σ = s`
  (`TauCeti.mem_stabilizer_weylAdjointRepresentation_unitaryTorus_iff`).

The number of permutations with `s ∘ σ = s` is `∏_a m_a!` (`DomMulAct.stabilizer_card'`), and
`[W : W_μ] |W_μ| = |W| = n!`.

## Main results

* `TauCeti.map_lieSubalgebraOfSubgroup_unitaryTorus`: the Lie algebra of the diagonal torus is
  `𝔱 = {i diag(θ)}`.
* `TauCeti.natCard_stabilizer_weylAdjointRepresentation_unitaryTorus`: the Weyl stabilizer of
  `i diag(s)` has `∏_a m_a!` elements.
* `TauCeti.stabilizer_weylAdjointRepresentation_unitaryTorus_eq_bot`: it is trivial when the
  entries of `s` are distinct.
* `TauCeti.eulerChar_quotient_stabilizer_unitaryTorusDualInclusion_comp_mul_prod`:
  `χ(O_s) ∏_a m_a! = n!`.
* `TauCeti.eulerChar_quotient_stabilizer_unitaryTorusDualInclusion_comp_of_injective`: the full
  flag manifold has `χ = n!`.
* `TauCeti.eulerChar_quotient_stabilizer_unitaryTorusDualInclusion_single_comp`: `χ(ℂPⁿ⁻¹) = n`.

## References

* R. Bott, *An application of the Morse theory to the topology of Lie-groups*, Bull. Soc. Math.
  France 84 (1956), 251–281, Theorem III and Proposition 11.5.
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter IV, §3 (the Weyl group of `U(n)`).
-/

public section

noncomputable section

open Manifold Module Matrix
open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

section Torus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`i diag(s)` lies in the Lie algebra of the diagonal torus of `U(n)`.** The left-invariant
derivation of the element of the Lie algebra of `U(n)` corresponding to `i diag(s)` lies in the Lie
algebra of the diagonal torus. -/
theorem symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus
    (s : ι → ℝ) :
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := Unitary.model (Matrix ι ι ℂ))
        (G := unitary (Matrix ι ι ℂ)) BoundarylessManifold.isInteriorPoint).symm
        ((unitaryLieAlgebraEquiv ι).symm (unitaryTorusLieMap ι s)) ∈
      Lie.lieSubalgebraOfSubgroup (I := Unitary.model (Matrix ι ι ℂ)) (unitaryTorus ι) := by
  set ξ := (unitaryLieAlgebraEquiv ι).symm (unitaryTorusLieMap ι s)
  set e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := Unitary.model (Matrix ι ι ℂ))
    (G := unitary (Matrix ι ι ℂ)) BoundarylessManifold.isInteriorPoint
  have hT : IsClosed (unitaryTorus ι : Set (unitary (Matrix ι ι ℂ))) :=
    isTorus_unitaryTorus.isCompact.isClosed
  rw [Lie.mem_lieSubalgebraOfSubgroup hT]
  intro t
  -- The one-parameter subgroup of `ξ` commutes with the torus, which is its own centralizer.
  have hexp : lieExp (I := Unitary.model (Matrix ι ι ℂ)) (t • e.symm ξ) =
      mulInvariantExp (I := Unitary.model (Matrix ι ι ℂ)) (t • ξ) := by
    rw [lieExp_eq_mulInvariantExp, map_smul,
      ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply, e.apply_symm_apply]
  rw [hexp, ← centralizer_unitaryTorus, Subgroup.mem_centralizer_iff]
  intro g hg
  have hgξ : g ∈ (Lie.adjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
      (unitary (Matrix ι ι ℂ))).stabilizer ξ := by
    refine mem_stabilizer_adjointRepresentation_symm_unitaryTorusLieMap_iff.mpr
      fun j k _ ↦ ?_
    obtain ⟨z, rfl⟩ := mem_unitaryTorus_iff_exists_unitaryTorusHom.mp hg
    simp [coe_unitaryTorusHom, diagonal_apply_ne _ (ne_of_apply_ne s ‹s j ≠ s k›)]
  rw [Lie.stabilizer_adjointRepresentation_eq_centralizer, Subgroup.mem_centralizer_iff] at hgξ
  exact (hgξ _ ⟨t, rfl⟩).symm

/-- **The Lie algebra of the diagonal torus of `U(n)` is `𝔱 = {i diag(θ)}`.** Read in the tangent
Lie algebra of `U(n)`, the Lie algebra of the diagonal torus is the image of the diagonal
skew-Hermitian matrices `i diag(θ)` under `TauCeti.unitaryLieAlgebraEquiv`. -/
theorem map_lieSubalgebraOfSubgroup_unitaryTorus :
    (Lie.lieSubalgebraOfSubgroup (I := Unitary.model (Matrix ι ι ℂ))
        (unitaryTorus ι)).toSubmodule.map
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := Unitary.model (Matrix ι ι ℂ))
          (G := unitary (Matrix ι ι ℂ))
          BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap =
      (LinearMap.range (unitaryTorusLieMap ι)).map
        (unitaryLieAlgebraEquiv ι).symm.toLinearEquiv.toLinearMap := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rintro _ ⟨_, ⟨θ, rfl⟩, rfl⟩
    exact ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus θ, by simp⟩
  · -- The torus is the stabilizer of `i diag(s)` for `s` with distinct entries, whose Lie algebra
    -- has dimension the number of pairs `(j, j)`.
    let s : ι → ℝ := fun j ↦ (Fintype.equivFin ι j : ℝ)
    have hs : Function.Injective s :=
      Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin ι).injective)
    have h := finrank_lieSubalgebraOfSubgroup_stabilizer_unitaryTorusDualInclusion_comp_eq_card s
    rw [stabilizer_coadjointRepresentation_unitaryTorusDualInclusion_comp_eq,
      stabilizer_adjointRepresentation_symm_unitaryTorusLieMap_eq_unitaryTorus hs] at h
    rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq,
      LinearMap.finrank_range_of_inj unitaryTorusLieMap_injective,
      Module.finrank_fintype_fun_eq_card]
    exact (h.trans (Fintype.card_congr ⟨fun p ↦ p.val.1, fun j ↦ ⟨(j, j), rfl⟩,
      fun p ↦ Subtype.ext (Prod.ext rfl (hs p.property)), fun j ↦ rfl⟩)).symm

end Torus

section Weyl

variable {n : ℕ}

/-- **The Weyl stabilizer of `i diag(s)` is the stabilizer of `s` in `Sₙ`.** Under the
identification of the Weyl group of `U(n)` with the symmetric group, an element fixes `i diag(s)`
exactly when its permutation `σ` satisfies `s ∘ σ = s`. -/
theorem mem_stabilizer_weylAdjointRepresentation_unitaryTorus_iff (s : Fin n → ℝ)
    (w : (unitaryTorus (Fin n)).normalizerQuotient) :
    w ∈ ((unitaryTorus (Fin n)).weylAdjointRepresentation
        (I := Unitary.model (Matrix (Fin n) (Fin n) ℂ))).stabilizer
        ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩ ↔
      s ∘ unitaryTorusNormalizerQuotientMulEquivPerm w = s := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
  obtain ⟨z, σ, hg⟩ := mem_normalizer_unitaryTorus_iff.mp g.property
  have hσ := unitaryTorusNormalizerPerm_eq_of_eq_unitaryTorusHom_mul_permutationUnitary g z σ hg
  rw [Representation.mem_stabilizer, Subtype.ext_iff,
    Subgroup.coe_weylAdjointRepresentation_mk_apply, unitaryTorusNormalizerQuotientMulEquivPerm_mk,
    hσ, ← Lie.mem_stabilizer_continuousAdjointRepresentation_iff,
    Lie.stabilizer_continuousAdjointRepresentation_eq_stabilizer_adjointRepresentation,
    LieEquiv.apply_symm_apply, mem_stabilizer_adjointRepresentation_symm_unitaryTorusLieMap_iff,
    hg]
  simp_rw [coe_unitaryTorusHom_mul_permutationUnitary_apply]
  -- Row `k` of `diag(z) P` has its single nonzero entry `z k` in column `σ⁻¹ k`.
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h j k hjk ↦ ?_⟩
  · by_contra hk
    simpa using h (σ k) k hk
  · rw [ite_eq_right_iff]
    rintro rfl
    exact (hjk (by simpa using congrFun h (σ⁻¹ j))).elim

/-- **The order of the Weyl stabilizer of `i diag(s)`.** If the entries of `s ∈ ℝⁿ` take the
distinct values `a` with multiplicities `m_a`, the stabilizer of `i diag(s)` in the Weyl group of
`U(n)` has `∏_a m_a!` elements, those of the stabilizer of `s` in `Sₙ`. -/
theorem natCard_stabilizer_weylAdjointRepresentation_unitaryTorus (s : Fin n → ℝ) :
    Nat.card (((unitaryTorus (Fin n)).weylAdjointRepresentation
        (I := Unitary.model (Matrix (Fin n) (Fin n) ℂ))).stabilizer
        ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩) =
      ∏ a ∈ Finset.univ.image s, (Fintype.card {j // s j = a}).factorial := by
  rw [Nat.card_congr (unitaryTorusNormalizerQuotientMulEquivPerm.toEquiv.subtypeEquiv
    (q := fun σ : Equiv.Perm (Fin n) ↦ s ∘ σ = s)
    (mem_stabilizer_weylAdjointRepresentation_unitaryTorus_iff s)), Nat.card_eq_fintype_card,
    DomMulAct.stabilizer_card']

/-- **A regular element of the diagonal torus has trivial Weyl stabilizer.** If `s ∈ ℝⁿ` has
distinct entries, only the identity of the Weyl group `Sₙ` of `U(n)` fixes `i diag(s)`. -/
theorem stabilizer_weylAdjointRepresentation_unitaryTorus_eq_bot {s : Fin n → ℝ}
    (hs : Function.Injective s) :
    ((unitaryTorus (Fin n)).weylAdjointRepresentation
        (I := Unitary.model (Matrix (Fin n) (Fin n) ℂ))).stabilizer
        ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩ = ⊥ := by
  ext w
  rw [mem_stabilizer_weylAdjointRepresentation_unitaryTorus_iff, Subgroup.mem_bot,
    ← unitaryTorusNormalizerQuotientMulEquivPerm.map_eq_one_iff]
  exact ⟨fun h ↦ Equiv.ext fun k ↦ hs (congrFun h k), fun h ↦ by simp [h]⟩

/-- **The Euler characteristic of a coadjoint orbit of `U(n)`.** If the entries of `s ∈ ℝⁿ` take
the distinct values `a` with multiplicities `m_a`, the coadjoint orbit of `U(n)` through
`⟨diag(s), ·⟩` has Euler characteristic `n! / ∏_a m_a!`: `χ ∏_a m_a! = n!`. -/
theorem eulerChar_quotient_stabilizer_unitaryTorusDualInclusion_comp_mul_prod (s : Fin n → ℝ)
    [FiniteCWType (unitary (Matrix (Fin n) (Fin n) ℂ) ⧸
      (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
        (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
        (unitaryTorusDualInclusion (Fin n) s ∘ₗ
          (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap))] :
    eulerChar (unitary (Matrix (Fin n) (Fin n) ℂ) ⧸
        (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
          (unitaryTorusDualInclusion (Fin n) s ∘ₗ
            (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)) *
        ∏ a ∈ Finset.univ.image s, ((Fintype.card {j // s j = a}).factorial : ℤ) =
      n.factorial := by
  classical
  -- An invariant inner product `B` on the Lie algebra of `U(n)`.
  obtain ⟨B, hBinv, hBs, hpos, hsep⟩ :=
    Lie.exists_bilinForm_isInvariantForm_adjointRepresentation
      (I := Unitary.model (Matrix (Fin n) (Fin n) ℂ)) (G := unitary (Matrix (Fin n) (Fin n) ℂ))
  -- Bott's theorem for the element `μ = i diag(s)` of the Lie algebra of the diagonal torus.
  let μ : (Lie.lieSubalgebraOfSubgroup (I := Unitary.model (Matrix (Fin n) (Fin n) ℂ))
      (unitaryTorus (Fin n))).toSubmodule :=
    ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩
  -- The orbit in the statement is a quotient by a subgroup equal, not syntactically identical, to
  -- the one in Bott's theorem, and the `FiniteCWType` instance depends on the subgroup, so
  -- rewriting the quotient directly fails. We state Bott's theorem for every subgroup `K` equal
  -- to Bott's stabilizer, with any `FiniteCWType` instance on `G ⧸ K`, and then substitute.
  have hχ : ∀ (K : Subgroup (unitary (Matrix (Fin n) (Fin n) ℂ)))
      [FiniteCWType (unitary (Matrix (Fin n) (Fin n) ℂ) ⧸ K)],
      K = (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
        (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra
          (I := Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (G := unitary (Matrix (Fin n) (Fin n) ℂ)) BoundarylessManifold.isInteriorPoint μ)) →
      eulerChar (unitary (Matrix (Fin n) (Fin n) ℂ) ⧸ K) =
        (((unitaryTorus (Fin n)).weylAdjointRepresentation
          (I := Unitary.model (Matrix (Fin n) (Fin n) ℂ))).stabilizer μ).index := by
    rintro K _ rfl
    exact Lie.eulerChar_quotient_stabilizer_coadjointRepresentation_eq_index
      isMaximalTorus_unitaryTorus hBinv hBs hpos μ
  rw [hχ _ (by
    rw [stabilizer_coadjointRepresentation_unitaryTorusDualInclusion_comp_eq,
      Lie.stabilizer_coadjointRepresentation_eq_stabilizer_adjointRepresentation hBinv hsep,
      LieEquiv.apply_symm_apply])]
  -- The Weyl stabilizer of `μ` is the stabilizer of `s` in `Sₙ`, with `∏_a m_a!` elements.
  have hindex := (((unitaryTorus (Fin n)).weylAdjointRepresentation
    (I := Unitary.model (Matrix (Fin n) (Fin n) ℂ))).stabilizer μ).index_mul_card
  rw [natCard_stabilizer_weylAdjointRepresentation_unitaryTorus,
    natCard_normalizerQuotient_unitaryTorus] at hindex
  exact_mod_cast hindex

/-- **The Euler characteristic of the full flag manifold of `U(n)` is `n!`.** The coadjoint orbit
of `U(n)` through `⟨diag(s), ·⟩` for `s` with distinct entries, the full flag manifold
`U(n) / T`, has Euler characteristic `n! = |Sₙ|`. -/
theorem eulerChar_quotient_stabilizer_unitaryTorusDualInclusion_comp_of_injective {s : Fin n → ℝ}
    (hs : Function.Injective s)
    [FiniteCWType (unitary (Matrix (Fin n) (Fin n) ℂ) ⧸
      (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
        (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
        (unitaryTorusDualInclusion (Fin n) s ∘ₗ
          (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap))] :
    eulerChar (unitary (Matrix (Fin n) (Fin n) ℂ) ⧸
        (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
          (unitaryTorusDualInclusion (Fin n) s ∘ₗ
            (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)) =
      n.factorial := by
  have h := eulerChar_quotient_stabilizer_unitaryTorusDualInclusion_comp_mul_prod s
  -- Every value of an injective `s` is taken exactly once.
  rwa [Finset.prod_eq_one fun a ha ↦ ?_, mul_one] at h
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
  have hj : Fintype.card {k // s k = s j} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨j, rfl⟩, fun k ↦ Subtype.ext (hs k.property)⟩
  simp [hj]

/-- **The Euler characteristic of `ℂPⁿ⁻¹` is `n`.** The coadjoint orbit of `U(n)` through the
covector `⟨E_(i i), ·⟩` of a rank-one diagonal projector, the complex projective space `ℂPⁿ⁻¹`,
has Euler characteristic `n = |Sₙ / (S₁ × Sₙ₋₁)|`. -/
theorem eulerChar_quotient_stabilizer_unitaryTorusDualInclusion_single_comp (i : Fin n)
    [FiniteCWType (unitary (Matrix (Fin n) (Fin n) ℂ) ⧸
      (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
        (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
        (unitaryTorusDualInclusion (Fin n) (Pi.single i 1) ∘ₗ
          (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap))] :
    eulerChar (unitary (Matrix (Fin n) (Fin n) ℂ) ⧸
        (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin n) (Fin n) ℂ))
          (unitary (Matrix (Fin n) (Fin n) ℂ))).stabilizer
          (unitaryTorusDualInclusion (Fin n) (Pi.single i 1) ∘ₗ
            (unitaryLieAlgebraEquiv (Fin n)).toLinearEquiv.toLinearMap)) =
      n := by
  have h := eulerChar_quotient_stabilizer_unitaryTorusDualInclusion_comp_mul_prod
    ((Pi.single i 1 : Fin n → ℝ))
  -- The value `1` is taken once, at `i`, and the value `0` is taken `c = n - 1` times.
  have h₁ : Fintype.card {j // (Pi.single i 1 : Fin n → ℝ) j = 1} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨i, by simp⟩, fun ⟨j, hj⟩ ↦ Subtype.ext <| by
      by_contra hji
      simp [hji] at hj⟩
  set c := Fintype.card {j // (Pi.single i 1 : Fin n → ℝ) j = 0} with hc_def
  have hc : c + 1 = n := by
    have : c = Fintype.card {j // ¬j = i} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun j ↦ by by_cases hji : j = i <;> simp [hji])
    rw [this, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have := i.pos
    omega
  have hprod : ∏ a ∈ Finset.univ.image ((Pi.single i 1 : Fin n → ℝ)),
      ((Fintype.card {j // (Pi.single i 1 : Fin n → ℝ) j = a}).factorial : ℤ) = c.factorial := by
    have hmem (a : ℝ) : a ∈ Finset.univ.image ((Pi.single i 1 : Fin n → ℝ)) ↔
        a = 1 ∨ (a = 0 ∧ c ≠ 0) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, hc_def, ne_eq,
        Fintype.card_eq_zero_iff, not_isEmpty_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨j, rfl⟩
        by_cases hji : j = i
        · simp [hji]
        · exact Or.inr ⟨by simp [hji], ⟨⟨j, by simp [hji]⟩⟩⟩
      · rintro (rfl | ⟨rfl, ⟨j, hj⟩⟩)
        · exact ⟨i, by simp⟩
        · exact ⟨j, hj⟩
    by_cases hc0 : c = 0
    · have himage : Finset.univ.image ((Pi.single i 1 : Fin n → ℝ)) = {1} := by
        ext a
        simp [hmem, hc0]
      simp [himage, h₁, hc0]
    · have himage : Finset.univ.image ((Pi.single i 1 : Fin n → ℝ)) = {1, 0} := by
        ext a
        simp [hmem, hc0]
      rw [himage, Finset.prod_pair one_ne_zero, h₁, ← hc_def]
      simp
  have hn : (n.factorial : ℤ) = (c + 1 : ℕ) * c.factorial := by
    rw [← hc, Nat.factorial_succ, Nat.cast_mul]
  rw [hprod, hn] at h
  rw [mul_right_cancel₀ (by exact_mod_cast c.factorial_ne_zero) h, hc]

end Weyl

end TauCeti
