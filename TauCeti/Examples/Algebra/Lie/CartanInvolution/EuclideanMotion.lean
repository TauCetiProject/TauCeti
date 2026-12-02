/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import TauCeti.Algebra.Lie.Abelian
public import TauCeti.Algebra.Lie.CartanInvolution.Reductive.Basic
public import TauCeti.Algebra.Lie.SemiDirect.CentralRadical

/-!
# The Lie algebra of the Euclidean motion group is not reductive

The Euclidean motion group `Rⁿ ⋊ O(n)` has Lie algebra `𝔢(n) = Rⁿ ⋊ 𝔰𝔬(n)`
(`TauCeti.EuclideanMotionLieAlgebra`), the semidirect sum of the abelian Lie algebra of
translations `Rⁿ = n → R` (with the commutator bracket of the commutative ring `n → R`, which
vanishes) and the orthogonal Lie algebra `𝔰𝔬(n) = LieAlgebra.Orthogonal.so n R` of skew-symmetric
matrices, acting by matrix multiplication. This file records, for an index type `n` with at least
two elements:

* the centre of `𝔢(n)` is trivial;
* every translation lies in the derived algebra `[𝔢(n), 𝔢(n)]`;
* `𝔢(n)` does not have central radical: the translations form an abelian ideal on which `𝔰𝔬(n)`
  acts nontrivially (`LieAlgebra.SemiDirectSum.not_hasCentralRadical`);
* hence, over an ordered field, `𝔢(n)` has no reductive Cartan involution
  (`LieEquiv.IsReductiveCartanInvolution`), since such an involution forces central radical.

These are the Lie-algebra facts behind the roadmap's non-example: with `n ≥ 2` the group
`ℝⁿ ⋊ O(n)` with the involution `(v, k) ↦ (−v, k)` has compact fixed group `O(n)`, but its Lie
algebra has trivial centre and a non-semisimple derived algebra containing `ℝⁿ`, so it admits no
Cartan involution datum.
-/

public section

open LieAlgebra LieAlgebra.Orthogonal LieAlgebra.SemiDirectSum Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable (R : Type*) [CommRing R] (n : Type*) [Fintype n] [DecidableEq n]

attribute [local instance] isLieAbelian_of_commRing

/-- The action of `𝔰𝔬(n)` on the translations by matrix multiplication, as derivations of the
abelian Lie algebra `Rⁿ`. -/
@[expose]
noncomputable def EuclideanMotionLieAlgebra.rotationAction :
    so n R →ₗ⁅R⁆ LieDerivation R (n → R) (n → R) where
  toFun A := LieDerivation.ofIsLieAbelian (A : Matrix n n R).mulVecLin
  map_add' A B := by
    ext v : 1
    exact add_mulVec _ _ v
  map_smul' t A := by
    ext v : 1
    exact smul_mulVec _ _ v
  map_lie' {A B} := by
    ext v : 1
    change ((A : Matrix n n R) * (B : Matrix n n R) - (B : Matrix n n R) * (A : Matrix n n R)) *ᵥ
      v = (A : Matrix n n R) *ᵥ ((B : Matrix n n R) *ᵥ v) - (B : Matrix n n R) *ᵥ
        ((A : Matrix n n R) *ᵥ v)
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]

/-- **The Lie algebra `𝔢(n) = Rⁿ ⋊ 𝔰𝔬(n)` of the Euclidean motion group.** -/
abbrev EuclideanMotionLieAlgebra : Type _ :=
  (n → R) ⋊⁅EuclideanMotionLieAlgebra.rotationAction R n⁆ so n R

namespace EuclideanMotionLieAlgebra

/-- A rotation acts on a translation by matrix multiplication. -/
@[simp]
theorem rotationAction_apply (A : so n R) (v : n → R) :
    rotationAction R n A v = (A : Matrix n n R) *ᵥ v :=
  rfl

variable {n}

/-- The skew-symmetric matrix `E_ij - E_ji`, the infinitesimal rotation in the `(i, j)`-plane. -/
@[expose]
noncomputable def planeRotation (i j : n) : so n R :=
  ⟨single i j 1 - single j i 1, by
    rw [mem_so, transpose_sub, transpose_single, transpose_single, neg_sub]⟩

/-- The matrix of the infinitesimal rotation in the `(i, j)`-plane is `E_ij - E_ji`. -/
theorem coe_planeRotation (i j : n) :
    (planeRotation R i j : Matrix n n R) = single i j 1 - single j i 1 :=
  rfl

/-- For `i ≠ j`, the infinitesimal rotation in the `(i, j)`-plane sends `e_j` to `e_i`. -/
theorem planeRotation_mulVec_single {i j : n} (hij : i ≠ j) :
    (planeRotation R i j : Matrix n n R) *ᵥ Pi.single j 1 = Pi.single i 1 := by
  rw [mulVec_single_one]
  ext k
  simp [coe_planeRotation, Matrix.single_apply, Pi.single_apply, hij, eq_comm]

/-- For `i ≠ j`, the `j`-th coordinate of the rotation in the `(i, j)`-plane applied to `v` is
`-v i`. -/
theorem planeRotation_mulVec_apply_right {i j : n} (hij : i ≠ j) (v : n → R) :
    ((planeRotation R i j : Matrix n n R) *ᵥ v) j = -v i := by
  simp [coe_planeRotation, sub_mulVec, single_mulVec_eq, hij.symm]

variable {R}

/-- **The centre of `𝔢(n)` is trivial** when `n` has at least two elements. -/
theorem center_eq_bot [Nontrivial n] : center R (EuclideanMotionLieAlgebra R n) = ⊥ := by
  refine (LieSubmodule.eq_bot_iff _).mpr fun z hz ↦ ?_
  have hz := (LieModule.mem_maxTrivSubmodule R (EuclideanMotionLieAlgebra R n)
    (EuclideanMotionLieAlgebra R n) z).mp hz
  obtain ⟨v, X⟩ := z
  -- Commuting with every translation forces `X = 0`.
  have hX : (X : Matrix n n R) = 0 := by
    refine ext_of_mulVec_single fun j ↦ ?_
    have h := congrArg SemiDirectSum.left (hz ⟨Pi.single j 1, 0⟩)
    simp only [lie_eq_mk, trivial_lie_zero, zero_eq_mk, map_zero, LieDerivation.zero_apply,
      rotationAction_apply, add_zero, zero_sub, neg_eq_zero] at h
    rw [h, zero_mulVec]
  -- Commuting with every infinitesimal rotation then forces `v = 0`.
  have hv : v = 0 := by
    funext i
    obtain ⟨j, hji⟩ := exists_ne i
    have h := congrFun (congrArg SemiDirectSum.left (hz ⟨0, planeRotation R i j⟩)) j
    simp only [lie_eq_mk, trivial_lie_zero, zero_eq_mk, map_zero, rotationAction_apply, zero_add,
      sub_zero, Pi.zero_apply, planeRotation_mulVec_apply_right R hji.symm, neg_eq_zero] at h
    exact h
  have hX' : X = 0 := Subtype.ext hX
  subst hX' hv
  rfl

/-- **Every translation lies in the derived algebra `[𝔢(n), 𝔢(n)]`** when `n` has at least two
elements: `e_i = ⁅E_ij - E_ji, e_j⁆` for any `j ≠ i`. -/
theorem inl_mem_derivedSeries_one [Nontrivial n] (v : n → R) :
    inl (rotationAction R n) v ∈ derivedSeries R (EuclideanMotionLieAlgebra R n) 1 := by
  have hbasis : Set.range (Pi.basisFun R n) ⊆
      ↑((derivedSeries R (EuclideanMotionLieAlgebra R n) 1).toSubmodule.comap
        (inl (rotationAction R n)).toLinearMap) := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hji⟩ := exists_ne i
    have h : ⁅inr (rotationAction R n) (planeRotation R i j),
        inl (rotationAction R n) (Pi.single j 1)⁆ = inl (rotationAction R n) (Pi.single i 1) := by
      refine SemiDirectSum.ext ?_ ?_
      · simp [planeRotation_mulVec_single R hji.symm]
      · simp
    rw [SetLike.mem_coe, Submodule.mem_comap, LieSubmodule.mem_toSubmodule, Pi.basisFun_apply,
      LieHom.coe_toLinearMap]
    rw [← h, derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  have htop := Submodule.span_le.mpr hbasis
  rw [(Pi.basisFun R n).span_eq] at htop
  exact htop (Submodule.mem_top (x := v))

/-- **`𝔢(n)` does not have central radical** when `n` has at least two elements and `R` is
nontrivial: the translations form an abelian ideal on which `𝔰𝔬(n)` acts nontrivially. -/
theorem not_hasCentralRadical [Nontrivial n] [Nontrivial R] :
    ¬ HasCentralRadical R (EuclideanMotionLieAlgebra R n) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  refine SemiDirectSum.not_hasCentralRadical (rotationAction R n) (x := planeRotation R i j)
    (y := Pi.single j 1) ?_
  rw [rotationAction_apply, planeRotation_mulVec_single R hij]
  exact Pi.single_ne_zero_iff.mpr one_ne_zero

/-- **`𝔢(n)` has no reductive Cartan involution** over an ordered field when `n` has at least two
elements, since a reductive Cartan involution forces central radical. -/
theorem not_isReductiveCartanInvolution (K : Type*) [Field K] [LinearOrder K] [Nontrivial n]
    (θ : EuclideanMotionLieAlgebra K n ≃ₗ⁅K⁆ EuclideanMotionLieAlgebra K n) :
    ¬ θ.IsReductiveCartanInvolution :=
  fun hθ ↦ not_hasCentralRadical hθ.hasCentralRadical

end EuclideanMotionLieAlgebra

end TauCeti
