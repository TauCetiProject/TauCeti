/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# The Fitting decomposition of an endomorphism

An endomorphism `F` of a module of finite length splits the module into complementary invariant
submodules, the range and the kernel of a high power of `F`, on which `F` is bijective and
nilpotent respectively. For a finite-dimensional vector space, the matrix of `F` in a basis
adapted to the splitting is block diagonal with an invertible and a nilpotent block.

## Main results

* `Module.End.exists_isCompl_bijective_restrict_isNilpotent_restrict`: the Fitting decomposition,
  as complementary invariant subspaces with bijective and nilpotent restrictions.
* `Module.End.exists_basis_toMatrix_eq_fromBlocks`: the Fitting decomposition in matrix form.
* `Matrix.exists_mul_mul_eq_reindex_fromBlocks`: every square matrix over a field is similar to
  a block diagonal matrix with an invertible and a nilpotent block.

The proofs are adapted from the private lemmas `exists_fitting_restrictions` and
`exists_fitting_matrix` and from the proof of `exists_weierstrassDecomposition` in
`NASC/StiffAndGeometric/StiffEquations.lean` of lean-NASC (https://github.com/bjbraams/lean-NASC).
-/

public section

open Matrix

namespace Module.End

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [IsArtinian R M] [IsNoetherian R M]

/-- **Fitting decomposition**: an endomorphism `F` of a module of finite length (Artinian and
Noetherian) has complementary invariant submodules `U` and `V` such that `F` restricted to `U` is
bijective and `F` restricted to `V` is nilpotent. -/
theorem exists_isCompl_bijective_restrict_isNilpotent_restrict (F : Module.End R M) :
    ∃ (U V : Submodule R M) (hU : ∀ x ∈ U, F x ∈ U) (hV : ∀ x ∈ V, F x ∈ V),
      IsCompl U V ∧ Function.Bijective (F.restrict hU) ∧ IsNilpotent (F.restrict hV) := by
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp F.eventually_isCompl_ker_pow_range_pow
  set k := m + 1
  have hcomm (x : M) : (F ^ k) (F x) = F ((F ^ k) x) := by
    rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]
  have hU : ∀ x ∈ LinearMap.range (F ^ k), F x ∈ LinearMap.range (F ^ k) := by
    rintro x ⟨y, rfl⟩
    exact ⟨F y, hcomm y⟩
  have hV : ∀ x ∈ LinearMap.ker (F ^ k), F x ∈ LinearMap.ker (F ^ k) := by
    intro x hx
    rw [LinearMap.mem_ker, hcomm, LinearMap.mem_ker.mp hx, map_zero]
  have hc := (hm k (Nat.le_succ m)).symm
  refine ⟨_, _, hU, hV, hc, ?_, ⟨k, LinearMap.ext fun x ↦ Subtype.ext ?_⟩⟩
  · suffices hi : Function.Injective (F.restrict hU) from
      IsArtinian.bijective_of_injective_endomorphism _ hi
    refine LinearMap.ker_eq_bot.mp (eq_bot_iff.2 fun x hx ↦ ?_)
    have hx₀ : F x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have hker (y : M) (hy : F y = 0) : (F ^ k) y = 0 := by
      rw [pow_succ, mul_apply_eq_comp, hy, map_zero]
    have hxV : (x : M) ∈ LinearMap.ker (F ^ k) := hker x hx₀
    have h : (x : M) ∈ LinearMap.range (F ^ k) ⊓ LinearMap.ker (F ^ k) := ⟨x.property, hxV⟩
    rw [hc.inf_eq_bot, Submodule.mem_bot] at h
    exact (Submodule.mem_bot R).2 (Subtype.ext h)
  · rw [Module.End.pow_restrict]
    exact LinearMap.mem_ker.mp x.property

end Ring

section Field

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- The Fitting decomposition in matrix form: every endomorphism of a finite-dimensional vector
space has, in a suitable basis indexed by `Fin r ⊕ Fin s`, a block diagonal matrix
`diag (R, S)` with `R` invertible and `S` nilpotent. -/
theorem exists_basis_toMatrix_eq_fromBlocks (F : Module.End K E) :
    ∃ (r s : ℕ) (b : Module.Basis (Fin r ⊕ Fin s) K E)
      (R : Matrix (Fin r) (Fin r) K) (S : Matrix (Fin s) (Fin s) K),
      IsUnit R.det ∧ IsNilpotent S ∧ LinearMap.toMatrix b b F = fromBlocks R 0 0 S := by
  obtain ⟨U, V, hU, hV, hc, hR, hS⟩ := F.exists_isCompl_bijective_restrict_isNilpotent_restrict
  let w := U.prodEquivOfIsCompl V hc
  let bu := Module.finBasis K U
  let bv := Module.finBasis K V
  refine ⟨_, _, (bu.prod bv).map w, LinearMap.toMatrix bu bu (F.restrict hU),
    LinearMap.toMatrix bv bv (F.restrict hV), ?_, ?_, ?_⟩
  · exact LinearEquiv.isUnit_det (LinearEquiv.ofBijective (F.restrict hU) hR) bu bu
  · obtain ⟨k, hk⟩ := hS
    exact ⟨k, by rw [LinearMap.toMatrix_pow, hk, map_zero]⟩
  · have hF (p : U × V) : F (w p) = w ((F.restrict hU) p.1, (F.restrict hV) p.2) := by
      simp only [w, Submodule.coe_prodEquivOfIsCompl', map_add, LinearMap.coe_restrict_apply]
    ext (i | i) (j | j) <;>
      simp [LinearMap.toMatrix_apply, Module.Basis.map_apply, hF, Module.Basis.map_repr]

end Field

end Module.End

namespace Matrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- The Fitting decomposition of a square matrix: every square matrix `M` over a field is similar,
after splitting its indices as `Fin r ⊕ Fin s`, to a block diagonal matrix `diag (R, S)` with `R`
invertible and `S` nilpotent: `T M Q = diag (R, S)` with `T Q = 1`. -/
theorem exists_mul_mul_eq_reindex_fromBlocks (M : Matrix ι ι K) :
    ∃ (r s : ℕ) (e : Fin r ⊕ Fin s ≃ ι) (T Q : Matrix ι ι K)
      (R : Matrix (Fin r) (Fin r) K) (S : Matrix (Fin s) (Fin s) K),
      T * Q = 1 ∧ IsUnit R.det ∧ IsNilpotent S ∧ T * M * Q = reindex e e (fromBlocks R 0 0 S) := by
  obtain ⟨r, s, b, R, S, hR, hS, hblocks⟩ :=
    Module.End.exists_basis_toMatrix_eq_fromBlocks M.mulVecLin
  have hcard : Fintype.card (Fin r ⊕ Fin s) = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fintype_fun_eq_card]
  set e := Fintype.equivOfCardEq hcard
  set std := Pi.basisFun K ι
  refine ⟨r, s, e, (b.reindex e).toMatrix std, std.toMatrix (b.reindex e), R, S,
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, hR, hS, ?_⟩
  have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix (b.reindex e) std
    (b.reindex e) std M.mulVecLin
  rw [LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin] at h
  rw [h, ← hblocks]
  ext i j
  simp [LinearMap.toMatrix_apply]

end Matrix
