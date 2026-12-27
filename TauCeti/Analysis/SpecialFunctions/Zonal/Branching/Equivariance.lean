/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Zonal.Branching
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.BlockSucc
public import TauCeti.RepresentationTheory.Intertwining.DirectSum
public import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import TauCeti.Algebra.DirectSum.Module
import TauCeti.RingTheory.MvPolynomial.LinearSubst.BlockSucc

/-!
# Equivariance of branching harmonics

The branching decomposition of spherical harmonics (Vilenkin and Klimyk,
*Representation of Lie Groups and Special Functions*, Vol. 2, §9.3.1) respects the
action of the orthogonal group on the first coordinates. The equivalence
`branchHarmonicEquiv` assembles the direct sum of all degrees up to the ambient degree.
For `m ≥ 1` and `k ≤ l`, `branchHarmonicIntertwiningMap` embeds the degree-`k` harmonics
in `m` variables into the degree-`l` harmonics in `m + 1` variables. The inverse equivalence
recovers the corresponding summand by `branchHarmonicEquiv_symm_branchHarmonicIntertwiningMap`.
Restriction to rotations gives the special orthogonal case.
-/

public section

open MvPolynomial Matrix
open scoped Matrix

namespace TauCeti

variable {m l k : ℕ}

/-- An orthogonal change of the first coordinates preserves the branching factor. -/
theorem linearSubst_blockSucc_branchFactor_of_transpose_mul_eq_one
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : Mᵀ * M = 1) (l k : ℕ) :
    linearSubst (blockSucc M) (branchFactor m l k) = branchFactor m l k := by
  have h : (blockSucc M)ᵀ * blockSucc M = 1 := by
    rw [transpose_blockSucc, ← blockSucc_mul, hM, blockSucc_one]
  rw [branchFactor_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split
  · simp only [map_mul, map_pow, linearSubst_normSq_of_transpose_mul_eq_one h,
      linearSubst_blockSucc_X_last, algHom_C, algebraMap_eq]
  · exact map_zero _

/-- The block inclusion of an orthogonal matrix fixes the branching factor. -/
@[simp]
theorem linearSubst_blockSucc_branchFactor (g : orthogonalGroup (Fin m) ℝ) (l k : ℕ) :
    linearSubst (blockSucc (g : Matrix _ _ ℝ)) (branchFactor m l k) = branchFactor m l k :=
  linearSubst_blockSucc_branchFactor_of_transpose_mul_eq_one
    ((mem_orthogonalGroup_iff' _ _).mp g.property) l k

/-- The transposed matrix used in the harmonic action fixes the branching factor. -/
@[simp]
theorem linearSubst_blockSucc_transpose_branchFactor (g : orthogonalGroup (Fin m) ℝ)
    (l k : ℕ) :
    linearSubst (blockSucc (g : Matrix _ _ ℝ)ᵀ) (branchFactor m l k) = branchFactor m l k := by
  apply linearSubst_blockSucc_branchFactor_of_transpose_mul_eq_one
  rw [transpose_transpose]
  exact (mem_orthogonalGroup_iff _ _).mp g.property

/-- For `m ≥ 1` and `k ≤ l`, `branchHarmonic m l k` intertwines the degree-`k` harmonic
representation of `O(m)` with the degree-`l` harmonic representation of `O(m + 1)`
restricted along `orthogonalBlockSucc`. -/
noncomputable def branchHarmonicIntertwiningMap (hm : 1 ≤ m) (hkl : k ≤ l) :
    (harmonicRep (Fin m) ℝ k).IntertwiningMap
      ((harmonicRep (Fin (m + 1)) ℝ l).comp (orthogonalBlockSucc ℝ m)) where
  toLinearMap := (branchHarmonic m l k).restrict (fun _ hp ↦
    branchHarmonic_mem_harmonicSubmodule hm hkl hp)
  isIntertwining' g := by
    ext p : 1
    apply Subtype.ext
    simp only [LinearMap.comp_apply, LinearMap.restrict_apply, MonoidHom.comp_apply,
      coe_harmonicRep_apply, branchHarmonic_apply, map_mul]
    rw [coe_orthogonalBlockSucc, transpose_blockSucc, linearSubst_blockSucc_transpose_branchFactor,
      linearSubst_blockSucc_rename_castSucc]

/-- The intertwiner sends a harmonic polynomial to its branching harmonic. -/
@[simp]
theorem coe_branchHarmonicIntertwiningMap_apply (hm : 1 ≤ m) (hkl : k ≤ l)
    (p : harmonicSubmodule (Fin m) ℝ k) :
    (branchHarmonicIntertwiningMap hm hkl p : MvPolynomial (Fin (m + 1)) ℝ) =
      branchHarmonic m l k p := (rfl)

/-- For `m ≥ 1` and `k ≤ l`, the degree-`k` harmonics in `m` variables embed in the
restricted degree-`l` representation. -/
theorem branchHarmonicIntertwiningMap_injective (hm : 1 ≤ m) (hkl : k ≤ l) :
    Function.Injective (branchHarmonicIntertwiningMap hm hkl) := by
  intro p q h
  apply Subtype.ext
  apply branchHarmonic_injective hm l k
  simpa only [coe_branchHarmonicIntertwiningMap_apply] using congrArg Subtype.val h

open Representation

/-- The restriction of degree-`l` harmonics to the orthogonal group on the first `m`
coordinates is the direct sum of the harmonic representations of degrees zero through `l`.
The forward map assembles a harmonic polynomial from its branching components. -/
noncomputable def branchHarmonicEquiv (hm : 1 ≤ m) (l : ℕ) :
    (directSum fun k : Fin (l + 1) ↦ harmonicRep (Fin m) ℝ k).Equiv
      ((harmonicRep (Fin (m + 1)) ℝ l).comp (orthogonalBlockSucc ℝ m)) := by
  let f := IntertwiningMap.directSumToModule fun k : Fin (l + 1) ↦
    branchHarmonicIntertwiningMap hm (Nat.le_of_lt_succ k.isLt)
  apply f.ofBijective
  apply OrzechProperty.bijective_of_surjective_of_finrank_le f.toLinearMap
  · -- Compare ranges in the ambient polynomial ring, where spanning is already known.
    let H := harmonicSubmodule (Fin (m + 1)) ℝ l
    have hspan : H ≤ LinearMap.range (H.subtype ∘ₗ f.toLinearMap) := by
      conv_lhs => unfold H; rw [harmonicSubmodule_eq_iSup_map_branchHarmonic hm l]
      unfold f
      rw [LinearMap.range_comp, IntertwiningMap.directSumToModule_toLinearMap,
        DirectSum.range_toModule, Submodule.map_iSup]
      -- The underlying map of each intertwiner is the restriction of the branching map.
      simp only [branchHarmonicIntertwiningMap, ← LinearMap.range_comp,
        LinearMap.subtype_comp_restrict, LinearMap.range_domRestrict, le_refl]
    intro p
    obtain ⟨q, hq⟩ := hspan p.property
    exact ⟨q, Subtype.ext hq⟩
  · rw [Module.finrank_directSum, finrank_harmonicSubmodule_succ hm,
      ← Fin.sum_univ_eq_sum_range]

/-- On each summand the branching equivalence is the corresponding branching map. -/
@[simp↓]
theorem branchHarmonicEquiv_lof (hm : 1 ≤ m) (l : ℕ) (k : Fin (l + 1))
    (p : harmonicSubmodule (Fin m) ℝ k) :
    branchHarmonicEquiv hm l (DirectSum.lof ℝ (Fin (l + 1))
      (fun i ↦ harmonicSubmodule (Fin m) ℝ i) k p) =
      branchHarmonicIntertwiningMap hm (Nat.le_of_lt_succ k.isLt) p := by
  simp only [branchHarmonicEquiv, IntertwiningMap.coe_ofBijective,
    IntertwiningMap.directSumToModule_lof]

/-- The inverse branching equivalence sends a branching harmonic to its original summand. -/
@[simp]
theorem branchHarmonicEquiv_symm_branchHarmonicIntertwiningMap (hm : 1 ≤ m) (l : ℕ)
    (k : Fin (l + 1)) (p : harmonicSubmodule (Fin m) ℝ k) :
    (branchHarmonicEquiv hm l).symm
      (branchHarmonicIntertwiningMap hm (Nat.le_of_lt_succ k.isLt) p) =
      DirectSum.lof ℝ (Fin (l + 1)) (fun i ↦ harmonicSubmodule (Fin m) ℝ i) k p := by
  rw [← branchHarmonicEquiv_lof hm l k, Representation.Equiv.symm_apply_apply]

end TauCeti
