/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import TauCeti.Algebra.Module.Lattice.LengthIndex
public import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule
import TauCeti.LinearAlgebra.Basis.RangeSpan
import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Lattice
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Determinant

/-!
# The index of a lattice in its dual is the valuation of the Gram determinant

Let `R` be a noetherian domain of dimension at most one with fraction field `K`, for instance a
discrete valuation ring, and let `B` be a nondegenerate `ε`-hermitian form on a `K`-space `V`,
`B w v = ε σ (B v w)` with `ε = ±1`, where `σ` maps `R` into itself. For a full lattice `L` of `V`
with an `R`-basis `b`, the index of `L` in its dual `L^∨ = {x | B x y ∈ R for all y ∈ L}` is

`idx(L^∨, L) = v(det (B (bᵢ) (bⱼ)))`, with `v = log ∘ Ring.ordFrac R`

(`LinearMap.lengthIndex_dualSubmodule_self_eq_log_ordFrac_det`). The form need not be `R`-valued
on `L`, so neither lattice need contain the other, and the index `Submodule.lengthIndex` is an
integer that may be negative. Symmetric and alternating bilinear forms are the case `σ = id`.

The analogue for the cardinality of the quotient `N^∨ / N` of a `ℤ`-lattice with a bilinear form is
`LinearMap.BilinForm.relIndex_dualSubmodule_eq_natAbs_det`.

## Main statements

* `LinearMap.lengthIndex_dualSubmodule_self_eq_log_ordFrac_det`: `idx(L^∨, L)` is the valuation of
  the Gram determinant of any basis of `L`.
-/

public section

open Module

namespace LinearMap

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [Nontrivial R]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V] {σ : K →+* K}
  {B : V →ₛₗ[σ] V →ₗ[K] K} {hσ : ∀ r : R, σ (algebraMap R K r) ∈ (1 : Submodule R K)} {ε : ℤˣ}

/-- **The index of a lattice in its dual is the valuation of the Gram determinant.** For a
nondegenerate `ε`-hermitian form `B` and an `R`-basis `b` of a full lattice `L`,
`idx(L^∨, L) = v(det (B (bᵢ) (bⱼ)))`, where `v = log ∘ Ring.ordFrac R` is the normalized valuation
of `K` when `R` is a discrete valuation ring. The Gram matrix is that of `B` in the `K`-basis of
`V` extended from `b`. The form need not be integral on `L`. -/
theorem lengthIndex_dualSubmodule_self_eq_log_ordFrac_det
    (hB : ∀ v w, B w v = ε • σ (B v w)) (hnd : B.SeparatingLeft) (L : Submodule R V)
    [L.IsFullLattice K] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι R L) :
    Submodule.lengthIndex (B.dualSubmodule hσ L) L = WithZero.log (Ring.ordFrac R
      (toMatrix₂ (b.extendOfIsFullLattice K) (b.extendOfIsFullLattice K) B).det) := by
  have := isFullLattice_dualSubmodule (hσ := hσ) hB hnd L
  have hspan := b.span_range_extendOfIsFullLattice (K := K)
  set b' := b.extendOfIsFullLattice K
  -- `g y` is the vector with coordinates `(B (b'ᵢ) y)ᵢ` in `b'`. Its matrix in `b'` is the Gram
  -- matrix, and `L^∨` is the preimage of `L` under `g`.
  let g : V →ₗ[K] V := b'.equivFun.symm.toLinearMap ∘ₗ LinearMap.pi fun i ↦ B (b' i)
  have hgB (y : V) (i : ι) : b'.repr (g y) i = B (b' i) y := by
    simp only [g, ← Basis.equivFun_apply, comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, pi_apply]
  have hg : toMatrix b' b' g = toMatrix₂ b' b' B := by
    ext i j
    rw [toMatrix_apply, hgB, toMatrix₂_apply]
  -- The Gram matrix of a nondegenerate `ε`-hermitian form is invertible.
  let S : TauCeti.SignedHermitianSpace K V σ ε := ⟨B, hB, hnd⟩
  have hdet : LinearMap.det g ≠ 0 := by
    rw [← det_toMatrix b', hg]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (S.isUnit_toMatrix₂ b')).ne_zero
  have hcomap : B.dualSubmodule hσ L = L.comap (g.restrictScalars R) := by
    ext y
    rw [← hspan, mem_dualSubmodule_span, Set.forall_mem_range, Submodule.mem_comap,
      restrictScalars_apply, b'.mem_span_range_iff_forall_repr_mem]
    simp only [hgB]
    exact forall_congr' fun i ↦ (apply_mem_one_comm hσ hB).trans Submodule.mem_one
  have hmap : (B.dualSubmodule hσ L).map (g.restrictScalars R) = L := by
    have := Module.Finite.of_basis b'
    rw [hcomap, Submodule.map_comap_eq_of_surjective]
    exact (equivOfDetNeZero g hdet).surjective
  have h := Submodule.lengthIndex_map_right_self_eq_log_ordFrac_det K (B.dualSubmodule hσ L) hdet
  rwa [hmap, ← det_toMatrix b', hg] at h

end LinearMap
