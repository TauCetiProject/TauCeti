/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Basic
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# The fixed-point index as a local degree of the map

Let `E` be a finite-dimensional real normed space of dimension `n`, `U ⊆ E` open, `f : U → E`
continuous and `c ∈ E`. By definition the fixed-point index of `f` is the local degree at `0` of
the displacement `z ↦ z - f z`. This file compares it with the local degree of `f` itself at `c`:

`i(f) = (-1) ^ n · deg_c f`

(`ContinuousMap.fixedPointIndex_eq_neg_one_pow_mul_localDegree`), provided the points `(t, z)` with
`f z = c + t (z - c)`, `t ∈ [0, 1]`, form a compact subset of `[0, 1] × U`. Indeed the maps
`z ↦ c + t (z - c) - f z` form a homotopy from `z ↦ c - f z` to the displacement whose zeros are
exactly these points, and `z ↦ c - f z` is `f` followed by the point reflection `y ↦ c - y`, which
carries `c` to `0` and has local index `sign det (-1) = (-1) ^ n` there
(`TauCeti.HomologicalOrientation.localDegree_comp_of_preimage_eq_singleton`).

The hypothesis holds when `f` maps the points of `U` outside a compact set `Q ⊆ U` out of a convex
set `C ⊇ U` containing `c`: then `f z = c + t (z - c) ∈ C` forces `z ∈ Q`. For a map of an open
simplex which sends the points near the boundary out of the simplex, the identity counts the fixed
points inside the simplex, up to the sign `(-1) ^ n`, by the number of times the map covers the
simplex. This is how the fixed points of a Hopf modification of a simplicial approximation inside
an open simplex are to be counted
(`TauCeti.AlgebraicTopology.SimplicialComplex.Realization.HopfModification`).

## Main results

* `ContinuousMap.fixedPointIndex_eq_neg_one_pow_mul_localDegree`: `i(f) = (-1) ^ n · deg_c f`.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5 and §6.
* H. Hopf, *Über die algebraische Anzahl von Fixpunkten*, Math. Z. 29 (1929), 493–524.
-/

public section

noncomputable section

open Module Set Topology TauCeti TopologicalSpace

namespace ContinuousMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Opens E}

/-- **The fixed-point index as a local degree of the map.** For `f : U → E` and `c ∈ E`, if the
points `(t, z)` of `[0, 1] × U` with `f z = c + t (z - c)` form a compact set, then the fixed-point
index of `f` is `(-1) ^ n` times the local degree of `f` at `c`, in any orientation `o` of `E`
restricted to `U` on the source. -/
theorem fixedPointIndex_eq_neg_one_pow_mul_localDegree {n : ℕ}
    (o : HomologicalOrientation E E n) (hn : finrank ℝ E = n) (f : C(U, E)) (c : E)
    (hK : IsCompact {p : unitInterval × U | f p.2 = AffineMap.lineMap c (p.2 : E) (p.1 : ℝ)}) :
    f.fixedPointIndex = (-1) ^ n * (o.comap U.isOpenEmbedding').localDegree o hn f c := by
  -- The point reflection `y ↦ c - y`, which carries `c` to `0`.
  let A : C(E, E) := ⟨fun y ↦ c - y, continuous_const.sub continuous_id⟩
  have hAc : A c = 0 := sub_self c
  have hA : A ⁻¹' {A c} = {c} := by
    ext y
    simp [A, sub_eq_zero, eq_comm]
  -- The maps `z ↦ c + t (z - c) - f z` join `z ↦ c - f z` to the displacement of `f`.
  let D : (A.comp f).Homotopy f.displacement :=
    { toFun := fun p ↦ (1 - (p.1 : ℝ)) • c + (p.1 : ℝ) • (p.2 : E) - f p.2
      continuous_toFun := by fun_prop
      map_zero_left := fun z ↦ by simp [A]
      map_one_left := fun z ↦ by simp }
  have hD :
      D ⁻¹' {0} = {p : unitInterval × U | f p.2 = AffineMap.lineMap c (p.2 : E) (p.1 : ℝ)} := by
    ext p
    rw [mem_preimage, mem_singleton_iff, mem_ofPred_eq, AffineMap.lineMap_apply_module]
    exact sub_eq_zero.trans eq_comm
  have hdet : (-ContinuousLinearMap.id ℝ E).det = (-1) ^ n := by
    rw [← neg_one_smul ℝ (ContinuousLinearMap.id ℝ E), ContinuousLinearMap.det_smul,
      ContinuousLinearMap.det_id, mul_one, hn]
  have hindex : o.localIndex o A c = (-1) ^ n := by
    have hA' : HasFDerivAt A (-ContinuousLinearMap.id ℝ E) c := (hasFDerivAt_id c).const_sub c
    rw [o.localIndex_eq_sign_det hn hA' (by simp [hdet]), hdet]
    rcases Nat.even_or_odd n with he | ho
    · simp [he.neg_one_pow]
    · simp [ho.neg_one_pow]
  rw [fixedPointIndex_eq_localDegree o hn f,
    ← (o.comap U.isOpenEmbedding').localDegree_eq_of_homotopy_of_isCompact o hn hn D (hD ▸ hK),
    ← hAc, (o.comap U.isOpenEmbedding').localDegree_comp_of_preimage_eq_singleton o o hn hn hn f hA,
    hindex]

end ContinuousMap
