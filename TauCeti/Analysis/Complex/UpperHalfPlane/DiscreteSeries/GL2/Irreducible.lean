/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.GL2.Basic
public import TauCeti.RepresentationTheory.Continuous.Irreducible
import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.Irreducible
import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.KType
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.RepresentationTheory.Continuous.Unitary.Induced.Irreducible

/-!
# Irreducibility of the discrete series of `GL(2, ℝ)`

For `n ≥ 2` and every `μ ∈ ℂ` the representation `D_n(μ)` of `GL(2, ℝ)`
(`TauCeti.gl2DiscreteSeries n μ`) is topologically irreducible
(`TauCeti.isTopologicallyIrreducible_gl2DiscreteSeries`).

The twist by `|det| ^ (μ / 2)` does not change the invariant subspaces, so it is enough to treat
`D_n(0)`, which is induced from the extension `π⁺` of the holomorphic discrete series to
`GL(2, ℝ)⁺`. By Mackey's criterion (`ContRepresentation.isTopologicallyIrreducible_induced`) it is
irreducible if `π⁺` has no nonzero bounded intertwining map `S` to its conjugates by the matrices
of negative determinant. Up to an element of `GL(2, ℝ)⁺` such a matrix is `J = diag(-1, 1)`, and
`J⁻¹ r_θ J = r_{-θ}` for the rotations `r_θ`. So `S` maps the highest weight vector of `A²_n`, of
weight `-n`, to a vector of weight `n`. But all weights of `A²_n` are negative, so `S` kills the
highest weight vector, and then `S = 0` because `π⁺` is irreducible.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, in *Motives*, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 399–400 (the representations
  `D_n(μ)`, there written `D_l ⊗ |det| ^ t` with `l = n - 1` and `t = μ / 2`, and the statement that
  they are irreducible).
-/

public section

open Matrix ContRepresentation
open Matrix.SpecialLinearGroup (rotation toGLPos)
open UpperHalfPlane (J J_notMem_glPos)
open TauCeti.UpperHalfPlane (inv_J_mul_rotation_mul_J)
open scoped MatrixGroups

namespace TauCeti

variable {n : ℕ} {μ : ℂ}

/-- The extension of the holomorphic discrete series of weight `n ≥ 2` to `GL(2, ℝ)⁺` is
topologically irreducible. -/
theorem isTopologicallyIrreducible_gl2PosDiscreteSeries (hn : 2 ≤ n) :
    (gl2PosDiscreteSeries n).IsTopologicallyIrreducible := by
  have h := (isTopologicallyIrreducible_iff_forall_closed_invariant _).1
    (isTopologicallyIrreducible_holomorphicDiscreteSeriesContRepresentation hn)
  refine (isTopologicallyIrreducible_iff_forall_closed_invariant _).2 ⟨h.1, fun W hW hinv ↦
    h.2 W hW fun g v hv ↦ ?_⟩
  rw [holomorphicDiscreteSeriesContRepresentation_apply, ← gl2PosDiscreteSeries_toGLPos]
  exact hinv _ v hv

/-- The extension of the holomorphic discrete series to `GL(2, ℝ)⁺` has no nonzero intertwining map
to its conjugates by matrices of negative determinant. -/
private theorem eq_zero_of_intertwines_conj (hn : 2 ≤ n) {g : GL (Fin 2) ℝ} (hg : g ∉ GL(2, ℝ)⁺)
    (S : discreteSeriesSpace n →L[ℂ] discreteSeriesSpace n)
    (hS : ∀ k v, S (gl2PosDiscreteSeries n k v) =
      gl2PosDiscreteSeries n (MulAut.conjNormal g⁻¹ k) (S v)) : S = 0 := by
  -- `g = J * h` with `h` of positive determinant
  have hh : J⁻¹ * g ∈ GL(2, ℝ)⁺ :=
    (Subgroup.mul_mem_iff_of_index_two (GLPos.index_eq_two (Fin 2) ℝ)).2
      (iff_of_false (mt (inv_mem_iff (x := J)).1 J_notMem_glPos) hg)
  let h : GL(2, ℝ)⁺ := ⟨J⁻¹ * g, hh⟩
  let e := discreteSeriesWeightVector hn 0
  -- `π⁺(h) (S e)` has weight `n`
  have hweight : gl2PosDiscreteSeries n h (S e) ∈
      (holomorphicDiscreteSeriesContRepresentation n).rotationWeightSpace n := by
    refine mem_rotationWeightSpace.2 fun θ ↦ ?_
    have hconj : h * MulAut.conjNormal g⁻¹ (toGLPos (rotation (-θ))) =
        toGLPos (rotation θ) * h := by
      have hJ : J⁻¹ * ((toGLPos (rotation (-θ)) : GL(2, ℝ)⁺) : GL (Fin 2) ℝ) * J =
          (toGLPos (rotation θ) : GL(2, ℝ)⁺) := by
        simpa only [SpecialLinearGroup.coe_toGLPos, neg_neg] using inv_J_mul_rotation_mul_J (-θ)
      ext1
      rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hJ, MulAut.conjNormal_apply]
      simp only [h]
      group
    calc holomorphicDiscreteSeriesContRepresentation n (rotation θ)
          (gl2PosDiscreteSeries n h (S e))
        = gl2PosDiscreteSeries n (toGLPos (rotation θ) * h) (S e) := by
          rw [holomorphicDiscreteSeriesContRepresentation_apply, ← gl2PosDiscreteSeries_toGLPos,
            map_mul, mul_apply_eq_comp]
      _ = gl2PosDiscreteSeries n h (S (gl2PosDiscreteSeries n (toGLPos (rotation (-θ))) e)) := by
          rw [← hconj, map_mul, mul_apply_eq_comp, hS]
      _ = gl2PosDiscreteSeries n h (S (Complex.exp (n * θ * Complex.I) • e)) := by
          rw [gl2PosDiscreteSeries_toGLPos,
            holomorphicDiscreteSeries_rotation_discreteSeriesWeightVector]
          congr 4
          push_cast
          ring
      _ = Complex.exp ((n : ℤ) * θ * Complex.I) • gl2PosDiscreteSeries n h (S e) := by
          rw [map_smul, map_smul, Int.cast_natCast]
  rw [rotationWeightSpace_holomorphicDiscreteSeries_eq_bot fun j ↦ by omega,
    Submodule.mem_bot] at hweight
  have hSe : S e = 0 := isUnitary_gl2PosDiscreteSeries.injective h (by rw [hweight, map_zero])
  -- the kernel of `S` is a closed invariant subspace containing `e ≠ 0`
  have hker := ((isTopologicallyIrreducible_iff_forall_closed_invariant _).1
    (isTopologicallyIrreducible_gl2PosDiscreteSeries hn)).2 S.ker S.isClosed_ker fun k v hv ↦ by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv ⊢
      rw [hS, hv, map_zero]
  rcases hker with hbot | htop
  · exact absurd ((Submodule.eq_bot_iff _).1 hbot e hSe) (discreteSeriesWeightVector_ne_zero hn 0)
  · exact ContinuousLinearMap.ext fun v ↦ LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top)

/-- **The discrete series of `GL(2, ℝ)` is topologically irreducible**: for `n ≥ 2` and every
complex number `μ`, the closed subspaces invariant under `D_n(μ)` are trivial. -/
theorem isTopologicallyIrreducible_gl2DiscreteSeries (hn : 2 ≤ n) (μ : ℂ) :
    (gl2DiscreteSeries n μ).IsTopologicallyIrreducible := by
  have h := (isTopologicallyIrreducible_iff_forall_closed_invariant _).1
    (isTopologicallyIrreducible_induced isUnitary_gl2PosDiscreteSeries
      (isTopologicallyIrreducible_gl2PosDiscreteSeries hn) fun _ hg ↦
        eq_zero_of_intertwines_conj hn hg)
  refine (isTopologicallyIrreducible_iff_forall_closed_invariant _).2 ⟨h.1, fun W hW hinv ↦
    h.2 W hW fun g f hf ↦ ?_⟩
  -- the two actions differ by a nonzero scalar
  have hc : ((|g.det.val| : ℝ) : ℂ) ^ (μ / 2) ≠ 0 := by
    simpa using (GeneralLinearGroup.normDetCpowCharacter (Fin 2) ℝ (μ / 2) g).ne_zero
  have hg := hinv g f hf
  rwa [gl2DiscreteSeries_apply, W.smul_mem_iff hc] at hg

end TauCeti
