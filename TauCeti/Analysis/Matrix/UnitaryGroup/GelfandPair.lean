/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.MeasureTheory.Group.Convolution.GelfandPair
import TauCeti.Analysis.InnerProductSpace.IsometricSMul
import TauCeti.Analysis.Matrix.UnitaryGroup.Transitive
import TauCeti.Analysis.Matrix.UnitaryGroup.Transpose
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The Gel'fand pair `(U(n), K_η)`

Let `K_η` be the stabilizer in `U(n)` of a vector `η ∈ ℂⁿ`. For every Haar measure on `U(n)`,
`(U(n), K_η)` is a Gel'fand pair: convolution of continuous compactly supported
bi-`K_η`-invariant functions on `U(n)` is commutative. This holds for every `n` and every `η`, and
in the same way for the orthogonal group `O(n)` acting on `ℝⁿ`. The theorem is stated for unitary
matrices over `𝕜 = ℝ` or `ℂ` indexed by any finite type.

The proof is Gel'fand's criterion (`MeasureTheory.Measure.isGelfandPair_of_antiAut`). When the
coordinates of `η` are real, the anti-automorphism is the transposition `g ↦ gᵀ`, which preserves
`⟪η, g η⟫` and hence every double coset of `K_η`
(`EuclideanSpace.exists_mul_mul_eq_iff_inner_unitaryGroup`). Every `η` is moved by a unitary `u` to
a vector with real coordinates, and the anti-automorphism is then transposition conjugated by `u`.

## Main results

* `MeasureTheory.Measure.isGelfandPair_unitaryGroup_stabilizer`: `(U(n), K_η)` is a Gel'fand pair
  for every Haar measure on `U(n)` and every `η`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §11.2.2, p. 295.
* A. U. Klimyk and N. Ja. Vilenkin, *Representations of Lie Groups and Special Functions*, in
  Encyclopaedia of Mathematical Sciences 59, Springer, 1995, Part II, Chapter 2, §2.8, p. 182.
* B. Braams, `lean-SFVK`, <https://github.com/bjbraams/lean-SFVK>, `SFVK/Spheres/Unitary.lean`,
  whose proof by conjugated transposition is adapted here.
-/

public section

open MeasureTheory
open scoped InnerProductSpace Matrix.UnitaryGroup

namespace MeasureTheory.Measure

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- **`(U(n), K_η)` is a Gel'fand pair.** For every Haar measure `μ` on the group `U(n)` of unitary
matrices over `𝕜 = ℝ` or `ℂ` and every `η ∈ 𝕜ⁿ`, convolution of continuous compactly supported
functions on `U(n)` that are invariant under left and right translation by the stabilizer `K_η` of
`η` is commutative. -/
theorem isGelfandPair_unitaryGroup_stabilizer [MeasurableSpace (Matrix.unitaryGroup ι 𝕜)]
    [BorelSpace (Matrix.unitaryGroup ι 𝕜)] (μ : Measure (Matrix.unitaryGroup ι 𝕜))
    [μ.IsHaarMeasure] (η : EuclideanSpace 𝕜 ι) :
    μ.IsGelfandPair (MulAction.stabilizer (Matrix.unitaryGroup ι 𝕜) η) := by
  obtain ⟨u, hu⟩ := η.exists_star_ofLp_unitaryGroup_smul_eq
  -- transposition, conjugated by `u`
  let e := MulAut.conj u
  refine μ.isGelfandPair_of_antiAut _
    (σ := fun g ↦ e.symm (Matrix.UnitaryGroup.transpose (e g)))
    ?_ (fun g h ↦ ?_) (fun g ↦ ?_) fun g ↦ ?_
  · simp only [e, MulAut.conj_symm_apply, MulAut.conj_apply]
    fun_prop
  · rw [map_mul, Matrix.UnitaryGroup.transpose_mul, map_mul]
  · rw [MulEquiv.apply_symm_apply, Matrix.UnitaryGroup.transpose_transpose,
      MulEquiv.symm_apply_apply]
  · refine (η.exists_mul_mul_eq_iff_inner_unitaryGroup _ _).2 ?_
    rw [← TauCeti.inner_smul_smul_of_isIsometricSMul (𝕜 := 𝕜) u η (g • η),
      ← TauCeti.inner_smul_smul_of_isIsometricSMul (𝕜 := 𝕜) u η (_ • η)]
    simp only [e, MulAut.conj_symm_apply, MulAut.conj_apply, mul_smul, smul_inv_smul,
      inv_smul_smul, Matrix.UnitaryGroup.inner_transpose_smul, hu, WithLp.toLp_ofLp]

end MeasureTheory.Measure
