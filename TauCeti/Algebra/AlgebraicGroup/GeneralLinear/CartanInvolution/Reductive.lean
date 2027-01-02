/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CartanInvolution.ClosedOrbit
import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.GeneralLinear
import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer.GeneralLinear
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Ascent.Basic
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Points of linearly reductive subgroups of `GLₙ`

Let `G` be a linearly reductive closed subgroup of `GLₙ` over a field `k`. For a homomorphism
`k → ℝ`, the group `G(ℝ)` is conjugate in `GLₙ(ℝ)` to a self-adjoint linear group, and for a
homomorphism `k → ℂ`, the group `G(ℂ)` is conjugate in `GLₙ(ℂ)` to a group stable under the
conjugate transpose.

To prove this, write `G` as the stabilizer of a vector with closed orbit in a representation of
`GLₙ` (`exists_ker_coord_eq_stabilizerHopfIdeal_and_isClosed_range`, in the namespace
`TauCeti.GeneralLinear.ClosedImmersion`), and apply the theorem of Kempf and Ness to this vector.
The same argument gives the Cartan involutions of reductive groups over `ℝ`, see
`TauCeti.IsCartanInvolution.exists`.

## Main results

* `exists_isSelfAdjointLinearGroup_conj_smul_range_onPoints`, in the namespace
  `TauCeti.GeneralLinear.ClosedImmersion`: the real points of a linearly reductive subgroup of `GLₙ`
  are conjugate to a self-adjoint linear group.
* `TauCeti.GeneralLinear.ClosedImmersion.exists_forall_star_mem_conj_smul_range_onPoints_complex`:
  the complex points of a linearly reductive subgroup of `GLₙ` are conjugate to a group stable under
  the conjugate transpose.

## References

* G. D. Mostow, *Self-adjoint groups*, Ann. of Math. 62 (1955), 44–55.
* A. Borel and Harish-Chandra, *Arithmetic subgroups of algebraic groups*, Ann. of Math. 75 (1962),
  485–535, §§1–3.
* G. Kempf and L. Ness, *The length of vectors in representation spaces*, in Algebraic Geometry
  (Copenhagen 1978), Lecture Notes in Math. 732, Springer, 1979, 233–243.
-/

public section

open Matrix Matrix.GeneralLinearGroup
open scoped Pointwise TensorProduct

universe u v

namespace TauCeti.GeneralLinear.ClosedImmersion

/-- **The real points of a linearly reductive subgroup of `GLₙ` are conjugate to a self-adjoint
group.** Let `k` be a field with a homomorphism to `ℝ`, and let `G` be a linearly reductive group
over `k` with a closed immersion into `GLₙ`. There is `a` in `GLₙ(ℝ)` such that `a G(ℝ) a⁻¹` is a
self-adjoint linear group. -/
theorem exists_isSelfAdjointLinearGroup_conj_smul_range_onPoints {k : Type u} [Field k]
    [Algebra k ℝ] {H : Type v} [CommRing H] [HopfAlgebra k H] (e : ClosedImmersion k H)
    (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) :
    ∃ a : GL (Fin e.dim) ℝ,
      (MulAut.conj a • (e.onPoints ℝ).range).IsSelfAdjointLinearGroup := by
  obtain ⟨V, _, _, _, _, _, _, v, hker, hcl⟩ :=
    (e.baseChange ℝ).exists_kerOfSurjective_eq_stabilizerHopfIdeal_and_isClosed_range
      (hH.baseChange ℝ) ℂ
  have hrange : ((e.baseChange ℝ).onPoints ℝ).range = hopfIdealPointsSubgroup _
      (Comodule.stabilizerHopfIdeal ℝ (coordinateHopfAlgebra ℝ (e.baseChange ℝ).dim) v) ℝ := by
    ext g
    rw [← hker, ← SetLike.mem_coe, MonoidHom.coe_range, mem_range_onPoints_iff,
      mem_hopfIdealPointsSubgroup_iff_generalLinearToPoint]
    simp only [HopfIdeal.mem_kerOfSurjective]
  -- The dimension of `e.baseChange ℝ` is `e.dim` by definition, so the two ranges are subgroups of
  -- the same group. They agree because base change does not change the matrix of a point.
  have hbase : ((e.baseChange ℝ).onPoints ℝ).range = (e.onPoints ℝ).range := by
    refine Subgroup.ext fun g ↦ ⟨?_, fun ⟨x, hx⟩ ↦ ⟨_, (e.onPoints_baseChange ℝ ℝ x).trans hx⟩⟩
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := AlgHom.baseChangePointsMulEquiv.surjective y
    exact ⟨x, (e.onPoints_baseChange ℝ ℝ x).symm.trans hy⟩
  obtain ⟨a, ha⟩ := exists_isSelfAdjointLinearGroup_conj_smul_hopfIdealPointsSubgroup hcl
  rw [← hrange, hbase] at ha
  exact ⟨a, ha⟩

/-- **The complex points of a linearly reductive subgroup of `GLₙ` are conjugate to a star-stable
group.** Let `k` be a field with a homomorphism to `ℂ`, and let `G` be a linearly reductive group
over `k` with a closed immersion into `GLₙ`. There is `a` in `GLₙ(ℂ)` such that `a G(ℂ) a⁻¹` is
stable under the conjugate transpose. -/
theorem exists_forall_star_mem_conj_smul_range_onPoints_complex {k : Type u} [Field k]
    [Algebra k ℂ] {H : Type v} [CommRing H] [HopfAlgebra k H] (e : ClosedImmersion k H)
    (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) :
    ∃ a : GL (Fin e.dim) ℂ, ∀ g ∈ MulAut.conj a • (e.onPoints ℂ).range,
      star g ∈ MulAut.conj a • (e.onPoints ℂ).range := by
  obtain ⟨m, φ, w, hker, hcl⟩ :=
    e.exists_ker_coord_eq_stabilizerHopfIdeal_and_isClosed_range hH
  obtain ⟨a, ha⟩ := exists_forall_matrixHom_star_mulVec_eq_complex φ
    (isClosed_range_matrixHom_mulVec_of_isAlgClosed φ w hcl ℂ)
  -- The complex points of `a G a⁻¹` are the matrices that fix the translate of `w` by `a`.
  have hmem (g : GL (Fin e.dim) ℂ) : g ∈ MulAut.conj a • (e.onPoints ℂ).range ↔
      (matrixHom φ ℂ g).val *ᵥ (matrixHom φ ℂ a).val *ᵥ (algebraMap k ℂ ∘ w) =
        (matrixHom φ ℂ a).val *ᵥ (algebraMap k ℂ ∘ w) := by
    rw [mem_conj_smul, ← SetLike.mem_coe, MonoidHom.coe_range,
      e.mem_range_onPoints_iff_mulVec_eq φ w hker]
    simp only [map_mul, map_inv, Units.val_mul, ← mulVec_mulVec]
    exact ⟨fun h ↦ by rw [← GeneralLinearGroup.mulVec_inv_mulVec (matrixHom φ ℂ a) (_ *ᵥ _), h],
      fun h ↦ by rw [h, GeneralLinearGroup.inv_mulVec_mulVec]⟩
  exact ⟨a, fun g hg ↦ (hmem _).2 (ha g ((hmem g).1 hg))⟩

end TauCeti.GeneralLinear.ClosedImmersion
