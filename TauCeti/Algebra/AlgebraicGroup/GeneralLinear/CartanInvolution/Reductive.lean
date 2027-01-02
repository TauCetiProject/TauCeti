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
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Star
import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
import TauCeti.Topology.Algebra.PointTopology.RealComponents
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

/-- If the matrices of the `A`-valued points of a closed subgroup of `GLₙ` are those that fix a
vector `v`, then the matrices of their conjugates by `a` are those that fix the translate of `v`
by `a`. -/
private theorem mem_conj_smul_range_onPoints_iff {k : Type u} [Field k] {H : Type v} [CommRing H]
    [HopfAlgebra k H] (e : ClosedImmersion k H) {m : ℕ}
    (φ : coordinateHopfAlgebra k m →ₐc[k] coordinateHopfAlgebra k e.dim) {A : Type*} [CommRing A]
    [Algebra k A] {v : Fin m → A}
    (h : ∀ g, g ∈ Set.range (e.onPoints A) ↔ (matrixHom φ A g).val *ᵥ v = v)
    (a g : GL (Fin e.dim) A) :
    g ∈ MulAut.conj a • (e.onPoints A).range ↔
      (matrixHom φ A g).val *ᵥ (matrixHom φ A a).val *ᵥ v = (matrixHom φ A a).val *ᵥ v := by
  rw [mem_conj_smul, ← SetLike.mem_coe, MonoidHom.coe_range, h]
  simp only [map_mul, map_inv, Units.val_mul, ← mulVec_mulVec]
  exact ⟨fun h ↦ by rw [← GeneralLinearGroup.mulVec_inv_mulVec (matrixHom φ A a) (_ *ᵥ _), h],
    fun h ↦ by rw [h, GeneralLinearGroup.inv_mulVec_mulVec]⟩

/-- **The real points of a linearly reductive subgroup of `GLₙ` are conjugate to a self-adjoint
group.** Let `k` be a field with a homomorphism to `ℝ`, and let `G` be a linearly reductive group
over `k` with a closed immersion into `GLₙ`. There is `a` in `GLₙ(ℝ)` such that `a G(ℝ) a⁻¹` is a
self-adjoint linear group. -/
theorem exists_isSelfAdjointLinearGroup_conj_smul_range_onPoints {k : Type u} [Field k]
    [Algebra k ℝ] {H : Type v} [CommRing H] [HopfAlgebra k H] (e : ClosedImmersion k H)
    (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) :
    ∃ a : GL (Fin e.dim) ℝ,
      (MulAut.conj a • (e.onPoints ℝ).range).IsSelfAdjointLinearGroup := by
  obtain ⟨m, φ, w, hw, hcl⟩ := e.exists_mem_range_onPoints_iff_and_isClosed_range hH
  obtain ⟨a, ha⟩ := exists_forall_matrixHom_star_mulVec_eq φ hcl
  have hmem := mem_conj_smul_range_onPoints_iff e φ (hw ℝ) a
  -- The real matrices act on real vectors in the same way over `ℝ` and over `ℂ`.
  have hreal (g : GL (Fin e.dim) ℝ) (x : Fin m → ℝ) :
      (matrixHom φ ℂ (map (algebraMap ℝ ℂ) g)).val *ᵥ (Complex.ofReal ∘ x) =
        Complex.ofReal ∘ ((matrixHom φ ℝ g).val *ᵥ x) := by
    rw [← map_algebraMap_matrixHom, val_map_apply, Complex.coe_algebraMap]
    exact map_ofReal_mulVec _ _
  have hcont := e.isClosedEmbedding_onPoints ℝ
  have : Algebra.FiniteType k H :=
    .of_surjective (e.coord : coordinateHopfAlgebra k e.dim →ₐ[k] H) e.surjective
  refine ⟨a, ?_, fun g hg ↦ (hmem _).2 ?_, ?_⟩
  · have hconj : ⇑(MulAut.conj a : GL (Fin e.dim) ℝ →* GL (Fin e.dim) ℝ) =
        (ContinuousAut.conj a).toHomeomorph := by
      ext1
      simp
    rw [← map_conj_eq_conj_smul, Subgroup.coe_map, MonoidHom.coe_range, hconj]
    exact (ContinuousAut.conj a).toHomeomorph.isClosedMap _ hcont.isClosed_range
  · have h := ha (map (algebraMap ℝ ℂ) g) (by rw [hreal, (hmem g).1 hg])
    rw [GeneralLinearGroup.star_map (by simp), hreal] at h
    exact Complex.ofReal_injective.comp_left h
  · have hc : Continuous fun x ↦ (⟨a * e.onPoints ℝ x * a⁻¹, by simp [mul_assoc]⟩ :
        (MulAut.conj a • (e.onPoints ℝ).range : Subgroup (GL (Fin e.dim) ℝ))) :=
      ((continuous_const.mul hcont.continuous).mul continuous_const).subtype_mk _
    refine hc.finite_connectedComponents_of_surjective fun ⟨g, hg⟩ ↦ ?_
    obtain ⟨x, hx⟩ := (mem_conj_smul _ _ _).1 hg
    exact ⟨x, Subtype.ext (by simp [hx, mul_assoc])⟩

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
  have hmem := mem_conj_smul_range_onPoints_iff e φ
    (e.mem_range_onPoints_iff_mulVec_eq φ w hker (A := ℂ)) a
  exact ⟨a, fun g hg ↦ (hmem _).2 (ha g ((hmem g).1 hg))⟩

end TauCeti.GeneralLinear.ClosedImmersion
