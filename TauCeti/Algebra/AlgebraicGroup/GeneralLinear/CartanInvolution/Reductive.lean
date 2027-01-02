/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CartanInvolution
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CartanInvolution.ClosedOrbit
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.Closed
import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.GeneralLinear
import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.Reductive
import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer.GeneralLinear
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Existence of Cartan involutions of reductive groups

Every reductive group `G` over `ℝ` has a Cartan involution (`TauCeti.IsCartanInvolution.exists`).
The theorem holds for all linearly reductive groups of finite type, connected or not
(`TauCeti.IsCartanInvolution.exists_of_isLinearlyReductive`).

To prove it, embed `G` in some `GLₙ`. As `G` is linearly reductive, it is the stabilizer of a vector
with closed orbit in a representation of `GLₙ`
(`TauCeti.HopfIdeal.exists_isClosed_orbit_of_isLinearlyReductive`), and such stabilizers have Cartan
involutions by the theorem of Kempf and Ness
(`TauCeti.GeneralLinear.exists_isCartanInvolution_quotient_stabilizerHopfIdeal`).

The same argument describes the groups of points of a linearly reductive closed subgroup `G` of
`GLₙ`. Over `ℝ`, the group `G(ℝ)` is conjugate in `GLₙ(ℝ)` to a self-adjoint linear group, and over
a field with a homomorphism to `ℂ`, the group `G(ℂ)` is conjugate in `GLₙ(ℂ)` to a group stable
under the conjugate transpose.

## Main results

* `TauCeti.IsCartanInvolution.exists`: a reductive group over `ℝ` has a Cartan involution.
* `TauCeti.IsCartanInvolution.exists_of_isLinearlyReductive`: so does a linearly reductive group of
  finite type.
* `exists_isSelfAdjointLinearGroup_conj_smul_range_onPoints`, in the namespace
  `TauCeti.GeneralLinear.ClosedImmersion`: the real points of a linearly reductive subgroup of `GLₙ`
  over `ℝ` are conjugate to a self-adjoint linear group.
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

open CategoryTheory Matrix Matrix.GeneralLinearGroup
open scoped Pointwise TensorProduct

universe u v

namespace TauCeti

/-- A linearly reductive closed subgroup of `GLₙ` over `ℝ` is the stabilizer of a vector with closed
orbit. This is `HopfIdeal.exists_isClosed_orbit_of_isLinearlyReductive` for the kernel of a closed
immersion. -/
private theorem GeneralLinear.ClosedImmersion.exists_stabilizerHopfIdeal_eq_kerOfSurjective
    {H : Type v} [CommRing H] [HopfAlgebra ℝ H] (e : GeneralLinear.ClosedImmersion ℝ H)
    (hH : Coalgebra.IsLinearlyReductive.{0, v, 0} ℝ H) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V)
      (_ : Comodule ℝ (GeneralLinear.coordinateHopfAlgebra ℝ e.dim) V) (v : V),
      Comodule.stabilizerHopfIdeal ℝ (GeneralLinear.coordinateHopfAlgebra ℝ e.dim) v =
          HopfIdeal.kerOfSurjective e.coord e.surjective ∧
        IsClosed (Set.range (PrimeSpectrum.comap (Comodule.orbitCoordinates (R := ℝ)
          (H := GeneralLinear.coordinateHopfAlgebra ℝ e.dim) v).toRingHom)) := by
  obtain ⟨V, _, _, _, _, v, hv, -, hcl⟩ := HopfIdeal.exists_isClosed_orbit_of_isLinearlyReductive
    (H := .of ℝ (GeneralLinear.coordinateHopfAlgebra ℝ e.dim))
    (HopfIdeal.kerOfSurjective e.coord e.surjective)
    ((Coalgebra.isLinearlyReductive_iff_of_coalgEquiv ℝ
      (HopfIdeal.kerLiftBialgEquiv e.coord e.surjective).toCoalgEquiv).2 hH)
  exact ⟨V, _, _, _, v, hv, hcl⟩

/-- **A linearly reductive group over `ℝ` has a Cartan involution.** The group is affine of finite
type and need not be connected. -/
theorem IsCartanInvolution.exists_of_isLinearlyReductive (H : CommHopfAlgCat.{0} ℝ)
    [Algebra.FiniteType ℝ H] (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} ℝ H) :
    ∃ θ : H ≅ H, IsCartanInvolution θ := by
  obtain ⟨e⟩ : Nonempty (GeneralLinear.ClosedImmersion ℝ H) := inferInstance
  obtain ⟨V, _, _, _, v, hv, hcl⟩ := e.exists_stabilizerHopfIdeal_eq_kerOfSurjective hH
  let _ : TopologicalSpace (ℂ ⊗[ℝ] V) := moduleTopology ℂ _
  have : IsModuleTopology ℂ (ℂ ⊗[ℝ] V) := ⟨rfl⟩
  obtain ⟨θ, hθ⟩ := GeneralLinear.exists_isCartanInvolution_quotient_stabilizerHopfIdeal
    (Comodule.isClosed_range_endOfPoint_tmul (K := ℂ) hcl)
  let i := _root_.CommHopfAlgCat.isoMk
    (HopfIdeal.kerLiftBialgEquivOfEq e.coord e.surjective hv.symm)
  exact ⟨_, (isCartanInvolution_conj_iff i).2 hθ⟩

/-- **Every reductive group over `ℝ` has a Cartan involution.** -/
theorem IsCartanInvolution.exists (H : FiniteTypeCommHopfAlgCat.{0, 0} ℝ)
    (hH : reductiveCommHopfAlgProperty ℝ H) : ∃ θ : H.obj ≅ H.obj, IsCartanInvolution θ :=
  have : Algebra.FiniteType ℝ H.obj := H.property
  IsCartanInvolution.exists_of_isLinearlyReductive H.obj
    ((linearlyReductiveCommHopfAlgProperty_iff ℝ H.obj).1 hH.linearlyReductive)

namespace GeneralLinear.ClosedImmersion

/-- **The real points of a linearly reductive subgroup of `GLₙ` are conjugate to a self-adjoint
group.** For a closed immersion into `GLₙ` of a linearly reductive group `G` over `ℝ`, there is `a`
in `GLₙ(ℝ)` such that `a G(ℝ) a⁻¹` is a self-adjoint linear group. -/
theorem exists_isSelfAdjointLinearGroup_conj_smul_range_onPoints {H : Type v} [CommRing H]
    [HopfAlgebra ℝ H] (e : ClosedImmersion ℝ H)
    (hH : Coalgebra.IsLinearlyReductive.{0, v, 0} ℝ H) :
    ∃ a : GL (Fin e.dim) ℝ,
      (MulAut.conj a • (e.onPoints ℝ).range).IsSelfAdjointLinearGroup := by
  obtain ⟨V, _, _, _, v, hv, hcl⟩ := e.exists_stabilizerHopfIdeal_eq_kerOfSurjective hH
  let _ : TopologicalSpace (ℂ ⊗[ℝ] V) := moduleTopology ℂ _
  have : IsModuleTopology ℂ (ℂ ⊗[ℝ] V) := ⟨rfl⟩
  have hrange : (e.onPoints ℝ).range = hopfIdealPointsSubgroup e.dim
      (Comodule.stabilizerHopfIdeal ℝ (coordinateHopfAlgebra ℝ e.dim) v) ℝ := by
    ext g
    rw [← SetLike.mem_coe, MonoidHom.coe_range, mem_range_onPoints_iff, hv,
      mem_hopfIdealPointsSubgroup_iff_generalLinearToPoint]
    simp only [HopfIdeal.mem_kerOfSurjective]
  rw [hrange]
  exact exists_isSelfAdjointLinearGroup_conj_smul_hopfIdealPointsSubgroup
    (Comodule.isClosed_range_endOfPoint_tmul (K := ℂ) hcl)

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
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply, inv_inv, ← SetLike.mem_coe, MonoidHom.coe_range,
      e.mem_range_onPoints_iff_mulVec_eq φ w hker]
    simp only [map_mul, map_inv, Units.val_mul, ← mulVec_mulVec]
    exact ⟨fun h ↦ by rw [← GeneralLinearGroup.mulVec_inv_mulVec (matrixHom φ ℂ a) (_ *ᵥ _), h],
      fun h ↦ by rw [h, GeneralLinearGroup.inv_mulVec_mulVec]⟩
  exact ⟨a, fun g hg ↦ (hmem _).2 (ha g ((hmem g).1 hg))⟩

end GeneralLinear.ClosedImmersion

end TauCeti
