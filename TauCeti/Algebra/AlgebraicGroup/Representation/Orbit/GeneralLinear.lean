/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.Closed
public import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer.GeneralLinear
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.RealOrbit
import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Coordinate
import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.Reductive
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Closed orbits in representations of `GLₙ`, on matrices

Let `φ : O(GLₘ) → O(GLₙ)` be a representation of `GLₙ` on `kᵐ`, for a field `k`, and let `w` be a
vector of `kᵐ` whose orbit is closed in the sense of algebraic geometry, as in
`TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.Closed`. This file reads the orbit on matrices:
over an algebraically closed topological field `K` over `k`, for instance `ℂ`, the vectors `g • w`
with `g` in `GLₙ(K)` form a closed subset of `Kᵐ`.

It also puts into coordinates the theorem that homogeneous spaces of linearly reductive subgroups
are closed orbits: every linearly reductive closed subgroup of `GLₙ` is the scheme-theoretic
stabilizer of a vector with closed orbit in a representation of `GLₙ` on some `kᵐ`. In
characteristic zero the linearly reductive groups are those whose geometric identity component is
reductive.

## Main results

* `TauCeti.GeneralLinear.isClosed_range_matrixHom_mulVec_of_isAlgClosed`: closed orbits are closed
  in `Kᵐ`.
* `exists_ker_coord_eq_stabilizerHopfIdeal_and_isClosed_range`, in the namespace
  `TauCeti.GeneralLinear.ClosedImmersion`: a linearly reductive closed subgroup of `GLₙ` is the
  stabilizer of a vector of some `kᵐ` with closed orbit.
* `exists_kerOfSurjective_eq_stabilizerHopfIdeal_and_isClosed_range`, in the same namespace: for an
  algebraically closed topological field `K` over `k`, the orbit can be chosen closed in the
  topology of `K`.
* `TauCeti.GeneralLinear.ClosedImmersion.exists_mem_range_onPoints_iff_and_isClosed_range`: over a
  field `k` with a homomorphism to `ℝ`, it is the stabilizer of a vector over `k` whose orbit under
  `GLₙ(ℝ)` is closed.

## References

* A. Borel, Harish-Chandra, *Arithmetic subgroups of algebraic groups*, Ann. of Math. 75 (1962),
  485–535, §3.8.
-/

public section

open Matrix WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u v w

/-- **Closed orbits on matrices.** Let `φ : O(GLₘ) → O(GLₙ)` be a representation of `GLₙ` on `kᵐ`,
and let `w` be a vector of `kᵐ` whose orbit is closed. Over an algebraically closed topological
field `K` over `k`, the translates of `w` by the matrices in `GLₙ(K)` form a closed subset
of `Kᵐ`. -/
theorem isClosed_range_matrixHom_mulVec_of_isAlgClosed {k : Type*} [CommRing k] {m n : ℕ}
    (φ : coordinateHopfAlgebra k m →ₐc[k] coordinateHopfAlgebra k n) (w : Fin m → k)
    (hw : letI := corestrictStandardComodule k m φ
      IsClosed (Set.range (PrimeSpectrum.comap
        (Comodule.orbitCoordinates (R := k) (H := coordinateHopfAlgebra k n) w).toRingHom)))
    (K : Type*) [Field K] [IsAlgClosed K] [Algebra k K] [TopologicalSpace K] [IsTopologicalRing K]
    [T1Space K] :
    IsClosed (Set.range fun g : GL (Fin n) K ↦
      (matrixHom φ K g : Matrix (Fin m) (Fin m) K) *ᵥ (algebraMap k K ∘ w)) := by
  let _ := corestrictStandardComodule k m φ
  let _ : TopologicalSpace (K ⊗[k] (Fin m → k)) := moduleTopology K _
  have : IsModuleTopology K (K ⊗[k] (Fin m → k)) := ⟨rfl⟩
  let e := (TensorProduct.piScalarRight k K K (Fin m)).toContinuousLinearEquivOfIsModuleTopology
  have hsurj : Function.Surjective fun g : GL (Fin n) K ↦
      (generalLinearToPoint (R := k) n g).ofConv := by
    simp_rw [← pointsMulEquiv_symm_apply]
    exact ofConv_surjective.comp (pointsMulEquiv (R := k) (A := K) n).symm.surjective
  -- In the coordinates `e` the vector `g • w` is the image of `1 ⊗ w` under the point named by `g`.
  have he (g : GL (Fin n) K) :
      (matrixHom φ K g : Matrix (Fin m) (Fin m) K) *ᵥ (algebraMap k K ∘ w) =
        e (Comodule.endOfPoint (Fin m → k) (generalLinearToPoint (R := k) n g).ofConv
          (1 ⊗ₜ[k] w)) := by
    rw [LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology,
      piScalarRight_endOfPoint_eq_matrixHom_mulVec, TensorProduct.piScalarRight_one_tmul]
  have h := e.toHomeomorph.isClosed_image.2 (Comodule.isClosed_range_endOfPoint_tmul (K := K) hw)
  rw [← hsurj.range_comp, ← Set.range_comp] at h
  simp_rw [he]
  exact h

/-- **Linearly reductive subgroups of `GLₙ` are stabilizers of vectors with closed orbit.** Let `e`
be a closed immersion of a linearly reductive group `Spec H` over a field `k` into `GLₙ`. There are
a representation `φ : O(GLₘ) → O(GLₙ)` of `GLₙ` on some `kᵐ` and a vector `w` of `kᵐ` such that
the image of `Spec H` is the scheme-theoretic stabilizer of `w` and the orbit of `w` under `GLₙ` is
closed. -/
theorem ClosedImmersion.exists_ker_coord_eq_stabilizerHopfIdeal_and_isClosed_range
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] (e : ClosedImmersion k H)
    (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) :
    ∃ (m : ℕ) (φ : coordinateHopfAlgebra k m →ₐc[k] coordinateHopfAlgebra k e.dim)
      (w : Fin m → k), letI := corestrictStandardComodule k m φ
      RingHom.ker (e.coord : coordinateHopfAlgebra k e.dim →+* H) =
          (Comodule.stabilizerHopfIdeal k (coordinateHopfAlgebra k e.dim) w).toIdeal ∧
        IsClosed (Set.range (PrimeSpectrum.comap (Comodule.orbitCoordinates (R := k)
          (H := coordinateHopfAlgebra k e.dim) w).toRingHom)) := by
  have hI := (Coalgebra.isLinearlyReductive_iff_of_coalgEquiv k
    (HopfIdeal.kerLiftBialgEquiv e.coord e.surjective).toCoalgEquiv).2 hH
  obtain ⟨V, _, _, _, _, w, hw, -, hcl⟩ :=
    HopfIdeal.exists_isClosed_orbit_of_isLinearlyReductive
      (H := .of k (coordinateHopfAlgebra k e.dim)) _ hI
  let b := Module.finBasis k V
  refine ⟨_, Comodule.coordinateBialgHom (H := coordinateHopfAlgebra k e.dim) b, b.equivFun w, ?_⟩
  rw [← b.transport_equivFun]
  let _ := Comodule.Transport (R := k) (C := coordinateHopfAlgebra k e.dim) b.equivFun
  let f := Comodule.transportToHom (R := k) (C := coordinateHopfAlgebra k e.dim) b.equivFun
  have hfb : ⇑f = b.equivFun := funext (Comodule.transportToHom_apply _)
  have hf : Function.Injective f := hfb ▸ b.equivFun.injective
  rw [← hfb, Comodule.stabilizerHopfIdeal_map_of_injective f hf,
    Comodule.isClosed_range_comap_orbitCoordinates_map_iff hf]
  exact ⟨by rw [hw]; exact (HopfIdeal.kerOfSurjective_toIdeal e.coord e.surjective).symm, hcl⟩

/-- **Linearly reductive subgroups are stabilizers of vectors with topologically closed orbit.** Let
`e` be a closed immersion of a linearly reductive group `Spec H` over a field `k` into `GLₙ`, and
let `K` be an algebraically closed topological field over `k`, for instance `ℂ`. The image of
`Spec H` is the scheme-theoretic stabilizer of a vector `v` in a finite-dimensional representation
`V` of `GLₙ` over `k`, such that the orbit of `v` under `GLₙ(K)` is closed in `K ⊗ V`. -/
theorem ClosedImmersion.exists_kerOfSurjective_eq_stabilizerHopfIdeal_and_isClosed_range
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] (e : ClosedImmersion k H)
    (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) (K : Type*) [Field K] [IsAlgClosed K]
    [Algebra k K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Comodule k (coordinateHopfAlgebra k e.dim) V) (_ : Module.Finite k V)
      (_ : TopologicalSpace (K ⊗[k] V)) (_ : IsModuleTopology K (K ⊗[k] V)) (v : V),
      HopfIdeal.kerOfSurjective e.coord e.surjective =
          Comodule.stabilizerHopfIdeal k (coordinateHopfAlgebra k e.dim) v ∧
        IsClosed (Set.range fun g : coordinateHopfAlgebra k e.dim →ₐ[k] K ↦
          Comodule.endOfPoint V g (1 ⊗ₜ[k] v)) := by
  obtain ⟨m, φ, w, hker, hcl⟩ := e.exists_ker_coord_eq_stabilizerHopfIdeal_and_isClosed_range hH
  let _ := corestrictStandardComodule k m φ
  let _ : TopologicalSpace (K ⊗[k] (Fin m → k)) := moduleTopology K _
  have : IsModuleTopology K (K ⊗[k] (Fin m → k)) := ⟨rfl⟩
  exact ⟨Fin m → k, _, _, _, inferInstance, _, this, w,
    HopfIdeal.ext fun x ↦ by
      rw [HopfIdeal.mem_kerOfSurjective, ← HopfIdeal.mem_toIdeal, ← hker, RingHom.mem_ker,
        RingHom.coe_coe],
    Comodule.isClosed_range_endOfPoint_tmul hcl⟩

/-- **Linearly reductive subgroups are stabilizers of vectors with closed real orbit.** Let `k` be a
field with a homomorphism to `ℝ`, for instance `ℚ`, and let `G` be a linearly reductive group over
`k` with a closed immersion into `GLₙ`. There is a vector `w` in a representation of `GLₙ` on some
`kᵐ` such that the points of `G` in every commutative `k`-algebra are the matrices that fix `w`, and
such that the orbit of `w` under `GLₙ(ℝ)` is closed. -/
theorem ClosedImmersion.exists_mem_range_onPoints_iff_and_isClosed_range {k : Type u} [Field k]
    [Algebra k ℝ] {H : Type v} [CommRing H] [HopfAlgebra k H] (e : ClosedImmersion k H)
    (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) :
    ∃ (m : ℕ) (φ : coordinateHopfAlgebra k m →ₐc[k] coordinateHopfAlgebra k e.dim)
      (w : Fin m → k),
      (∀ (A : Type w) [CommRing A] [Algebra k A] (g : GL (Fin e.dim) A),
        g ∈ Set.range (e.onPoints A) ↔ (matrixHom φ A g : Matrix (Fin m) (Fin m) A) *ᵥ
          (algebraMap k A ∘ w) = algebraMap k A ∘ w) ∧
      IsClosed (Set.range fun g ↦
        (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ (algebraMap k ℝ ∘ w)) := by
  obtain ⟨m, φ, w, hker, hcl⟩ := e.exists_ker_coord_eq_stabilizerHopfIdeal_and_isClosed_range hH
  refine ⟨m, φ, w, fun A _ _ g ↦ e.mem_range_onPoints_iff_mulVec_eq φ w hker g,
    isClosed_range_matrixHom_mulVec_of_isClosed_range_complex φ ?_⟩
  have hw : Complex.ofReal ∘ (algebraMap k ℝ ∘ w) = algebraMap k ℂ ∘ w :=
    funext fun i ↦ (IsScalarTower.algebraMap_apply k ℝ ℂ (w i)).symm
  rw [hw]
  exact isClosed_range_matrixHom_mulVec_of_isAlgClosed φ w hcl ℂ

end TauCeti.GeneralLinear
