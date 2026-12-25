/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
public import TauCeti.Algebra.HopfAlgebra.Integral
import TauCeti.Algebra.Coalgebra.Convolution.Ideal
import TauCeti.Algebra.HopfAlgebra.Cointegral.MonoidAlgebra
import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.SquareZero

/-!
# Conjugacy of homomorphisms that agree modulo a square-zero ideal

Let `T = Spec K` be an affine monoid over a commutative ring `R` whose coordinate ring has a
normalized invariant integral, for example a split diagonalizable group. Let `I` be an ideal of
`R` with `I ^ 2 = 0`. This file shows that two homomorphisms from `T` to an affine group
`G = Spec H` that agree modulo `I` are conjugate by a point of `G(R)` that is trivial modulo `I`.
The group `G` need not be smooth or of finite type.

SGA 3 deduces this for groups of multiplicative type from the vanishing of the first Hochschild
cohomology of `T`. Here the conjugating point is the average of `j(t) i(t)⁻¹` over `T`, for
homomorphisms `i` and `j`.

## Main results

* `BialgHom.exists_eq_comp_pointConjugation_of_sub_mem`: conjugacy, for a normalized invariant
  integral.
* `BialgHom.exists_eq_comp_pointConjugation_of_sub_mem_monoidAlgebra`: conjugacy, for
  `T = Spec R[M]` with `M` a commutative monoid. For a group `M` this is a split diagonalizable
  group.

## References

* M. Demazure and A. Grothendieck, *Schémas en groupes (SGA 3)*, Exposé IX, 3.1 and 3.2.
-/

public section

open Algebra.TensorProduct TensorProduct WithConv

namespace BialgHom

variable {R H K : Type*} [CommRing R] [CommRing K] [Bialgebra R K]

/-- Let `T = Spec K` be an affine monoid with a normalized invariant integral and let `I` be an
ideal of `R` with `I ^ 2 = 0`. Let `i` and `j` be homomorphisms from `T` to `G = Spec H` whose
quotient `j i⁻¹`, as a point of `G(K)`, is trivial modulo `I`. If `g ∈ G(R)` is the average of
`j i⁻¹` over `T`, then `g i = j g`. -/
private theorem mapValue_mul_eq_mul_mapValue [Semiring H] [HopfAlgebra R H] {φ : K →ₗ[R] R}
    (hφ : φ.IsLeftInvariantIntegral) (hφ₁ : φ 1 = 1) {I : Ideal R} (hI : I ^ 2 = ⊥)
    (i j : H →ₐc[R] K)
    (hij : toConv (j : H →ₐ[R] K) * (toConv (i : H →ₐ[R] K))⁻¹ ∈
      TauCeti.HopfAlgebra.congruenceSubgroup R H (I.map (algebraMap R K)))
    {g : WithConv (H →ₐ[R] R)}
    (hg : ∀ h, g h = φ ((toConv (j : H →ₐ[R] K) * (toConv (i : H →ₐ[R] K))⁻¹) h)) :
    AlgHom.mapValue (Algebra.ofId R K) g * toConv (i : H →ₐ[R] K) =
      toConv (j : H →ₐ[R] K) * AlgHom.mapValue (Algebra.ofId R K) g := by
  have hIK : I.map (algebraMap R K) ^ 2 = ⊥ := by rw [← Ideal.map_pow, hI, Ideal.map_bot]
  generalize hP : toConv (j : H →ₐ[R] K) * (toConv (i : H →ₐ[R] K))⁻¹ = P at hij hg
  have hcomul : AlgHom.mapValue (Bialgebra.comulAlgHom R K) P *
        AlgHom.mapValue includeLeft (toConv (i : H →ₐ[R] K)) =
      AlgHom.mapValue includeLeft (toConv (j : H →ₐ[R] K)) * AlgHom.mapValue includeRight P := by
    rw [← hP]
    simp only [map_mul, map_inv, mapValue_comulAlgHom]
    group
  have hmap (ψ : K →ₐ[R] K ⊗[R] K) (h : H) : AlgHom.mapValue ψ P h -
      algebraMap K (K ⊗[R] K) (algebraMap R K (Coalgebra.counit h)) ∈
        (I.map (algebraMap R K)).map (algebraMap K (K ⊗[R] K)) := by
    rw [Ideal.map_algebraMap_map_algebraMap, ← IsScalarTower.algebraMap_apply R K (K ⊗[R] K)]
    exact TauCeti.HopfAlgebra.mem_congruenceSubgroup_iff.mp
      (TauCeti.HopfAlgebra.congruenceSubgroup_le_comap_mapValue ψ
        (Ideal.map_le_iff_le_comap.mp (Ideal.map_map_algebraMap ψ I).le) hij) h
  have hleft (f : H →ₐc[R] K) (h : H) : AlgHom.mapValue includeLeft (toConv (f : H →ₐ[R] K)) h -
      algebraMap K (K ⊗[R] K) (f h) ∈
        (I.map (algebraMap R K)).map (algebraMap K (K ⊗[R] K)) := by
    simp
  have hinv (k : K) : Module.Dual.baseChange K φ (Coalgebra.comul (R := R) k) =
      algebraMap R K (φ k) := by
    rw [← LinearMap.restrictScalars_apply R, ← φ.tensorComponent_eq_restrictScalars_baseChange,
      (LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mp hφ).tensorComponent_comul,
      Algebra.algebraMap_eq_smul_one]
  -- Average `hcomul` over the second variable: `hL` is for its left side, `hR` for its right side.
  have hL (h : H) := (Module.Dual.baseChange K φ).convMul_apply_eq_apply_convMul hIK
    (p := AlgHom.mapValue (Bialgebra.comulAlgHom R K) P)
    (q := AlgHom.mapValue includeLeft (toConv (i : H →ₐ[R] K)))
    (p' := AlgHom.mapValue (Algebra.ofId R K) g) (q' := toConv (i : H →ₐ[R] K))
    (fun h ↦ ⟨_, hmap _ h⟩) (fun h ↦ ⟨_, hleft i h⟩)
    (fun h ↦ by simp [hg, Algebra.ofId_apply, hinv]) (fun h ↦ by simp [hφ₁]) h
  have hR (h : H) := (Module.Dual.baseChange K φ).convMul_apply_eq_apply_convMul hIK
    (p := AlgHom.mapValue includeLeft (toConv (j : H →ₐ[R] K)))
    (q := AlgHom.mapValue includeRight P)
    (p' := toConv (j : H →ₐ[R] K)) (q' := AlgHom.mapValue (Algebra.ofId R K) g)
    (fun h ↦ ⟨_, hleft j h⟩) (fun h ↦ ⟨_, hmap _ h⟩) (fun h ↦ by simp [hφ₁])
    (fun h ↦ by simp [hg, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]) h
  exact WithConv.ofConv_injective <| AlgHom.ext fun h ↦ by rw [hL, hcomul, hR]

variable [CommSemiring H] [HopfAlgebra R H]

/-- Let `K` be a commutative bialgebra with a normalized invariant integral, for example the
coordinate ring of a split diagonalizable group `T`, and let `I` be an ideal of `R` with
`I ^ 2 = 0`. Two homomorphisms from `T = Spec K` to an affine group `G = Spec H` that agree modulo
`I` are conjugate by a point of `G(R)` that is trivial modulo `I`. -/
theorem exists_eq_comp_pointConjugation_of_sub_mem {φ : K →ₗ[R] R}
    (hφ : φ.IsLeftInvariantIntegral) (hφ₁ : φ 1 = 1) {I : Ideal R} (hI : I ^ 2 = ⊥)
    (i j : H →ₐc[R] K) (hij : ∀ h, j h - i h ∈ I.map (algebraMap R K)) :
    ∃ g ∈ TauCeti.HopfAlgebra.congruenceSubgroup R H I,
      j = i.comp (TauCeti.HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom := by
  have hP : toConv (j : H →ₐ[R] K) * (toConv (i : H →ₐ[R] K))⁻¹ ∈
      TauCeti.HopfAlgebra.congruenceSubgroup R H (I.map (algebraMap R K)) := by
    rw [TauCeti.HopfAlgebra.mem_congruenceSubgroup_iff_mapValue_eq_one, map_mul, map_inv,
      mul_inv_eq_one]
    exact AlgHom.mapValue_quotientMk_eq_iff.mpr <| by simpa only [BialgHom.coe_toAlgHom] using hij
  have hP' := TauCeti.HopfAlgebra.mem_congruenceSubgroup_iff.mp hP
  obtain ⟨g, hg⟩ := φ.exists_algHom_apply_eq hφ₁ hI
    (toConv (j : H →ₐ[R] K) * (toConv (i : H →ₐ[R] K))⁻¹).ofConv fun h ↦ ⟨_, hP' h⟩
  refine ⟨toConv g, TauCeti.HopfAlgebra.mem_congruenceSubgroup_iff.mpr fun h ↦ ?_, ?_⟩
  · rw [ofConv_toConv, hg, Algebra.algebraMap_self_apply]
    exact φ.apply_sub_mem_of_sub_algebraMap_mem hφ₁ (hP' h)
  · have h := mapValue_mul_eq_mul_mapValue hφ hφ₁ hI i j hP (g := toConv g) hg
    apply BialgHom.coe_toAlgHom_injective
    apply WithConv.toConv_injective
    rw [BialgHom.comp_toAlgHom, TauCeti.HopfAlgebra.pointConjugationBialgEquiv_toAlgHom,
      ← ofConv_toConv (i : H →ₐ[R] K), TauCeti.HopfAlgebra.comp_pointConjugationAlgHom, h,
      mul_inv_cancel_right]

/-- Let `M` be a commutative monoid and let `I` be an ideal of `R` with `I ^ 2 = 0`. Two
homomorphisms from `Spec R[M]` to an affine group `G = Spec H` that agree modulo `I` are conjugate
by a point of `G(R)` that is trivial modulo `I`. Split diagonalizable groups are the case in which
`M` is a group. -/
theorem exists_eq_comp_pointConjugation_of_sub_mem_monoidAlgebra {M : Type*} [CommMonoid M]
    {I : Ideal R} (hI : I ^ 2 = ⊥) (i j : H →ₐc[R] MonoidAlgebra R M)
    (hij : ∀ h, j h - i h ∈ I.map (algebraMap R (MonoidAlgebra R M))) :
    ∃ g ∈ TauCeti.HopfAlgebra.congruenceSubgroup R H I,
      j = i.comp (TauCeti.HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom :=
  exists_eq_comp_pointConjugation_of_sub_mem
    (LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mpr
      TauCeti.isLeftCointegral_monoidAlgebra_coord_one)
    (by simp [MonoidAlgebra.one_def, ← MonoidAlgebra.basis_apply]) hI i j hij

end BialgHom
