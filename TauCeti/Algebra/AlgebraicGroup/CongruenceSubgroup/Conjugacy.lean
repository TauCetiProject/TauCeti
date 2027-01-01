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
import TauCeti.Algebra.HopfAlgebra.Cointegral.MonoidAlgebra
import TauCeti.Algebra.TensorProduct.Mul
import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.RingTheory.Ideal.Extended

/-!
# Conjugacy of homomorphisms that agree modulo a square-zero ideal

Let `T = Spec K` be an affine monoid over a commutative ring `R` whose coordinate ring has a
normalized left invariant integral, for example a split diagonalizable group. Let `I` be an ideal
of `R` with `I ^ 2 = 0`. This file shows that two homomorphisms from `T` to an affine group
`G = Spec H` that agree modulo `I` are conjugate by a point of `G(R)` that is trivial modulo `I`.
The group `G` need not be smooth or of finite type.

SGA 3 deduces this for groups of multiplicative type from the vanishing of the first
group-scheme Hochschild cohomology of `T` with quasi-coherent coefficients. Here the
conjugating point is the average of `j(t) i(t)⁻¹` over `T`, for homomorphisms `i` and `j`.
The crossed identity `BialgHom.mapValue_comulAlgHom_mul_inv`
(from #20530) gives `P(st) i(s) = j(s) P(t)` for `P(t) = j(t) i(t)⁻¹`. Once the average `g`
of `P` is a point, averaging this identity over `t` gives `g i(s) = j(s) g` by left invariance.

## Main results

* `BialgHom.exists_eq_comp_pointConjugation_of_sub_mem`: conjugacy, for a normalized left
  invariant integral.
* `BialgHom.exists_eq_comp_pointConjugation_of_sub_mem_monoidAlgebra`: conjugacy, for
  `T = Spec R[M]` with `M` a commutative monoid. For a group `M` this is a split diagonalizable
  group.

## References

* M. Demazure and A. Grothendieck, *Schémas en groupes (SGA 3)*, Exposé IX, 3.1 and 3.2.
-/

public section

open Algebra.TensorProduct TensorProduct WithConv

namespace BialgHom

variable {R H K : Type*}

/-- For bialgebra maps `i` and `j` and a left invariant integral `φ`, suppose applying `φ` to
the convolution product of `j` with the inverse of `i` gives an algebra map `g`. Then scalar
extension of `g` intertwines `i` and `j` under convolution. -/
private theorem mapValue_mul_eq_mul_mapValue [CommSemiring R] [CommSemiring K] [Bialgebra R K]
    [Semiring H] [HopfAlgebra R H] (i j : H →ₐc[R] K)
    {φ : K →ₗ[R] R} (hφ : φ.IsLeftInvariantIntegral) {g : WithConv (H →ₐ[R] R)}
    (hg : ∀ h, g h = φ ((toConv (j : H →ₐ[R] K) * (toConv (i : H →ₐ[R] K))⁻¹) h)) :
    AlgHom.mapValue (Algebra.ofId R K) g * toConv (i : H →ₐ[R] K) =
      toConv (j : H →ₐ[R] K) * AlgHom.mapValue (Algebra.ofId R K) g := by
  generalize hP : toConv (j : H →ₐ[R] K) * (toConv (i : H →ₐ[R] K))⁻¹ = P at hg
  have hcomul : AlgHom.mapValue (Bialgebra.comulAlgHom R K) P *
        AlgHom.mapValue includeLeft (toConv (i : H →ₐ[R] K)) =
      AlgHom.mapValue includeLeft (toConv (j : H →ₐ[R] K)) * AlgHom.mapValue includeRight P := by
    rw [← hP, mapValue_comulAlgHom_mul_inv, mul_assoc, inv_mul_cancel_right]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel_right]
  have hinv (k : K) : Module.Dual.baseChange K φ (Coalgebra.comul (R := R) k) =
      algebraMap R K (φ k) := by
    rw [← LinearMap.restrictScalars_apply R, ← φ.tensorComponent_eq_restrictScalars_baseChange,
      (LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mp hφ).tensorComponent_comul,
      Algebra.algebraMap_eq_smul_one]
  -- Average both sides of the crossed identity over the second variable.
  let ψ := (Module.Dual.baseChange K φ).restrictScalars R
  have havg := congrArg (fun f : WithConv (H →ₐ[R] K ⊗[R] K) ↦
    toConv (ψ ∘ₗ (toConv f.ofConv.toLinearMap).ofConv)) hcomul
  apply WithConv.toConv_toLinearMap_injective
  simp only [AlgHom.toLinearMap_convMul] at havg ⊢
  refine Eq.trans ?_ (havg.trans ?_)
  · symm
    refine LinearMap.toConv_comp_convMul_of_forall ψ fun x y ↦ ?_
    simp [ψ, hg, hinv, mul_comm _ (i y), mul_comm _ (i y ⊗ₜ[R] (1 : K))]
  · refine LinearMap.toConv_comp_convMul_of_forall ψ fun x y ↦ ?_
    simp [ψ, hg, Algebra.algebraMap_eq_smul_one]

variable [CommRing R] [CommRing K] [Bialgebra R K] [CommSemiring H] [HopfAlgebra R H]

/-- Let `K` be a commutative bialgebra with a normalized left invariant integral, for example the
coordinate ring of a split diagonalizable group, and let `I` be an ideal of `R` with
`I ^ 2 = 0`. Two homomorphisms from `T = Spec K` to an affine group `G = Spec H` that agree modulo
`I` are conjugate by a point of `G(R)` that is trivial modulo `I`. -/
theorem exists_eq_comp_pointConjugation_of_sub_mem (i j : H →ₐc[R] K) {φ : K →ₗ[R] R}
    (hφ : φ.IsLeftInvariantIntegral) (hφ₁ : φ 1 = 1) {I : Ideal R} (hI : I ^ 2 = ⊥)
    (hij : ∀ h, j h - i h ∈ I.map (algebraMap R K)) :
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
  · have h := mapValue_mul_eq_mul_mapValue i j hφ (g := toConv g) hg
    apply BialgHom.coe_toAlgHom_injective
    apply WithConv.toConv_injective
    rw [TauCeti.HopfAlgebra.toConv_comp_pointConjugationBialgEquiv, h, mul_inv_cancel_right]

/-- Let `M` be a commutative monoid and let `I` be an ideal of `R` with `I ^ 2 = 0`. Two
homomorphisms from `Spec R[M]` to an affine group `G = Spec H` that agree modulo `I` are conjugate
by a point of `G(R)` that is trivial modulo `I`. Split diagonalizable groups are the case in which
`M` is a group. -/
theorem exists_eq_comp_pointConjugation_of_sub_mem_monoidAlgebra {M : Type*} [CommMonoid M]
    (i j : H →ₐc[R] MonoidAlgebra R M) {I : Ideal R} (hI : I ^ 2 = ⊥)
    (hij : ∀ h, j h - i h ∈ I.map (algebraMap R (MonoidAlgebra R M))) :
    ∃ g ∈ TauCeti.HopfAlgebra.congruenceSubgroup R H I,
      j = i.comp (TauCeti.HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom :=
  exists_eq_comp_pointConjugation_of_sub_mem i j
    (LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mpr
      TauCeti.isLeftCointegral_monoidAlgebra_coord_one)
    (by simp [MonoidAlgebra.one_def, ← MonoidAlgebra.basis_apply]) hI hij

end BialgHom
