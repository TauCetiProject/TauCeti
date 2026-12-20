/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Injective
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Reynolds
import TauCeti.Algebra.Bialgebra.TensorProduct
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Exact

/-!
# Products of linearly reductive groups

Let `H` be a commutative Hopf algebra over a field `k`, the coordinate ring of an affine group `G`.
This file proves that `G` is linearly reductive exactly when there is a linear form `φ` on `H` which
is a left cointegral and satisfies `φ 1 = 1`. Such a form averages the functions on `G`.

If `φ` and `ψ` are left cointegrals on `H` and `K`, then `a ⊗ b ↦ φ a * ψ b` is a left cointegral on
`H ⊗ K`. So a product of two affine groups is linearly reductive exactly when both factors are.

## Main results

* `TauCeti.Coalgebra.isLinearlyReductive_iff_exists_isLeftCointegral`: the criterion by normalized
  left cointegrals.
* `TauCeti.IsLeftCointegral.tensorProduct`: the product of two left cointegrals.
* `TauCeti.Coalgebra.isLinearlyReductive_tensorProduct_iff`: the product theorem.

## References

* [J. S. Milne, *Algebraic Groups*, §12.l](https://www.jmilne.org/math/CourseNotes/iAG200.pdf)
* M. E. Sweedler, *Integrals for Hopf algebras*, Ann. of Math. 89 (1969), 323-335.
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.3.5](https://arxiv.org/abs/2102.13459)
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v w

section Cointegral

variable {R H K : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring K] [Bialgebra R K]

/-- The product of two left cointegrals is a left cointegral on the tensor product. -/
theorem IsLeftCointegral.tensorProduct {φ : Module.Dual R H} {ψ : Module.Dual R K}
    (hφ : IsLeftCointegral φ) (hψ : IsLeftCointegral ψ) :
    IsLeftCointegral (LinearMap.mul' R R ∘ₗ TensorProduct.map φ ψ : Module.Dual R (H ⊗[R] K)) := by
  refine (isLeftCointegral_def _).mpr fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, add_smul]
  | tmul a b =>
    have h (x : H ⊗[R] H) (y : K ⊗[R] K) :
        TensorProduct.rid R (H ⊗[R] K) ((LinearMap.mul' R R ∘ₗ TensorProduct.map φ ψ).lTensor _
          (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm R R R R H H K K (x ⊗ₜ y))) =
        TensorProduct.rid R H (φ.lTensor H x) ⊗ₜ TensorProduct.rid R K (ψ.lTensor K y) := by
      induction x using TensorProduct.inductionOn with
      | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
      | tmul x x' =>
        induction y using TensorProduct.inductionOn with
        | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
        | tmul y y' => simp [TensorProduct.smul_tmul', smul_smul, mul_comm]
    rw [TensorProduct.comul_tmul, h, (isLeftCointegral_def φ).mp hφ a,
      (isLeftCointegral_def ψ).mp hψ b, TensorProduct.smul_tmul_smul]
    simp [Algebra.TensorProduct.one_def]

end Cointegral

namespace Coalgebra

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  {K : Type w} [CommRing K] [HopfAlgebra k K]

/-- **Linear reductivity by averaging.** A commutative Hopf algebra over a field is linearly
reductive exactly when it has a left cointegral with value `1` at the unit. -/
theorem isLinearlyReductive_iff_exists_isLeftCointegral :
    IsLinearlyReductive.{u, v, u} k H ↔
      ∃ φ : Module.Dual k H, IsLeftCointegral φ ∧ φ 1 = 1 := by
  refine ⟨fun h ↦ ⟨sweedlerIntegral h.sSup_simpleCoefficientSubmodules_eq_top,
    LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mp
      (isLeftInvariantIntegral_sweedlerIntegral _), sweedlerIntegral_one _⟩, fun ⟨φ, hφ, h1⟩ ↦ ?_⟩
  refine isLinearlyReductive_iff_forall_fixedMap_surjective_of_surjective.mpr
    fun M N f hf ⟨n, hn⟩ ↦ ?_
  obtain ⟨m, rfl⟩ := hf n
  refine ⟨⟨Comodule.coactComponent φ m, hφ.coactComponent_mem_fixedSubcomodule m⟩,
    Subtype.ext ?_⟩
  rw [Comodule.Hom.fixedMap_apply]
  exact (f.hom.map_coactComponent φ m).trans ((hφ.isProj_coactComponent h1 N).map_id _ hn)

/-- **Products of linearly reductive groups.** The product of two affine groups over a field is
linearly reductive exactly when both factors are. -/
theorem isLinearlyReductive_tensorProduct_iff :
    IsLinearlyReductive.{u, max v w, u} k (H ⊗[k] K) ↔
      IsLinearlyReductive.{u, v, u} k H ∧ IsLinearlyReductive.{u, w, u} k K := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hH, hK⟩ ↦ ?_⟩
  · refine h.of_injective (Bialgebra.TensorProduct.includeLeft (H₂ := K)).toCoalgHom ?_
    convert Algebra.TensorProduct.includeLeft_injective (S := k) (A := H)
      (Function.LeftInverse.injective (Bialgebra.counit_algebraMap (R := k) (A := K))) using 1
    exact funext Bialgebra.TensorProduct.includeLeft_apply
  · refine h.of_injective (Bialgebra.TensorProduct.includeRight (H₁ := H)).toCoalgHom ?_
    convert Algebra.TensorProduct.includeRight_injective (B := K)
      (Function.LeftInverse.injective (Bialgebra.counit_algebraMap (R := k) (A := H))) using 1
    exact funext Bialgebra.TensorProduct.includeRight_apply
  · obtain ⟨φ, hφ, h1⟩ := isLinearlyReductive_iff_exists_isLeftCointegral.mp hH
    obtain ⟨ψ, hψ, h2⟩ := isLinearlyReductive_iff_exists_isLeftCointegral.mp hK
    refine (isLinearlyReductive_iff_exists_isLeftCointegral (H := H ⊗[k] K)).mpr
      ⟨LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ, ?_, ?_⟩
    · exact hφ.tensorProduct hψ
    · simp [Algebra.TensorProduct.one_def, h1, h2]

end Coalgebra

end TauCeti
