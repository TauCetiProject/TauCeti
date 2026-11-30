/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Azumaya.Matrix
public import TauCeti.Analysis.CStarAlgebra.GNS.ProductRepresentation
public import TauCeti.Analysis.CStarAlgebra.Matrix.Trace.Basic
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Norm

/-!
# The bimodule identification `M_k ⊗ M_kᵒᵖ ≅ B(L²(M_k, tr_k))`

For a faithful tracial positive functional `f` on a finite-dimensional unital C⋆-algebra `A`,
the GNS class map `A → L²(A, f)` is a linear bijection
(`PositiveLinearMap.toGNS_bijective_of_finiteDimensional`). Through it, the product
representation `a ⊗ bᵒᵖ ↦ ([c] ↦ [a c b])` of `A ⊗ Aᵐᵒᵖ` is the map
`AlgHom.mulLeftRight ℂ A : A ⊗ Aᵐᵒᵖ → End(A)`, so it is bijective exactly when `A` is
Azumaya over `ℂ` (`PositiveLinearMap.gnsProductNonUnitalStarAlgHom_bijective`).

For `A = M_k` and the normalized trace `tr_k`, Mathlib's `IsAzumaya.matrix` applies (`k = 0` is
trivial):

* `CStarMatrix.normalizedTraceBimoduleEquiv`: the star isomorphism
  `M_k ⊗ M_kᵒᵖ ≃⋆ₐ[ℂ] B(L²(M_k, tr_k))`, `x ⊗ yᵒᵖ ↦ (z ↦ x z y)`;
* `CStarMatrix.minTensorNorm_eq_norm_normalizedTraceBimoduleEquiv`: it is isometric for the
  minimal C⋆-norm, which is the unique C⋆-norm on `M_k ⊙ M_kᵒᵖ`;
* `CStarMatrix.normalizedTrace_mul_eq_inner_normalizedTraceBimoduleEquiv`: its vector functional
  at the GNS vector `Ω = [1]` is `x ⊗ yᵒᵖ ↦ tr_k(x y)`.

This is the bimodule identification of AmenableTracesOnCStarAlgebras §1.5.

## References

* N. P. Brown, *Invariant means and finite representation theory of C⋆-algebras*,
  Mem. Amer. Math. Soc. 184 (2006), no. 865; arXiv:math/0304009v2, proof of Theorem 3.1.6.
-/

public section

noncomputable section

open scoped InnerProductSpace ComplexOrder TensorProduct
open MulOpposite

namespace PositiveLinearMap

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (f : A →ₚ[ℂ] ℂ)

/-- For a faithful positive functional on a finite-dimensional C⋆-algebra, the GNS class map
`A → L²(A, f)` is bijective: it is injective by faithfulness, and its range is a
finite-dimensional, hence closed, dense subspace. -/
theorem toGNS_bijective_of_finiteDimensional [FiniteDimensional ℂ A]
    (hfaith : ∀ a, f (star a * a) = 0 → a = 0) : Function.Bijective f.toGNS := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ hfaith a ((f.toGNS_eq_zero_iff a).1 ha), ?_⟩
  have hc : IsClosed (Set.range f.toGNS) := by
    have h := (LinearMap.range f.toGNS.toLinearMap).isClosed_of_finiteDimensional
    rwa [LinearMap.coe_range, ContinuousLinearMap.coe_coe] at h
  exact Set.range_eq_univ.1 (hc.closure_eq ▸ f.denseRange_toGNS.closure_range)

/-- On GNS classes, the product representation acts as `AlgHom.mulLeftRight`:
`(π_f × π_fᵒᵖ)(t)[c] = [t • c]`, where `a ⊗ bᵒᵖ` acts by `c ↦ a c b`. -/
theorem gnsProductNonUnitalStarAlgHom_apply_toGNS (hf : ∀ a b, f (a * b) = f (b * a))
    (t : A ⊗[ℂ] Aᵐᵒᵖ) (c : A) :
    f.gnsProductNonUnitalStarAlgHom hf t (f.toGNS c) =
      f.toGNS (AlgHom.mulLeftRight ℂ A t c) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [← op_unop b, gnsProductNonUnitalStarAlgHom_tmul_apply_toGNS, AlgHom.mulLeftRight_apply,
      unop_op]
  | add t t' ht ht' =>
    rw [map_add, add_apply, ht, ht', map_add, LinearMap.add_apply, map_add]

/-- **The product representation of a faithful trace on a finite-dimensional Azumaya C⋆-algebra
is bijective**: through the GNS class map it is `AlgHom.mulLeftRight ℂ A`. -/
theorem gnsProductNonUnitalStarAlgHom_bijective [FiniteDimensional ℂ A]
    (hf : ∀ a b, f (a * b) = f (b * a)) (hfaith : ∀ a, f (star a * a) = 0 → a = 0)
    (hA : Function.Bijective (AlgHom.mulLeftRight ℂ A)) :
    Function.Bijective (f.gnsProductNonUnitalStarAlgHom hf) := by
  have hT := f.toGNS_bijective_of_finiteDimensional hfaith
  set e := LinearEquiv.ofBijective f.toGNS.toLinearMap hT
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht ↦ ?_, fun S ↦ ?_⟩
  · refine hA.1 ((map_zero (AlgHom.mulLeftRight ℂ A)).symm ▸ LinearMap.ext fun c ↦ hT.1 ?_)
    rw [← f.gnsProductNonUnitalStarAlgHom_apply_toGNS hf, ht]
    simp
  · obtain ⟨t, ht⟩ := hA.2 (e.symm.toLinearMap ∘ₗ (S : f.GNS →ₗ[ℂ] f.GNS) ∘ₗ e.toLinearMap)
    refine ⟨t, ContinuousLinearMap.ext fun x ↦ ?_⟩
    obtain ⟨c, rfl⟩ := hT.2 x
    rw [f.gnsProductNonUnitalStarAlgHom_apply_toGNS hf, ht]
    exact e.apply_symm_apply _

end PositiveLinearMap

namespace CStarMatrix

open PositiveLinearMap

variable (n : Type*) [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The normalized trace is faithful. -/
theorem normalizedTraceMap_star_mul_self_eq_zero (x : CStarMatrix n n ℂ)
    (hx : (normalizedTraceMap n : CStarMatrix n n ℂ →ₚ[ℂ] ℂ) (star x * x) = 0) : x = 0 :=
  normalizedTrace_star_mul_self_eq_zero_iff.1 (by simpa using hx)

/-- `x ⊗ yᵒᵖ ↦ (z ↦ x z y)` is a bijection `M_k ⊗ M_kᵒᵖ → End(M_k)`: Mathlib's `IsAzumaya.matrix`
for `k ≥ 1`, and a map between zero spaces for `k = 0`. -/
theorem mulLeftRight_bijective :
    Function.Bijective (AlgHom.mulLeftRight ℂ (CStarMatrix n n ℂ)) := by
  cases isEmpty_or_nonempty n
  · have : Subsingleton (CStarMatrix n n ℂ) := inferInstanceAs (Subsingleton (Matrix n n ℂ))
    exact ⟨Function.injective_of_subsingleton _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · exact (IsAzumaya.matrix ℂ n).bij

/-- **The bimodule identification** `M_k ⊗ M_kᵒᵖ ≃⋆ₐ[ℂ] B(L²(M_k, tr_k))`: the
product representation `x ⊗ yᵒᵖ ↦ ([z] ↦ [x z y])` of the normalized trace on its GNS space. -/
def normalizedTraceBimoduleEquiv :
    CStarMatrix n n ℂ ⊗[ℂ] (CStarMatrix n n ℂ)ᵐᵒᵖ ≃⋆ₐ[ℂ]
      ((normalizedTraceMap n : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).GNS →L[ℂ]
        (normalizedTraceMap n : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).GNS) :=
  StarAlgEquiv.ofBijective
    ((normalizedTraceMap n : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).gnsProductStarAlgHom
      normalizedTraceMap_mul_comm)
    (by
      rw [coe_gnsProductStarAlgHom]
      exact gnsProductNonUnitalStarAlgHom_bijective _ normalizedTraceMap_mul_comm
        (normalizedTraceMap_star_mul_self_eq_zero n) (mulLeftRight_bijective n))

variable {n}

@[simp]
theorem normalizedTraceBimoduleEquiv_apply (t : CStarMatrix n n ℂ ⊗[ℂ] (CStarMatrix n n ℂ)ᵐᵒᵖ) :
    normalizedTraceBimoduleEquiv n t =
      (normalizedTraceMap n : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).gnsProductNonUnitalStarAlgHom
        normalizedTraceMap_mul_comm t := by
  simp [normalizedTraceBimoduleEquiv]

/-- The bimodule identification sends `x ⊗ yᵒᵖ` to `[z] ↦ [x z y]`. -/
theorem normalizedTraceBimoduleEquiv_tmul_apply_toGNS (x y z : CStarMatrix n n ℂ) :
    normalizedTraceBimoduleEquiv n (x ⊗ₜ op y)
        ((normalizedTraceMap n : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).toGNS z) =
      (normalizedTraceMap n : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).toGNS (x * z * y) := by
  rw [normalizedTraceBimoduleEquiv_apply, gnsProductNonUnitalStarAlgHom_tmul_apply_toGNS]

/-- The bimodule identification is isometric for the minimal C⋆-norm, the unique C⋆-norm on
`M_k ⊙ M_kᵒᵖ`. -/
theorem minTensorNorm_eq_norm_normalizedTraceBimoduleEquiv
    (t : CStarMatrix n n ℂ ⊗[ℂ] (CStarMatrix n n ℂ)ᵐᵒᵖ) :
    TauCeti.minTensorNorm (CStarMatrix n n ℂ) (CStarMatrix n n ℂ)ᵐᵒᵖ t =
      ‖normalizedTraceBimoduleEquiv n t‖ :=
  TauCeti.minTensorNorm_eq_norm_of_bijective
    (Φ := (normalizedTraceBimoduleEquiv n).toNonUnitalStarAlgHom)
    (normalizedTraceBimoduleEquiv n).bijective t

/-- The vector functional of the bimodule identification at the GNS vector `Ω = [1]` is
`x ⊗ yᵒᵖ ↦ tr_k(x y)`. -/
theorem normalizedTrace_mul_eq_inner_normalizedTraceBimoduleEquiv (x y : CStarMatrix n n ℂ) :
    normalizedTrace (x * y) =
      ⟪(normalizedTraceMap n : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).gnsVector,
        normalizedTraceBimoduleEquiv n (x ⊗ₜ op y)
          (normalizedTraceMap n : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).gnsVector⟫_ℂ := by
  rw [normalizedTraceBimoduleEquiv_apply, ← gnsTensorFunctional_eq_inner,
    gnsTensorFunctional_tmul]
  simp

end CStarMatrix
