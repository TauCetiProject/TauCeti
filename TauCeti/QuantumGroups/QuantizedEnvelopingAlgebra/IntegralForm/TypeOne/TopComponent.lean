/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.TensorProduct.Contraction
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.NegativeBaseChange
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TensorProduct
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Primitive
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Simple
import Mathlib.Algebra.Order.Group.Cone
import TauCeti.Algebra.DirectSum.Component

/-!
# Highest components in a tensor product

Let `U_k` be the specialized integral form over a field `k` for which it is a Hopf algebra, let `A`
be a graded `U_k`-module whose weight space `A_λ` is a line `k a`, and let `N` be any `U_k`-module.
The *highest component* `τ : A ⊗ N → N` is the linear map with `τ(a ⊗ n) = n` and
`τ(A_μ ⊗ N) = 0` for `μ ≠ λ`. It is the contraction `BialgebraModule.contractFst` with the
functional `InternalGrading.lineCoord` on `A`, which is the coefficient of `a` in the component of
weight `λ`.

* If all weights of `A` are at most `λ`, then `τ` commutes with the `Fⱼ^(n)`, and so with the
  negative half of `U_k`.
* If every primitive vector of `A` is a multiple of `a`, then `τ` is injective on the vectors of
  `A ⊗ N` killed by all `Eᵢ^(r)`, `r > 0`. This holds for simple type-1 modules. If every weight
  vector of `A` killed by the `Eᵢ` is a multiple of `a`, then `τ` is injective on the vectors killed
  by the `Eᵢ`.

The map `τ` does not commute with the `Eⱼ` in general. The hypothesis on the primitive vectors is
needed: for `SL₂` and `q² = -1` the vector `F v₂` of the Weyl module `Δ(2)` is primitive of weight
`0`, and `τ` maps it to zero.

The general statements are over a commutative ring and for a functional `ξ` in place of the
coefficient of `a`. No module has to be finite-dimensional, and `N` needs no grading.

## Main definitions

* `TauCeti.InternalGrading.lineCoord`: the coefficient of `a` in the component of degree `λ`, if the
  piece of degree `λ` is the line `k a`.

## Main results

In the namespace `TauCeti.QuantizedEnvelopingAlgebra`:

* `contractFst_specializedDividedF_smul`, `contractFst_negativeToForm_smul`: a contraction commutes
  with the `Fⱼ^(n)`, and with the negative half, if `ξ` vanishes on the images of the `Fⱼ^(r)`,
  `r > 0`.
* `contractFst_assoc_tensorMap_sum`: for a morphism `φ : B → A ⊗ V`, the highest component of
  `∑ᵢ φ(uᵢ b) ⊗ nᵢ`, with `uᵢ` in the negative half, is `∑ᵢ uᵢ τ(φ(b)) ⊗ nᵢ`.
* `eq_zero_of_contractFst_eq_zero`: a contraction is injective on the vectors killed by a set of
  divided powers of the `Eᵢ`.
* `SatisfiesWeightLaws.injOn_contractFst_lineCoord_primitive`,
  `SatisfiesWeightLaws.injOn_contractFst_lineCoord_dividedE_one`: the two statements on injectivity
  above.
* `IsHighestWeightVector.primitiveVectors_le_span`, `primitiveVectors_simpleModule_le_span`: the
  primitive vectors of a simple type-1 module, and of `L(λ)`, are the multiples of the
  highest-weight vector.

## References

* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104
  (1991), 1–59.
-/

public section

open Finset LaurentPolynomial
open scoped TensorProduct

namespace TauCeti

namespace InternalGrading

variable {k M X : Type*} [Ring k] [IsDomain k] [AddCommGroup M] [Module k M]
  [Module.IsTorsionFree k M] [DecidableEq X] (G : InternalGrading k M X) {lam mu : X} {a m : M}

/-- If the piece of degree `λ` is the line `k a`, the linear functional that maps a vector to the
coefficient of `a` in its component of degree `λ`. -/
noncomputable def lineCoord (hline : G.piece lam = k ∙ a) (ha : a ≠ 0) : M →ₗ[k] k :=
  (LinearEquiv.coord k M a ha).toLinearMap ∘ₗ
    (LinearEquiv.ofEq _ _ hline).toLinearMap ∘ₗ homogeneousProj G.piece lam

/-- A vector of degree `λ` is its coordinate times `a`. -/
theorem lineCoord_smul (hline : G.piece lam = k ∙ a) (ha : a ≠ 0) (hm : m ∈ G.piece lam) :
    G.lineCoord hline ha m • a = m := by
  rw [lineCoord, LinearMap.comp_apply, LinearMap.comp_apply, homogeneousProj_apply_of_mem _ hm]
  exact LinearEquiv.coord_apply_smul k M a ha _

/-- The coordinate of `a` is `1`. -/
@[simp]
theorem lineCoord_self (hline : G.piece lam = k ∙ a) (ha : a ≠ 0) : G.lineCoord hline ha a = 1 := by
  have h := G.lineCoord_smul hline ha (hline ▸ Submodule.mem_span_singleton_self a)
  exact smul_left_injective k ha (h.trans (one_smul k a).symm)

/-- The coordinate vanishes on the pieces of degree different from `λ`. -/
theorem lineCoord_of_mem_ne (hline : G.piece lam = k ∙ a) (ha : a ≠ 0) (hmu : mu ≠ lam)
    (hm : m ∈ G.piece mu) : G.lineCoord hline ha m = 0 := by
  rw [lineCoord, LinearMap.comp_apply, LinearMap.comp_apply,
    homogeneousProj_apply_of_mem_ne _ hm hmu, map_zero, map_zero]

end InternalGrading

namespace QuantizedEnvelopingAlgebra

open BialgebraModule

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y}

section Ring

variable {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
  {M N V B : Type*} [AddCommGroup M] [Module R M] [Module (IntegralFormBaseChange D R) M]
  [IsScalarTower R (IntegralFormBaseChange D R) M]
  [AddCommGroup N] [Module R N] [Module (IntegralFormBaseChange D R) N]
  [IsScalarTower R (IntegralFormBaseChange D R) N]
  [AddCommGroup V] [Module R V] [Module (IntegralFormBaseChange D R) V]
  [IsScalarTower R (IntegralFormBaseChange D R) V]
  [AddCommGroup B] [Module R B] [Module (IntegralFormBaseChange D R) B]
  [IsScalarTower R (IntegralFormBaseChange D R) B]

local notation "𝒰" => IntegralFormBaseChange D R

/-! ### Lowering operators -/

/-- Let `ξ` be a functional that vanishes on all pieces of degree different from `λ`. If no
`λ + rαⱼ` with `r > 0` is a weight, then `ξ` vanishes on the image of `Fⱼ^(r)`. -/
theorem apply_specializedDividedF_succ_smul_eq_zero [DecidableEq X] {G : InternalGrading R M X}
    {lam : X} {ξ : Module.Dual R M} (hξ : ∀ μ, μ ≠ lam → ∀ m ∈ G.piece μ, ξ m = 0) {j : ι} {r : ℕ}
    (hF : ∀ μ, ∀ m ∈ G.piece μ,
      specializedDividedF D R j (r + 1) • m ∈ G.piece (μ - (r + 1) • D.root j))
    (hbot : G.piece (lam + (r + 1) • D.root j) = ⊥) (m : M) :
    ξ (specializedDividedF D R j (r + 1) • m) = 0 := by
  have h := G.map_eq_map_decompose
    (ξ ∘ₗ Algebra.lsmul R R M (specializedDividedF D R j (r + 1))).toAddMonoidHom
    (i := lam + (r + 1) • D.root j)
    (fun μ x hx hμ => hξ _ (fun h => hμ (sub_eq_iff_eq_add.1 h)) _ (hF μ x hx)) m
  have h0 : (DirectSum.decompose G.piece m (lam + (r + 1) • D.root j) : M) = 0 := by
    rw [← Submodule.mem_bot R, ← hbot]
    exact SetLike.coe_mem _
  rw [h0, map_zero] at h
  simpa using h

variable [IsIntegralFormTensorSeparated D R]

/-- **The contraction commutes with the lowering operators**: if `ξ` vanishes on the images of the
`Fⱼ^(r)`, `r > 0`, then `τ(Fⱼ^(n) x) = Fⱼ^(n) τ(x)`. -/
theorem contractFst_specializedDividedF_smul {ξ : Module.Dual R M} {j : ι}
    (hξ : ∀ r m, ξ (specializedDividedF D R j (r + 1) • m) = 0) (n : ℕ) (x : Tensor R 𝒰 M N) :
    contractFst 𝒰 ξ (specializedDividedF D R j n • x) =
      specializedDividedF D R j n • contractFst 𝒰 ξ x := by
  induction x using Tensor.inductionOn with
  | htmul m v =>
    rw [specializedDividedF_smul_tmul, map_sum, sum_eq_single_of_mem 0 (by simp)]
    · simp [smul_algebra_smul_comm]
    · intro a _ ha
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
      rw [map_smul, contractFst_tmul, hξ, zero_smul, smul_zero]
  | hadd x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- **The contraction commutes with the negative half**, if `ξ` vanishes on the images of the
`Fⱼ^(r)`, `r > 0`. -/
theorem contractFst_negativeToForm_smul {ξ : Module.Dual R M}
    (hξ : ∀ j r m, ξ (specializedDividedF D R j (r + 1) • m) = 0) (u : NegativeBaseChange D R)
    (x : Tensor R 𝒰 M N) :
    contractFst 𝒰 ξ (negativeToForm D R R u • x) = negativeToForm D R R u • contractFst 𝒰 ξ x := by
  have hu : u ∈ Algebra.adjoin R (Set.range fun p : ι × ℕ => negativeDividedF D R p.1 p.2) :=
    adjoin_range_negativeDividedF D R ▸ Algebra.mem_top
  induction hu using Algebra.adjoin_induction generalizing x with
  | mem _ h =>
    obtain ⟨p, rfl⟩ := h
    simpa using contractFst_specializedDividedF_smul (hξ p.1) p.2 x
  | algebraMap r => simp only [AlgHom.commutes, algebraMap_smul, map_smul]
  | add u v _ _ hu hv => simp only [map_add, add_smul, hu, hv]
  | mul u v _ _ hu hv => simp only [map_mul, mul_smul, hu, hv]

/-- **Two steps, for a morphism** `φ : B → M ⊗ V`: if `uᵢ` are elements of the negative half, the
`V ⊗ N`-valued contraction of `∑ᵢ φ(uᵢ b) ⊗ nᵢ` is `∑ᵢ uᵢ τ(φ(b)) ⊗ nᵢ`. So it is determined by the
vector `τ(φ(b))`. -/
theorem contractFst_assoc_tensorMap_sum {ξ : Module.Dual R M}
    (hξ : ∀ j r m, ξ (specializedDividedF D R j (r + 1) • m) = 0) (φ : B →ₗ[𝒰] Tensor R 𝒰 M V)
    (b : B) {κ : Type*} (s : Finset κ) (u : κ → NegativeBaseChange D R) (n : κ → N) :
    contractFst 𝒰 ξ (assoc R 𝒰 M V N (tensorMap R 𝒰 φ LinearMap.id
        (∑ i ∈ s, tmul R 𝒰 (negativeToForm D R R (u i) • b) (n i)))) =
      ∑ i ∈ s, tmul R 𝒰 (negativeToForm D R R (u i) • contractFst 𝒰 ξ (φ b)) (n i) := by
  have h (y : Tensor R 𝒰 M V) (v : N) :
      contractFst 𝒰 ξ (assoc R 𝒰 M V N (tmul R 𝒰 y v)) = tmul R 𝒰 (contractFst 𝒰 ξ y) v := by
    simpa using contractFst_assoc_rTensor 𝒰 ξ LinearMap.id (tmul R 𝒰 y v)
  simp only [map_sum, tensorMap_tmul, map_smul, LinearMap.id_apply, h,
    contractFst_negativeToForm_smul hξ]

/-! ### Injectivity -/

/-- The contraction `m ⊗ n ↦ η(n) m` of the second factor. -/
private noncomputable def slice (η : Module.Dual R N) : Tensor R 𝒰 M N →ₗ[R] M :=
  (TensorProduct.rid R M).toLinearMap ∘ₗ η.lTensor M ∘ₗ (tensorEquiv R 𝒰 M N).toLinearMap

private theorem slice_tmul (η : Module.Dual R N) (m : M) (n : N) :
    slice η (tmul R 𝒰 m n) = η n • m := by
  simp [slice]

/-- If `N` is projective, the contractions of the second factor separate the points. -/
private theorem eq_zero_of_slice [Module.Projective R N] {x : Tensor R 𝒰 M N}
    (hx : ∀ η : Module.Dual R N, slice η x = 0) : x = 0 := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ‹Module.Projective R N›
  have hinj : Function.Injective (s.lTensor M) := by
    refine Function.LeftInverse.injective (g := (Finsupp.linearCombination R id).lTensor M)
      fun y => ?_
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hs, LinearMap.lTensor_id,
      LinearMap.id_apply]
  have hcoord (y : Tensor R 𝒰 M N) (n : N) :
      TensorProduct.finsuppScalarRight R R M N (s.lTensor M (tensorEquiv R 𝒰 M N y)) n =
        slice (FunLike.evalLinearMap R (N →₀ R) n ∘ₗ s) y := by
    induction y using Tensor.inductionOn with
    | htmul m v => simp [slice_tmul, TensorProduct.finsuppScalarRight_apply_tmul_apply]
    | hadd y z hy hz => simp only [map_add, add_apply, hy, hz]
  apply (tensorEquiv R 𝒰 M N).injective
  apply hinj
  apply (TensorProduct.finsuppScalarRight R R M N).injective
  ext n
  rw [hcoord, hx]
  simp

private theorem slice_specializedDividedE_smul (η : Module.Dual R N) (i : ι) (r : ℕ)
    (x : Tensor R 𝒰 M N) : slice η (specializedDividedE D R i r • x) = ∑ a ∈ range (r + 1),
      algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i * (a * (r - a)) : ℕ)) •
        specializedDividedE D R i a • specializedK D R (D.simpleTorus i) ^ (r - a) •
          slice (η ∘ₗ Algebra.lsmul R R N (specializedDividedE D R i (r - a))) x := by
  induction x using Tensor.inductionOn with
  | htmul m n =>
    rw [specializedDividedE_smul_tmul, map_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [map_smul, slice_tmul, LinearMap.comp_apply, Algebra.lsmul_apply]
    rw [smul_algebra_smul_comm _ (specializedK D R (D.simpleTorus i) ^ (r - a)),
      smul_algebra_smul_comm _ (specializedDividedE D R i a)]
  | hadd x y hx hy => simp only [smul_add, map_add, hx, hy, sum_add_distrib]

variable [DecidableEq X] {G : InternalGrading R M X}

/-- Only finitely many weights occur in the contractions of the second factor of a tensor. -/
private theorem finite_slice_ne_zero (x : Tensor R 𝒰 M N) :
    {μ | ∃ η : Module.Dual R N, homogeneousComponent G.piece μ (slice η x) ≠ 0}.Finite := by
  classical
  induction x using Tensor.inductionOn with
  | htmul m n =>
    refine (DirectSum.decompose G.piece m).support.finite_toSet.subset fun μ ⟨η, hη⟩ => ?_
    rw [slice_tmul, map_smul, homogeneousComponent_apply] at hη
    refine Finset.mem_coe.2 (DFinsupp.mem_support_iff.2 fun h0 => hη ?_)
    rw [h0, Submodule.coe_zero, smul_zero]
  | hadd x y hx hy =>
    refine (hx.union hy).subset fun μ ⟨η, hη⟩ => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at h
    exact hη (by rw [map_add, map_add, h.1, h.2, add_zero])

/-- The leading term of `Eᵢ^(r) x`: if no weight `μ + tαᵢ` with `t > 0` occurs in `x`, then the
component of weight `μ + rαᵢ` of `Eᵢ^(r) x` is `Eᵢ^(r)` of the component of weight `μ` of `x`. -/
private theorem homogeneousComponent_slice_specializedDividedE_smul
    (hE : ∀ i r μ, ∀ m ∈ G.piece μ, specializedDividedE D R i r • m ∈ G.piece (μ + r • D.root i))
    (hK : ∀ i μ, ∀ m ∈ G.piece μ, specializedK D R (D.simpleTorus i) • m ∈ G.piece μ)
    {x : Tensor R 𝒰 M N} {μ : X} {i : ι}
    (hμ : ∀ (t : ℕ) (η : Module.Dual R N),
      homogeneousComponent G.piece (μ + (t + 1) • D.root i) (slice η x) = 0)
    (η : Module.Dual R N) (r : ℕ) :
    homogeneousComponent G.piece (μ + r • D.root i) (slice η (specializedDividedE D R i r • x)) =
      specializedDividedE D R i r • homogeneousComponent G.piece μ (slice η x) := by
  have hE' (a : ℕ) (ν : X) (m : M) :
      homogeneousComponent G.piece (ν + a • D.root i) (specializedDividedE D R i a • m) =
        specializedDividedE D R i a • homogeneousComponent G.piece ν m := by
    simpa only [homogeneousComponent_apply, LinearMap.toAddMonoidHom_coe,
      Algebra.lsmul_apply] using
      (DirectSum.map_decompose_shift G.piece G.piece
        (Algebra.lsmul R R M (specializedDividedE D R i a)).toAddMonoidHom (· + a • D.root i)
        (add_left_injective _) (hE i a) ν m).symm
  have hK' (n : ℕ) (ν : X) (m : M) :
      homogeneousComponent G.piece ν (specializedK D R (D.simpleTorus i) ^ n • m) =
        specializedK D R (D.simpleTorus i) ^ n • homogeneousComponent G.piece ν m := by
    induction n generalizing m with
    | zero => simp only [pow_zero, one_smul]
    | succ n ih =>
      rw [pow_succ, mul_smul, ih, mul_smul]
      congr 1
      simpa only [homogeneousComponent_apply, LinearMap.toAddMonoidHom_coe,
        Algebra.lsmul_apply, id_eq] using
        (DirectSum.map_decompose_shift G.piece G.piece
          (Algebra.lsmul R R M (specializedK D R (D.simpleTorus i))).toAddMonoidHom id
          Function.injective_id (hK i) ν m).symm
  rw [slice_specializedDividedE_smul, map_sum, sum_eq_single_of_mem r (by simp)]
  · simp [hE', Module.End.one_eq_id, -homogeneousComponent_apply]
  · intro a ha har
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt (lt_of_le_of_ne (mem_range_succ_iff.1 ha) har)
    have hw : μ + (a + t + 1) • D.root i = μ + (t + 1) • D.root i + a • D.root i := by
      rw [add_assoc μ, ← add_nsmul, show t + 1 + a = a + t + 1 by omega]
    rw [map_smul, hw, hE', hK', hμ, smul_zero, smul_zero, smul_zero]

/-- **Injectivity of the contraction.** Let `ξ` be a functional on `M` that vanishes on all pieces
of degree different from `λ`, and let `J` be a set of pairs `(i, r)`. Suppose that `ξ` is nonzero on
every nonzero homogeneous vector of `M` killed by the `Eᵢ^(r)` with `(i, r) ∈ J`. If a vector
`x ∈ M ⊗ N` is killed by these `Eᵢ^(r)` and its contraction is zero, then `x = 0`.

The module `N` is projective over the base ring, and needs no grading. -/
theorem eq_zero_of_contractFst_eq_zero [Module.Projective R N] {J : Set (ι × ℕ)}
    (hE : ∀ i r μ, ∀ m ∈ G.piece μ, specializedDividedE D R i r • m ∈ G.piece (μ + r • D.root i))
    (hK : ∀ i μ, ∀ m ∈ G.piece μ, specializedK D R (D.simpleTorus i) • m ∈ G.piece μ)
    {lam : X} {ξ : Module.Dual R M} (hξ : ∀ μ, μ ≠ lam → ∀ m ∈ G.piece μ, ξ m = 0)
    (hprim : ∀ μ, ∀ m ∈ G.piece μ, (∀ p ∈ J, specializedDividedE D R p.1 p.2 • m = 0) →
      ξ m = 0 → m = 0)
    {x : Tensor R 𝒰 M N} (hx : ∀ p ∈ J, specializedDividedE D R p.1 p.2 • x = 0)
    (h0 : contractFst 𝒰 ξ x = 0) : x = 0 := by
  by_contra hne
  let S := {μ | ∃ η : Module.Dual R N, homogeneousComponent G.piece μ (slice η x) ≠ 0}
  have hS : S.Nonempty := by
    by_contra hS
    refine hne (eq_zero_of_slice fun η => homogeneousComponent_ext G.piece fun μ => ?_)
    rw [map_zero]
    exact by_contra fun h => hS ⟨μ, η, h⟩
  let _ : PartialOrder X :=
    .ofAddSubmonoid (M := AddSubmonoid.closure (Set.range D.root)) fun _ hx hnx =>
      D.eq_zero_of_mem_closure_of_neg_mem hx hnx
  obtain ⟨μ, hμ⟩ := (finite_slice_ne_zero x).exists_maximal hS
  -- No weight of `x` in the first factor is higher than `μ`.
  have hmax (i : ι) (t : ℕ) (η : Module.Dual R N) :
      homogeneousComponent G.piece (μ + (t + 1) • D.root i) (slice η x) = 0 := by
    by_contra h
    have h1 := PartialOrder.ofAddSubmonoid_le_iff.mp (hμ.2 ⟨η, h⟩
      (PartialOrder.ofAddSubmonoid_le_iff.mpr (by
        rw [add_sub_cancel_left]; exact D.nsmul_root_mem_closure i _)))
    exact D.add_succ_nsmul_root_ne_zero h1 i t (by abel)
  obtain ⟨η, hη⟩ := hμ.1
  refine hη (hprim μ _ (homogeneousComponent_mem _ _ _) (fun p hp => ?_) ?_)
  · rw [← homogeneousComponent_slice_specializedDividedE_smul hE hK (hmax p.1), hx p hp, map_zero,
      map_zero]
  · by_cases hlam : μ = lam
    · subst hlam
      have hτ (y : Tensor R 𝒰 M N) : ξ (slice η y) = η (contractFst 𝒰 ξ y) := by
        induction y using Tensor.inductionOn with
        | htmul m n => simp [slice_tmul, mul_comm]
        | hadd y z hy hz => simp only [map_add, hy, hz]
      have h := G.map_eq_map_decompose ξ.toAddMonoidHom (i := μ)
        (fun ν m hm hν => hξ ν hν m hm) (slice η x)
      rw [LinearMap.toAddMonoidHom_coe, hτ, h0, map_zero] at h
      rw [homogeneousComponent_apply]
      exact h.symm
    · exact hξ μ hlam _ (homogeneousComponent_mem _ _ _)

end Ring

/-! ### Type-1 modules -/

section Field

variable {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k] [DecidableEq X]
  {M N : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M]
  {G : InternalGrading k M X} {lam : X} {a : M}

local notation "𝒰" => IntegralFormBaseChange D k

/-- If all weights of `M` lie in `λ - Q⁺`, the coordinate of `a` vanishes on the images of the
`Fⱼ^(r)`, `r > 0`. This is the hypothesis on `ξ` in `contractFst_specializedDividedF_smul`,
`contractFst_negativeToForm_smul` and `contractFst_assoc_tensorMap_sum`. -/
theorem SatisfiesWeightLaws.lineCoord_specializedDividedF_succ_smul
    (h : SatisfiesWeightLaws D M G.piece) (hline : G.piece lam = k ∙ a) (ha : a ≠ 0)
    (hwt : ∀ μ, G.piece μ ≠ ⊥ → lam - μ ∈ AddSubmonoid.closure (Set.range D.root))
    (j : ι) (r : ℕ) (m : M) :
    G.lineCoord hline ha (specializedDividedF D k j (r + 1) • m) = 0 := by
  refine apply_specializedDividedF_succ_smul_eq_zero
    (fun _ hμ _ hm => G.lineCoord_of_mem_ne hline ha hμ hm)
    (fun _ _ hm => h.dividedF_smul_mem hm j (r + 1)) (by_contra fun hne => ?_) m
  exact D.add_succ_nsmul_root_ne_zero (hwt _ hne) j r (by abel)

/-- **The primitive vectors of a simple type-1 module** with a highest-weight vector `a` are the
multiples of `a`. -/
theorem IsHighestWeightVector.primitiveVectors_le_span
    [IsSimpleModule (IntegralFormBaseChange D k) M] (ha : IsHighestWeightVector D G.piece lam a)
    (h : SatisfiesWeightLaws D M G.piece) (μ : X) : primitiveVectors D G μ ≤ k ∙ a := by
  intro m hm
  rw [mem_primitiveVectors] at hm
  obtain rfl | hm0 := eq_or_ne m 0
  · exact zero_mem _
  have hm' : IsHighestWeightVector D G.piece μ m := ⟨hm.1, hm.2, hm0⟩
  rw [← ha.piece_eq_span h ha.span_eq_top,
    ha.weight_unique hm' h ha.span_eq_top hm'.span_eq_top]
  exact hm.1

variable (k) in
/-- **The primitive vectors of `L(λ)`** are the multiples of the highest-weight vector. For `λ` not
dominant, `L(λ) = 0`. -/
theorem primitiveVectors_simpleModule_le_span (lam μ : X) :
    primitiveVectors D (simpleModuleGrading D k lam) μ ≤ k ∙ simpleModuleHighestVector D k lam := by
  by_cases hlam : D.IsDominant lam
  · have := isSimpleModule_simpleModule k hlam
    exact (isHighestWeightVector_simpleModuleHighestVector k hlam).primitiveVectors_le_span
      satisfiesWeightLaws_simpleModule μ
  · have := subsingleton_simpleModule_of_not_isDominant (k := k) hlam
    exact fun m _ => Subsingleton.elim 0 m ▸ zero_mem _

variable [IsIntegralFormTensorSeparated D k] [AddCommGroup N] [Module k N]
  [Module (IntegralFormBaseChange D k) N] [IsScalarTower k (IntegralFormBaseChange D k) N]

/-- **Injectivity of the highest component**: let `J` be a set of pairs `(i, r)`. If every weight
vector of `M` killed by the `Eᵢ^(r)` with `(i, r) ∈ J` is a multiple of `a`, then `τ : M ⊗ N → N` is
injective on the vectors killed by these `Eᵢ^(r)`. The vectors of `M ⊗ N` need not have a weight. -/
theorem SatisfiesWeightLaws.injOn_contractFst_lineCoord (h : SatisfiesWeightLaws D M G.piece)
    (hline : G.piece lam = k ∙ a) (ha : a ≠ 0) (J : Set (ι × ℕ))
    (hJ : ∀ μ, ∀ m ∈ G.piece μ, (∀ p ∈ J, specializedDividedE D k p.1 p.2 • m = 0) → m ∈ k ∙ a) :
    Set.InjOn (contractFst (N := N) 𝒰 (G.lineCoord hline ha))
      {x | ∀ p ∈ J, specializedDividedE D k p.1 p.2 • x = 0} := by
  intro x hx y hy hxy
  refine sub_eq_zero.1 (eq_zero_of_contractFst_eq_zero
    (fun i r _ _ hm => h.dividedE_smul_mem hm i r)
    (fun i _ _ hm => by simpa using h.k_pow_smul_mem hm (D.simpleTorus i) 1)
    (fun _ hμ _ hm => G.lineCoord_of_mem_ne hline ha hμ hm) (fun μ m hm hm' h0 => ?_)
    (fun p hp => by rw [smul_sub, hx p hp, hy p hp, sub_self]) (by rw [map_sub, hxy, sub_self]))
  have hmem : m ∈ G.piece lam := hline ▸ hJ μ m hm hm'
  rw [← G.lineCoord_smul hline ha hmem, h0, zero_smul]

/-- **The highest component is injective on primitive vectors**: if every primitive vector of `M` is
a multiple of `a`, then `τ : M ⊗ N → N` is injective on the vectors killed by all `Eᵢ^(r)`, `r > 0`,
and so on the primitive vectors of each weight. -/
theorem SatisfiesWeightLaws.injOn_contractFst_lineCoord_primitive
    (h : SatisfiesWeightLaws D M G.piece) (hline : G.piece lam = k ∙ a) (ha : a ≠ 0)
    (hprim : ∀ μ, primitiveVectors D G μ ≤ k ∙ a) :
    Set.InjOn (contractFst (N := N) 𝒰 (G.lineCoord hline ha))
      {x | ∀ i r, specializedDividedE D k i (r + 1) • x = 0} :=
  (h.injOn_contractFst_lineCoord hline ha (Set.range fun p : ι × ℕ => (p.1, p.2 + 1))
    fun μ _ hm hm' => hprim μ (mem_primitiveVectors.2 ⟨hm, fun i r => hm' _ ⟨(i, r), rfl⟩⟩)).mono
      fun _ hx => Set.forall_mem_range.2 fun p => hx p.1 p.2

/-- **The highest component is injective on the vectors killed by the `Eᵢ`**, if every weight vector
of `M` killed by the `Eᵢ` is a multiple of `a`. -/
theorem SatisfiesWeightLaws.injOn_contractFst_lineCoord_dividedE_one
    (h : SatisfiesWeightLaws D M G.piece) (hline : G.piece lam = k ∙ a) (ha : a ≠ 0)
    (hE : ∀ μ, ∀ m ∈ G.piece μ, (∀ i, specializedDividedE D k i 1 • m = 0) → m ∈ k ∙ a) :
    Set.InjOn (contractFst (N := N) 𝒰 (G.lineCoord hline ha))
      {x | ∀ i, specializedDividedE D k i 1 • x = 0} :=
  (h.injOn_contractFst_lineCoord hline ha (Set.range fun i : ι => (i, 1))
    fun μ m hm hm' => hE μ m hm fun i => hm' _ ⟨i, rfl⟩).mono
      fun _ hx => Set.forall_mem_range.2 hx

end Field

end QuantizedEnvelopingAlgebra

end TauCeti
