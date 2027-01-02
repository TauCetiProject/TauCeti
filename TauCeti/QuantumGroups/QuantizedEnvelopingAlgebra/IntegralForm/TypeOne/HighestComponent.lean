/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.TensorProduct.Contraction
public import TauCeti.Algebra.Module.GradedModule.LineCoord
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.NegativeBaseChange
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TensorProduct
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Primitive
import TauCeti.Algebra.Algebra.Subalgebra.LinearMap
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Maximal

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
  `A ⊗ N` killed by all `Eᵢ^(r)`, `r > 0`. The hypothesis holds if `A` is a simple type-1 module and
  `a` a highest-weight vector (`IsHighestWeightVector.primitiveVectors_le_span`), and for `A = L(λ)`
  (`primitiveVectors_simpleModule_le_span`). If every weight vector of `A` killed by the `Eᵢ` is a
  multiple of `a`, then `τ` is injective on the vectors killed by the `Eᵢ`.

The map `τ` does not commute with the `Eⱼ` in general. The hypothesis on the primitive vectors is
needed: for `SL₂`, `q² = -1`, the Weyl module `A = Δ(2)` and the trivial module `N = k`, the vector
`F v₂ ⊗ 1` is killed by all `Eᵢ^(r)`, `r > 0`, and `τ` maps it to zero.

The general statements are over a commutative ring and for a functional `ξ` in place of the
coefficient of `a`. No module has to be finite-dimensional, and `N` needs no grading.

## Main results

In the namespace `TauCeti.QuantizedEnvelopingAlgebra`:

* `contractFst_specializedDividedF_smul`, `contractFst_negativeToForm_smul`: if a functional `ξ`
  vanishes on the images of the `Fⱼ^(r)`, `r > 0`, the contraction with `ξ` commutes with the
  `Fⱼ^(n)` and with the negative half.
* `contractSnd_specializedDividedE_smul`: the contraction of the second factor of `Eᵢ^(r) x`.
* `SatisfiesWeightLaws.lineCoord_specializedDividedE_smul`: the coefficient of `a` in `Eᵢ^(n) x`
  depends only on the component of `x` of weight `λ - nαᵢ`.
* `SatisfiesWeightLaws.lineCoord_specializedDividedF_succ_smul_eq_zero`: the coefficient of `a` is
  such a functional if `A` satisfies the weight laws and all weights of `A` are at most `λ`.
* `contractFst_assoc_tensorMap_sum`: for a morphism `φ : B → A ⊗ V` and `ξ` as above, the
  contraction of `∑ᵢ φ(uᵢ b) ⊗ nᵢ`, with `uᵢ` in the negative half, is `∑ᵢ uᵢ τ(φ(b)) ⊗ nᵢ`.
* `eq_zero_of_contractFst_eq_zero`: let `S` be a set of divided powers of the `Eᵢ`, and let `ξ`
  vanish outside degree `λ` and be nonzero on every nonzero homogeneous vector of `A` killed by `S`.
  If `N` is projective over the base ring, the contraction with `ξ` is injective on the vectors of
  `A ⊗ N` killed by `S`.
* `SatisfiesWeightLaws.injOn_contractFst_lineCoord_primitive`,
  `SatisfiesWeightLaws.injOn_contractFst_lineCoord_dividedE_one`: the two statements on injectivity
  above, for `A` that satisfies the weight laws.

## References

* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104
  (1991), 1–59.
-/

public section

open Finset LaurentPolynomial
open scoped TensorProduct

namespace TauCeti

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

/-- Let `ξ` be a functional that vanishes on all pieces of degree different from `λ`, and let
`r > 0`. If `Fⱼ^(r)` maps degree `μ` to `μ - rαⱼ` for every `μ`, and `λ + rαⱼ` is not a weight, then
`ξ` vanishes on the image of `Fⱼ^(r)`. -/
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
  -- The negative half acts through `negativeToForm`, by definition of the two actions.
  let := Module.compHom (Tensor R 𝒰 M N) (negativeToForm D R R).toRingHom
  let := Module.compHom N (negativeToForm D R R).toRingHom
  refine (contractFst 𝒰 ξ).toAddMonoidHom.map_smul_of_adjoin_eq_top
    (adjoin_range_negativeDividedF D R) (fun r y => ?_) ?_ u x
  · change contractFst 𝒰 ξ (negativeToForm D R R (algebraMap R _ r) • y) =
      negativeToForm D R R (algebraMap R _ r) • contractFst 𝒰 ξ y
    simp only [AlgHom.commutes, algebraMap_smul, map_smul]
  · rintro _ ⟨p, rfl⟩ y
    change contractFst 𝒰 ξ (negativeToForm D R R (negativeDividedF D R p.1 p.2) • y) =
      negativeToForm D R R (negativeDividedF D R p.1 p.2) • contractFst 𝒰 ξ y
    simpa only [negativeToForm_negativeDividedF] using
      contractFst_specializedDividedF_smul (hξ p.1) p.2 y

/-- **Two steps, for a morphism** `φ : B → M ⊗ V`: if `ξ` vanishes on the images of the `Fⱼ^(r)`,
`r > 0`, and the `uᵢ` are elements of the negative half, the `V ⊗ N`-valued contraction of
`∑ᵢ φ(uᵢ b) ⊗ nᵢ` is `∑ᵢ uᵢ τ(φ(b)) ⊗ nᵢ`. So it is determined by the vector `τ(φ(b))`. -/
theorem contractFst_assoc_tensorMap_sum {ξ : Module.Dual R M}
    (hξ : ∀ j r m, ξ (specializedDividedF D R j (r + 1) • m) = 0) (φ : B →ₗ[𝒰] Tensor R 𝒰 M V)
    (b : B) {κ : Type*} (s : Finset κ) (u : κ → NegativeBaseChange D R) (n : κ → N) :
    contractFst 𝒰 ξ (assoc R 𝒰 M V N (tensorMap R 𝒰 φ LinearMap.id
        (∑ i ∈ s, tmul R 𝒰 (negativeToForm D R R (u i) • b) (n i)))) =
      ∑ i ∈ s, tmul R 𝒰 (negativeToForm D R R (u i) • contractFst 𝒰 ξ (φ b)) (n i) := by
  simp only [map_sum, tensorMap_tmul, map_smul, LinearMap.id_apply,
    contractFst_assoc_tmul, contractFst_negativeToForm_smul hξ]

/-! ### Injectivity -/

/-- The contraction of the second factor of `Eᵢ^(r) x`, by the coproduct of `Eᵢ^(r)`. -/
theorem contractSnd_specializedDividedE_smul (η : Module.Dual R N) (i : ι) (r : ℕ)
    (x : Tensor R 𝒰 M N) : contractSnd 𝒰 η (specializedDividedE D R i r • x) = ∑ a ∈ range (r + 1),
      algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i * (a * (r - a)) : ℕ)) •
        specializedDividedE D R i a • specializedK D R (D.simpleTorus i) ^ (r - a) •
          contractSnd 𝒰 (η ∘ₗ Algebra.lsmul R R N (specializedDividedE D R i (r - a))) x := by
  induction x using Tensor.inductionOn with
  | htmul m n =>
    rw [specializedDividedE_smul_tmul, map_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [map_smul, contractSnd_tmul, LinearMap.comp_apply, Algebra.lsmul_apply]
    rw [smul_algebra_smul_comm _ (specializedK D R (D.simpleTorus i) ^ (r - a)),
      smul_algebra_smul_comm _ (specializedDividedE D R i a)]
  | hadd x y hx hy => simp only [smul_add, map_add, hx, hy, sum_add_distrib]

/-- If `Eᵢ x = 0` and the functional `η` vanishes on `Eᵢ N`, then `Eᵢ` kills the contraction of the
second factor of `x` with `η`. -/
theorem specializedDividedE_one_smul_contractSnd_eq_zero {η : Module.Dual R N} {i : ι}
    (hη : ∀ n, η (specializedDividedE D R i 1 • n) = 0) {x : Tensor R 𝒰 M N}
    (hx : specializedDividedE D R i 1 • x = 0) :
    specializedDividedE D R i 1 • contractSnd 𝒰 η x = 0 := by
  have h1 := contractSnd_specializedDividedE_smul η i 1 x
  have h2 : η ∘ₗ Algebra.lsmul R R N (specializedDividedE D R i 1) = 0 :=
    LinearMap.ext fun n => by simp [hη n]
  have h3 : η ∘ₗ (1 : Module.End R N) = η := LinearMap.ext fun _ => rfl
  have h4 : contractSnd (M := M) 𝒰 (0 : Module.Dual R N) x = 0 := by
    rw [contractSnd_apply, map_zero, LinearMap.zero_apply]
  rw [hx, map_zero, sum_range_succ, sum_range_one] at h1
  simpa [h2, h3, h4] using h1.symm

variable [DecidableEq X] {G : InternalGrading R M X}

/-- The leading term of `Eᵢ^(r) x`: if no weight `μ + tαᵢ` with `t > 0` occurs in `x`, then the
component of weight `μ + rαᵢ` of `Eᵢ^(r) x` is `Eᵢ^(r)` of the component of weight `μ` of `x`. -/
private theorem homogeneousComponent_contractSnd_specializedDividedE_smul
    (hE : ∀ i r μ, ∀ m ∈ G.piece μ, specializedDividedE D R i r • m ∈ G.piece (μ + r • D.root i))
    (hK : ∀ i n μ, ∀ m ∈ G.piece μ, specializedK D R (D.simpleTorus i) ^ n • m ∈ G.piece μ)
    {x : Tensor R 𝒰 M N} {μ : X} {i : ι}
    (hμ : ∀ (t : ℕ) (η : Module.Dual R N),
      homogeneousComponent G.piece (μ + (t + 1) • D.root i) (contractSnd 𝒰 η x) = 0)
    (η : Module.Dual R N) (r : ℕ) :
    homogeneousComponent G.piece (μ + r • D.root i)
        (contractSnd 𝒰 η (specializedDividedE D R i r • x)) =
      specializedDividedE D R i r • homogeneousComponent G.piece μ (contractSnd 𝒰 η x) := by
  have hcomp {u : 𝒰} {d : X} (hu : ∀ ν, ∀ m ∈ G.piece ν, u • m ∈ G.piece (ν + d)) (ν : X) (m : M) :
      homogeneousComponent G.piece (ν + d) (u • m) = u • homogeneousComponent G.piece ν m := by
    simpa using ((LinearMap.isHomogeneous_def (f := Algebra.lsmul R R M u)).2 hu).map_decompose ν m
      |>.symm
  have hE' (a : ℕ) := hcomp (hE i a)
  have hK' (n : ℕ) (ν : X) (m : M) :
      homogeneousComponent G.piece ν (specializedK D R (D.simpleTorus i) ^ n • m) =
        specializedK D R (D.simpleTorus i) ^ n • homogeneousComponent G.piece ν m := by
    simpa only [add_zero] using hcomp (d := 0) (by simpa only [add_zero] using hK i n) ν m
  rw [contractSnd_specializedDividedE_smul, map_sum, sum_eq_single_of_mem r (by simp)]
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

The grading of `M` is compatible with the action: `Eᵢ^(r)` maps degree `μ` to `μ + rαᵢ`, and `Kᵢ`
preserves degrees. The module `N` is projective over the base ring, and needs no grading. -/
theorem eq_zero_of_contractFst_eq_zero [Module.Projective R N] {J : Set (ι × ℕ)}
    (hE : ∀ i r μ, ∀ m ∈ G.piece μ, specializedDividedE D R i r • m ∈ G.piece (μ + r • D.root i))
    (hK : ∀ i n μ, ∀ m ∈ G.piece μ, specializedK D R (D.simpleTorus i) ^ n • m ∈ G.piece μ)
    {lam : X} {ξ : Module.Dual R M} (hξ : ∀ μ, μ ≠ lam → ∀ m ∈ G.piece μ, ξ m = 0)
    (hprim : ∀ μ, ∀ m ∈ G.piece μ, (∀ p ∈ J, specializedDividedE D R p.1 p.2 • m = 0) →
      ξ m = 0 → m = 0)
    {x : Tensor R 𝒰 M N} (hx : ∀ p ∈ J, specializedDividedE D R p.1 p.2 • x = 0)
    (h0 : contractFst 𝒰 ξ x = 0) : x = 0 := by
  by_contra hne
  have hS : {μ | ∃ η : Module.Dual R N,
      homogeneousComponent G.piece μ (contractSnd 𝒰 η x) ≠ 0}.Nonempty := by
    by_contra hS
    refine hne (eq_of_forall_contractSnd_eq 𝒰 fun η => homogeneousComponent_ext G.piece fun μ => ?_)
    rw [map_zero, map_zero]
    exact by_contra fun h => hS ⟨μ, η, h⟩
  obtain ⟨μ, ⟨η, hη⟩, hμ⟩ :=
    D.exists_mem_forall_add_succ_nsmul_root_notMem
      (finite_setOf_exists_homogeneousComponent_contractSnd_ne_zero 𝒰 x) hS
  -- No weight of `x` in the first factor is higher than `μ`.
  have hmax (i : ι) (t : ℕ) (η : Module.Dual R N) :
      homogeneousComponent G.piece (μ + (t + 1) • D.root i) (contractSnd 𝒰 η x) = 0 :=
    by_contra fun h => hμ i t ⟨η, h⟩
  refine hη (hprim μ _ (homogeneousComponent_mem _ _ _) (fun p hp => ?_) ?_)
  · rw [← homogeneousComponent_contractSnd_specializedDividedE_smul hE hK (hmax p.1), hx p hp,
      map_zero, map_zero]
  · by_cases hlam : μ = lam
    · subst hlam
      have h := G.map_eq_map_decompose ξ.toAddMonoidHom (i := μ)
        (fun ν m hm hν => hξ ν hν m hm) (contractSnd 𝒰 η x)
      rw [LinearMap.toAddMonoidHom_coe, apply_contractSnd, h0, map_zero] at h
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

/-- Let `M` satisfy the weight laws, with `M_λ = k a`. If all weights of `M` lie in `λ - Q⁺`, the
coordinate of `a` vanishes on the images of the `Fⱼ^(r)`, `r > 0`. This is the hypothesis on `ξ` in
`contractFst_specializedDividedF_smul`, `contractFst_negativeToForm_smul` and
`contractFst_assoc_tensorMap_sum`. -/
theorem SatisfiesWeightLaws.lineCoord_specializedDividedF_succ_smul_eq_zero
    (h : SatisfiesWeightLaws D M G.piece) (hline : G.piece lam = k ∙ a) (ha : a ≠ 0)
    (hwt : ∀ μ, G.piece μ ≠ ⊥ → lam - μ ∈ AddSubmonoid.closure (Set.range D.root))
    (j : ι) (r : ℕ) (m : M) :
    G.lineCoord hline ha (specializedDividedF D k j (r + 1) • m) = 0 := by
  refine apply_specializedDividedF_succ_smul_eq_zero
    (fun _ hμ _ hm => G.lineCoord_of_mem_ne hline ha hμ hm)
    (fun _ _ hm => h.dividedF_smul_mem hm j (r + 1)) (by_contra fun hne => ?_) m
  exact D.add_succ_nsmul_root_ne_zero (hwt _ hne) j r (by abel)

/-- Let `M` satisfy the weight laws, with `M_λ = k a`. The coordinate of `a` in `Eᵢ^(n) x` is the
one in `Eᵢ^(n) x'`, where `x'` is the component of `x` of weight `λ - nαᵢ`. -/
theorem SatisfiesWeightLaws.lineCoord_specializedDividedE_smul (h : SatisfiesWeightLaws D M G.piece)
    (hline : G.piece lam = k ∙ a) (ha : a ≠ 0) (i : ι) (n : ℕ) (x : M) :
    G.lineCoord hline ha (specializedDividedE D k i n • x) =
      G.lineCoord hline ha
        (specializedDividedE D k i n • homogeneousComponent G.piece (lam - n • D.root i) x) := by
  simpa using G.map_eq_map_decompose
    (G.lineCoord hline ha ∘ₗ Algebra.lsmul k k M (specializedDividedE D k i n)).toAddMonoidHom
    (fun μ y hy hμ => G.lineCoord_of_mem_ne hline ha (fun h0 => hμ (eq_sub_of_add_eq h0))
      (h.dividedE_smul_mem hy i n)) x

/-- Let `M` satisfy the weight laws, with `M_λ = k a`. If `λ - nαᵢ` is not a weight, the coordinate
of `a` in `Eᵢ^(n) x` is zero. -/
theorem SatisfiesWeightLaws.lineCoord_specializedDividedE_smul_eq_zero
    (h : SatisfiesWeightLaws D M G.piece) (hline : G.piece lam = k ∙ a) (ha : a ≠ 0) {i : ι}
    {n : ℕ} (hbot : G.piece (lam - n • D.root i) = ⊥) (x : M) :
    G.lineCoord hline ha (specializedDividedE D k i n • x) = 0 := by
  rw [h.lineCoord_specializedDividedE_smul, (Submodule.eq_bot_iff _).1 hbot _
    (homogeneousComponent_mem _ _ _), smul_zero, map_zero]

/-- Let `M` satisfy the weight laws, with `M_λ = k a`. The coordinate of `a` in `Eᵢ^(n) K_y^r x` is
the one in `Eᵢ^(n) x` times the scalar by which `K_y^r` acts on the weight `λ - nαᵢ`. -/
theorem SatisfiesWeightLaws.lineCoord_specializedDividedE_smul_k_pow_smul
    (h : SatisfiesWeightLaws D M G.piece) (hline : G.piece lam = k ∙ a) (ha : a ≠ 0) (i : ι)
    (n r : ℕ) (y : Y) (x : M) :
    G.lineCoord hline ha (specializedDividedE D k i n • specializedK D k y ^ r • x) =
      (laurentParameter k ^ D.pairing (lam - n • D.root i) y) ^ r *
        G.lineCoord hline ha (specializedDividedE D k i n • x) := by
  have h1 := G.map_eq_map_decompose
    (G.lineCoord hline ha ∘ₗ Algebra.lsmul k k M (specializedDividedE D k i n) ∘ₗ
      Algebra.lsmul k k M (specializedK D k y ^ r)).toAddMonoidHom
    (fun μ z hz hμ => G.lineCoord_of_mem_ne hline ha (fun h0 => hμ (eq_sub_of_add_eq h0))
      (h.dividedE_smul_mem (h.k_pow_smul_mem hz y r) i n)) x
  simp only [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, Algebra.lsmul_apply] at h1
  rw [h1, h.k_pow_smul (SetLike.coe_mem _),
    smul_algebra_smul_comm _ (specializedDividedE D k i n), map_smul, smul_eq_mul,
    h.lineCoord_specializedDividedE_smul hline ha i n x, homogeneousComponent_apply]

variable [IsIntegralFormTensorSeparated D k] [AddCommGroup N] [Module k N]
  [Module (IntegralFormBaseChange D k) N] [IsScalarTower k (IntegralFormBaseChange D k) N]

/-- **Injectivity of the highest component**: let `M` satisfy the weight laws, with `M_λ = k a`, and
let `J` be a set of pairs `(i, r)`. If every weight vector of `M` killed by the `Eᵢ^(r)` with
`(i, r) ∈ J` is a multiple of `a`, then `τ : M ⊗ N → N` is injective on the vectors killed by these
`Eᵢ^(r)`. The vectors of `M ⊗ N` need not have a weight. -/
theorem SatisfiesWeightLaws.injOn_contractFst_lineCoord (h : SatisfiesWeightLaws D M G.piece)
    (hline : G.piece lam = k ∙ a) (ha : a ≠ 0) (J : Set (ι × ℕ))
    (hJ : ∀ μ, ∀ m ∈ G.piece μ, (∀ p ∈ J, specializedDividedE D k p.1 p.2 • m = 0) → m ∈ k ∙ a) :
    Set.InjOn (contractFst (N := N) 𝒰 (G.lineCoord hline ha))
      {x | ∀ p ∈ J, specializedDividedE D k p.1 p.2 • x = 0} := by
  intro x hx y hy hxy
  refine sub_eq_zero.1 (eq_zero_of_contractFst_eq_zero
    (fun i r _ _ hm => h.dividedE_smul_mem hm i r)
    (fun i n _ _ hm => h.k_pow_smul_mem hm (D.simpleTorus i) n)
    (fun _ hμ _ hm => G.lineCoord_of_mem_ne hline ha hμ hm) (fun μ m hm hm' h0 => ?_)
    (fun p hp => by rw [smul_sub, hx p hp, hy p hp, sub_self]) (by rw [map_sub, hxy, sub_self]))
  have hmem : m ∈ G.piece lam := hline ▸ hJ μ m hm hm'
  rw [← G.lineCoord_apply_smul hline ha hmem, h0, zero_smul]

/-- **The highest component is injective on primitive vectors**: let `M` satisfy the weight laws,
with `M_λ = k a`. If every primitive vector of `M` is a multiple of `a`, then `τ : M ⊗ N → N` is
injective on the vectors killed by all `Eᵢ^(r)`, `r > 0`, and so on the primitive vectors of each
weight. -/
theorem SatisfiesWeightLaws.injOn_contractFst_lineCoord_primitive
    (h : SatisfiesWeightLaws D M G.piece) (hline : G.piece lam = k ∙ a) (ha : a ≠ 0)
    (hprim : ∀ μ, primitiveVectors D G μ ≤ k ∙ a) :
    Set.InjOn (contractFst (N := N) 𝒰 (G.lineCoord hline ha))
      {x | ∀ i r, specializedDividedE D k i (r + 1) • x = 0} :=
  (h.injOn_contractFst_lineCoord hline ha (Set.range fun p : ι × ℕ => (p.1, p.2 + 1))
    fun μ _ hm hm' => hprim μ (mem_primitiveVectors.2 ⟨hm, fun i r => hm' _ ⟨(i, r), rfl⟩⟩)).mono
      fun _ hx => Set.forall_mem_range.2 fun p => hx p.1 p.2

/-- **The highest component is injective on the vectors killed by the `Eᵢ`**, if `M` satisfies the
weight laws, `M_λ = k a`, and every weight vector of `M` killed by the `Eᵢ` is a multiple of `a`. -/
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
