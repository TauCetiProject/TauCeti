/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bigraded.InternalGrading
public import TauCeti.Algebra.Bigraded.Stabilization
public import TauCeti.Algebra.Module.GradedModule.StableFactor
public import TauCeti.Algebra.Module.GradedModule.FormalCharacter
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Stable equivalence of bigraded vector spaces

The blocked grid homologies of a link depend on the size of the grid through tensor factors
`W = 𝔽_(0,0) ⊕ 𝔽_(-1,-1)`, so their link invariant is a bigraded vector space up to tensoring with
copies of `W`. This file sets up that notion for internally `ℤ × ℤ`-graded vector spaces and
reduces it to the Poincaré series `TauCeti.Bigraded.Series`, where
`TauCeti.Algebra.Bigraded.Stabilization` studies it.

* **Classification.** A finite-dimensional bigraded vector space is determined up to bigraded
  isomorphism by its Poincaré series
  (`TauCeti.InternalGrading.poincareSeries_eq_iff_exists_linearEquiv`).
* **Tensor products.** The Poincaré series of a tensor product with its total bigrading is the
  product of the Poincaré series (`TauCeti.InternalGrading.poincareSeries_tensorProduct`), as the
  Poincaré series is the formal character with coefficients in `ℕ`
  (`TauCeti.InternalGrading.mapRingHom_poincareSeries`). The
  factor `W` is `K × K` graded by `TauCeti.stableFactorBaseGrading`, with series
  `TauCeti.Bigraded.W` (`TauCeti.InternalGrading.poincareSeries_stableFactorBaseGrading`), so
  tensoring with `W^{⊗ k}` multiplies the series by `W ^ k`
  (`TauCeti.InternalGrading.poincareSeries_tensorProduct_stableFactorGrading`).
* **Cancellation.** `X ⊗ W^{⊗ k} ≅ Y ⊗ W^{⊗ k}` implies `X ≅ Y`, because `ℕ[ℤ × ℤ]` has no zero
  divisors (`TauCeti.InternalGrading.exists_linearEquiv_of_tensorProduct_stableFactorGrading`).
* **Stable equivalence.** `X` and `Y` are stably equivalent when `X ⊗ W^{⊗ a} ≅ Y ⊗ W^{⊗ b}` for
  some `a` and `b` (`TauCeti.InternalGrading.IsStablyEquiv`). Over a field this holds exactly when
  their Poincaré series are stably equivalent
  (`TauCeti.InternalGrading.isStablyEquiv_iff_poincareSeries`), so it is an equivalence relation,
  and stably equivalent spaces of the same dimension are isomorphic
  (`TauCeti.InternalGrading.IsStablyEquiv.exists_linearEquiv_of_finrank_eq`).

The cancellation needs finite dimension: tensoring with `W` is not injective on bigraded vector
spaces with infinitely many nonzero pieces.

## Main definitions

* `TauCeti.InternalGrading.IsStablyEquiv`: bigraded modules becoming isomorphic after tensoring
  with copies of `W`.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical Surveys
  and Monographs 208, 2015, Sections 4.6 and 8.2 (the factor `W` and the stabilization of blocked
  grid homology).
-/

public section

open scoped TensorProduct TensorPower

namespace TauCeti.InternalGrading

section DivisionRing

variable {K M M' : Type*} [DivisionRing K] [AddCommGroup M] [Module K M] [Module.Finite K M]
  [AddCommGroup M'] [Module K M'] [Module.Finite K M']

/-- A finite homogeneous basis computes the Poincaré series: each basis vector contributes the
monomial of its bidegree. -/
theorem poincareSeries_eq_sum_basis {α : Type*} [Fintype α] (G : InternalGrading K M (ℤ × ℤ))
    (b : Module.Basis α K M) (d : α → ℤ × ℤ) (hb : ∀ a, b a ∈ G.piece (d a)) :
    G.poincareSeries = ∑ a, AddMonoidAlgebra.single (d a) 1 := by
  classical
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
  rw [coeff_poincareSeries, G.finrank_piece_eq_card_basis b d hb]
  simp [Finsupp.single_apply, Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm]

/-- **A finite-dimensional bigraded vector space is determined by its Poincaré series**: two
internal bigradings have the same Poincaré series exactly when a linear equivalence of degree zero
relates them. -/
theorem poincareSeries_eq_iff_exists_linearEquiv {G : InternalGrading K M (ℤ × ℤ)}
    {G' : InternalGrading K M' (ℤ × ℤ)} :
    G.poincareSeries = G'.poincareSeries ↔
      ∃ e : M ≃ₗ[K] M', LinearMap.IsHomogeneous e.toLinearMap G.piece G'.piece 0 := by
  rw [exists_linearEquiv_isHomogeneous_iff_finrank_piece_eq]
  refine ⟨fun h g ↦ ?_, poincareSeries_eq_of_finrank_piece_eq⟩
  rw [← coeff_poincareSeries, h, coeff_poincareSeries]

/-- **The Poincaré series is the formal character** with coefficients in `ℕ`: casting its
coefficients to `ℤ` gives `TauCeti.InternalGrading.formalCharacter`. -/
theorem mapRingHom_poincareSeries (G : InternalGrading K M (ℤ × ℤ)) :
    AddMonoidAlgebra.mapRingHom (ℤ × ℤ) (Nat.castRingHom ℤ) G.poincareSeries =
      G.formalCharacter :=
  AddMonoidAlgebra.ext (Finsupp.ext fun g ↦ by
    rw [AddMonoidAlgebra.coeff_mapRingHom, coeff_poincareSeries, formalCharacter_coeff,
      eq_natCast])

end DivisionRing

section Field

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [Module.Finite K M]
  [AddCommGroup N] [Module K N] [Module.Finite K N]

/-- **The Poincaré series of a tensor product is the product of the Poincaré series**, for the
total bigrading of a tensor product of finite-dimensional bigraded vector spaces. -/
@[simp]
theorem poincareSeries_tensorProduct (G : InternalGrading K M (ℤ × ℤ))
    (H : InternalGrading K N (ℤ × ℤ)) :
    (G.tensorProduct H).poincareSeries = G.poincareSeries * H.poincareSeries := by
  -- Casting the coefficients to `ℤ` is injective and turns Poincaré series into formal characters.
  refine AddMonoidAlgebra.map_injective (Nat.castRingHom ℤ : ℕ →+ ℤ) Nat.cast_injective ?_
  rw [← AddMonoidAlgebra.coe_mapRingHom, map_mul, mapRingHom_poincareSeries,
    mapRingHom_poincareSeries, mapRingHom_poincareSeries, formalCharacter_tensorProduct]

variable (K) in
/-- The Poincaré series of the factor `W = K × K`, with generators in bidegrees `(0, 0)` and
`(-1, -1)`, is `TauCeti.Bigraded.W`. -/
@[simp]
theorem poincareSeries_stableFactorBaseGrading :
    (stableFactorBaseGrading K (ℤ × ℤ)).poincareSeries = Bigraded.W := by
  rw [stableFactorBaseGrading_def, poincareSeries_eq_sum_basis _ (Module.Basis.finTwoProd K) _
    (basis_mem_ofBasis_piece _ _), Fin.sum_univ_two, Bigraded.W_def, AddMonoidAlgebra.one_def]
  simp only [Fin.val_zero, Nat.cast_zero, neg_zero, Fin.val_one, Nat.cast_one]
  rw [Prod.one_eq_mk, Prod.neg_mk]

/-- **Tensoring with `W^{⊗ k}` multiplies the Poincaré series by `W ^ k`.** -/
theorem poincareSeries_tensorProduct_stableFactorGrading (G : InternalGrading K M (ℤ × ℤ))
    (k : ℕ) :
    (G.tensorProduct (stableFactorGrading K (ℤ × ℤ) k)).poincareSeries =
      G.poincareSeries * Bigraded.W ^ k := by
  rw [stableFactorGrading_def]
  induction k with
  | zero =>
    rw [pow_zero, mul_one]
    exact poincareSeries_eq_of_isHomogeneous
      ((stableFactorBaseGrading K (ℤ × ℤ)).isHomogeneous_lTensor_isEmptyEquiv_trans_rid G)
  | succ k ih =>
    -- `M ⊗ W^{⊗ (k + 1)}` is `(M ⊗ W^{⊗ k}) ⊗ W^{⊗ 1}`, and `W^{⊗ 1}` is `W`.
    rw [← poincareSeries_eq_of_isHomogeneous
        ((stableFactorBaseGrading K (ℤ × ℤ)).isHomogeneous_assoc_trans_lTensor_mulEquiv G k 1),
      poincareSeries_tensorProduct, ih, pow_succ, mul_assoc,
      poincareSeries_eq_of_isHomogeneous
        (stableFactorBaseGrading K (ℤ × ℤ)).isHomogeneous_oneEquiv,
      poincareSeries_stableFactorBaseGrading]

variable (K) in
/-- The Poincaré series of `W^{⊗ k}` is `W ^ k`. -/
@[simp]
theorem poincareSeries_stableFactorGrading (k : ℕ) :
    (stableFactorGrading K (ℤ × ℤ) k).poincareSeries = Bigraded.W ^ k := by
  -- Tensor with the scalars `K`, graded in bidegree `(0, 0)`, whose Poincaré series is `1`.
  have h1 : (ofBasis (Module.Basis.singleton Unit K) fun _ ↦ (0 : ℤ × ℤ)).poincareSeries = 1 := by
    rw [poincareSeries_eq_sum_basis _ _ _ (basis_mem_ofBasis_piece _ _), Fintype.sum_unique,
      AddMonoidAlgebra.one_def]
  have h := poincareSeries_tensorProduct_stableFactorGrading
    (ofBasis (Module.Basis.singleton Unit K) fun _ ↦ (0 : ℤ × ℤ)) k
  rwa [poincareSeries_tensorProduct, h1, one_mul, one_mul] at h

/-- Bigraded vector spaces become isomorphic after tensoring with `W^{⊗ a}` and `W^{⊗ b}`
respectively exactly when their Poincaré series times `W ^ a` and `W ^ b` agree. -/
theorem exists_linearEquiv_tensorProduct_stableFactorGrading_iff
    {G : InternalGrading K M (ℤ × ℤ)} {H : InternalGrading K N (ℤ × ℤ)} {a b : ℕ} :
    (∃ e : M ⊗[K] ⨂[K]^a (K × K) ≃ₗ[K] N ⊗[K] ⨂[K]^b (K × K),
      LinearMap.IsHomogeneous e.toLinearMap
        (G.tensorProduct (stableFactorGrading K (ℤ × ℤ) a)).piece
        (H.tensorProduct (stableFactorGrading K (ℤ × ℤ) b)).piece 0) ↔
      G.poincareSeries * Bigraded.W ^ a = H.poincareSeries * Bigraded.W ^ b := by
  rw [← poincareSeries_eq_iff_exists_linearEquiv,
    poincareSeries_tensorProduct_stableFactorGrading,
    poincareSeries_tensorProduct_stableFactorGrading]

/-- **Cancellation of `W`**: finite-dimensional bigraded vector spaces that become isomorphic after
tensoring both with `W^{⊗ k}` are isomorphic. -/
theorem exists_linearEquiv_of_tensorProduct_stableFactorGrading
    {G : InternalGrading K M (ℤ × ℤ)} {H : InternalGrading K N (ℤ × ℤ)} {k : ℕ}
    (h : ∃ e : M ⊗[K] ⨂[K]^k (K × K) ≃ₗ[K] N ⊗[K] ⨂[K]^k (K × K),
      LinearMap.IsHomogeneous e.toLinearMap
        (G.tensorProduct (stableFactorGrading K (ℤ × ℤ) k)).piece
        (H.tensorProduct (stableFactorGrading K (ℤ × ℤ) k)).piece 0) :
    ∃ e : M ≃ₗ[K] N, LinearMap.IsHomogeneous e.toLinearMap G.piece H.piece 0 :=
  poincareSeries_eq_iff_exists_linearEquiv.1 <|
    mul_left_injective₀ (pow_ne_zero k Bigraded.W_ne_zero)
      (exists_linearEquiv_tensorProduct_stableFactorGrading_iff.1 h)

end Field

section StablyEquiv

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- Two bigraded modules are **stably equivalent** when they become isomorphic, by a linear
equivalence of degree zero, after tensoring them with `a` and with `b` copies of the factor
`W = R × R`, whose generators have bidegrees `(0, 0)` and `(-1, -1)`. -/
def IsStablyEquiv (G : InternalGrading R M (ℤ × ℤ)) (H : InternalGrading R N (ℤ × ℤ)) : Prop :=
  ∃ a b : ℕ, ∃ e : M ⊗[R] ⨂[R]^a (R × R) ≃ₗ[R] N ⊗[R] ⨂[R]^b (R × R),
    LinearMap.IsHomogeneous e.toLinearMap (G.tensorProduct (stableFactorGrading R (ℤ × ℤ) a)).piece
      (H.tensorProduct (stableFactorGrading R (ℤ × ℤ) b)).piece 0

/-- Unfolding stable equivalence of bigraded modules. -/
theorem isStablyEquiv_def {G : InternalGrading R M (ℤ × ℤ)} {H : InternalGrading R N (ℤ × ℤ)} :
    G.IsStablyEquiv H ↔ ∃ a b : ℕ, ∃ e : M ⊗[R] ⨂[R]^a (R × R) ≃ₗ[R] N ⊗[R] ⨂[R]^b (R × R),
      LinearMap.IsHomogeneous e.toLinearMap
        (G.tensorProduct (stableFactorGrading R (ℤ × ℤ) a)).piece
        (H.tensorProduct (stableFactorGrading R (ℤ × ℤ) b)).piece 0 :=
  Iff.rfl

/-- Stable equivalence is reflexive. -/
@[refl]
theorem IsStablyEquiv.refl (G : InternalGrading R M (ℤ × ℤ)) : G.IsStablyEquiv G :=
  ⟨0, 0, LinearEquiv.refl R _, LinearMap.isHomogeneous_id _⟩

/-- Stable equivalence is symmetric. -/
@[symm]
theorem IsStablyEquiv.symm {G : InternalGrading R M (ℤ × ℤ)} {H : InternalGrading R N (ℤ × ℤ)}
    (h : G.IsStablyEquiv H) : H.IsStablyEquiv G :=
  let ⟨a, b, e, he⟩ := h
  ⟨b, a, e.symm, he.linearEquiv_symm⟩

end StablyEquiv

section FieldStablyEquiv

variable {K M N P : Type*} [Field K] [AddCommGroup M] [Module K M] [Module.Finite K M]
  [AddCommGroup N] [Module K N] [Module.Finite K N] [AddCommGroup P] [Module K P]
  [Module.Finite K P] {G : InternalGrading K M (ℤ × ℤ)} {H : InternalGrading K N (ℤ × ℤ)}
  {I : InternalGrading K P (ℤ × ℤ)}

/-- **Stable equivalence is detected by Poincaré series**: finite-dimensional bigraded vector
spaces are stably equivalent exactly when their Poincaré series are. -/
theorem isStablyEquiv_iff_poincareSeries :
    G.IsStablyEquiv H ↔ Bigraded.IsStablyEquiv G.poincareSeries H.poincareSeries := by
  simp only [isStablyEquiv_def, exists_linearEquiv_tensorProduct_stableFactorGrading_iff,
    Bigraded.isStablyEquiv_iff]

/-- Stable equivalence of finite-dimensional bigraded vector spaces is transitive. -/
@[trans]
theorem IsStablyEquiv.trans (h : G.IsStablyEquiv H) (h' : H.IsStablyEquiv I) :
    G.IsStablyEquiv I :=
  isStablyEquiv_iff_poincareSeries.2 <|
    (isStablyEquiv_iff_poincareSeries.1 h).trans (isStablyEquiv_iff_poincareSeries.1 h')

/-- A finite-dimensional bigraded vector space is stably equivalent to its tensor product with
`W^{⊗ k}`. -/
theorem isStablyEquiv_tensorProduct_stableFactorGrading (G : InternalGrading K M (ℤ × ℤ))
    (k : ℕ) : (G.tensorProduct (stableFactorGrading K (ℤ × ℤ) k)).IsStablyEquiv G := by
  rw [isStablyEquiv_iff_poincareSeries, poincareSeries_tensorProduct_stableFactorGrading]
  exact Bigraded.isStablyEquiv_mul_W_pow _ k

/-- **Stably equivalent bigraded vector spaces of the same dimension are isomorphic**: comparing
dimensions shows that the two sides carry the same number of factors `W`, which then cancel. -/
theorem IsStablyEquiv.exists_linearEquiv_of_finrank_eq (h : G.IsStablyEquiv H)
    (hMN : Module.finrank K M = Module.finrank K N) :
    ∃ e : M ≃ₗ[K] N, LinearMap.IsHomogeneous e.toLinearMap G.piece H.piece 0 := by
  obtain ⟨a, b, h⟩ := Bigraded.isStablyEquiv_iff.1 (isStablyEquiv_iff_poincareSeries.1 h)
  refine poincareSeries_eq_iff_exists_linearEquiv.1 ?_
  rcases (Module.finrank K N).eq_zero_or_pos with hN | hN
  · -- Both spaces are zero, and so are their series.
    rw [(Bigraded.totalDim_eq_zero_iff G.poincareSeries).1
        (by rw [totalDim_poincareSeries, hMN, hN]),
      (Bigraded.totalDim_eq_zero_iff H.poincareSeries).1 (by rw [totalDim_poincareSeries, hN])]
  · have hdim := congrArg Bigraded.totalDim h
    rw [Bigraded.totalDim_mul_W_pow, Bigraded.totalDim_mul_W_pow, totalDim_poincareSeries,
      totalDim_poincareSeries, hMN] at hdim
    obtain rfl : a = b := Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_right hN hdim)
    exact mul_left_injective₀ (pow_ne_zero a Bigraded.W_ne_zero) h

end FieldStablyEquiv

end TauCeti.InternalGrading
