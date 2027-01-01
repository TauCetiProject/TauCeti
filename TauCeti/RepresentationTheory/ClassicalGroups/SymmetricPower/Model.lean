/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.OddColumns
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Constituents
import TauCeti.Order.Hom.PowersetCard
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.ExteriorPower
import TauCeti.RepresentationTheory.Intertwining.DirectSum
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Littlewood

/-!
# The model `S(V ⊕ Λ²V)` of the polynomial representations of `GL n ℂ`

Let `V = ℂⁿ` be the standard representation of `GL n ℂ` and `U = V ⊕ Λ²V`. This file decomposes the
symmetric powers of `U`: the Schur module of shape `μ`, with at most `n` rows, occurs in `Sym^d U`
exactly once if `2d = |μ| + c(μ)`, where `c(μ)` is the number of columns of `μ` of odd length, and
does not occur otherwise. Since `|μ| + c(μ)` is even, every irreducible polynomial representation
of `GL n ℂ` occurs exactly once in `⨁_d Sym^d U`, and no other irreducible rational representation
occurs in it: the symmetric algebra of `U` is a *model* of the polynomial representations.

On the diagonal torus the character of `Sym^d U` is the complete homogeneous symmetric polynomial
`h_d` at the weights `xᵢ` and `xᵢ xⱼ`, `i < j`, of `U`. By Littlewood's identity for the diagrams
with even columns and the Pieri rule it is the sum of the Schur polynomials `s_μ(x₁, …, xₙ)` with
`|μ| + c(μ) = 2d` (`TauCeti.aeval_sumElim_hsymm_eq_sum_schurPoly_oddColumnCount`), and the
multiplicities are the coefficients of the Schur polynomials.

## Main definitions

* `TauCeti.modelRep`: the representation `V ⊕ Λ²V` of `GL n k`.

## Main results

* `TauCeti.char_symmetricPower_modelRep_diagonal`: the character of `Sym^d (V ⊕ Λ²V)` on the
  diagonal torus.
* `TauCeti.finrank_intertwiningMap_schurFunctor_symmetricPower_modelRep`: the multiplicities of the
  Schur modules in `Sym^d (V ⊕ Λ²V)`.
* `TauCeti.finrank_intertwiningMap_rationalWeylFDRep_symmetricPower_modelRep_eq_zero`: a rational
  Weyl module whose highest weight has a negative coordinate does not occur in `Sym^d (V ⊕ Λ²V)`.
* `TauCeti.intertwiningMap_rationalWeylFDRep_directSum_symmetricPower_modelRep_eq_zero`: such a
  rational Weyl module has no nonzero intertwining map to `⨁_d Sym^d (V ⊕ Λ²V)`.
* `TauCeti.finrank_intertwiningMap_schurFunctor_directSum_symmetricPower_modelRep` and
  `TauCeti.finrank_intertwiningMap_rationalWeylFDRep_directSum_symmetricPower_modelRep`: **the model
  property**, in terms of Young diagrams and of dominant weights.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press (1999),
  Chapter 7, Appendix 2, p. 448, where the result is stated without proof.
* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5, Examples 5 and 7, for the symmetric-function identities.
-/

public section

open Finset Matrix MvPolynomial Representation
open scoped TensorProduct

universe u

namespace TauCeti

/-! ### The representation `V ⊕ Λ²V` and the character of its symmetric powers -/

section CommRing

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The representation `V ⊕ Λ²V` of `GL n k`, where `V = kⁿ` is the standard representation. -/
noncomputable abbrev modelRep :
    Representation k (GL (Fin n) k) ((Fin n → k) × ⋀[k]^2 (Fin n → k)) :=
  (stdRep k n).prod (extPowerRep k n 2)

/-- **The torus character of `Sym^d (V ⊕ Λ²V)`** is the complete homogeneous symmetric polynomial
`h_d` at the diagonal entries `tᵢ` and their products `tᵢ tⱼ`, `i < j`. -/
@[simp]
theorem char_symmetricPower_modelRep_diagonal (d : ℕ) (t : Fin n → kˣ) :
    Representation.character (V := Sym[k]^d ((Fin n → k) × ⋀[k]^2 (Fin n → k)))
        ((modelRep k n).symmetricPower d) (GeneralLinearGroup.diagonal t) =
      eval (Sum.elim (fun i ↦ (t i : k))
        fun p : {p : Fin n × Fin n // p.1 < p.2} ↦ (t p.val.1 : k) * t p.val.2)
        (hsymm _ k d) := by
  -- The basis vectors `eᵢ` of `V` and `eᵢ ∧ eⱼ`, `i < j`, of `Λ²V` are eigenvectors.
  let b := ((Pi.basisFun k (Fin n)).prod ((Pi.basisFun k (Fin n)).exteriorPower 2)).reindex
    ((Equiv.refl _).sumCongr Set.powersetCard.ofLtPair.symm)
  rw [Representation.character, symmetricPower_apply, eval_hsymm]
  refine b.trace_map_symmetricPower_of_apply _ _ d fun i ↦ ?_
  rcases i with i | p
  · have h := stdRep_diagGL_apply_basisFun t i
    simp only [b, Module.Basis.reindex_apply, Module.Basis.prod_apply]
    rw [Pi.basisFun_apply] at h
    simp [-stdRep_apply, h]
  · have h := extPowerRep_diagGL_apply_basis t (Set.powersetCard.ofLtPair p)
    rw [Set.powersetCard.val_ofLtPair, prod_pair p.property.ne] at h
    simp only [b, Module.Basis.reindex_apply, Module.Basis.prod_apply]
    simpa [-exteriorPower_apply] using h

end CommRing

/-! ### Multiplicities -/

variable (n d : ℕ)

/-- `Sym^d (V ⊕ Λ²V)` is a polynomial representation. -/
theorem isPolynomialRep_symmetricPower_modelRep :
    IsPolynomialRep ((modelRep ℂ n).symmetricPower d) :=
  ((isPolynomialRep_stdRep n).prod (isPolynomialRep_extPowerRep n 2)).symmetricPower d

variable {n}

/-- **The multiplicities in `Sym^d (V ⊕ Λ²V)`**: the Schur module of shape `μ`, for `μ` with at most
`n` rows, occurs in `Sym^d (V ⊕ Λ²V)` exactly once if `2d = |μ| + c(μ)`, where `c(μ)` is the number
of columns of `μ` of odd length, and does not occur otherwise. -/
theorem finrank_intertwiningMap_schurFunctor_symmetricPower_modelRep {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) :
    Module.finrank ℂ (IntertwiningMap (schurFunctor n μ).ρ ((modelRep ℂ n).symmetricPower d)) =
      if 2 * d = μ.card + μ.oddColumnCount then 1 else 0 := by
  classical
  -- The finite set of the diagrams `ν` with `|ν| + c(ν) = 2d`.
  let T : Finset YoungDiagram := (antidiagonal (2 * d)).biUnion fun p ↦
    ({ν : p.2.Partition | (YoungDiagram.ofPartition ν).oddColumnCount = p.1} : Finset _).image
      YoungDiagram.ofPartition
  have hT (ν : YoungDiagram) : ν ∈ T ↔ 2 * d = ν.card + ν.oddColumnCount := by
    simp only [T, mem_biUnion, mem_image, mem_filter_univ, mem_antidiagonal]
    constructor
    · rintro ⟨p, hp, ν, hν, rfl⟩
      rw [YoungDiagram.card_ofPartition]
      omega
    · exact fun h ↦ ⟨(ν.oddColumnCount, ν.card), by dsimp only; omega, ν.toPartition rfl, by simp⟩
  have key := IsRationalRep.finrank_intertwiningMap_schurFunctor
    (W := Sym[ℂ]^d ((Fin n → ℂ) × ⋀[ℂ]^2 (Fin n → ℂ)))
      (isPolynomialRep_symmetricPower_modelRep n d).isRationalRep
      (Finsupp.indicator {ν ∈ T | ν.colLen 0 ≤ n} fun _ _ ↦ 1)
      (fun ν hν ↦ (mem_filter.mp (Finsupp.support_indicator_subset _ _ hν)).2) (fun t ↦ ?_) μ
  · simpa [Finsupp.indicator_apply, hT, hμ] using key
  · have hpoly {m : ℕ} (ν : m.Partition) :
        schurPoly (Fin n) ℂ ν = diagramSchurPoly n ℂ (YoungDiagram.ofPartition ν) := by
      simpa using schurPoly_fin_toPartition (R := ℂ) n (YoungDiagram.card_ofPartition ν)
    have hsum := YoungDiagram.sum_antidiagonal_sum_filter_ofPartition_mem (n := 2 * d) (T := T)
      (fun ν hν ↦ by have := (hT ν).mp hν; omega)
      fun ν ↦ eval (fun i ↦ (t i : ℂ)) (diagramSchurPoly n ℂ ν)
    rw [char_symmetricPower_modelRep_diagonal, Finsupp.sum_indicator_index _ (by simp),
      sum_filter_of_ne fun ν _ hν ↦ not_lt.mp fun h ↦ hν (by
        rw [diagramSchurPoly_eq_zero_of_lt_colLen h, map_zero, mul_zero])]
    simp only [Nat.cast_one, one_mul, ← hsum, ← hpoly]
    have h := aeval_sumElim_hsymm_eq_sum_schurPoly_oddColumnCount (R := ℂ) (fun i ↦ (t i : ℂ)) d
    simp only [aeval_eq_eval] at h
    refine h.trans (sum_congr rfl fun p hp ↦ sum_congr (filter_congr fun ν _ ↦ ?_) fun _ _ ↦ rfl)
    rw [hT, YoungDiagram.card_ofPartition]
    have := mem_antidiagonal.mp hp
    omega

/-- **No irreducible rational representation with a negative coordinate in its highest weight occurs
in `Sym^d (V ⊕ Λ²V)`.** -/
theorem finrank_intertwiningMap_rationalWeylFDRep_symmetricPower_modelRep_eq_zero
    {l : DominantWeight n} (hl : ¬ l.IsPolynomial) :
    Module.finrank ℂ
      (IntertwiningMap (rationalWeylFDRep ℂ n l).ρ ((modelRep ℂ n).symmetricPower d)) = 0 :=
  IsPolynomialRep.finrank_intertwiningMap_rationalWeylFDRep_eq_zero
    (W := Sym[ℂ]^d ((Fin n → ℂ) × ⋀[ℂ]^2 (Fin n → ℂ)))
    (isPolynomialRep_symmetricPower_modelRep n d) hl

/-! ### The model property -/

/-- A finite-dimensional representation which has multiplicity zero in a polynomial representation
admits no nonzero intertwining map to it. -/
private theorem intertwiningMap_eq_zero_of_finrank_eq_zero {W W' : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] [AddCommGroup W'] [Module ℂ W']
    {ρ : Representation ℂ (GL (Fin n) ℂ) W} {σ : Representation ℂ (GL (Fin n) ℂ) W'}
    (hσ : IsPolynomialRep σ) (h : Module.finrank ℂ (IntertwiningMap ρ σ) = 0)
    (f : IntertwiningMap ρ σ) : f = 0 := by
  have := hσ.finite
  exact finrank_zero_iff_forall_zero.mp h f

/-- **The model property, for Schur modules**: the Schur module of shape `μ`, for `μ` with at most
`n` rows, occurs exactly once in `⨁_d Sym^d (V ⊕ Λ²V)`. -/
theorem finrank_intertwiningMap_schurFunctor_directSum_symmetricPower_modelRep {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) :
    Module.finrank ℂ (IntertwiningMap (schurFunctor n μ).ρ
      (directSum fun d : ℕ ↦ (modelRep ℂ n).symmetricPower d)) = 1 := by
  -- It occurs only in the degree `(|μ| + c(μ)) / 2`.
  obtain ⟨d₀, hd₀⟩ := μ.even_card_add_oddColumnCount
  rw [IntertwiningMap.finrank_directSum_eq_of_forall_ne d₀ fun d hd ↦ ?_,
    finrank_intertwiningMap_schurFunctor_symmetricPower_modelRep d₀ hμ, ite_eq_left (by omega)]
  refine intertwiningMap_eq_zero_of_finrank_eq_zero
    (W' := Sym[ℂ]^d ((Fin n → ℂ) × ⋀[ℂ]^2 (Fin n → ℂ)))
    (isPolynomialRep_symmetricPower_modelRep n d) ?_
  rw [finrank_intertwiningMap_schurFunctor_symmetricPower_modelRep d hμ, ite_eq_right (by omega)]

/-- **No irreducible rational representation with a negative coordinate in its highest weight occurs
in `⨁_d Sym^d (V ⊕ Λ²V)`**: every intertwining map from it to this direct sum is zero. -/
theorem intertwiningMap_rationalWeylFDRep_directSum_symmetricPower_modelRep_eq_zero
    {l : DominantWeight n} (hl : ¬ l.IsPolynomial)
    (f : IntertwiningMap (rationalWeylFDRep ℂ n l).ρ
      (directSum fun d : ℕ ↦ (modelRep ℂ n).symmetricPower d)) : f = 0 := by
  have h (d : ℕ) (g : IntertwiningMap (rationalWeylFDRep ℂ n l).ρ
      ((modelRep ℂ n).symmetricPower d)) : g = 0 :=
    intertwiningMap_eq_zero_of_finrank_eq_zero
      (W' := Sym[ℂ]^d ((Fin n → ℂ) × ⋀[ℂ]^2 (Fin n → ℂ)))
      (isPolynomialRep_symmetricPower_modelRep n d)
      (finrank_intertwiningMap_rationalWeylFDRep_symmetricPower_modelRep_eq_zero d hl) g
  exact (IntertwiningMap.directSumComponentLinearEquiv 0 fun d _ ↦ h d).map_eq_zero_iff.mp (h 0 _)

/-- **The model property**: every irreducible polynomial representation of `GL n ℂ` occurs exactly
once in `⨁_d Sym^d (V ⊕ Λ²V)`, and no other irreducible rational representation occurs in it. -/
theorem finrank_intertwiningMap_rationalWeylFDRep_directSum_symmetricPower_modelRep
    (l : DominantWeight n) [Decidable l.IsPolynomial] :
    Module.finrank ℂ (IntertwiningMap (rationalWeylFDRep ℂ n l).ρ
      (directSum fun d : ℕ ↦ (modelRep ℂ n).symmetricPower d)) =
        if l.IsPolynomial then 1 else 0 := by
  split_ifs with hl
  · obtain ⟨i⟩ := nonempty_schurFunctor_iso_rationalWeylFDRep n l.colLen_zero_shape_le
    rw [weightOfShape_shape hl] at i
    rw [← finrank_intertwiningMap_schurFunctor_directSum_symmetricPower_modelRep
      l.colLen_zero_shape_le]
    exact ((Equiv.intertwiningMapCongr (FDRep.isoToEquiv i) (.refl _)).finrank_eq).symm
  · have := subsingleton_of_forall_eq 0
      (intertwiningMap_rationalWeylFDRep_directSum_symmetricPower_modelRep_eq_zero hl)
    exact Module.finrank_zero_of_subsingleton

end TauCeti
