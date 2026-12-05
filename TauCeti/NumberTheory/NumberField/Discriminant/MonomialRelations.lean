/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.BoundedEvaluation
public import TauCeti.NumberTheory.NumberField.Discriminant.RelationLattice
public import TauCeti.Algebra.Module.ZLattice.RationalSubspace

import TauCeti.NumberTheory.NumberField.House

/-!
# Polynomial relations of bounded degree satisfied by a tuple of a number field

Let `K` be a number field of degree `n` and `κ : σ → K` a tuple, with `σ` finite of cardinality
`r`. The polynomials of total degree at most `d` have the `M = (d + r choose r)` monomials `X ^ s`,
`|s| ≤ d`, as a basis, and a polynomial vanishes at `κ` exactly when its coefficient vector `c`
satisfies `∑_s c_s κ ^ s = 0`. The rational coefficient vectors with this property form the
subspace `TauCeti.NumberField.monomialRelations κ d` of `ℚ ^ M`, and its integral points are the
coefficient vectors of the integer polynomials of total degree at most `d` vanishing at `κ`
(`TauCeti.NumberField.mem_intPoints_monomialRelations_iff`). These integral points form the
lattice `L = (monomialRelations κ d).intLattice` in the real span, with the Euclidean metric of the
coefficients. It is saturated in `ℤ ^ M` (`Submodule.mem_intPoints_of_smul_mem`).

The relations and the values at `κ` of the rational polynomials of total degree at most `d` have
dimensions adding up to `M` (`TauCeti.NumberField.finrank_monomialRelations_add_finrank_map`). So
if every element of `K` is such a value, the relations have dimension `M - n`
(`TauCeti.NumberField.finrank_monomialRelations`) and `L` has rank `M - n`.

The complex span of the integer relations, viewed as complex polynomials, is the whole kernel of the
value map at the `n` conjugate points `(τ (κ j))_j`, `τ : K →+* ℂ`
(`TauCeti.NumberField.span_intPoints_monomialRelations_eq_ker`): a complex polynomial of total
degree at most `d` vanishing at every conjugate of `κ` is a complex combination of integer
polynomials vanishing at `κ`.

If all houses of `κ` are at most `C ≥ 1`, every monomial value `κ ^ s` with `|s| ≤ d` has house at
most `C ^ d` (`NumberField.house_finsuppProd_pow_le`). If moreover `κ` is integral and every element
of `K` is the value at `κ` of a rational polynomial of total degree at most `d`, the covolume
estimate for relations among algebraic integers specializes to

  `covol L ≤ √((M (C ^ d) ^ 2) ^ n) / √|disc K|`

(`TauCeti.NumberField.covolume_intLattice_monomialRelations_le`). Couveignes combines this bound
with Minkowski's second theorem in the real span of `L` to find short integer equations for `K`.

For example, for `κ = √5` in `ℚ(√5)` and `d = 2`, the relations are spanned by the coefficient
vector `(-5, 0, 1)` of `X ^ 2 - 5`, so `L` has covolume `√26`, while the bound above, with `C = √5`,
`M = 3` and `disc K = 5`, is `√((3 · 25) ^ 2) / √5 = 75 / √5`.

## Main definitions

* `TauCeti.NumberField.monomialRelations κ d`: the rational coefficient vectors of the
  polynomials of total degree at most `d` vanishing at `κ`.

## Main results

* `TauCeti.NumberField.mem_intPoints_monomialRelations_iff`: the integral points of
  `monomialRelations κ d` are the coefficient vectors of the integer polynomials of total degree
  at most `d` vanishing at `κ`.
* `TauCeti.NumberField.finrank_monomialRelations_add_finrank_map`,
  `TauCeti.NumberField.finrank_monomialRelations`: the relations have dimension `M` minus the
  dimension of the values at `κ`, which is `M - [K : ℚ]` when rational evaluation of polynomials of
  total degree at most `d` at `κ` is onto `K`.
* `TauCeti.NumberField.span_intPoints_monomialRelations_eq_ker`: the integer relations span the
  kernel of the complex value map at the conjugate points of `κ`.
* `TauCeti.NumberField.covolume_intLattice_monomialRelations_le`: the covolume bound for the
  lattice of integer relations of an integral tuple.

## References

* J.-M. Couveignes, *Enumerating number fields*, Ann. of Math. 192 (2020), 487–497, §3,
  pp. 493–494.
-/

public section

open Module MvPolynomial NumberField Submodule

namespace TauCeti.NumberField

variable {K : Type*} [Field K]

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

section Relations

variable [CharZero K] (κ : σ → K) (d : ℕ)

/-- The rational polynomial relations of total degree at most `d` satisfied by a tuple `κ`, in
coefficient coordinates: the vectors `c` indexed by the exponents `s` with `|s| ≤ d` such that
`∑_s c_s κ ^ s = 0`. Its integral points are the coefficient vectors of the integer polynomials of
total degree at most `d` vanishing at `κ`
(`TauCeti.NumberField.mem_intPoints_monomialRelations_iff`), and
`(monomialRelations κ d).intLattice` is the lattice of these relations in the real span. -/
noncomputable def monomialRelations : Submodule ℚ ({s : σ →₀ ℕ // s.degree ≤ d} → ℚ) :=
  LinearMap.ker (Fintype.linearCombination ℚ fun s ↦ (s : σ →₀ ℕ).prod fun j e ↦ κ j ^ e)

/-- The relations are the kernel of the rational combinations of the monomial values `κ ^ s`. -/
theorem monomialRelations_eq_ker :
    monomialRelations κ d = LinearMap.ker (Fintype.linearCombination ℚ
      fun s : {s : σ →₀ ℕ // s.degree ≤ d} ↦ (s : σ →₀ ℕ).prod fun j e ↦ κ j ^ e) :=
  (rfl)

/-- A rational coefficient vector `c` is a relation when `∑_s c_s κ ^ s = 0`. -/
@[simp]
theorem mem_monomialRelations_iff {c : {s : σ →₀ ℕ // s.degree ≤ d} → ℚ} :
    c ∈ monomialRelations κ d ↔ ∑ s, c s • (s : σ →₀ ℕ).prod (fun j e ↦ κ j ^ e) = 0 := by
  rw [monomialRelations_eq_ker, LinearMap.mem_ker, Fintype.linearCombination_apply]

/-- **Integer relations are polynomials vanishing at `κ`.** The coefficient vector of an integer
polynomial of total degree at most `d` is an integral point of `monomialRelations κ d` if and only
if the polynomial vanishes at `κ`. -/
theorem mem_intPoints_monomialRelations_iff (f : restrictTotalDegree σ ℤ d) :
    (fun s : {s : σ →₀ ℕ // s.degree ≤ d} ↦ (f : MvPolynomial σ ℤ).coeff s) ∈
        (monomialRelations κ d).intPoints ↔
      aeval κ (f : MvPolynomial σ ℤ) = 0 := by
  simp_rw [mem_intPoints, mem_monomialRelations_iff,
    aeval_eq_sum_coeff_smul_prod_of_mem_restrictTotalDegree κ f.property, Int.cast_smul_eq_zsmul]

/-- **The dimension of the relations.** The relations of total degree at most `d` among the
`M = (d + |σ| choose |σ|)` monomial values `κ ^ s` and the values at `κ` of the rational
polynomials of total degree at most `d` have dimensions adding up to `M`. -/
theorem finrank_monomialRelations_add_finrank_map :
    finrank ℚ (monomialRelations κ d) +
        finrank ℚ ((restrictTotalDegree σ ℚ d).map (aeval κ).toLinearMap) =
      (d + Fintype.card σ).choose (Fintype.card σ) := by
  rw [monomialRelations_eq_ker, map_aeval_restrictTotalDegree_eq_span,
    ← Fintype.range_linearCombination, add_comm, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
    Finsupp.card_degree_le_eq_choose]

variable {κ d} in
/-- If every element of `K` is the value at `κ` of a rational polynomial of total degree at most
`d`, the relations of total degree at most `d` among the `M = (d + |σ| choose |σ|)` monomial values
`κ ^ s` form a subspace of dimension `M - [K : ℚ]`. -/
theorem finrank_monomialRelations
    (h : (restrictTotalDegree σ ℚ d).map (aeval κ).toLinearMap = ⊤) :
    finrank ℚ (monomialRelations κ d) =
      (d + Fintype.card σ).choose (Fintype.card σ) - finrank ℚ K := by
  have hrank := finrank_monomialRelations_add_finrank_map κ d
  rw [h, finrank_top] at hrank
  omega

end Relations

section NumberField

variable [NumberField K]

variable (κ : σ → K) (d : ℕ) in
/-- **The complex span of the integer relations.** The integer polynomials of total degree at most
`d` vanishing at `κ`, viewed as complex polynomials, span the kernel of the value map at the
conjugate points `(τ (κ j))_j`, `τ : K →+* ℂ`: the complex polynomials of total degree at most `d`
vanishing at every conjugate of `κ`. -/
theorem span_intPoints_monomialRelations_eq_ker :
    span ℂ ((fun z : {s : σ →₀ ℕ // s.degree ≤ d} → ℤ ↦
        (basisRestrictTotalDegree σ ℂ d).equivFun.symm fun s ↦ (z s : ℂ)) ''
          (monomialRelations κ d).intPoints) =
      LinearMap.ker (firstJetValueMap (fun (τ : K →+* ℂ) j ↦ τ (κ j)) d) := by
  set e := (basisRestrictTotalDegree σ ℂ d).equivFun
  set φ : ({s : σ →₀ ℕ // s.degree ≤ d} → ℤ) → restrictTotalDegree σ ℂ d :=
    fun z ↦ e.symm fun s ↦ (z s : ℂ)
  -- An integer relation vanishes at every conjugate of `κ`.
  have hle : span ℂ (φ '' (monomialRelations κ d).intPoints) ≤
      LinearMap.ker (firstJetValueMap (fun (τ : K →+* ℂ) j ↦ τ (κ j)) d) := by
    refine span_le.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, mem_intPoints, mem_monomialRelations_iff] at hz
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    funext τ
    -- The coefficients of `φ z` are the entries of `z`.
    have hcoeff (s : {s : σ →₀ ℕ // s.degree ≤ d}) : (φ z : MvPolynomial σ ℂ).coeff s = z s := by
      rw [← basisRestrictTotalDegree_repr_apply, ← Module.Basis.equivFun_apply, e.apply_symm_apply]
    rw [firstJetValueMap_apply, Pi.zero_apply, ← aeval_eq_eval,
      aeval_eq_sum_coeff_smul_prod_of_mem_restrictTotalDegree _ (φ z).property]
    simpa [hcoeff, map_sum, map_finsuppProd, Rat.smul_def] using congrArg τ hz
  -- The value map at the conjugate points has the rank of rational evaluation at `κ`, so its
  -- kernel has the dimension of the rational relations, which is the number of members of a basis
  -- of the integer relations.
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (firstJetValueMap (fun (τ : K →+* ℂ) j ↦ τ (κ j)) d)
  rw [range_firstJetValueMap_conjugate, finrank_span_canonicalEmbedding_image,
    finrank_restrictTotalDegree, ← finrank_monomialRelations_add_finrank_map κ d] at hrank
  -- A basis of the integer relations stays independent over `ℂ`.
  set b := Module.finBasis ℤ (monomialRelations κ d).intPoints
  have hli : LinearIndependent ℂ fun i ↦ φ (b i) :=
    ((monomialRelations κ d).linearIndependent_intCast_basis_intPoints b ℂ).map'
      e.symm.toLinearMap e.symm.ker
  have hmono : span ℂ (Set.range fun i ↦ φ (b i)) ≤
      span ℂ (φ '' (monomialRelations κ d).intPoints) :=
    span_mono (Set.range_subset_iff.2 fun i ↦ ⟨b i, (b i).property, rfl⟩)
  refine eq_of_le_of_finrank_le hle ?_
  calc finrank ℂ (LinearMap.ker (firstJetValueMap (fun (τ : K →+* ℂ) j ↦ τ (κ j)) d))
      = finrank ℤ (monomialRelations κ d).intPoints := by
        rw [finrank_intPoints]
        omega
    _ = finrank ℂ (span ℂ (Set.range fun i ↦ φ (b i))) := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
    _ ≤ finrank ℂ (span ℂ (φ '' (monomialRelations κ d).intPoints)) := Submodule.finrank_mono hmono

/-- **The covolume of the lattice of polynomial relations.** Let `κ` be a tuple of algebraic
integers of house at most `C ≥ 1` such that every element of `K` is the value at `κ` of a rational
polynomial of total degree at most `d`. The lattice of integer polynomial relations of total degree
at most `d` satisfied by `κ`, in coefficient coordinates, has covolume at most
`√((M (C ^ d) ^ 2) ^ [K : ℚ]) / √|disc K|`, where `M = (d + |σ| choose |σ|)` is the number of
monomials of total degree at most `d`. -/
theorem covolume_intLattice_monomialRelations_le {κ : σ → 𝓞 K} {d : ℕ} {C : ℝ} (hC : 1 ≤ C)
    (hκ : ∀ j, house (κ j : K) ≤ C)
    (h : (restrictTotalDegree σ ℚ d).map (aeval fun j ↦ (κ j : K)).toLinearMap = ⊤) :
    ZLattice.covolume (monomialRelations (fun j ↦ (κ j : K)) d).intLattice ≤
      √(((d + Fintype.card σ).choose (Fintype.card σ) * (C ^ d) ^ 2) ^ finrank ℚ K) /
        √|(discr K : ℝ)| := by
  set y : {s : σ →₀ ℕ // s.degree ≤ d} → 𝓞 K := fun s ↦ (s : σ →₀ ℕ).prod fun j e ↦ κ j ^ e
  have hy : (fun s ↦ (y s : K)) =
      fun s : {s : σ →₀ ℕ // s.degree ≤ d} ↦ (s : σ →₀ ℕ).prod fun j e ↦ (κ j : K) ^ e := by
    funext s
    simp [y]
  have hspan : span ℚ (Set.range fun s ↦ (y s : K)) = ⊤ := by
    rw [hy, ← map_aeval_restrictTotalDegree_eq_span, h]
  have hcov := covolume_intLattice_ker_linearCombination_le_of_norm_le hspan (H := C ^ d)
    fun φ s ↦ by
      rw [congrFun hy s]
      exact (norm_embedding_le_house _ φ.toRingHom).trans
        (house_finsuppProd_pow_le hC hκ s.property)
  rw [monomialRelations_eq_ker]
  rwa [hy, ← Nat.card_eq_fintype_card, Finsupp.card_degree_le_eq_choose] at hcov

end NumberField

end TauCeti.NumberField
