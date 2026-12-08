/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Compound
public import TauCeti.NumberTheory.Height.Adelic.Basic
public import TauCeti.NumberTheory.Height.Arakelov.Subspace.Basic
import TauCeti.NumberTheory.Height.Arakelov.Subspace.Extension

/-!
# Adelic heights of subspaces

Let `K` be a number field, `A` a square matrix with entries in the adele ring `𝔸_K` and `L / K` a
finite extension. The **adelic height** of a subspace `U ⊆ L^ι` of dimension `p` is the adelic
height (`Matrix.adelicHeight`) of a Plücker vector of `U` for the matrix `Λ^p A` of the `p × p`
minors of `A`, the `p`-th compound matrix `A.compound p`, which is the action of `A` on Plücker
coordinates:

```text
adelicSubspaceHeight A U = adelicHeight (Λ^p A) (b₁ ∧ ⋯ ∧ b_p)
```

for a basis `b` of `U`. For `A ∈ GL_n(𝔸_K)` the value does not depend on the basis: two Plücker
vectors of `U` differ by a nonzero scalar, which the product formula of `L` removes. This is the
subspace height `H_A(U)` of Roy and Thunder's absolute Siegel lemma, through which the degree of a
subbundle of a Hermitian vector bundle over `𝓞 K` is read.

The elementary properties of these heights are proved here. At `A = 1` the adelic height of a
subspace of `L^ι` is its absolute Euclidean height `Submodule.subspaceHeight`, also when the
subspace is defined over `K`. The zero subspace has height `1`, a line has the height of a vector
spanning it, and the height transforms under a change of basis `g ∈ GL_n(K)` by
`H_{A g}(U) = H_A(g U)`. The whole space has height
`|det A|_𝔸 = ∏_v |det A_v|_v ^ (w_v)`, the idele norm of `det A` raised to the power `1 / [K : ℚ]`,
whatever `L`.

## Main definitions

* `Matrix.adelicSubspaceHeight A U`: the adelic height of a subspace `U ⊆ L^ι` for an adelic
  matrix `A` over `K`.

## Main results

* `Matrix.adelicSubspaceHeight_eq_adelicHeight_plucker`: for `A` invertible the height is computed
  by the Plücker coordinates of any basis of `U`, and
  `Matrix.adelicSubspaceHeight_span_range` by those of any linearly independent family spanning `U`.
* `Matrix.adelicSubspaceHeight_one`, `Matrix.adelicSubspaceHeight_one_span_image_algebraMap`: for
  `A = 1` the height is the absolute Euclidean height `Submodule.subspaceHeight`, over `L` and for
  subspaces defined over `K`.
* `Matrix.adelicSubspaceHeight_bot`: the zero subspace has height `1`.
* `Matrix.adelicSubspaceHeight_span_singleton`: the line spanned by `x ≠ 0` has height
  `Matrix.adelicHeight A x`.
* `Matrix.adelicSubspaceHeight_mul_map_algebraMap`: change of basis, `H_{A g}(U) = H_A(g U)` for
  `g ∈ GL_n(K)`.
* `Matrix.GeneralLinearGroup.adelicSubspaceHeight_top`: the whole space has height `|det A|_𝔸`.

## References

* D. Roy and J. L. Thunder, *An absolute Siegel's lemma*, J. reine angew. Math. 476 (1996), 1–26.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2006,
  §2.8.
-/

public section

open IsDedekindDomain Module NumberField Submodule TauCeti Set
open scoped Matrix

namespace Matrix

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The **adelic height** of a subspace `U ⊆ L^ι` for an adelic matrix `A` over `K`: the adelic
height, for the `p`-th compound matrix of `A` (its action on Plücker coordinates, `p = dim U`), of
the Plücker coordinates of a basis of `U`. For invertible `A` the value does not depend on the
basis (`Matrix.adelicSubspaceHeight_eq_adelicHeight_plucker`), and the zero subspace has height
`1` (`Matrix.adelicSubspaceHeight_bot`). -/
noncomputable def adelicSubspaceHeight (A : Matrix ι ι (AdeleRing (𝓞 K) K))
    (U : Submodule L (ι → L)) : ℝ :=
  adelicHeight (A.compound (finrank L U)) (plucker fun i ↦ (finBasis L U i : ι → L))

/-- The defining formula of `Matrix.adelicSubspaceHeight`, through the basis `Module.finBasis`. -/
theorem adelicSubspaceHeight_def (A : Matrix ι ι (AdeleRing (𝓞 K) K)) (U : Submodule L (ι → L)) :
    adelicSubspaceHeight A U =
      adelicHeight (A.compound (finrank L U)) (plucker fun i ↦ (finBasis L U i : ι → L)) :=
  (rfl)

/-- The adelic height of a subspace is nonnegative. -/
theorem adelicSubspaceHeight_nonneg (A : Matrix ι ι (AdeleRing (𝓞 K) K))
    (U : Submodule L (ι → L)) : 0 ≤ adelicSubspaceHeight A U :=
  adelicHeight_nonneg _ _

/-- **Independence of the basis.** For an invertible adelic matrix `A`, the adelic height of a
subspace `U` is the adelic height, for the `p`-th compound matrix of `A`, of the Plücker
coordinates of any basis of `U` indexed by `Fin p`. -/
theorem adelicSubspaceHeight_eq_adelicHeight_plucker {A : Matrix ι ι (AdeleRing (𝓞 K) K)}
    (hA : IsUnit A) {U : Submodule L (ι → L)} {p : ℕ} (b : Basis (Fin p) L U) :
    adelicSubspaceHeight A U = adelicHeight (A.compound p) (plucker fun i ↦ (b i : ι → L)) := by
  obtain rfl : finrank L U = p := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  obtain ⟨C, hCA⟩ := hA.exists_left_inv
  have hC : C.compound (finrank L U) * A.compound (finrank L U) = 1 := by
    rw [← compound_mul, hCA, compound_one]
  -- The Plücker coordinates of `finBasis L U` are those of `b` times the determinant of the
  -- matrix expressing the first basis in the second.
  set M : Matrix (Fin (finrank L U)) (Fin (finrank L U)) L :=
    of fun i k ↦ b.repr (finBasis L U i) k
  have hM : plucker (fun i ↦ (finBasis L U i : ι → L)) = M.det • plucker fun i ↦ (b i : ι → L) := by
    ext s
    rw [Pi.smul_apply, smul_eq_mul, ← plucker_sum_smul]
    congr 1
    ext i : 1
    simp only [M, of_apply]
    conv_lhs => rw [← b.sum_repr (finBasis L U i)]
    simp only [Submodule.coe_sum, Submodule.coe_smul]
  have hdet : M.det ≠ 0 := fun h ↦
    (plucker_ne_zero_iff _).2 (finBasis L U).linearIndependent_coe_basis (by rw [hM, h, zero_smul])
  rw [adelicSubspaceHeight_def, hM, adelicHeight_smul_of_mul_eq_one hC _ hdet]

/-- For an invertible adelic matrix `A`, the adelic height of the span of a linearly independent
family `x` of `p` vectors is the adelic height of the Plücker coordinates of `x` for the `p`-th
compound matrix of `A`. -/
theorem adelicSubspaceHeight_span_range {A : Matrix ι ι (AdeleRing (𝓞 K) K)} (hA : IsUnit A)
    {p : ℕ} {x : Fin p → ι → L} (hx : LinearIndependent L x) :
    adelicSubspaceHeight A (span L (range x)) = adelicHeight (A.compound p) (plucker x) := by
  rw [adelicSubspaceHeight_eq_adelicHeight_plucker hA (Basis.span hx)]
  simp_rw [Basis.coe_span_apply]

/-- **Standard data.** For `A = 1` the adelic height of a subspace of `L^ι` is its absolute
Euclidean height `Submodule.subspaceHeight`. -/
@[simp]
theorem adelicSubspaceHeight_one (U : Submodule L (ι → L)) :
    adelicSubspaceHeight (1 : Matrix ι ι (AdeleRing (𝓞 K) K)) U = U.subspaceHeight := by
  rw [adelicSubspaceHeight_def, compound_one, adelicHeight_one,
    subspaceHeight_eq_height2_plucker]

/-- **Standard data.** For `A = 1` the adelic height of the subspace of `L^ι` spanned by a
subspace `U` of `K^ι` is the absolute Euclidean height of `U`. -/
theorem adelicSubspaceHeight_one_span_image_algebraMap (U : Submodule K (ι → K)) :
    adelicSubspaceHeight (1 : Matrix ι ι (AdeleRing (𝓞 K) K))
        (span L ((Pi.algebraMap ι K L) '' (U : Set (ι → K)))) = U.subspaceHeight := by
  rw [adelicSubspaceHeight_one, subspaceHeight_span_image_algebraMap]

/-- The zero subspace has adelic height `1`, for every adelic matrix. -/
@[simp]
theorem adelicSubspaceHeight_bot (A : Matrix ι ι (AdeleRing (𝓞 K) K)) :
    adelicSubspaceHeight A (⊥ : Submodule L (ι → L)) = 1 := by
  have h0 : A.compound (finrank L (⊥ : Submodule L (ι → L))) = 1 := by
    rw [finrank_bot, compound_zero_right]
  rw [adelicSubspaceHeight_def, h0, adelicHeight_one, ← subspaceHeight_eq_height2_plucker,
    subspaceHeight_bot]

/-- **Lines.** For an invertible adelic matrix `A`, the line spanned by a nonzero vector `x` has
the adelic height of `x`. -/
theorem adelicSubspaceHeight_span_singleton {A : Matrix ι ι (AdeleRing (𝓞 K) K)} (hA : IsUnit A)
    {x : ι → L} (hx : x ≠ 0) : adelicSubspaceHeight A (L ∙ x) = adelicHeight A x := by
  have h : adelicSubspaceHeight A (L ∙ x) = adelicHeight (A.compound 1) (plucker ![x]) := by
    have h := adelicSubspaceHeight_span_range hA (linearIndependent_unique_iff.2 hx :
      LinearIndependent L ![x])
    rwa [Matrix.range_cons, Matrix.range_empty, union_empty] at h
  have hpl : plucker ![x] = x ∘ powersetCard.ofSingleton.symm := by
    funext s
    obtain ⟨i, rfl⟩ := powersetCard.ofSingleton.surjective s
    simp
  rw [h, hpl, ← adelicHeight_reindex powersetCard.ofSingleton.symm powersetCard.ofSingleton.symm,
    reindex_ofSingleton_symm_compound]

/-- **Change of basis.** For an invertible adelic matrix `A` and `g ∈ GL_n(K)`, the adelic height
of `U` for `A g` is the adelic height of `g U` for `A`; equivalently,
`H_{A g}(g⁻¹ U) = H_A(U)`. -/
theorem adelicSubspaceHeight_mul_map_algebraMap {A : Matrix ι ι (AdeleRing (𝓞 K) K)}
    (hA : IsUnit A) {g : Matrix ι ι K} (hg : IsUnit g) (U : Submodule L (ι → L)) :
    adelicSubspaceHeight (A * g.map (algebraMap K (AdeleRing (𝓞 K) K))) U =
      adelicSubspaceHeight A (U.map (g.map (algebraMap K L)).mulVecLin) := by
  set g' := g.map (algebraMap K L)
  have hg' : Function.Injective g'.mulVecLin :=
    mulVec_injective_iff_isUnit.2 (hg.map (algebraMap K L).mapMatrix)
  set b := finBasis L U
  rw [adelicSubspaceHeight_eq_adelicHeight_plucker hA
    (b.map (Submodule.equivMapOfInjective _ hg' U)), adelicSubspaceHeight_def, compound_mul,
    compound_map, adelicHeight_mul_map_algebraMap, ← compound_map, compound_mulVec_plucker]
  simp only [b, g', Basis.map_apply, Submodule.coe_equivMapOfInjective_apply, mulVecLin_apply]

end Matrix

namespace Matrix.GeneralLinearGroup

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The whole space.** For `A ∈ GL_n(𝔸_K)` and every finite extension `L` of `K`, the adelic
height of `L^ι` is `|det A|_𝔸 = ∏_v |det A_v|_v ^ (w_v)`, with `w_v = mult(v) / [K : ℚ]` at the
infinite and `1 / [K : ℚ]` at the finite places: the idele norm of `det A` raised to the power
`1 / [K : ℚ]`. -/
theorem adelicSubspaceHeight_top (A : GL ι (AdeleRing (𝓞 K) K)) :
    adelicSubspaceHeight (A : Matrix ι ι (AdeleRing (𝓞 K) K)) (⊤ : Submodule L (ι → L)) =
      (GlobalNumberFields.ideleNorm (det A) : ℝ) ^ ((finrank ℚ K : ℝ)⁻¹) := by
  have hn : finrank L (⊤ : Submodule L (ι → L)) = Fintype.card ι := by
    rw [finrank_top, finrank_fintype_fun_eq_card]
  -- The Plücker vector of a basis of the whole space has a single coordinate, and the top
  -- compound matrix of `A` is the scalar matrix `det A`.
  have : Unique (powersetCard ι (finrank L (⊤ : Submodule L (ι → L)))) :=
    { default := ⟨Finset.univ, by simp [hn]⟩
      uniq := fun _ ↦ (powersetCard.subsingleton_of_card_eq hn).elim _ _ }
  have hpl : (plucker fun i ↦ (finBasis L (⊤ : Submodule L (ι → L)) i : ι → L)) ≠ 0 :=
    (plucker_ne_zero_iff _).2 (finBasis L _).linearIndependent_coe_basis
  rw [adelicSubspaceHeight_def, compound_eq_det_smul_one_of_card_eq hn, ← val_det_apply]
  convert adelicHeight_smul_one_of_unique (det A) hpl

end Matrix.GeneralLinearGroup
