/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.LinearAlgebra.Charpoly.Dual
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Eigenspace.EigenPart.Basic
import TauCeti.LinearAlgebra.End.Prod
import TauCeti.LinearAlgebra.Eigenspace.GeneralLinearGroup
import TauCeti.LinearAlgebra.Eigenspace.Smul
import TauCeti.LinearAlgebra.Eigenspace.Transport

/-!
# Weight patterns of endomorphisms

Let `A` be an endomorphism of a vector space `V` over a normed field `K` and fix a real `q`. The
*weight pattern* of `A` records, for each integer `i`, the dimension
`A.weightPattern q i` of the sum of the eigenspaces of `A` at the eigenvalues of norm
`(√q) ^ i = q ^ (i / 2)`; only eigenvalues lying in `K` contribute. For a semisimple point `s`
of a complex reductive group whose eigenvalues on every representation have absolute values in
`q ^ (ℤ / 2)`, the function
`(τ, i) ↦ (τ s).weightPattern q i` is the weight pattern of Ciubotaru–Harris, which detects the
positive real part of `s` up to conjugacy.

The pattern is built from the subspace `A.normEigenspace r`, the sum of the eigenspaces of `A` at
the eigenvalues of norm `r`, that is the `Module.End.eigenPart` of the whole space selected by
the eigenvalue condition `‖μ‖ = r`. These subspaces form an independent family indexed by
`r : ℝ`; on a finite-dimensional space each has as dimension the sum of the dimensions of the
eigenspaces it collects.

## Main definitions

* `Module.End.normEigenspace`: the sum of the eigenspaces at the eigenvalues of a given norm.
* `Module.End.weightPattern`: the dimension of `A.normEigenspace ((√q) ^ i)`.

## Main results

* `Module.End.weightPattern_eq_finsum`: on a finite-dimensional space, `A.weightPattern q i` is
  the sum of the multiplicities `dim ker (A - μ)` over the eigenvalues `μ` of norm `(√q) ^ i`.
* `Module.End.finsum_weightPattern`: if `0 < q ≠ 1`, `A` is diagonalizable (its eigenspaces span
  `V`) and every eigenvalue has norm in `(√q) ^ ℤ`, the pattern sums to `dim V`.
* `Module.End.weightPattern_prodMap`: patterns add under direct sums.
* `Module.End.weightPattern_algebraMap` and `Module.End.weightPattern_one`: a scalar has its whole
  dimension in the degrees `i` with `‖c‖ = (√q) ^ i`; the identity in degree `0` when
  `q ≠ 1`.
* `Module.End.weightPattern_eq_of_intertwine`: endomorphisms intertwined by a linear equivalence,
  in particular similar ones, have equal patterns.
* `LinearMap.GeneralLinearGroup.normEigenspace_inv`: the norm eigenspaces of `g⁻¹` are those of
  `g` at the inverse norms.
* `Module.End.weightPattern_dualMap` and `LinearMap.GeneralLinearGroup.weightPattern_inv`: the
  transpose has the pattern of `A`, and the inverse of an automorphism the reflected pattern
  `i ↦ n(-i)`. Together they give the pattern of the contragredient `(A⁻¹)ᵀ`.

## References

* D. Ciubotaru, M. Harris, *Generalized Ramanujan and Arthur conjectures over function fields*,
  §10.1 (the weight pattern).
-/

public section

open Module

namespace Module.End

variable {K V W : Type*} [NormedField K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W]

/-- The sum of the eigenspaces of `A` at the eigenvalues of norm `r`: the part of the whole space
selected by the eigenvalue condition `‖μ‖ = r`. -/
noncomputable def normEigenspace (A : End K V) (r : ℝ) : Submodule K V :=
  A.eigenPart ⊤ fun μ ↦ ‖μ‖ = r

/-- `A.normEigenspace r` is the supremum of the eigenspaces of `A` at the eigenvalues of norm
`r`. -/
lemma normEigenspace_def (A : End K V) (r : ℝ) :
    A.normEigenspace r = ⨆ (μ : K) (_ : ‖μ‖ = r), A.eigenspace μ := by
  rw [normEigenspace, eigenPart_def, top_inf_eq]

/-- Each eigenspace lies in the norm eigenspace of the norm of its eigenvalue. -/
lemma eigenspace_le_normEigenspace (A : End K V) (μ : K) :
    A.eigenspace μ ≤ A.normEigenspace ‖μ‖ :=
  A.normEigenspace_def ‖μ‖ ▸ le_iSup₂_of_le μ rfl le_rfl

/-- A subspace contains `A.normEigenspace r` exactly when it contains every eigenspace of `A` at
an eigenvalue of norm `r`. -/
lemma normEigenspace_le_iff {A : End K V} {r : ℝ} {p : Submodule K V} :
    A.normEigenspace r ≤ p ↔ ∀ μ : K, ‖μ‖ = r → A.eigenspace μ ≤ p := by
  rw [normEigenspace_def, iSup₂_le_iff]

/-- The subspaces `A.normEigenspace r` for distinct norms `r` are independent. -/
theorem iSupIndep_normEigenspace (A : End K V) : iSupIndep A.normEigenspace := by
  intro r
  refine (A.disjoint_eigenPart ⊤ (p := (‖·‖ = r)) (q := (‖·‖ ≠ r)) fun _ h h' ↦ h' h).mono_right
    (iSup₂_le fun s hs ↦ normEigenspace_le_iff.2 fun μ hμ ↦ ?_)
  rw [eigenPart_def, top_inf_eq]
  exact le_iSup₂_of_le (f := fun μ (_ : ‖μ‖ ≠ r) ↦ A.eigenspace μ) μ (hμ ▸ hs) le_rfl

/-- The subspaces `A.normEigenspace r` together span the sum of all eigenspaces of `A`. -/
theorem iSup_normEigenspace (A : End K V) : ⨆ r, A.normEigenspace r = ⨆ μ, A.eigenspace μ :=
  le_antisymm (iSup_le fun _ ↦ normEigenspace_le_iff.2 fun μ _ ↦ le_iSup_of_le μ le_rfl)
    (iSup_le fun μ ↦ le_iSup_of_le ‖μ‖ (A.eigenspace_le_normEigenspace μ))

/-- On a finite-dimensional space, `A.normEigenspace r` has as dimension the sum of the dimensions
of the eigenspaces at the eigenvalues of norm `r`. -/
theorem finrank_normEigenspace [FiniteDimensional K V] (A : End K V) (r : ℝ) :
    finrank K (A.normEigenspace r) = ∑ᶠ (μ : K) (_ : ‖μ‖ = r), finrank K (A.eigenspace μ) := by
  classical
  set s : Finset K := (A.finite_hasEigenvalue.inter_of_left {μ | ‖μ‖ = r}).toFinset
  have hs (μ : K) : μ ∈ s ↔ A.HasEigenvalue μ ∧ ‖μ‖ = r := by simp [s]
  -- Only the finitely many eigenvalues contribute to the supremum.
  have heq : A.normEigenspace r = ⨆ μ ∈ s, A.eigenspace μ := by
    refine le_antisymm (normEigenspace_le_iff.2 fun μ hμ ↦ ?_)
      (iSup₂_le fun μ hμ ↦ ((hs μ).1 hμ).2 ▸ A.eigenspace_le_normEigenspace μ)
    by_cases h : A.HasEigenvalue μ
    · exact le_biSup (fun μ ↦ A.eigenspace μ) ((hs μ).2 ⟨h, hμ⟩)
    · rw [hasEigenvalue_iff, not_not] at h
      simp [h]
  rw [heq, TauCeti.finrank_biSup_eq_sum_finrank_of_iSupIndep A.eigenspaces_iSupIndep]
  refine (finsum_cond_eq_sum_of_cond_iff _ fun {μ} hμ ↦ ?_).symm
  have h : A.HasEigenvalue μ := hasEigenvalue_iff.2 fun h ↦ hμ (by simp [h])
  simp [hs, h]

/-- The norm eigenspaces of the direct sum of two endomorphisms are the direct sums of theirs. -/
@[simp]
theorem normEigenspace_prodMap (A : End K V) (B : End K W) (r : ℝ) :
    normEigenspace (A.prodMap B) r =
      (A.normEigenspace r).prod (B.normEigenspace r) := by
  refine le_antisymm (normEigenspace_le_iff.2 fun μ hμ ↦ eigenspace_prodMap A B μ ▸
      Submodule.prod_mono (hμ ▸ A.eigenspace_le_normEigenspace μ)
        (hμ ▸ B.eigenspace_le_normEigenspace μ)) ?_
  rw [LinearMap.prod_eq_sup_map, sup_le_iff]
  constructor
  all_goals
    refine Submodule.map_le_iff_le_comap.2 (normEigenspace_le_iff.2 fun μ hμ x hx ↦ ?_)
    refine Submodule.mem_comap.2 (hμ ▸ eigenspace_le_normEigenspace _ μ ?_)
    rw [eigenspace_prodMap]
    simpa using hx

/-- A linear equivalence intertwining two endomorphisms carries the norm eigenspaces of the first
onto those of the second. -/
theorem map_normEigenspace_eq_of_intertwine {A : End K V} {B : End K W} (e : V ≃ₗ[K] W)
    (h : ∀ x, e (A x) = B (e x)) (r : ℝ) :
    (A.normEigenspace r).map e.toLinearMap = B.normEigenspace r := by
  simp only [normEigenspace_def, Submodule.map_iSup, TauCeti.eigenspace_eq_comap_of_intertwine h,
    Submodule.map_comap_eq_of_surjective e.surjective]

/-- The weight pattern of an endomorphism `A` with respect to `q`: in degree `i`, the dimension
of the sum of the eigenspaces of `A` at the eigenvalues of norm `(√q) ^ i`, that is
`q ^ (i / 2)`. This follows Ciubotaru–Harris, §10.1, where `A` is the action of a semisimple group
element on a representation. Only eigenvalues lying in `K` contribute, and for a non-diagonalizable
`A` it counts eigenvectors, not generalized eigenvectors. -/
noncomputable def weightPattern (A : End K V) (q : ℝ) (i : ℤ) : ℕ :=
  finrank K (A.normEigenspace (√q ^ i))

/-- The weight pattern in degree `i` is the dimension of the norm eigenspace at `(√q) ^ i`. -/
lemma weightPattern_def (A : End K V) (q : ℝ) (i : ℤ) :
    A.weightPattern q i = finrank K (A.normEigenspace (√q ^ i)) := by
  rw [weightPattern]

/-- **The weight pattern counts eigenvalues with multiplicity.** On a finite-dimensional space,
`A.weightPattern q i` is the sum of the dimensions of the eigenspaces at the eigenvalues of norm
`(√q) ^ i`. -/
theorem weightPattern_eq_finsum [FiniteDimensional K V] (A : End K V) (q : ℝ) (i : ℤ) :
    A.weightPattern q i = ∑ᶠ (μ : K) (_ : ‖μ‖ = √q ^ i), finrank K (A.eigenspace μ) :=
  A.finrank_normEigenspace _

/-- The weight pattern of an endomorphism of the zero space vanishes. -/
@[simp]
theorem weightPattern_of_subsingleton [Subsingleton V] (A : End K V) (q : ℝ) (i : ℤ) :
    A.weightPattern q i = 0 :=
  finrank_zero_of_subsingleton

/-- The weight pattern in each degree is at most the dimension of the space. -/
theorem weightPattern_le_finrank [FiniteDimensional K V] (A : End K V) (q : ℝ) (i : ℤ) :
    A.weightPattern q i ≤ finrank K V :=
  Submodule.finrank_le _

/-- **The weight pattern sums to the dimension.** If `0 < q ≠ 1`, `A` is diagonalizable (its
eigenspaces span `V`) and every eigenvalue of `A` has norm an integral power of `√q`, then the
spaces `A.normEigenspace ((√q) ^ i)` decompose `V`, so the pattern of `A` sums to `dim V`. -/
theorem finsum_weightPattern [FiniteDimensional K V] {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1)
    {A : End K V} (hA : ⨆ μ, A.eigenspace μ = ⊤)
    (hgeom : ∀ μ, A.HasEigenvalue μ → ∃ i : ℤ, ‖μ‖ = √q ^ i) :
    ∑ᶠ i, A.weightPattern q i = finrank K V := by
  classical
  have hind : iSupIndep fun i : ℤ ↦ A.normEigenspace (√q ^ i) :=
    A.iSupIndep_normEigenspace.comp
      (zpow_right_injective₀ (Real.sqrt_pos.2 hq₀) (by rwa [ne_eq, Real.sqrt_eq_one]))
  have htop : ⨆ i : ℤ, A.normEigenspace (√q ^ i) = ⊤ := by
    refine eq_top_iff.2 (hA ▸ iSup_le fun μ ↦ ?_)
    by_cases h : A.HasEigenvalue μ
    · obtain ⟨i, hi⟩ := hgeom μ h
      exact le_iSup_of_le i (hi ▸ A.eigenspace_le_normEigenspace μ)
    · rw [hasEigenvalue_iff, not_not] at h
      simp [h]
  exact TauCeti.finsum_finrank_eq_finrank_of_isInternal
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop)
    (Submodule.finite_ne_bot_of_iSupIndep hind)

/-- **Weight patterns add under direct sums.** -/
@[simp]
theorem weightPattern_prodMap [FiniteDimensional K V] [FiniteDimensional K W] (A : End K V)
    (B : End K W) (q : ℝ) (i : ℤ) :
    weightPattern (A.prodMap B) q i = A.weightPattern q i + B.weightPattern q i := by
  rw [weightPattern, normEigenspace_prodMap, (Submodule.prodEquiv _ _).finrank_eq,
    finrank_prod, weightPattern, weightPattern]

/-- The norm eigenspace of a scalar endomorphism is everything in the norm of the scalar and zero
elsewhere. -/
@[simp]
theorem normEigenspace_algebraMap (c : K) (r : ℝ) :
    (algebraMap K (End K V) c).normEigenspace r = if ‖c‖ = r then ⊤ else ⊥ := by
  classical
  split_ifs with hc
  · have h := eigenspace_le_normEigenspace (algebraMap K (End K V) c) c
    simp only [eigenspace_algebraMap, ↓reduceIte, hc] at h
    exact eq_top_iff.2 h
  · refine eq_bot_iff.2 (normEigenspace_le_iff.2 fun μ hμ ↦ ?_)
    have hne : μ ≠ c := by rintro rfl; exact hc hμ
    simp [hne]

/-- The identity has the whole space as its norm eigenspace at `1`, and `⊥` at every other
norm. -/
@[simp]
theorem normEigenspace_one (r : ℝ) :
    (1 : End K V).normEigenspace r = if r = 1 then ⊤ else ⊥ := by
  rw [← map_one (algebraMap K (End K V)), normEigenspace_algebraMap, norm_one]
  exact if_congr eq_comm rfl rfl

/-- A scalar endomorphism has its whole dimension in the degrees in which `(√q) ^ i` is the norm
of the scalar, and pattern zero elsewhere. -/
@[simp]
theorem weightPattern_algebraMap (c : K) (q : ℝ) (i : ℤ) :
    (algebraMap K (End K V) c).weightPattern q i = if ‖c‖ = √q ^ i then finrank K V else 0 := by
  have hsub := normEigenspace_algebraMap (V := V) c (√q ^ i)
  by_cases h : ‖c‖ = √q ^ i
  · simp only [h, ↓reduceIte] at hsub ⊢
    rw [weightPattern, hsub, finrank_top]
  · simp only [h, ↓reduceIte] at hsub ⊢
    rw [weightPattern, hsub, finrank_bot]

/-- **The weight pattern of the identity.** For `q ≠ 1`, the identity has pattern `dim V` in
degree `0` and zero elsewhere; for the one-dimensional trivial representation this is the
indicator of `0`. -/
@[simp]
theorem weightPattern_one {q : ℝ} (hq₁ : q ≠ 1) (i : ℤ) :
    (1 : End K V).weightPattern q i = if i = 0 then finrank K V else 0 := by
  have h : ((1 : ℝ) = √q ^ i) ↔ i = 0 :=
    eq_comm.trans (zpow_eq_one_iff_right₀ (Real.sqrt_nonneg q) (by rwa [ne_eq, Real.sqrt_eq_one]))
  rw [← map_one (algebraMap K (End K V)), weightPattern_algebraMap, norm_one]
  exact if_congr h rfl rfl

/-- **Intertwined endomorphisms have equal weight patterns.** In particular this holds for similar
endomorphisms, and for the actions of a group element on isomorphic representations. -/
theorem weightPattern_eq_of_intertwine {A : End K V} {B : End K W} (e : V ≃ₗ[K] W)
    (h : ∀ x, e (A x) = B (e x)) (q : ℝ) (i : ℤ) :
    A.weightPattern q i = B.weightPattern q i := by
  rw [weightPattern, weightPattern, ← map_normEigenspace_eq_of_intertwine e h,
    LinearEquiv.finrank_map_eq]

/-- Conjugation by a linear equivalence does not change the weight pattern. -/
@[simp]
theorem weightPattern_conj (e : V ≃ₗ[K] W) (A : End K V) (q : ℝ) (i : ℤ) :
    (e.conj A).weightPattern q i = A.weightPattern q i :=
  (weightPattern_eq_of_intertwine e (fun x ↦ by simp [LinearEquiv.conj_apply]) q i).symm

/-- **The transpose has the same weight pattern.** -/
@[simp]
theorem weightPattern_dualMap [FiniteDimensional K V] (A : End K V) (q : ℝ) (i : ℤ) :
    weightPattern A.dualMap q i = A.weightPattern q i := by
  simp only [weightPattern_eq_finsum, finrank_eigenspace_dualMap]

end Module.End

namespace LinearMap.GeneralLinearGroup

open Module.End

variable {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]

/-- The norm eigenspaces of the inverse of an automorphism are those of the automorphism at the
inverse norms. -/
@[simp]
theorem normEigenspace_inv (g : GeneralLinearGroup K V) (r : ℝ) :
    normEigenspace ((g⁻¹ : GeneralLinearGroup K V) : End K V) r =
      normEigenspace (g : End K V) r⁻¹ := by
  rw [normEigenspace_def, normEigenspace_def, ← (Equiv.inv K).iSup_comp]
  refine iSup_congr fun μ ↦ ?_
  rw [Equiv.inv_apply, norm_inv, inv_eq_iff_eq_inv]
  exact iSup_congr fun _ ↦ genEigenspace_inv g μ 1

/-- **Inverting an automorphism reflects its weight pattern.** The pattern of `g⁻¹` in degree `i`
is that of `g` in degree `-i`. Combined with `Module.End.weightPattern_dualMap` this gives the
pattern `i ↦ n(-i)` of the contragredient `(g⁻¹)ᵀ`. -/
@[simp]
theorem weightPattern_inv (g : GeneralLinearGroup K V) (q : ℝ) (i : ℤ) :
    weightPattern ((g⁻¹ : GeneralLinearGroup K V) : End K V) q i =
      weightPattern (g : End K V) q (-i) := by
  rw [weightPattern, weightPattern, normEigenspace_inv, zpow_neg]

end LinearMap.GeneralLinearGroup
