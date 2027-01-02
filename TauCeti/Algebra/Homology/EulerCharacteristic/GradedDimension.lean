/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.DirectSum.FiniteSupport
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.LinearAlgebra.Exact

/-!
# Finite Laurent support and graded dimension

A family of vector spaces indexed by `ℤ` has a Laurent-polynomial-valued graded dimension only
when every piece is finite-dimensional and only finitely many pieces are nonzero.  This file
packages those two conditions as `TauCeti.HasFiniteLaurentSupport` and defines
`TauCeti.gradedDimension` without using a totalized infinite sum.

For a family `V`, `gradedDimension k V h` has coefficient `dim_k(V j)` in degree `j`.  The
companion `targetShiftGradedDimension` implements the target-shift convention:

```text
qdim(V) = ∑ j, q⁻ʲ dim_k(V j).
```

Both definitions are built from the canonical finitely supported function of dimensions, so no
chosen support appears in their public API.  The finite-sum theorems allow calculations with any
explicit bounding finset, while coefficient lemmas characterize the resulting Laurent polynomial.

## Main definitions

* `TauCeti.HasFiniteLaurentSupport`: termwise finite-dimensionality and finite support.
* `TauCeti.HasFiniteLaurentSupport.reindex_add` and `TauCeti.HasFiniteLaurentSupport.reindex_neg`:
  translation and reversal of the internal degree preserve finite Laurent support.
* `TauCeti.gradedDimension`: the Laurent polynomial with coefficient `dim_k(V j)` at `j`.
* `TauCeti.targetShiftGradedDimension`: the target-shift convention with exponent `-j`.
* `TauCeti.targetShiftGradedDimension_reindex_add`: translation of the family multiplies this
  polynomial by the corresponding Laurent monomial.
* `TauCeti.gradedDimension_reindex_neg`: the target-shift graded dimension of `V` is the graded
  dimension of the reversed family `j ↦ V (-j)`.
* `TauCeti.laurentEval_one_gradedDimension` and
  `TauCeti.laurentEval_one_targetShiftGradedDimension`: both conventions evaluate at `q = 1` to the
  dimension of the direct sum of all the pieces.

The predicate is closed under degreewise exact sequences, and both dimension conventions are
additive on degreewise short exact sequences.

## References

* Zsuzsanna Dancso and Anthony Licata, "Koszul algebras and flow lattices", *Journal of
  Combinatorial Theory, Series A* 185 (2022), Section 2.2, for graded dimensions and the
  target-shift convention.
-/

public section

open scoped DirectSum

namespace TauCeti

open LaurentPolynomial

universe u v v'

variable (k : Type u) [DivisionRing k]
variable (V : ℤ → Type v) [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]

/-- A `ℤ`-graded family of vector spaces has **finite Laurent support** when every homogeneous
piece is finite-dimensional and the set of degrees with nonzero dimension is finite.

The second field records the canonical support of the dimension function rather than a chosen
bounding finset.  For finite-dimensional vector spaces, zero dimension is equivalent to the
piece being a subsingleton; see `HasFiniteLaurentSupport.exists_finset` for that formulation. -/
structure HasFiniteLaurentSupport : Prop where
  /-- Every homogeneous piece is finite-dimensional. -/
  finiteDimensional (j : ℤ) : FiniteDimensional k (V j)
  /-- Only finitely many homogeneous pieces have nonzero dimension. -/
  finite_finrankSupport : (Function.support fun j => Module.finrank k (V j)).Finite

namespace HasFiniteLaurentSupport

variable {k V}

/-- A finite set outside which every piece is zero proves finite Laurent support. -/
theorem of_finset
    (hfinite : ∀ j, FiniteDimensional k (V j)) (s : Finset ℤ)
    (hzero : ∀ j, j ∉ s → Subsingleton (V j)) : HasFiniteLaurentSupport k V := by
  refine ⟨hfinite, s.finite_toSet.subset ?_⟩
  intro j hj
  by_contra hjs
  let _ := hzero j (by simpa using hjs)
  exact hj (Module.finrank_zero_of_subsingleton (R := k) (M := V j))

/-- Finite Laurent support can be exhibited by a finite set outside which every piece is zero. -/
theorem exists_finset (h : HasFiniteLaurentSupport k V) :
    ∃ s : Finset ℤ, ∀ j, j ∉ s → Subsingleton (V j) := by
  let s := h.finite_finrankSupport.toFinset
  refine ⟨s, fun j hj => ?_⟩
  let _ := h.finiteDimensional j
  rw [← Module.finrank_zero_iff (R := k) (M := V j)]
  by_contra hne
  exact hj (by simpa [s] using hne)

/-- A pointwise linear equivalence preserves finite Laurent support. -/
theorem of_equiv
    {W : ℤ → Type v'} [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
    (h : HasFiniteLaurentSupport k V) (e : ∀ j, V j ≃ₗ[k] W j) :
    HasFiniteLaurentSupport k W := by
  refine ⟨fun j => ?_, ?_⟩
  · let _ := h.finiteDimensional j
    exact Module.Finite.equiv (e j)
  have heq : (fun j => Module.finrank k (W j)) = fun j => Module.finrank k (V j) := by
    funext j
    exact (LinearEquiv.finrank_eq (e j)).symm
  rw [heq]
  exact h.finite_finrankSupport

/-- The degreewise product of two finitely Laurent-supported families is finitely supported. -/
theorem prod
    {W : ℤ → Type v'} [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
    (hV : HasFiniteLaurentSupport k V) (hW : HasFiniteLaurentSupport k W) :
    HasFiniteLaurentSupport k (fun j => V j × W j) := by
  obtain ⟨sV, hsV⟩ := hV.exists_finset
  obtain ⟨sW, hsW⟩ := hW.exists_finset
  refine of_finset (fun j => ?_) (sV ∪ sW) fun j hj => ?_
  · let _ := hV.finiteDimensional j
    let _ := hW.finiteDimensional j
    infer_instance
  · rw [Finset.mem_union, not_or] at hj
    let _ := hsV j hj.1
    let _ := hsW j hj.2
    infer_instance

/-- In a degreewise exact sequence, finite Laurent support of the outer families implies finite
Laurent support of the middle family. -/
theorem of_exact
    {U : ℤ → Type v'} [∀ j, AddCommGroup (U j)] [∀ j, Module k (U j)]
    {W : ℤ → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
    (hU : HasFiniteLaurentSupport k U) (hW : HasFiniteLaurentSupport k W)
    (f : ∀ j, U j →ₗ[k] V j) (g : ∀ j, V j →ₗ[k] W j)
    (hfg : ∀ j, Function.Exact (f j) (g j)) : HasFiniteLaurentSupport k V := by
  obtain ⟨sU, hsU⟩ := hU.exists_finset
  obtain ⟨sW, hsW⟩ := hW.exists_finset
  refine of_finset (fun j => ?_) (sU ∪ sW) fun j hj => ?_
  · let _ := hU.finiteDimensional j
    let _ := hW.finiteDimensional j
    exact (hfg j).moduleFinite
  · rw [Finset.mem_union, not_or] at hj
    let _ := hsU j hj.1
    let _ := hsW j hj.2
    exact subsingleton_of_exact (hfg j)

/-- A degreewise injective map into a finitely Laurent-supported family shows finite Laurent
support of the source. -/
theorem of_injective
    {W : ℤ → Type v'} [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
    (hW : HasFiniteLaurentSupport k W) (f : ∀ j, V j →ₗ[k] W j)
    (hf : ∀ j, Function.Injective (f j)) : HasFiniteLaurentSupport k V := by
  obtain ⟨s, hs⟩ := hW.exists_finset
  refine of_finset (fun j => ?_) s fun j hj => ?_
  · let _ := hW.finiteDimensional j
    exact FiniteDimensional.of_injective (f j) (hf j)
  · let _ := hs j hj
    exact (hf j).subsingleton

/-- A degreewise surjective map out of a finitely Laurent-supported family shows finite Laurent
support of the target. -/
theorem of_surjective
    {U : ℤ → Type v'} [∀ j, AddCommGroup (U j)] [∀ j, Module k (U j)]
    (hU : HasFiniteLaurentSupport k U) (f : ∀ j, U j →ₗ[k] V j)
    (hf : ∀ j, Function.Surjective (f j)) : HasFiniteLaurentSupport k V := by
  obtain ⟨s, hs⟩ := hU.exists_finset
  refine of_finset (fun j => ?_) s fun j hj => ?_
  · let _ := hU.finiteDimensional j
    exact Module.Finite.of_surjective (f j) (hf j)
  · let _ := hs j hj
    exact (hf j).subsingleton

/-- A finite product of families with finite Laurent support has finite Laurent support. -/
theorem pi {ι : Type*} [Finite ι] {W : ι → ℤ → Type v'}
    [∀ i j, AddCommGroup (W i j)] [∀ i j, Module k (W i j)]
    (h : ∀ i, HasFiniteLaurentSupport k (W i)) :
    HasFiniteLaurentSupport k (fun j ↦ ∀ i, W i j) := by
  classical
  let := Fintype.ofFinite ι
  choose s hs using fun i ↦ (h i).exists_finset
  refine of_finset (fun j ↦ ?_) (Finset.univ.biUnion s) fun j hj ↦ ?_
  · have := fun i ↦ (h i).finiteDimensional j
    infer_instance
  · have := fun i ↦ hs i j (fun hji ↦ hj (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hji⟩))
    infer_instance

/-- A coordinate family of a product with finite Laurent support has finite Laurent support. -/
theorem of_pi {ι : Type*} {W : ι → ℤ → Type v'}
    [∀ i j, AddCommGroup (W i j)] [∀ i j, Module k (W i j)]
    (h : HasFiniteLaurentSupport k (fun j ↦ ∀ i, W i j)) (i : ι) :
    HasFiniteLaurentSupport k (W i) := by
  classical
  exact h.of_injective (fun j ↦ LinearMap.single k (fun i ↦ W i j) i)
    (fun j ↦ by simpa only [LinearMap.coe_single] using
      Pi.single_injective (M := fun i ↦ W i j) i)

/-- A finite Laurent support is preserved by translating the degree index. -/
theorem reindex_add (h : HasFiniteLaurentSupport k V) (r : ℤ) :
    HasFiniteLaurentSupport k (fun j => V (j + r)) := by
  refine ⟨fun j => h.finiteDimensional (j + r), ?_⟩
  exact Function.HasFiniteSupport.fun_comp_of_injective
    (f := fun j => Module.finrank k (V j)) (g := fun j : ℤ => j + r)
    (add_left_injective r) h.finite_finrankSupport

/-- A finite Laurent support is preserved by reversing the degree index. -/
theorem reindex_neg (h : HasFiniteLaurentSupport k V) :
    HasFiniteLaurentSupport k (fun j => V (-j)) := by
  refine ⟨fun j => h.finiteDimensional (-j), ?_⟩
  exact Function.HasFiniteSupport.fun_comp_of_injective
    (f := fun j => Module.finrank k (V j)) (g := fun j : ℤ => -j)
    neg_injective h.finite_finrankSupport

end HasFiniteLaurentSupport

/-- The **graded dimension** of a finitely Laurent-supported family of vector spaces.  Its
coefficient in degree `j` is `dim_k(V j)`. -/
noncomputable def gradedDimension (h : HasFiniteLaurentSupport k V) : LaurentPolynomial ℤ :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.ofSupportFinite
    (fun j => (Module.finrank k (V j) : ℤ)) <|
      Set.Finite.subset h.finite_finrankSupport fun _ hj hzero =>
        hj (Int.ofNat_eq_zero.mpr hzero)

variable {k V}

/-- The coefficient of the graded dimension is the dimension of the corresponding piece. -/
@[simp]
theorem coeff_gradedDimension (h : HasFiniteLaurentSupport k V) (j : ℤ) :
    (gradedDimension k V h).coeff j = Module.finrank k (V j) := by
  rw [gradedDimension, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.ofSupportFinite_coe]

/-- The graded dimension of a translated family is multiplied by the Laurent monomial `T (-r)`. -/
theorem gradedDimension_reindex_add (h : HasFiniteLaurentSupport k V) (r : ℤ) :
    gradedDimension k (fun j => V (j + r)) (h.reindex_add r) =
      T (-r) * gradedDimension k V h := by
  ext j
  simp only [T, coeff_gradedDimension, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  have harg : j + r = - -r + j := by omega
  rw [harg]

/-- The support of the graded dimension is exactly the set of degrees with nonzero dimension. -/
theorem support_gradedDimension (h : HasFiniteLaurentSupport k V) :
    (gradedDimension k V h).coeff.support = h.finite_finrankSupport.toFinset := by
  ext j
  simp only [Finsupp.mem_support_iff, Set.Finite.mem_toFinset, Function.mem_support,
    coeff_gradedDimension]
  norm_cast

/-- Any finite set outside which the pieces vanish computes the graded dimension as a finite
sum.  Thus calculations do not depend on the particular support bound supplied by a caller. -/
theorem gradedDimension_eq_sum (h : HasFiniteLaurentSupport k V) (s : Finset ℤ)
    (hs : ∀ j, j ∉ s → Subsingleton (V j)) :
    gradedDimension k V h =
      ∑ j ∈ s, C (Module.finrank k (V j) : ℤ) * T j := by
  classical
  ext j
  rw [coeff_gradedDimension]
  simp only [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_sum,
    AddMonoidAlgebra.coeff_single]
  rw [sum_apply]
  by_cases hj : j ∈ s
  · simp [Finsupp.single_apply, hj]
  · let _ := hs j hj
    simp [Finsupp.single_apply, hj,
      Module.finrank_zero_of_subsingleton (R := k) (M := V j)]

/-- Pointwise equality of dimensions determines the graded dimension across division rings. -/
theorem gradedDimension_congr {k' : Type*} [DivisionRing k']
    {W : ℤ → Type v'} [∀ j, AddCommGroup (W j)] [∀ j, Module k' (W j)]
    (hV : HasFiniteLaurentSupport k V) (hW : HasFiniteLaurentSupport k' W)
    (hdim : ∀ j, Module.finrank k (V j) = Module.finrank k' (W j)) :
    gradedDimension k V hV = gradedDimension k' W hW := by
  ext j
  simp [hdim]

/-- Pointwise linear equivalences preserve graded dimension. -/
theorem gradedDimension_equiv
    {W : ℤ → Type v'} [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
    (hV : HasFiniteLaurentSupport k V) (e : ∀ j, V j ≃ₗ[k] W j) :
    gradedDimension k V hV = gradedDimension k W (hV.of_equiv e) :=
  gradedDimension_congr hV (hV.of_equiv e) fun j => LinearEquiv.finrank_eq (e j)

/-- The graded dimension vanishes exactly when every homogeneous piece is zero. -/
@[simp]
theorem gradedDimension_eq_zero_iff (h : HasFiniteLaurentSupport k V) :
    gradedDimension k V h = 0 ↔ ∀ j, Subsingleton (V j) := by
  constructor
  · intro hzero j
    let _ := h.finiteDimensional j
    rw [← Module.finrank_zero_iff (R := k) (M := V j)]
    have hc := congrArg (fun p : LaurentPolynomial ℤ => p.coeff j) hzero
    simpa using hc
  · intro hzero
    ext j
    let _ := hzero j
    simp [Module.finrank_zero_of_subsingleton (R := k) (M := V j)]

/-- Graded dimension is additive on degreewise direct sums. -/
theorem gradedDimension_prod
    {W : ℤ → Type v'} [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
    (hV : HasFiniteLaurentSupport k V) (hW : HasFiniteLaurentSupport k W) :
    gradedDimension k (fun j => V j × W j) (hV.prod hW) =
      gradedDimension k V hV + gradedDimension k W hW := by
  ext j
  let _ := hV.finiteDimensional j
  let _ := hW.finiteDimensional j
  simp [Module.finrank_prod]

/-- Graded dimension is additive on a degreewise short exact sequence. -/
theorem gradedDimension_shortExact
    {U : ℤ → Type v'} [∀ j, AddCommGroup (U j)] [∀ j, Module k (U j)]
    {W : ℤ → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
    (hU : HasFiniteLaurentSupport k U) (hW : HasFiniteLaurentSupport k W)
    (f : ∀ j, U j →ₗ[k] V j) (g : ∀ j, V j →ₗ[k] W j)
    (hinj : ∀ j, Function.Injective (f j)) (hfg : ∀ j, Function.Exact (f j) (g j))
    (hsurj : ∀ j, Function.Surjective (g j)) :
    gradedDimension k V (HasFiniteLaurentSupport.of_exact hU hW f g hfg) =
      gradedDimension k U hU + gradedDimension k W hW := by
  ext j
  simp only [coeff_gradedDimension, AddMonoidAlgebra.coeff_add, add_apply]
  let _ := hU.finiteDimensional j
  let _ := hW.finiteDimensional j
  let _ := (hfg j).moduleFinite
  have hrank := (g j).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (hsurj j), finrank_top, (hfg j).linearMap_ker_eq,
    LinearMap.finrank_range_of_inj (hinj j)] at hrank
  norm_cast
  omega

/-- The graded dimension in the **target-shift convention**: the piece indexed by `j` contributes
`dim_k(V j) q⁻ʲ`.  This is `gradedDimension` with the standard Laurent involution applied. -/
noncomputable def targetShiftGradedDimension (k : Type u) [DivisionRing k]
    (V : ℤ → Type v) [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
    (h : HasFiniteLaurentSupport k V) :
    LaurentPolynomial ℤ :=
  LaurentPolynomial.invert (gradedDimension k V h)

/-- The coefficient at exponent `j` in the target-shift graded dimension is the dimension of the
piece indexed by `-j`. -/
@[simp]
theorem coeff_targetShiftGradedDimension (h : HasFiniteLaurentSupport k V) (j : ℤ) :
    (targetShiftGradedDimension k V h).coeff j = Module.finrank k (V (-j)) := by
  simp [targetShiftGradedDimension]

/-- The target-shift dimension of a translated family is multiplied by the
Laurent monomial `T r`. -/
theorem targetShiftGradedDimension_reindex_add (h : HasFiniteLaurentSupport k V) (r : ℤ) :
    targetShiftGradedDimension k (fun j => V (j + r)) (h.reindex_add r) =
      T r * targetShiftGradedDimension k V h := by
  simp only [targetShiftGradedDimension]
  rw [gradedDimension_reindex_add h r, map_mul, invert_T, neg_neg]

/-- Reversing the degree index turns the graded dimension into the target-shift graded
dimension: both have coefficient `dim_k(V (-j))` at `qʲ`. -/
theorem gradedDimension_reindex_neg (h : HasFiniteLaurentSupport k V) :
    gradedDimension k (fun j => V (-j)) h.reindex_neg = targetShiftGradedDimension k V h := by
  ext j
  simp

/-- The support of the target-shift graded dimension is the negation of the set of degrees with
nonzero dimension. -/
theorem support_targetShiftGradedDimension (h : HasFiniteLaurentSupport k V) :
    (targetShiftGradedDimension k V h).coeff.support =
      h.finite_finrankSupport.toFinset.image fun j => -j := by
  classical
  ext j
  simp only [Finsupp.mem_support_iff, coeff_targetShiftGradedDimension, Finset.mem_image,
    Set.Finite.mem_toFinset, Function.mem_support]
  norm_cast
  constructor
  · intro hj
    exact ⟨-j, by simpa using hj, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    rw [neg_neg]
    exact hi

/-- Pointwise equality of dimensions determines the target-shift graded dimension. -/
theorem targetShiftGradedDimension_congr
    {W : ℤ → Type v'} [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
    (hV : HasFiniteLaurentSupport k V) (hW : HasFiniteLaurentSupport k W)
    (hdim : ∀ j, Module.finrank k (V j) = Module.finrank k (W j)) :
    targetShiftGradedDimension k V hV = targetShiftGradedDimension k W hW := by
  simp only [targetShiftGradedDimension]
  rw [gradedDimension_congr hV hW hdim]

/-- Pointwise linear equivalences preserve target-shift graded dimension. -/
theorem targetShiftGradedDimension_equiv
    {W : ℤ → Type v'} [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
    (hV : HasFiniteLaurentSupport k V) (e : ∀ j, V j ≃ₗ[k] W j) :
    targetShiftGradedDimension k V hV =
      targetShiftGradedDimension k W (hV.of_equiv e) :=
  targetShiftGradedDimension_congr hV (hV.of_equiv e) fun j =>
    LinearEquiv.finrank_eq (e j)

/-- The target-shift graded dimension vanishes exactly when every homogeneous piece is zero. -/
@[simp]
theorem targetShiftGradedDimension_eq_zero_iff (h : HasFiniteLaurentSupport k V) :
    targetShiftGradedDimension k V h = 0 ↔ ∀ j, Subsingleton (V j) := by
  simp [targetShiftGradedDimension]

/-- An explicit support bound computes the target-shift graded dimension as
`∑ j, dim_k(V j) q⁻ʲ`. -/
theorem targetShiftGradedDimension_eq_sum (h : HasFiniteLaurentSupport k V) (s : Finset ℤ)
    (hs : ∀ j, j ∉ s → Subsingleton (V j)) :
    targetShiftGradedDimension k V h =
      ∑ j ∈ s, C (Module.finrank k (V j) : ℤ) * T (-j) := by
  rw [targetShiftGradedDimension, gradedDimension_eq_sum h s hs, map_sum]
  exact Finset.sum_congr rfl fun j _ => by simp

/-- Target-shift graded dimension is additive on degreewise direct sums. -/
theorem targetShiftGradedDimension_prod
    {W : ℤ → Type v'} [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
    (hV : HasFiniteLaurentSupport k V) (hW : HasFiniteLaurentSupport k W) :
    targetShiftGradedDimension k (fun j => V j × W j) (hV.prod hW) =
      targetShiftGradedDimension k V hV + targetShiftGradedDimension k W hW := by
  simp only [targetShiftGradedDimension]
  rw [gradedDimension_prod hV hW, map_add]

/-- Target-shift graded dimension is additive on a degreewise short exact sequence. -/
theorem targetShiftGradedDimension_shortExact
    {U : ℤ → Type v'} [∀ j, AddCommGroup (U j)] [∀ j, Module k (U j)]
    {W : ℤ → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
    (hU : HasFiniteLaurentSupport k U) (hW : HasFiniteLaurentSupport k W)
    (f : ∀ j, U j →ₗ[k] V j) (g : ∀ j, V j →ₗ[k] W j)
    (hinj : ∀ j, Function.Injective (f j)) (hfg : ∀ j, Function.Exact (f j) (g j))
    (hsurj : ∀ j, Function.Surjective (g j)) :
    targetShiftGradedDimension k V (HasFiniteLaurentSupport.of_exact hU hW f g hfg) =
      targetShiftGradedDimension k U hU + targetShiftGradedDimension k W hW := by
  simp only [targetShiftGradedDimension]
  rw [gradedDimension_shortExact hU hW f g hinj hfg hsurj, map_add]

/-! ### The total dimension -/

/-- A family with finite Laurent support has a finite-dimensional direct sum. -/
theorem HasFiniteLaurentSupport.finiteDimensional_directSum (h : HasFiniteLaurentSupport k V) :
    FiniteDimensional k (⨁ j, V j) := by
  obtain ⟨s, hs⟩ := h.exists_finset
  have : ∀ j, Module.Finite k (V j) := h.finiteDimensional
  exact DirectSum.finite_of_subsingleton_notMem V s hs

/-- **The graded dimension at `q = 1` is the total dimension.**  Its coefficients are the
dimensions of the homogeneous pieces, so setting `q = 1` adds them up. -/
@[simp]
theorem laurentEval_one_gradedDimension (h : HasFiniteLaurentSupport k V) :
    laurentEval (1 : ℤˣ) (gradedDimension k V h) = Module.finrank k (⨁ j, V j) := by
  obtain ⟨s, hs⟩ := h.exists_finset
  have : ∀ j, Module.Finite k (V j) := h.finiteDimensional
  rw [gradedDimension_eq_sum h s hs, map_sum, finrank_directSum_eq_sum V s hs, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by simp

/-- **The target-shift graded dimension at `q = 1` is the total dimension.**  The two conventions
differ by `q ↦ q⁻¹`, which the specialization at `q = 1` does not see. -/
@[simp]
theorem laurentEval_one_targetShiftGradedDimension (h : HasFiniteLaurentSupport k V) :
    laurentEval (1 : ℤˣ) (targetShiftGradedDimension k V h) = Module.finrank k (⨁ j, V j) := by
  simp only [targetShiftGradedDimension]
  rw [laurentEval_invert, inv_one, laurentEval_one_gradedDimension]

end TauCeti
