/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.InformationTheory.Coding.InformationSet

import TauCeti.InformationTheory.Coding.Systematic.Basic
import TauCeti.LinearAlgebra.Span.IntegralDescent

/-!
# Subspaces of `ι → K` defined over a subfield

Let `K` be a field and `W` a subspace of the coordinate space `ι → K`. For a subfield `F` of `K`,
`W` is *defined over* `F` (`Submodule.IsDefinedOver`) if it is spanned by vectors all of whose
coordinates lie in `F`. Identifying `ι → K` with `V₀ ⊗_k K` through a `k`-basis of `V₀` indexed by
`ι`, for a subfield `k ⊆ F`, this says that `W` is the base change of an `F`-subspace of
`V₀ ⊗_k F`, that is, that `W` descends to `F`.

The main result is that a finite-dimensional `W` defined over each of a family of subfields is
defined over their intersection (`Submodule.isDefinedOver_iInf_iff`); in particular a subspace
defined over `k₁` and over `k₂` is defined over `k₁ ⊓ k₂` (`Submodule.IsDefinedOver.inf`). This
is the linear-algebra core of descent of subvarieties through intersecting fields of definition:
applied to the homogeneous pieces of the ideal of a closed subvariety, it shows that a subvariety
defined over two subfields is defined over their intersection.

The proof uses an information set `s` of `W`: a set of coordinates such that restricting to `s`
is a linear isomorphism `W ≃ (s → K)` (`TauCeti.IsInformationSet`), which exists because `W` is
finite-dimensional (`TauCeti.exists_isInformationSet`). The vectors `w_j` of `W` whose restriction
to `s` is the `j`-th standard basis vector form a basis of `W` that depends only on `W` and `s`;
for `s` the pivot columns of the reduced row echelon form, they are its rows. If `W` is defined
over `F`, a vector of `W` whose coordinates on `s` lie in `F` has all its coordinates in `F`
(`Submodule.IsDefinedOver.apply_mem_of_isInformationSet`): its restriction to `s` lies in the
`K`-span of the restrictions of vectors with coordinates in `F`, hence in their `F`-span
(`TauCeti.mem_span_of_mem_span_of_forall_apply_mem_range`), and restriction to `s` is injective
on `W`. So `W` is defined over `F` exactly when every `w_j` has coordinates in `F`
(`Submodule.isDefinedOver_iff_of_isInformationSet`), and this condition is visibly stable under
intersections of subfields.

## Main definitions

* `Submodule.IsDefinedOver W F`: `W` is spanned by vectors with all coordinates in `F`.

## Main results

* `Submodule.IsDefinedOver.apply_mem_of_isInformationSet`: if `W` is defined over `F`, a vector
  of `W` with coordinates in `F` on an information set has all its coordinates in `F`.
* `Submodule.isDefinedOver_iff_of_isInformationSet`: `W` is defined over `F` exactly when the
  basis of `W` dual to a finite information set has all coordinates in `F`.
* `Submodule.IsDefinedOver.exists_vecMul_map_eq_zero`: a subspace of dimension at most
  `#ι - k` defined over `F` is killed by `k` linear forms with coefficients in `F` whose matrix has
  an identity `k × k` submatrix.
* `Submodule.isDefinedOver_iInf_iff`, `Submodule.isDefinedOver_inf_iff`: a finite-dimensional
  subspace is defined over an intersection of subfields exactly when it is defined over each.
* `Submodule.isDefinedOver_span_singleton_iff`: a line spanned by a vector with a coordinate
  equal to `1` is defined over `F` exactly when all coordinates of that vector lie in `F`.

## References

* J. Xie and X. Yuan, *Geometric Bogomolov conjecture in arbitrary characteristics*, Lemma 3.4
  and its proof.
-/

public section

open Set
open scoped Matrix

namespace Submodule

variable {K ι : Type*} [Field K]

/-- A subspace `W` of `ι → K` is *defined over* a subfield `F` of `K` if it is spanned by vectors
all of whose coordinates lie in `F`. -/
def IsDefinedOver (W : Submodule K (ι → K)) (F : Subfield K) : Prop :=
  ∃ t ⊆ univ.pi fun _ : ι ↦ (F : Set K), span K t = W

variable {W : Submodule K (ι → K)} {F G : Subfield K}

/-- The defining property of a subspace defined over `F`: it is the span of a set of vectors with
coordinates in `F`. -/
theorem isDefinedOver_iff :
    W.IsDefinedOver F ↔ ∃ t ⊆ univ.pi fun _ : ι ↦ (F : Set K), span K t = W :=
  Iff.rfl

/-- The span of vectors with coordinates in `F` is defined over `F`. -/
theorem isDefinedOver_span {t : Set (ι → K)} (ht : t ⊆ univ.pi fun _ ↦ (F : Set K)) :
    (span K t).IsDefinedOver F :=
  ⟨t, ht, rfl⟩

/-- A subspace is defined over `F` exactly when it is spanned by its vectors with coordinates
in `F`. -/
theorem isDefinedOver_iff_span_inter_eq :
    W.IsDefinedOver F ↔ span K ((W : Set (ι → K)) ∩ univ.pi fun _ ↦ (F : Set K)) = W := by
  refine ⟨?_, fun h ↦ ⟨_, inter_subset_right, h⟩⟩
  rintro ⟨t, ht, rfl⟩
  exact le_antisymm (span_le.2 fun x hx ↦ hx.1)
    (span_mono fun x hx ↦ ⟨subset_span hx, ht hx⟩)

/-- A subspace defined over `F` is defined over every larger subfield. -/
theorem IsDefinedOver.mono (h : W.IsDefinedOver F) (hFG : F ≤ G) : W.IsDefinedOver G := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, fun x hx i _ ↦ hFG (ht hx i trivial), rfl⟩

/-- Every subspace is defined over `K` itself. -/
@[simp]
theorem isDefinedOver_top (W : Submodule K (ι → K)) : W.IsDefinedOver ⊤ :=
  ⟨W, fun _ _ _ _ ↦ Subfield.mem_top _, span_eq W⟩

/-- The zero subspace is defined over every subfield. -/
@[simp]
theorem bot_isDefinedOver (F : Subfield K) : (⊥ : Submodule K (ι → K)).IsDefinedOver F :=
  ⟨∅, empty_subset _, span_empty⟩

/-- The whole coordinate space of a finite index type is defined over every subfield, being
spanned by the standard basis. -/
@[simp]
theorem top_isDefinedOver [Finite ι] (F : Subfield K) :
    (⊤ : Submodule K (ι → K)).IsDefinedOver F := by
  classical
  refine ⟨range (Pi.basisFun K ι), ?_, (Pi.basisFun K ι).span_eq⟩
  rintro _ ⟨j, rfl⟩ i -
  by_cases h : i = j <;> simp [h, F.one_mem]

/-- The sum of two subspaces defined over `F` is defined over `F`. -/
theorem IsDefinedOver.sup {W₁ W₂ : Submodule K (ι → K)} (h₁ : W₁.IsDefinedOver F)
    (h₂ : W₂.IsDefinedOver F) : (W₁ ⊔ W₂).IsDefinedOver F := by
  obtain ⟨t₁, ht₁, rfl⟩ := h₁
  obtain ⟨t₂, ht₂, rfl⟩ := h₂
  exact ⟨t₁ ∪ t₂, union_subset ht₁ ht₂, span_union t₁ t₂⟩

/-- The `F`-span of vectors with coordinates in `F` consists of vectors with coordinates in `F`. -/
theorem span_subset_pi_of_subset_pi {t : Set (ι → K)} (ht : t ⊆ univ.pi fun _ ↦ (F : Set K)) :
    (span F t : Set (ι → K)) ⊆ univ.pi fun _ ↦ (F : Set K) := by
  intro u hu i _
  induction hu using span_induction with
  | mem x hx => exact ht hx i trivial
  | zero => exact F.zero_mem
  | add x y _ _ hx hy => exact F.add_mem hx hy
  | smul a x _ hx => exact F.mul_mem a.property hx

/-- **Rationality is detected on an information set.** If `W` is defined over `F` and `s` is an
information set of `W`, then a vector of `W` whose coordinates in `s` lie in `F` has all its
coordinates in `F`. -/
theorem IsDefinedOver.apply_mem_of_isInformationSet (h : W.IsDefinedOver F) {s : Set ι}
    (hs : TauCeti.IsInformationSet W s) {w : ι → K} (hw : w ∈ W) (hwF : ∀ i ∈ s, w i ∈ F)
    (i : ι) : w i ∈ F := by
  obtain ⟨t, ht, rfl⟩ := h
  have hrange {x : K} (hx : x ∈ F) : x ∈ (algebraMap F K).range := ⟨⟨x, hx⟩, rfl⟩
  -- Restricting to `s`, the vector `w` lies in the `F`-span of the restrictions of `t`...
  let ρ := LinearMap.funLeft K K (Subtype.val : s → ι)
  have hρ : ρ w ∈ span F (ρ '' t) := by
    refine TauCeti.mem_span_of_mem_span_of_forall_apply_mem_range ?_
      (fun j ↦ hrange (hwF j j.property)) (apply_mem_span_image_of_mem_span ρ hw)
    rintro _ ⟨x, hx, rfl⟩ j
    exact hrange (ht hx j trivial)
  -- ...so it is the restriction of a vector `u` in the `F`-span of `t`, which lies in `W`; and
  -- restriction to `s` is injective on `W`.
  rw [← LinearMap.coe_restrictScalars F, ← map_span] at hρ
  obtain ⟨u, hu, hρu⟩ := mem_map.1 hρ
  obtain rfl : u = w := congrArg Subtype.val <|
    hs.ext (x := ⟨u, span_le_restrictScalars F K t hu⟩) (y := ⟨w, hw⟩) fun j ↦ by
      simpa [ρ, LinearMap.funLeft_apply] using congrFun hρu j
  exact span_subset_pi_of_subset_pi ht hu i trivial

/-- **The field of definition is read off a reduced basis.** Let `s` be a finite information set
of `W`. Then `W` is defined over `F` exactly when each vector of `W` whose restriction to `s` is a
standard basis vector has all its coordinates in `F`. -/
theorem isDefinedOver_iff_of_isInformationSet [DecidableEq ι] {s : Set ι} [Finite s]
    (hs : TauCeti.IsInformationSet W s) :
    W.IsDefinedOver F ↔ ∀ (j : s) (i : ι), (hs.equiv.symm (Pi.single j 1) : ι → K) i ∈ F := by
  classical
  refine ⟨fun h j ↦ h.apply_mem_of_isInformationSet hs (hs.equiv.symm _).property fun i hi ↦ ?_,
    fun h ↦ ?_⟩
  · rw [TauCeti.IsInformationSet.equiv_symm_apply hs _ ⟨i, hi⟩]
    by_cases h : (⟨i, hi⟩ : s) = j <;> simp [h, F.one_mem]
  · -- The vectors `w_j` form the basis `hs.basis` of `W` dual to the information set `s`.
    refine ⟨range fun j ↦ (hs.basis j : ι → K), ?_, ?_⟩
    · rintro _ ⟨j, rfl⟩ i -
      simpa [hs.basis_apply] using h j i
    · rw [range_comp' Subtype.val hs.basis, ← W.coe_subtype, span_image, hs.basis.span_eq,
        map_subtype_top]

/-- **Linear forms cutting out a rational subspace.** Let `W` be defined over `F`. If
`k + dim W ≤ #ι`, then `W` is killed by the `k` linear forms given by the columns of a matrix `B`
with entries in `F` that has the identity as a `k × k` submatrix. -/
theorem IsDefinedOver.exists_vecMul_map_eq_zero [Fintype ι] (hW : W.IsDefinedOver F) {k : ℕ}
    (hk : k + Module.finrank K W ≤ Fintype.card ι) :
    ∃ (B : Matrix ι (Fin k) F) (g : Fin k → ι), B.submatrix g id = 1 ∧
      ∀ y ∈ W, y ᵥ* B.map (algebraMap F K) = 0 := by
  classical
  -- The systematic parity-check matrix `H` for an information set `s` of `W` has entries in `F`.
  obtain ⟨s, hsf, hs⟩ := TauCeti.exists_isInformationSet W
  have := hsf.to_subtype
  have hw := (isDefinedOver_iff_of_isInformationSet hs).1 hW
  have hF (r : ↥sᶜ) (l : ι) : hs.parityCheckMatrix r l ∈ F := by
    by_cases hl : l ∈ s
    · rw [hs.parityCheckMatrix_apply r ⟨l, hl⟩, hs.generatorMatrix_apply]
      exact F.neg_mem (hw _ _)
    · rw [hs.parityCheckMatrix_apply_compl r ⟨l, hl⟩, Matrix.one_apply]
      split_ifs <;> simp [F.one_mem]
  have hcard : Fintype.card s = Module.finrank K W := by
    rw [Set.fintypeCard_eq_ncard, hs.ncard_eq_finrank]
  obtain ⟨g⟩ : Nonempty (Fin k ↪ ↥sᶜ) := by
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin, Fintype.card_compl_set]
    omega
  -- Take `k` of its rows.
  refine ⟨.of fun l i ↦ ⟨hs.parityCheckMatrix (g i) l, hF _ _⟩, fun i ↦ g i, ?_, fun y hy ↦ ?_⟩
  · ext i j
    simp [Matrix.one_apply, g.injective.eq_iff, eq_comm, apply_ite]
  · rw [← hs.checkedBy_parityCheckMatrix, Matrix.mem_checkedBy_iff] at hy
    have hB : (Matrix.of fun l i ↦ (⟨hs.parityCheckMatrix (g i) l, hF _ _⟩ : F)).map
        (algebraMap F K) = (hs.parityCheckMatrix.submatrix g (Equiv.refl ι))ᵀ := by
      ext l i
      simp [Subfield.algebraMap_ofSubfield]
    rw [hB, Matrix.vecMul_transpose, Matrix.submatrix_mulVec_equiv, Equiv.refl_symm,
      Equiv.coe_refl, Function.comp_id, hy, Pi.zero_comp]

/-- **Descent through an intersection of subfields.** A finite-dimensional subspace of `ι → K` is
defined over the intersection of a family of subfields exactly when it is defined over each of
them. -/
@[simp]
theorem isDefinedOver_iInf_iff [FiniteDimensional K W] {κ : Sort*} {k : κ → Subfield K} :
    W.IsDefinedOver (⨅ t, k t) ↔ ∀ t, W.IsDefinedOver (k t) := by
  classical
  refine ⟨fun h t ↦ h.mono (iInf_le k t), fun h ↦ ?_⟩
  obtain ⟨s, hsf, hs⟩ := TauCeti.exists_isInformationSet W
  have := hsf.to_subtype
  simp_rw [isDefinedOver_iff_of_isInformationSet hs, Subfield.mem_iInf] at h ⊢
  exact fun j i t ↦ h t j i

/-- A finite-dimensional subspace of `ι → K` is defined over `F ⊓ G` exactly when it is defined
over `F` and over `G`. -/
@[simp]
theorem isDefinedOver_inf_iff [FiniteDimensional K W] :
    W.IsDefinedOver (F ⊓ G) ↔ W.IsDefinedOver F ∧ W.IsDefinedOver G := by
  rw [inf_eq_iInf, isDefinedOver_iInf_iff]
  simp [and_comm]

/-- **Descent through intersecting fields.** A finite-dimensional subspace of `ι → K` defined
over `F` and over `G` is defined over `F ⊓ G`. -/
theorem IsDefinedOver.inf [FiniteDimensional K W] (hF : W.IsDefinedOver F)
    (hG : W.IsDefinedOver G) : W.IsDefinedOver (F ⊓ G) :=
  isDefinedOver_inf_iff.2 ⟨hF, hG⟩

/-- The line spanned by a vector `v` with `v i₀ = 1` is defined over `F` exactly when every
coordinate of `v` lies in `F`. For instance the line spanned by `(1, a)` in `K²` is defined over
`F` exactly when `a ∈ F`. -/
theorem isDefinedOver_span_singleton_iff {v : ι → K} {i₀ : ι} (hv : v i₀ = 1) :
    (K ∙ v).IsDefinedOver F ↔ ∀ i, v i ∈ F := by
  refine ⟨fun h ↦ ?_, fun h ↦ isDefinedOver_span fun _ hx i _ ↦ (mem_singleton_iff.1 hx) ▸ h i⟩
  obtain ⟨t, ht, hspan⟩ := h
  -- Some vector of `t` is nonzero, since `t` spans the line through `v ≠ 0`.
  obtain ⟨x, hxt, hx0⟩ : ∃ x ∈ t, x ≠ 0 := by
    by_contra! H
    have hv0 : v ∈ span K t := hspan ▸ mem_span_singleton_self v
    rw [span_eq_bot.2 H, mem_bot] at hv0
    simp [hv0] at hv
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 (hspan ▸ subset_span hxt : x ∈ K ∙ v)
  -- Writing `x = c • v`, the scalar `c = x i₀` is a nonzero element of `F`.
  have hc : c ∈ F := by simpa [hv] using ht hxt i₀ trivial
  have hc0 : c ≠ 0 := by rintro rfl; simp at hx0
  intro i
  have hi := F.mul_mem (F.inv_mem hc) (ht hxt i trivial)
  rwa [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hc0] at hi

end Submodule
