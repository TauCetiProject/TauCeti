/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.RingTheory.FiniteType
public import TauCeti.Algebra.Cellular.Basic

/-!
# Cellular bases from straightening

Murphy's cellular basis of the type-`A` Hecke algebra has the shape
`C μ s t = d μ s * x μ * (d μ t)*`. Here `x μ` is a symmetrizer fixed by the anti-involution `*`,
and `d μ s` runs over coset representatives indexed by standard tableaux. Murphy's proof that
these elements form a cellular basis has two parts. The first is specific to the algebra: the
straightening of the permutation module `A x_μ`. The second is formal, and this file proves it
once for every algebra. The formal part runs as follows.

Let `A` be an algebra over a commutative ring `R`, with an anti-involution `ι` and a finite preorder
`Λ` of cells. Fix finite sets `M μ`, elements `x μ` fixed by `ι`, and elements `d μ s`. Write
`A(<μ)` for the span of the elements `C ν s t` with `ν < μ`. Assume:

* **straightening:** for every `a : A` and `s : M μ`,
  `a * (d μ s * x μ) ≡ ∑ u, r u • (d μ u * x μ)` modulo `A(<μ)`, for some coefficients `r`;
* the span of the `C μ s t` contains `1`;
* the number `∑ μ, |M μ| ^ 2` of the `C μ s t` is the rank `Module.finrank R A`.

Then the `C μ s t` form a cellular basis of `A` with anti-involution `ι`
(`TauCeti.CellularBasis.ofStraightening`). Linear independence is not assumed: it follows from
the count.

The straightening coefficients compute the cell representations
(`TauCeti.CellularBasis.cellRep_ofStraightening_of_sub_mem`). The Gram matrices are read off
from `x μ * (d μ t)* * d μ u * x μ ≡ r • x μ` modulo `A(<μ)`
(`TauCeti.CellularBasis.gramMatrix_ofStraightening_of_sub_mem`), which is the usual definition of
the bilinear form on Murphy's Specht modules.

## Main definitions

* `TauCeti.CellularBasis.sandwich`: the family `C μ s t = d μ s * x μ * (d μ t)*`.
* `TauCeti.CellularBasis.ofStraightening`: the cellular basis given by this family.

## Main results

* `TauCeti.CellularBasis.ofStraightening_basis`, `TauCeti.CellularBasis.lowerSpan_ofStraightening`:
  the basis vectors are the `C μ s t`, and `A(<μ)` is the span of the `C ν s t` with `ν < μ`.
* `TauCeti.CellularBasis.cellRep_ofStraightening_of_sub_mem`: the cell representation is given by
  the straightening coefficients.
* `TauCeti.CellularBasis.gramMatrix_ofStraightening_of_sub_mem`: the Gram matrix is given by the
  reduction of `x μ * (d μ t)* * d μ u * x μ` modulo `A(<μ)`.

## Implementation notes

Well-founded induction on the cells shows that each `A(<μ)` is a two-sided ideal. Right
multiplication by `(d μ t)*` then turns straightening into the cellular axiom, with coefficients
independent of `t`. The span of the `C μ s t` is a left ideal containing `1`, so it is all of `A`.
A spanning family with as many members as the rank is a basis, by the Orzech property of
commutative rings (`linearIndependent_of_top_le_span_of_card_eq_finrank`).

## References

* G. E. Murphy, *The representations of Hecke algebras of type `A_n`*, J. Algebra 173 (1995),
  97–121.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 2 and Section 3.3.
* J. J. Graham and G. I. Lehrer, *Cellular algebras*, Invent. Math. 123 (1996), 1–34,
  Definition 1.1.
-/

public section

open Module Submodule

namespace TauCeti.CellularBasis

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] {M : Λ → Type*}

variable (ι : A ≃ₐ[R] Aᵐᵒᵖ) (x : Λ → A) (d : ∀ μ, M μ → A)

/-- The **sandwich family** `C μ s t = d μ s * x μ * (d μ t)*`, where `(d μ t)*` is the image of
`d μ t` under the anti-involution `ι`. With `x μ` Murphy's Young `q`-symmetrizer and `d μ s` the
coset representatives indexed by standard tableaux, these are Murphy's basis elements. -/
def sandwich (i : Σ μ, M μ × M μ) : A :=
  d i.1 i.2.1 * x i.1 * (ι (d i.1 i.2.2)).unop

/-- The sandwich element of `μ`, `s` and `t` is `d μ s * x μ * (d μ t)*`. -/
@[simp]
theorem sandwich_apply (μ : Λ) (s t : M μ) :
    sandwich ι x d ⟨μ, s, t⟩ = d μ s * x μ * (ι (d μ t)).unop :=
  (rfl)

variable {ι x d}

/-- If `ι` squares to the identity on the `d μ t` and fixes the `x μ`, then it transposes the
sandwich family: `(C μ s t)* = C μ t s`. -/
theorem unop_apply_sandwich (hd : ∀ μ t, (ι (ι (d μ t)).unop).unop = d μ t)
    (hx : ∀ μ, (ι (x μ)).unop = x μ) (μ : Λ) (s t : M μ) :
    (ι (sandwich ι x d ⟨μ, s, t⟩)).unop = sandwich ι x d ⟨μ, t, s⟩ := by
  simp [hd, hx, mul_assoc]

/-! ### The spans of the cells -/

section Span

section Involution

variable (hd : ∀ μ t, (ι (ι (d μ t)).unop).unop = d μ t) (hx : ∀ μ, (ι (x μ)).unop = x μ)
include hd hx

/-- The span of the sandwich elements over a set of cells is stable under the anti-involution. -/
private theorem unop_apply_mem_span (P : Λ → Prop) {z : A}
    (hz : z ∈ span R (sandwich ι x d '' {i | P i.1})) :
    (ι z).unop ∈ span R (sandwich ι x d '' {i | P i.1}) := by
  refine (image_span_subset ((MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ ι.toLinearMap)
    _ _).2 ?_ ⟨z, hz, rfl⟩
  rintro _ ⟨⟨ν, s, t⟩, hν, rfl⟩
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    MulOpposite.coe_opLinearEquiv_symm_toLinearMap]
  rw [unop_apply_sandwich hd hx]
  exact subset_span ⟨⟨ν, t, s⟩, hν, rfl⟩

/-- On the span of the sandwich elements, the anti-involution squares to the identity. -/
private theorem unop_apply_unop_apply_of_mem_span (P : Λ → Prop) {z : A}
    (hz : z ∈ span R (sandwich ι x d '' {i | P i.1})) :
    (ι (ι z).unop).unop = z := by
  let f := (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ ι.toLinearMap
  refine LinearMap.eqOn_span (f := f ∘ₗ f) (g := LinearMap.id) ?_ hz
  rintro _ ⟨⟨ν, s, t⟩, -, rfl⟩
  simp only [f, LinearMap.comp_apply, LinearMap.id_apply, AlgEquiv.toLinearMap_apply,
    MulOpposite.coe_opLinearEquiv_symm_toLinearMap]
  rw [unop_apply_sandwich hd hx, unop_apply_sandwich hd hx]

/-- A span of sandwich elements that is a left ideal is also a right ideal. -/
private theorem mul_mem_span_of_forall_mul_mem (P : Λ → Prop)
    (hleft : ∀ (a z : A), z ∈ span R (sandwich ι x d '' {i | P i.1}) →
      a * z ∈ span R (sandwich ι x d '' {i | P i.1}))
    {z : A} (hz : z ∈ span R (sandwich ι x d '' {i | P i.1})) (b : A) :
    z * b ∈ span R (sandwich ι x d '' {i | P i.1}) := by
  -- Write `b = (ι b')*` and `z = (ι z')*` with `z' = (ι z)*`; then `z * b = (ι (b' * z'))*`.
  set b' := ι.symm (MulOpposite.op b)
  have hb : (ι b').unop = b := by simp [b']
  have h := unop_apply_mem_span hd hx P
    (hleft b' _ (unop_apply_mem_span hd hx P hz))
  rwa [map_mul, MulOpposite.unop_mul, unop_apply_unop_apply_of_mem_span hd hx P hz, hb] at h

end Involution

variable [Preorder Λ] [∀ μ, Fintype (M μ)]

/-- **Straightening gives the cellular axiom**, provided `A(<μ)` is a right ideal: modulo
`A(<μ)`, `a * C μ s t` is a combination of the `C μ u t` with coefficients independent of `t`. -/
private theorem mul_sandwich_sub_sum_mem {μ : Λ}
    (hright : ∀ z ∈ span R (sandwich ι x d '' {i | i.1 < μ}), ∀ b : A,
      z * b ∈ span R (sandwich ι x d '' {i | i.1 < μ}))
    {a : A} {s : M μ} {r : M μ → R}
    (hr : a * (d μ s * x μ) - ∑ u, r u • (d μ u * x μ) ∈
      span R (sandwich ι x d '' {i | i.1 < μ})) (t : M μ) :
    a * sandwich ι x d ⟨μ, s, t⟩ - ∑ u, r u • sandwich ι x d ⟨μ, u, t⟩ ∈
      span R (sandwich ι x d '' {i | i.1 < μ}) := by
  have h := hright _ hr (ι (d μ t)).unop
  simpa [sub_mul, Finset.sum_mul, smul_mul_assoc, mul_assoc] using h

/-- Straightening places a product in any submodule containing the lower and current cells. -/
private theorem mul_sandwich_mem_of_le {μ : Λ} {S : Submodule R A}
    (hle : span R (sandwich ι x d '' {i | i.1 < μ}) ≤ S)
    (hcell : ∀ u v, sandwich ι x d ⟨μ, u, v⟩ ∈ S)
    (hright : ∀ z ∈ span R (sandwich ι x d '' {i | i.1 < μ}), ∀ b : A,
      z * b ∈ span R (sandwich ι x d '' {i | i.1 < μ}))
    {a : A} {s : M μ} {r : M μ → R}
    (hr : a * (d μ s * x μ) - ∑ u, r u • (d μ u * x μ) ∈
      span R (sandwich ι x d '' {i | i.1 < μ})) (t : M μ) :
    a * sandwich ι x d ⟨μ, s, t⟩ ∈ S := by
  rw [← sub_add_cancel (a * sandwich ι x d ⟨μ, s, t⟩)
    (∑ u, r u • sandwich ι x d ⟨μ, u, t⟩)]
  exact add_mem (hle (mul_sandwich_sub_sum_mem hright hr t))
    (sum_mem fun u _ ↦ smul_mem S (r u) (hcell u t))

variable (hd : ∀ μ t, (ι (ι (d μ t)).unop).unop = d μ t) (hx : ∀ μ, (ι (x μ)).unop = x μ)
  [WellFoundedLT Λ]
  (hstraight : ∀ (a : A) (μ : Λ) (s : M μ), ∃ r : M μ → R,
    a * (d μ s * x μ) - ∑ u, r u • (d μ u * x μ) ∈ span R (sandwich ι x d '' {i | i.1 < μ}))
include hd hx hstraight

/-- Under straightening, `A(<μ)` is a left ideal. -/
private theorem mul_mem_span_sandwich_lt (μ : Λ) (a : A) {z : A}
    (hz : z ∈ span R (sandwich ι x d '' {i | i.1 < μ})) :
    a * z ∈ span R (sandwich ι x d '' {i | i.1 < μ}) := by
  -- Well-founded induction on `μ`: for `ν < μ`, `A(<ν)` is a left ideal, hence a right ideal,
  -- so straightening at `ν` places `a * C ν u v` in `A(<ν) + span {C ν w v} ⊆ A(<μ)`.
  induction μ using WellFoundedLT.induction generalizing a z with
  | _ μ ih =>
    refine ((span_le (p := (span R (sandwich ι x d '' {i | i.1 < μ})).comap
      (LinearMap.mulLeft R a))).mpr ?_) hz
    rintro _ ⟨⟨ν, u, v⟩, hν : ν < μ, rfl⟩
    obtain ⟨r, hr⟩ := hstraight a ν u
    exact mul_sandwich_mem_of_le
      (span_mono <| Set.image_mono fun _ hi ↦ lt_trans hi hν)
      (fun w v ↦ subset_span ⟨⟨ν, w, v⟩, hν, rfl⟩)
      (fun _ hw b ↦ mul_mem_span_of_forall_mul_mem hd hx (· < ν)
        (fun a _ hz ↦ ih ν hν a hz) hw b) hr v

/-- Under straightening, `A(<μ)` is a right ideal. -/
private theorem mem_span_sandwich_lt_mul (μ : Λ) {z : A}
    (hz : z ∈ span R (sandwich ι x d '' {i | i.1 < μ})) (b : A) :
    z * b ∈ span R (sandwich ι x d '' {i | i.1 < μ}) :=
  mul_mem_span_of_forall_mul_mem hd hx (· < μ)
    (fun a _ hz ↦ mul_mem_span_sandwich_lt hd hx hstraight μ a hz) hz b

/-- Straightening at a cell gives the cellular axiom once its lower span is an ideal. -/
private theorem mul_sandwich_sub_sum_mem_of_straightening {μ : Λ}
    {a : A} {s : M μ} {r : M μ → R}
    (hr : a * (d μ s * x μ) - ∑ u, r u • (d μ u * x μ) ∈
      span R (sandwich ι x d '' {i | i.1 < μ})) (t : M μ) :
    a * sandwich ι x d ⟨μ, s, t⟩ - ∑ u, r u • sandwich ι x d ⟨μ, u, t⟩ ∈
      span R (sandwich ι x d '' {i | i.1 < μ}) :=
  mul_sandwich_sub_sum_mem
    (fun _ hw b ↦ mem_span_sandwich_lt_mul hd hx hstraight μ hw b) hr t

/-- Under straightening, the span of all the sandwich elements is a left ideal. -/
private theorem mul_mem_span_range_sandwich (a : A) {z : A}
    (hz : z ∈ span R (Set.range (sandwich ι x d))) :
    a * z ∈ span R (Set.range (sandwich ι x d)) := by
  refine ((span_le (p := (span R (Set.range (sandwich ι x d))).comap
    (LinearMap.mulLeft R a))).mpr ?_) hz
  rintro _ ⟨⟨μ, s, t⟩, rfl⟩
  obtain ⟨r, hr⟩ := hstraight a μ s
  exact mul_sandwich_mem_of_le (span_mono <| Set.image_subset_range _ _)
    (fun u v ↦ subset_span ⟨⟨μ, u, v⟩, rfl⟩)
    (fun _ hw b ↦ mem_span_sandwich_lt_mul hd hx hstraight μ hw b) hr t

/-- Under straightening, the sandwich elements span `A` as soon as their span contains `1`. -/
private theorem top_le_span_range_sandwich
    (hone : (1 : A) ∈ span R (Set.range (sandwich ι x d))) :
    ⊤ ≤ span R (Set.range (sandwich ι x d)) := fun a _ ↦ by
  simpa using mul_mem_span_range_sandwich hd hx hstraight a hone

end Span

/-! ### The cellular basis -/

variable [Preorder Λ] [Fintype Λ] [∀ μ, Fintype (M μ)]

/-- **Cellular bases from straightening.** Let `ι` be an anti-involution of `A`, squaring to the
identity on the elements `d μ t` and fixing the elements `x μ`. Suppose that the sandwich elements
`C μ s t = d μ s * x μ * (d μ t)*` span a submodule containing `1`, and that there are
`∑ μ, |M μ| ^ 2 = finrank R A` of them. Suppose also that they satisfy straightening: for every
`a : A` and `s : M μ`, `a * (d μ s * x μ)` is a combination of the `d μ u * x μ` modulo the span
`A(<μ)` of the `C ν u v` with `ν < μ`. Then the `C μ s t` form a cellular basis of `A` with
anti-involution `ι`. -/
noncomputable def ofStraightening (hd : ∀ μ t, (ι (ι (d μ t)).unop).unop = d μ t)
    (hx : ∀ μ, (ι (x μ)).unop = x μ) (hone : (1 : A) ∈ span R (Set.range (sandwich ι x d)))
    (hcard : ∑ μ, Fintype.card (M μ) ^ 2 = finrank R A)
    (hstraight : ∀ (a : A) (μ : Λ) (s : M μ), ∃ r : M μ → R,
      a * (d μ s * x μ) - ∑ u, r u • (d μ u * x μ) ∈ span R (sandwich ι x d '' {i | i.1 < μ})) :
    CellularBasis R A M where
  basis := basisOfTopLeSpanOfCardEqFinrank (sandwich ι x d)
    (top_le_span_range_sandwich hd hx hstraight hone)
    (by simpa [Fintype.card_sigma, sq] using hcard)
  antiInvolution := ι
  unop_antiInvolution_basis μ s t := by
    simp only [coe_basisOfTopLeSpanOfCardEqFinrank]
    exact unop_apply_sandwich hd hx μ s t
  exists_mul_basis a μ s := by
    obtain ⟨r, hr⟩ := hstraight a μ s
    simp only [coe_basisOfTopLeSpanOfCardEqFinrank]
    exact ⟨r, mul_sandwich_sub_sum_mem_of_straightening hd hx hstraight hr⟩

section OfStraightening

variable (hd : ∀ μ t, (ι (ι (d μ t)).unop).unop = d μ t) (hx : ∀ μ, (ι (x μ)).unop = x μ)
  (hone : (1 : A) ∈ span R (Set.range (sandwich ι x d)))
  (hcard : ∑ μ, Fintype.card (M μ) ^ 2 = finrank R A)
  (hstraight : ∀ (a : A) (μ : Λ) (s : M μ), ∃ r : M μ → R,
    a * (d μ s * x μ) - ∑ u, r u • (d μ u * x μ) ∈ span R (sandwich ι x d '' {i | i.1 < μ}))

/-- The basis vectors of `ofStraightening` are the sandwich elements `C μ s t`. -/
@[simp]
theorem ofStraightening_basis :
    ⇑(ofStraightening hd hx hone hcard hstraight).basis = sandwich ι x d := by
  simp [ofStraightening]

/-- The anti-involution of `ofStraightening` is `ι`. -/
@[simp]
theorem ofStraightening_antiInvolution :
    (ofStraightening hd hx hone hcard hstraight).antiInvolution = ι :=
  (rfl)

/-- The span `A(<μ)` of `ofStraightening` is the span of the sandwich elements `C ν s t` with
`ν < μ`. -/
theorem lowerSpan_ofStraightening (μ : Λ) :
    (ofStraightening hd hx hone hcard hstraight).lowerSpan μ =
      span R (sandwich ι x d '' {i | i.1 < μ}) := by
  rw [lowerSpan_def, ofStraightening_basis]

/-- The span `A(≤μ)` of `ofStraightening` is the span of the sandwich elements `C ν s t` with
`ν ≤ μ`. -/
theorem leSpan_ofStraightening (μ : Λ) :
    (ofStraightening hd hx hone hcard hstraight).leSpan μ =
      span R (sandwich ι x d '' {i | i.1 ≤ μ}) := by
  rw [leSpan_def, ofStraightening_basis]

variable [∀ μ, DecidableEq (M μ)]

/-- **The straightening coefficients are the cell representation.** If
`a * (d μ s * x μ) ≡ ∑ u, r u • (d μ u * x μ)` modulo `A(<μ)`, then the matrix of `a` on the cell
module of `μ` has `s`-th column `r`. -/
theorem cellRep_ofStraightening_of_sub_mem {a : A} {μ : Λ} {s : M μ} {r : M μ → R}
    (hr : a * (d μ s * x μ) - ∑ u, r u • (d μ u * x μ) ∈
      span R (sandwich ι x d '' {i | i.1 < μ})) (u : M μ) :
    (ofStraightening hd hx hone hcard hstraight).cellRep μ a u s = r u := by
  have h : a * (ofStraightening hd hx hone hcard hstraight).basis ⟨μ, s, s⟩ -
      ∑ w, r w • (ofStraightening hd hx hone hcard hstraight).basis ⟨μ, w, s⟩ ∈
        (ofStraightening hd hx hone hcard hstraight).lowerSpan μ := by
    rw [lowerSpan_ofStraightening, ofStraightening_basis]
    exact mul_sandwich_sub_sum_mem_of_straightening hd hx hstraight hr s
  classical
  rw [cellRep_apply, (ofStraightening hd hx hone hcard hstraight).repr_eq_of_sub_mem_lowerSpan h]
  simp [-ofStraightening_basis, Finsupp.single_apply]

/-- **The Gram matrix from the symmetrizer.** If
`x μ * (d μ t)* * (d μ u * x μ) ≡ r • x μ` modulo `A(<μ)`, then the Gram matrix of the cell `μ` has
entry `r` at `(t, u)`. -/
theorem gramMatrix_ofStraightening_of_sub_mem {μ : Λ} {t u : M μ} {r : R}
    (hr : x μ * (ι (d μ t)).unop * (d μ u * x μ) - r • x μ ∈
      span R (sandwich ι x d '' {i | i.1 < μ})) :
    (ofStraightening hd hx hone hcard hstraight).gramMatrix μ t u = r := by
  -- `C μ t t * C μ u u - r • C μ t u` is `d μ t * (x μ (d μ t)* d μ u x μ - r x μ) * (d μ u)*`.
  have h : (ofStraightening hd hx hone hcard hstraight).basis ⟨μ, t, t⟩ *
      (ofStraightening hd hx hone hcard hstraight).basis ⟨μ, u, u⟩ -
        r • (ofStraightening hd hx hone hcard hstraight).basis ⟨μ, t, u⟩ ∈
          (ofStraightening hd hx hone hcard hstraight).lowerSpan μ := by
    rw [ofStraightening_basis, lowerSpan_ofStraightening]
    convert mem_span_sandwich_lt_mul hd hx hstraight μ
      (mul_mem_span_sandwich_lt hd hx hstraight μ (d μ t) hr) (ι (d μ u)).unop using 1
    simp only [sandwich_apply, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  -- Comparing with `C μ t t * C μ u u ≡ φ_μ(t, u) • C μ t u` leaves `(φ_μ(t, u) - r) • C μ t u`.
  have h' := sub_mem h
    ((ofStraightening hd hx hone hcard hstraight).basis_mul_basis_sub_mem μ t t u u)
  rw [sub_sub_sub_cancel_left, ← sub_smul] at h'
  have hrepr := (ofStraightening hd hx hone hcard hstraight).mem_lowerSpan_iff.1 h' ⟨μ, t, u⟩
    (lt_irrefl μ)
  simpa [-ofStraightening_basis, sub_eq_zero] using hrepr

end OfStraightening

end TauCeti.CellularBasis
