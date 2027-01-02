/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Coordinate
import TauCeti.Algebra.Group.Semiconj

/-!
# Positive elements and dominant cocharacters

Let `R` be a ring separated for the powers of an element `ϖ` which is invertible in an extension `K`
of `R`, for instance a discrete valuation ring with uniformizer `ϖ` and fraction field `K`. Let `λ`
be a cocharacter of an affine group `G` over `R` whose centralizer `Z(λ)` is commutative. In the
Cartan decomposition `G(K) = G(R) Z(λ)⁺ G(R)` the middle factor is a positive element: conjugation
by it contracts `U(λ)(R)` and expands `U(-λ)(R)`. This file shows that if the value `ν(ϖ)` of a
cocharacter `ν` of `Z(λ)` is positive, then `ν` is dominant: `P(λ)` is contained in `P(ν)`, and
`P(-λ)` in `P(-ν)`. The converse is not proved here. If `P(λ)` is a Borel subgroup, the dominant
cocharacters are those in the closed Weyl chamber attached to `P(λ)`.

The group `G` must have enough integral points for this: the hypothesis is that a function on `U(λ)`
which vanishes on `U(λ)(R)` is zero, and the same for `U(-λ)`. If `ν(ϖ)` is positive, all the
conjugates `ν(ϖ)ʲ g ν(ϖ)⁻ʲ` of a point `g` of `U(λ)(R)` are integral, so `g` lies in `P(ν)`
(`TauCeti.Cocharacter.mem_parabolic_of_forall_pow`). By the density of these points,
`U(λ) ≤ P(ν)`.

## Main results

* `TauCeti.Cocharacter.parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal_of_forall_conj_mem_range`:
  the criterion for `U(l) ≤ P(m)`.
* `TauCeti.Cocharacter.parabolicDefiningHopfIdeal_le_and_oppositeCocharacter_le_of_mem_positiveSubmonoid`:
  if `m(ϖ)` is positive for `l`, then `P(l) ≤ P(m)` and `P(-l) ≤ P(-m)`.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local I*, Publ. Math. IHÉS 41 (1972),
  Proposition 4.4.3.
* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), §3.3.
-/

public section

open TauCeti.Cocharacter WithConv

namespace TauCeti.Cocharacter

variable {R K H : Type*} [CommRing R] [CommRing K] [Algebra R K] [FaithfulSMul R K] [CommRing H]
  [HopfAlgebra R H] {l m : H →ₐc[R] LaurentPolynomial R}

/-- **Dominance on the unipotent subgroup.** Let `R` be separated for the powers of `ϖ`, let `ϖ` be
invertible in an extension `K` of `R`, and let `l` and `m` be cocharacters of an affine group `G`
over `R` such that `m(ϖ)` lies in `P(l)(K)`. Suppose that only the functions in the ideal of `U(l)`
vanish on `U(l)(R)`. If conjugation by `m(ϖ)` maps `U(l)(R)` into `G(R)`, then `U(l)` is contained
in `P(m)`. -/
theorem parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal_of_forall_conj_mem_range
    {ϖ : R} [IsHausdorff (Ideal.span {ϖ}) R] {u : Kˣ} (hu : algebraMap R K ϖ = u)
    (hm : pointsHom K m u ∈ parabolic K l)
    (hdens : ∀ x : H, (∀ g ∈ unipotent R l, g.ofConv x = 0) → x ∈ l.unipotentDefiningHopfIdeal)
    (h : ∀ g ∈ (AlgHom.mapValue (H := H) (Algebra.ofId R K)).range ⊓ unipotent K l,
      pointsHom K m u * g * (pointsHom K m u)⁻¹ ∈
        (AlgHom.mapValue (H := H) (Algebra.ofId R K)).range) :
    parabolicDefiningHopfIdeal m ≤ l.unipotentDefiningHopfIdeal := by
  have hK := FaithfulSMul.algebraMap_injective R K
  refine fun x hx ↦ hdens x fun g hg ↦ hK ?_
  have hP := mem_parabolic_of_forall_pow (l := m) hu fun j ↦ by
    rw [map_pow]
    let S := (AlgHom.mapValue (H := H) (Algebra.ofId R K)).range ⊓ unipotent K l
    exact (Set.pow_mul_mul_inv_mem_of_forall (s := (S : Set (WithConv (H →ₐ[R] K))))
      (fun y hy ↦ ⟨h y hy, conj_mem_unipotent hm hy.2⟩) j _
      ⟨⟨g, rfl⟩, (mapValue_mem_unipotent_iff (φ := Algebra.ofId R K) hK).mpr hg⟩).1
  simpa [RingHom.mem_ker] using
    (m.mem_parabolic_iff_toIdeal_le_ker _).mp hP (HopfIdeal.mem_toIdeal.mpr hx)

/-- **Positive values of a cocharacter are values of a dominant cocharacter.** Let `R` be separated
for the powers of `ϖ`, and let `ϖ` be invertible in an extension `K` of `R`. Let `l` be a
cocharacter of an affine group `G` over `R` whose centralizer `Z(l)` is commutative, and suppose
that only the functions in the ideals of `U(l)` and `U(-l)` vanish on `U(l)(R)` and `U(-l)(R)`. Let
`m` be a cocharacter of `G`. If `m(ϖ)` is a positive element of `Z(l)(K)`, that is, if conjugation
by `m(ϖ)` maps `U(l)(R)` into itself and conjugation by `m(ϖ)⁻¹` maps `U(-l)(R)` into itself, then
`P(l) ≤ P(m)` and `P(-l) ≤ P(-m)`. -/
theorem parabolicDefiningHopfIdeal_le_and_oppositeCocharacter_le_of_mem_positiveSubmonoid
    [Coalgebra.IsCocomm R (H ⧸ (leviDefiningHopfIdeal l).toIdeal)]
    {ϖ : R} [IsHausdorff (Ideal.span {ϖ}) R] {u : Kˣ} (hu : algebraMap R K ϖ = u)
    (hdens : ∀ x : H, (∀ g ∈ unipotent R l, g.ofConv x = 0) → x ∈ l.unipotentDefiningHopfIdeal)
    (hdens' : ∀ x : H, (∀ g ∈ unipotent R l.oppositeCocharacter, g.ofConv x = 0) →
      x ∈ l.oppositeCocharacter.unipotentDefiningHopfIdeal)
    {z : levi K l} (hz : z = pointsHom K m u)
    (hpos : z ∈ (AlgHom.mapValue (H := H) (Algebra.ofId R K)).range.positiveSubmonoid
      (unipotent K l) (unipotent K l.oppositeCocharacter) (levi K l).subtype) :
    parabolicDefiningHopfIdeal m ≤ parabolicDefiningHopfIdeal l ∧
      parabolicDefiningHopfIdeal m.oppositeCocharacter ≤
        parabolicDefiningHopfIdeal l.oppositeCocharacter := by
  rw [Subgroup.mem_positiveSubmonoid_iff, Subgroup.subtype_apply, hz] at hpos
  have hzl : pointsHom K m u ∈ levi K l := hz ▸ z.property
  have hm := (toIdeal_le_ker_pointsHom_iff hu).mp ((l.mem_levi_iff_toIdeal_le_ker _).mp hzl)
  have hle : leviDefiningHopfIdeal m ≤ leviDefiningHopfIdeal l :=
    BialgHom.leviDefiningHopfIdeal_le_of_le_ker hm
  constructor
  · refine BialgHom.le_parabolicDefiningHopfIdeal_iff.mpr
      ⟨(parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal m).trans hle, ?_⟩
    exact parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal_of_forall_conj_mem_range hu
      (levi_le_parabolic hzl) hdens fun g hg ↦ (hpos.1 g hg).1
  · refine BialgHom.le_parabolicDefiningHopfIdeal_iff.mpr
      ⟨(parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _).trans (by simpa using hle), ?_⟩
    refine parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal_of_forall_conj_mem_range hu
      ?_ hdens' fun g hg ↦ ?_
    · rw [pointsHom_oppositeCocharacter, map_inv]
      exact levi_le_parabolic (by simpa using inv_mem hzl)
    · rw [pointsHom_oppositeCocharacter, map_inv, inv_inv]
      exact (hpos.2 g hg).1

end TauCeti.Cocharacter
