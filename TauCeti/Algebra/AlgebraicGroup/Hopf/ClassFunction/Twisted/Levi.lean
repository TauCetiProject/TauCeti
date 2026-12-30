/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Restriction
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Parabolic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability

/-!
# Twisted class functions and the Levi subgroup of a cocharacter

Let `σ` be an endomorphism of an affine group `G` over a commutative ring, and let `λ` be a
cocharacter of `G` with `σ ∘ λ = λ`. A twisted class function `f` of `G` for `σ` satisfies
`f(g x σ(g)⁻¹) = f(x)`. For `g = λ(T)` this says that `f` is invariant under conjugation by `λ(T)`.
So on a point `p` of the parabolic subgroup `P(λ)`, the value of `f` is its value at the limit of
`p` in the Levi subgroup `Z(λ)`. This file proves that `f` is determined by its restriction to
`Z(λ)` if the big cell `U(λ) × P(λ⁻¹)` is schematically dense in `G`. The latter holds if `G` is
smooth and connected over a field (`BialgHom.bigCellCoordinateMap_injective`).

For the proof, let `f` vanish on `Z(λ)`. Then `f` vanishes on `P(λ⁻¹)`. For points `u` of `U(λ)` and
`p` of `P(λ⁻¹)` we have
```
u (p λ(T)) σ(u)⁻¹ = F(T) λ(T),   F(T) = u p (λ(T) σ(u) λ(T)⁻¹)⁻¹.
```
The left-hand side is a twisted conjugate of a point of `P(λ⁻¹)`, so `f` vanishes there. The family
`F` extends over `T = 0` with `F(0) = u p`, because `σ(u)` is a point of `U(λ)`. Since `u p` is the
general point of the big cell, a comparison of lowest weights
(`BialgHom.injective_ofPolyPoint_mul_genericPoint`) gives `f = 0`. The argument uses neither tangent
spaces nor points over a field, and it does not need `σ` to be an automorphism.

If `λ` is a cocharacter of a diagonalizable subgroup `D(X)` that contains `Z(λ)`, it follows that
the twisted Chevalley restriction map to `D(X)` is injective.

## Main results

* `BialgHom.limit_ofConv_of_mem_twistedClassFunctions`: a twisted class function takes the same
  value at a point of `P(λ)` and at its limit.
* `BialgHom.eq_zero_of_mem_twistedClassFunctions_of_mem_leviDefiningHopfIdeal`: a twisted
  class function that vanishes on `Z(λ)` is zero.
* `BialgHom.twistedClassFunctionsRestrict_injective_of_cocharacter`: injectivity of the twisted
  Chevalley restriction map.

## References

* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, Annals of
  Mathematics 183 (2016), §7.3, for the restriction map.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1, for the subgroups `P(λ)`,
  `U(λ)`, `Z(λ)` and the big cell.
-/

public section

open TauCeti TauCeti.Cocharacter WithConv

namespace BialgHom

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] {σ : H →ₐc[R] H}

section Cocharacter

variable {l : H →ₐc[R] LaurentPolynomial R} {f : H}

/-- **A twisted class function is constant along limits.** If `σ` fixes the cocharacter `l`, then a
twisted class function takes the same value at a point of `P(l)` and at its limit in `Z(l)`. -/
theorem limit_ofConv_of_mem_twistedClassFunctions (hl : l.comp σ = l)
    (hf : f ∈ twistedClassFunctions σ) {A : Type*} [CommRing A] [Algebra R A]
    (g : parabolic A l) : (limit A l g).ofConv f = g.val.ofConv f := by
  have h := apply_mul_mul_inv_of_mem_twistedClassFunctions hf (genericPoint A l)
    (constPoint A g.val)
  rw [mapDomain_genericPoint, hl, ← conjugate_apply, constPoint_ofConv_apply] at h
  rw [limit_apply_eq_coeff_conjugate, h, LaurentPolynomial.C_apply, ite_eq_left rfl]

/-- If `σ` fixes the cocharacter `l`, then a twisted class function that vanishes on `Z(l)` vanishes
on `P(l)`. -/
theorem apply_eq_zero_of_mem_parabolic_of_mem_twistedClassFunctions (hl : l.comp σ = l)
    (hf : f ∈ twistedClassFunctions σ) (h : f ∈ leviDefiningHopfIdeal l)
    {A : Type*} [CommRing A] [Algebra R A] {g : WithConv (H →ₐ[R] A)} (hg : g ∈ parabolic A l) :
    g.ofConv f = 0 := by
  rw [← limit_ofConv_of_mem_twistedClassFunctions hl hf ⟨g, hg⟩]
  exact (l.mem_levi_iff_toIdeal_le_ker _).mp (limit_mem_levi _) h

/-- The main step, for a point `u * p` of the big cell at which no nonzero function vanishes. -/
private theorem eq_zero_of_mem_unipotent_of_mem_parabolic (hl : l.comp σ = l)
    (hf : f ∈ twistedClassFunctions σ) (h : f ∈ leviDefiningHopfIdeal l)
    {A : Type*} [CommRing A] [Algebra R A] {u p : WithConv (H →ₐ[R] A)} (hu : u ∈ unipotent A l)
    (hp : p ∈ parabolic A l.oppositeCocharacter) (hup : Function.Injective (u * p).ofConv) :
    f = 0 := by
  have hσu : σ.mapDomain u ∈ unipotent A l := hl ▸ mapDomain_mem_unipotent σ l hu
  obtain ⟨hσP, hσ1⟩ := mem_unipotent_iff.mp hσu
  -- The polynomial family `F(T) = u p (l(T) σ(u) l(T)⁻¹)⁻¹`, with `F(0) = u p`.
  let F := constPolyPoint A u * constPolyPoint A p * (extend A l ⟨_, hσP⟩)⁻¹
  have hF : evalZeroPoint A F = u * p := by
    rw [map_mul, map_mul, map_inv, evalZeroPoint_constPolyPoint, evalZeroPoint_constPolyPoint,
      ← limit_apply, hσ1, inv_one, mul_one]
  have hFl : ofPolyPoint A F * genericPoint A l =
      constPoint A u * (constPoint A p * genericPoint A l) * (σ.mapDomain (constPoint A u))⁻¹ := by
    rw [mapDomain_constPoint]
    simp [F, mul_assoc]
  refine (injective_iff_map_eq_zero _).mp
    (l.injective_ofPolyPoint_mul_genericPoint (F := F) (by rwa [hF])) f ?_
  rw [hFl, apply_mul_mul_inv_of_mem_twistedClassFunctions hf]
  refine apply_eq_zero_of_mem_parabolic_of_mem_twistedClassFunctions
    (l := l.oppositeCocharacter) (by rw [← oppositeCocharacter_comp, hl]) hf
    (by rwa [leviDefiningHopfIdeal_oppositeCocharacter])
    (mul_mem (constPoint_mem_parabolic hp) (levi_le_parabolic ?_))
  rw [levi_oppositeCocharacter]
  exact genericPoint_mem_levi l

/-- **A twisted class function that vanishes on the Levi subgroup is zero.** Let `σ` fix the
cocharacter `l`, and suppose that the big cell `U(l) × P(l⁻¹)` is schematically dense in `G`, as is
the case if `G` is smooth and connected over a field. Then a twisted class function that vanishes on
`Z(l)` is zero. -/
theorem eq_zero_of_mem_twistedClassFunctions_of_mem_leviDefiningHopfIdeal
    (hl : l.comp σ = l) (hcell : Function.Injective l.bigCellCoordinateMap)
    (hf : f ∈ twistedClassFunctions σ) (h : f ∈ leviDefiningHopfIdeal l) : f = 0 := by
  have hup := l.toConv_comp_bigCellCoordinateMap (AlgHom.id R _)
  refine eq_zero_of_mem_unipotent_of_mem_parabolic hl hf h (l.toConv_comp_mkₐ_mem_unipotent _)
    (toConv_comp_mkₐ_mem_parabolic l.oppositeCocharacter _)
    (hup.subst (motive := fun g ↦ Function.Injective g.ofConv) ?_)
  rwa [AlgHom.id_comp, ofConv_toConv]

end Cocharacter

section Restriction

variable {X : Type*} [CommGroup X] {f : X →* X} {ψ : X →* Multiplicative ℤ}
  (π : H →ₐc[R] MonoidAlgebra R X)
  (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π)

/-- **Injectivity of restriction to a diagonalizable subgroup.** Let `σ` act on `D(X)` through `f`,
and let `ψ` be a cocharacter of `D(X)` that is fixed by `f`. Suppose that `D(X)` contains the
centralizer of `ψ` in `G` and that the big cell of `ψ` is schematically dense. Then a twisted class
function of `G` is determined by its restriction to `D(X)`. -/
theorem twistedClassFunctionsRestrictFixed_injective_of_cocharacter (hψ : ψ.comp f = ψ)
    (hcell : Function.Injective (π.cocharacter ψ).bigCellCoordinateMap)
    (hZ : RingHom.ker π.toAlgHom.toRingHom ≤ (leviDefiningHopfIdeal (π.cocharacter ψ)).toIdeal) :
    Function.Injective (twistedClassFunctionsRestrictFixed π hσ) := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp ↦ Subtype.ext ?_
  refine eq_zero_of_mem_twistedClassFunctions_of_mem_leviDefiningHopfIdeal
    ((π.cocharacter_comp_of_comp_eq hσ ψ).trans (by rw [hψ])) hcell p.property
    (HopfIdeal.mem_toIdeal.mp (hZ (mem_ker_toAlgHom_toRingHom.mpr ?_)))
  rw [← mapDomain_twistedClassFunctionsRestrictFixed π hσ p, hp, MonoidAlgebra.mapDomain_zero]

/-- **Injectivity of the twisted Chevalley restriction map** to a diagonalizable subgroup `D(X)`
that contains the centralizer of one of its cocharacters `ψ`, if `σ` fixes `ψ` and the big cell of
`ψ` is schematically dense. -/
theorem twistedClassFunctionsRestrict_injective_of_cocharacter (hψ : ψ.comp f = ψ)
    (hcell : Function.Injective (π.cocharacter ψ).bigCellCoordinateMap)
    (hZ : RingHom.ker π.toAlgHom.toRingHom ≤ (leviDefiningHopfIdeal (π.cocharacter ψ)).toIdeal) :
    Function.Injective (twistedClassFunctionsRestrict π hσ) := fun _ _ hpq ↦
  twistedClassFunctionsRestrictFixed_injective_of_cocharacter π hσ hψ hcell hZ
    (by simp only [← coe_twistedClassFunctionsRestrict, hpq])

end Restriction

end BialgHom
