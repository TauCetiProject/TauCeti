/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Stable
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals

/-!
# Dynamic subgroups of an invariant cocharacter

Let a group `W` act through `σ : W →* Aut H` on an affine group `G = Spec H` over a commutative ring
`k`. It then acts on the cocharacters `l` of `G`: on coordinate rings, `l.comp (σ w).asIso.hom.hom`
is the cocharacter `t ↦ w⁻¹ (l t)`. If `W` fixes `l`, then the dynamic subgroups `P(l)`, `Z(l)`
and `U(l)` of `G` are stable under `W`.

## Main results

* `BialgHom.pointsAction_pointsHom`: the action of `W` on the values of a cocharacter.
* `TauCeti.Cocharacter.isStable_parabolicDefiningHopfIdeal`,
  `TauCeti.Cocharacter.isStable_leviDefiningHopfIdeal` and
  `TauCeti.Cocharacter.isStable_unipotentDefiningHopfIdeal`: the dynamic subgroups `P(l)`, `Z(l)`
  and `U(l)` of an invariant cocharacter are stable.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat

namespace TauCeti.Cocharacter

variable {k : Type*} [CommRing k] {H : _root_.CommHopfAlgCat k} {W : Type*} [Group W]
  {σ : W →* Aut H}

/-- An element `w` maps the value `l(t)` of a cocharacter to the value at `t` of the cocharacter
`w ∘ l`. On coordinate rings, `w ∘ l` is the composite of `l` with the action of `w⁻¹`. -/
theorem _root_.BialgHom.pointsAction_pointsHom (l : H →ₐc[k] LaurentPolynomial k) (w : W)
    {K : Type*} [CommRing K] [Algebra k K] (t : Kˣ) :
    pointsAction σ K w (pointsHom K l t) = pointsHom K (l.comp (σ w⁻¹).asIso.hom.hom) t := by
  rw [pointsAction_apply, pointsHom_apply, pointsHom_apply, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply, map_inv]

variable {l : H →ₐc[k] LaurentPolynomial k} (hl : ∀ w, l.comp (σ w).asIso.hom.hom = l)
include hl

/-- The dynamic subgroup `P(l)` of a cocharacter `l` that `W` fixes is stable under `W`. -/
theorem isStable_parabolicDefiningHopfIdeal : (parabolicDefiningHopfIdeal l).IsStable σ :=
  HopfIdeal.isStable_iff.mpr fun w x hx ↦ by
    have h := BialgHom.parabolicDefiningHopfIdeal_eq_map_of_surjective (σ w).asIso.hom.hom
      (ConcreteCategory.bijective_of_isIso (σ w).asIso.hom).2 l
    rw [hl w] at h
    exact h ▸ HopfIdeal.mem_map_of_mem _ hx

/-- The centralizer `Z(l)` of a cocharacter `l` that `W` fixes is stable under `W`. -/
theorem isStable_leviDefiningHopfIdeal : (leviDefiningHopfIdeal l).IsStable σ :=
  HopfIdeal.isStable_iff.mpr fun w x hx ↦ by
    have h := BialgHom.leviDefiningHopfIdeal_eq_map_of_surjective (σ w).asIso.hom.hom
      (ConcreteCategory.bijective_of_isIso (σ w).asIso.hom).2 l
    rw [hl w] at h
    exact h ▸ HopfIdeal.mem_map_of_mem _ hx

/-- The dynamic unipotent subgroup `U(l)` of a cocharacter `l` that `W` fixes is stable under
`W`. -/
theorem isStable_unipotentDefiningHopfIdeal : l.unipotentDefiningHopfIdeal.IsStable σ :=
  HopfIdeal.isStable_iff.mpr fun w x hx ↦ by
    have h := BialgHom.unipotentDefiningHopfIdeal_eq_map_of_surjective (σ w).asIso.hom.hom
      (ConcreteCategory.bijective_of_isIso (σ w).asIso.hom).2 l
    rw [hl w] at h
    exact h ▸ HopfIdeal.mem_map_of_mem _ hx

end TauCeti.Cocharacter
