/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Colon
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Normal
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Topology.Irreducible

/-!
# Residual closed subschemes

Let `X` be a scheme and `I` an ideal sheaf on `X`. The colon ideal sheaf `(0 : I)` defines the
closed subscheme residual to `V(I)` in `X`. If `X` is reduced, the residual subscheme is the closure
of the complement of `V(I)`, with its reduced structure (`Scheme.IdealSheafData.bot_colon`). So two
closed subsets `Z` and `W` of a reduced scheme with `W = closure Zᶜ` and `Z = closure Wᶜ` have
ideals each of which is the residual of the other. The standard example is an irreducible component
`Z` of a reduced Noetherian scheme: here `closure Zᶜ` is the union of the other irreducible
components (`Set.Finite.closure_compl_of_mem_irreducibleComponents`).

## Main results

* `TauCeti.AlgebraicGeometry.bot_colon_vanishingIdeal_closure_compl_of_mem_irreducibleComponents`:
  on a reduced locally Noetherian scheme, an irreducible component is residual to the closure of its
  complement.
* `AlgebraicGeometry.Scheme.IdealSheafData.notMem_smoothLocus_of_annihilator_stalkIdeal_eq` and
  `AlgebraicGeometry.Scheme.IdealSheafData.notMem_smoothLocus_of_mem_support`: in a scheme locally
  of finite presentation over a scheme `S`, a common point of two closed subschemes residual to each
  other there is not smooth over `S`, if it lies over a normal point of `S`.

## References

* The Stacks Project, Section 53.23,
  [Tag 0E3G](https://stacks.math.columbia.edu/tag/0E3G), where the closure of the complement of an
  irreducible component of a nodal curve is used in contracting it.
-/

public section

open TopologicalSpace AlgebraicGeometry AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

open CategoryTheory

variable {X : Scheme.{u}}

/-- **Residual closed subschemes meet in singular points.** Let `f : X ⟶ S` be locally of finite
presentation, and let `x` be a point at which the ideals of two closed subschemes `V(I)` and `V(J)`
are the annihilators of each other. If `x` lies on both, and the local ring of `S` at `f x` is an
integrally closed domain, for instance because `S` is the spectrum of a field, then `f` is not
smooth at `x`. -/
theorem notMem_smoothLocus_of_annihilator_stalkIdeal_eq (I : X.IdealSheafData)
    {J : X.IdealSheafData} {S : Scheme.{u}} {f : X ⟶ S} [LocallyOfFinitePresentation f] {x : X}
    (hI : (I.stalkIdeal x).annihilator = J.stalkIdeal x)
    (hJ : (J.stalkIdeal x).annihilator = I.stalkIdeal x)
    (hxI : x ∈ I.support) (hxJ : x ∈ J.support)
    (hfx : IsDomain (S.presheaf.stalk (f x)) ∧ IsIntegrallyClosed (S.presheaf.stalk (f x))) :
    x ∉ f.smoothLocus := fun hx ↦ by
  rw [mem_support_iff_stalkIdeal_ne_top] at hxI hxJ
  -- the local ring at a smooth point is a domain, so one of the ideals is zero there
  have := (f.isDomain_and_isIntegrallyClosed_stalk_of_mem_smoothLocus hx hfx).1
  have h : I.stalkIdeal x * J.stalkIdeal x = ⊥ := by rw [← hI, Submodule.mul_annihilator]
  rcases Ideal.mul_eq_bot.mp h with h | h
  · exact hxJ (by rw [← hI, h, Submodule.annihilator_bot])
  · exact hxI (by rw [← hJ, h, Submodule.annihilator_bot])

/-- Let `f : X ⟶ S` be locally of finite presentation, and let `I` and `J` be ideal sheaves on `X`
with `J = (0 : I)` and `I = (0 : J)`, such that `V(I) ⟶ X` and `V(J) ⟶ X` are locally of finite
presentation, as they always are if `S` is locally Noetherian. Then `f` is not smooth at a point `x`
which lies on both `V(I)` and `V(J)`, if the local ring of `S` at `f x` is an integrally closed
domain. -/
theorem notMem_smoothLocus_of_mem_support (I : X.IdealSheafData) {J : X.IdealSheafData}
    [LocallyOfFinitePresentation I.subschemeι] [LocallyOfFinitePresentation J.subschemeι]
    {S : Scheme.{u}} {f : X ⟶ S} [LocallyOfFinitePresentation f]
    (hI : (⊥ : X.IdealSheafData).colon I = J) (hJ : (⊥ : X.IdealSheafData).colon J = I) {x : X}
    (hxI : x ∈ I.support) (hxJ : x ∈ J.support)
    (hfx : IsDomain (S.presheaf.stalk (f x)) ∧ IsIntegrallyClosed (S.presheaf.stalk (f x))) :
    x ∉ f.smoothLocus :=
  I.notMem_smoothLocus_of_annihilator_stalkIdeal_eq (by rw [← hI]; simp) (by rw [← hJ]; simp)
    hxI hxJ hfx

end AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}}

/-- Let `Z` be an irreducible component of a reduced locally Noetherian scheme. Then `Z` is in turn
residual to the closure of its complement. By `TopologicalSpace.Closeds.bot_colon_vanishingIdeal`
this closure is residual to `Z`, so the two form a pair of closed subschemes residual to each
other. -/
theorem bot_colon_vanishingIdeal_closure_compl_of_mem_irreducibleComponents [IsReduced X]
    [IsLocallyNoetherian X] {Z : Closeds X} (hZ : (Z : Set X) ∈ irreducibleComponents X) :
    (⊥ : X.IdealSheafData).colon (vanishingIdeal (Closeds.closure (Z : Set X)ᶜ)) =
      vanishingIdeal Z := by
  rw [Set.bot_colon_vanishingIdeal_closure_compl]
  refine congrArg _ (Closeds.ext ?_)
  rw [Closeds.coe_closure]
  exact closure_interior_of_mem_irreducibleComponents hZ
    (nonempty_interior_of_mem_irreducibleComponents hZ)

end TauCeti.AlgebraicGeometry
