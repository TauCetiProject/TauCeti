/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Automorphism.Elliptic
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Automorphism
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Orbit

import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence

/-!
# Automorphism groups when the geometric genus is one

Let `F / k` be a function field with exact constants, let `K` be an algebraically closed algebraic
extension of `k` and let `F' = F · K`. Suppose that `F' / K` has genus one, as happens in positive
characteristic for some fields of genus at least two over an imperfect `k`. Then a group `H` of
`k`-automorphisms of `F` is finite exactly when one place of `F` (equivalently, every place) has a
finite `H`-orbit.

Every `k`-automorphism of `F` extends uniquely to a `K`-automorphism of `F'`, giving an injective
homomorphism `Aut(F / k) → Aut(F' / K)` (`AlgEquiv.constantExtensionHom`). A place `Q` of `F'`
over `P` has a finite orbit under the extended group exactly when `P` has a finite orbit
(`TauCeti.Place.finite_orbit_iff_of_constantCompositum_eq_top`). Over the algebraically closed
`K` the place `Q` is rational, and in the genus-one field `F' / K` a group of automorphisms is
finite exactly when a rational place has a finite orbit, because the translations act freely on
rational places (`TauCeti.Place.finite_iff_finite_orbit_of_genus_eq_one`).

In Rosenlicht's proof that a function field of genus at least two has finitely many automorphisms
when `F' / K` has positive genus, this is the step that disposes of the case `g(F' / K) = 1`: there
the finitely many nonsmooth points of the regular model are permuted by the automorphisms, so a
place lying under one of them has a finite orbit.

## Main results

* `TauCeti.Place.finite_iff_finite_orbit_of_genus_constantCompositum_eq_one`: a group of
  automorphisms is finite exactly when the orbit of a given place is finite.
* `TauCeti.Place.finite_algEquiv_iff_finite_orbit_of_genus_constantCompositum_eq_one`: the same for
  the whole automorphism group.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §3, p. 5.
-/

public section

namespace TauCeti.Place

open MulAction

variable {k K F F' : Type*} [Field k] [Field K] [Field F] [Field F']
  [Algebra k K] [Algebra k F] [Algebra k F'] [Algebra K F'] [Algebra F F']
  [IsScalarTower k K F'] [IsScalarTower k F F'] [Algebra.IsAlgebraic k K] [IsAlgClosed K]

/-- **Finite automorphism groups when the geometric genus is one** (Rosenlicht, §3, p. 5). Let
`F / k` be a function field with exact constants and `F' = F · K` for an algebraically closed
algebraic extension `K / k`. If `F' / K` has genus one, a group `H` of `k`-automorphisms of `F` is
finite exactly when the `H`-orbit of the place `P` is finite. -/
theorem finite_iff_finite_orbit_of_genus_constantCompositum_eq_one (P : Place k F)
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hc : constantCompositum F K F' = ⊤) (hg : genus K F' = 1) (H : Subgroup (F ≃ₐ[k] F)) :
    Finite H ↔ (orbit H P).Finite := by
  refine ⟨fun _ ↦ Set.finite_range _, fun hP ↦ ?_⟩
  have := isAlgebraic_of_constantCompositum_eq_top (k := k) hc
  have hF' := hF.of_constantCompositum_eq_top hc
  -- the extension of automorphisms to `F'`, restricted to `H`
  let ρ : H →* (F' ≃ₐ[K] F') := (AlgEquiv.constantExtensionHom hex hc).comp H.subtype
  have hρ : Function.Injective ρ :=
    (AlgEquiv.constantExtensionHom_injective hex hc).comp H.subtype_injective
  -- a place `Q` of `F'` over `P`; it is rational because `K` is algebraically closed
  obtain ⟨Q, rfl⟩ := restrict_surjective (k := k) (F := F) hF' P
  have hQ : (orbit ρ.range Q).Finite :=
    (finite_orbit_iff_of_constantCompositum_eq_top Q hF hc H ρ fun σ x ↦ by
      simp [ρ]).mpr hP
  have := (Q.finite_iff_finite_orbit_of_genus_eq_one hF' hg
    (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF') ρ.range).mpr hQ
  exact Finite.of_equiv _ (MonoidHom.ofInjective hρ).toEquiv.symm

/-- **The automorphism group when the geometric genus is one** (Rosenlicht, §3, p. 5). Let
`F / k` be a function field with exact constants and `F' = F · K` for an algebraically closed
algebraic extension `K / k`. If `F' / K` has genus one, then `F` has finitely many
`k`-automorphisms exactly when the place `P` has a finite orbit under them. -/
theorem finite_algEquiv_iff_finite_orbit_of_genus_constantCompositum_eq_one (P : Place k F)
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hc : constantCompositum F K F' = ⊤) (hg : genus K F' = 1) :
    Finite (F ≃ₐ[k] F) ↔ (orbit (F ≃ₐ[k] F) P).Finite := by
  refine ⟨fun _ ↦ Set.finite_range _, fun hP ↦ Subgroup.topEquiv.finite_iff.mp ?_⟩
  -- the orbit under the subgroup `⊤` is contained in the orbit under the whole group
  refine (P.finite_iff_finite_orbit_of_genus_constantCompositum_eq_one hF hex hc hg ⊤).mpr
    (hP.subset fun Q hQ ↦ ?_)
  obtain ⟨σ, rfl⟩ := mem_orbit_iff.mp hQ
  exact mem_orbit P σ.val

end TauCeti.Place
