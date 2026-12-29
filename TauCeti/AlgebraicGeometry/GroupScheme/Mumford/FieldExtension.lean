/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.BaseChange
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Kernel
public import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# The Mumford correspondence under extension of the base field

Let `G` be a monoid scheme over a field `K` that is universally closed, locally of finite type
and geometrically integral, for instance an abelian variety, and let
`s : S' ⟶ Spec K` be a morphism from a nonempty scheme, for instance `Spec L ⟶ Spec K` for a
field extension `L / K`. A line-bundle class `c` on `G` has trivial normalized Mumford class
exactly when its pullback to the base change `G_{S'}` does, both for the base change
`S' ×_K G` with the monoid structure `baseChangeMonObj`
(`TauCeti.GroupScheme.mumfordClass_mk_pullback_snd_eq_one_iff`) and for the base change
`(Over.pullback s).obj G = G ×_K S'` (`TauCeti.GroupScheme.mumfordClass_pullback_fst_eq_one_iff`).
So the kernel `Pic⁰` of the Mumford correspondence descends: `c ∈ Pic⁰(G)` if and only if
`c_{S'} ∈ Pic⁰(G_{S'})`, and the base-change map of the quotient
`MumfordQuotient G = Pic(G) / Pic⁰(G)` is injective
(`TauCeti.GroupScheme.MumfordQuotient.baseChange_injective`). For an abelian variety this is the
injectivity of `NS(A) → NS(A_L)`.

Universal closedness is used through the descent of line bundles on the integral scheme
`G ×_K G` (`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_injective`), which fails without
it: the affine real conic `x² + y² = 1` has a nontrivial line bundle that becomes trivial over
`ℂ`.

## References

* D. Mumford, *Abelian Varieties*, §8, the definition of `Pic⁰`, and §13 (`Pic⁰` commutes with
  extension of the base field).
* J. S. Milne, *Abelian Varieties* (2008), I, §8 and Remark 8.2.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonObj
open TauCeti.AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

attribute [local instance] baseChangeMonObj

section Field

open scoped CategoryTheory.Obj

variable {K : Type u} [Field K] {G : Over (Spec (.of K))} [MonObj G] [UniversallyClosed G.hom]
  [LocallyOfFiniteType G.hom] [GeometricallyIntegral G.hom]

/-- **`Pic⁰` descends along base change over a field.** For a universally closed, geometrically
integral monoid scheme `G` locally of finite type over a field `K` and a morphism `s : S' ⟶ Spec K` from a nonempty scheme, a line-bundle class on `G` has trivial
Mumford class exactly when its pullback to the base change `S' ×_K G` does. -/
theorem mumfordClass_mk_pullback_snd_eq_one_iff {S' : Scheme.{u}} (s : S' ⟶ Spec (.of K))
    [Nonempty S'] {c : LineBundleClass G.left} :
    mumfordClass (Over.mk (pullback.fst s G.hom))
        (LineBundleClass.pullback (pullback.snd s G.hom) c) = 1 ↔ mumfordClass G c = 1 := by
  -- `G` is locally Noetherian, hence quasi-separated over `K`.
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : IsIntegral (pullback G.hom G.hom) :=
    have : GeometricallyIntegral (pullback.fst G.hom G.hom ≫ G.hom) :=
      GeometricallyIntegral.pullback_fst_comp G.hom G.hom
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.fst G.hom G.hom ≫ G.hom)
  have h := IsPullback.of_hasPullback s G.hom
  rw [← pullback_map_mumfordClass (H := Over.mk (pullback.fst s G.hom)) s (pullback.snd s G.hom)
    pullback.condition (baseChangeMonObj_one_left_snd s) (baseChangeMonObj_mul_left_snd s) c]
  exact (LineBundleClass.pullback_injective (IsPullback.pullback_map h h).flip).eq_iff'
    (LineBundleClass.pullback_one _)

/-- **`Pic⁰` descends along base change over a field**, for the base change
`(Over.pullback s).obj G = G ×_K S'`. -/
theorem mumfordClass_pullback_fst_eq_one_iff {S' : Scheme.{u}} (s : S' ⟶ Spec (.of K))
    [Nonempty S'] {c : LineBundleClass G.left} :
    mumfordClass ((Over.pullback s).obj G) (LineBundleClass.pullback (pullback.fst G.hom s) c) =
      1 ↔ mumfordClass G c = 1 := by
  rw [← mumfordClass_pullback_pullbackSymmetry_hom_eq_one_iff, LineBundleClass.pullback_comp,
    pullbackSymmetry_hom_comp_fst]
  exact mumfordClass_mk_pullback_snd_eq_one_iff s

/-- **The quotient of the Picard group by `Pic⁰` injects under base change over a field.** For a
universally closed, geometrically integral monoid scheme `G` locally of finite type over `K` and a nonempty `K`-scheme `S'`, the base-change map
`Pic(G) / Pic⁰(G) → Pic(G_{S'}) / Pic⁰(G_{S'})` is injective. For an abelian variety and a field
extension this is the injectivity of `NS(A) → NS(A_L)`. -/
theorem MumfordQuotient.baseChange_injective {S' : Scheme.{u}} (s : S' ⟶ Spec (.of K))
    [Nonempty S'] : Function.Injective (MumfordQuotient.baseChange (G := G) s) :=
  (MumfordQuotient.injective_iff_map_mk_eq_one _).mpr fun c hc ↦ by
    rwa [MumfordQuotient.baseChange_mk, MumfordQuotient.mk_eq_one_iff, MonoidHom.mem_ker,
      mumfordClass_mk_pullback_snd_eq_one_iff] at hc

end Field

end TauCeti.GroupScheme
