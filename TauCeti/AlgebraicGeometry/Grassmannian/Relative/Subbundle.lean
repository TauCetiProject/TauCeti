/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified
public import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact

/-!
# The universal subbundle on a relative Grassmannian

Let `E` be a finite locally free sheaf on a scheme `X`. The relative Grassmannian `G(k, E)` is
defined by quotients: for `g : T ⟶ X`, morphisms `T ⟶ G(k, E)` over `g` classify finite locally
free quotients `g^* E ⟶ Q` of rank `k`
(`TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified`). The kernel `K` of such a quotient
is a subbundle of `g^* E`: it is finite locally free, and so is the quotient of `g^* E` by it. If
`E` has rank `n` then `K` has rank `n - k`.

This file bundles the classified kernel as a finite locally free sheaf and computes its rank. The
other properties of the subbundle hold for the kernel when `E` is only quasi-coherent:

* it forms a short exact sequence with the classified quotient
  (`AlgebraicGeometry.Scheme.Hom.shortExact_grassmannianClassifiedKernel`);
* a morphism to `G(k, E)` is determined by its classified kernel
  (`AlgebraicGeometry.Scheme.Modules.Hom.eq_grassmannianClassifyingHom_iff_exists_iso`);
* it is the pullback of the universal one
  (`AlgebraicGeometry.Scheme.Hom.grassmannianUniversalKernelPullbackIso`, in
  `TauCeti.AlgebraicGeometry.Grassmannian.Relative.Functor`).

## Main definitions

In the namespace `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf`:

* `grassmannianClassifiedSubbundle E g f hf`: the subbundle of `g^* E` classified by a morphism
  `f : T ⟶ G(k, E)` over `g`. Its underlying sheaf is
  `AlgebraicGeometry.Scheme.Hom.grassmannianClassifiedKernel g f hf`.
* `grassmannianUniversalSubbundle E k`: the universal subbundle on `G(k, E)`.

## Main results

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_grassmannianClassifiedSubbundle_add`: the
  ranks of the classified subbundle and of the classified quotient add up to the rank of `E`.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.3 and
  Théorème 9.7.4, for the functor of quotients represented by the Grassmannian.
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

variable {X T : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)

section Classified

variable {k : ℕ} (g : T ⟶ X) (f : T ⟶ grassmannian E.obj k)
  (hf : f ≫ grassmannianToBase E.obj k = g)

-- An abbreviation, so that the inclusion and the exact sequence of the classified kernel can be
-- used with the bundled sheaf.
/-- The **subbundle of `g^* E` classified by a morphism** `f : T ⟶ G(k, E)` over `g : T ⟶ X`: the
kernel of the projection of `g^* E` onto the quotient classified by `f`, as a finite locally free
sheaf. Its inclusion into `g^* E` is
`AlgebraicGeometry.Scheme.Hom.grassmannianClassifiedKernelι g f hf`. -/
abbrev grassmannianClassifiedSubbundle : FiniteLocallyFreeSheaf T :=
  ⟨g.grassmannianClassifiedKernel f hf,
    (g.shortExact_grassmannianClassifiedKernel f hf).isFiniteLocallyFree_X₁
      (isFiniteLocallyFree_pullback g E.property) (g.grassmannianClassifiedQuotient f hf).property⟩

/-- The rank at `x` of the subbundle of `g^* E` classified by a morphism to `G(k, E)`, plus `k`, is
the rank of `E` at `g x`. -/
theorem rank_grassmannianClassifiedSubbundle_add (x : T) :
    (E.grassmannianClassifiedSubbundle g f hf).rank x + k = E.rank (g x) := by
  have hx := rank_apply_of_shortExact (E := E.grassmannianClassifiedSubbundle g f hf)
    (F := ⟨_, isFiniteLocallyFree_pullback g E.property⟩)
    (g.shortExact_grassmannianClassifiedKernel f hf) x
  rw [rank_mk_pullback_obj_apply, g.rank_grassmannianClassifiedQuotient] at hx
  exact hx.symm

end Classified

/-- The **universal subbundle** on `G(k, E)`: the kernel of the projection of `π^* E` onto the
universal quotient, for the structure morphism `π : G(k, E) ⟶ X`, as a finite locally free
sheaf. Its inclusion into `π^* E` is
`AlgebraicGeometry.Scheme.Modules.grassmannianUniversalKernelι E.obj k`. -/
abbrev grassmannianUniversalSubbundle (k : ℕ) : FiniteLocallyFreeSheaf (grassmannian E.obj k) :=
  E.grassmannianClassifiedSubbundle (grassmannianToBase E.obj k) (𝟙 _) (Category.id_comp _)

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
