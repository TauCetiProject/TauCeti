/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme
public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Sheaf
import TauCeti.AlgebraicGeometry.Cohomology.Proper.StructureSheaf
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.ResidueFiber
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Fpqc descent for `Pic⁰` of a monoid scheme

Let `G` be a universally closed, quasi-separated monoid scheme over `S`, locally of finite type
with geometrically integral fibres. A rigidified class on `G_T = T ×_S G` lies in `Pic⁰(T)` when
its restrictions to the geometric fibres of `G_T ⟶ T` have trivial Mumford class. This depends only
on the residue fibres: the Mumford class over a field-valued point `b` of `T` is trivial exactly
when it is trivial over the residue field at the image of `b`. So membership in `Pic⁰` can be
checked after pullback along any jointly surjective family of test schemes, with no flatness
(`TauCeti.GroupScheme.mem_rigidifiedPicardZeroSubgroup_of_jointlySurjective`), and
`Pic⁰` is a subsheaf of the rigidified Picard functor for the fpqc topology as soon as the latter
is a sheaf, for instance when line bundles rigidified along the unit section have no nontrivial
automorphisms.

So a morphism from a scheme to `Pic⁰` may be constructed on an fpqc cover, if it agrees on the
overlaps.

## Main results

* `TauCeti.GroupScheme.isSheaf_rigidifiedPicardZeroFunctor_of_isSheaf_rigidifiedPicardFunctor`:
  `Pic⁰` is a sheaf, for a topology coarser than the fpqc topology, if the rigidified Picard functor
  is.
* `TauCeti.GroupScheme.isSheaf_rigidifiedPicardZeroFunctor_fpqc`: `Pic⁰` is an fpqc sheaf for a
  proper flat monoid scheme with geometrically integral fibres over a locally Noetherian base.

## References

* D. Mumford, *Abelian Varieties*, §8 and §13.
* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Theorem 9.2.5 and Section 9.5.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} (G : Over S) [MonObj G] [UniversallyClosed G.hom]
  [QuasiSeparated G.hom] [LocallyOfFiniteType G.hom] [GeometricallyIntegral G.hom]

/-- For a topology coarser than the fpqc topology, `Pic⁰` is a sheaf if the rigidified Picard
functor is one. -/
theorem isSheaf_rigidifiedPicardZeroFunctor_of_isSheaf_rigidifiedPicardFunctor
    {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ Scheme.fpqcTopology)
    (h : Presheaf.IsSheaf (J.over S)
      (rigidifiedPicardFunctor G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom))) :
    Presheaf.IsSheaf (J.over S) (rigidifiedPicardZeroFunctor G) := by
  let i := Functor.whiskerRight (rigidifiedPicardZeroFunctorι G) (forget CommGrpCat)
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommGrpCat)] at h ⊢
  -- identify `Pic⁰` with the range of its inclusion
  refine (Presheaf.isSheaf_of_iso_iff (asIso (Subfunctor.toRange i))).mpr ?_
  rw [isSheaf_iff_isSheaf_of_type] at h ⊢
  refine (Subfunctor.isSheaf_iff _ h).mpr fun T c hc ↦ ?_
  rw [GrothendieckTopology.mem_over_iff] at hc
  choose Y g hgc hg using fun t ↦
    TauCeti.AlgebraicGeometry.Scheme.exists_mem_range_of_mem_fpqcTopology (hJ _ hc) t
  let U (t : T.unop.left) : Over S := Over.mk (g t ≫ T.unop.hom)
  refine ⟨rigidifiedPicardZeroFunctor.mk G c ?_, rigidifiedPicardZeroFunctorι_app_mk G _ _⟩
  refine mem_rigidifiedPicardZeroSubgroup_of_jointlySurjective
    (fun t ↦ (Over.homMk (g t) : U t ⟶ T.unop)) (fun t ↦ ⟨t, hg t⟩) fun t ↦ ?_
  obtain ⟨d, hd⟩ := (Sieve.overEquiv_iff _ _).mp (hgc t)
  have hd' := hd.trans (rigidifiedPicardFunctor_map_apply _ _ _ _ _)
  exact hd' ▸ rigidifiedPicardZeroFunctorι_app_mem G d

/-- **`Pic⁰` is an fpqc sheaf** when line bundles rigidified along the unit section have no
nontrivial automorphisms. -/
theorem isSheaf_rigidifiedPicardZeroFunctor_fpqc_of_hasTrivialRigidifiedAutomorphisms
    (h : HasTrivialRigidifiedAutomorphisms G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)) :
    Presheaf.IsSheaf (Scheme.fpqcTopology.over S) (rigidifiedPicardZeroFunctor G) :=
  isSheaf_rigidifiedPicardZeroFunctor_of_isSheaf_rigidifiedPicardFunctor G le_rfl
    (isSheaf_rigidifiedPicardFunctor_fpqc_of_hasTrivialRigidifiedAutomorphisms _ _ _ h)

omit [UniversallyClosed G.hom] [QuasiSeparated G.hom] [LocallyOfFiniteType G.hom] in
/-- **`Pic⁰` is an fpqc sheaf** for a proper flat monoid scheme with geometrically integral fibres
over a locally Noetherian base, for instance an abelian variety over a field. -/
theorem isSheaf_rigidifiedPicardZeroFunctor_fpqc [IsLocallyNoetherian S] [IsProper G.hom]
    [Flat G.hom] :
    Presheaf.IsSheaf (Scheme.fpqcTopology.over S) (rigidifiedPicardZeroFunctor G) :=
  isSheaf_rigidifiedPicardZeroFunctor_fpqc_of_hasTrivialRigidifiedAutomorphisms G
    (hasTrivialRigidifiedAutomorphisms_of_surjective_appTop _ _ _ fun V ↦
      (G.hom.appTop_pullback_fst_bijective_of_flat_of_geometricallyReduced_of_geometricallyConnected
        V.hom).surjective)

end TauCeti.GroupScheme
