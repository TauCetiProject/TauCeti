/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact

/-!
# Recognizing the kernel of a homomorphism on points

Let `p : G → Q` and `i : N → G` be homomorphisms of affine group schemes over a commutative ring
`R`. If for every commutative `R`-algebra `A` the sequence `1 → N(A) → G(A) → Q(A)` is exact, then
`i` identifies `N` with the scheme-theoretic kernel of `p`. Algebras in the universe of `R` are
enough. If moreover `p` is faithfully flat, then `1 → N → G → Q → 1` is a short exact sequence of
affine group schemes.

## Main declarations

* `TauCeti.CommHopfAlgCat.isIso_of_bijective_mapDomain`: a coordinate morphism which is bijective on
  points is an isomorphism.
* `TauCeti.CommHopfAlgCat.mapDomain_mapDomain_mkQuotient_kernelHopfIdeal`: the points of the kernel
  map to the identity.
* `TauCeti.CommHopfAlgCat.kernelIsoOfPoints`: the isomorphism of `N` with the kernel of `p`, in
  coordinates.
* `TauCeti.CommHopfAlgCat.mkQuotient_comp_kernelIsoOfPoints_hom`: it is compatible with the maps to
  `G`.
* `TauCeti.CommHopfAlgCat.isShortExact_of_points`: the short exact sequence.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 5, for kernels and exact sequences.
-/

public section

open CategoryTheory WithConv _root_.CommHopfAlgCat

namespace TauCeti.CommHopfAlgCat

universe u w

variable {R : Type u} [CommRing R] {Q G N : _root_.CommHopfAlgCat.{u} R} (p : Q ⟶ G) (i : G ⟶ N)

/-- A coordinate morphism which is bijective on points is an isomorphism. This is
`TauCeti.CommHopfAlgCat.isIso_of_bijective_points` with the map on points written as
`BialgHom.mapDomain`. -/
theorem isIso_of_bijective_mapDomain
    (hp : ∀ (A : Type u) [CommRing A] [Algebra R A],
      Function.Bijective (BialgHom.mapDomain (A := A) p.hom)) : IsIso p :=
  isIso_of_bijective_points p fun A _ _ ↦
    (funext fun x ↦ BialgHom.mapDomain_apply p.hom x :
      ⇑(BialgHom.mapDomain (A := A) p.hom) = _) ▸ hp A

/-- The points of the kernel of `p` map to the identity. -/
theorem mapDomain_mapDomain_mkQuotient_kernelHopfIdeal {A : Type w} [CommRing A] [Algebra R A]
    (y : WithConv (quotient G (kernelHopfIdeal p) →ₐ[R] A)) :
    BialgHom.mapDomain p.hom (BialgHom.mapDomain (mkQuotient G (kernelHopfIdeal p)).hom y) = 1 :=
  congrFun (coe_quotientPointsHom G (kernelHopfIdeal p) (CommAlgCat.of R A)) y ▸
    mapDomain_quotientPointsHom_eq_one p le_rfl (CommAlgCat.of R A) y

variable (hex : ∀ (A : Type u) [CommRing A] [Algebra R A] (y : WithConv (G →ₐ[R] A)),
  BialgHom.mapDomain p.hom y = 1 ↔ y ∈ Set.range (BialgHom.mapDomain (A := A) i.hom))

include hex in
private theorem kernelHopfIdeal_toIdeal_le_ker_of_points :
    (kernelHopfIdeal p).toIdeal ≤ RingHom.ker i.hom.toAlgHom.toRingHom := by
  -- the generic point of `N` is a point of `G` killed by `p`
  have h := (mapPointsFunctor_app_eq_one_iff p (CommAlgCat.of R N) _).mp
    ((BialgHom.mapDomain_apply _ _).symm.trans
      ((hex N _).mpr ⟨toConv (AlgHom.id R N), rfl⟩))
  rwa [mem_quotientPointsSubgroup_iff_toIdeal_le_ker, BialgHom.mapDomain_apply, ofConv_toConv,
    ofConv_toConv, AlgHom.id_comp] at h

variable (hinj : ∀ (A : Type u) [CommRing A] [Algebra R A],
  Function.Injective (BialgHom.mapDomain (A := A) i.hom))

include hex hinj in
private theorem isIso_liftQuotient_kernelHopfIdeal_of_points :
    IsIso (liftQuotient (kernelHopfIdeal p) i
      (kernelHopfIdeal_toIdeal_le_ker_of_points p i hex)) := by
  set e := liftQuotient (kernelHopfIdeal p) i (kernelHopfIdeal_toIdeal_le_ker_of_points p i hex)
    with he
  refine isIso_of_bijective_mapDomain _ fun A _ _ ↦ ?_
  have hcomp (c : WithConv (N →ₐ[R] A)) :
      BialgHom.mapDomain (mkQuotient G (kernelHopfIdeal p)).hom (BialgHom.mapDomain e.hom c) =
        BialgHom.mapDomain i.hom c := by
    rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp, he,
      mkQuotient_comp_liftQuotient]
  have hmk := BialgHom.mapDomain_injective_of_surjective (A := A) _
    (mkQuotient_surjective G (kernelHopfIdeal p))
  refine ⟨fun c c' h ↦ hinj A ?_, fun y ↦ ?_⟩
  · exact (hcomp c).symm.trans ((congrArg _ h).trans (hcomp c'))
  · obtain ⟨c, hc⟩ := (hex A _).mp (mapDomain_mapDomain_mkQuotient_kernelHopfIdeal p y)
    exact ⟨c, hmk ((hcomp c).trans hc)⟩

/-- **The kernel of a homomorphism, recognized on points**: if `1 → N(A) → G(A) → Q(A)` is exact for
every commutative `R`-algebra `A`, then `N → G` is an isomorphism onto the scheme-theoretic kernel
of `G → Q`. This is the isomorphism of coordinate Hopf algebras `O(G) ⧸ I ≅ O(N)`, for `I` the
kernel Hopf ideal. -/
noncomputable def kernelIsoOfPoints : quotient G (kernelHopfIdeal p) ≅ N :=
  have := isIso_liftQuotient_kernelHopfIdeal_of_points p i hex hinj
  asIso (liftQuotient (kernelHopfIdeal p) i (kernelHopfIdeal_toIdeal_le_ker_of_points p i hex))

/-- The identification of `N` with the kernel of `G → Q` is compatible with the maps to `G`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_kernelIsoOfPoints_hom :
    mkQuotient G (kernelHopfIdeal p) ≫ (kernelIsoOfPoints p i hex hinj).hom = i :=
  mkQuotient_comp_liftQuotient _ _ _

include hex hinj in
/-- **A short exact sequence, recognized on points**: if `G → Q` is faithfully flat and
`1 → N(A) → G(A) → Q(A)` is exact for every commutative `R`-algebra `A`, then `1 → N → G → Q → 1` is
a short exact sequence of affine group schemes. -/
theorem isShortExact_of_points (hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat) :
    IsShortExact p i :=
  (isShortExact_iff_exists_iso p i).mpr
    ⟨hp, kernelIsoOfPoints p i hex hinj, mkQuotient_comp_kernelIsoOfPoints_hom p i hex hinj⟩

end TauCeti.CommHopfAlgCat
