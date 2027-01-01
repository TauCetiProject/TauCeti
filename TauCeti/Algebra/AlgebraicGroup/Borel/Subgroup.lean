/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.FaithfullyFlat
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Smooth
import TauCeti.Algebra.AlgebraicGroup.Solvable.FaithfullyFlat

/-!
# Borel subgroups inside closed subgroups

A Borel subgroup of an affine group that is contained in a closed subgroup is also a
Borel subgroup of that closed subgroup. More generally, a closed subgroup containing
every smooth connected solvable subgroup has exactly the same Borel subgroups as the
ambient group. This allows maximality arguments to pass to smaller ambient groups.

The image of a smooth connected solvable subgroup under a homomorphism is again smooth, connected
and solvable (`TauCeti.HopfIdeal.IsBorelCandidate.comap`).

Coordinate morphisms of closed immersions are surjective. The candidate comparison uses
`CommHopfAlgCat.Hom.quotientIsoOfSurjective`, and the maximality comparison uses the
image/inverse-image correspondence for Hopf ideals.

## Main declarations

* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.map_of_le`: over an algebraically closed field, a Borel
  subgroup is a Borel subgroup of every closed subgroup containing it.
* `TauCeti.HopfIdeal.IsBorel.map_of_le`: the same over an arbitrary field.
* `TauCeti.HopfIdeal.isBorelOverAlgClosed_comapOfSurjective_iff`: a closed subgroup containing every
  Borel candidate has the same Borel subgroups as the ambient group.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §11.1.
* J. S. Milne, *Algebraic Groups* (2017), §17.a.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal

universe u v

variable {k : Type u} [Field k]
variable {H K : FiniteTypeCommHopfAlgCat.{u, v} k}

/-- A closed subgroup of a closed subgroup is smooth, geometrically connected, and
geometrically solvable exactly when it has these properties in the ambient group. -/
theorem isBorelCandidate_comapOfSurjective_iff (f : H ⟶ K)
    (hf : Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom f)) (J : HopfIdeal k K) :
    IsBorelCandidate k H (J.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom f) hf) ↔
      IsBorelCandidate k K J := by
  rw [isBorelCandidate_iff, isBorelCandidate_iff]
  let e := f.hom.quotientIsoOfSurjective hf J
  exact (smoothCommHopfAlgProperty k ⊓
    (geometricallyConnectedCommHopfAlgProperty k ⊓
      geometricallySolvablePointsCommHopfAlgProperty k)).prop_iff_of_iso e

/-- **Images of smooth connected solvable subgroups.** Let `p` be the coordinate map of a
homomorphism `G → Q`. If `I` cuts out a smooth, geometrically connected and geometrically solvable
subgroup of `G`, then so does `I.comap p`, which cuts out its scheme-theoretic image in `Q`. -/
theorem IsBorelCandidate.comap {Q G : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k G}
    (hI : IsBorelCandidate k G I) (p : Q.obj ⟶ G.obj) : IsBorelCandidate k Q (I.comap p.hom) := by
  let g : Q.obj ⟶ CommHopfAlgCat.quotient G.obj I := p ≫ CommHopfAlgCat.mkQuotient G.obj I
  have hker : HopfIdeal.ker g.hom = I.comap p.hom := CommHopfAlgCat.ker_comp_mkQuotient p I
  let _ : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient G I) :=
    (smoothCommHopfAlgProperty_iff _).mp hI.smooth
  have hsmooth := smoothCommHopfAlgProperty.image g hI.smooth
  have hconnected := geometricallyConnectedCommHopfAlgProperty.image g hI.geometricallyConnected
  have hsolvable := geometricallySolvablePointsCommHopfAlgProperty.image_of_faithfullyFlat g
    hI.geometricallySolvable (CommHopfAlgCat.faithfullyFlat_imageι g)
  rw [CommHopfAlgCat.image, hker] at hsmooth hconnected hsolvable
  exact .mk hsmooth hconnected hsolvable

/-- Restricting the ambient group of a Borel subgroup to a closed subgroup containing it
preserves the Borel property. -/
theorem IsBorelOverAlgClosed.of_comapOfSurjective (f : H ⟶ K)
    (hf : Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom f))
    {J : HopfIdeal k K}
    (hJ : IsBorelOverAlgClosed k H
      (J.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom f) hf)) :
    IsBorelOverAlgClosed k K J := by
  rw [isBorelOverAlgClosed_iff] at hJ ⊢
  refine ⟨hJ.1, (isBorelCandidate_comapOfSurjective_iff f hf J).mp hJ.2.prop, ?_⟩
  intro I hI hIJ
  apply (comapOfSurjective_le_comapOfSurjective_iff _ hf).mp
  exact hJ.2.le_of_le ((isBorelCandidate_comapOfSurjective_iff f hf I).mpr hI)
    (comapOfSurjective_mono _ hf hIJ)

/-- A Borel subgroup contained in the subgroup cut out by `I` is Borel in that subgroup.
Hopf ideal order reverses inclusion of the represented subgroups. -/
theorem IsBorelOverAlgClosed.map_of_le {I J : HopfIdeal k H}
    (hJ : IsBorelOverAlgClosed k H J) (hIJ : I ≤ J) :
    IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.quotient H I)
      (J.map (Bialgebra.Quotient.mkBialgHom I.toIdeal)) := by
  apply IsBorelOverAlgClosed.of_comapOfSurjective (FiniteTypeCommHopfAlgCat.mkQuotient H I)
    (CommHopfAlgCat.mkQuotient_surjective _ _)
  convert hJ using 1
  exact comapOfSurjective_map_mkBialgHom hIJ

/-- A Borel subgroup of `G` over an arbitrary field contained in the closed subgroup cut out by `S`
is a Borel subgroup of that closed subgroup. Hopf ideal order reverses inclusion of the represented
subgroups. -/
theorem IsBorel.map_of_le {H : FiniteTypeCommHopfAlgCat.{u, u} k} {S I : HopfIdeal k H}
    (hI : IsBorel k H.obj I) (hSI : S ≤ I) :
    IsBorel k (FiniteTypeCommHopfAlgCat.quotient H S).obj
      (I.map (Bialgebra.Quotient.mkBialgHom S.toIdeal)) := by
  refine (isBorel_iff_isBorelOverAlgClosed_baseChange _ _ _).mpr ?_
  have hI := (isBorel_iff_isBorelOverAlgClosed_baseChange _ _ _).mp hI
  refine IsBorelOverAlgClosed.of_comapOfSurjective
    (FiniteTypeCommHopfAlgCat.baseChangeMap (K := AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.mkQuotient H S))
    (CommHopfAlgCat.baseChangeMap_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ S)) ?_
  exact (CommHopfAlgCat.comapOfSurjective_baseChangeHopfIdeal_map_mkBialgHom
    (K := AlgebraicClosure k) hSI).symm ▸ hI

/-- If a closed subgroup contains every Borel candidate of the ambient group, its Borel
subgroups are precisely the ambient Borel subgroups. The kernel condition expresses this
containment in coordinate Hopf ideal order. -/
theorem isBorelOverAlgClosed_comapOfSurjective_iff (f : H ⟶ K)
    (hf : Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom f))
    (hker : ∀ I : HopfIdeal k H, IsBorelCandidate k H I →
      kerOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom f) hf ≤ I)
    (J : HopfIdeal k K) :
    IsBorelOverAlgClosed k H (J.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom f) hf) ↔
      IsBorelOverAlgClosed k K J := by
  refine ⟨fun hJ ↦ hJ.of_comapOfSurjective f hf, fun hJ ↦ ?_⟩
  rw [isBorelOverAlgClosed_iff] at hJ ⊢
  refine ⟨hJ.1, (isBorelCandidate_comapOfSurjective_iff f hf J).mpr hJ.2.prop, ?_⟩
  intro I hI hIJ
  let g := FiniteTypeCommHopfAlgCat.toBialgHom f
  let _ : RingHomSurjective (g : H →+* K) := ⟨hf⟩
  have hIcomap : (I.map g).comapOfSurjective g hf = I := by
    rw [comapOfSurjective_map, sup_eq_left.mpr (hker I hI)]
  have hImap : IsBorelCandidate k K (I.map g) := by
    apply (isBorelCandidate_comapOfSurjective_iff f hf _).mp
    rwa [hIcomap]
  have hmaple : I.map g ≤ J := (map_le_iff_le_comapOfSurjective hf).mpr hIJ
  have hle := comapOfSurjective_mono g hf (hJ.2.le_of_le hImap hmaple)
  rwa [hIcomap] at hle

end TauCeti.HopfIdeal
