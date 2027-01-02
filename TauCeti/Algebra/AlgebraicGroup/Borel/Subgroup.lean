/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Smooth
import TauCeti.Algebra.AlgebraicGroup.Solvable.Reduced

/-!
# Borel subgroups inside closed subgroups

A Borel subgroup of an affine group that is contained in a closed subgroup is also a
Borel subgroup of that closed subgroup. The same holds for smooth geometrically connected solvable
closed subgroups (`IsBorelCandidate.map_of_le`). More generally, a closed subgroup containing
every smooth connected solvable subgroup has exactly the same Borel subgroups as the
ambient group. This allows maximality arguments to pass to smaller ambient groups.

The image of a smooth connected solvable closed subgroup under a homomorphism of affine groups
is again smooth, connected and solvable (`TauCeti.HopfIdeal.IsBorelCandidate.comap`).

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

/-- A smooth geometrically connected solvable closed subgroup contained in the subgroup cut out by
`I` is also a smooth geometrically connected solvable closed subgroup of that subgroup. Hopf ideal
order reverses inclusion of the represented subgroups. -/
theorem IsBorelCandidate.map_of_le {I J : HopfIdeal k H} (hJ : IsBorelCandidate k H J)
    (hIJ : I ≤ J) :
    IsBorelCandidate k (FiniteTypeCommHopfAlgCat.quotient H I)
      (J.map (Bialgebra.Quotient.mkBialgHom I.toIdeal)) := by
  apply (isBorelCandidate_comapOfSurjective_iff (FiniteTypeCommHopfAlgCat.mkQuotient H I)
    (CommHopfAlgCat.mkQuotient_surjective _ _) _).mp
  convert hJ using 1
  -- The bialgebra map of `mkQuotient H I` is by definition `Bialgebra.Quotient.mkBialgHom`.
  exact comapOfSurjective_map_mkBialgHom hIJ

/-- A Borel subgroup contained in the subgroup cut out by `I` is Borel in that subgroup.
Hopf ideal order reverses inclusion of the represented subgroups. -/
theorem IsBorelOverAlgClosed.map_of_le {I J : HopfIdeal k H}
    (hJ : IsBorelOverAlgClosed k H J) (hIJ : I ≤ J) :
    IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.quotient H I)
      (J.map (Bialgebra.Quotient.mkBialgHom I.toIdeal)) := by
  apply IsBorelOverAlgClosed.of_comapOfSurjective (FiniteTypeCommHopfAlgCat.mkQuotient H I)
    (CommHopfAlgCat.mkQuotient_surjective _ _)
  convert hJ using 1
  -- The bialgebra map of `mkQuotient H I` is by definition `Bialgebra.Quotient.mkBialgHom`.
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

section Image

variable {k : Type u} [Field k] {H K : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **The image of a Borel candidate is a Borel candidate**: the image under a homomorphism
`G → G'` of a smooth, geometrically connected, geometrically solvable closed subgroup of `G` has
these properties. The image is cut out by the inverse image of the ideal under the coordinate
map. -/
theorem IsBorelCandidate.comap {I : HopfIdeal k H} (hI : IsBorelCandidate k H I) (f : K ⟶ H) :
    IsBorelCandidate k K (I.comap (FiniteTypeCommHopfAlgCat.toBialgHom f)) := by
  let q := f.hom ≫ CommHopfAlgCat.mkQuotient H.obj I
  have h : HopfIdeal.ker q.hom = I.comap (FiniteTypeCommHopfAlgCat.toBialgHom f) :=
    CommHopfAlgCat.ker_comp_mkQuotient f.hom I
  have : Algebra.FiniteType k K.obj := inferInstanceAs (Algebra.FiniteType k K)
  rw [← h]
  exact .mk (hI.smooth.image q) (hI.geometricallyConnected.image q)
    (.of_injective_of_smooth (CommHopfAlgCat.imageι q) (CommHopfAlgCat.imageι_injective q)
      ((smoothCommHopfAlgProperty_iff _).mp hI.smooth) hI.geometricallySolvable)

end Image

end TauCeti.HopfIdeal
