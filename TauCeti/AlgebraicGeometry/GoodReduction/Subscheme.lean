/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Fiber
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.GenericFiber

/-!
# Good reduction of closed subschemes of the generic fibre

Let `p : X ⟶ S` be a morphism of schemes and `ι : X_η ⟶ X` the base change of a morphism
`j : η ⟶ S`, typically the generic point `Spec K(S) ⟶ S` of an integral scheme, so that `X_η` is
the generic fibre of `X`. In the arithmetic application `S` is a Dedekind scheme, such as the
spectrum of a ring of integers, `X` is an abelian scheme over `S` and `X_η` its generic fibre, an
abelian variety `A` over `K(S)`. A closed subscheme `H = V(J)` of `X_η`, for instance a
hypersurface or a finite set of points, has a canonical model over `S`: its closure `V(J.map ι)`
in `X`, the scheme-theoretic image of `H ⟶ X_η ⟶ X`. Over a base whose stalks are valuation rings
it is the unique closed subscheme of `X` flat over `S` with generic fibre `H`
(`AlgebraicGeometry.Scheme.IdealSheafData.existsUnique_flat_comap_eq`).

* `H` has **good reduction at** `s : S`
  (`AlgebraicGeometry.Scheme.IdealSheafData.HasGoodReductionAt`) when the structure morphism of
  its closure is smooth at every point over `s`;
* `H` has **good reduction** over `S` (`AlgebraicGeometry.Scheme.IdealSheafData.HasGoodReduction`)
  when its closure is smooth over `S`.

Good reduction is a property of the embedding `H ⊆ X_η`, not of `H` as a scheme over the function
field: two points of an elliptic curve with good reduction at `s` whose reductions at `s` coincide
form a reduced `H` whose closure, two sections meeting over `s`, is not smooth there. The closure
is the saturation of the ideal of `H`, not the reduction of a chosen set of equations.

Over an integral base whose stalks are valuation rings, for instance a Dedekind scheme, the
closure is flat, and good reduction at `s` has two equivalent local forms: the special fibre of
the closure over `s` is smooth over `κ(s)`, and, when `p` is universally closed (as it is for an
abelian scheme), the base change of the closure to `Spec 𝒪_{S,s}` is smooth. When `p` is
universally closed, a subscheme with good reduction at one point is smooth over the function
field. Good reduction over `S` is good reduction at every point, and at every closed point when
`p` is universally closed and `S` is quasi-compact. Finally, good reduction over `S` is the
existence of a closed subscheme of `X`, smooth over `S`, with generic fibre `H`; such an extension,
being flat, is necessarily the closure
(`AlgebraicGeometry.Scheme.IdealSheafData.eq_map_iff_comap_eq_of_isPullback`).

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.HasGoodReductionAt`: good reduction at a point.
* `AlgebraicGeometry.Scheme.IdealSheafData.HasGoodReduction`: good reduction over the base.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.hasGoodReductionAt_iff_smooth_fiberToSpecResidueField`:
  good reduction at `s` is smoothness of the fibre of the closure over `s`.
* `AlgebraicGeometry.Scheme.IdealSheafData.hasGoodReductionAt_iff_smooth_pullback_fromSpecStalk`:
  good reduction at `s` is smoothness of the closure over the local ring at `s`.
* `AlgebraicGeometry.Scheme.IdealSheafData.HasGoodReductionAt.smooth_subschemeι_comp`: when `p` is
  universally closed, a subscheme with good reduction somewhere is smooth over the function field.
* `AlgebraicGeometry.Scheme.IdealSheafData.hasGoodReduction_iff_forall_hasGoodReductionAt` and
  `AlgebraicGeometry.Scheme.IdealSheafData.hasGoodReduction_iff_forall_isClosed_hasGoodReductionAt`:
  good reduction over `S` is good reduction at every point, and at every closed point.
* `AlgebraicGeometry.Scheme.IdealSheafData.hasGoodReduction_iff_exists_smooth`: good reduction over
  `S` is the existence of a smooth closed model.
* `AlgebraicGeometry.Scheme.IdealSheafData.hasGoodReductionAt_iff_of_isIso` and
  `AlgebraicGeometry.Scheme.IdealSheafData.hasGoodReduction_iff_of_isIso`: good reduction is
  invariant under isomorphisms of models over `S` that match the closures.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §2.5, pp. 55–56 (schematic closures over a Dedekind base).
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, §10.1 (models
  and reduction of varieties over Dedekind schemes).
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X S Xη : Scheme.{u}} (p : X ⟶ S) (ι : Xη ⟶ X) (J : Xη.IdealSheafData)

/-- A closed subscheme `V(J)` of `X_η` has **good reduction at** `s : S` when the structure
morphism to `S` of its closure `V(J.map ι)` in `X` is smooth at every point over `s`. -/
def HasGoodReductionAt [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ p)] (s : S) : Prop :=
  ((J.map ι).subschemeι ≫ p) ⁻¹' {s} ⊆ ((J.map ι).subschemeι ≫ p).smoothLocus

/-- A closed subscheme `V(J)` of `X_η` has **good reduction** over `S` when its closure
`V(J.map ι)` in `X` is smooth over `S`. -/
def HasGoodReduction : Prop :=
  Smooth ((J.map ι).subschemeι ≫ p)

variable {p ι J}

/-- Unfolding lemma for `HasGoodReductionAt`. -/
theorem hasGoodReductionAt_iff [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ p)]
    {s : S} : J.HasGoodReductionAt p ι s ↔
      ((J.map ι).subschemeι ≫ p) ⁻¹' {s} ⊆ ((J.map ι).subschemeι ≫ p).smoothLocus :=
  Iff.rfl

/-- Unfolding lemma for `HasGoodReduction`. -/
theorem hasGoodReduction_iff : J.HasGoodReduction p ι ↔ Smooth ((J.map ι).subschemeι ≫ p) :=
  Iff.rfl

/-- Good reduction over `S` is good reduction at every point of `S`. -/
theorem hasGoodReduction_iff_forall_hasGoodReductionAt
    [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ p)] :
    J.HasGoodReduction p ι ↔ ∀ s, J.HasGoodReductionAt p ι s := by
  rw [hasGoodReduction_iff, ← Scheme.Hom.smoothLocus_eq_top_iff, eq_top_iff]
  exact ⟨fun h s z _ ↦ h trivial, fun h z _ ↦ h _ rfl⟩

/-- A subscheme with good reduction over `S` has good reduction at every point of `S`. -/
theorem HasGoodReduction.hasGoodReductionAt
    [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ p)] (hJ : J.HasGoodReduction p ι)
    (s : S) : J.HasGoodReductionAt p ι s :=
  hasGoodReduction_iff_forall_hasGoodReductionAt.1 hJ s

/-- **Good reduction is tested at closed points.** If `p` is universally closed (for instance
proper, as for an abelian scheme) and `S` is quasi-compact, good reduction over `S` is good
reduction at every closed point of `S`. -/
theorem hasGoodReduction_iff_forall_isClosed_hasGoodReductionAt [UniversallyClosed p]
    [CompactSpace S] [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ p)] :
    J.HasGoodReduction p ι ↔ ∀ s : S, IsClosed {s} → J.HasGoodReductionAt p ι s :=
  Scheme.Hom.smooth_iff_forall_isClosed_preimage_subset_smoothLocus _

section Iso

variable {X' Xη' : Scheme.{u}} {p' : X' ⟶ S} {ι' : Xη' ⟶ X'} {J' : Xη'.IdealSheafData}

/-- The closure of `V(J)` in `X` and an isomorphic closed subscheme of `X'` have isomorphic
structure morphisms: if an isomorphism `e : X ⟶ X'` over `S` carries the closure `V(J.map ι)` onto
the closure `V(J'.map ι')`, the restriction of `e` is an isomorphism between them over `S`. -/
private theorem exists_isIso_comp_subschemeι_comp (e : X ⟶ X') [IsIso e] (he : e ≫ p' = p)
    (hJ : (J.map ι).map e = J'.map ι') :
    ∃ (a : (J.map ι).subscheme ⟶ (J'.map ι').subscheme), IsIso a ∧
      a ≫ (J'.map ι').subschemeι ≫ p' = (J.map ι).subschemeι ≫ p := by
  refine ⟨subschemeMap (J.map ι) (J'.map ι') e hJ.ge, ?_, by
    rw [subschemeMap_subschemeι_assoc, he]⟩
  -- Both are closed immersions into `X'` with the same ideal sheaf.
  exact IsClosedImmersion.isIso_of_ker_eq _ _ _ (subschemeMap_subschemeι ..)
    (hJ.trans (ker_subschemeι _).symm)

/-- **Good reduction at a point is invariant under isomorphisms of models.** Let `e : X ⟶ X'` be an
isomorphism over `S` which carries the closure of `V(J)` in `X` onto the closure of `V(J')` in
`X'`. Then `V(J')` has good reduction at `s` exactly when `V(J)` does. -/
theorem hasGoodReductionAt_iff_of_isIso (e : X ⟶ X') [IsIso e] (he : e ≫ p' = p)
    (hJ : (J.map ι).map e = J'.map ι')
    [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ p)]
    [LocallyOfFinitePresentation ((J'.map ι').subschemeι ≫ p')] {s : S} :
    J'.HasGoodReductionAt p' ι' s ↔ J.HasGoodReductionAt p ι s := by
  obtain ⟨a, ha, hap⟩ := exists_isIso_comp_subschemeι_comp e he hJ
  rw [hasGoodReductionAt_iff, hasGoodReductionAt_iff,
    ← Scheme.Hom.preimage_subset_smoothLocus_comp_iff_of_isIso a]
  simp only [hap]

/-- **Good reduction is invariant under isomorphisms of models.** Let `e : X ⟶ X'` be an
isomorphism over `S` which carries the closure of `V(J)` in `X` onto the closure of `V(J')` in
`X'`. Then `V(J')` has good reduction over `S` exactly when `V(J)` does. -/
theorem hasGoodReduction_iff_of_isIso (e : X ⟶ X') [IsIso e] (he : e ≫ p' = p)
    (hJ : (J.map ι).map e = J'.map ι') :
    J'.HasGoodReduction p' ι' ↔ J.HasGoodReduction p ι := by
  obtain ⟨a, ha, hap⟩ := exists_isIso_comp_subschemeι_comp e he hJ
  rw [hasGoodReduction_iff, hasGoodReduction_iff, ← hap]
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  rw [← IsIso.inv_hom_id_assoc a ((J'.map ι').subschemeι ≫ p')]
  infer_instance

end Iso

section Base

variable {η : Scheme.{u}} {j : η ⟶ S} {q : Xη ⟶ η}

/-- **Good reduction is the existence of a smooth model.** Let `ι : X_η ⟶ X` be the base change of
a flat, quasi-compact, scheme-theoretically dominant monomorphism `j : η ⟶ S`, such as the generic
point of an integral scheme, along `p : X ⟶ S`. A closed subscheme `V(J)` of `X_η` has good
reduction over `S` exactly when it extends to a closed subscheme of `X` that is smooth over `S`;
such an extension, being flat over `S`, is then the closure of `V(J)` by
`eq_map_iff_comap_eq_of_isPullback`. -/
theorem hasGoodReduction_iff_exists_smooth (h : IsPullback ι q p j) [Flat j] [Mono j]
    [IsSchemeTheoreticallyDominant j] [QuasiCompact j] :
    J.HasGoodReduction p ι ↔
      ∃ I : X.IdealSheafData, Smooth (I.subschemeι ≫ p) ∧ I.comap ι = J := by
  have : Flat ι := MorphismProperty.of_isPullback h.flip ‹_›
  have : Mono ι := h.mono_fst_of_mono
  have : QuasiCompact ι := MorphismProperty.of_isPullback h.flip ‹_›
  refine ⟨fun hJ ↦ ⟨J.map ι, hJ, J.comap_map_of_flat_of_mono ι⟩, ?_⟩
  rintro ⟨I, hI, rfl⟩
  rwa [hasGoodReduction_iff, ← (eq_map_iff_comap_eq_of_isPullback h).2 rfl]

/-- **The whole generic fibre of a smooth morphism has good reduction**, its closure being the
total space. Here `ι : X_η ⟶ X` is the base change along `p` of a flat, quasi-compact,
scheme-theoretically dominant monomorphism `j : η ⟶ S`. -/
theorem hasGoodReduction_bot (h : IsPullback ι q p j) [Flat j] [Mono j]
    [IsSchemeTheoreticallyDominant j] [QuasiCompact j] [Smooth p] :
    (⊥ : Xη.IdealSheafData).HasGoodReduction p ι :=
  (hasGoodReduction_iff_exists_smooth h).2 ⟨⊥, inferInstance, comap_bot ι⟩

end Base

section GenericFiber

variable [IsIntegral S] {q : Xη ⟶ Spec S.functionField}

/-- **Good reduction at a point is smoothness over the local ring.** Let `ι : X_η ⟶ X` be the
generic fibre of a universally closed `p : X ⟶ S` over an integral scheme `S` whose stalks are
valuation rings, for instance a Dedekind scheme. A closed subscheme `V(J)` of `X_η` has good
reduction at `s` exactly when the base change of its closure to `Spec 𝒪_{S,s}` is smooth. -/
theorem hasGoodReductionAt_iff_smooth_pullback_fromSpecStalk
    (hS : ∀ s : S, ValuationRing (S.presheaf.stalk s))
    (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S))) [UniversallyClosed p]
    [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ p)] {s : S} :
    J.HasGoodReductionAt p ι s ↔
      Smooth (pullback.snd ((J.map ι).subschemeι ≫ p) (S.fromSpecStalk s)) := by
  have := flat_subschemeι_map_comp hS h J
  exact Scheme.Hom.smooth_pullback_fromSpecStalk_iff _ |>.symm

/-- **Good reduction at a point is smoothness of the special fibre.** Let `ι : X_η ⟶ X` be the
generic fibre of `p : X ⟶ S` over an integral scheme `S` whose stalks are valuation rings, for
instance a Dedekind scheme. A closed subscheme `V(J)` of `X_η` has good reduction at `s` exactly
when the fibre over `s` of its closure is smooth over the residue field `κ(s)`. -/
theorem hasGoodReductionAt_iff_smooth_fiberToSpecResidueField
    (hS : ∀ s : S, ValuationRing (S.presheaf.stalk s))
    (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S)))
    [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ p)] {s : S} :
    J.HasGoodReductionAt p ι s ↔
      Smooth (((J.map ι).subschemeι ≫ p).fiberToSpecResidueField s) := by
  have := flat_subschemeι_map_comp hS h J
  exact Scheme.Hom.smooth_fiberToSpecResidueField_iff _ |>.symm

/-- **A subscheme with good reduction somewhere is smooth.** Let `ι : X_η ⟶ X` be the generic fibre
of a universally closed `p : X ⟶ S` over an integral scheme `S`. If a closed subscheme `V(J)` of
`X_η` has good reduction at some point of `S`, then `V(J)` is smooth over the function field. -/
theorem HasGoodReductionAt.smooth_subschemeι_comp
    (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S))) [UniversallyClosed p]
    [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ p)] {s : S}
    (hs : J.HasGoodReductionAt p ι s) : Smooth (J.subschemeι ≫ q) := by
  have : Flat ι := MorphismProperty.of_isPullback h.flip inferInstance
  have : Mono ι := h.mono_fst_of_mono
  have : QuasiCompact ι := MorphismProperty.of_isPullback h.flip inferInstance
  set g := (J.map ι).subschemeι ≫ p
  -- The closure is smooth over the generic point, which specializes to `s`.
  have hg : Smooth (pullback.snd g (S.fromSpecStalk (genericPoint S))) := by
    refine g.smooth_pullback_snd_of_range_subset_smoothLocus _ ?_
    rw [Scheme.Pullback.range_fst, range_fromSpecStalk]
    exact fun z (hz : g z ⤳ _) ↦ g.mem_smoothLocus_of_specializes hs
      (hz.trans (genericPoint_specializes s))
  -- The generic fibre of the closure is `V(J)`.
  have H : IsPullback (pullback.snd ι (J.map ι).subschemeι)
      (pullback.fst ι (J.map ι).subschemeι ≫ q) g (S.fromSpecStalk (genericPoint S)) :=
    (IsPullback.of_hasPullback ι (J.map ι).subschemeι).flip.paste_vert h
  rw [← J.comap_map_of_flat_of_mono ι, ← comapIso_hom_fst, Category.assoc,
    ← H.isoPullback_hom_snd]
  infer_instance

end GenericFiber

end AlgebraicGeometry.Scheme.IdealSheafData
