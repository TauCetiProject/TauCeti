/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.SmoothOpen
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.OfDim
public import TauCeti.AlgebraicGeometry.NashModification.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Components
import TauCeti.AlgebraicGeometry.VectorBundle.Epimorphism

/-!
# The Nash blowup

Let `X` be a scheme locally of finite presentation over `Spec R` and `d` a natural number. The
sheaf of relative differentials `Ω_{X/R}` is finite locally free of rank `d` on the smooth locus of
dimension `d`, `X_sm^{(d)}`. The **Nash blowup** `ν : X* ⟶ X` in dimension `d` is the Nash
modification of `Ω_{X/R}` along `X_sm^{(d)}`: the scheme-theoretic closure of `X_sm^{(d)}` in the
relative Grassmannian of rank-`d` quotients of `Ω_{X/R}`. It replaces each point by the limits of
the cotangent quotients at nearby smooth points. It carries the **Nash cotangent bundle**
`ν^* Ω_{X/R} ⟶ L`, the restriction of the universal quotient.

The main case is a base field `k`. There, if `X` is pure of dimension `d` and its smooth locus
`X_sm` is dense, then `X_sm^{(d)} = X_sm` and `ν` is a modification of `X`, an isomorphism over
`X_sm`. For reduced `X`, the smooth locus is dense exactly when `X` is geometrically reduced
(`AlgebraicGeometry.Scheme.Hom.dense_smoothLocus_iff_geometricallyReduced`). Pure dimension is
needed: for `X` the disjoint union of a plane and a line, the Nash blowup in dimension `2` is the
plane.

The Nash blowup and its projection are abbreviations for a Nash modification and its projection.
So the results on Nash modifications apply directly. In particular
`AlgebraicGeometry.Scheme.Modules.isProper_nashModificationToBase` says that `ν` is proper, and
`AlgebraicGeometry.Scheme.Modules.nashModificationRestrictIso` is the isomorphism
`ν⁻¹(X_sm^{(d)}) ≅ X_sm^{(d)}`. Over a reduced ring the Nash blowup is reduced, even if `X` is not,
by the instances `TauCeti.AlgebraicGeometry.isReduced_smoothLocusOfDim` and
`AlgebraicGeometry.Scheme.Hom.isReduced_image`.

## Main definitions

* `TauCeti.AlgebraicGeometry.nashBlowup R X d`: the Nash blowup `X*` in dimension `d`.
* `TauCeti.AlgebraicGeometry.nashBlowupHom R X d`: the projection `ν : X* ⟶ X`.
* `TauCeti.AlgebraicGeometry.nashCotangent R X d`: the Nash cotangent bundle `L`, finite locally
  free of rank `d`, with the quotient map `TauCeti.AlgebraicGeometry.nashCotangentπ R X d` from
  `ν^* Ω_{X/R}`.

## Main results

* `TauCeti.AlgebraicGeometry.isLocallyNoetherian_nashBlowup`: over a Noetherian ring the Nash blowup
  is locally Noetherian.
* `TauCeti.AlgebraicGeometry.isIso_pullback_map_nashCotangentπ`: over `X_sm^{(d)}` the Nash
  cotangent bundle is the identity quotient of `Ω_{X/R}`.
* `TauCeti.AlgebraicGeometry.isIso_nashBlowupHom` and
  `TauCeti.AlgebraicGeometry.isIso_nashCotangentπ`: a scheme smooth of relative dimension `d` is its
  own Nash blowup, with Nash cotangent bundle `Ω_{X/R}`.
* `TauCeti.AlgebraicGeometry.isEmpty_nashBlowup`: in any other dimension its Nash blowup is empty.
* `TauCeti.AlgebraicGeometry.isModification_nashBlowupHom`: over a Noetherian ring, `ν` is a
  modification when `X_sm^{(d)}` is dense in `X`.
* `TauCeti.AlgebraicGeometry.preimage_smoothLocusOfDim_le_smoothLocusOfDim_nashBlowup`: the
  preimage of `X_sm^{(d)}` lies in the smooth locus of dimension `d` of `X*`.
* `TauCeti.AlgebraicGeometry.witness_nashBlowupHom`: over a field, for `X` pure of dimension `d`
  with dense smooth locus, `X_sm` is a witness for the modification `ν`.
* `TauCeti.AlgebraicGeometry.bijOn_image_irreducibleComponents_nashBlowupHom`: under the same
  hypotheses, `ν` maps the irreducible components of `X*` bijectively onto those of `X`.

## References

* A. Nobile, *Notes on Nash modification*, arXiv:2404.09102, Sections 2 and 3.
* G. González-Sprinberg, *Résolution de Nash des points doubles rationnels*, Ann. Inst. Fourier
  32 (1982), 111–178, §§1.1–1.2.
* D. Duarte and L. Núñez-Betancourt, *Nash blowups in prime characteristic*, Definition 2.1.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
  [LocallyOfFinitePresentation (X ↘ Spec (.of R))] (d : ℕ)

/-- The **Nash blowup** `X*` in dimension `d` of a scheme `X` locally of finite presentation over
`Spec R`: the Nash modification of the sheaf of relative differentials `Ω_{X/R}` along the smooth
locus of dimension `d`. For `X` pure of dimension `d` over a field, with dense smooth locus, this is
the classical Nash blowup. -/
abbrev nashBlowup : Scheme.{u} :=
  Scheme.Modules.nashModification (X.relativeDifferentials R) d (smoothLocusOfDim R X d)
    (isFiniteLocallyFree_pullback_relativeDifferentials R _)
    (rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d _)

/-- The projection `ν : X* ⟶ X` of the Nash blowup. -/
abbrev nashBlowupHom : nashBlowup R X d ⟶ X :=
  Scheme.Modules.nashModificationToBase (X.relativeDifferentials R) d (smoothLocusOfDim R X d)
    (isFiniteLocallyFree_pullback_relativeDifferentials R _)
    (rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d _)

/-- The Nash blowup of a scheme locally of finite type over a Noetherian ring is locally
Noetherian. -/
instance isLocallyNoetherian_nashBlowup [IsNoetherianRing R] :
    IsLocallyNoetherian (nashBlowup R X d) :=
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))
  LocallyOfFiniteType.isLocallyNoetherian (nashBlowupHom R X d)

/-- The closed immersion of the Nash blowup into the relative Grassmannian of rank-`d` quotients of
`Ω_{X/R}`. -/
abbrev nashBlowupι : nashBlowup R X d ⟶ Scheme.Modules.grassmannian (X.relativeDifferentials R) d :=
  Scheme.Modules.nashModificationι (X.relativeDifferentials R) d (smoothLocusOfDim R X d)
    (isFiniteLocallyFree_pullback_relativeDifferentials R _)
    (rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d _)

/-- The **Nash cotangent bundle** `L` on the Nash blowup: the quotient of `ν^* Ω_{X/R}` classified
by the inclusion of the Nash blowup into the relative Grassmannian. -/
def nashCotangent : FiniteLocallyFreeSheaf (nashBlowup R X d) :=
  (nashBlowupHom R X d).grassmannianClassifiedQuotient (nashBlowupι R X d)
    (Scheme.Modules.nashModificationι_grassmannianToBase _ _ _ _ _)

/-- The quotient map `ν^* Ω_{X/R} ⟶ L` onto the Nash cotangent bundle. -/
def nashCotangentπ :
    (Scheme.Modules.pullback (nashBlowupHom R X d)).obj (X.relativeDifferentials R) ⟶
      (nashCotangent R X d).obj :=
  (nashBlowupHom R X d).grassmannianClassifiedQuotientπ (nashBlowupι R X d)
    (Scheme.Modules.nashModificationι_grassmannianToBase _ _ _ _ _)

/-- The map `ν^* Ω_{X/R} ⟶ L` onto the Nash cotangent bundle is an epimorphism. -/
instance epi_nashCotangentπ : Epi (nashCotangentπ R X d) :=
  inferInstanceAs (Epi (Scheme.Hom.grassmannianClassifiedQuotientπ _ _ _))

/-- The Nash cotangent bundle has rank `d`. -/
@[simp]
theorem rank_nashCotangent (x : nashBlowup R X d) : (nashCotangent R X d).rank x = d :=
  Scheme.Hom.rank_grassmannianClassifiedQuotient _ _ _ x

/-- The Nash cotangent bundle is the quotient classified by the inclusion of the Nash blowup into
the relative Grassmannian. -/
@[simp]
theorem grassmannianClassifyingHom_nashCotangentπ :
    (nashCotangentπ R X d).grassmannianClassifyingHom (rank_nashCotangent R X d) =
      nashBlowupι R X d :=
  Scheme.Modules.Hom.grassmannianClassifyingHom_grassmannianClassifiedQuotientπ _ _

/-- **The Nash cotangent bundle over the smooth locus.** Over `X_sm^{(d)}` the quotient map
`ν^* Ω_{X/R} ⟶ L` is an isomorphism, so that `L` is the identity quotient there. -/
instance isIso_pullback_map_nashCotangentπ :
    IsIso ((Scheme.Modules.pullback
      (nashBlowupHom R X d ⁻¹ᵁ smoothLocusOfDim R X d).ι).map (nashCotangentπ R X d)) := by
  let V := smoothLocusOfDim R X d
  let ν := nashBlowupHom R X d
  let E : FiniteLocallyFreeSheaf V := ⟨_, isFiniteLocallyFree_pullback_relativeDifferentials R V.ι⟩
  -- The source is the pullback of `Ω_{X/R}|_V` along `ν⁻¹(V) ⟶ V`, finite locally free of rank `d`.
  let e : ((FiniteLocallyFreeSheaf.pullback (ν ∣_ V)).obj E).obj ≅
      (Scheme.Modules.pullback (ν ⁻¹ᵁ V).ι).obj
        ((Scheme.Modules.pullback ν).obj (X.relativeDifferentials R)) :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _) ≪≫
      (Scheme.Modules.pullbackComp (ν ∣_ V) V.ι).app _ ≪≫
      (Scheme.Modules.pullbackCongr (morphismRestrict_ι ν V)).app _ ≪≫
      ((Scheme.Modules.pullbackComp (ν ⁻¹ᵁ V).ι ν).app _).symm
  have hM := (Scheme.Modules.isFiniteLocallyFree _).prop_of_iso e
    ((FiniteLocallyFreeSheaf.pullback (ν ∣_ V)).obj E).property
  have hL : Scheme.Modules.isFiniteLocallyFree (ν ⁻¹ᵁ V).toScheme
      ((Scheme.Modules.pullback (ν ⁻¹ᵁ V).ι).obj (nashCotangent R X d).obj) := by
    rw [← FiniteLocallyFreeSheaf.pullback_obj_obj]
    exact ((FiniteLocallyFreeSheaf.pullback (ν ⁻¹ᵁ V).ι).obj (nashCotangent R X d)).property
  refine Scheme.Modules.Hom.isIso_of_epi_of_rank_le (E := ⟨_, hM⟩) (F := ⟨_, hL⟩) _
    fun x ↦ le_of_eq ?_
  rw [← FiniteLocallyFreeSheaf.rank_eq_of_iso (F := ⟨_, hM⟩) e,
    FiniteLocallyFreeSheaf.rank_pullback_apply, FiniteLocallyFreeSheaf.rank_mk_pullback_obj_apply,
    rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d, rank_nashCotangent]

section Smooth

section

variable [SmoothOfRelativeDimension d (X ↘ Spec (.of R))]

/-- **The Nash blowup of a smooth scheme.** If `X` is smooth of relative dimension `d` over
`Spec R`, its Nash blowup in dimension `d` is `X`. -/
instance isIso_nashBlowupHom : IsIso (nashBlowupHom R X d) :=
  Scheme.Modules.isIso_nashModificationToBase_of_eq_top _ _ _ _ _ smoothLocusOfDim_eq_top

/-- If `X` is smooth of relative dimension `d` over `Spec R`, the Nash cotangent bundle is
`Ω_{X/R}`: the quotient map `ν^* Ω_{X/R} ⟶ L` is an isomorphism. -/
instance isIso_nashCotangentπ : IsIso (nashCotangentπ R X d) := by
  have := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of R))
  let E := (FiniteLocallyFreeSheaf.pullback (nashBlowupHom R X d)).obj
    (FiniteLocallyFreeSheaf.relativeDifferentials R X)
  have h : E.obj = (Scheme.Modules.pullback (nashBlowupHom R X d)).obj
      (X.relativeDifferentials R) := by simp [E]
  have := Scheme.Modules.Hom.isIso_of_epi_of_rank_le (E := E)
    (eqToHom h ≫ nashCotangentπ R X d) fun x ↦ by
      simp [E, FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R d]
  exact IsIso.of_isIso_comp_left (eqToHom h) _

end

/-- On a scheme smooth of relative dimension `e` over `Spec R`, the Nash blowup in any other
dimension is empty. -/
theorem isEmpty_nashBlowup {e : ℕ} [SmoothOfRelativeDimension e (X ↘ Spec (.of R))] (h : d ≠ e) :
    IsEmpty (nashBlowup R X d) := by
  have hbot : smoothLocusOfDim R X d = ⊥ := by
    simpa using disjoint_smoothLocusOfDim R X h
  have : IsEmpty (smoothLocusOfDim R X d) := by
    rw [hbot]
    exact ⟨fun x ↦ x.property⟩
  infer_instance

end Smooth

section Noetherian

/-- The Nash blowup is locally of finite type over the base, being proper over `X`. -/
instance locallyOfFiniteType_nashBlowup :
    LocallyOfFiniteType (nashBlowup R X d ↘ Spec (.of R)) := by
  rw [← HomIsOver.comp_over (f := nashBlowupHom R X d) (S := Spec (.of R))]
  infer_instance

variable [IsNoetherianRing R]

/-- The smooth locus of dimension `d` of `X` maps dominantly to the Nash blowup: `X` is
locally Noetherian, so the inclusion of `X_sm^{(d)}` into `X` is quasi-compact. -/
instance isDominant_toNashModification_smoothLocusOfDim :
    IsDominant (Scheme.Modules.toNashModification (X.relativeDifferentials R) d
      (smoothLocusOfDim R X d) (isFiniteLocallyFree_pullback_relativeDifferentials R _)
      (rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d _)) :=
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))
  inferInstance

variable {R X d} in
/-- **The Nash blowup is a modification** of `X` when the smooth locus of dimension `d` is dense in
`X`. Over a field this means that `X` is pure of dimension `d` with dense smooth locus
(`TauCeti.AlgebraicGeometry.dense_smoothLocusOfDim_iff`). -/
theorem isModification_nashBlowupHom (h : Dense (smoothLocusOfDim R X d : Set X)) :
    IsModification (nashBlowupHom R X d) :=
  Scheme.Modules.isModification_nashModificationToBase _ _ _ _ _ h

/-- The preimage of `X_sm^{(d)}` in the Nash blowup lies in the smooth locus of dimension `d` of the
Nash blowup over `Spec R`. -/
theorem preimage_smoothLocusOfDim_le_smoothLocusOfDim_nashBlowup :
    nashBlowupHom R X d ⁻¹ᵁ smoothLocusOfDim R X d ≤
      smoothLocusOfDim R (nashBlowup R X d) d := by
  let V := smoothLocusOfDim R X d
  have h : (nashBlowupHom R X d ∣_ V) ≫ (V.toScheme ↘ Spec (.of R)) =
      (nashBlowupHom R X d ⁻¹ᵁ V).toScheme ↘ Spec (.of R) := by
    rw [← Scheme.Opens.ι_comp_over, ← Scheme.Opens.ι_comp_over, morphismRestrict_ι_assoc,
      HomIsOver.comp_over]
  rw [← smoothOfRelativeDimension_iff_le_smoothLocusOfDim, ← h,
    MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension d)]
  infer_instance

end Noetherian

section Field

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] {d : ℕ} (hd : IsPureDimensional d X)
  (hX : Dense ((X ↘ Spec (.of k)).smoothLocus : Set X))

include hd hX

/-- **The Nash blowup is an isomorphism over the smooth locus.** For `X` pure of dimension `d` over
a field with dense smooth locus `X_sm`, the projection `ν` is an isomorphism over `X_sm`, and
`ν⁻¹(X_sm)` is dense in the Nash blowup. -/
theorem witness_nashBlowupHom :
    IsModification.Witness (nashBlowupHom k X d) (X ↘ Spec (.of k)).smoothLocus := by
  rw [← smoothLocusOfDim_eq_smoothLocus hd] at hX ⊢
  exact Scheme.Modules.witness_nashModificationToBase _ _ _ _ _ hX

/-- For `X` pure of dimension `d` over a field with dense smooth locus, the projection `ν` maps the
irreducible components of the Nash blowup bijectively onto those of `X`. -/
theorem bijOn_image_irreducibleComponents_nashBlowupHom :
    Set.BijOn (fun Z ↦ nashBlowupHom k X d '' Z) (irreducibleComponents (nashBlowup k X d))
      (irreducibleComponents X) :=
  have := isModification_nashBlowupHom (dense_smoothLocusOfDim_iff.mpr ⟨hd, hX⟩)
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  IsModification.bijOn_image_irreducibleComponents _

end Field

end

end TauCeti.AlgebraicGeometry
