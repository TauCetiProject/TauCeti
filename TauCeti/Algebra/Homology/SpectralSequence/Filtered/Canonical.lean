/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.CanonicalFiltration
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Naturality

/-!
# The canonical truncations as a filtration of a cochain complex

The increasing filtration `CochainComplex.canonicalFiltration` uses the strict index
`F q = τ<q K`. Thus the quotient `F (q + 1) / F q` appearing at `(p, q)` in
`CochainComplex.spectralSequenceFirstPageXIsoCokernel` represents `H^q(K)[-q]`.
In particular, applying a derived direct image to this quotient and taking cohomology
in degree `p + q` gives the higher direct image in degree `p` of `H^q(K)`.

We identify the stages and quotients of `CochainComplex.filtrationFunctor` with the
truncations and their cokernels, naturally in the complex. A quasi-isomorphism induces
quasi-isomorphisms on all stages, including the endpoints. The comparison in the
derived category is induced by the projection to cohomology on cycles.

## References

* P. Deligne, *Théorie de Hodge II*, §1.4.
* N. M. Katz, *Algebraic solutions of differential equations (p-curvature and the Hodge
  filtration)*, §2.2.2.
-/

public section

open CategoryTheory Limits
open TauCeti (eIntHomOfLE)

universe w

namespace CochainComplex

noncomputable section

variable {C : Type*} [Category* C] [Abelian C] (K : CochainComplex C ℤ)

/-- The canonical filtration, indexed so that the stage at `q` is `τ<q K`. -/
def canonicalFiltration (q : ℤ) : Subobject K :=
  Subobject.mk (K.ιTruncLE (q - 1))

/-- The stage at `q` is represented by the inclusion of the truncation through `q - 1`. -/
lemma canonicalFiltration_eq (q : ℤ) :
    K.canonicalFiltration q = Subobject.mk (K.ιTruncLE (q - 1)) := (rfl)

/-- The canonical truncations are nested subcomplexes. -/
lemma monotone_canonicalFiltration : Monotone K.canonicalFiltration := by
  intro a b hab
  rw [canonicalFiltration_eq, canonicalFiltration_eq]
  exact Subobject.mk_le_mk_of_comm _ (K.truncLETransition_ιTruncLE _ _ (by omega))

/-- The canonical filtration has reached the whole complex exactly when there are
no terms in degrees `≥ q`. -/
lemma canonicalFiltration_eq_top_iff (q : ℤ) :
    K.canonicalFiltration q = ⊤ ↔ K.IsStrictlyLE (q - 1) := by
  rw [canonicalFiltration_eq, ← Subobject.isIso_iff_mk_eq_top, isIso_ιTruncLE_iff]

/-- A strict lower bound on the complex gives a zero stage of the canonical filtration. -/
lemma canonicalFiltration_eq_bot (q : ℤ) [K.IsStrictlyGE q] :
    K.canonicalFiltration q = ⊥ := by
  rw [canonicalFiltration_eq, Subobject.mk_eq_bot_iff_zero]
  ext i
  by_cases hi : i < q
  · exact (K.isZero_of_isStrictlyGE q i hi).eq_of_tgt _ _
  · exact ((K.truncLE (q - 1)).isZero_of_isStrictlyLE (q - 1) i).eq_of_src _ _

variable {K} {L : CochainComplex C ℤ}

/-- Any morphism of complexes gives a morphism of the canonical filtrations. -/
lemma canonicalFiltration_factors (f : K ⟶ L) (q : ℤ) :
    (L.canonicalFiltration q).Factors ((K.canonicalFiltration q).arrow ≫ f) := by
  rw [canonicalFiltration_eq, canonicalFiltration_eq, Subobject.mk_factors_iff]
  exact ⟨(Subobject.underlyingIso _).hom ≫ truncLEMap f _, by simp⟩

variable (K)

/-- The stage at `q` of the filtration functor is the good truncation through degree `n = q - 1`.
The separate indices allow both stages of a successive quotient to be used without casts. -/
def canonicalFiltrationObjIso (q n : ℤ) (h : q - 1 = n := by omega) :
    (filtrationFunctor _ K.monotone_canonicalFiltration).obj q ≅ K.truncLE n :=
  filtrationFunctorObjIsoOfEqMk _ _ (K.ιTruncLE n) (by rw [canonicalFiltration_eq, h])

/-- The stage comparison respects the inclusion in the original complex. -/
@[reassoc (attr := simp)]
lemma canonicalFiltrationObjIso_hom_ιTruncLE (q n : ℤ) (h : q - 1 = n) :
    (K.canonicalFiltrationObjIso q n h).hom ≫ K.ιTruncLE n =
      filtrationFunctorArrow _ K.monotone_canonicalFiltration q :=
  filtrationFunctorObjIsoOfEqMk_hom_comp _ _ _ _

variable {K} in
/-- Under the stage comparison, the restriction of a cochain map is its truncation. -/
@[reassoc]
lemma canonicalFiltrationObjIso_hom_naturality (f : K ⟶ L) (q n : ℤ) (h : q - 1 = n) :
    (filtrationFunctorMap K.monotone_canonicalFiltration L.monotone_canonicalFiltration f
      (canonicalFiltration_factors f)).app q ≫ (L.canonicalFiltrationObjIso q n h).hom =
    (K.canonicalFiltrationObjIso q n h).hom ≫ truncLEMap f n := by
  rw [← cancel_mono (L.ιTruncLE n)]
  simp only [Category.assoc, canonicalFiltrationObjIso_hom_ιTruncLE, ιTruncLE_naturality,
    canonicalFiltrationObjIso_hom_ιTruncLE_assoc, filtrationFunctorArrow,
    filtrationFunctorMap_app_comp]

variable {K} in
/-- A quasi-isomorphism restricts to a quasi-isomorphism at every canonical stage. -/
instance quasiIso_filtrationFunctorMap_app_canonicalFiltration (f : K ⟶ L) [QuasiIso f]
    (a : EInt) :
    QuasiIso ((filtrationFunctorMap K.monotone_canonicalFiltration
      L.monotone_canonicalFiltration f (canonicalFiltration_factors f)).app a) := by
  refine quasiIso_filtrationFunctorMap_app f _ (fun q ↦ ?_) a
  rw [← quasiIso_iff_comp_right _ (L.canonicalFiltrationObjIso q (q - 1)).hom,
    canonicalFiltrationObjIso_hom_naturality, quasiIso_iff_comp_left, quasiIso_truncLEMap_iff]
  exact fun _ _ ↦ inferInstance

/-- The quotient used on the first page of the filtered-complex spectral sequence is
the cokernel of the transition from the truncation through `q - 1` to that through `q`. -/
def canonicalFiltrationGradedIso (q : ℤ) :
    cokernel ((filtrationFunctor _ K.monotone_canonicalFiltration).map
      (eIntHomOfLE (show q ≤ q + 1 by omega))) ≅ K.truncLEGraded q :=
  cokernel.mapIso _ _ (K.canonicalFiltrationObjIso q (q - 1))
    (K.canonicalFiltrationObjIso (q + 1) q) (by
      rw [← cancel_mono (K.ιTruncLE q)]
      simp only [Category.assoc, canonicalFiltrationObjIso_hom_ιTruncLE,
        truncLETransition_ιTruncLE, filtrationFunctor_map_comp_arrow])

/-- The quotient comparison is induced by the comparison of upper stages. -/
@[reassoc (attr := simp)]
lemma π_canonicalFiltrationGradedIso_hom (q : ℤ) :
    cokernel.π _ ≫ (K.canonicalFiltrationGradedIso q).hom =
      (K.canonicalFiltrationObjIso (q + 1) q).hom ≫
        cokernel.π (K.truncLETransition (q - 1) q (by omega)) := by
  rw [canonicalFiltrationGradedIso, cokernel.mapIso_hom, cokernel.π_desc]

variable {K} in
/-- The comparison of the successive quotients is natural in the complex. -/
@[reassoc]
lemma canonicalFiltrationGradedIso_hom_naturality (f : K ⟶ L) (q : ℤ) :
    let α := filtrationFunctorMap K.monotone_canonicalFiltration L.monotone_canonicalFiltration
      f (canonicalFiltration_factors f)
    cokernel.map _ _ (α.app q) (α.app (q + 1 : ℤ)) (α.naturality _).symm ≫
        (L.canonicalFiltrationGradedIso q).hom =
      (K.canonicalFiltrationGradedIso q).hom ≫ truncLEGradedMap f q := by
  dsimp only
  rw [← cancel_epi (cokernel.π _)]
  simp only [cokernel.map, cokernel.π_desc_assoc, Category.assoc,
    π_canonicalFiltrationGradedIso_hom, π_canonicalFiltrationGradedIso_hom_assoc,
    canonicalFiltrationObjIso_hom_naturality_assoc, π_truncLEGradedMap]

section Derived

open DerivedCategory

variable [HasDerivedCategory.{w} C]

/-- In the derived category the successive quotient at `q ⟶ q + 1` is `H^q(K)[-q]`.
The isomorphism is induced by the chain-level quasi-isomorphism to the single complex. -/
def canonicalFiltrationGradedIsoSingle (q : ℤ) :
    Q.obj (cokernel ((filtrationFunctor _ K.monotone_canonicalFiltration).map
      (eIntHomOfLE (show q ≤ q + 1 by omega)))) ≅
        (DerivedCategory.singleFunctor C q).obj (K.homology q) :=
  Q.mapIso (K.canonicalFiltrationGradedIso q) ≪≫ asIso (Q.map (K.truncLEGradedToSingle q))

/-- The forward map localizes the quotient comparison and the projection to cohomology. -/
@[simp]
lemma canonicalFiltrationGradedIsoSingle_hom (q : ℤ) :
    (K.canonicalFiltrationGradedIsoSingle q).hom =
      Q.map (K.canonicalFiltrationGradedIso q).hom ≫ Q.map (K.truncLEGradedToSingle q) :=
  (rfl)

variable {K} in
/-- The derived comparison carries the map of quotients to the map on cohomology
placed in degree `q`. -/
@[reassoc]
lemma canonicalFiltrationGradedIsoSingle_hom_naturality (f : K ⟶ L) (q : ℤ) :
    let α := filtrationFunctorMap K.monotone_canonicalFiltration L.monotone_canonicalFiltration
      f (canonicalFiltration_factors f)
    Q.map (cokernel.map _ _ (α.app q) (α.app (q + 1 : ℤ)) (α.naturality _).symm) ≫
        (L.canonicalFiltrationGradedIsoSingle q).hom =
      (K.canonicalFiltrationGradedIsoSingle q).hom ≫
        (DerivedCategory.singleFunctor C q).map (HomologicalComplex.homologyMap f q) := by
  dsimp only
  simp only [canonicalFiltrationGradedIsoSingle_hom, ← Q_map_single_map, ← Functor.map_comp,
    canonicalFiltrationGradedIso_hom_naturality_assoc, truncLEGradedToSingle_naturality,
    Category.assoc]

end Derived

end

end CochainComplex
