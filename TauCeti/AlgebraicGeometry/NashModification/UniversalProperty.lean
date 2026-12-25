/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.NashModification.Basic
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Functor

import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# The universal property of the Nash modification

Let `F` be a quasi-coherent sheaf on `X`, finite locally free of rank `r` over an open `U`.
The Nash modification carries the restriction of the universal quotient on the Grassmannian.
For a morphism `g : Z ⟶ X` such that `g⁻¹(U)` is scheme-theoretically dense in `Z`, a
locally free rank-`r` quotient of `g^* F` determines a unique morphism over `X` to the Nash
modification. Such a quotient is itself unique up to unique compatible isomorphism.

In particular, the density hypothesis holds when `Z` is reduced and `g⁻¹(U)` is dense.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.nashModificationQuotient` and
  `AlgebraicGeometry.Scheme.Modules.nashModificationQuotientπ`: the universal locally free
  quotient on the Nash modification.
* `AlgebraicGeometry.Scheme.Modules.nashModificationLift`: the lift defined by a quotient.
* `AlgebraicGeometry.Scheme.Modules.nashModificationQuotientPullbackIso`: the compatibility
  of the given quotient with the pullback of the universal quotient along the lift.
* `AlgebraicGeometry.Scheme.Modules.existsUnique_comp_nashModificationToBase_eq`: the universal
  property for scheme-theoretically dense inverse images of the locally free open.
* `existsUnique_iso_comp_eq_of_isSchemeTheoreticallyDominant_preimage`: uniqueness of the locally
  free quotient.
* `AlgebraicGeometry.Scheme.Modules.existsUnique_iso_comp_eq_of_dense`: quotient uniqueness for
  reduced schemes.
* `AlgebraicGeometry.Scheme.Modules.existsUnique_comp_nashModificationToBase_eq_of_dense`: the
  universal property for reduced schemes.

## References

* A. Nobile, *Notes on Nash modification*, arXiv:2404.09102, Section 3.
* G. González-Sprinberg, *Résolution de Nash des points doubles rationnels*, Ann. Inst. Fourier
  32 (1982), 111–178, §1.2.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent] (r : ℕ) (U : X.Opens)
  (hF : Scheme.Modules.isFiniteLocallyFree U ((Scheme.Modules.pullback U.ι).obj F))
  (hr : ∀ x, FiniteLocallyFreeSheaf.rank ⟨(Scheme.Modules.pullback U.ι).obj F, hF⟩ x = r)

/-- The finite locally free sheaf on the Nash modification classified by its inclusion into the
Grassmannian. -/
def nashModificationQuotient : FiniteLocallyFreeSheaf (nashModification F r U hF hr) :=
  (nashModificationToBase F r U hF hr).grassmannianClassifiedQuotient
    (nashModificationι F r U hF hr) (nashModificationι_grassmannianToBase F r U hF hr)

/-- The universal projection from the pullback of `F` to the locally free quotient on its Nash
modification. -/
def nashModificationQuotientπ :
    (pullback (nashModificationToBase F r U hF hr)).obj F ⟶
      (nashModificationQuotient F r U hF hr).obj :=
  (nashModificationToBase F r U hF hr).grassmannianClassifiedQuotientπ
    (nashModificationι F r U hF hr) (nashModificationι_grassmannianToBase F r U hF hr)

instance : Epi (nashModificationQuotientπ F r U hF hr) :=
  inferInstanceAs (Epi (Scheme.Hom.grassmannianClassifiedQuotientπ _ _ _))

/-- The universal quotient on the Nash modification has constant rank `r`. -/
@[simp]
theorem rank_nashModificationQuotient (x : nashModification F r U hF hr) :
    (nashModificationQuotient F r U hF hr).rank x = r :=
  Scheme.Hom.rank_grassmannianClassifiedQuotient _ _ _ x

/-- The inclusion into the Grassmannian classifies the universal quotient on the Nash
modification. -/
@[simp]
theorem grassmannianClassifyingHom_nashModificationQuotientπ :
    (nashModificationQuotientπ F r U hF hr).grassmannianClassifyingHom
      (rank_nashModificationQuotient F r U hF hr) = nashModificationι F r U hF hr :=
  Hom.grassmannianClassifyingHom_grassmannianClassifiedQuotientπ _ _

/-- The universal quotient on the Nash modification is the restriction of the universal quotient
on the Grassmannian. -/
def nashModificationQuotientIso :
    (nashModificationQuotient F r U hF hr).obj ≅
      (pullback (nashModificationι F r U hF hr)).obj (grassmannianUniversalQuotient F r).obj :=
  Scheme.Hom.grassmannianUniversalQuotientPullbackIso _ _

/-- The restriction isomorphism with the universal quotient on the Grassmannian respects the
projection maps. -/
@[reassoc (attr := simp)]
theorem nashModificationQuotientπ_nashModificationQuotientIso_hom :
    nashModificationQuotientπ F r U hF hr ≫ (nashModificationQuotientIso F r U hF hr).hom =
      (pullbackCongr (nashModificationι_grassmannianToBase F r U hF hr).symm).hom.app F ≫
        (pullbackComp (nashModificationι F r U hF hr) (grassmannianToBase F r)).inv.app F ≫
        (pullback (nashModificationι F r U hF hr)).map (grassmannianUniversalQuotientπ F r) :=
  Scheme.Hom.grassmannianClassifiedQuotientπ_grassmannianUniversalQuotientPullbackIso_hom _ _

section Lift

variable {Z : Scheme.{u}} (g : Z ⟶ X)

/-- Over the inverse image of the locally free open, a map to the Grassmannian is determined by
its composition with the structure map. -/
private theorem restrict_eq_comp_nashModificationSection
    (f : Z ⟶ grassmannian F r) (hf : f ≫ grassmannianToBase F r = g) :
    (g ⁻¹ᵁ U).ι ≫ f = (g ∣_ U) ≫ nashModificationSection F r U hF hr :=
  eq_comp_nashModificationSection F r U hF hr (g ∣_ U) _ (by simp [hf])

variable [IsSchemeTheoreticallyDominant (g ⁻¹ᵁ U).ι]

/-- Two morphisms to the Nash modification over `g` coincide when the preimage of `U` is
scheme-theoretically dense in the source. -/
theorem nashModification_hom_ext {l₁ l₂ : Z ⟶ nashModification F r U hF hr}
    (hl₁ : l₁ ≫ nashModificationToBase F r U hF hr = g)
    (hl₂ : l₂ ≫ nashModificationToBase F r U hF hr = g) :
    l₁ = l₂ := by
  apply (cancel_mono (nashModificationι F r U hF hr)).mp
  have h₁ : (l₁ ≫ nashModificationι F r U hF hr) ≫ grassmannianToBase F r = g := by
    simpa using hl₁
  have h₂ : (l₂ ≫ nashModificationι F r U hF hr) ≫ grassmannianToBase F r = g := by
    simpa using hl₂
  exact TauCeti.ext_of_isSchemeTheoreticallyDominant (g ⁻¹ᵁ U).ι (grassmannianToBase F r)
    (h₁.trans h₂.symm)
    ((restrict_eq_comp_nashModificationSection F r U hF hr g _ h₁).trans
      (restrict_eq_comp_nashModificationSection F r U hF hr g _ h₂).symm)

/-- The classifying map of any quotient over `g` factors through the scheme-theoretic image of
the identity quotient on `U`. -/
private theorem ker_nashModificationι_le (f : Z ⟶ grassmannian F r)
    (hf : f ≫ grassmannianToBase F r = g) :
    (nashModificationι F r U hF hr).ker ≤ f.ker := by
  rw [Scheme.IdealSheafData.ker_subschemeι]
  exact Scheme.Hom.ker_le_ker_of_comp_eq (g ⁻¹ᵁ U).ι f (g ∣_ U) _
    (restrict_eq_comp_nashModificationSection F r U hF hr g f hf)

variable {Q : FiniteLocallyFreeSheaf Z} (q : (pullback g).obj F ⟶ Q.obj) [Epi q]
  (hq : ∀ x, Q.rank x = r)

/-- The lift of `g` to the Nash modification defined by a locally free quotient of rank `r` of
`g^* F`, when the preimage of `U` is scheme-theoretically dense. -/
def nashModificationLift : Z ⟶ nashModification F r U hF hr :=
  IsClosedImmersion.lift (nashModificationι F r U hF hr)
    (q.grassmannianClassifyingHom hq)
    (ker_nashModificationι_le F r U hF hr g _ (q.grassmannianClassifyingHom_toBase hq))

/-- The lift followed by the inclusion of the Nash modification is the classifying map of
the given quotient. -/
@[reassoc (attr := simp)]
theorem nashModificationLift_ι :
    nashModificationLift F r U hF hr g q hq ≫ nashModificationι F r U hF hr =
      q.grassmannianClassifyingHom hq :=
  IsClosedImmersion.lift_fac _ _ _

/-- The lift to the Nash modification is a morphism over the base. -/
@[reassoc (attr := simp)]
theorem nashModificationLift_toBase :
    nashModificationLift F r U hF hr g q hq ≫ nashModificationToBase F r U hF hr = g := by
  rw [← nashModificationι_grassmannianToBase, ← Category.assoc, nashModificationLift_ι]
  simp

/-- The quotient on the Nash modification pulls back to the given quotient of `g^* F` along
any lift of `g`. The isomorphism is compatible with the quotient projections. -/
def nashModificationQuotientPullbackIso
    (l : Z ⟶ nashModification F r U hF hr)
    (hl : l ≫ nashModificationToBase F r U hF hr = g) :
    Q.obj ≅ (pullback l).obj (nashModificationQuotient F r U hF hr).obj :=
  (q.grassmannianClassifiedQuotientIso hq).symm ≪≫
    Scheme.Hom.grassmannianClassifiedQuotientPullbackIso l hl
      (nashModificationι F r U hF hr) (nashModificationι_grassmannianToBase F r U hF hr)
      (q.grassmannianClassifyingHom_toBase hq)
      ((congrArg (· ≫ nashModificationι F r U hF hr)
        (nashModification_hom_ext F r U hF hr g hl
          (nashModificationLift_toBase F r U hF hr g q hq))).trans
        (nashModificationLift_ι F r U hF hr g q hq))

/-- The pullback isomorphism identifies the given quotient projection with the pullback of the
Nash modification's universal quotient projection. -/
@[reassoc (attr := simp)]
theorem comp_nashModificationQuotientPullbackIso_hom
    (l : Z ⟶ nashModification F r U hF hr)
    (hl : l ≫ nashModificationToBase F r U hF hr = g) :
    q ≫ (nashModificationQuotientPullbackIso F r U hF hr g q hq l hl).hom =
      (pullbackCongr hl.symm).hom.app F ≫
        (pullbackComp l (nashModificationToBase F r U hF hr)).inv.app F ≫
        (pullback l).map (nashModificationQuotientπ F r U hF hr) := by
  simp only [nashModificationQuotientPullbackIso, nashModificationQuotient,
    nashModificationQuotientπ, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, (q.grassmannianClassifiedQuotientIso hq).comp_inv_eq.mpr
      (q.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIso_hom hq).symm]
  exact Scheme.Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientPullbackIso_hom
    _ _ _ _ _ _

include hq in
/-- The universal property of the Nash modification: if the inverse image of the locally free
open is scheme-theoretically dense, a locally free rank-`r` quotient of the pullback determines
a unique morphism over the base compatible with the universal quotient. -/
theorem existsUnique_comp_nashModificationToBase_eq :
    ∃! l : Z ⟶ nashModification F r U hF hr,
      ∃ hl : l ≫ nashModificationToBase F r U hF hr = g,
        ∃ e : Q.obj ≅ (pullback l).obj (nashModificationQuotient F r U hF hr).obj,
          q ≫ e.hom = (pullbackCongr hl.symm).hom.app F ≫
            (pullbackComp l (nashModificationToBase F r U hF hr)).inv.app F ≫
            (pullback l).map (nashModificationQuotientπ F r U hF hr) := by
  let l := nashModificationLift F r U hF hr g q hq
  have hl := nashModificationLift_toBase F r U hF hr g q hq
  exact ⟨l, ⟨hl, nashModificationQuotientPullbackIso F r U hF hr g q hq l hl,
    comp_nashModificationQuotientPullbackIso_hom F r U hF hr g q hq l hl⟩,
    fun l' ⟨hl', _⟩ ↦ nashModification_hom_ext F r U hF hr g hl' hl⟩

include hF hr hq in
/-- If the inverse image of the locally free open is scheme-theoretically dense, any two
locally free rank-`r` quotients of `g^* F` differ by a unique isomorphism compatible with the
quotient projections. -/
theorem existsUnique_iso_comp_eq_of_isSchemeTheoreticallyDominant_preimage
    {Q' : FiniteLocallyFreeSheaf Z} (q' : (pullback g).obj F ⟶ Q'.obj) [Epi q']
    (hq' : ∀ x, Q'.rank x = r) :
    ∃! e : Q.obj ≅ Q'.obj, q ≫ e.hom = q' := by
  let l := nashModificationLift F r U hF hr g q hq
  have hl := nashModificationLift_toBase F r U hF hr g q hq
  let e := nashModificationQuotientPullbackIso F r U hF hr g q hq l hl
  let e' := nashModificationQuotientPullbackIso F r U hF hr g q' hq' l hl
  have he : q ≫ e.hom = q' ≫ e'.hom :=
    (comp_nashModificationQuotientPullbackIso_hom F r U hF hr g q hq l hl).trans
      (comp_nashModificationQuotientPullbackIso_hom F r U hF hr g q' hq' l hl).symm
  have h : q ≫ (e ≪≫ e'.symm).hom = q' := by
    rw [Iso.trans_hom, ← Category.assoc, he, Category.assoc, Iso.symm_hom,
      Iso.hom_inv_id, Category.comp_id]
  refine ⟨e ≪≫ e'.symm, h, fun i hi ↦ ?_⟩
  apply Iso.ext
  exact (cancel_epi q).mp (hi.trans h.symm)

end Lift

include hF hr in
/-- On a reduced scheme with dense inverse image of the locally free open, two locally free
rank-`r` quotients of `g^* F` differ by a unique isomorphism compatible with the quotient
projections. -/
theorem existsUnique_iso_comp_eq_of_dense {Z : Scheme.{u}} [IsReduced Z]
    (g : Z ⟶ X) (hD : Dense (g ⁻¹ᵁ U : Set Z))
    {Q Q' : FiniteLocallyFreeSheaf Z} (q : (pullback g).obj F ⟶ Q.obj) [Epi q]
    (hq : ∀ x, Q.rank x = r) (q' : (pullback g).obj F ⟶ Q'.obj) [Epi q']
    (hq' : ∀ x, Q'.rank x = r) :
    ∃! e : Q.obj ≅ Q'.obj, q ≫ e.hom = q' := by
  have := Opens.isDominant_ι hD
  have := IsSchemeTheoreticallyDominant.of_isDominant (g ⁻¹ᵁ U).ι
  exact existsUnique_iso_comp_eq_of_isSchemeTheoreticallyDominant_preimage F r U hF hr g q hq q' hq'

/-- On the locally free open, the universal quotient of the Nash modification is the identity
quotient of the restriction of `F`. -/
def nashModificationQuotientRestrictIso :
    (pullback U.ι).obj F ≅
      (pullback (toNashModification F r U hF hr)).obj
        (nashModificationQuotient F r U hF hr).obj :=
  have : IsSchemeTheoreticallyDominant (U.ι ⁻¹ᵁ U).ι := by
    rw [U.ι_preimage_self, ← Scheme.topIso_hom]
    infer_instance
  nashModificationQuotientPullbackIso F r U hF hr U.ι (Q := ⟨_, hF⟩) (𝟙 _) hr
    (toNashModification F r U hF hr) (toNashModification_nashModificationToBase F r U hF hr)

/-- The restriction isomorphism on `U` is the pullback of the quotient projection. -/
@[simp]
theorem nashModificationQuotientRestrictIso_hom :
    (nashModificationQuotientRestrictIso F r U hF hr).hom =
      (pullbackCongr (toNashModification_nashModificationToBase F r U hF hr).symm).hom.app F ≫
        (pullbackComp (toNashModification F r U hF hr)
          (nashModificationToBase F r U hF hr)).inv.app F ≫
        (pullback (toNashModification F r U hF hr)).map
          (nashModificationQuotientπ F r U hF hr) := by
  have : IsSchemeTheoreticallyDominant (U.ι ⁻¹ᵁ U).ι := by
    rw [U.ι_preimage_self, ← Scheme.topIso_hom]
    infer_instance
  simpa only [Category.id_comp, nashModificationQuotientRestrictIso] using
    comp_nashModificationQuotientPullbackIso_hom F r U hF hr U.ι (Q := ⟨_, hF⟩)
      (𝟙 _) hr (toNashModification F r U hF hr)
      (toNashModification_nashModificationToBase F r U hF hr)

/-- **Universal property of the Nash modification on reduced schemes.** A morphism from a
reduced scheme with dense inverse image of the locally free open, equipped with a locally
free quotient of the pullback of `F` of rank `r`, admits a unique lift over the base compatible
with the universal quotient. -/
theorem existsUnique_comp_nashModificationToBase_eq_of_dense {Z : Scheme.{u}} [IsReduced Z]
    (g : Z ⟶ X) (hD : Dense (g ⁻¹ᵁ U : Set Z))
    {Q : FiniteLocallyFreeSheaf Z} (q : (pullback g).obj F ⟶ Q.obj) [Epi q]
    (hq : ∀ x, Q.rank x = r) :
    ∃! l : Z ⟶ nashModification F r U hF hr,
      ∃ hl : l ≫ nashModificationToBase F r U hF hr = g,
        ∃ e : Q.obj ≅ (pullback l).obj (nashModificationQuotient F r U hF hr).obj,
          q ≫ e.hom = (pullbackCongr hl.symm).hom.app F ≫
            (pullbackComp l (nashModificationToBase F r U hF hr)).inv.app F ≫
            (pullback l).map (nashModificationQuotientπ F r U hF hr) := by
  have := Opens.isDominant_ι hD
  have := IsSchemeTheoreticallyDominant.of_isDominant (g ⁻¹ᵁ U).ι
  exact existsUnique_comp_nashModificationToBase_eq F r U hF hr g q hq

end

end AlgebraicGeometry.Scheme.Modules
