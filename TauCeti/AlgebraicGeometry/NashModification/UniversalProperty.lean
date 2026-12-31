/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.NashModification.Basic
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Functor

import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-!
# The universal property of the Nash modification

Let `F` be a quasi-coherent sheaf on `X`, finite locally free of rank `r` over an open `U`.
The Nash modification carries the restriction of the universal quotient on the Grassmannian.
For a morphism `g : Z ⟶ X` such that `g⁻¹(U)` is scheme-theoretically dense in `Z`, a
locally free rank-`r` quotient of `g^* F` determines a unique morphism over `X` to the Nash
modification. Such a quotient is itself unique up to unique compatible isomorphism.

In particular, the density hypothesis holds when `Z` is reduced and `g⁻¹(U)` is dense.

The lift is the only morphism `Z ⟶ N` over `X` to the Nash modification `N`, whether or not a
compatibility with the quotients is required. If moreover `U` is reduced and `g` is surjective, the
lift is an isomorphism exactly when the classifying morphism `Z ⟶ G(r, F)` is a closed immersion.
Surjectivity is needed: for `X` the disjoint union of two copies of a nonempty scheme `Y`, `F` free
of rank `r`, `U = X` and `Z` one of the two copies, the classifying morphism is a closed immersion
but the lift is not surjective. Reducedness of `U` is needed: for `X = U = Spec k[ε]/(ε²)`,
`F = 𝒪_X` and `r = 1` the Nash modification is `X`, and for `Z = Spec k` the morphism classifying
the identity quotient of `g^* F = 𝒪_Z` is a closed immersion, while the lift is the closed immersion
`Spec k ⟶ X`, which is not an isomorphism.

The density hypothesis is needed. On the affine line `X = Spec k[x]` with `F = 𝒪 ⊕ 𝒪/(x)`, `r = 1`
and `U = D(x)`, the Nash modification is `X`, and its universal quotient is `𝒪`, the quotient by the
torsion summand. For `Z = Spec k` mapping to the origin, `g⁻¹(U)` is empty, and the quotient
`(a, b) ↦ b` of `g^* F = k²` is not the pullback of the universal quotient along the only morphism
`Z ⟶ N` over `X`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.nashModificationQuotient` and
  `AlgebraicGeometry.Scheme.Modules.nashModificationQuotientπ`: the universal locally free
  quotient on the Nash modification.
* `AlgebraicGeometry.Scheme.Modules.nashModificationLift`: the lift defined by a quotient.
* `AlgebraicGeometry.Scheme.Modules.grassmannian_hom_ext_of_isSchemeTheoreticallyDominant`,
  `AlgebraicGeometry.Scheme.Modules.nashModification_hom_ext` and
  `AlgebraicGeometry.Scheme.Modules.eq_nashModificationLift`: uniqueness of the morphisms to the
  Grassmannian and to the Nash modification over `g`.
* `AlgebraicGeometry.Scheme.Modules.isIso_nashModificationLift_iff`: the lift is an isomorphism
  exactly when the classifying morphism is a closed immersion, for reduced `U` and surjective `g`.
* `AlgebraicGeometry.Scheme.Modules.nashModificationQuotientPullbackIso`: the compatibility
  of the given quotient with the pullback of the universal quotient along the lift.
* `AlgebraicGeometry.Scheme.Modules.isIso_pullback_map_nashModificationQuotientπ`: over the locally
  free open, the universal quotient is an isomorphism.
* `AlgebraicGeometry.Scheme.Modules.isIso_pullback_preimage_ι_map_nashModificationQuotientπ`: the
  same over the inverse image `π_N⁻¹(U)` of the locally free open.
* `AlgebraicGeometry.Scheme.Modules.existsUnique_comp_nashModificationToBase_eq`: the universal
  property for scheme-theoretically dense inverse images of the locally free open.
* `existsUnique_iso_comp_eq_of_isSchemeTheoreticallyDominant_preimage`: uniqueness of the locally
  free quotient.
* `AlgebraicGeometry.Scheme.Modules.existsUnique_iso_comp_eq_of_dense`: quotient uniqueness for
  reduced schemes.
* `AlgebraicGeometry.Scheme.Modules.existsUnique_comp_nashModificationToBase_eq_of_dense`: the
  universal property for reduced schemes.
* `AlgebraicGeometry.Scheme.Modules.isIso_nashModificationLift_of_existsUnique`: the universal
  property characterizes the Nash modification with its universal quotient.

## References

* A. Nobile, *Notes on Nash modification*, arXiv:2404.09102, Sections 2 and 3.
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

/-- Over the inverse image of the locally free open, a morphism to the Grassmannian over `g` is
the section `U ⟶ G(r, F)` composed with the restriction of `g`. -/
theorem preimage_ι_comp_eq_nashModificationSection
    (f : Z ⟶ grassmannian F r) (hf : f ≫ grassmannianToBase F r = g) :
    (g ⁻¹ᵁ U).ι ≫ f = (g ∣_ U) ≫ nashModificationSection F r U hF hr :=
  eq_comp_nashModificationSection F r U hF hr (g ∣_ U) _ (by simp [hf])

variable [IsSchemeTheoreticallyDominant (g ⁻¹ᵁ U).ι]

include hF hr in
/-- **Uniqueness of morphisms to the Grassmannian over a dense preimage of `U`.** If `g⁻¹(U)` is
scheme-theoretically dense in `Z`, two morphisms `Z ⟶ G(r, F)` over `g` are equal. -/
theorem grassmannian_hom_ext_of_isSchemeTheoreticallyDominant {f₁ f₂ : Z ⟶ grassmannian F r}
    (hf₁ : f₁ ≫ grassmannianToBase F r = g) (hf₂ : f₂ ≫ grassmannianToBase F r = g) :
    f₁ = f₂ :=
  TauCeti.ext_of_isSchemeTheoreticallyDominant (g ⁻¹ᵁ U).ι (grassmannianToBase F r)
    (hf₁.trans hf₂.symm)
    ((preimage_ι_comp_eq_nashModificationSection F r U hF hr g f₁ hf₁).trans
      (preimage_ι_comp_eq_nashModificationSection F r U hF hr g f₂ hf₂).symm)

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
  exact grassmannian_hom_ext_of_isSchemeTheoreticallyDominant F r U hF hr g h₁ h₂

/-- The classifying map of any quotient over `g` factors through the scheme-theoretic image of
the identity quotient on `U`. -/
private theorem ker_nashModificationι_le (f : Z ⟶ grassmannian F r)
    (hf : f ≫ grassmannianToBase F r = g) :
    (nashModificationι F r U hF hr).ker ≤ f.ker := by
  rw [Scheme.IdealSheafData.ker_subschemeι]
  exact Scheme.Hom.ker_le_ker_of_comp_eq (g ⁻¹ᵁ U).ι f (g ∣_ U) _
    (preimage_ι_comp_eq_nashModificationSection F r U hF hr g f hf)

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

/-- Over `g⁻¹(U)`, the lift is the restriction of `g` followed by the inclusion of `U` into the Nash
modification. -/
@[reassoc (attr := simp)]
theorem preimage_ι_nashModificationLift :
    (g ⁻¹ᵁ U).ι ≫ nashModificationLift F r U hF hr g q hq =
      g ∣_ U ≫ toNashModification F r U hF hr := by
  rw [← cancel_mono (nashModificationι F r U hF hr), Category.assoc, nashModificationLift_ι,
    Category.assoc, Scheme.Hom.toImage_imageι]
  exact preimage_ι_comp_eq_nashModificationSection F r U hF hr g _ (by simp)

/-- **The lift is unique.** Every morphism to the Nash modification over `g` is the lift defined by
`q`. -/
theorem eq_nashModificationLift (f : Z ⟶ nashModification F r U hF hr)
    (hf : f ≫ nashModificationToBase F r U hF hr = g) :
    f = nashModificationLift F r U hF hr g q hq :=
  nashModification_hom_ext F r U hF hr g hf (nashModificationLift_toBase ..)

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

/-- **When the lift is an isomorphism.** If `U` is reduced and `g` is surjective, the lift
`Z ⟶ N(X, F, r, U)` is an isomorphism exactly when the morphism `Z ⟶ G(r, F)` classifying `q` is a
closed immersion. -/
theorem isIso_nashModificationLift_iff [IsReduced U] [Surjective g] :
    IsIso (nashModificationLift F r U hF hr g q hq) ↔
      IsClosedImmersion (q.grassmannianClassifyingHom hq) := by
  let f := nashModificationLift F r U hF hr g q hq
  let π := nashModificationToBase F r U hF hr
  rw [← nashModificationLift_ι F r U hF hr g q hq, IsClosedImmersion.comp_iff]
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  -- The closed range of the lift contains the dense part of `N(X, F, r, U)` over `U`: a point `z`
  -- there is hit by any `y` with `g y = π_N z`, as `π_N` is injective over `U`.
  have hsurj : Function.Surjective f := by
    refine Set.range_eq_univ.mp (Set.eq_univ_of_univ_subset ?_)
    rw [← (dense_preimage_nashModificationToBase F r U hF hr).closure_eq]
    refine f.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr fun z hz ↦ ?_
    obtain ⟨y, hy⟩ := g.surjective (π z)
    have hfy : π (f y) = π z := by
      rw [← Scheme.Hom.comp_apply, nashModificationLift_toBase, hy]
    have hfyU : f y ∈ π ⁻¹ᵁ U := by
      rw [Scheme.Hom.mem_preimage, hfy]
      exact hz
    refine ⟨y, congrArg Subtype.val ((π ∣_ U).isOpenEmbedding.injective
      (a₁ := (⟨f y, hfyU⟩ : (π ⁻¹ᵁ U).toScheme)) (a₂ := (⟨z, hz⟩ : (π ⁻¹ᵁ U).toScheme))
      (Subtype.ext ?_))⟩
    exact (morphismRestrict_base_coe π U _).trans
      (hfy.trans (morphismRestrict_base_coe π U (⟨z, hz⟩ : (π ⁻¹ᵁ U).toScheme)).symm)
  have : Surjective f := ⟨hsurj⟩
  exact isIso_of_isClosedImmersion_of_surjective f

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

/-- Over `U`, the universal quotient of the Nash modification is an isomorphism: its pullback along
`U ⟶ N(X, F, r, U)` is one. -/
instance isIso_pullback_map_nashModificationQuotientπ :
    IsIso ((pullback (toNashModification F r U hF hr)).map
      (nashModificationQuotientπ F r U hF hr)) := by
  have h := (nashModificationQuotientRestrictIso F r U hF hr).isIso_hom
  rw [nashModificationQuotientRestrictIso_hom] at h
  simpa only [isIso_comp_left_iff] using h

/-- Over `U`, the universal quotient of the Nash modification is an isomorphism: its pullback along
the inclusion of `π_N⁻¹(U)` is one. -/
instance isIso_pullback_preimage_ι_map_nashModificationQuotientπ :
    IsIso ((pullback (nashModificationToBase F r U hF hr ⁻¹ᵁ U).ι).map
      (nashModificationQuotientπ F r U hF hr)) := by
  have h : (nashModificationRestrictIso F r U hF hr).hom ≫ toNashModification F r U hF hr =
      (nashModificationToBase F r U hF hr ⁻¹ᵁ U).ι := by
    rw [← nashModificationRestrictIso_inv_ι, Iso.hom_inv_id_assoc]
  exact (NatIso.isIso_map_iff (pullbackComp _ _ ≪≫ pullbackCongr h) _).mp
    (Functor.map_isIso (pullback _) _)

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

/-- **The universal property characterizes the Nash modification.** Let `X₁` be a reduced scheme and
`p : X₁ ⟶ X` a morphism for which `p⁻¹(U)` is scheme-theoretically dense, and `q₁ : p^* F ⟶ Q₁` a
locally free quotient of rank `r`. If `(X₁, p, q₁)` has the universal property of the Nash
modification of `F` along a reduced open `U`, for reduced test schemes, then the lift
`X₁ ⟶ N(X, F, r, U)` defined by `q₁` is an isomorphism. It is the only morphism over `X`, by
`AlgebraicGeometry.Scheme.Modules.nashModification_hom_ext`. -/
theorem isIso_nashModificationLift_of_existsUnique [IsReduced U] {X₁ : Scheme.{u}} [IsReduced X₁]
    (p : X₁ ⟶ X) [IsSchemeTheoreticallyDominant (p ⁻¹ᵁ U).ι]
    {Q₁ : FiniteLocallyFreeSheaf X₁} (q₁ : (pullback p).obj F ⟶ Q₁.obj) [Epi q₁]
    (hq₁ : ∀ x, Q₁.rank x = r)
    (H : ∀ {Z : Scheme.{u}} [IsReduced Z] (g : Z ⟶ X), Dense (g ⁻¹ᵁ U : Set Z) →
      ∀ {Q : FiniteLocallyFreeSheaf Z} (q : (pullback g).obj F ⟶ Q.obj) [Epi q],
        (∀ x, Q.rank x = r) → ∃! l : Z ⟶ X₁, ∃ hl : l ≫ p = g,
          ∃ e : Q.obj ≅ (pullback l).obj Q₁.obj, q ≫ e.hom = (pullbackCongr hl.symm).hom.app F ≫
            (pullbackComp l p).inv.app F ≫ (pullback l).map q₁) :
    IsIso (nashModificationLift F r U hF hr p q₁ hq₁) := by
  have hD : Dense (p ⁻¹ᵁ U : Set X₁) := by
    have := IsSchemeTheoreticallyDominant.isDominant_of_isReduced (p ⁻¹ᵁ U).ι
    simpa only [DenseRange, Scheme.Opens.range_ι] using (p ⁻¹ᵁ U).ι.denseRange
  -- Compatibility with the quotients is automatic for a morphism over `X`.
  have hcompat {Z : Scheme.{u}} [IsReduced Z] (g : Z ⟶ X) (hg : Dense (g ⁻¹ᵁ U : Set Z))
      {Q : FiniteLocallyFreeSheaf Z} (q : (pullback g).obj F ⟶ Q.obj) [Epi q]
      (hq : ∀ x, Q.rank x = r) (l : Z ⟶ X₁) (hl : l ≫ p = g) :
      ∃ e : Q.obj ≅ (pullback l).obj Q₁.obj, q ≫ e.hom = (pullbackCongr hl.symm).hom.app F ≫
        (pullbackComp l p).inv.app F ≫ (pullback l).map q₁ :=
    (existsUnique_iso_comp_eq_of_dense F r U hF hr g hg q hq
      (Q' := ⟨_, isFiniteLocallyFree_pullback l Q₁.property⟩)
      ((pullbackCongr hl.symm).hom.app F ≫ (pullbackComp l p).inv.app F ≫ (pullback l).map q₁)
      fun x ↦ (FiniteLocallyFreeSheaf.rank_mk_pullback_obj_apply _ _ _ _).trans (hq₁ _)).exists
  let π := nashModificationToBase F r U hF hr
  obtain ⟨s, ⟨hs, -⟩, -⟩ := H π (dense_preimage_nashModificationToBase F r U hF hr)
    (nashModificationQuotientπ F r U hF hr) (rank_nashModificationQuotient F r U hF hr)
  have hl := nashModificationLift_toBase F r U hF hr p q₁ hq₁
  have : IsSchemeTheoreticallyDominant (π ⁻¹ᵁ U).ι :=
    isSchemeTheoreticallyDominant_preimage_nashModificationToBase F r U hF hr le_rfl
  refine ⟨s, (H p hD q₁ hq₁).unique ?_ ?_, nashModification_hom_ext F r U hF hr π ?_ ?_⟩
  · have h : (nashModificationLift F r U hF hr p q₁ hq₁ ≫ s) ≫ p = p := by
      rw [Category.assoc, hs, hl]
    exact ⟨h, hcompat p hD q₁ hq₁ _ h⟩
  · exact ⟨Category.id_comp p, hcompat p hD q₁ hq₁ _ (Category.id_comp p)⟩
  · rw [Category.assoc, hl, hs]
  · exact Category.id_comp π

end

end AlgebraicGeometry.Scheme.Modules
