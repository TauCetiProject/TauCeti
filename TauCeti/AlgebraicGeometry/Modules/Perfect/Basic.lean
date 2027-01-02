/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Basic
public import TauCeti.AlgebraicGeometry.Modules.StrictlyPerfect.Basic
public import TauCeti.AlgebraicGeometry.Modules.StrictlyPerfect.LocalLifting

/-!
# Perfect complexes and perfect objects on a scheme

Let `X` be an arbitrary scheme. A cochain complex `K` of `𝒪_X`-modules is **perfect**
(`AlgebraicGeometry.Scheme.Modules.isPerfectComplex`) if every point of `X` has an open
neighbourhood `U` carrying a strictly perfect complex `P`
(`AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect`) and a quasi-isomorphism `P ⟶ K|_U`. An
object `E` of the derived category `D(𝒪_X)` is **perfect**
(`AlgebraicGeometry.Scheme.Modules.isPerfect`) if every point has an open neighbourhood `U`
carrying a strictly perfect `P` with `P ≅ E|_U` in `D(𝒪_U)`, where `E|_U` is the derived
restriction `AlgebraicGeometry.Scheme.Hom.derivedRestrict`. This is Stacks, Definition 20.49.1
(Tag 08CM); the local criterion holds on every scheme, with no finiteness hypothesis on `X`.

Here the local derived categories `D(𝒪_U)` are Mathlib's standard model
`HasDerivedCategory.standard`, and `D(𝒪_X)` is any model. Most statements on complexes do not
mention a derived category at all.

## Main results

* `isPerfect_Q_obj_iff`: a complex is perfect exactly when its image in `D(𝒪_X)` is perfect,
  a consequence of the local lifting lemmas for strictly perfect complexes (Stacks, Tag 08C9).
  So `E` is perfect exactly when some, equivalently every, complex representing it is perfect
  (`isPerfect_iff_exists_isPerfectComplex`), and perfectness of complexes is invariant under
  quasi-isomorphism (`isPerfectComplex_iff_of_quasiIso`).
* `isPerfect_iff_exists_free`: perfect objects are locally represented by bounded complexes of
  finite free modules (Stacks, Lemma 20.49.3, Tag 0BCJ).
* `exists_isAffineOpen_of_isPerfect`: the neighbourhoods carrying the strictly perfect complexes
  may be taken affine, and any models of their derived categories may be used.
* `isPerfect_derivedRestrict`, `isPerfect_of_forall_exists_isPerfect_derivedRestrict`,
  `isPerfect_iff_of_isOpenCover`: perfectness is preserved by restriction along open immersions and
  is local on `X`; likewise `isPerfectComplex_restrict` and `isPerfectComplex_iff_of_isOpenCover`
  for complexes.
* `isPerfect_isTriangulated`: the perfect objects form a triangulated subcategory of `D(𝒪_X)`,
  closed under isomorphisms; it contains zero, is closed under shifts, and two vertices of a
  distinguished triangle being perfect forces the third to be (Stacks, Lemma 20.49.7, Tag 08CR).
* `isStrictlyPerfect_le_isPerfectComplex`, `isPerfect_Q_obj_of_isStrictlyPerfect`,
  `isPerfect_singleFunctor_obj`: strictly perfect complexes, and finite locally free sheaves in
  one degree, are perfect.
* `isPerfectComplex_iff_exists_quasiIso_of_forall_eq_top`,
  `isPerfect_iff_exists_isStrictlyPerfect_of_forall_eq_top`: if every open neighbourhood of some
  point is all of `X`, as for the closed point of the spectrum of a local ring, perfect complexes
  and objects have global strictly perfect models.
* `TauCeti.AlgebraicGeometry.Coherent.DQCoh.of_isPerfect`: perfect objects lie in
  `D_QCoh(𝒪_X)`.
* `isPerfect_mapDerivedCategory_tilde_obj` and
  `exists_isPerfect_mapDerivedCategory_tilde_obj_iso`: on `Spec A`, the derived tilde of a
  perfect object of `D(A)` (`TauCeti.DerivedDeRham.IsPerfect`) is perfect, and an object of
  `D(𝒪_{Spec A})` represented by a strictly perfect complex is the derived tilde of a perfect
  object of `D(A)`; `AlgebraicGeometry.IsAffineOpen.exists_isPerfect_iso_derivedRestrict_fromSpec`
  applies this to an affine open of a scheme.

## References

* [The Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM), the definition.
* [The Stacks Project, Tag 08CR](https://stacks.math.columbia.edu/tag/08CR), triangles.
* [The Stacks Project, Tag 08C9](https://stacks.math.columbia.edu/tag/08C9), local lifting.
* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived categories*,
  Definition 2.2.10.
-/

public section

open CategoryTheory Limits Pretriangulated DerivedCategory

namespace AlgebraicGeometry.Scheme.Modules

universe w w' w'' u

section Complex

variable {X Y : Scheme.{u}}

/-- A cochain complex `K` of `𝒪_X`-modules is **perfect** if every point of `X` has an open
neighbourhood `U` with a strictly perfect complex `P` on `U` and a quasi-isomorphism from `P` to
the restriction `K|_U` (Stacks, Definition 20.49.1, Tag 08CM). -/
def isPerfectComplex (X : Scheme.{u}) : ObjectProperty (CochainComplex X.Modules ℤ) :=
  fun K ↦ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ P : CochainComplex U.toScheme.Modules ℤ,
    isStrictlyPerfect U P ∧
      ∃ f : P ⟶ ((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).obj K, QuasiIso f

/-- Unfolding of `isPerfectComplex`. -/
theorem isPerfectComplex_iff (K : CochainComplex X.Modules ℤ) :
    isPerfectComplex X K ↔ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      ∃ P : CochainComplex U.toScheme.Modules ℤ, isStrictlyPerfect U P ∧
        ∃ f : P ⟶ ((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).obj K, QuasiIso f :=
  Iff.rfl

/-- A quasi-isomorphism from a strictly perfect complex on `V` to the restriction of `K` along an
open immersion `g : V ⟶ X` restricts, along an open immersion `φ : W ⟶ V`, to such a
quasi-isomorphism on `W` for the restriction of `K` along `φ ≫ g`. -/
private theorem exists_quasiIso_restrict_restrict {V W : Scheme.{u}} (g : V ⟶ X)
    [IsOpenImmersion g] (φ : W ⟶ V) [IsOpenImmersion φ] (k : W ⟶ X) [IsOpenImmersion k]
    (hk : φ ≫ g = k) {K : CochainComplex X.Modules ℤ} {P : CochainComplex V.Modules ℤ}
    (hP : isStrictlyPerfect V P)
    (f : P ⟶ ((restrictFunctor g).mapHomologicalComplex (.up ℤ)).obj K) [QuasiIso f] :
    ∃ P' : CochainComplex W.Modules ℤ, isStrictlyPerfect W P' ∧
      ∃ f' : P' ⟶ ((restrictFunctor k).mapHomologicalComplex (.up ℤ)).obj K, QuasiIso f' :=
  ⟨_, isStrictlyPerfect_restrict φ hP, ((restrictFunctor φ).mapHomologicalComplex _).map f ≫
    (Functor.mapHomologicalComplexCompIso
      ((restrictFunctorComp φ g).symm ≪≫ restrictFunctorCongr hk) _).hom.app K, inferInstance⟩

/-- The perfectness of a complex may be tested on open immersions into `X`. -/
theorem isPerfectComplex_iff_exists_isOpenImmersion (K : CochainComplex X.Modules ℤ) :
    isPerfectComplex X K ↔ ∀ x : X, ∃ (V : Scheme.{u}) (j : V ⟶ X) (_ : IsOpenImmersion j),
      x ∈ j.opensRange ∧ ∃ P : CochainComplex V.Modules ℤ, isStrictlyPerfect V P ∧
        ∃ f : P ⟶ ((restrictFunctor j).mapHomologicalComplex (.up ℤ)).obj K, QuasiIso f := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨U, hx, P, hP, f, hf⟩ := h x
    exact ⟨U, U.ι, inferInstance, by rwa [Scheme.Opens.opensRange_ι], P, hP, f, hf⟩
  · obtain ⟨V, j, _, hx, P, hP, f, _⟩ := h x
    exact ⟨j.opensRange, hx, exists_quasiIso_restrict_restrict j j.isoOpensRange.inv _
      j.isoOpensRange_inv_comp hP f⟩

/-- A strictly perfect complex is perfect. -/
theorem isStrictlyPerfect_le_isPerfectComplex (X : Scheme.{u}) :
    isStrictlyPerfect X ≤ isPerfectComplex X :=
  fun _ hK _ ↦ ⟨⊤, trivial, _, isStrictlyPerfect_restrict _ hK, 𝟙 _, inferInstance⟩

/-- Perfectness of complexes is invariant under isomorphism of complexes. -/
instance (X : Scheme.{u}) : (isPerfectComplex X).IsClosedUnderIsomorphisms where
  of_iso e h x := by
    obtain ⟨U, hx, P, hP, f, _⟩ := h x
    exact ⟨U, hx, P, hP,
      f ≫ ((restrictFunctor U.ι).mapHomologicalComplex _).map e.hom, inferInstance⟩

end Complex

section Derived

variable {X Y : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- An object `E` of the derived category `D(𝒪_X)` is **perfect** if every point of `X` has an
open neighbourhood `U` with a strictly perfect complex `P` on `U` and an isomorphism of `P` with
the derived restriction `E|_U` in `D(𝒪_U)` (Stacks, Definition 20.49.1, Tag 08CM). Here `D(𝒪_U)`
is Mathlib's standard model `HasDerivedCategory.standard`. -/
def isPerfect (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules] :
    ObjectProperty (DerivedCategory X.Modules) :=
  fun E ↦ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ P : CochainComplex U.toScheme.Modules ℤ,
    isStrictlyPerfect U P ∧
      letI := HasDerivedCategory.standard U.toScheme.Modules
      Nonempty (Q.obj P ≅ U.ι.derivedRestrict.obj E)

/-- Unfolding of `isPerfect`. -/
theorem isPerfect_iff (E : DerivedCategory X.Modules) :
    isPerfect X E ↔ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ P : CochainComplex U.toScheme.Modules ℤ,
      isStrictlyPerfect U P ∧
        letI := HasDerivedCategory.standard U.toScheme.Modules
        Nonempty (Q.obj P ≅ U.ι.derivedRestrict.obj E) :=
  Iff.rfl

/-- The perfectness of an object of `D(𝒪_X)` may be tested on open immersions into `X`. -/
theorem isPerfect_iff_exists_isOpenImmersion (E : DerivedCategory X.Modules) :
    isPerfect X E ↔ ∀ x : X, ∃ (V : Scheme.{u}) (j : V ⟶ X) (_ : IsOpenImmersion j),
      x ∈ j.opensRange ∧ ∃ P : CochainComplex V.Modules ℤ, isStrictlyPerfect V P ∧
        letI := HasDerivedCategory.standard V.Modules
        Nonempty (Q.obj P ≅ j.derivedRestrict.obj E) := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨U, hx, P, hP, he⟩ := h x
    exact ⟨U, U.ι, inferInstance, by rwa [Scheme.Opens.opensRange_ι], P, hP, he⟩
  · obtain ⟨V, j, _, hx, P, hP, ⟨e⟩⟩ := h x
    let := HasDerivedCategory.standard V.Modules
    let := HasDerivedCategory.standard j.opensRange.toScheme.Modules
    exact ⟨j.opensRange, hx, _, isStrictlyPerfect_restrict _ hP,
      ⟨Scheme.Hom.restrictIsoDerivedRestrict j j.isoOpensRange.inv _ j.isoOpensRange_inv_comp e⟩⟩

/-- The open neighbourhoods in the definition of a perfect object may be taken affine, and any
model of the derived categories `D(𝒪_U)` may be used. -/
theorem exists_isAffineOpen_of_isPerfect
    [∀ U : X.Opens, HasDerivedCategory.{w'} U.toScheme.Modules] {E : DerivedCategory X.Modules}
    (hE : isPerfect X E) (x : X) : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
      ∃ P : CochainComplex U.toScheme.Modules ℤ, isStrictlyPerfect U P ∧
        Nonempty (Q.obj P ≅ U.ι.derivedRestrict.obj E) := by
  obtain ⟨V, hx, P, hP, ⟨e⟩⟩ := hE x
  obtain ⟨U, hU, hxU, hUV⟩ : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ U ≤ V :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens hx
  let := HasDerivedCategory.standard V.toScheme.Modules
  exact ⟨U, hU, hxU, _, isStrictlyPerfect_restrict (X.homOfLE hUV) hP,
    ⟨Scheme.Hom.restrictIsoDerivedRestrict V.ι (X.homOfLE hUV) U.ι (X.homOfLE_ι hUV) e⟩⟩

/-- Perfectness is invariant under isomorphism in `D(𝒪_X)`. -/
instance (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules] :
    (isPerfect X).IsClosedUnderIsomorphisms where
  of_iso e h x := by
    obtain ⟨U, hx, P, hP, ⟨e'⟩⟩ := h x
    let := HasDerivedCategory.standard U.toScheme.Modules
    exact ⟨U, hx, P, hP, ⟨e' ≪≫ U.ι.derivedRestrict.mapIso e⟩⟩

/-- Perfectness is preserved by derived restriction along an open immersion. -/
theorem isPerfect_derivedRestrict [HasDerivedCategory.{w'} Y.Modules] (f : Y ⟶ X)
    [IsOpenImmersion f] {E : DerivedCategory X.Modules} (hE : isPerfect X E) :
    isPerfect Y (f.derivedRestrict.obj E) := by
  intro y
  obtain ⟨U, hy, P, hP, ⟨e⟩⟩ := hE (f y)
  let := HasDerivedCategory.standard U.toScheme.Modules
  let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
  -- Both restrictions of `E` to `f ⁻¹ᵁ U` factor through `U`, along `f ∣_ U`.
  exact ⟨f ⁻¹ᵁ U, hy, _, isStrictlyPerfect_restrict _ hP,
    ⟨Scheme.Hom.restrictIsoDerivedRestrict U.ι (f ∣_ U) _ (morphismRestrict_ι f U) e ≪≫
      ((Scheme.Hom.derivedRestrictComp (f ⁻¹ᵁ U).ι f _ rfl).app E).symm⟩⟩

/-- An object of `D(𝒪_X)` is perfect if every point of `X` lies in the image of an open immersion
along which the object restricts to a perfect object, in some model of the derived category. -/
theorem isPerfect_of_forall_exists_isPerfect_derivedRestrict {E : DerivedCategory X.Modules}
    (h : ∀ x : X, ∃ (V : Scheme.{u}) (j : V ⟶ X) (_ : IsOpenImmersion j)
      (_ : HasDerivedCategory.{w'} V.Modules),
      x ∈ j.opensRange ∧ isPerfect V (j.derivedRestrict.obj E)) : isPerfect X E := by
  refine (isPerfect_iff_exists_isOpenImmersion E).2 fun x ↦ ?_
  obtain ⟨V, j, _, _, ⟨v, hv⟩, hV⟩ := h x
  obtain ⟨W, hW, P, hP, ⟨e⟩⟩ := hV v
  let := HasDerivedCategory.standard W.toScheme.Modules
  exact ⟨W, W.ι ≫ j, inferInstance, ⟨⟨v, hW⟩, hv⟩, P, hP,
    ⟨e ≪≫ (Scheme.Hom.derivedRestrictComp W.ι j _ rfl).app E⟩⟩

/-- Perfectness is local: for an open cover `U` of `X`, an object of `D(𝒪_X)` is perfect exactly
when its derived restriction to every `U i` is. -/
theorem isPerfect_iff_of_isOpenCover {ι : Type*} {U : ι → X.Opens}
    (hU : TopologicalSpace.IsOpenCover U) [∀ i, HasDerivedCategory.{w'} (U i).toScheme.Modules]
    (E : DerivedCategory X.Modules) :
    isPerfect X E ↔ ∀ i, isPerfect (U i) ((U i).ι.derivedRestrict.obj E) := by
  refine ⟨fun h i ↦ isPerfect_derivedRestrict _ h,
    fun h ↦ isPerfect_of_forall_exists_isPerfect_derivedRestrict fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := hU.exists_mem x
  exact ⟨U i, (U i).ι, inferInstance, inferInstance, by rwa [Scheme.Opens.opensRange_ι], h i⟩

-- Change the model on a cover member before applying the single-universe open-cover criterion.
private theorem isPerfect_derivedRestrict_changeModel (S : X.Opens)
    (d₁ : HasDerivedCategory.{w'} S.toScheme.Modules)
    (d₂ : HasDerivedCategory.{w''} S.toScheme.Modules) (K : DerivedCategory X.Modules)
    (h : letI := d₁; isPerfect S (S.ι.derivedRestrict.obj K)) :
    letI := d₂; isPerfect S (S.ι.derivedRestrict.obj K) := by
  let := d₂
  -- The restriction lemmas have anonymous instance binders, so supply the two models here.
  exact (isPerfect S).prop_of_iso
    ((@Scheme.Hom.derivedRestrictComp (X := S) (Y := S) (Z := X) d₂ d₁ _ (𝟙 _) S.ι S.ι
      (Category.id_comp _) _ _ _).app K)
    (@isPerfect_derivedRestrict (X := S) (Y := S) d₁ d₂ (𝟙 _) _ _ h)

/-- Perfectness is local on a two-open cover: an object of `D(𝒪_X)` is perfect exactly when
its derived restrictions to both opens are perfect. -/
theorem isPerfect_iff_of_sup_eq_top {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    [dU : HasDerivedCategory.{w'} U.toScheme.Modules]
    [dV : HasDerivedCategory.{w''} V.toScheme.Modules] (K : DerivedCategory X.Modules) :
    isPerfect X K ↔ isPerfect U (U.ι.derivedRestrict.obj K) ∧
      isPerfect V (V.ι.derivedRestrict.obj K) := by
  refine ⟨fun h ↦ ⟨isPerfect_derivedRestrict _ h, isPerfect_derivedRestrict _ h⟩, fun ⟨hU, hV⟩ ↦ ?_⟩
  let W : Bool → X.Opens := fun b ↦ bif b then U else V
  let (b : Bool) := HasDerivedCategory.standard (W b).toScheme.Modules
  apply (isPerfect_iff_of_isOpenCover (U := W)
    (.mk (by simpa [W, iSup_bool_eq] using hUV)) K).2
  rw [Bool.forall_bool]
  exact ⟨isPerfect_derivedRestrict_changeModel V (d₁ := dV) (d₂ := .standard _) K hV,
    isPerfect_derivedRestrict_changeModel U (d₁ := dU) (d₂ := .standard _) K hU⟩

/-- **Perfect complexes represent perfect objects.** A complex `K` is perfect exactly when its
image in `D(𝒪_X)` is perfect. -/
@[simp]
theorem isPerfect_Q_obj_iff (K : CochainComplex X.Modules ℤ) :
    isPerfect X (Q.obj K) ↔ isPerfectComplex X K := by
  refine ⟨fun h ↦ (isPerfectComplex_iff_exists_isOpenImmersion K).2 fun x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨U, hx, P, hP, ⟨e⟩⟩ := h x
    let := HasDerivedCategory.standard U.toScheme.Modules
    obtain ⟨hb, hfl⟩ := (isStrictlyPerfect_iff P).1 hP
    obtain ⟨V, j, _, ⟨v, hv⟩, g, hg⟩ := exists_restrict_mapDerivedCategory_eq hb hfl
      (e.hom ≫ (restrictFunctor U.ι).mapDerivedCategoryFactors.hom.app K) ⟨x, hx⟩
    let := HasDerivedCategory.standard V.Modules
    have hg := @hg _
    -- The chain map `g` represents an isomorphism in `D(𝒪_V)`, so it is a quasi-isomorphism.
    have : IsIso (Q.map g) := by
      have : IsIso ((restrictFunctor j).mapDerivedCategoryFactors.hom.app P ≫ Q.map g) := by
        rw [← hg]
        infer_instance
      exact IsIso.of_isIso_comp_left ((restrictFunctor j).mapDerivedCategoryFactors.hom.app P) _
    have := (isIso_Q_map_iff_quasiIso _ g).1 this
    exact ⟨V, j ≫ U.ι, inferInstance, ⟨v, by simp [hv]⟩, _, isStrictlyPerfect_restrict j hP,
      g ≫ (Functor.mapHomologicalComplexCompIso (restrictFunctorComp j U.ι).symm _).hom.app K,
      inferInstance⟩
  · obtain ⟨U, hx, P, hP, f, _⟩ := h x
    let := HasDerivedCategory.standard U.toScheme.Modules
    have := (isIso_Q_map_iff_quasiIso _ f).2 inferInstance
    exact ⟨U, hx, P, hP,
      ⟨asIso (Q.map f) ≪≫ ((restrictFunctor U.ι).mapDerivedCategoryFactors.app K).symm⟩⟩

/-- The image in `D(𝒪_X)` of a strictly perfect complex is perfect. -/
theorem isPerfect_Q_obj_of_isStrictlyPerfect {K : CochainComplex X.Modules ℤ}
    (hK : isStrictlyPerfect X K) : isPerfect X (Q.obj K) :=
  (isPerfect_Q_obj_iff K).2 (isStrictlyPerfect_le_isPerfectComplex X K hK)

/-- An object of `D(𝒪_X)` is perfect exactly when it is represented by a perfect complex. -/
theorem isPerfect_iff_exists_isPerfectComplex (E : DerivedCategory X.Modules) :
    isPerfect X E ↔ ∃ K : CochainComplex X.Modules ℤ, isPerfectComplex X K ∧
      Nonempty (Q.obj K ≅ E) := by
  refine ⟨fun h ↦ ⟨Q.objPreimage E, ?_, ⟨Q.objObjPreimageIso E⟩⟩, ?_⟩
  · exact (isPerfect_Q_obj_iff _).1 ((isPerfect X).prop_of_iso (Q.objObjPreimageIso E).symm h)
  · rintro ⟨K, hK, ⟨e⟩⟩
    exact (isPerfect X).prop_of_iso e ((isPerfect_Q_obj_iff K).2 hK)

/-- **Finite free local models** (Stacks, Lemma 20.49.3, Tag 0BCJ): an object of `D(𝒪_X)` is
perfect exactly when every point lies in the image of an open immersion `j : V ⟶ X` along which
the derived restriction is represented by a bounded complex of finite free `𝒪_V`-modules. -/
theorem isPerfect_iff_exists_free (E : DerivedCategory X.Modules) :
    isPerfect X E ↔ ∀ x : X, ∃ (V : Scheme.{u}) (j : V ⟶ X) (_ : IsOpenImmersion j),
      x ∈ j.opensRange ∧ ∃ P : CochainComplex V.Modules ℤ, CochainComplex.bounded _ P ∧
        (∀ i : ℤ, ∃ I : Type u, Finite I ∧ Nonempty (P.X i ≅ SheafOfModules.free I)) ∧
        letI := HasDerivedCategory.standard V.Modules
        Nonempty (Q.obj P ≅ j.derivedRestrict.obj E) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ (isPerfect_iff_exists_isOpenImmersion E).2 fun x ↦ ?_⟩
  · obtain ⟨U, hx, P, hP, ⟨e⟩⟩ := h x
    obtain ⟨W, hW, hfree⟩ := exists_restrict_free_of_isStrictlyPerfect hP ⟨x, hx⟩
    let := HasDerivedCategory.standard U.toScheme.Modules
    let := HasDerivedCategory.standard W.toScheme.Modules
    exact ⟨W, W.ι ≫ U.ι, inferInstance, ⟨⟨_, hW⟩, rfl⟩, _,
      (restrictFunctor W.ι).bounded_mapHomologicalComplex ((isStrictlyPerfect_iff P).1 hP).1,
      hfree, ⟨Scheme.Hom.restrictIsoDerivedRestrict U.ι W.ι _ rfl e⟩⟩
  · obtain ⟨V, j, _, hx, P, hP, hfree, he⟩ := h x
    refine ⟨V, j, inferInstance, hx, P, (isStrictlyPerfect_iff P).2 ⟨hP, fun i ↦ ?_⟩, he⟩
    obtain ⟨I, _, ⟨e⟩⟩ := hfree i
    exact (isFiniteLocallyFree V).prop_of_iso e.symm (isFiniteLocallyFree_free V I)

/-- A finite locally free `𝒪_X`-module placed in any degree is perfect. -/
theorem isPerfect_singleFunctor_obj {M : X.Modules} (hM : isFiniteLocallyFree X M) (n : ℤ) :
    isPerfect X ((singleFunctor X.Modules n).obj M) :=
  (isPerfect X).prop_of_iso ((singleFunctorIsoCompQ X.Modules n).app M).symm
    (isPerfect_Q_obj_of_isStrictlyPerfect (isStrictlyPerfect_single n hM))

/-- The perfect objects of `D(𝒪_X)` contain the zero object. -/
instance (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules] : (isPerfect X).ContainsZero where
  exists_zero := ⟨_, Q.map_isZero (isZero_zero _),
    isPerfect_Q_obj_of_isStrictlyPerfect (isStrictlyPerfect_zero X)⟩

/-- The perfect objects of `D(𝒪_X)` are closed under shifts. -/
instance (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules] :
    (isPerfect X).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun E hE x ↦ by
    obtain ⟨U, hx, P, hP, ⟨e⟩⟩ := hE x
    let := HasDerivedCategory.standard U.toScheme.Modules
    exact ⟨U, hx, P⟦a⟧, (isStrictlyPerfect U).le_shift a P hP,
      ⟨(Q.commShiftIso a).app P ≪≫ (shiftFunctor _ a).mapIso e ≪≫
        ((U.ι.derivedRestrict.commShiftIso a).app E).symm⟩⟩⟩

/-- Two perfect objects of `D(𝒪_X)` are represented by strictly perfect complexes on a common
open neighbourhood of each point. -/
private theorem exists_common {E₁ E₂ : DerivedCategory X.Modules} (h₁ : isPerfect X E₁)
    (h₂ : isPerfect X E₂) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ P₁ P₂ : CochainComplex U.toScheme.Modules ℤ,
      isStrictlyPerfect U P₁ ∧ isStrictlyPerfect U P₂ ∧
        letI := HasDerivedCategory.standard U.toScheme.Modules
        Nonempty (Q.obj P₁ ≅ U.ι.derivedRestrict.obj E₁) ∧
          Nonempty (Q.obj P₂ ≅ U.ι.derivedRestrict.obj E₂) := by
  obtain ⟨U₁, hx₁, P₁, hP₁, ⟨e₁⟩⟩ := h₁ x
  obtain ⟨U₂, hx₂, P₂, hP₂, ⟨e₂⟩⟩ := h₂ x
  let := HasDerivedCategory.standard U₁.toScheme.Modules
  let := HasDerivedCategory.standard U₂.toScheme.Modules
  let := HasDerivedCategory.standard (U₁ ⊓ U₂).toScheme.Modules
  exact ⟨U₁ ⊓ U₂, ⟨hx₁, hx₂⟩, _, _, isStrictlyPerfect_restrict _ hP₁,
    isStrictlyPerfect_restrict _ hP₂,
    ⟨Scheme.Hom.restrictIsoDerivedRestrict U₁.ι (X.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) _
      (X.homOfLE_ι _) e₁⟩,
    ⟨Scheme.Hom.restrictIsoDerivedRestrict U₂.ι (X.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) _
      (X.homOfLE_ι _) e₂⟩⟩

/-- In a distinguished triangle of `D(𝒪_X)` whose first two vertices are perfect, the third
vertex is perfect (Stacks, Lemma 20.49.7, Tag 08CR). -/
instance (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules] :
    (isPerfect X).IsTriangulatedClosed₃ :=
  ObjectProperty.IsTriangulatedClosed₃.mk' fun T hT h₁ h₂ ↦ by
    refine (isPerfect_iff_exists_isOpenImmersion _).2 fun x ↦ ?_
    obtain ⟨U, hx, P₁, P₂, hP₁, hP₂, ⟨e₁⟩, ⟨e₂⟩⟩ := exists_common h₁ h₂ x
    let := HasDerivedCategory.standard U.toScheme.Modules
    obtain ⟨hb, hfl⟩ := (isStrictlyPerfect_iff P₁).1 hP₁
    obtain ⟨V, j, _, ⟨v, hv⟩, g, hg⟩ := exists_restrict_mapDerivedCategory_eq hb hfl
      (e₁.hom ≫ U.ι.derivedRestrict.map T.mor₁ ≫ e₂.inv) ⟨x, hx⟩
    let := HasDerivedCategory.standard V.Modules
    have hg := @hg _
    let F := (restrictFunctor j).mapDerivedCategoryFactors
    have hg' : Q.map g = F.inv.app P₁ ≫
        j.derivedRestrict.map (e₁.hom ≫ U.ι.derivedRestrict.map T.mor₁ ≫ e₂.inv) ≫
          F.hom.app P₂ := by
      rw [hg, Iso.inv_hom_id_app_assoc]
    -- The image of the cone triangle of `g` and the restriction of `T` to `V` are distinguished
    -- triangles of `D(𝒪_V)` with isomorphic first morphisms.
    obtain ⟨e, -, -⟩ := exists_iso_of_arrow_iso _ _ (mappingCone_triangle_distinguished g)
      (j.derivedRestrict.map_distinguished _ (U.ι.derivedRestrict.map_distinguished _ hT))
      (Arrow.isoMk ((F.app P₁).symm ≪≫ j.derivedRestrict.mapIso e₁)
        ((F.app P₂).symm ≪≫ j.derivedRestrict.mapIso e₂) (by simp [hg']))
    exact ⟨V, j ≫ U.ι, inferInstance, ⟨v, by simp [hv]⟩, _,
      (isStrictlyPerfect _).prop_mappingCone g (isStrictlyPerfect_restrict j hP₁)
        (isStrictlyPerfect_restrict j hP₂),
      ⟨Triangle.π₃.mapIso e ≪≫ (Scheme.Hom.derivedRestrictComp j U.ι _ rfl).app T.obj₃⟩⟩

/-- The perfect objects form a triangulated subcategory of `D(𝒪_X)`: they contain zero, are
closed under shifts, and if two vertices of a distinguished triangle are perfect, so is the third
(Stacks, Lemma 20.49.7, Tag 08CR). -/
instance isPerfect_isTriangulated (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules] :
    (isPerfect X).IsTriangulated where
  toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃

end Derived

section ComplexProperties

variable {X Y : Scheme.{u}}

/-- Perfectness of complexes is invariant under quasi-isomorphism, unlike strict perfectness. -/
theorem isPerfectComplex_iff_of_quasiIso {K L : CochainComplex X.Modules ℤ} (f : K ⟶ L)
    [QuasiIso f] : isPerfectComplex X K ↔ isPerfectComplex X L := by
  let := HasDerivedCategory.standard X.Modules
  have := (isIso_Q_map_iff_quasiIso _ f).2 inferInstance
  rw [← isPerfect_Q_obj_iff, ← isPerfect_Q_obj_iff]
  exact (isPerfect X).prop_iff_of_iso (asIso (Q.map f))

/-- Perfectness of complexes is preserved by restriction along an open immersion. -/
theorem isPerfectComplex_restrict (f : Y ⟶ X) [IsOpenImmersion f]
    {K : CochainComplex X.Modules ℤ} (hK : isPerfectComplex X K) :
    isPerfectComplex Y (((restrictFunctor f).mapHomologicalComplex (.up ℤ)).obj K) := by
  let := HasDerivedCategory.standard X.Modules
  let := HasDerivedCategory.standard Y.Modules
  rw [← isPerfect_Q_obj_iff] at hK ⊢
  exact (isPerfect Y).prop_of_iso ((restrictFunctor f).mapDerivedCategoryFactors.app K)
    (isPerfect_derivedRestrict f hK)

/-- Perfectness of complexes is local: for an open cover `U` of `X`, a complex is perfect exactly
when its restriction to every `U i` is. -/
theorem isPerfectComplex_iff_of_isOpenCover {ι : Type*} {U : ι → X.Opens}
    (hU : TopologicalSpace.IsOpenCover U) (K : CochainComplex X.Modules ℤ) :
    isPerfectComplex X K ↔ ∀ i,
      isPerfectComplex (U i) (((restrictFunctor (U i).ι).mapHomologicalComplex (.up ℤ)).obj K) := by
  let := HasDerivedCategory.standard X.Modules
  let (i : ι) := HasDerivedCategory.standard (U i).toScheme.Modules
  simp only [← isPerfect_Q_obj_iff, isPerfect_iff_of_isOpenCover hU]
  exact forall_congr' fun i ↦ (isPerfect _).prop_iff_of_iso
    ((restrictFunctor (U i).ι).mapDerivedCategoryFactors.app K)

end ComplexProperties

section ClosedPoint

/-! ### Global models at a point whose only open neighbourhood is the whole scheme

If every open neighbourhood of some point of `X` is all of `X`, as for the closed point of the
spectrum of a local ring, the local models in the definition of perfectness are global. -/

variable {X : Scheme.{u}} {x : X}

/-- If every open neighbourhood of a point `x` of `X` is all of `X`, a complex is perfect exactly
when it receives a quasi-isomorphism from a strictly perfect complex on `X`. -/
theorem isPerfectComplex_iff_exists_quasiIso_of_forall_eq_top
    (hx : ∀ U : X.Opens, x ∈ U → U = ⊤) (K : CochainComplex X.Modules ℤ) :
    isPerfectComplex X K ↔ ∃ P : CochainComplex X.Modules ℤ, isStrictlyPerfect X P ∧
      ∃ f : P ⟶ K, QuasiIso f := by
  refine ⟨fun h ↦ ?_, fun ⟨P, hP, f, _⟩ ↦
    (isPerfectComplex_iff_of_quasiIso f).1 (isStrictlyPerfect_le_isPerfectComplex X P hP)⟩
  obtain ⟨U, hxU, P, hP, f, _⟩ := h x
  obtain rfl := hx U hxU
  -- transport the model on the open `⊤` to `X` along `X ≅ ⊤`
  obtain ⟨P', hP', f', _⟩ :=
    exists_quasiIso_restrict_restrict _ X.topIso.inv (𝟙 X) X.toIso_inv_ι hP f
  exact ⟨P', hP', f' ≫ ((NatIso.mapHomologicalComplex restrictFunctorId (.up ℤ)).app K ≪≫
    (Functor.mapHomologicalComplexIdIso _ _).app K).hom, inferInstance⟩

/-- If every open neighbourhood of a point `x` of `X` is all of `X`, an object of `D(𝒪_X)` is
perfect exactly when it is the image of a strictly perfect complex on `X`. -/
theorem isPerfect_iff_exists_isStrictlyPerfect_of_forall_eq_top
    [HasDerivedCategory.{w} X.Modules] (hx : ∀ U : X.Opens, x ∈ U → U = ⊤)
    (E : DerivedCategory X.Modules) :
    isPerfect X E ↔ ∃ P : CochainComplex X.Modules ℤ, isStrictlyPerfect X P ∧
      Nonempty (Q.obj P ≅ E) := by
  rw [isPerfect_iff_exists_isPerfectComplex]
  refine ⟨fun ⟨K, hK, ⟨e⟩⟩ ↦ ?_,
    fun ⟨P, hP, e⟩ ↦ ⟨P, isStrictlyPerfect_le_isPerfectComplex X P hP, e⟩⟩
  obtain ⟨P, hP, f, _⟩ := (isPerfectComplex_iff_exists_quasiIso_of_forall_eq_top hx K).1 hK
  have := (isIso_Q_map_iff_quasiIso _ f).2 inferInstance
  exact ⟨P, hP, ⟨asIso (Q.map f) ≪≫ e⟩⟩

end ClosedPoint

section Affine

variable {A : CommRingCat.{u}} [HasDerivedCategory.{w} (Spec A).Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- On `Spec A`, the derived tilde `M~` of a perfect object `M` of `D(A)` is perfect: a bounded
complex of finitely generated projective `A`-modules representing `M` has a strictly perfect
termwise tilde. -/
theorem isPerfect_mapDerivedCategory_tilde_obj {M : DerivedCategory (ModuleCat.{u} A)}
    (hM : TauCeti.DerivedDeRham.IsPerfect A M) :
    isPerfect (Spec A) ((tilde.functor A).mapDerivedCategory.obj M) := by
  obtain ⟨P, a, b, _, _, hfin, hproj, ⟨e⟩⟩ := (DerivedCategory.isPerfect_iff M).1 hM
  have hP : CochainComplex.bounded _ P := (CochainComplex.bounded_iff _ P).2 ⟨a, b, ‹_›, ‹_›⟩
  exact (isPerfect _).prop_of_iso (((tilde.functor A).mapDerivedCategoryFactors.app P).symm ≪≫
      (tilde.functor A).mapDerivedCategory.mapIso e)
    (isPerfect_Q_obj_of_isStrictlyPerfect (isStrictlyPerfect_tilde hP hfin hproj))

/-- On `Spec A`, an object of `D(𝒪_{Spec A})` represented by a strictly perfect complex is the
derived tilde of a perfect object of `D(A)`: the strictly perfect complex is the termwise tilde
of its complex of global sections, a bounded complex of finitely generated projective
`A`-modules. -/
theorem exists_isPerfect_mapDerivedCategory_tilde_obj_iso {E : DerivedCategory (Spec A).Modules}
    {P : CochainComplex (Spec A).Modules ℤ} (hP : isStrictlyPerfect (Spec A) P)
    (e : Q.obj P ≅ E) : ∃ M : DerivedCategory (ModuleCat.{u} A),
      TauCeti.DerivedDeRham.IsPerfect A M ∧
        Nonempty ((tilde.functor A).mapDerivedCategory.obj M ≅ E) := by
  obtain ⟨P', hP', hterms, ⟨e'⟩⟩ := (isStrictlyPerfect_spec_iff_exists_tilde P).1 hP
  have := fun i ↦ (hterms i).1
  have := fun i ↦ (hterms i).2
  exact ⟨Q.obj P', CochainComplex.isPerfect_Q_obj P' hP',
    ⟨(tilde.functor A).mapDerivedCategoryFactors.app P' ≪≫ Q.mapIso e' ≪≫ e⟩⟩

end Affine

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.IsAffineOpen

open Scheme.Modules

universe w w' w'' u

/-- On an affine open `W` of a scheme `X` on which a strictly perfect complex represents the
derived restriction of `E ∈ D(𝒪_X)`, the derived restriction of `E` to `Spec Γ(X, W)` along
`IsAffineOpen.fromSpec` is the derived tilde of a perfect object of `D(Γ(X, W))`. -/
theorem exists_isPerfect_iso_derivedRestrict_fromSpec {X : Scheme.{u}}
    [HasDerivedCategory.{w} X.Modules] {W : X.Opens} (hW : IsAffineOpen W)
    [HasDerivedCategory.{w'} (Spec Γ(X, W)).Modules]
    [HasDerivedCategory.{w''} (ModuleCat.{u} Γ(X, W))] {E : DerivedCategory X.Modules}
    {P : CochainComplex W.toScheme.Modules ℤ} (hP : isStrictlyPerfect W P)
    (e : letI := HasDerivedCategory.standard W.toScheme.Modules
      Q.obj P ≅ W.ι.derivedRestrict.obj E) :
    ∃ M : DerivedCategory (ModuleCat.{u} Γ(X, W)), TauCeti.DerivedDeRham.IsPerfect Γ(X, W) M ∧
      Nonempty ((tilde.functor Γ(X, W)).mapDerivedCategory.obj M ≅
        hW.fromSpec.derivedRestrict.obj E) := by
  let := HasDerivedCategory.standard W.toScheme.Modules
  -- Transport the strictly perfect complex along the isomorphism `Spec Γ(X, W) ≅ W`.
  exact exists_isPerfect_mapDerivedCategory_tilde_obj_iso (isStrictlyPerfect_restrict _ hP)
    (Scheme.Hom.restrictIsoDerivedRestrict W.ι hW.isoSpec.inv _ hW.isoSpec_inv_ι e)

end AlgebraicGeometry.IsAffineOpen

namespace TauCeti.AlgebraicGeometry.Coherent

open _root_.AlgebraicGeometry Scheme.Modules

universe w u

/-- A perfect object of `D(𝒪_X)` lies in `D_QCoh(𝒪_X)`: locally it is represented by a complex of
finite locally free, hence quasi-coherent, sheaves, whose cohomology sheaves are quasi-coherent. -/
theorem DQCoh.of_isPerfect {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    {E : DerivedCategory X.Modules} (h : isPerfect X E) : DQCoh X E := by
  choose U hxU P hP he using h
  let (x : X) : HasDerivedCategory (U x).toScheme.Modules := HasDerivedCategory.standard _
  refine (DQCoh.mem_iff_of_iSup_eq_top U
    (eq_top_iff.2 fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxU x⟩) E).2 fun x ↦ ?_
  obtain ⟨e⟩ := he x
  exact (DQCoh _).prop_of_iso e (DQCoh.mem_iff.2
    ((homologyIn_iff _).1 (homologyIn_Q_obj (P := isQuasicoherent _)
      fun i ↦ ((P x).X i).isQuasicoherent_of_isFiniteLocallyFree
        (((isStrictlyPerfect_iff _).1 (hP x)).2 i))))

end TauCeti.AlgebraicGeometry.Coherent
