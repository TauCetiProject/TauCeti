/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineSpace.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates
public import TauCeti.AlgebraicGeometry.Scheme.SectionValue
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic

/-!
# Étale coordinates on an open of a scheme

Let `f : X ⟶ S` be a morphism of schemes, `U` an open of `X` and `z : n → Γ(X, U)` a family of
regular functions on `U`. The functions `z` are *étale coordinates* on `U` if the morphism
`U ⟶ 𝔸(n; S)` over `S` that they define is formally étale. In terms of points: along every
surjective ring homomorphism `ψ : C ⟶ C'` whose kernel has square zero, a `C'`-valued point of `U`
lifts to a `C`-valued point over a given `C`-valued point of `S`, and the lift is unique once lifts
to `C` of the values of the `z i` are prescribed.

The index type `n` lives in the universe of the schemes, as Mathlib's affine space `𝔸(n; S)`
requires; for `d` coordinates use `ULift (Fin d)`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.IsEtaleCoordinates`: `f.IsEtaleCoordinates U z` says that the
  morphism `U ⟶ 𝔸(n; S)` with coordinates `z` is formally étale.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isEtaleCoordinates_iff_existsUnique_lift`: the characterisation by
  unique lifting of points with prescribed values of the coordinates, along surjective ring
  homomorphisms with square-zero kernel.
* `AlgebraicGeometry.Scheme.Hom.IsEtaleCoordinates.existsUnique_lift`: the lifting property of
  étale coordinates.
* `AlgebraicGeometry.Scheme.Hom.IsEtaleCoordinates.baseChange`: étale coordinates pull back to
  étale coordinates on a base change.
* `AlgebraicGeometry.AffineSpace.etale_homOfVector_of_etale_aeval`: étale coordinates of an
  `A`-algebra give étale coordinates of its spectrum over any `S` over which `Spec A` is étale.
* `AlgebraicGeometry.AffineSpace.isEtaleCoordinates_coord`: the standard coordinates of affine
  space are étale coordinates.
* `AlgebraicGeometry.Scheme.Hom.IsEtaleCoordinates.mono`: étale coordinates restrict to étale
  coordinates on a smaller open.
* `AlgebraicGeometry.Scheme.Hom.IsEtaleCoordinates.etale_homOfVector`: if `f` is locally of finite
  presentation, finitely many étale coordinates define an étale morphism to affine space.
* `AlgebraicGeometry.Scheme.Hom.IsEtaleCoordinates.smoothOfRelativeDimension`: an open with `n`
  étale coordinates is smooth of relative dimension `n`.
* `AlgebraicGeometry.Scheme.Hom.IsEtaleCoordinates.comp_equiv`: étale coordinates may be reindexed.
* `AlgebraicGeometry.Scheme.Hom.IsEtaleCoordinates.comp`: étale coordinates of `X` over `Y` and of
  `Y` over `S` give étale coordinates of `X` over `S`.
* `AlgebraicGeometry.SmoothOfRelativeDimension.exists_isEtaleCoordinates`: if `f` is smooth of
  relative dimension `d`, every point of `X` has an affine open neighbourhood with `d` étale
  coordinates.

## References

* [Stacks Project, Definition 37.8.1](https://stacks.math.columbia.edu/tag/02HG), formally étale
  morphisms, and [Tag 054L](https://stacks.math.columbia.edu/tag/054L), étale coordinates on a
  smooth morphism.
* Compare `New.IsSqZeroExt`, `New.IsEtaleChart` and `New.exists_isEtaleChart`
  (`Lib/Shimura/AbelianScheme/TangentCoordinates`, in the folder `grh` of
  https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
  Copyright 2026 Anthropic, PBC), cited for étale coordinates defined by unique lifting of points
  along square-zero extensions.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} {n : Type u}

namespace AffineSpace

/-- A ring-valued point `w` of an open `U` of `X` is mapped by the morphism `U ⟶ 𝔸(n; S)` with
coordinates `z` to the point over `t` with coordinates `c` exactly when `w` lies over `t` and the
functions `z i` take the values `c i` at `w`. -/
theorem comp_homOfVector_ι_eq_iff (f : X ⟶ S) (U : X.Opens) (z : n → Γ(X, U))
    {C : CommRingCat.{u}} (w : Spec C ⟶ U.toScheme) (t : Spec C ⟶ S) (c : n → C) :
    w ≫ homOfVector (U.ι ≫ f) (fun i ↦ U.topIso.inv (z i)) =
        homOfVector t (fun i ↦ (Scheme.ΓSpecIso C).inv (c i)) ↔
      (w ≫ U.ι) ≫ f = t ∧ ∀ i, (w ≫ U.ι).sectionValue (z i) = c i := by
  rw [comp_homOfVector, homOfVector_inj, ← Category.assoc, funext_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [Function.comp_apply, Scheme.Hom.sectionValue_comp_ι]
  exact ⟨fun h ↦ by rw [h]; simp, fun h ↦ by rw [← h]; simp⟩

/-- If the elements `vᵢ` of `T` make `T` étale over `A[Xᵢ]`, they are étale coordinates of `Spec T`
over any `S` over which `Spec A` is étale, for instance if `Spec A` is an open subscheme of `S`. -/
theorem etale_homOfVector_of_etale_aeval {A T : Type u} [CommRing A] [CommRing T] [Algebra A T]
    {v : n → T} (hv : (MvPolynomial.aeval (R := A) v).toRingHom.Etale) (a : Spec (.of A) ⟶ S)
    [Etale a] :
    Etale (homOfVector (Spec.map (CommRingCat.ofHom (algebraMap A T)) ≫ a)
      ((Scheme.ΓSpecIso (.of T)).inv ∘ v)) := by
  have : Etale (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := A) v).toRingHom)) :=
    HasRingHomProperty.Spec_iff.2 hv
  have : Etale (map n a) := MorphismProperty.of_isPullback (isPullback_map a).flip ‹Etale a›
  rw [← homOfVector_map, ← homOfAlgebra_eq_homOfVector, homOfAlgebra_def]
  infer_instance

end AffineSpace

namespace Scheme.Hom

/-- Regular functions `z : n → Γ(X, U)` on an open `U` of a scheme `X` over `S` are *étale
coordinates* on `U` if the morphism `U ⟶ 𝔸(n; S)` over `S` with coordinates `z` is formally étale.
See `AlgebraicGeometry.Scheme.Hom.isEtaleCoordinates_iff_existsUnique_lift` for the description by
unique lifting of points with prescribed values of the coordinates. -/
def IsEtaleCoordinates (f : X ⟶ S) (U : X.Opens) (z : n → Γ(X, U)) : Prop :=
  TauCeti.AlgebraicGeometry.FormallyEtale
    (AffineSpace.homOfVector (U.ι ≫ f) fun i ↦ U.topIso.inv (z i))

/-- Étale coordinates are regular functions whose coordinate map to affine space is formally
étale. -/
theorem isEtaleCoordinates_iff (f : X ⟶ S) (U : X.Opens) (z : n → Γ(X, U)) :
    f.IsEtaleCoordinates U z ↔ TauCeti.AlgebraicGeometry.FormallyEtale
      (AffineSpace.homOfVector (U.ι ≫ f) fun i ↦ U.topIso.inv (z i)) :=
  Iff.rfl

/-- Étale coordinates on `U` restrict to étale coordinates on every smaller open. -/
theorem IsEtaleCoordinates.mono {f : X ⟶ S} {U V : X.Opens} {z : n → Γ(X, U)}
    (hz : f.IsEtaleCoordinates U z) (h : V ≤ U) :
    f.IsEtaleCoordinates V fun i ↦ X.presheaf.map (homOfLE h).op (z i) := by
  have e : AffineSpace.homOfVector (V.ι ≫ f)
      (fun i ↦ V.topIso.inv (X.presheaf.map (homOfLE h).op (z i))) =
        X.homOfLE h ≫ AffineSpace.homOfVector (U.ι ≫ f) (fun i ↦ U.topIso.inv (z i)) := by
    rw [AffineSpace.comp_homOfVector, Scheme.homOfLE_ι_assoc]
    congr 1
    funext i
    exact (X.homOfLE_appTop_topIso_inv h (z i)).symm
  rw [isEtaleCoordinates_iff] at hz ⊢
  rw [e]
  infer_instance

/-- If `f` is locally of finite presentation, the morphism `U ⟶ 𝔸(n; S)` given by finitely many
étale coordinates is étale, and not only formally étale. -/
theorem IsEtaleCoordinates.etale_homOfVector [Finite n] {f : X ⟶ S}
    [LocallyOfFinitePresentation f] {U : X.Opens} {z : n → Γ(X, U)}
    (hz : f.IsEtaleCoordinates U z) :
    Etale (AffineSpace.homOfVector (U.ι ≫ f) fun i ↦ U.topIso.inv (z i)) := by
  have := (isEtaleCoordinates_iff f U z).1 hz
  have : LocallyOfFinitePresentation
      (AffineSpace.homOfVector (U.ι ≫ f) (fun i ↦ U.topIso.inv (z i)) ≫ 𝔸(n; S) ↘ S) := by
    rw [AffineSpace.homOfVector_over]; infer_instance
  have := locallyOfFinitePresentation_of_comp
    (AffineSpace.homOfVector (U.ι ≫ f) fun i ↦ U.topIso.inv (z i)) (𝔸(n; S) ↘ S)
  exact TauCeti.AlgebraicGeometry.etale_of_formallyEtale _

/-- An open with `n` étale coordinates is smooth of relative dimension `n`: if `f` is locally of
finite presentation, the morphism `U ⟶ 𝔸(n; S)` with coordinates `z` is étale. -/
theorem IsEtaleCoordinates.smoothOfRelativeDimension [Finite n] {f : X ⟶ S}
    [LocallyOfFinitePresentation f] {U : X.Opens} {z : n → Γ(X, U)}
    (hz : f.IsEtaleCoordinates U z) : SmoothOfRelativeDimension (Nat.card n) (U.ι ≫ f) := by
  have := hz.etale_homOfVector
  rw [← AffineSpace.homOfVector_over (U.ι ≫ f) fun i ↦ U.topIso.inv (z i),
    ← zero_add (Nat.card n)]
  infer_instance

/-- The lifting property of étale coordinates `z` on `U`: let `ψ : C ⟶ C'` be a surjective ring
homomorphism whose kernel has square zero, `y'` a `C'`-valued point of `X` that factors through `U`
and lies over a `C`-valued point `t` of `S`, and `c i` lifts to `C` of the values of the `z i` at
`y'`. Then `y'` lifts to exactly one `C`-valued point of `X` over `t` at which the `z i` take the
values `c i`. -/
theorem IsEtaleCoordinates.existsUnique_lift {f : X ⟶ S} {U : X.Opens} {z : n → Γ(X, U)}
    (hz : f.IsEtaleCoordinates U z) {C C' : CommRingCat.{u}} (ψ : C ⟶ C')
    (hψ : Function.Surjective ψ) (hker : RingHom.ker ψ.hom ^ 2 = ⊥) (y' : Spec C' ⟶ X)
    (t : Spec C ⟶ S) (ht : y' ≫ f = Spec.map ψ ≫ t) (hy' : y' ⁻¹ᵁ U = ⊤) (c : n → C)
    (hc : ∀ i, ψ (c i) = y'.sectionValue (z i)) :
    ∃! y : Spec C ⟶ X, Spec.map ψ ≫ y = y' ∧ y ≫ f = t ∧ ∀ i, y.sectionValue (z i) = c i := by
  have := TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_of_ker_sq_eq_bot hψ hker
  obtain ⟨w', rfl, -⟩ := y'.existsUnique_comp_ι_eq_of_preimage_eq_top hy'
  have hsq : w' ≫ AffineSpace.homOfVector (U.ι ≫ f) (fun i ↦ U.topIso.inv (z i)) =
      Spec.map ψ ≫ AffineSpace.homOfVector t (fun i ↦ (Scheme.ΓSpecIso C).inv (c i)) := by
    rw [AffineSpace.specMap_comp_homOfVector]
    exact (AffineSpace.comp_homOfVector_ι_eq_iff f U z w' _ _).2 ⟨ht, fun i ↦ (hc i).symm⟩
  obtain ⟨l, ⟨hl, hl'⟩, hu⟩ :=
    ((isEtaleCoordinates_iff f U z).1 hz).existsUnique_lift (Spec.map ψ) w' _ hsq
  obtain ⟨h₁, h₂⟩ := (AffineSpace.comp_homOfVector_ι_eq_iff f U z l t c).1 hl'
  refine ⟨l ≫ U.ι, ⟨by rw [reassoc_of% hl], h₁, h₂⟩, fun y ⟨hy₁, hy₂, hy₃⟩ ↦ ?_⟩
  obtain ⟨w, ⟨rfl, hw⟩, -⟩ :=
    existsUnique_comp_ι_eq_of_comp_eq_comp_ι (Spec.map ψ) y w' hy₁
  rw [hu w ⟨hw, (AffineSpace.comp_homOfVector_ι_eq_iff f U z w t c).2 ⟨hy₂, hy₃⟩⟩]

/-- Regular functions `z` on an open `U` of `X` are étale coordinates exactly when, along every
surjective ring homomorphism `ψ : C ⟶ C'` whose kernel has square zero, every `C'`-valued point of
`U` over a `C`-valued point `t` of `S` lifts uniquely to a `C`-valued point over `t` with prescribed
lifts `c i` of the values of the `z i`. -/
theorem isEtaleCoordinates_iff_existsUnique_lift (f : X ⟶ S) (U : X.Opens) (z : n → Γ(X, U)) :
    f.IsEtaleCoordinates U z ↔
      ∀ ⦃C C' : CommRingCat.{u}⦄ (ψ : C ⟶ C'), Function.Surjective ψ →
        RingHom.ker ψ.hom ^ 2 = ⊥ → ∀ (y' : Spec C' ⟶ X) (t : Spec C ⟶ S),
          y' ≫ f = Spec.map ψ ≫ t → y' ⁻¹ᵁ U = ⊤ → ∀ c : n → C,
            (∀ i, ψ (c i) = y'.sectionValue (z i)) →
              ∃! y : Spec C ⟶ X,
                Spec.map ψ ≫ y = y' ∧ y ≫ f = t ∧ ∀ i, y.sectionValue (z i) = c i := by
  refine ⟨fun hz C C' ψ hψ hker y' t ht hy' c hc ↦ hz.existsUnique_lift ψ hψ hker y' t ht hy' c hc,
    fun H ↦ (isEtaleCoordinates_iff f U z).2 <|
      (TauCeti.AlgebraicGeometry.formallyEtale_iff_existsUnique_lift_quotient _).2
        fun B I hI g h w ↦ ?_⟩
  obtain ⟨t, c, rfl⟩ : ∃ (t : Spec B ⟶ S) (c : n → B),
      h = AffineSpace.homOfVector t (fun i ↦ (Scheme.ΓSpecIso B).inv (c i)) :=
    ⟨h ≫ 𝔸(n; S) ↘ S, fun i ↦ (Scheme.ΓSpecIso B).hom (h.appTop (AffineSpace.coord S i)), by
      ext i <;> simp⟩
  have w' := w.trans
    (AffineSpace.specMap_comp_homOfVector (CommRingCat.ofHom (Ideal.Quotient.mk I)) t c)
  rw [AffineSpace.comp_homOfVector_ι_eq_iff] at w'
  obtain ⟨y, ⟨h₁, h₂, h₃⟩, hu⟩ := H (CommRingCat.ofHom (Ideal.Quotient.mk I))
    Ideal.Quotient.mk_surjective (by rwa [CommRingCat.hom_ofHom, Ideal.mk_ker]) (g ≫ U.ι) t w'.1
    (by simp) c fun i ↦ (w'.2 i).symm
  have := TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_quotient_mk hI
  obtain ⟨l, ⟨rfl, hl⟩, -⟩ := existsUnique_comp_ι_eq_of_comp_eq_comp_ι (Spec.map _) y g h₁
  refine ⟨l, ⟨hl, (AffineSpace.comp_homOfVector_ι_eq_iff f U z l t c).2 ⟨h₂, h₃⟩⟩,
    fun l' ⟨hl₁, hl₂⟩ ↦ ?_⟩
  obtain ⟨h₂', h₃'⟩ := (AffineSpace.comp_homOfVector_ι_eq_iff f U z l' t c).1 hl₂
  exact (cancel_mono U.ι).1 (hu _ ⟨by rw [reassoc_of% hl₁], h₂', h₃'⟩)

/-- **Base change of étale coordinates.** Étale coordinates `z` on an open `U` of `X` over `S`
pull back to étale coordinates on the preimage of `U` in `X ×_S T`, over `T`. -/
theorem IsEtaleCoordinates.baseChange {T : Scheme.{u}} {f : X ⟶ S} {U : X.Opens}
    {z : n → Γ(X, U)} (hz : f.IsEtaleCoordinates U z) (s : T ⟶ S) :
    (Limits.pullback.snd f s).IsEtaleCoordinates (Limits.pullback.fst f s ⁻¹ᵁ U)
      fun i ↦ (Limits.pullback.fst f s).app U (z i) := by
  refine (isEtaleCoordinates_iff_existsUnique_lift _ _ _).2 ?_
  intro C C' ψ hψ hker y' t ht hy' c hc
  have hc' (i : n) : ψ (c i) = (y' ≫ Limits.pullback.fst f s).sectionValue (z i) := by
    rw [hc, sectionValue_comp]
  have ht' : (y' ≫ Limits.pullback.fst f s) ≫ f = Spec.map ψ ≫ t ≫ s := by
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, ht, Category.assoc]
  obtain ⟨y, ⟨hy₁, hy₂, hy₃⟩, hu⟩ := hz.existsUnique_lift ψ hψ hker
    (y' ≫ Limits.pullback.fst f s) (t ≫ s) ht' (by rw [comp_preimage]; exact hy') c hc'
  refine ⟨Limits.pullback.lift y t hy₂, ⟨?_, Limits.pullback.lift_snd _ _ _, fun i ↦ ?_⟩, ?_⟩
  · refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Limits.pullback.lift_fst, hy₁]
    · rw [Category.assoc, Limits.pullback.lift_snd, ht]
  · rw [← sectionValue_comp, Limits.pullback.lift_fst, hy₃]
  · rintro w ⟨hw₁, hw₂, hw₃⟩
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [Limits.pullback.lift_fst]
      refine hu (w ≫ Limits.pullback.fst f s) ⟨by rw [reassoc_of% hw₁], ?_, fun i ↦ ?_⟩
      · rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hw₂]
      · rw [sectionValue_comp]
        exact hw₃ i
    · rw [Limits.pullback.lift_snd, hw₂]

/-- Étale coordinates may be reindexed. -/
theorem IsEtaleCoordinates.comp_equiv {m : Type u} {f : X ⟶ S} {U : X.Opens} {z : n → Γ(X, U)}
    (hz : f.IsEtaleCoordinates U z) (σ : m ≃ n) : f.IsEtaleCoordinates U (z ∘ σ) := by
  refine (isEtaleCoordinates_iff_existsUnique_lift _ _ _).2 fun C C' ψ hψ hker y' t ht hy' c hc ↦ ?_
  simpa only [Function.comp_apply, σ.forall_congr_left, σ.apply_symm_apply] using
    hz.existsUnique_lift ψ hψ hker y' t ht hy' (fun j ↦ c (σ.symm j)) fun j ↦ by
      simpa using hc (σ.symm j)

/-- **Étale coordinates of a composite.** Let `g : X ⟶ Y` and `h : Y ⟶ S`. Étale coordinates `t` of
`X` over `Y` on `U` and the pull-backs of étale coordinates `z` of `Y` over `S` on `V`, where
`U ≤ g ⁻¹ V`, are together étale coordinates of `X` over `S` on `U`. -/
theorem IsEtaleCoordinates.comp {Y : Scheme.{u}} {m : Type u} {g : X ⟶ Y} {h : Y ⟶ S} {U : X.Opens}
    {V : Y.Opens} {t : m → Γ(X, U)} {z : n → Γ(Y, V)} (ht : g.IsEtaleCoordinates U t)
    (hz : h.IsEtaleCoordinates V z) (hUV : U ≤ g ⁻¹ᵁ V) :
    (g ≫ h).IsEtaleCoordinates U (Sum.elim t fun i ↦ g.appLE V U hUV (z i)) := by
  refine (isEtaleCoordinates_iff_existsUnique_lift _ _ _).2
    fun C C' ψ hψ hker y' s hs hy' c hc ↦ ?_
  have hval {D : CommRingCat.{u}} {y : Spec D ⟶ X} (hy : y ⁻¹ᵁ U = ⊤) (i : n) :
      y.sectionValue (g.appLE V U hUV (z i)) = (y ≫ g).sectionValue (z i) :=
    Scheme.Hom.sectionValue_appLE y g hUV hy (z i)
  -- every lift of `y'` factors through `U`, as `y'` does
  have hU {y : Spec C ⟶ X} (hy : Spec.map ψ ≫ y = y') : y ⁻¹ᵁ U = ⊤ := by
    have := TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_of_ker_sq_eq_bot hψ hker
    obtain ⟨w', hw', -⟩ := y'.existsUnique_comp_ι_eq_of_preimage_eq_top hy'
    obtain ⟨l, ⟨rfl, -⟩, -⟩ :=
      existsUnique_comp_ι_eq_of_comp_eq_comp_ι (Spec.map ψ) y w' (hy.trans hw'.symm)
    simp
  -- lift the image in `Y` first, then the point of `X` over it
  obtain ⟨w, ⟨hw₁, hw₂, hw₃⟩, hw⟩ := hz.existsUnique_lift ψ hψ hker (y' ≫ g) s
    (by rwa [Category.assoc]) (top_unique (hy'.ge.trans (y'.preimage_mono hUV)))
    (fun i ↦ c (.inr i)) fun i ↦ (hc (.inr i)).trans (hval hy' i)
  obtain ⟨y, ⟨hy₁, hy₂, hy₃⟩, hy⟩ := ht.existsUnique_lift ψ hψ hker y' w hw₁.symm hy'
    (fun i ↦ c (.inl i)) fun i ↦ hc (.inl i)
  refine ⟨y, ⟨hy₁, by rw [← Category.assoc, hy₂, hw₂], ?_⟩, fun v ⟨hv₁, hv₂, hv₃⟩ ↦
    hy v ⟨hv₁, hw _ ⟨by rw [← Category.assoc, hv₁], by rwa [Category.assoc], fun i ↦
      (hval (hU hv₁) i).symm.trans (hv₃ (.inr i))⟩, fun i ↦ hv₃ (.inl i)⟩⟩
  rintro (i | i)
  · exact hy₃ i
  · exact (hval (hU hy₁) i).trans (by rw [hy₂]; exact hw₃ i)

end Scheme.Hom

/-- The standard coordinates of the affine space `𝔸(n; S)` are étale coordinates on it. -/
theorem AffineSpace.isEtaleCoordinates_coord (S : Scheme.{u}) (n : Type u) :
    (𝔸(n; S) ↘ S).IsEtaleCoordinates ⊤ (AffineSpace.coord S) := by
  have h : AffineSpace.homOfVector ((⊤ : 𝔸(n; S).Opens).ι ≫ 𝔸(n; S) ↘ S)
      (fun i ↦ (⊤ : 𝔸(n; S).Opens).topIso.inv (AffineSpace.coord S i)) =
        (⊤ : 𝔸(n; S).Opens).ι := by
    ext i
    · simp
    · rw [AffineSpace.homOfVector_appTop_coord, Scheme.Opens.topIso_inv, Scheme.Opens.ι_appTop]
      -- Both sides restrict along a morphism `⊤.ι ''ᵁ ⊤ ⟶ ⊤` of opens, and such morphisms are
      -- unique.
      congr 3
  rw [Scheme.Hom.isEtaleCoordinates_iff, h]
  infer_instance

/-- If `f : X ⟶ S` is smooth of relative dimension `d`, every point of `X` has an affine open
neighbourhood with `d` étale coordinates, indexed by `ULift (Fin d)`. -/
theorem SmoothOfRelativeDimension.exists_isEtaleCoordinates (f : X ⟶ S) (d : ℕ)
    [SmoothOfRelativeDimension d f] (x : X) :
    ∃ (V : X.Opens) (z : ULift.{u} (Fin d) → Γ(X, V)),
      IsAffineOpen V ∧ x ∈ V ∧ f.IsEtaleCoordinates V z := by
  obtain ⟨V, hV, hx, g, hg, hgS⟩ := SmoothOfRelativeDimension.exists_etale_affineSpace f d x
  refine ⟨V, fun i ↦ V.topIso.hom (g.appTop (AffineSpace.coord S i)), hV, hx, ?_⟩
  have e : AffineSpace.homOfVector (V.ι ≫ f)
      (fun i ↦ V.topIso.inv (V.topIso.hom (g.appTop (AffineSpace.coord S i)))) = g := by
    ext i
    · simp [hgS]
    · rw [AffineSpace.homOfVector_appTop_coord]
      exact V.topIso.hom_inv_id_apply _
  rw [Scheme.Hom.isEtaleCoordinates_iff, e]
  infer_instance

end AlgebraicGeometry
