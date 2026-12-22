/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.AffineModel
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Products
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Immersion
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.GraphClosure
public import TauCeti.AlgebraicGeometry.Scheme.DenseAffineCover
public import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Morphisms.Proper

/-!
# Chow's lemma

A separated scheme of finite type over an affine base, with finitely many irreducible
components, admits a surjective modification with quasi-projective source. The modification
itself has a closed embedding into a finite-dimensional projective space over its target.
If the original scheme is proper over the base, the modified scheme is projective over it.

The construction embeds the members of a dense finite affine cover into projective closures,
uses the Segre embedding for their product, and takes the closure of the graph of the common
open. No reducedness, integrality or field hypothesis is imposed.

Over a general base `S`, projective space is `ℙ^σ_S = Proj ℤ[σ] ×_ℤ S`, the pullback of
`Proj.toSpecCoeff : Proj ℤ[σ] ⟶ Spec ℤ` along `S ⟶ Spec ℤ`. An affine open of `X` need not
immerse into such a space unless it maps into an affine open of `S`, and affine opens with that
property need not contain all generic points of `X`. So each point of `X` is given a
neighbourhood that is a finite disjoint union of such affine opens, one around the point and one
around each generic point of a component not containing it; it contains all generic points and
immerses into some `ℙ^σ_S`
(`TauCeti.AlgebraicGeometry.exists_genericPoints_subset_isImmersion_pullbackLift`).
Each such immersion is open in its scheme-theoretic closure, which is projective over `S`, and the
product over `S` of these closures embeds into one `ℙ^τ_S`. The graph closure of the common
open then gives Chow's lemma for `S` quasi-separated and `X` quasi-compact with finitely many
irreducible components, in particular for `S` Noetherian.

## Main results

* `TauCeti.AlgebraicGeometry.exists_chowModification_of_finite_irreducibleComponents`: Chow's
  lemma over an affine base `Spec R`.
* `TauCeti.AlgebraicGeometry.exists_projectiveModification`: a proper scheme over a Noetherian
  ring has a surjective modification by a projective scheme.
* `TauCeti.AlgebraicGeometry.exists_chowModification_of_quasiSeparatedSpace`: Chow's lemma over
  a quasi-separated base, for `X` quasi-compact with finitely many irreducible components.
* `TauCeti.AlgebraicGeometry.exists_chowModification`: Chow's lemma over a Noetherian base.

## References

* The Stacks Project, Section 30.18, *Chow's Lemma* (tag 0200).
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TopologicalSpace

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace TauCeti.AlgebraicGeometry

private theorem exists_chowTarget {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsSeparated f] [LocallyOfFiniteType f]
    {ι : Type u} [Finite ι] (V : ι → X.Opens) (hV : ∀ a, IsAffineOpen (V a))
    (hcover : iSup V = ⊤) (U : X.Opens) [QuasiCompact U.ι] (hUV : ∀ a, U ≤ V a) :
    ∃ (T : Over (Spec (.of R))) (_ : IsProper T.hom) (τ : Type u) (_ : Finite τ)
      (E : T ⟶ Over.mk (Proj.toSpecCoeff (homogeneousSubmodule τ R)))
      (_ : IsClosedImmersion E.left) (g : Over.mk (U.ι ≫ f) ⟶ T),
      IsImmersion (graphClosureSnd f T.hom U g.left (Over.w g)) := by
  classical
  have hmodels (a : ι) :=
    have : IsAffine (V a).toScheme := hV a
    TauCeti.exists_projectiveClosedModel ((V a).ι ≫ f)
  choose σ hσ P j e hj he using hmodels
  have : ∀ a, Finite (σ a) := hσ
  have : ∀ a, IsOpenImmersion (j a).left := hj
  have : ∀ a, IsClosedImmersion (e a).left := he
  have : ∀ a, IsSeparated (P a).hom := fun a ↦ by
    rw [← Over.w (e a)]
    -- Over.w gives an equality of structure morphisms; expose its underlying composite.
    change IsSeparated ((e a).left ≫ Proj.toSpecCoeff (homogeneousSubmodule (σ a) R))
    infer_instance
  let T : Over (Spec (.of R)) := ∏ᶜ P
  obtain ⟨τ, hτ, E, hE⟩ := Proj.exists_isClosedImmersion_finite_product R P
    (fun a ↦ ⟨σ a, hσ a, e a, he a⟩)
  have : IsClosedImmersion E.left := hE
  have : Finite τ := hτ
  have : IsProper (Proj.toSpecCoeff (homogeneousSubmodule τ R)) :=
    inferInstanceAs (IsProper (Proj (homogeneousSubmodule τ R) ↘ Spec (.of R)))
  have : IsProper T.hom := by
    rw [← Over.w E]
    -- Properness is tested on the underlying scheme composite after rewriting Over.w.
    change IsProper (E.left ≫ Proj.toSpecCoeff (homogeneousSubmodule τ R))
    infer_instance
  let v : ∀ a, Over.mk (U.ι ≫ f) ⟶ P a := fun a ↦
    Over.homMk (X.homOfLE (hUV a) ≫ (j a).left) (by
      rw [Category.assoc, Over.w]
      -- Expose the source structure map of Over.mk to apply the open-inclusion equation.
      change X.homOfLE (hUV a) ≫ (V a).ι ≫ f = U.ι ≫ f
      rw [← Category.assoc, Scheme.homOfLE_ι])
  let g : Over.mk (U.ι ≫ f) ⟶ T := Pi.lift v
  refine ⟨T, inferInstance, τ, hτ, E, hE, g, ?_⟩
  exact isImmersion_graphClosureSnd hcover hUV
    (fun a ↦ Over.w (Pi.π P a)) (fun a ↦ Over.w (j a)) (fun a ↦ by
      exact congrArg (fun b : Over.mk (U.ι ≫ f) ⟶ P a ↦ b.left) (Pi.lift_comp_π v a))

private theorem exists_chowModification_of_target
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    (U : X.Opens) [QuasiCompact U.ι] (hU : Dense (U : Set X))
    (T : Over (Spec (.of R))) [IsProper T.hom] {τ : Type u}
    (E : T ⟶ Over.mk (Proj.toSpecCoeff (homogeneousSubmodule τ R)))
    [IsClosedImmersion E.left] (g : Over.mk (U.ι ≫ f) ⟶ T)
    [IsImmersion (graphClosureSnd f T.hom U g.left (Over.w g))] :
    ∃ (Y : Scheme.{u}) (p : Y ⟶ X)
      (i : Y ⟶ Proj (homogeneousSubmodule τ R))
      (h : p ≫ f = i ≫ Proj.toSpecCoeff (homogeneousSubmodule τ R)),
      IsModification p ∧ Surjective p ∧ IsImmersion i ∧
        IsClosedImmersion (pullback.lift p i h) := by
  let hg := Over.w g
  let Y := graphClosure f T.hom U g.left hg
  let p : Y ⟶ X := graphClosureFst f T.hom U g.left hg
  let q : Y ⟶ T.left := graphClosureSnd f T.hom U g.left hg
  have hp : IsModification p := isModification_graphClosureFst hU
  let i := q ≫ E.left
  have hi : IsImmersion i := inferInstance
  have h : p ≫ f = i ≫ Proj.toSpecCoeff (homogeneousSubmodule τ R) := by
    -- Expand the selected projective immersion before applying the embedding base equation.
    rw [show i = q ≫ E.left from rfl, Category.assoc]
    have hE : E.left ≫ Proj.toSpecCoeff (homogeneousSubmodule τ R) = T.hom := E.w
    rw [hE]
    exact graphClosureFst_comp f T.hom U g.left hg
  have hsurj : Surjective p := inferInstance
  have hgraphImm : IsImmersion (pullback.lift p i h) := by
    have : IsImmersion (pullback.lift p i h ≫
        pullback.snd f (Proj.toSpecCoeff (homogeneousSubmodule τ R))) := by
      simpa only [pullback.lift_snd] using hi
    exact IsImmersion.of_comp _ (pullback.snd f (Proj.toSpecCoeff (homogeneousSubmodule τ R)))
  have hgraphProper : IsProper (pullback.lift p i h) := IsProper.pullback_lift h
  exact ⟨Y, p, i, h, hp, hsurj, hi,
    IsClosedImmersion.of_isPreimmersion _
      (pullback.lift p i h).isClosedMap.isClosed_range⟩

/-- **Chow's lemma over an affine base.** A separated scheme of finite type with finitely
many irreducible components admits a surjective modification whose source immerses into a
finite-dimensional projective space over the base. The same immersion gives a closed embedding
over the original scheme, so the modification morphism is projective. -/
theorem exists_chowModification_of_finite_irreducibleComponents
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hX : (irreducibleComponents X).Finite) :
    ∃ (Y : Scheme.{u}) (p : Y ⟶ X) (σ : Type u) (_ : Finite σ)
      (i : Y ⟶ Proj (homogeneousSubmodule σ R))
      (h : p ≫ f = i ≫ Proj.toSpecCoeff (homogeneousSubmodule σ R)),
      IsModification p ∧ Surjective p ∧ IsImmersion i ∧
        IsClosedImmersion (pullback.lift p i h) := by
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨s, hs, hd⟩ := X.exists_finite_affine_cover_dense_iInter hX
  let V : s → X.Opens := fun A ↦ A.val.val
  have hV : iSup V = ⊤ := by simpa only [V, iSup_subtype] using hs
  let U : X.Opens := ⨅ A, V A
  have hU : Dense (U : Set X) := by
    simpa only [U, V, Opens.coe_iInf, Set.iInter_subtype] using hd
  have hcompactU : IsCompact (U : Set X) := by
    have hc := QuasiSeparatedSpace.isCompact_sInter (X := X)
      (s := Set.range fun A ↦ (V A : Set X)) (Set.finite_range _)
      (by rintro _ ⟨A, rfl⟩; exact Or.inl (V A).isOpen)
      (by rintro _ ⟨A, rfl⟩; exact A.val.property.isCompact)
    simpa only [U, Set.sInter_range, Opens.coe_iInf] using hc
  have : CompactSpace U := isCompact_iff_compactSpace.mp hcompactU
  have : QuasiCompact U.ι := (quasiCompact_iff_compactSpace _).mpr inferInstance
  obtain ⟨T, hT, τ, hτ, E, hE, g, hg⟩ :=
    exists_chowTarget f V (fun A ↦ A.val.property) hV U (iInf_le V)
  have : IsProper T.hom := hT
  have : Finite τ := hτ
  have : IsClosedImmersion E.left := hE
  have : IsImmersion (graphClosureSnd f T.hom U g.left (Over.w g)) := hg
  obtain ⟨Y, p, i, h, hp, hs, hi, hc⟩ := exists_chowModification_of_target f U hU T E g
  exact ⟨Y, p, τ, hτ, i, h, hp, hs, hi, hc⟩

/-- A proper scheme over an affine base with finitely many irreducible components has a
surjective modification by a scheme projective over that base. -/
theorem exists_projectiveModification_of_finite_irreducibleComponents
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f]
    (hX : (irreducibleComponents X).Finite) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of R))) (p : Y ⟶ X),
      IsModification p ∧ Surjective p ∧ Y.IsProjectiveOver R ∧
        (Y ↘ Spec (.of R)) = p ≫ f := by
  obtain ⟨Y, p, σ, hσ, i, h, hp, hs, hi, -⟩ :=
    exists_chowModification_of_finite_irreducibleComponents f hX
  have : Finite σ := hσ
  have : IsProper (i ≫ Proj.toSpecCoeff (homogeneousSubmodule σ R)) := by
    rw [← h]
    infer_instance
  have : IsProper i := IsProper.of_comp _ (Proj.toSpecCoeff (homogeneousSubmodule σ R))
  have : IsClosedImmersion i := .of_isPreimmersion _ i.isClosedMap.isClosed_range
  let : Y.Over (Spec (.of R)) := ⟨p ≫ f⟩
  have : i.IsOver (Spec (.of R)) := ⟨h.symm⟩
  exact ⟨Y, inferInstance, p, hp, hs,
    Scheme.IsProjectiveOver.of_isClosedImmersion R i, rfl⟩

/-- A proper scheme over a Noetherian affine base admits a surjective modification by a
projective scheme. -/
theorem exists_projectiveModification {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of R))) (p : Y ⟶ X),
      IsModification p ∧ Surjective p ∧ Y.IsProjectiveOver R ∧
        (Y ↘ Spec (.of R)) = p ≫ f := by
  have : IsNoetherian X := isNoetherian_of_finiteType f
  exact exists_projectiveModification_of_finite_irreducibleComponents f
    NoetherianSpace.finite_irreducibleComponents

section GeneralBase

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- A quasi-compact quasi-separated `S`-scheme of locally finite type with finitely many
irreducible components has a finite cover by affine opens, each immersing over `S` into a
polynomial projective space `ℙ^σ_S`, whose common intersection is dense and quasi-compact. -/
private theorem exists_chowCover [LocallyOfFiniteType f] [CompactSpace X] [QuasiSeparatedSpace X]
    (hX : (irreducibleComponents X).Finite) :
    ∃ (ι : Type u) (_ : Finite ι) (W : ι → X.Opens), iSup W = ⊤ ∧ (∀ a, IsAffineOpen (W a)) ∧
      Dense ((⨅ a, W a : X.Opens) : Set X) ∧ IsCompact ((⨅ a, W a : X.Opens) : Set X) ∧
      ∀ a, ∃ (σ : Type u) (_ : Finite σ)
        (α : (W a).toScheme ⟶ Proj (homogeneousSubmodule σ (ULift.{u} ℤ))),
        IsImmersion (pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
          (g := specULiftZIsTerminal.from S) α ((W a).ι ≫ f)
          (specULiftZIsTerminal.hom_ext _ _)) := by
  obtain ⟨ι, _, W, hW, hcov, hd⟩ := X.exists_finite_cover_dense_iInter (P := fun V ↦
    IsAffineOpen V ∧ ∃ (σ : Type u) (_ : Finite σ)
      (α : V.toScheme ⟶ Proj (homogeneousSubmodule σ (ULift.{u} ℤ))),
      IsImmersion (pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
        (g := specULiftZIsTerminal.from S) α (V.ι ≫ f) (specULiftZIsTerminal.hom_ext _ _)))
    fun x ↦
      let ⟨V, hV, hxV, hηV, h⟩ := exists_genericPoints_subset_isImmersion_pullbackLift f hX x
      ⟨V, ⟨hV, h⟩, hxV, hηV⟩
  refine ⟨ι, inferInstance, W, hcov, fun a ↦ (hW a).1, by simpa only [Opens.coe_iInf] using hd, ?_,
    fun a ↦ (hW a).2⟩
  have hc := QuasiSeparatedSpace.isCompact_sInter (X := X)
    (s := Set.range fun a ↦ (W a : Set X)) (Set.finite_range _)
    (by rintro _ ⟨a, rfl⟩; exact Or.inl (W a).isOpen)
    (by rintro _ ⟨a, rfl⟩; exact (hW a).1.isCompact)
  simpa only [Set.sInter_range, Opens.coe_iInf] using hc

/-- The ambient scheme of Chow's lemma over a quasi-separated base: a dense open `U ⊆ X` with
quasi-compact inclusion, an `S`-scheme `T` proper over `S` with a closed immersion over `S` into
some `ℙ^τ_S`, and a morphism `U ⟶ T` over `S` whose graph closure projects to `T` by an
immersion. `T` is the product over `S` of the closures of the immersions of the members of a
cover of `X` by neighbourhoods of all generic points, and `U` is their common intersection. -/
private theorem exists_chowTarget_of_quasiSeparatedSpace [IsSeparated f] [LocallyOfFiniteType f]
    [CompactSpace X] [QuasiSeparatedSpace S] (hX : (irreducibleComponents X).Finite) :
    ∃ (U : X.Opens) (_ : QuasiCompact U.ι) (_ : Dense (U : Set X)) (T : Over S)
      (_ : IsProper T.hom) (τ : Type u) (_ : Finite τ)
      (E : T ⟶ (Over.pullback (specULiftZIsTerminal.from S)).obj
        (Over.mk (Proj.toSpecCoeff (homogeneousSubmodule τ (ULift.{u} ℤ)))))
      (_ : IsClosedImmersion E.left) (g : Over.mk (U.ι ≫ f) ⟶ T),
      IsImmersion (graphClosureSnd f T.hom U g.left (Over.w g)) := by
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  let t := specULiftZIsTerminal.from S
  let π (σ : Type u) := Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ))
  have (σ : Type u) [Finite σ] : IsProper (π σ) :=
    inferInstanceAs (IsProper (Proj (homogeneousSubmodule σ (ULift.{u} ℤ)) ↘
      Spec (.of (ULift.{u} ℤ))))
  obtain ⟨s, _, W, hW, hWa, hU, hcompactU, hα⟩ := exists_chowCover f hX
  choose σ hσ α hα using hα
  let U : X.Opens := ⨅ a, W a
  have hUW : ∀ a, U ≤ W a := iInf_le W
  have : CompactSpace U := isCompact_iff_compactSpace.mp hcompactU
  have : QuasiCompact U.ι := (quasiCompact_iff_compactSpace _).mpr inferInstance
  -- The immersions of the members of the cover and their closures in `ℙ^σ_S`.
  let ψ (a : s) : (W a).toScheme ⟶ pullback (π (σ a)) t :=
    pullback.lift (α a) ((W a).ι ≫ f) (specULiftZIsTerminal.hom_ext _ _)
  have (a : s) : IsImmersion (ψ a) := hα a
  have (a : s) : CompactSpace (W a) := isCompact_iff_compactSpace.mp (hWa a).isCompact
  have hψ (a : s) : ψ a ≫ pullback.snd (π (σ a)) t = (W a).ι ≫ f := pullback.lift_snd _ _ _
  have (a : s) : QuasiCompact (ψ a) := by
    have : QuasiCompact (ψ a ≫ pullback.snd (π (σ a)) t) := by rw [hψ]; infer_instance
    exact QuasiCompact.of_comp (ψ a) (pullback.snd (π (σ a)) t)
  -- The product over `S` of the closures, with its closed immersion into some `ℙ^τ_S`.
  let B (a : s) : Over S := Over.mk ((ψ a).imageι ≫ pullback.snd (π (σ a)) t)
  obtain ⟨τ, hτ, E, hE⟩ := exists_isClosedImmersion_pullback_finite_product B fun a ↦
    ⟨σ a, hσ a, Over.homMk (ψ a).imageι rfl, inferInstanceAs (IsClosedImmersion (ψ a).imageι)⟩
  have : IsClosedImmersion E.left := hE
  let T := ∏ᶜ B
  have : IsProper T.hom := by
    rw [← Over.w E]
    -- Over.w gives an equality of structure morphisms; expose its underlying composite.
    change IsProper (E.left ≫ pullback.snd (π τ) t)
    infer_instance
  -- The common open maps to `T` through the open immersions into the closures.
  let g : Over.mk (U.ι ≫ f) ⟶ T := Pi.lift fun a ↦
    Over.homMk (X.homOfLE (hUW a) ≫ (ψ a).toImage) (by
      -- Expose the structure morphisms of `Over.mk` to compose with the graph equation.
      change (X.homOfLE (hUW a) ≫ (ψ a).toImage) ≫ (ψ a).imageι ≫ pullback.snd (π (σ a)) t =
        U.ι ≫ f
      simp [hψ])
  have (a : s) : IsSeparated (B a).hom := by
    -- The structure morphism of `B a` is the closure of the image of `ψ a` over `S`.
    change IsSeparated ((ψ a).imageι ≫ pullback.snd (π (σ a)) t)
    infer_instance
  exact ⟨U, inferInstance, hU, T, inferInstance, τ, hτ, E, hE, g,
    isImmersion_graphClosureSnd hW hUW (q' := fun a ↦ (B a).hom) (h := fun a ↦ (Pi.π B a).left)
      (j := fun a ↦ (ψ a).toImage) (fun a ↦ Over.w (Pi.π B a))
      (fun a ↦ by simp [B, hψ]) (fun a ↦
        congrArg (fun b : Over.mk (U.ι ≫ f) ⟶ B a ↦ b.left) (Pi.lift_comp_π _ a))⟩

/-- **Chow's lemma.** Let `f : X ⟶ S` be separated and locally of finite type, with `S`
quasi-separated and `X` quasi-compact with finitely many irreducible components. Then there is a
surjective modification `p : Y ⟶ X` and a morphism `i : Y ⟶ Proj ℤ[σ]`, for a finite set `σ`
of coordinates, such that

* `(i, p ≫ f) : Y ⟶ ℙ^σ_S = Proj ℤ[σ] ×_ℤ S` is an immersion, so `Y` is quasi-projective
  over `S`;
* `(i, p) : Y ⟶ ℙ^σ_X` is a closed immersion, so `p` is projective;
* if `f` is proper, `(i, p ≫ f)` is a closed immersion, so `Y` is projective over `S`. -/
theorem exists_chowModification_of_quasiSeparatedSpace [IsSeparated f] [LocallyOfFiniteType f]
    [CompactSpace X] [QuasiSeparatedSpace S] (hX : (irreducibleComponents X).Finite) :
    ∃ (Y : Scheme.{u}) (p : Y ⟶ X) (σ : Type u) (_ : Finite σ)
      (i : Y ⟶ Proj (homogeneousSubmodule σ (ULift.{u} ℤ))),
      IsModification p ∧ Surjective p ∧
        IsImmersion (pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
          (g := specULiftZIsTerminal.from S) i (p ≫ f) (specULiftZIsTerminal.hom_ext _ _)) ∧
        IsClosedImmersion
          (pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
            (g := specULiftZIsTerminal.from X) i p (specULiftZIsTerminal.hom_ext _ _)) ∧
        (IsProper f → IsClosedImmersion
          (pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
            (g := specULiftZIsTerminal.from S) i (p ≫ f) (specULiftZIsTerminal.hom_ext _ _))) := by
  obtain ⟨U, _, hU, T, _, τ, hτ, E, hE, g, _⟩ :=
    exists_chowTarget_of_quasiSeparatedSpace f hX
  let t := specULiftZIsTerminal.from S
  let π := Proj.toSpecCoeff (homogeneousSubmodule τ (ULift.{u} ℤ))
  let p := graphClosureFst f T.hom U g.left (Over.w g)
  let q := graphClosureSnd f T.hom U g.left (Over.w g)
  let i := q ≫ E.left ≫ pullback.fst π t
  -- The immersion into `ℙ^τ_S` is the projection to `T` followed by the embedding of `T`.
  have hq : pullback.lift (f := π) (g := t) i (p ≫ f) (specULiftZIsTerminal.hom_ext _ _) =
      q ≫ E.left := by
    refine pullback.hom_ext (by simp [i]) ?_
    have hE' : E.left ≫ pullback.snd π t = T.hom := Over.w E
    simp only [i, pullback.lift_snd, Category.assoc, hE']
    exact graphClosureFst_comp f T.hom U g.left (Over.w g)
  have hi : IsImmersion (pullback.lift (f := π) (g := t) i (p ≫ f)
      (specULiftZIsTerminal.hom_ext _ _)) := by
    rw [hq]
    infer_instance
  -- The morphism to `ℙ^τ_X` followed by the base change of `f` is the immersion into `ℙ^τ_S`.
  have : IsImmersion (pullback.lift (f := π) (g := specULiftZIsTerminal.from X) i p
      (specULiftZIsTerminal.hom_ext _ _)) := by
    let m := pullback.map π (specULiftZIsTerminal.from X) π t (𝟙 _) f (𝟙 _)
      (by simp) (specULiftZIsTerminal.hom_ext _ _)
    have : IsImmersion (pullback.lift (f := π) (g := specULiftZIsTerminal.from X) i p
        (specULiftZIsTerminal.hom_ext _ _) ≫ m) := by
      convert hi using 1
      exact pullback.hom_ext (by simp [m]) (by simp [m])
    exact IsImmersion.of_comp _ m
  have hp : IsModification p := isModification_graphClosureFst hU
  refine ⟨_, p, τ, hτ, i, hp, inferInstance, hi, ?_, fun _ ↦ ?_⟩
  · -- Over `X`, the second component `p` is proper and `ℙ^τ_X ⟶ X` is separated.
    have : UniversallyClosed (pullback.lift (f := π) (g := specULiftZIsTerminal.from X) i p
        (specULiftZIsTerminal.hom_ext _ _) ≫ pullback.snd π _) := by
      rw [pullback.lift_snd]
      infer_instance
    exact .of_comp_of_isSeparated _ (pullback.snd π _)
  · -- For `f` proper, so is the second component `p ≫ f`.
    have : UniversallyClosed (pullback.lift (f := π) (g := t) i (p ≫ f)
        (specULiftZIsTerminal.hom_ext _ _) ≫ pullback.snd π t) := by
      rw [pullback.lift_snd]
      infer_instance
    exact .of_comp_of_isSeparated _ (pullback.snd π t)

/-- **Chow's lemma** (Stacks, Lemma 30.18.1 (0200)). Let `S` be a Noetherian scheme and
`f : X ⟶ S` separated of finite type. Then there is a surjective modification `p : Y ⟶ X` and a
morphism `i : Y ⟶ Proj ℤ[σ]`, for a finite set `σ` of coordinates, such that `(i, p ≫ f)` is an
immersion of `Y` into `ℙ^σ_S = Proj ℤ[σ] ×_ℤ S`, `(i, p)` is a closed immersion of `Y` into
`ℙ^σ_X`, and `(i, p ≫ f)` is a closed immersion when `f` is proper. -/
theorem exists_chowModification [IsNoetherian S] [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] :
    ∃ (Y : Scheme.{u}) (p : Y ⟶ X) (σ : Type u) (_ : Finite σ)
      (i : Y ⟶ Proj (homogeneousSubmodule σ (ULift.{u} ℤ))),
      IsModification p ∧ Surjective p ∧
        IsImmersion (pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
          (g := specULiftZIsTerminal.from S) i (p ≫ f) (specULiftZIsTerminal.hom_ext _ _)) ∧
        IsClosedImmersion
          (pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
            (g := specULiftZIsTerminal.from X) i p (specULiftZIsTerminal.hom_ext _ _)) ∧
        (IsProper f → IsClosedImmersion
          (pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
            (g := specULiftZIsTerminal.from S) i (p ≫ f) (specULiftZIsTerminal.hom_ext _ _))) := by
  have : IsNoetherian X := isNoetherian_of_finiteType f
  exact exists_chowModification_of_quasiSeparatedSpace f
    NoetherianSpace.finite_irreducibleComponents

end GeneralBase

end TauCeti.AlgebraicGeometry
