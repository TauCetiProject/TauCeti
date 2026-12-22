/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Products
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Immersion
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.GraphClosure
public import TauCeti.AlgebraicGeometry.Scheme.DenseAffineCover
public import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Morphisms.Proper

/-!
# Chow's lemma

Let `f : X ⟶ S` be separated and locally of finite type, with `S` quasi-separated and `X`
quasi-compact with finitely many irreducible components; for instance `S` Noetherian and `f` of
finite type, or `S` affine and `f` of finite type with finitely many irreducible components in
`X`. Then `X` admits a surjective modification `Y ⟶ X` whose source immerses into a
finite-dimensional projective space `ℙ^σ_S` over `S`. The modification itself has a closed
embedding into `ℙ^σ_X`, and if `f` is proper, `Y` is a closed subscheme of `ℙ^σ_S`. No
reducedness, integrality or field hypothesis is imposed.

Projective space over `S` is `ℙ^σ_S = Proj ℤ[σ] ×_ℤ S`, the pullback of
`Proj.toSpecCoeff : Proj ℤ[σ] ⟶ Spec ℤ` along `S ⟶ Spec ℤ`. An affine open of `X` need not
immerse into such a space unless it maps into an affine open of `S`, and affine opens with that
property need not contain all generic points of `X`. So each point of `X` is given a
neighbourhood that is a finite disjoint union of such affine opens, one around the point and one
around each generic point of a component not containing it; it contains all generic points and
immerses into some `ℙ^σ_S`
(`TauCeti.AlgebraicGeometry.exists_genericPoints_subset_isImmersion_pullbackLift`).
Finitely many of these neighbourhoods cover `X`, and their intersection is dense. Each
immersion is open in its scheme-theoretic closure, which is projective over `S`, and the product
over `S` of these closures embeds into one `ℙ^τ_S` by the Segre embedding. The graph closure of
the common open then gives Chow's lemma.

Over an affine base `Spec R`, base change of the coefficients
(`TauCeti.MvPolynomial.isPullback_projectiveCoeffMap`) identifies `ℙ^σ_{Spec R}` with
`Proj R[σ]`, which gives the affine statement in terms of `Proj R[σ]`.

## Main results

* `TauCeti.AlgebraicGeometry.exists_chowModification_of_quasiSeparatedSpace`: Chow's lemma over
  a quasi-separated base, for `X` quasi-compact with finitely many irreducible components.
* `TauCeti.AlgebraicGeometry.exists_chowModification`: Chow's lemma over a Noetherian base.
* `TauCeti.AlgebraicGeometry.exists_chowModification_of_finite_irreducibleComponents`: Chow's
  lemma over an affine base `Spec R`.
* `TauCeti.AlgebraicGeometry.exists_projectiveModification`: a proper scheme over a Noetherian
  ring has a surjective modification by a projective scheme.

## References

* The Stacks Project, Section 30.18, *Chow's Lemma* (tag 0200).
* The Stacks Project, Lemma 32.12.1 (tag 0202), Chow's lemma over a quasi-separated base for `X`
  quasi-compact with finitely many irreducible components.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TopologicalSpace

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace TauCeti.AlgebraicGeometry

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
  obtain ⟨τ, _, E, hE⟩ := exists_isClosedImmersion_pullback_finite_product B fun a ↦
    ⟨σ a, hσ a, Over.homMk (ψ a).imageι rfl, inferInstanceAs (IsClosedImmersion (ψ a).imageι)⟩
  have : IsClosedImmersion E.left := hE
  let T := ∏ᶜ B
  -- `Proj.toSpecCoeff` is the structure morphism of the projective `ℤ`-scheme `Proj ℤ[τ]`.
  have : IsProper (Proj.toSpecCoeff (homogeneousSubmodule τ (ULift.{u} ℤ))) := by
    rw [← Proj.over_polynomial]
    infer_instance
  have : IsProper T.hom := by
    rw [← Over.w E]
    -- Over.w gives an equality of structure morphisms; expose its underlying composite.
    change IsProper
      (E.left ≫ pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule τ (ULift.{u} ℤ))) t)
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
  exact ⟨U, inferInstance, hU, T, inferInstance, τ, inferInstance, E, hE, g,
    isImmersion_graphClosureSnd hW hUW (q' := fun a ↦ (B a).hom) (h := fun a ↦ (Pi.π B a).left)
      (j := fun a ↦ (ψ a).toImage) (fun a ↦ Over.w (Pi.π B a))
      (fun a ↦ by simp [B, hψ]) (fun a ↦
        congrArg (fun b : Over.mk (U.ι ≫ f) ⟶ B a ↦ b.left) (Pi.lift_comp_π _ a))⟩

/-- A morphism `(i, q) : Y ⟶ ℙ^τ_B` that is an immersion is a closed immersion when its second
component `q : Y ⟶ B` is universally closed, since `ℙ^τ_B ⟶ B` is separated. -/
private theorem isClosedImmersion_pullbackLift {Y B : Scheme.{u}} {τ : Type u}
    (i : Y ⟶ Proj (homogeneousSubmodule τ (ULift.{u} ℤ))) (q : Y ⟶ B) [UniversallyClosed q]
    [IsImmersion (pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule τ (ULift.{u} ℤ)))
      (g := specULiftZIsTerminal.from B) i q (specULiftZIsTerminal.hom_ext _ _))] :
    IsClosedImmersion (pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule τ (ULift.{u} ℤ)))
      (g := specULiftZIsTerminal.from B) i q (specULiftZIsTerminal.hom_ext _ _)) := by
  have : UniversallyClosed (pullback.lift
      (f := Proj.toSpecCoeff (homogeneousSubmodule τ (ULift.{u} ℤ)))
      (g := specULiftZIsTerminal.from B) i q (specULiftZIsTerminal.hom_ext _ _) ≫
        pullback.snd _ _) := by
    rw [pullback.lift_snd]
    infer_instance
  exact .of_comp_of_isSeparated _ (pullback.snd _ _)

/-- **Chow's lemma** (Stacks, Lemma 32.12.1 (0202)). Let `f : X ⟶ S` be separated and locally of
finite type, with `S` quasi-separated and `X` quasi-compact with finitely many irreducible
components. Then there is a surjective modification `p : Y ⟶ X` and a morphism
`i : Y ⟶ Proj ℤ[σ]`, for a finite set `σ` of coordinates, such that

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
  refine ⟨_, p, τ, hτ, i, hp, inferInstance, hi, isClosedImmersion_pullbackLift i p,
    fun _ ↦ isClosedImmersion_pullbackLift i (p ≫ f)⟩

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

/-- **Chow's lemma over an affine base.** A separated scheme of finite type with finitely
many irreducible components admits a surjective modification whose source immerses into a
finite-dimensional projective space over the base. The same immersion gives a closed embedding
over the original scheme, so the modification morphism is projective. This is
`exists_chowModification_of_quasiSeparatedSpace` over `Spec R`, with `ℙ^σ_{Spec R}` identified
with `Proj R[σ]`. -/
theorem exists_chowModification_of_finite_irreducibleComponents
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hX : (irreducibleComponents X).Finite) :
    ∃ (Y : Scheme.{u}) (p : Y ⟶ X) (σ : Type u) (_ : Finite σ)
      (i : Y ⟶ Proj (homogeneousSubmodule σ R))
      (h : p ≫ f = i ≫ Proj.toSpecCoeff (homogeneousSubmodule σ R)),
      IsModification p ∧ Surjective p ∧ IsImmersion i ∧
        IsClosedImmersion (pullback.lift p i h) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨Y, p, σ, hσ, i, hp, hs, hi, -, -⟩ := exists_chowModification_of_quasiSeparatedSpace f hX
  -- `ℙ^σ_{Spec R} = Proj ℤ[σ] ×_ℤ Spec R` is `Proj R[σ]`, by base change of the coefficients.
  let : Algebra (ULift.{u} ℤ) R := ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra
  have hpb : IsPullback (TauCeti.MvPolynomial.projectiveCoeffMap σ (ULift.{u} ℤ) R)
      (Proj.toSpecCoeff (homogeneousSubmodule σ R))
      (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
      (specULiftZIsTerminal.from (Spec (.of R))) := by
    convert TauCeti.MvPolynomial.isPullback_projectiveCoeffMap σ (ULift.{u} ℤ) R using 1
    exact specULiftZIsTerminal.hom_ext _ _
  let i' := hpb.lift i (p ≫ f) (specULiftZIsTerminal.hom_ext _ _)
  have h : p ≫ f = i' ≫ Proj.toSpecCoeff (homogeneousSubmodule σ R) :=
    (hpb.lift_snd _ _ _).symm
  have : IsImmersion i' := by
    have : i' = pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
        (g := specULiftZIsTerminal.from (Spec (.of R))) i (p ≫ f)
        (specULiftZIsTerminal.hom_ext _ _) ≫ hpb.isoPullback.inv := by
      rw [Iso.eq_comp_inv]
      exact pullback.hom_ext (by simp [i']) (by simp [i'])
    rw [this]
    infer_instance
  -- The graph of `i'` over `X` is an immersion whose first component `p` is proper.
  have : IsImmersion (pullback.lift p i' h) := by
    have : IsImmersion (pullback.lift p i' h ≫
        pullback.snd f (Proj.toSpecCoeff (homogeneousSubmodule σ R))) := by
      rw [pullback.lift_snd]
      infer_instance
    exact IsImmersion.of_comp _ (pullback.snd f (Proj.toSpecCoeff (homogeneousSubmodule σ R)))
  have : UniversallyClosed (pullback.lift p i' h ≫
      pullback.fst f (Proj.toSpecCoeff (homogeneousSubmodule σ R))) := by
    rw [pullback.lift_fst]
    infer_instance
  exact ⟨Y, p, σ, hσ, i', h, hp, hs, inferInstance, .of_comp_of_isSeparated _
    (pullback.fst f (Proj.toSpecCoeff (homogeneousSubmodule σ R)))⟩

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

end TauCeti.AlgebraicGeometry
