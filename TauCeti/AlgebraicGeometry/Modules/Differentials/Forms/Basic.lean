/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic

/-!
# Sheaves of relative differential forms

For a scheme `X` with a structure morphism `f : X ⟶ Spec R`, the sheaf `Ωᵖ_{X/R}` of relative
differential `p`-forms is the `p`-th exterior power, as a sheaf of `𝒪_X`-modules, of the sheaf of
relative differentials `Ω_{X/R}`. The exterior power is taken of the sheaf, not of its global
sections: on a smooth scheme it is the sheaf whose local frames are the wedge products of a local
frame of `Ω_{X/R}`.

The structure morphism is an explicit argument, so that a base change `X_K ⟶ Spec K` or any other
morphism to `Spec R` can be used directly; the statements below that compare with `Ω_{X/R}` use
the structure morphism `X ↘ Spec R` of an `X.Over (Spec R)` instance.

In degree zero `Ωᵖ_{X/R}` is `𝒪_X` and in degree one it is `Ω_{X/R}`. If `X` is smooth of
relative dimension `n` over `Spec R`, then `Ωᵖ_{X/R}` is finite locally free of rank `n.choose p`;
in particular the top-degree forms `Ωⁿ_{X/R}` are an invertible sheaf, identified with the
determinant `det Ω_{X/R}` (the canonical sheaf of `X` over `R`), and `Ωᵖ_{X/R}` vanishes for
`p > n`. Differential forms commute with arbitrary base change of the base ring: for a cartesian
square `X' = X ×_{Spec R} Spec S`, the pullback of `Ωᵖ_{X/R}` is `Ωᵖ_{X'/S}`.

## Main declarations

* `TauCeti.AlgebraicGeometry.differentialForms R f p`: the sheaf `Ωᵖ_{X/R}`;
* `isQuasicoherent_differentialForms`: `Ωᵖ_{X/R}` is quasi-coherent, for every scheme over `R`;
* `differentialFormsZeroIso` and `differentialFormsOneIso`: `Ω⁰_{X/R} ≅ 𝒪_X` and
  `Ω¹_{X/R} ≅ Ω_{X/R}`;
* `FiniteLocallyFreeSheaf.differentialForms R X p`, `FiniteLocallyFreeSheaf.differentialForms_def`,
  `FiniteLocallyFreeSheaf.rank_differentialForms_apply'` and
  `FiniteLocallyFreeSheaf.rank_differentialForms_apply`: on a smooth scheme `Ωᵖ_{X/R}` is the
  finite locally free exterior power of `Ω_{X/R}`, of rank `n.choose p` in relative dimension `n`;
* `isZero_differentialForms`: `Ωᵖ_{X/R} = 0` for `p` above the relative dimension;
* `AlgebraicGeometry.Scheme.Hom.rank_exteriorPower_relativeDifferentialsBundle_apply` and
  `AlgebraicGeometry.Scheme.Hom.isZero_exteriorPower_relativeDifferentials`: the same rank and
  vanishing for the relative `p`-forms of a smooth morphism `X ⟶ S` over an arbitrary base `S`;
* `isInvertible_differentialForms` and `differentialFormsIsoDet`: the top-degree forms are
  invertible and are the determinant of `Ω_{X/R}`;
* `AlgebraicGeometry.Scheme.canonicalBundle`: the top-degree forms as a line bundle;
* `AlgebraicGeometry.Scheme.canonicalSheaf`: the determinant `det Ω_{X/R}` as a line bundle, which
  needs no choice of relative dimension; `differentialFormsIsoDet` identifies it with the
  top-degree forms;
* `differentialFormsBaseChangeIso`: `g^* Ωᵖ_{X/R} ≅ Ωᵖ_{X'/S}` for a base change
  `X' = X ×_{Spec R} Spec S` along any ring homomorphism `R → S`.

## References

* R. Hartshorne, *Algebraic Geometry*, Section II.8 (the sheaves `Ωᵖ = ⋀ᵖ Ω` and the canonical
  sheaf `ω = ⋀ⁿ Ω` of a nonsingular variety of dimension `n`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R] {X : Scheme.{u}}

/-- The sheaf `Ωᵖ_{X/R}` of **relative differential `p`-forms** of a scheme `X` along a structure
morphism `f : X ⟶ Spec R`: the `p`-th exterior power, as a sheaf of `𝒪_X`-modules, of the sheaf of
relative differentials `Ω_{X/R}` defined by `f`. -/
def differentialForms (f : X ⟶ Spec (.of R)) (p : ℕ) : X.Modules :=
  letI : X.Over (Spec (.of R)) := ⟨f⟩
  (SheafOfModules.exteriorPower X.sheaf p).obj (X.relativeDifferentials R)

/-- The sheaf of relative differential `p`-forms is quasi-coherent, with no smoothness or finiteness
assumption. -/
instance isQuasicoherent_differentialForms (f : X ⟶ Spec (.of R)) (p : ℕ) :
    (differentialForms R f p).IsQuasicoherent :=
  letI : X.Over (Spec (.of R)) := ⟨f⟩
  Scheme.Modules.isQuasicoherent_exteriorPower p (X.relativeDifferentials R)

/-- The sheaf of differential `0`-forms is the structure sheaf. -/
def differentialFormsZeroIso (f : X ⟶ Spec (.of R)) :
    differentialForms R f 0 ≅ SheafOfModules.unit X.ringCatSheaf :=
  (SheafOfModules.exteriorPowerZeroIso X.sheaf).app _

variable (X) [X.Over (Spec (.of R))]

/-- For the structure morphism of a scheme over `Spec R`, `Ωᵖ_{X/R}` is the `p`-th exterior power
of `Ω_{X/R}`. -/
lemma differentialForms_def (p : ℕ) :
    differentialForms R (X ↘ Spec (.of R)) p =
      (SheafOfModules.exteriorPower X.sheaf p).obj (X.relativeDifferentials R) :=
  (rfl)

/-- The sheaf of differential `1`-forms is the sheaf of relative differentials. -/
def differentialFormsOneIso :
    differentialForms R (X ↘ Spec (.of R)) 1 ≅ X.relativeDifferentials R :=
  (SheafOfModules.exteriorPowerOneIso X.sheaf).app _

/-- The identification in degree zero is induced by the unit of the exterior algebra. -/
lemma differentialFormsZeroIso_hom :
    (differentialFormsZeroIso R (X ↘ Spec (.of R))).hom =
      eqToHom (differentialForms_def R X 0) ≫
        (SheafOfModules.exteriorPowerZeroIso X.sheaf).hom.app (X.relativeDifferentials R) :=
  -- `differentialForms_def` holds by definition, so its `eqToHom` is the identity.
  (Category.id_comp _).symm

/-- The identification `Ω¹_{X/R} ≅ Ω_{X/R}` is the degree-one identification of the exterior power
with the module itself, read through `differentialForms_def`. -/
lemma differentialFormsOneIso_hom :
    (differentialFormsOneIso R X).hom = eqToHom (differentialForms_def R X 1) ≫
      (SheafOfModules.exteriorPowerOneIso X.sheaf).hom.app (X.relativeDifferentials R) :=
  -- `differentialForms_def` holds by definition, so its `eqToHom` is the identity.
  (Category.id_comp _).symm

private lemma differentialForms_hom_app_exteriorPowerSections_mk {p : ℕ} {N : X.Modules}
    (φ : (SheafOfModules.exteriorPower X.sheaf p).obj (X.relativeDifferentials R) ⟶ N)
    (ψ : (PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) p).obj
      (X.relativeDifferentials R).val ⟶ N.val)
    (hψ : (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) p).obj
          (X.relativeDifferentials R).val) ≫
        ((SheafOfModules.exteriorPowerIso p (X.relativeDifferentials R)).inv ≫ φ).val = ψ)
    (U : X.Opens) (m : Fin p → Γ(X.relativeDifferentials R, U)) :
    (eqToHom (differentialForms_def R X p) ≫ φ).app U
      ((eqToHom (differentialForms_def R X p).symm).app U
        ((X.relativeDifferentials R).exteriorPowerSections U p (ModuleCat.exteriorPower.mk m))) =
      ψ.app (op U) (ModuleCat.exteriorPower.mk
        (R := X.presheaf.obj (op U)) (M := PresheafOfModulesOfCommRing.obj
          (R := X.presheaf) (X.relativeDifferentials R).val (op U)) m) := by
  -- The sections functor and the underlying presheaf use definitionally equal module structures.
  erw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Scheme.Modules.exteriorPowerSections_mk,
    SheafOfModules.exteriorPowerMk_def (R := X.sheaf) (X.relativeDifferentials R) (op U) m]
  exact congrArg (fun τ ↦ τ.app (op U) (ModuleCat.exteriorPower.mk
    (R := X.presheaf.obj (op U)) (M := PresheafOfModulesOfCommRing.obj
      (R := X.presheaf) (X.relativeDifferentials R).val (op U)) m)) hψ

@[simp↓]
theorem differentialFormsZeroIso_hom_app_exteriorPowerSections_mk (U : X.Opens)
    (m : Fin 0 → Γ(X.relativeDifferentials R, U)) :
    (differentialFormsZeroIso R (X ↘ Spec (.of R))).hom.app U
      ((eqToHom (differentialForms_def R X 0).symm).app U
        ((X.relativeDifferentials R).exteriorPowerSections U 0
          (ModuleCat.exteriorPower.mk m))) = (1 : Γ(X, U)) := by
  rw [differentialFormsZeroIso_hom]
  refine (differentialForms_hom_app_exteriorPowerSections_mk R X _ _
    (SheafOfModules.unit_comp_val_exteriorPowerZeroIso_hom_app (R := X.sheaf)
      (X.relativeDifferentials R)) U m).trans ?_
  rw [PresheafOfModulesOfCommRing.exteriorPowerZeroIso_hom_app_app]
  exact ModuleCat.exteriorPower.iso₀_hom_apply
    (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf)
      (X.relativeDifferentials R).val (op U)) m

@[simp↓]
theorem differentialFormsOneIso_hom_app_exteriorPowerSections_mk (U : X.Opens)
    (m : Fin 1 → Γ(X.relativeDifferentials R, U)) :
    (differentialFormsOneIso R X).hom.app U
      ((eqToHom (differentialForms_def R X 1).symm).app U
        ((X.relativeDifferentials R).exteriorPowerSections U 1
          (ModuleCat.exteriorPower.mk m))) = m 0 := by
  rw [differentialFormsOneIso_hom]
  -- The sections functor and the underlying presheaf use definitionally equal module structures.
  erw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  exact Scheme.Modules.exteriorPowerOneIso_hom_app_exteriorPowerSections_mk _ U m

/-- Restriction to a smaller open preserves wedges of exact one-forms. -/
lemma differentialForms_map_exteriorPowerSections_mk_d
    {V W : X.Opens} (h : V ≤ W) (p : ℕ) (v : Fin p → Γ(X, W)) (w : Fin p → Γ(X, V))
    (hw : ∀ k, X.presheaf.map (homOfLE h).op (v k) = w k) :
    (differentialForms R (X ↘ Spec (.of R)) p).presheaf.map (homOfLE h).op
      ((eqToHom (differentialForms_def R X p).symm).app W
        ((X.relativeDifferentials R).exteriorPowerSections W p
          (ModuleCat.exteriorPower.mk (fun k ↦ (X.universalDerivation R).d (X := op W) (v k))))) =
      (eqToHom (differentialForms_def R X p).symm).app V
        ((X.relativeDifferentials R).exteriorPowerSections V p
          (ModuleCat.exteriorPower.mk (fun k ↦
            (X.universalDerivation R).d (X := op V) (w k)))) := by
  refine ((eqToHom (differentialForms_def R X p).symm).naturality_apply (homOfLE h) _).symm.trans ?_
  refine congrArg ((eqToHom (differentialForms_def R X p).symm).app V)
    (((X.relativeDifferentials R).exteriorPowerSections_restrict_mk (homOfLE h) p _).trans ?_)
  congr 1; congr 1; funext k
  exact ((X.universalDerivation R).d_map (homOfLE h).op (v k)).symm.trans (congrArg _ (hw k))

/-- The sheaf `Ωᵖ_{X/R}` of differential `p`-forms of a scheme smooth over `Spec R`, as a finite
locally free sheaf. -/
def FiniteLocallyFreeSheaf.differentialForms [Smooth (X ↘ Spec (.of R))] (p : ℕ) :
    FiniteLocallyFreeSheaf X :=
  (exteriorPower X p).obj (relativeDifferentials R X)

/-- The underlying sheaf of `FiniteLocallyFreeSheaf.differentialForms R X p` is `Ωᵖ_{X/R}`. -/
@[simp]
lemma FiniteLocallyFreeSheaf.differentialForms_obj [Smooth (X ↘ Spec (.of R))] (p : ℕ) :
    (differentialForms R X p).obj =
      TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) p := by
  rw [differentialForms, exteriorPower_obj_obj, relativeDifferentials_obj, differentialForms_def]

/-- On a scheme smooth over `Spec R`, `FiniteLocallyFreeSheaf.differentialForms R X p` is the
`p`-th exterior power of the finite locally free sheaf `Ω_{X/R}`. -/
lemma FiniteLocallyFreeSheaf.differentialForms_def [Smooth (X ↘ Spec (.of R))] (p : ℕ) :
    differentialForms R X p = (exteriorPower X p).obj (relativeDifferentials R X) :=
  (rfl)

variable {X}

/-- On a scheme smooth over `Spec R`, the rank of the sheaf of differential `p`-forms at `x` is
`r.choose p`, where `r` is the rank of `Ω_{X/R}` at `x`. -/
@[simp]
theorem FiniteLocallyFreeSheaf.rank_differentialForms_apply' [Smooth (X ↘ Spec (.of R))] (p : ℕ)
    (x : X) : (differentialForms R X p).rank x = ((relativeDifferentials R X).rank x).choose p := by
  rw [differentialForms_def, rank_exteriorPower_apply]

/-- On a scheme smooth of relative dimension `n` over `Spec R`, the sheaf of differential
`p`-forms has rank `n.choose p` at every point. -/
theorem FiniteLocallyFreeSheaf.rank_differentialForms_apply (n p : ℕ)
    [SmoothOfRelativeDimension n (X ↘ Spec (.of R))] (x : X) :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    (differentialForms R X p).rank x = n.choose p := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  rw [rank_differentialForms_apply', rank_relativeDifferentials_apply R n]

/-- For a morphism `f : X ⟶ S` smooth of relative dimension `n`, over an arbitrary base `S`, the
sheaf `Ωᵖ_{X/S}` of relative `p`-forms has rank `n.choose p` at every point. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.rank_exteriorPower_relativeDifferentialsBundle_apply
    {X S : Scheme.{u}} (f : X ⟶ S) (n p : ℕ) [SmoothOfRelativeDimension n f] (x : X) :
    haveI := SmoothOfRelativeDimension.smooth n f
    ((FiniteLocallyFreeSheaf.exteriorPower X p).obj f.relativeDifferentialsBundle).rank x =
      n.choose p := by
  have := SmoothOfRelativeDimension.smooth n f
  rw [FiniteLocallyFreeSheaf.rank_exteriorPower_apply, f.rank_relativeDifferentialsBundle_apply n]

/-- For a morphism `f : X ⟶ S` smooth of relative dimension `n`, over an arbitrary base `S`, there
are no nonzero relative `p`-forms for `p > n`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isZero_exteriorPower_relativeDifferentials
    {X S : Scheme.{u}} (f : X ⟶ S) {n p : ℕ} [SmoothOfRelativeDimension n f] (hp : n < p) :
    IsZero ((SheafOfModules.exteriorPower X.sheaf p).obj f.relativeDifferentials) := by
  have := SmoothOfRelativeDimension.smooth n f
  rw [← f.relativeDifferentialsBundle_obj, ← FiniteLocallyFreeSheaf.exteriorPower_obj_obj]
  exact (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).2 fun x ↦ by
    rw [f.rank_exteriorPower_relativeDifferentialsBundle_apply n, Nat.choose_eq_zero_of_lt hp]

variable (X)

/-- On a scheme smooth of relative dimension `n` over `Spec R`, there are no nonzero differential
`p`-forms for `p > n`. -/
theorem isZero_differentialForms {n p : ℕ} [SmoothOfRelativeDimension n (X ↘ Spec (.of R))]
    (hp : n < p) : IsZero (differentialForms R (X ↘ Spec (.of R)) p) := by
  rw [differentialForms_def]
  exact ((X ↘ Spec (.of R)).isZero_exteriorPower_relativeDifferentials hp).of_iso
    ((SheafOfModules.exteriorPower X.sheaf p).mapIso (X.relativeDifferentialsOverSpecIso R)).symm

/-- On a scheme smooth of relative dimension `n` over `Spec R`, the sheaf `Ωⁿ_{X/R}` of top-degree
differential forms is invertible. -/
theorem isInvertible_differentialForms (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of R))] :
    SheafOfModules.isInvertible X (differentialForms R (X ↘ Spec (.of R)) n) := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  rw [← FiniteLocallyFreeSheaf.differentialForms_obj]
  exact (FiniteLocallyFreeSheaf.differentialForms R X n).isInvertible_iff_forall_rank_eq_one.2
    fun x ↦ by rw [FiniteLocallyFreeSheaf.rank_differentialForms_apply R n, Nat.choose_self]

/-- The canonical line bundle of a smooth scheme of relative dimension `n` over `Spec R` is
its sheaf of differential `n`-forms. -/
def _root_.AlgebraicGeometry.Scheme.canonicalBundle (n : ℕ)
    [SmoothOfRelativeDimension n (X ↘ Spec (.of R))] : InvertibleSheaf X :=
  ⟨differentialForms R (X ↘ Spec (.of R)) n, isInvertible_differentialForms R X n⟩

/-- The underlying module of the canonical line bundle is the sheaf of top forms. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.canonicalBundle_obj (n : ℕ)
    [SmoothOfRelativeDimension n (X ↘ Spec (.of R))] :
    (X.canonicalBundle R n).obj = differentialForms R (X ↘ Spec (.of R)) n :=
  (rfl)

/-- On a scheme smooth of relative dimension `n` over `Spec R`, the sheaf `Ωⁿ_{X/R}` of top-degree
differential forms is the determinant `det Ω_{X/R}` of the sheaf of relative differentials: the
determinant is the exterior power in the degree given by the rank, which is `n` everywhere. -/
def differentialFormsIsoDet (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of R))] :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    differentialForms R (X ↘ Spec (.of R)) n ≅
      (FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.relativeDifferentials R X)).obj :=
  haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  eqToIso (differentialForms_def R X n) ≪≫
    ((locallyConstantExteriorPowerIso _
      (FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R n)).app _).symm ≪≫
    eqToIso (by
      rw [FiniteLocallyFreeSheaf.det_obj, FiniteLocallyFreeSheaf.relativeDifferentials_obj])

/-- The **canonical sheaf** `ω_{X/R} = det Ω_{X/R}` of a scheme `X` smooth over `Spec R`: the
determinant of the finite locally free sheaf of relative differentials. On a scheme smooth of
relative dimension `n` it is the sheaf of top-degree forms `Ωⁿ_{X/R}`
(`TauCeti.AlgebraicGeometry.differentialFormsIsoDet`). It is an abbreviation, so the results on
`det Ω_{X/R}` apply to it directly. -/
abbrev _root_.AlgebraicGeometry.Scheme.canonicalSheaf [Smooth (X ↘ Spec (.of R))] :
    InvertibleSheaf X :=
  FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.relativeDifferentials R X)

section BaseChange

variable {R} {S : Type u} [CommRing S] [Algebra R S] {X} {X' : Scheme.{u}}
  [X'.Over (Spec (.of S))] {g : X' ⟶ X}
  (H : IsPullback g (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S))))

/-- **Differential forms commute with arbitrary base change of the affine base ring.** For a
cartesian square `X' = X ×_{Spec R} Spec S` along any ring homomorphism `R → S`, with no flatness
or finiteness assumption, the pullback of `Ωᵖ_{X/R}` is `Ωᵖ_{X'/S}`. -/
def differentialFormsBaseChangeIso (p : ℕ) :
    (Scheme.Modules.pullback g).obj (differentialForms R (X ↘ Spec (.of R)) p) ≅
      differentialForms S (X' ↘ Spec (.of S)) p :=
  (Scheme.Modules.pullback g).mapIso (eqToIso (differentialForms_def R X p)) ≪≫
    asIso ((Scheme.Modules.pullbackExteriorPowerComparison g p).app
      (X.relativeDifferentials R)) ≪≫
    (SheafOfModules.exteriorPower X'.sheaf p).mapIso (relativeDifferentialsBaseChangeIso H) ≪≫
    eqToIso (differentialForms_def S X' p).symm

/-- The forward map of `differentialFormsBaseChangeIso` is the exterior-power pullback comparison
`g^* (⋀ᵖ Ω_{X/R}) ⟶ ⋀ᵖ (g^* Ω_{X/R})` followed by `⋀ᵖ` of the base change map
`g^* Ω_{X/R} ⟶ Ω_{X'/S}`. -/
lemma differentialFormsBaseChangeIso_hom (p : ℕ) :
    (differentialFormsBaseChangeIso H p).hom =
      (Scheme.Modules.pullback g).map (eqToHom (differentialForms_def R X p)) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison g p).app (X.relativeDifferentials R) ≫
        (SheafOfModules.exteriorPower X'.sheaf p).map
          (relativeDifferentialsPullbackHom H.toCommSq) ≫
        eqToHom (differentialForms_def S X' p).symm := by
  rw [← relativeDifferentialsBaseChangeIso_hom H]
  rfl

end BaseChange

end

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

/-- For a formally unramified (in particular étale) morphism `f : X ⟶ S` over an arbitrary base
`S`, every positive exterior power `⋀^{q + 1} Ω_{X/S}` is zero. -/
theorem isZero_exteriorPower_succ_relativeDifferentials_of_formallyUnramified
    {X S : Scheme.{u}} (f : X ⟶ S) [FormallyUnramified f] (q : ℕ) :
    CategoryTheory.Limits.IsZero
      ((_root_.SheafOfModules.exteriorPower X.sheaf (q + 1)).obj f.relativeDifferentials) :=
  TauCeti.SheafOfModules.isZero_exteriorPower_succ_of_isZero f.isZero_relativeDifferentials q

end AlgebraicGeometry.Scheme.Hom
