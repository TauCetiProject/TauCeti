/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.ProjectionFormula
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Pairing
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.Modules.Frame
import TauCeti.AlgebraicGeometry.Modules.Pullback.Frame
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Pushforward
import TauCeti.CategoryTheory.Monoidal.Rigid.Contraction

/-!
# Transposing a pairing on higher direct images

Let `f : X ⟶ Y` be a morphism of schemes, `E` a finite locally free sheaf on `Y` and
`φ : f^* E ⊗ A ⟶ L` a pairing of sheaves of modules on `X`. Its transpose
`A ⟶ (f^* E)ᵛ ⊗ L` and the projection formula give a morphism of sheaves on `Y`,

`R^q f_* A ⟶ Eᵛ ⊗ R^q f_* L`,

without any choice of a frame of `E`. This is the form of the duality morphisms of relative Serre
duality, where `E` is the direct image of a sheaf `Q`, and `φ` is evaluation of sections of `Q`
followed by a multiplication `Q ⊗ A ⟶ L`.

Let `Y` be affine, let `f` be quasi-compact and quasi-separated, and let `A` and `L` be
quasi-coherent. Let `τ` be a finite frame of `f^* E`, that is, a finite family of morphisms
`𝒪_X ⟶ f^* E` that exhibits `f^* E` as the coproduct of copies of `𝒪_X`. Then the morphism of `φ`
is an isomorphism exactly when pairing with the `τ i` under `φ` identifies `H^q(X, A)` with families
in `H^q(X, L)`. If `Y = Spec R`, `E ≅ f_* Q` and `φ` is the evaluation pairing of `Q ⊗ A ⟶ L`,
the elements of any `R`-basis of `Γ(X, Q)` can be used in place of the `τ i`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.higherDirectImageTranspose`: the morphism
  `R^q f_* A ⟶ Eᵛ ⊗ R^q f_* L` of a pairing.
* `AlgebraicGeometry.Scheme.Hom.higherDirectImageTranspose_naturality`: it is natural in `A`
  and `L`.
* `AlgebraicGeometry.Scheme.Hom.isIso_higherDirectImageTranspose_iff_bijective`: the criterion over
  an affine target, for any pairing and a finite frame of `f^* E`.

In the namespace `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf`:

* `isIso_higherDirectImageTranspose_evaluationPairing_iff`: the criterion over `Spec R`, for the
  pairing `AlgebraicGeometry.Scheme.Hom.evaluationPairing` of `E ⟶ f_* Q` and `Q ⊗ A ⟶ L`.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique* III₁, Publ. Math. IHÉS 11
  (1961), Remarque 2.1.16 (ii), for the cup-product pairing of direct images on a projective
  bundle, where `Q` and `A` are the twists `ω(-n)` and `𝒪(n)`. The morphism of this file is not
  compared with the transpose of the cup product.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

open FiniteLocallyFreeSheaf

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y) {A L : X.Modules}

/-- **The transpose of a pairing on higher direct images.** A pairing `φ : f^* E ⊗ A ⟶ L` gives
`R^q f_* A ⟶ Eᵛ ⊗ R^q f_* L`, the direct image of its transpose `A ⟶ (f^* E)ᵛ ⊗ L` followed by
`(f^* E)ᵛ ≅ f^* Eᵛ` and the projection formula. No frame of `E` is chosen. -/
def higherDirectImageTranspose (φ : ((pullback f).obj E).obj ⊗ A ⟶ L) (q : ℕ) :
    (f.higherDirectImage q).obj A ⟶ (dual E).obj ⊗ (f.higherDirectImage q).obj L :=
  letI := exactPairingDualObj ((pullback f).obj E)
  (f.higherDirectImage q).map ((tensorLeftAdjunction _ _).homEquiv _ _ φ ≫
      (pullbackDualIso f E).inv.hom ▷ L) ≫
    ((higherDirectImageTensorLeftIso f (dual E) q).app L).inv

/-- `higherDirectImageTranspose` in terms of the transpose on `X`. -/
theorem higherDirectImageTranspose_def (φ : ((pullback f).obj E).obj ⊗ A ⟶ L) (q : ℕ) :
    letI := exactPairingDualObj ((pullback f).obj E)
    f.higherDirectImageTranspose E φ q =
      (f.higherDirectImage q).map ((tensorLeftAdjunction _ _).homEquiv _ _ φ ≫
          (pullbackDualIso f E).inv.hom ▷ L) ≫
        ((higherDirectImageTensorLeftIso f (dual E) q).app L).inv :=
  (rfl)

/-- The transpose of a pairing is natural in both sheaves on `X`. -/
theorem higherDirectImageTranspose_naturality {A' L' : X.Modules}
    (φ : ((pullback f).obj E).obj ⊗ A ⟶ L) (g : A' ⟶ A) (h : L ⟶ L') (q : ℕ) :
    f.higherDirectImageTranspose E (_ ◁ g ≫ φ ≫ h) q =
      (f.higherDirectImage q).map g ≫ f.higherDirectImageTranspose E φ q ≫
        (dual E).obj ◁ (f.higherDirectImage q).map h := by
  let := exactPairingDualObj ((pullback f).obj E)
  let adj := tensorLeftAdjunction (dual ((pullback f).obj E)).obj ((pullback f).obj E).obj
  have h₁ : adj.homEquiv A' L' (_ ◁ g ≫ φ ≫ h) = g ≫ adj.homEquiv A L φ ≫ _ ◁ h :=
    calc adj.homEquiv A' L' (_ ◁ g ≫ φ ≫ h)
      _ = g ≫ adj.homEquiv A L' (φ ≫ h) := adj.homEquiv_naturality_left g (φ ≫ h)
      _ = g ≫ adj.homEquiv A L φ ≫ _ ◁ h := congrArg (g ≫ ·) (adj.homEquiv_naturality_right φ h)
  have h₂ : (f.higherDirectImage q).map (((pullback f).obj (dual E)).obj ◁ h) ≫
      ((higherDirectImageTensorLeftIso f (dual E) q).app L').inv =
        ((higherDirectImageTensorLeftIso f (dual E) q).app L).inv ≫
          (dual E).obj ◁ (f.higherDirectImage q).map h :=
    (higherDirectImageTensorLeftIso f (dual E) q).inv.naturality h
  rw [higherDirectImageTranspose, higherDirectImageTranspose, h₁]
  simp only [Category.assoc, ← h₂, ← Functor.map_comp_assoc, whisker_exchange]
  -- The two sides differ only in writing `(dual _).obj` as the internal hom that defines it.
  rfl

/-- The transpose on `R^q f_*` is an isomorphism if and only if `R^q f_*` inverts the transpose
`A ⟶ (f^* E)ᵛ ⊗ L` on `X`. -/
theorem isIso_higherDirectImageTranspose_iff (φ : ((pullback f).obj E).obj ⊗ A ⟶ L) (q : ℕ) :
    letI := exactPairingDualObj ((pullback f).obj E)
    IsIso (f.higherDirectImageTranspose E φ q) ↔ IsIso ((f.higherDirectImage q).map
      ((tensorLeftAdjunction (dual ((pullback f).obj E)).obj ((pullback f).obj E).obj).homEquiv
        A L φ)) := by
  have : IsIso (pullbackDualIso f E).inv.hom := inferInstance
  rw [higherDirectImageTranspose, isIso_comp_right_iff, Functor.map_comp, isIso_comp_right_iff]

/-- **The transpose of a pairing over an affine scheme.** Let `f : X ⟶ Y` be quasi-compact and
quasi-separated with `Y` affine, let `A` and `L` be quasi-coherent, let `E` be a finite locally free
sheaf on `Y`. Let `τ` be a finite family exhibiting `f^* E` as the coproduct of copies of `𝒪_X`.
Then the transpose `R^q f_* A ⟶ Eᵛ ⊗ R^q f_* L` of a pairing `φ : f^* E ⊗ A ⟶ L` is an isomorphism
exactly when `x ↦ (τ i · x)ᵢ` is a bijection from `H^q(X, A)` to the families `(yᵢ)ᵢ` of classes in
`H^q(X, L)`. Here `τ i · x` is the image of `x` under the map that `τ i`, followed by `φ`, induces
from `A` to `L`. -/
theorem isIso_higherDirectImageTranspose_iff_bijective [IsAffine Y] [QuasiCompact f]
    [QuasiSeparated f] [A.IsQuasicoherent] [L.IsQuasicoherent]
    (φ : ((pullback f).obj E).obj ⊗ A ⟶ L) {ι : Type*} [Finite ι]
    {τ : ι → (𝟙_ X.Modules ⟶ ((pullback f).obj E).obj)}
    (hτ : Limits.IsColimit (Limits.Cofan.mk _ τ)) (q : ℕ) :
    IsIso (f.higherDirectImageTranspose E φ q) ↔
      Function.Bijective fun (x : Cohomology A q) (i : ι) ↦
        (cohomologyFunctor X q).map ((λ_ A).inv ≫ τ i ▷ A ≫ φ) x := by
  let D := dual ((pullback f).obj E)
  let := exactPairingDualObj ((pullback f).obj E)
  have : ((tensorLeft D.obj).obj L).IsQuasicoherent :=
    inferInstanceAs (D.obj ⊗ L).IsQuasicoherent
  rw [isIso_higherDirectImageTranspose_iff, isIso_higherDirectImage_map_iff]
  exact TauCeti.ExactPairing.bijective_map_homEquiv_iff D.obj (cohomologyFunctor X q) hτ φ

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open Limits

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [QuasiCompact (X ↘ Spec (.of R))] [QuasiSeparated (X ↘ Spec (.of R))]

/-- **The transpose of a multiplication over `Spec R`.** Let `X` be quasi-compact and
quasi-separated over `Spec R`, let `A` and `L` be quasi-coherent, let `E` be a finite locally free
sheaf on `Spec R` with an isomorphism `t : E ⟶ f_* Q`, and let `s` be an `R`-basis of `Γ(X, Q)`.
Let `μ : Q ⊗ A ⟶ L` be a multiplication. Then the transpose `R^q f_* A ⟶ Eᵛ ⊗ R^q f_* L` of the
evaluation pairing `f^* E ⊗ A ⟶ L` of `t` and `μ` is an isomorphism exactly when `x ↦ (s i · x)ᵢ`
is a bijection from `H^q(X, A)` to the families `(yᵢ)ᵢ` of classes in `H^q(X, L)`. Here `s i · x`
is the image of `x` under the map that `s i`, followed by `μ`, induces from `A` to `L`. -/
theorem isIso_higherDirectImageTranspose_evaluationPairing_iff
    (E : FiniteLocallyFreeSheaf (Spec (.of R))) {Q A L : X.Modules} [A.IsQuasicoherent]
    [L.IsQuasicoherent]
    (t : E.obj ⟶ (Scheme.Modules.pushforward (X ↘ Spec (.of R))).obj Q) [IsIso t]
    (μ : Q ⊗ A ⟶ L) {ι : Type*} (s : Module.Basis ι R Γ(Q, ⊤)) (q : ℕ) :
    IsIso ((X ↘ Spec (.of R)).higherDirectImageTranspose E
        ((pullbackCompιIso (X ↘ Spec (.of R))).hom.app E ▷ A ≫
          (X ↘ Spec (.of R)).evaluationPairing t μ) q) ↔
      Function.Bijective fun (x : Cohomology A q) (i : ι) ↦
        Scheme.Modules.cohomologyMapBaseLinear R X
          ((λ_ A).inv ≫ Q.unitHomEquivTop.symm (s i) ▷ A ≫ μ) q x := by
  let p := X ↘ Spec (.of R)
  let adj := Scheme.Modules.pullbackPushforwardAdjunction p
  let u (i : ι) : 𝟙_ (Spec (.of R)).Modules ⟶ (Scheme.Modules.pushforward p).obj Q :=
    ((Scheme.Modules.pushforward p).obj Q).unitHomEquivTop.symm (s i)
  -- The direct image of `Q` is quasi-coherent, being isomorphic to `E`.
  let e : E.obj ≅ (Scheme.Modules.pushforward p).obj Q := asIso t
  have : ((Scheme.Modules.pushforward p).obj Q).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec (.of R)).ringCatSheaf).prop_of_iso e inferInstance
  have hu : IsColimit (Cofan.mk E.obj fun i ↦ u i ≫ inv t) :=
    (Q.isColimitCofanPushforwardOfBasis s).ofIsoColimit (Cofan.ext e.symm fun _ ↦ rfl)
  -- If `R = 0`, both sides hold, since all modules are zero. Otherwise the basis is finite.
  obtain hR | hR := subsingleton_or_nontrivial R
  · have (M : X.Modules) : Subsingleton (Cohomology M q) := Module.subsingleton R _
    have : IsEmpty (Spec (.of R)) := inferInstanceAs (IsEmpty (PrimeSpectrum R))
    have h (M : (Spec (.of R)).Modules) : IsZero M := Scheme.Modules.isZero_of_isEmpty M
    exact iff_of_true ((h _).isIso (h _) _) (Function.bijective_of_subsingleton' _)
  have := (Q.finite_projective_globalSections_of_isFiniteLocallyFree_pushforward <|
    (Scheme.Modules.isFiniteLocallyFree _).prop_of_iso e E.property).1
  have : Finite ι := Module.Finite.finite_basis s
  -- The pullback of the frame of `E`, as a frame of the finite locally free sheaf `p^* E`.
  have hu' : IsColimit (Cofan.mk ((pullback p).obj E).obj fun i ↦
      ((Scheme.Modules.pullbackObjUnitIso p).inv ≫ (Scheme.Modules.pullback p).map
        (u i ≫ inv t)) ≫ (pullbackCompιIso p).inv.app E) :=
    (p.isColimitCofanPullback hu).ofIsoColimit
      (Cofan.ext ((pullbackCompιIso p).symm.app E) fun _ ↦ rfl)
  refine (p.isIso_higherDirectImageTranspose_iff_bijective E _ hu' q).trans <|
    iff_of_eq (congrArg Function.Bijective (funext₂ fun x i ↦ ?_))
  -- The `i`-th section of `p^* E` is carried to `s i` by the adjunct of `t`.
  have hi : (Scheme.Modules.pullbackObjUnitIso p).inv ≫ (Scheme.Modules.pullback p).map
      (u i ≫ inv t) ≫ (adj.homEquiv _ _).symm t = Q.unitHomEquivTop.symm (s i) := by
    have ht : (Scheme.Modules.pullback p).map (u i ≫ inv t) ≫ (adj.homEquiv _ _).symm t =
        (adj.homEquiv _ _).symm (u i) := by
      rw [← adj.homEquiv_naturality_left_symm, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have hs : (adj.homEquiv _ _).symm (u i) =
        (Scheme.Modules.pullbackObjUnitIso p).hom ≫ Q.unitHomEquivTop.symm (s i) :=
      p.pullbackPushforwardAdjunction_homEquiv_symm_unitHomEquivTop_symm Q (s i)
    exact (Iso.inv_comp_eq _).mpr (ht.trans hs)
  rw [← hi, Scheme.Hom.evaluationPairing_def, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc]
  rw [Scheme.Modules.cohomologyMapBaseLinear_apply]
  refine congrArg (fun g ↦ (cohomologyFunctor X q).map ((λ_ A).inv ≫ g ▷ A ≫ μ) x) ?_
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, p, adj, ObjectProperty.ι_obj]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
