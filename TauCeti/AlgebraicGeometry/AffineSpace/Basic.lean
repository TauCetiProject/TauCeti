/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Algebra evaluation morphisms into affine space

For a commutative ring `R`, an `R`-algebra `A`, and a coordinate family `x : n → A`,
`AlgebraicGeometry.AffineSpace.homOfAlgebra R x` is the canonical `Spec (.of R)`-morphism
`Spec (.of A) ⟶ 𝔸(n; Spec (.of R))` corresponding to polynomial evaluation `MvPolynomial.aeval x`.

* `exists_eq_isoSpec_hom_comp_homOfAlgebra`: any morphism `Z ⟶ 𝔸(n; Spec (.of R))` from an affine
  scheme `Z` factors as `Z.isoSpec.hom ≫ homOfAlgebra R x` for an induced `R`-algebra structure on
  `Γ(Z, ⊤)`.
* `isClosedImmersion_homOfAlgebra_iff`: `homOfAlgebra R x` is a closed immersion if and only if
  `x` generates `A` as an `R`-algebra (`Algebra.adjoin R (Set.range x) = ⊤`).
* `isFinite_homOfAlgebra_iff`: `homOfAlgebra R y` is a finite morphism of schemes if and only if
  `MvPolynomial.aeval y` is module-finite.
* `surjective_homOfAlgebra`: `homOfAlgebra R y` is surjective when `y` is algebraically independent
  over `R` and makes `A` integral over `MvPolynomial n R`.

The affine space `𝔸(σ; Spec R)` is identified over `Spec R` with the spectrum of the
multivariate polynomial algebra on `σ`. The corresponding isomorphisms compute coordinate
sections as polynomial variables, also after evaluation along an algebra map.

## Main declarations

* `TauCeti.CommAlgCat.affineSpaceAsOverIsoAlgSpec`: this isomorphism over `Spec R`, with its
  underlying scheme maps given by the `_hom_left` and `_inv_left` lemmas.
* `AlgebraicGeometry.AffineSpace.specMvPolynomialIsoAffineSpaceULift`: the isomorphism over
  `Spec R` for a variable type lifted into the scheme universe.
* `AlgebraicGeometry.AffineSpace.specMvPolynomialIsoAffineSpaceULift_hom_left_appTop_coord`:
  the coordinate formula for the lifted spectrum comparison.
* `AlgebraicGeometry.AffineSpace.comp_toSpecMvPolyIntEquiv_symm`: precomposition of the morphism
  to the integral affine space given by a family of functions.
* `AlgebraicGeometry.AffineSpace.homOfVector_map`: change of the base of affine space on morphisms
  given by a family of functions.
* `AlgebraicGeometry.AffineSpace.homOfVector_appTop_over_appTop`,
  `AlgebraicGeometry.AffineSpace.map_appTop_over_appTop`: the pullbacks of functions from the base
  of affine space along `homOfVector f v` and along a change of base.
* `AlgebraicGeometry.AffineSpace.pullbackLift_comp_homOfVector`: the morphism `S ×_Z E ⟶ 𝔸(n; S)`
  induced by `E ⟶ 𝔸ⁿ_ℤ`, on points given by their two components.
* `AlgebraicGeometry.AffineSpace.isPullback_homOfVector`: a base change of the morphism
  `X ⟶ 𝔸ⁿ_ℤ` given by functions on `X` is also a base change of the corresponding morphism
  `X ⟶ 𝔸(n; S)`.
* `AlgebraicGeometry.AffineSpace.homOfVector_appLE_coord`: the coordinate equation for
  `homOfVector` on restrictions to arbitrary opens.
* `AlgebraicGeometry.AffineSpace.homOfVector_inj` and
  `AlgebraicGeometry.AffineSpace.specMap_comp_homOfVector`: a morphism `homOfVector f v` determines
  `f` and `v`, and `Spec.map ψ` acts on ring-valued points of affine space through `ψ` on the
  coordinates.
* `AlgebraicGeometry.AffineSpace.infinite_rationalPoints`: affine space in a nonempty family of
  coordinates over an infinite commutative ring `R` has infinitely many `R`-points over `Spec R`.
* `AlgebraicGeometry.AffineSpace.homOfAlgebra`: the evaluation morphism
  `Spec (.of A) ⟶ 𝔸(n; Spec (.of R))` attached to a coordinate tuple `x : n → A`.
* `AlgebraicGeometry.AffineSpace.isLocallyNoetherian`: affine space in finitely many coordinates
  over a locally Noetherian scheme is locally Noetherian.
* `AlgebraicGeometry.AffineSpace.locallyOfFiniteType_over`: affine space in finitely many
  coordinates over a scheme locally of finite type over `B` is locally of finite type over `B`.
* `AlgebraicGeometry.AffineSpace.isSeparated_of_isOver`: morphisms over `S` from an affine space
  over `S` are separated.
-/

public section

open CategoryTheory Limits MvPolynomial

namespace AlgebraicGeometry.AffineSpace

universe u

noncomputable section

/-- Affine space in finitely many coordinates over a locally Noetherian scheme is locally
Noetherian. -/
instance isLocallyNoetherian (n : Type u) [Finite n] (S : Scheme.{u}) [IsLocallyNoetherian S] :
    IsLocallyNoetherian 𝔸(n; S) :=
  LocallyOfFiniteType.isLocallyNoetherian (𝔸(n; S) ↘ S)

/-- Affine space in finitely many coordinates over a scheme locally of finite type over `B` is
locally of finite type over `B`. -/
instance locallyOfFiniteType_over (n : Type u) [Finite n] (S B : Scheme.{u}) [S.Over B]
    [LocallyOfFiniteType (S ↘ B)] : LocallyOfFiniteType (𝔸(n; S) ↘ B) := by
  rw [← comp_over (𝔸(n; S) ↘ S) B]
  infer_instance

/-- Morphisms over `S` from an affine space over `S` are separated, for instance the coordinate
projections. -/
instance isSeparated_of_isOver {ι : Type u} {S Y : Scheme.{u}} [Y.Over S] (f : 𝔸(ι; S) ⟶ Y)
    [f.IsOver S] : IsSeparated f :=
  have : IsSeparated (f ≫ Y ↘ S) := by
    rw [comp_over]
    infer_instance
  .of_comp f (Y ↘ S)

/-- The morphism to the integral affine space given by functions `v` on `Y`, composed with
`f : X ⟶ Y`, is the morphism given by the pullbacks of `v` along `f`. -/
@[reassoc]
lemma comp_toSpecMvPolyIntEquiv_symm {X Y : Scheme.{u}} {n : Type u} (f : X ⟶ Y)
    (v : n → Γ(Y, ⊤)) :
    f ≫ (toSpecMvPolyIntEquiv n).symm v = (toSpecMvPolyIntEquiv n).symm (f.appTop ∘ v) := by
  refine (toSpecMvPolyIntEquiv n).injective (funext fun i ↦ ?_)
  rw [toSpecMvPolyIntEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Function.comp_apply]

/-- The image under `Spec.map ψ` of the ring-valued point of the integral affine space with
coordinates `c` is the point with coordinates `ψ ∘ c`. -/
lemma specMap_comp_toSpecMvPolyIntEquiv_symm {n : Type u} {C C' : CommRingCat.{u}} (ψ : C ⟶ C')
    (c : n → C) :
    Spec.map ψ ≫ (toSpecMvPolyIntEquiv n).symm (fun i ↦ (Scheme.ΓSpecIso C).inv (c i)) =
      (toSpecMvPolyIntEquiv n).symm (fun i ↦ (Scheme.ΓSpecIso C').inv (ψ (c i))) := by
  rw [comp_toSpecMvPolyIntEquiv_symm]
  congr 1
  funext i
  exact congr($(Scheme.ΓSpecIso_inv_naturality ψ) (c i)).symm

/-- Changing the base of affine space along `g` composes the base morphism of `homOfVector f v`
with `g` and keeps the coordinates. -/
@[reassoc (attr := simp)]
lemma homOfVector_map {X S T : Scheme.{u}} {n : Type u} (f : X ⟶ S) (v : n → Γ(X, ⊤)) (g : S ⟶ T) :
    homOfVector f v ≫ map n g = homOfVector (f ≫ g) v := by
  refine hom_ext (by simp) fun i ↦ ?_
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_appTop_coord,
    homOfVector_appTop_coord]

/-- Functions from the base pull back along `homOfVector f v` to their pullbacks along `f`. -/
@[simp]
lemma homOfVector_appTop_over_appTop {X S : Scheme.{u}} {n : Type u} (f : X ⟶ S)
    (v : n → Γ(X, ⊤)) (a : Γ(S, ⊤)) :
    (homOfVector f v).appTop ((𝔸(n; S) ↘ S).appTop a) = f.appTop a := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, homOfVector_over]

/-- Functions from the base pull back along the change of base `map n g` to the functions given by
their pullbacks along `g`. -/
@[simp]
lemma map_appTop_over_appTop {S T : Scheme.{u}} {n : Type u} (g : S ⟶ T) (a : Γ(T, ⊤)) :
    (map n g).appTop ((𝔸(n; T) ↘ T).appTop a) = (𝔸(n; S) ↘ S).appTop (g.appTop a) := by
  simp only [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, map_over]

/-- Restricting the coordinates before pulling them back along `homOfVector` gives the
corresponding restricted entries of the coordinate family. -/
@[simp]
lemma homOfVector_appLE_coord {X S : Scheme.{u}} {ι : Type u}
    (f : X ⟶ S) (v : ι → Γ(X, ⊤)) (W : 𝔸(ι; S).Opens) (U : X.Opens)
    (e : U ≤ AffineSpace.homOfVector f v ⁻¹ᵁ W) (i : ι) :
    (AffineSpace.homOfVector f v).appLE W U e
      (𝔸(ι; S).presheaf.map (homOfLE le_top).op (AffineSpace.coord S i)) =
        X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (v i) := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply]
  exact congrArg (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op)
    (homOfVector_appTop_coord f v i)

/-- Two morphisms to affine space given by a base morphism and coordinates are equal exactly when
the base morphisms and the coordinates are equal. -/
@[simp]
lemma homOfVector_inj {X S : Scheme.{u}} {ι : Type u} {f g : X ⟶ S}
    {v w : ι → Γ(X, ⊤)} : homOfVector f v = homOfVector g w ↔ f = g ∧ v = w := by
  refine ⟨fun h ↦ ⟨by simpa using congr($h ≫ 𝔸(ι; S) ↘ S), funext fun i ↦ ?_⟩, ?_⟩
  · simpa using congr(($h).appTop (coord S i))
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The morphism `S ×_Z E ⟶ 𝔸(n; S)` induced by `e : E ⟶ 𝔸ⁿ_ℤ` sends the point with components
`a` and `b` to the point over `a` with the coordinates of `b ≫ e`. -/
@[reassoc]
lemma pullbackLift_comp_homOfVector {T S E Z : Scheme.{u}} {n : Type u} {p : S ⟶ Z} {q : E ⟶ Z}
    (a : T ⟶ S) (b : T ⟶ E) (h : a ≫ p = b ≫ q)
    (e : E ⟶ Spec (.of (MvPolynomial n (ULift.{u} ℤ)))) :
    pullback.lift a b h ≫
        homOfVector (pullback.fst p q) (toSpecMvPolyIntEquiv n (pullback.snd p q ≫ e)) =
      homOfVector a (toSpecMvPolyIntEquiv n (b ≫ e)) := by
  rw [comp_homOfVector, homOfVector_inj]
  refine ⟨pullback.lift_fst _ _ _, funext fun i ↦ ?_⟩
  rw [Function.comp_apply, ← toSpecMvPolyIntEquiv_comp, pullback.lift_snd_assoc]

/-- Let `Q` be the base change along `e : E ⟶ 𝔸ⁿ_ℤ` of the morphism `X ⟶ 𝔸ⁿ_ℤ` given by functions
`v` on `X`. For `f : X ⟶ S`, the morphism `Q ⟶ S × E` is the base change of the morphism
`X ⟶ 𝔸(n; S)` given by `f` and `v`, along the morphism `S × E ⟶ 𝔸(n; S)` induced by `e`. -/
theorem isPullback_homOfVector {X S E Q : Scheme.{u}} {n : Type u} {f : X ⟶ S} {v : n → Γ(X, ⊤)}
    {e : E ⟶ Spec (.of (MvPolynomial n (ULift.{u} ℤ)))} {q₁ : Q ⟶ X} {q₂ : Q ⟶ E}
    (h : IsPullback q₁ q₂ ((toSpecMvPolyIntEquiv n).symm v) e) :
    IsPullback q₁
      (pullback.lift (q₁ ≫ f) q₂ (terminal.hom_ext _ _) :
        Q ⟶ pullback (terminal.from S) (terminal.from E))
      (homOfVector f v)
      (homOfVector (pullback.fst _ _) (toSpecMvPolyIntEquiv n (pullback.snd _ _ ≫ e))) := by
  refine .mk' ?_ (fun T φ φ' h₁ h₂ ↦ h.hom_ext h₁ ?_) fun T a c hac ↦ ?_
  · rw [pullbackLift_comp_homOfVector, comp_homOfVector, homOfVector_inj]
    refine ⟨rfl, funext fun i ↦ ?_⟩
    rw [Function.comp_apply, ← h.w, toSpecMvPolyIntEquiv_comp, Equiv.apply_symm_apply]
  · simpa using h₂ =≫ pullback.snd _ _
  · have h₁ : a ≫ f = c ≫ pullback.fst _ _ := by simpa using hac =≫ 𝔸(n; S) ↘ S
    have h₂ : a ≫ (toSpecMvPolyIntEquiv n).symm v = (c ≫ pullback.snd _ _) ≫ e := by
      simpa [homOfVector_toSpecMvPoly] using hac =≫ toSpecMvPoly n S
    exact ⟨h.lift a _ h₂, h.lift_fst _ _ _, by apply pullback.hom_ext <;> simp [h₁]⟩

/-- Affine space in a nonempty family of coordinates over an infinite commutative ring `R` has
infinitely many `R`-points over `Spec R`. For an infinite field these are its rational points. -/
theorem infinite_rationalPoints (n : Type u) [Nonempty n] (R : Type u) [CommRing R] [Infinite R] :
    Infinite {p : Spec (.of R) ⟶ 𝔸(n; Spec (.of R)) //
      p ≫ 𝔸(n; Spec (.of R)) ↘ Spec (.of R) = 𝟙 _} :=
  let e : R ≃+* Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  .of_injective (fun a : R ↦ ⟨homOfVector (𝟙 _) fun _ ↦ e a, homOfVector_over _ _⟩) fun _ _ hab ↦
    e.injective (congrFun (homOfVector_inj.mp (congrArg Subtype.val hab)).2 (Classical.arbitrary n))

/-- The image under `Spec.map ψ` of the ring-valued point of affine space over `t` with
coordinates `c` is the point over `Spec.map ψ ≫ t` with coordinates `ψ ∘ c`. -/
lemma specMap_comp_homOfVector {S : Scheme.{u}} {ι : Type u} {C C' : CommRingCat.{u}}
    (ψ : C ⟶ C') (t : Spec C ⟶ S) (c : ι → C) :
    Spec.map ψ ≫ homOfVector t (fun i ↦ (Scheme.ΓSpecIso C).inv (c i)) =
      homOfVector (Spec.map ψ ≫ t) (fun i ↦ (Scheme.ΓSpecIso C').inv (ψ (c i))) := by
  rw [comp_homOfVector]
  congr 1
  funext i
  exact congr($(Scheme.ΓSpecIso_inv_naturality ψ) (c i)).symm

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {m n : Type u}

variable (R) in
/-- The `Spec R`-morphism `Spec (.of A) ⟶ 𝔸(n; Spec (.of R))` corresponding to the `R`-algebra
evaluation homomorphism `MvPolynomial.aeval x : MvPolynomial n R →ₐ[R] A`. -/
def homOfAlgebra (x : n → A) : Spec (.of A) ⟶ 𝔸(n; Spec (.of R)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := R) x).toRingHom) ≫
    (SpecIso n (.of R)).inv

/-- Explicit unfolding of `homOfAlgebra` in terms of `Spec.map` and `SpecIso`. -/
lemma homOfAlgebra_def (x : n → A) :
    homOfAlgebra R x =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := R) x).toRingHom) ≫
        (SpecIso n (.of R)).inv :=
  (rfl)

/-- Composing `homOfAlgebra R x` with `(SpecIso n (.of R)).hom` recovers `Spec.map (aeval x)`. -/
@[reassoc (attr := simp)]
lemma homOfAlgebra_specIso_hom (x : n → A) :
    homOfAlgebra R x ≫ (SpecIso n (.of R)).hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := R) x : MvPolynomial n R →+* A)) := by
  simp [homOfAlgebra_def]

/-- `homOfAlgebra R x` lies over `Spec (.of R)` via `Spec.map (algebraMap R A)`. -/
@[reassoc (attr := simp)]
lemma homOfAlgebra_over (x : n → A) :
    homOfAlgebra R x ≫ 𝔸(n; Spec (.of R)) ↘ Spec (.of R) =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
  rw [homOfAlgebra_def, Category.assoc, SpecIso_inv_over, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 2
  ext r
  simp

/-- Pulling back the `i`-th coordinate of `𝔸(n; Spec (.of R))` along `homOfAlgebra R x` gives the
global section corresponding to `x i`. -/
@[simp]
lemma homOfAlgebra_appTop_coord (x : n → A) (i : n) :
    (homOfAlgebra R x).appTop (coord (Spec (.of R)) i) =
      (Scheme.ΓSpecIso (.of A)).inv (x i) := by
  rw [homOfAlgebra_def, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, SpecIso_inv_appTop_coord,
    ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply,
    ConcreteCategory.hom_ofHom]
  simp

/-- `homOfAlgebra R` is injective in the coordinate tuple `x : n → A`. -/
@[simp]
lemma homOfAlgebra_inj {x y : n → A} :
    homOfAlgebra R x = homOfAlgebra R y ↔ x = y := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ rfl⟩
  simpa using congrArg (Scheme.ΓSpecIso (.of A)).hom
    (congrArg (fun f ↦ f.appTop (coord (Spec (.of R)) i)) h)

/-- Any morphism from an affine scheme `Z` to `𝔸(n; Spec (.of R))` factors as
`Z.isoSpec.hom ≫ homOfAlgebra R x` for an induced `R`-algebra structure on `Γ(Z, ⊤)` and
coordinate family `x : n → Γ(Z, ⊤)`. -/
lemma exists_eq_isoSpec_hom_comp_homOfAlgebra {Z : Scheme.{u}} [IsAffine Z]
    (ι : Z ⟶ 𝔸(n; Spec (.of R))) :
    ∃ (_ : Algebra R Γ(Z, ⊤)) (x : n → Γ(Z, ⊤)), ι = Z.isoSpec.hom ≫ homOfAlgebra R x := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (Z.isoSpec.inv ≫ ι ≫ (SpecIso n (.of R)).hom)
  let : Algebra R Γ(Z, ⊤) := (φ.hom.comp MvPolynomial.C).toAlgebra
  let x : n → Γ(Z, ⊤) := fun j ↦ φ.hom (MvPolynomial.X j)
  have haeval : (MvPolynomial.aeval (R := R) x).toRingHom = φ.hom := by
    refine MvPolynomial.ringHom_ext' ?_ fun j ↦ ?_
    · ext c
      simp [RingHom.algebraMap_toAlgebra]
    · simp [x]
  have hφ_eq : CommRingCat.ofHom (MvPolynomial.aeval (R := R) x).toRingHom = φ :=
    CommRingCat.hom_ext haeval
  refine ⟨this, x, ?_⟩
  rw [homOfAlgebra_def, hφ_eq, hφ]
  simp

/-- Evaluating at the standard indeterminates `MvPolynomial.X` yields `(SpecIso n (.of R)).inv`. -/
@[simp]
lemma homOfAlgebra_X :
    homOfAlgebra R (MvPolynomial.X : n → MvPolynomial n R) = (SpecIso n (.of R)).inv := by
  simp [homOfAlgebra_def, MvPolynomial.aeval_X_left]

/-- `homOfAlgebra R x` agrees with `homOfVector` applied to the global sections corresponding to
`x`. -/
lemma homOfAlgebra_eq_homOfVector (x : n → A) :
    homOfAlgebra R x =
      homOfVector (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        ((Scheme.ΓSpecIso (.of A)).inv ∘ x) := by
  refine hom_ext (by simp) fun i ↦ ?_
  simp

/-- Postcomposing `homOfAlgebra R x` with `reindex g (Spec (.of R))` reindexes the coordinates `x`
along `g`. -/
@[reassoc (attr := simp)]
lemma homOfAlgebra_reindex (x : n → A) (g : m → n) :
    homOfAlgebra R x ≫ reindex g (Spec (.of R)) = homOfAlgebra R (x ∘ g) := by
  refine hom_ext (by simp) fun _ ↦ ?_
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord,
    homOfAlgebra_appTop_coord, Function.comp_apply]

/-- Precomposing `homOfAlgebra R x` with `Spec.map` of an `R`-algebra morphism `f : A →ₐ[R] B`
applies `f` to the coordinates `x`. -/
@[reassoc (attr := simp)]
lemma specMap_homOfAlgebra {B : Type u} [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (x : n → A) :
    Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ homOfAlgebra R x =
      homOfAlgebra R (f ∘ x) := by
  simp only [homOfAlgebra_def, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    AlgHom.toRingHom_eq_coe, ← AlgHom.comp_toRingHom, MvPolynomial.comp_aeval, Function.comp_def]

/-- `homOfAlgebra R x : Spec (.of A) ⟶ 𝔸(n; Spec (.of R))` is a closed immersion if and only if
`x` generates `A` as an `R`-algebra. -/
@[simp]
theorem isClosedImmersion_homOfAlgebra_iff {x : n → A} :
    IsClosedImmersion (homOfAlgebra R x) ↔ Algebra.adjoin R (Set.range x) = ⊤ := by
  rw [homOfAlgebra_def, MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _
    (SpecIso n (.of R)).inv,
    IsClosedImmersion.hasAffineProperty.SpecMap_iff_of_affineAnd RingHom.surjective_respectsIso,
    CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← AlgHom.range_eq_top,
    ← Algebra.adjoin_range_eq_range_aeval]

/-- `homOfAlgebra R y : Spec (.of A) ⟶ 𝔸(n; Spec (.of R))` is a finite morphism of schemes if and
only if `MvPolynomial.aeval y` is module-finite. -/
@[simp]
theorem isFinite_homOfAlgebra_iff {y : n → A} :
    IsFinite (homOfAlgebra R y) ↔ (MvPolynomial.aeval (R := R) y).Finite := by
  rw [homOfAlgebra_def,
    MorphismProperty.cancel_right_of_respectsIso @IsFinite _ (SpecIso n (.of R)).inv,
    IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, ← AlgHom.Finite]

/-- If `y : n → A` is algebraically independent over `R` and makes `A` integral over
`MvPolynomial n R`, then `homOfAlgebra R y : Spec (.of A) ⟶ 𝔸(n; Spec (.of R))` is surjective. -/
theorem surjective_homOfAlgebra {y : n → A}
    (hind : AlgebraicIndependent R y)
    (hint : (MvPolynomial.aeval (R := R) y).toRingHom.IsIntegral) :
    Surjective (homOfAlgebra R y) := by
  have : Surjective (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := R) y).toRingHom)) := by
    rw [surjective_iff]
    -- `Spec_carrier` identifies the carrier of `Spec (.of _)` with `PrimeSpectrum _` (no carrier
    -- equivalence exists in `Mathlib.AlgebraicGeometry.Scheme`); `Spec.map_apply` and
    -- `CommRingCat.hom_ofHom` then identify the underlying map with `PrimeSpectrum.comap`.
    intro q
    obtain ⟨p, hp⟩ := hint.comap_surjective (algebraicIndependent_iff_injective_aeval.mp hind) q
    exact ⟨p, (Spec.map_apply (CommRingCat.ofHom (MvPolynomial.aeval (R := R) y).toRingHom) p).trans
      (by rwa [CommRingCat.hom_ofHom])⟩
  rw [homOfAlgebra_def]
  infer_instance

end

end AlgebraicGeometry.AffineSpace

namespace TauCeti.CommAlgCat

open _root_.AlgebraicGeometry _root_.TauCeti.AlgebraicGeometry Opposite

universe u

variable (R : Type u) [CommRing R] (σ : Type u)

/-- Affine space `𝔸(σ; Spec R)` over `Spec R` is the relative spectrum of the polynomial algebra
`R[Xᵢ | i ∈ σ]`, by Mathlib's `AffineSpace.SpecIso`. -/
noncomputable def affineSpaceAsOverIsoAlgSpec :
    (𝔸(σ; Spec (CommRingCat.of R))).asOver (Spec (CommRingCat.of R)) ≅
      (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R (MvPolynomial σ R))) :=
  Over.isoMk (AffineSpace.SpecIso σ (CommRingCat.of R)) (by
    -- Move `SpecIso.inv` across the equation for its structure morphism.
    have h := AffineSpace.SpecIso_inv_over (n := σ) (CommRingCat.of R)
    rw [Iso.inv_comp_eq] at h
    exact h.symm)

/-- The underlying scheme isomorphism of `affineSpaceAsOverIsoAlgSpec` is `AffineSpace.SpecIso`. -/
@[simp]
theorem affineSpaceAsOverIsoAlgSpec_hom_left :
    (affineSpaceAsOverIsoAlgSpec R σ).hom.left = (AffineSpace.SpecIso σ (CommRingCat.of R)).hom :=
  (rfl)

/-- The underlying scheme morphism of the inverse of `affineSpaceAsOverIsoAlgSpec` is the inverse
of `AffineSpace.SpecIso`. -/
@[simp]
theorem affineSpaceAsOverIsoAlgSpec_inv_left :
    (affineSpaceAsOverIsoAlgSpec R σ).inv.left = (AffineSpace.SpecIso σ (CommRingCat.of R)).inv :=
  (rfl)

end TauCeti.CommAlgCat

namespace AlgebraicGeometry.AffineSpace

open TauCeti.CommAlgCat TauCeti.AlgebraicGeometry

variable (R : Type u) [CommRing R] (ι : Type)

/-- The isomorphism over `Spec R` from `Spec (MvPolynomial ι R)` to the relative affine space
`𝔸(ULift.{u} ι; Spec R)` for an index type `ι : Type` lifted into universe `u`. -/
noncomputable def specMvPolynomialIsoAffineSpaceULift :
    Over.mk (Spec.algebraMap R (MvPolynomial ι R)) ≅
      𝔸(ULift.{u} ι; Spec (.of R)).asOver (Spec (.of R)) :=
  overSpecIsoOfAlgEquiv (MvPolynomial.renameEquiv R Equiv.ulift.symm) ≪≫
    (algSpecObjIsoOverMk (R := CommRingCat.of R)
      (.of R (MvPolynomial (ULift.{u} ι) R))).symm ≪≫
    (affineSpaceAsOverIsoAlgSpec R (ULift.{u} ι)).symm

/-- The spectrum comparison reindexes variables and then uses the affine-space coordinates. -/
theorem specMvPolynomialIsoAffineSpaceULift_hom_left :
    (specMvPolynomialIsoAffineSpaceULift R ι).hom.left =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.renameEquiv R (Equiv.ulift : ULift.{u} ι ≃ ι)).toRingHom) ≫
        (AffineSpace.SpecIso (ULift.{u} ι) (.of R)).inv := by
  simp only [specMvPolynomialIsoAffineSpaceULift, Iso.trans_hom, Iso.symm_hom, Over.comp_left,
    overSpecIsoOfAlgEquiv_hom_left, algSpecObjIsoOverMk_inv_left,
    affineSpaceAsOverIsoAlgSpec_inv_left, Over.mk_left]
  -- The middle comparison has identity underlying morphism.
  exact congrArg (_ ≫ ·) (Category.id_comp _)

/-- The inverse comparison applies the affine-space spectrum map and forgets the lift on indices. -/
theorem specMvPolynomialIsoAffineSpaceULift_inv_left :
    (specMvPolynomialIsoAffineSpaceULift R ι).inv.left =
      (AffineSpace.SpecIso (ULift.{u} ι) (.of R)).hom ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.renameEquiv R (Equiv.ulift.symm : ι ≃ ULift.{u} ι)).toRingHom) := by
  simp only [specMvPolynomialIsoAffineSpaceULift, Iso.trans_inv, Iso.symm_inv, Over.comp_left,
    affineSpaceAsOverIsoAlgSpec_hom_left, algSpecObjIsoOverMk_hom_left,
    overSpecIsoOfAlgEquiv_inv_left, Over.mk_left, Category.assoc]
  exact congrArg ((AffineSpace.SpecIso (ULift.{u} ι) (.of R)).hom ≫ ·) (Category.id_comp _)

/-- A lifted coordinate pulls back to its corresponding polynomial variable. -/
@[simp↓]
theorem specMvPolynomialIsoAffineSpaceULift_hom_left_appTop_coord (i : ι) :
    (specMvPolynomialIsoAffineSpaceULift R ι).hom.left.appTop
      (AffineSpace.coord (Spec (.of R)) (ULift.up i)) =
        (Scheme.ΓSpecIso (.of (MvPolynomial ι R))).inv (MvPolynomial.X i) := by
  rw [specMvPolynomialIsoAffineSpaceULift_hom_left, ← AffineSpace.homOfAlgebra_X]
  -- Reduce the two slice objects to schemes so the section-map composition law matches.
  change (Spec.map (CommRingCat.ofHom
    (MvPolynomial.renameEquiv R (Equiv.ulift : ULift.{u} ι ≃ ι)).toRingHom) ≫
      AffineSpace.homOfAlgebra R MvPolynomial.X).appTop _ = _
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfAlgebra_appTop_coord,
    Spec.map_appTop_ΓSpecIso_inv]
  simp [MvPolynomial.renameEquiv_apply]

end AlgebraicGeometry.AffineSpace
