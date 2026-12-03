/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.CategoryTheory.Sites.Descent.DescentData

/-!
# Line bundles glued from unit cocycles

Let `f i : X i ⟶ S` be a family of morphisms of schemes. A *unit cocycle* on `f`
(`TauCeti.AlgebraicGeometry.UnitCocycle f`) assigns to every scheme `Y` with two maps
`f₁ : Y ⟶ X i₁`, `f₂ : Y ⟶ X i₂` agreeing over `S` a regular function `c(f₁, f₂)` on `Y`,
compatibly with pullback along `Y' ⟶ Y`, with `c(g, g) = 1` and
`c(f₁, f₂) c(f₂, f₃) = c(f₁, f₃)`. It is a Čech `1`-cocycle of `𝔾_m` read on all test schemes;
the cocycle identities force its values to be units.

Multiplying the gluing isomorphisms of a descent datum of quasi-coherent modules along `f` by the
values of a unit cocycle gives a new descent datum, its *twist*
(`TauCeti.AlgebraicGeometry.UnitCocycle.twist`). Twisting commutes with pulling back descent data
along a morphism of families (`UnitCocycle.pullFunctorObjTwistIso`). Conversely, two descent data
with the same objects up to isomorphism differ by a unique unit cocycle as soon as their objects
are invertible, because the automorphisms of a line bundle are the global units
(`UnitCocycle.ofIso`, `UnitCocycle.isoTwistOfIso`).

When `f` is an fpqc covering family, quasi-coherent modules satisfy effective descent along `f`
(`TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor_isStack_fpqcTopology`), so the twist of the
trivial descent datum by a unit cocycle is the descent datum of an invertible sheaf on `S`
(`UnitCocycle.exists_isInvertible_iso_twist`): every unit cocycle glues to a line bundle. For an
open cover `U` of `S`, a unit cocycle is the same as a family of functions `g a b` on the pairwise
intersections `U a ⊓ U b` with `g a a = 1` and the cocycle identity on triple intersections
(`UnitCocycle.ofOpens`, `UnitCocycle.valInf`, `UnitCocycle.eq_ofOpens`). These are the transition
functions of the glued line bundle.

This is the form in which line bundles are descended along cofiltered limits of schemes: the
transition functions of a line bundle on the limit are functions on finitely many quasi-compact
opens, which come from a finite stage, and they glue there.

## Main declarations

* `TauCeti.AlgebraicGeometry.UnitCocycle`: unit cocycles on a family of morphisms of schemes.
* `TauCeti.AlgebraicGeometry.UnitCocycle.twist`: the twist of a quasi-coherent descent datum.
* `TauCeti.AlgebraicGeometry.UnitCocycle.pull` and `UnitCocycle.pullFunctorObjTwistIso`: pulling
  back unit cocycles, compatibly with twisting.
* `TauCeti.AlgebraicGeometry.UnitCocycle.ofIso` and `UnitCocycle.isoTwistOfIso`: the unit cocycle
  by which two descent data with invertible objects differ.
* `TauCeti.AlgebraicGeometry.UnitCocycle.exists_isInvertible_iso_twist`: unit cocycles on fpqc
  covering families glue to line bundles.
* `TauCeti.AlgebraicGeometry.UnitCocycle.ofOpens`: the unit cocycle on an open cover given by
  transition functions.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Exercise III.4.5.
* The Stacks Project, Proposition 35.5.2 (023T), descent of quasi-coherent modules along fpqc
  coverings.

Descent data are Mathlib's `CategoryTheory.Pseudofunctor.DescentData`, with its pullback functor
`CategoryTheory.Pseudofunctor.DescentData.pullFunctor` and the comparison
`CategoryTheory.Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry Pseudofunctor MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry

open Descent Scheme.Modules LocallyDiscreteOpToCat

noncomputable section

variable {ι : Type*} {S : Scheme.{u}} {X : ι → Scheme.{u}} {f : ∀ i, X i ⟶ S}

/-- A *unit cocycle* on a family of morphisms `f i : X i ⟶ S`: a regular function `val f₁ f₂` on
every scheme `Y` with two maps `f₁ : Y ⟶ X i₁` and `f₂ : Y ⟶ X i₂` that agree over `S`, compatible
with pullback, equal to `1` on the diagonal and multiplicative. It is a Čech `1`-cocycle with values
in `𝔾_m` on the covering family `f`, evaluated on all test schemes. -/
structure UnitCocycle (f : ∀ i, X i ⟶ S) where
  /-- The value on a scheme with two compatible maps to members of the family. -/
  val ⦃Y : Scheme.{u}⦄ ⦃i₁ i₂ : ι⦄ (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (h : f₁ ≫ f i₁ = f₂ ≫ f i₂) : Γ(Y, ⊤)
  appTop_val ⦃Y' Y : Scheme.{u}⦄ (g : Y' ⟶ Y) ⦃i₁ i₂ : ι⦄ (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (h : f₁ ≫ f i₁ = f₂ ≫ f i₂) :
    g.appTop (val f₁ f₂ h) = val (g ≫ f₁) (g ≫ f₂) (by simp [h])
  val_self ⦃Y : Scheme.{u}⦄ ⦃i : ι⦄ (g : Y ⟶ X i) : val g g rfl = 1
  val_mul ⦃Y : Scheme.{u}⦄ ⦃i₁ i₂ i₃ : ι⦄ (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (f₃ : Y ⟶ X i₃)
    (h₁₂ : f₁ ≫ f i₁ = f₂ ≫ f i₂) (h₂₃ : f₂ ≫ f i₂ = f₃ ≫ f i₃) :
    val f₁ f₂ h₁₂ * val f₂ f₃ h₂₃ = val f₁ f₃ (h₁₂.trans h₂₃)

namespace UnitCocycle

@[ext]
lemma ext {c c' : UnitCocycle f}
    (h : ∀ ⦃Y : Scheme.{u}⦄ ⦃i₁ i₂ : ι⦄ (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
      (h : f₁ ≫ f i₁ = f₂ ≫ f i₂), c.val f₁ f₂ h = c'.val f₁ f₂ h) : c = c' := by
  cases c; cases c'; congr; funext Y i₁ i₂ f₁ f₂ h'; exact h f₁ f₂ h'

/-- The value of a unit cocycle depends only on the two maps, not on how they are written. -/
lemma val_congr (c : UnitCocycle f) {Y : Scheme.{u}} {i₁ i₂ : ι} {f₁ f₁' : Y ⟶ X i₁}
    {f₂ f₂' : Y ⟶ X i₂} (h : f₁ ≫ f i₁ = f₂ ≫ f i₂) (e₁ : f₁ = f₁') (e₂ : f₂ = f₂') :
    c.val f₁ f₂ h = c.val f₁' f₂' (e₁ ▸ e₂ ▸ h) := by
  subst e₁ e₂; rfl

end UnitCocycle

/-! ### Multiplication by functions on quasi-coherent modules -/

/-- Multiplication by a global function on a quasi-coherent module, as a morphism in the
categories of the pseudofunctor `qcohPseudofunctor`. -/
abbrev qcohSmul {Y : Scheme.{u}} (M : qcohPseudofunctor.obj (.mk (op Y))) (r : Γ(Y, ⊤)) :
    M ⟶ M :=
  ObjectProperty.homMk (globalSectionsSmul (M : QuasicoherentSheaf Y).obj r)

@[reassoc]
lemma qcohSmul_naturality {Y : Scheme.{u}} {M N : qcohPseudofunctor.obj (.mk (op Y))}
    (φ : M ⟶ N) (r : Γ(Y, ⊤)) : qcohSmul M r ≫ φ = φ ≫ qcohSmul N r :=
  ObjectProperty.hom_ext _ (globalSectionsSmul_naturality φ.hom r)

@[simp]
lemma qcohSmul_one {Y : Scheme.{u}} (M : qcohPseudofunctor.obj (.mk (op Y))) :
    qcohSmul M 1 = 𝟙 M :=
  ObjectProperty.hom_ext _ (globalSectionsSmul_one _)

lemma qcohSmul_mul {Y : Scheme.{u}} (M : qcohPseudofunctor.obj (.mk (op Y))) (r s : Γ(Y, ⊤)) :
    qcohSmul M (r * s) = qcohSmul M r ≫ qcohSmul M s :=
  ObjectProperty.hom_ext _ ((congrArg _ (mul_comm r s)).trans (globalSectionsSmul_mul _ s r))

/-- On an invertible module, distinct global functions act by distinct multiplications. -/
lemma qcohSmul_injective {Y : Scheme.{u}} (M : qcohPseudofunctor.obj (.mk (op Y)))
    [SheafOfModules.isInvertible Y (M : QuasicoherentSheaf Y).obj] :
    Function.Injective (qcohSmul M) := fun _ _ h ↦
  globalSectionsSmul_injective _ (congrArg InducedCategory.Hom.hom h :)

/-- Restricting multiplication by `r` on a pullback along `g` is multiplication by `g^♯ r`. -/
lemma pullHom_qcohSmul {X₁ Y Y' : Scheme.{u}} {M : qcohPseudofunctor.obj (.mk (op X₁))}
    {f₁ : Y ⟶ X₁} (r : Γ(Y, ⊤)) (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (hgf₁ : g ≫ f₁ = gf₁) :
    pullHom (qcohSmul ((qcohPseudofunctor.map f₁.op.toLoc).toFunctor.obj M) r) g gf₁ gf₁ hgf₁
      hgf₁ = qcohSmul _ (g.appTop r) := by
  apply ObjectProperty.hom_ext
  rw [qcohPseudofunctor_pullHom_hom]
  exact pullHom_globalSectionsSmul f₁ r g gf₁ hgf₁

/-- Restricting `φ` composed with multiplication by `r` gives the restriction of `φ` composed with
multiplication by the pullback of `r`. -/
lemma pullHom_qcohSmul_comp {X₁ X₂ Y Y' : Scheme.{u}}
    {M₁ : qcohPseudofunctor.obj (.mk (op X₁))} {M₂ : qcohPseudofunctor.obj (.mk (op X₂))}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} (r : Γ(Y, ⊤))
    (φ : (qcohPseudofunctor.map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      (qcohPseudofunctor.map f₂.op.toLoc).toFunctor.obj M₂)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    pullHom (qcohSmul _ r ≫ φ) g gf₁ gf₂ hgf₁ hgf₂ =
      qcohSmul _ (g.appTop r) ≫ pullHom φ g gf₁ gf₂ hgf₁ hgf₂ := by
  apply ObjectProperty.hom_ext
  rw [qcohPseudofunctor_pullHom_hom]
  exact pullHom_globalSectionsSmul_comp r φ.hom g gf₁ gf₂ hgf₁ hgf₂

/-- Multiplication by a function commutes with the gluing isomorphisms of a descent datum. -/
lemma qcohSmul_eq_hom_comp (D : qcohPseudofunctor.DescentData f) {Y : Scheme.{u}} (q : Y ⟶ S)
    {i₁ i₂ : ι} (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q)
    (r : Γ(Y, ⊤)) :
    qcohSmul _ r = D.hom q f₁ f₂ hf₁ hf₂ ≫ qcohSmul _ r ≫ D.hom q f₂ f₁ hf₂ hf₁ := by
  rw [← qcohSmul_naturality_assoc, D.hom_comp, D.hom_self q f₁ hf₁, Category.comp_id]

namespace UnitCocycle

/-! ### Twisting descent data -/

-- Reducible, so that the objects of a twisted descent datum are syntactically those of `D` when
-- reassociating composites in the proofs below.
/-- The twist of a descent datum of quasi-coherent modules along `f` by a unit cocycle `c`: the
same objects, with the gluing morphisms over `Y` multiplied by `c.val f₁ f₂`. -/
@[reducible, expose] def twist (c : UnitCocycle f) (D : qcohPseudofunctor.DescentData f) :
    qcohPseudofunctor.DescentData f where
  obj := D.obj
  hom Y q i₁ i₂ f₁ f₂ hf₁ hf₂ :=
    qcohSmul _ (c.val f₁ f₂ (hf₁.trans hf₂.symm)) ≫ D.hom q f₁ f₂ hf₁ hf₂
  pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
    rw [pullHom_qcohSmul_comp, D.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂,
      c.appTop_val]
    subst hgf₁ hgf₂
    rfl
  hom_self Y q i g hg := by
    rw [D.hom_self q g hg, Category.comp_id, c.val_self, qcohSmul_one]
  hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := by
    rw [Category.assoc, ← Category.assoc (D.hom q f₁ f₂ hf₁ hf₂), ← qcohSmul_naturality,
      Category.assoc, D.hom_comp, ← Category.assoc, ← qcohSmul_mul, c.val_mul f₁ f₂ f₃]

@[simp]
lemma twist_obj (c : UnitCocycle f) (D : qcohPseudofunctor.DescentData f) (i : ι) :
    (c.twist D).obj i = D.obj i := rfl

lemma twist_hom (c : UnitCocycle f) (D : qcohPseudofunctor.DescentData f) {Y : Scheme.{u}}
    (q : Y ⟶ S) {i₁ i₂ : ι} (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (hf₁ : f₁ ≫ f i₁ = q)
    (hf₂ : f₂ ≫ f i₂ = q) :
    (c.twist D).hom q f₁ f₂ hf₁ hf₂ =
      qcohSmul _ (c.val f₁ f₂ (hf₁.trans hf₂.symm)) ≫ D.hom q f₁ f₂ hf₁ hf₂ := rfl

/-- Twisting by a unit cocycle carries isomorphic descent data to isomorphic descent data. -/
def twistIso (c : UnitCocycle f) {D D' : qcohPseudofunctor.DescentData f} (e : D ≅ D') :
    c.twist D ≅ c.twist D' :=
  DescentData.isoMk (fun i ↦ DescentData.isoApp e i) fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ ↦ by
    have h := DescentData.isoApp_hom_comm e q f₁ f₂ hf₁ hf₂
    simp only [Category.assoc] at h ⊢
    rw [← h, ← Category.assoc, ← Category.assoc, qcohSmul_naturality]

/-! ### Pulling back unit cocycles -/

section Pull

variable {S' : Scheme.{u}} {p : S' ⟶ S} {ι' : Type*} {X' : ι' → Scheme.{u}}
  {f' : ∀ j, X' j ⟶ S'} {α : ι' → ι} {p' : ∀ j, X' j ⟶ X (α j)}
  (w : ∀ j, p' j ≫ f (α j) = f' j ≫ p)

/-- The pullback of a unit cocycle on `f` along a morphism of families `p' j : X' j ⟶ X (α j)`
over `p : S' ⟶ S`: its value on `f₁`, `f₂` is the value of `c` on `f₁ ≫ p' j₁`, `f₂ ≫ p' j₂`. -/
@[expose] def pull (c : UnitCocycle f) : UnitCocycle f' where
  val Y j₁ j₂ f₁ f₂ h := c.val (f₁ ≫ p' j₁) (f₂ ≫ p' j₂)
    (by simp only [Category.assoc, w, reassoc_of% h])
  appTop_val Y' Y g j₁ j₂ f₁ f₂ h := by
    rw [c.appTop_val]
    exact c.val_congr _ (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
  val_self Y j g := c.val_self _
  val_mul Y j₁ j₂ j₃ f₁ f₂ f₃ h₁₂ h₂₃ := c.val_mul _ _ _ _ _

lemma pull_val (c : UnitCocycle f) {Y : Scheme.{u}} {j₁ j₂ : ι'} (f₁ : Y ⟶ X' j₁)
    (f₂ : Y ⟶ X' j₂) (h : f₁ ≫ f' j₁ = f₂ ≫ f' j₂) :
    (c.pull w).val f₁ f₂ h = c.val (f₁ ≫ p' j₁) (f₂ ≫ p' j₂)
      (by simp only [Category.assoc, w, reassoc_of% h]) := rfl

/-- Pulling back a twisted descent datum is twisting the pulled back descent datum by the pulled
back unit cocycle. -/
def pullFunctorObjTwistIso (c : UnitCocycle f) (D : qcohPseudofunctor.DescentData f) :
    (DescentData.pullFunctor qcohPseudofunctor w).obj (c.twist D) ≅
      (c.pull w).twist ((DescentData.pullFunctor qcohPseudofunctor w).obj D) :=
  DescentData.isoMk (fun _ ↦ Iso.refl _) fun Y q j₁ j₂ f₁ f₂ hf₁ hf₂ ↦ by
    subst hf₁
    have e : DescentData.pullFunctorObjHom w (c.twist D) (f₁ ≫ f' j₁) f₁ f₂ rfl hf₂ =
        qcohSmul _ ((c.pull w).val f₁ f₂ hf₂.symm) ≫
          DescentData.pullFunctorObjHom w D (f₁ ≫ f' j₁) f₁ f₂ rfl hf₂ := by
      rw [DescentData.pullFunctorObjHom_eq w (c.twist D) _ f₁ f₂ ((f₁ ≫ f' j₁) ≫ p)
          (f₁ ≫ p' j₁) (f₂ ≫ p' j₂),
        DescentData.pullFunctorObjHom_eq w D _ f₁ f₂ ((f₁ ≫ f' j₁) ≫ p) (f₁ ≫ p' j₁)
          (f₂ ≫ p' j₂), twist_hom, qcohSmul_naturality_assoc]
      simp only [Category.assoc]
      rfl
    -- The identity components are identities of the objects of the pulled back descent datum,
    -- which `rw` does not identify with those of the target category of the pullback functor.
    erw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    exact e.symm

end Pull

/-! ### The difference of two descent data with invertible objects -/

section ofIso

variable (E E' : qcohPseudofunctor.DescentData f) (τ : ∀ i, E.obj i ≅ E'.obj i)
  (hE' : ∀ i, SheafOfModules.isInvertible (X i) (E'.obj i : QuasicoherentSheaf (X i)).obj)

/-- The automorphism of `f₁^* (E'.obj i₁)` comparing the gluing morphisms of `E` and `E'` through
the isomorphisms `τ`. -/
private def ofIsoEnd ⦃Y : Scheme.{u}⦄ ⦃i₁ i₂ : ι⦄ (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (h : f₁ ≫ f i₁ = f₂ ≫ f i₂) :
    (qcohPseudofunctor.map f₁.op.toLoc).toFunctor.obj (E'.obj i₁) ⟶
      (qcohPseudofunctor.map f₁.op.toLoc).toFunctor.obj (E'.obj i₁) :=
  (qcohPseudofunctor.map f₁.op.toLoc).toFunctor.map (τ i₁).inv ≫ E.hom _ f₁ f₂ rfl h.symm ≫
    (qcohPseudofunctor.map f₂.op.toLoc).toFunctor.map (τ i₂).hom ≫ E'.hom _ f₂ f₁ h.symm rfl

/-- The function by which `ofIsoEnd` multiplies. -/
private def ofIsoVal ⦃Y : Scheme.{u}⦄ ⦃i₁ i₂ : ι⦄ (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (h : f₁ ≫ f i₁ = f₂ ≫ f i₂) : Γ(Y, ⊤) :=
  (@globalSectionsActionRingEquiv Y
    ((Scheme.Modules.pullback f₁).obj (E'.obj i₁ : QuasicoherentSheaf (X i₁)).obj)
    (@SheafOfModules.isInvertible_pullback _ _ f₁ _ (hE' i₁))).symm
    (End.of (ofIsoEnd E E' τ f₁ f₂ h).hom)

private lemma qcohSmul_ofIsoVal ⦃Y : Scheme.{u}⦄ ⦃i₁ i₂ : ι⦄ (f₁ : Y ⟶ X i₁)
    (f₂ : Y ⟶ X i₂) (h : f₁ ≫ f i₁ = f₂ ≫ f i₂) :
    qcohSmul _ (ofIsoVal E E' τ hE' f₁ f₂ h) = ofIsoEnd E E' τ f₁ f₂ h :=
  ObjectProperty.hom_ext _ (@globalSectionsSmul_globalSectionsActionRingEquiv_symm _ _
    (@SheafOfModules.isInvertible_pullback _ _ f₁ _ (hE' i₁)) _)

private lemma ofIsoVal_eq_iff ⦃Y : Scheme.{u}⦄ ⦃i₁ i₂ : ι⦄ (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (h : f₁ ≫ f i₁ = f₂ ≫ f i₂) (r : Γ(Y, ⊤)) :
    ofIsoVal E E' τ hE' f₁ f₂ h = r ↔ ofIsoEnd E E' τ f₁ f₂ h = qcohSmul _ r := by
  rw [← qcohSmul_ofIsoVal]
  exact (@qcohSmul_injective _ ((qcohPseudofunctor.map f₁.op.toLoc).toFunctor.obj (E'.obj i₁))
    (@SheafOfModules.isInvertible_pullback _ _ f₁ _ (hE' i₁))).eq_iff.symm

/-- The unit cocycle by which a descent datum `E` differs from a descent datum `E'` with
invertible objects, through isomorphisms `τ i : E.obj i ≅ E'.obj i`: its value on `f₁`, `f₂` is
the function by which the composite `f₁^* τ⁻¹ ≫ E.hom ≫ f₂^* τ ≫ E'.hom⁻¹`, an automorphism of
the line bundle `f₁^* (E'.obj i₁)`, multiplies. -/
def ofIso : UnitCocycle f where
  val := ofIsoVal E E' τ hE'
  appTop_val Y' Y g i₁ i₂ f₁ f₂ h := by
    refine ((ofIsoVal_eq_iff E E' τ hE' _ _ _ _).mpr ?_).symm
    rw [← pullHom_qcohSmul (M := E'.obj i₁) (f₁ := f₁) _ g (g ≫ f₁) rfl, qcohSmul_ofIsoVal,
      ofIsoEnd, ofIsoEnd, Pseudofunctor.pullHom_comp (f₂ := f₁) _ _ g _ (g ≫ f₁) _ rfl rfl,
      Pseudofunctor.pullHom_comp (f₂ := f₂) _ _ g _ (g ≫ f₂) _ rfl rfl,
      Pseudofunctor.pullHom_comp (f₂ := f₂) _ _ g _ (g ≫ f₂) _ rfl rfl,
      Pseudofunctor.pullHom_map, Pseudofunctor.pullHom_map,
      E.pullHom_hom g (f₁ ≫ f i₁) ((g ≫ f₁) ≫ f i₁) (Category.assoc _ _ _).symm f₁ f₂ rfl
        h.symm _ _ rfl rfl,
      E'.pullHom_hom g (f₁ ≫ f i₁) ((g ≫ f₁) ≫ f i₁) (Category.assoc _ _ _).symm f₂ f₁ h.symm
        rfl _ _ rfl rfl]
  val_self Y i g := by
    rw [ofIsoVal_eq_iff, qcohSmul_one, ofIsoEnd, E.hom_self _ _ rfl, E'.hom_self _ _ rfl,
      Category.id_comp, Category.comp_id, Iso.inv_hom_id_map]
  val_mul Y i₁ i₂ i₃ f₁ f₂ f₃ h₁₂ h₂₃ := by
    rw [eq_comm, ofIsoVal_eq_iff, qcohSmul_mul, qcohSmul_ofIsoVal,
      qcohSmul_eq_hom_comp E' (f₁ ≫ f i₁) f₁ f₂ rfl h₁₂.symm, qcohSmul_ofIsoVal]
    simp only [ofIsoEnd, Category.assoc]
    rw [DescentData.hom_comp_hom_assoc, E'.hom_self _ f₂ h₁₂.symm, Category.id_comp,
      Iso.hom_inv_id_map_assoc, DescentData.hom_comp_hom_assoc, DescentData.hom_comp_hom,
      E'.hom_congr (f₂ ≫ f i₂) (f₁ ≫ f i₁) f₃ f₁ _ _ h₁₂.symm]

/-- The defining property of `ofIso`: multiplication by its value on `f₁`, `f₂` is the composite
of `f₁^* τ⁻¹`, the gluing morphism of `E`, `f₂^* τ` and the inverse gluing morphism of `E'`. -/
lemma qcohSmul_ofIso_val ⦃Y : Scheme.{u}⦄ ⦃i₁ i₂ : ι⦄ (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (h : f₁ ≫ f i₁ = f₂ ≫ f i₂) :
    qcohSmul _ ((ofIso E E' τ hE').val f₁ f₂ h) =
      (qcohPseudofunctor.map f₁.op.toLoc).toFunctor.map (τ i₁).inv ≫ E.hom _ f₁ f₂ rfl h.symm ≫
        (qcohPseudofunctor.map f₂.op.toLoc).toFunctor.map (τ i₂).hom ≫
          E'.hom _ f₂ f₁ h.symm rfl :=
  qcohSmul_ofIsoVal E E' τ hE' f₁ f₂ h

/-- A descent datum `E` is the twist of a descent datum `E'` with invertible objects by the unit
cocycle `ofIso E E' τ hE'`, through the isomorphisms `τ`. -/
def isoTwistOfIso : E ≅ (ofIso E E' τ hE').twist E' :=
  DescentData.isoMk τ fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ ↦ by
    subst hf₁
    rw [twist_hom, qcohSmul_ofIso_val]
    simp only [Category.assoc]
    rw [E'.hom_comp, E'.hom_self _ _ hf₂, Category.comp_id, Iso.hom_inv_id_map_assoc]

end ofIso

/-! ### Gluing -/

/-- **Unit cocycles glue to line bundles.** For an fpqc covering family `f`, the twist of the
trivial descent datum by a unit cocycle is the descent datum of an invertible sheaf on `S`. -/
theorem exists_isInvertible_iso_twist (c : UnitCocycle f)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    ∃ M : QuasicoherentSheaf S, SheafOfModules.isInvertible S M.obj ∧
      Nonempty ((qcohPseudofunctor.toDescentData f).obj M ≅
        c.twist ((qcohPseudofunctor.toDescentData f).obj (𝟙_ (QuasicoherentSheaf S)))) := by
  have := Pseudofunctor.isEquivalence_toDescentData qcohPseudofunctor f hf
  let D := c.twist ((qcohPseudofunctor.toDescentData f).obj (𝟙_ (QuasicoherentSheaf S)))
  let M := (qcohPseudofunctor.toDescentData f).objPreimage D
  let e := (qcohPseudofunctor.toDescentData f).objObjPreimageIso D
  refine ⟨M, ?_, ⟨e⟩⟩
  have : M.obj.IsQuasicoherent := M.property
  refine (SheafOfModules.isInvertible_iff_forall_pullback_of_mem_fpqcTopology f hf M.obj).2
    fun i ↦ ?_
  -- The pullback of `M` to `X i` is the pullback of the structure sheaf.
  exact (SheafOfModules.isInvertible (X i)).prop_of_iso
    ((CategoryTheory.ObjectProperty.ι _).mapIso (DescentData.isoApp e i)).symm
    (SheafOfModules.isInvertible_pullback (f i) (𝟙_ S.Modules))

end UnitCocycle

/-! ### Unit cocycles on open covers -/

section Opens

variable {S : Scheme.{u}} {U : ι → S.Opens}

/-- The morphism to `U a ⊓ U b` of a scheme mapping compatibly to `U a` and to `U b`. -/
def liftInf {Y : Scheme.{u}} {a b : ι} (f₁ : Y ⟶ U a) (f₂ : Y ⟶ U b)
    (h : f₁ ≫ (U a).ι = f₂ ≫ (U b).ι) : Y ⟶ (U a ⊓ U b : S.Opens) :=
  IsOpenImmersion.lift (U a ⊓ U b).ι (f₁ ≫ (U a).ι) (by
    rintro _ ⟨y, rfl⟩
    refine ⟨⟨(f₁ ≫ (U a).ι) y, ?_, ?_⟩, rfl⟩
    · exact (f₁ y).property
    · rw [h]; exact (f₂ y).property)

@[reassoc (attr := simp)]
lemma liftInf_ι {Y : Scheme.{u}} {a b : ι} (f₁ : Y ⟶ U a) (f₂ : Y ⟶ U b)
    (h : f₁ ≫ (U a).ι = f₂ ≫ (U b).ι) : liftInf f₁ f₂ h ≫ (U a ⊓ U b).ι = f₁ ≫ (U a).ι :=
  IsOpenImmersion.lift_fac _ _ _

@[reassoc (attr := simp)]
lemma liftInf_homOfLE_left {Y : Scheme.{u}} {a b : ι} (f₁ : Y ⟶ U a) (f₂ : Y ⟶ U b)
    (h : f₁ ≫ (U a).ι = f₂ ≫ (U b).ι) : liftInf f₁ f₂ h ≫ S.homOfLE inf_le_left = f₁ := by
  rw [← cancel_mono (U a).ι, Category.assoc, Scheme.homOfLE_ι, liftInf_ι]

@[reassoc (attr := simp)]
lemma liftInf_homOfLE_right {Y : Scheme.{u}} {a b : ι} (f₁ : Y ⟶ U a) (f₂ : Y ⟶ U b)
    (h : f₁ ≫ (U a).ι = f₂ ≫ (U b).ι) : liftInf f₁ f₂ h ≫ S.homOfLE inf_le_right = f₂ := by
  rw [← cancel_mono (U b).ι, Category.assoc, Scheme.homOfLE_ι, liftInf_ι, h]

/-- `liftInf` is the unique morphism to `U a ⊓ U b` through which `f₁` factors. -/
lemma eq_liftInf {Y : Scheme.{u}} {a b : ι} (f₁ : Y ⟶ U a) (f₂ : Y ⟶ U b)
    (h : f₁ ≫ (U a).ι = f₂ ≫ (U b).ι) (g : Y ⟶ (U a ⊓ U b : S.Opens))
    (hg : g ≫ (U a ⊓ U b).ι = f₁ ≫ (U a).ι) : g = liftInf f₁ f₂ h := by
  rw [← cancel_mono (U a ⊓ U b).ι, hg, liftInf_ι]

namespace UnitCocycle

/-- The value of a unit cocycle on an open cover on the intersection of two members, its
transition function. -/
def valInf (c : UnitCocycle fun a ↦ (U a).ι) (a b : ι) : Γ((U a ⊓ U b : S.Opens), ⊤) :=
  c.val (S.homOfLE inf_le_left) (S.homOfLE inf_le_right) (by simp)

/-- A unit cocycle on an open cover is determined by its transition functions. -/
lemma val_eq_appTop_valInf (c : UnitCocycle fun a ↦ (U a).ι) {Y : Scheme.{u}} {a b : ι}
    (f₁ : Y ⟶ U a) (f₂ : Y ⟶ U b) (h : f₁ ≫ (U a).ι = f₂ ≫ (U b).ι) :
    c.val f₁ f₂ h = (liftInf f₁ f₂ h).appTop (c.valInf a b) := by
  rw [valInf, c.appTop_val]
  exact c.val_congr _ (liftInf_homOfLE_left f₁ f₂ h).symm (liftInf_homOfLE_right f₁ f₂ h).symm

lemma valInf_self (c : UnitCocycle fun a ↦ (U a).ι) (a : ι) : c.valInf a a = 1 :=
  c.val_self _

/-- The transition functions of a unit cocycle satisfy the cocycle identity on triple
intersections. -/
lemma valInf_mul (c : UnitCocycle fun a ↦ (U a).ι) (a b d : ι) :
    (S.homOfLE (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) :
      U a ⊓ U b ⊓ U d ≤ U a ⊓ U b)).appTop (c.valInf a b) *
    (S.homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
      U a ⊓ U b ⊓ U d ≤ U b ⊓ U d)).appTop (c.valInf b d) =
    (S.homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
      U a ⊓ U b ⊓ U d ≤ U a ⊓ U d)).appTop (c.valInf a d) := by
  simp only [valInf, c.appTop_val, Scheme.homOfLE_homOfLE]
  exact c.val_mul _ _ _ (by simp) (by simp)

/-- The unit cocycle on an open cover with transition functions `g a b` on `U a ⊓ U b`, given
`g a a = 1` and the cocycle identity on triple intersections. -/
@[expose] def ofOpens (g : ∀ a b, Γ((U a ⊓ U b : S.Opens), ⊤)) (hg_self : ∀ a, g a a = 1)
    (hg_mul : ∀ a b d,
      (S.homOfLE (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) :
        U a ⊓ U b ⊓ U d ≤ U a ⊓ U b)).appTop (g a b) *
      (S.homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        U a ⊓ U b ⊓ U d ≤ U b ⊓ U d)).appTop (g b d) =
      (S.homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        U a ⊓ U b ⊓ U d ≤ U a ⊓ U d)).appTop (g a d)) :
    UnitCocycle fun a ↦ (U a).ι where
  val Y a b f₁ f₂ h := (liftInf f₁ f₂ h).appTop (g a b)
  appTop_val Y' Y k a b f₁ f₂ h := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      eq_liftInf (k ≫ f₁) (k ≫ f₂) (by simp [h]) (k ≫ liftInf f₁ f₂ h) (by simp)]
  val_self Y a k := by rw [hg_self, map_one]
  val_mul Y a b d f₁ f₂ f₃ h₁₂ h₂₃ := by
    -- All three maps to pairwise intersections factor through the triple intersection.
    let t : Y ⟶ (U a ⊓ U b ⊓ U d : S.Opens) := IsOpenImmersion.lift (U a ⊓ U b ⊓ U d).ι
      (f₁ ≫ (U a).ι) (by
        rintro _ ⟨y, rfl⟩
        refine ⟨⟨(f₁ ≫ (U a).ι) y, ⟨(f₁ y).property, ?_⟩, ?_⟩, rfl⟩
        · rw [h₁₂]; exact (f₂ y).property
        · rw [h₁₂, h₂₃]; exact (f₃ y).property)
    have ht : t ≫ (U a ⊓ U b ⊓ U d).ι = f₁ ≫ (U a).ι := IsOpenImmersion.lift_fac _ _ _
    rw [← eq_liftInf f₁ f₂ h₁₂ (t ≫ S.homOfLE (le_inf (inf_le_left.trans inf_le_left)
        (inf_le_left.trans inf_le_right))) (by simp [ht]),
      ← eq_liftInf f₂ f₃ h₂₃ (t ≫ S.homOfLE (le_inf (inf_le_left.trans inf_le_right)
        inf_le_right)) (by simp [ht, h₁₂]),
      ← eq_liftInf f₁ f₃ (h₁₂.trans h₂₃) (t ≫ S.homOfLE (le_inf (inf_le_left.trans inf_le_left)
        inf_le_right)) (by simp [ht]),
      Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.comp_apply, ← map_mul,
      hg_mul]

lemma ofOpens_val (g : ∀ a b, Γ((U a ⊓ U b : S.Opens), ⊤)) (hg_self) (hg_mul)
    {Y : Scheme.{u}} {a b : ι} (f₁ : Y ⟶ U a) (f₂ : Y ⟶ U b)
    (h : f₁ ≫ (U a).ι = f₂ ≫ (U b).ι) :
    (ofOpens g hg_self hg_mul).val f₁ f₂ h = (liftInf f₁ f₂ h).appTop (g a b) := rfl

@[simp]
lemma valInf_ofOpens (g : ∀ a b, Γ((U a ⊓ U b : S.Opens), ⊤)) (hg_self) (hg_mul) (a b : ι) :
    (ofOpens g hg_self hg_mul).valInf a b = g a b := by
  rw [valInf, ofOpens_val, ← eq_liftInf _ _ _ (𝟙 _) (by simp), Scheme.Hom.id_appTop]
  rfl

/-- Every unit cocycle on an open cover is given by its transition functions. -/
lemma eq_ofOpens (c : UnitCocycle fun a ↦ (U a).ι) :
    c = ofOpens c.valInf c.valInf_self c.valInf_mul := by
  ext Y a b f₁ f₂ h
  rw [ofOpens_val, val_eq_appTop_valInf]

end UnitCocycle

end Opens

end

end TauCeti.AlgebraicGeometry
