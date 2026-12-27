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
along a morphism of families (`UnitCocycle.pullFunctorObjTwistIso`). The components of a
morphism from the twist of the descent datum of `N` to that of `M` differ by the values of the
cocycle (`UnitCocycle.pullHom_hom_eq_globalSectionsSmul_comp`). Conversely, two descent data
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
* `UnitCocycle.pullbackTwistOfTrivial`: pulling back a quasi-coherent trivialization with prescribed
  transition functions.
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

attribute [simp] UnitCocycle.val_self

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

/-! ### Multiplication by functions on invertible modules -/

/-- On an invertible module, distinct global functions act by distinct multiplications. -/
lemma qcohSmul_injective {Y : Scheme.{u}} (M : qcohPseudofunctor.obj (.mk (op Y)))
    [SheafOfModules.isInvertible Y (M : QuasicoherentSheaf Y).obj] :
    Function.Injective (qcohSmul M) := fun _ _ h ↦
  globalSectionsSmul_injective _ (congrArg InducedCategory.Hom.hom h :)

namespace UnitCocycle

/-! ### Twisting descent data -/

-- Exposed, because the statement of `twist_hom` only typechecks through `(c.twist D).obj = D.obj`.
-- Reducible, so that the objects of a twisted descent datum are syntactically those of `D` when
-- reassociating composites in the proofs below (`twistIso`, `isoTwistOfIso`).
/-- The twist of a descent datum of quasi-coherent modules along `f` by a unit cocycle `c`: the
same objects, with the gluing morphisms over `Y` multiplied by `c.val f₁ f₂`. -/
@[reducible, expose] def twist (c : UnitCocycle f) (D : qcohPseudofunctor.DescentData f) :
    qcohPseudofunctor.DescentData f where
  obj := D.obj
  hom Y q i₁ i₂ f₁ f₂ hf₁ hf₂ :=
    qcohSmul _ (c.val f₁ f₂ (hf₁.trans hf₂.symm)) ≫ D.hom q f₁ f₂ hf₁ hf₂
  pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
    rw [pullHom_qcohSmul_comp, D.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂,
      c.appTop_val, c.val_congr _ hgf₁ hgf₂]
  hom_self Y q i g hg := by
    rw [D.hom_self q g hg, Category.comp_id, c.val_self, qcohSmul_one]
  hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := by
    rw [Category.assoc, ← Category.assoc (D.hom q f₁ f₂ hf₁ hf₂), ← qcohSmul_naturality,
      Category.assoc, D.hom_comp, ← Category.assoc, ← qcohSmul_mul, c.val_mul f₁ f₂ f₃]

@[simp]
lemma twist_obj (c : UnitCocycle f) (D : qcohPseudofunctor.DescentData f) (i : ι) :
    (c.twist D).obj i = D.obj i := (rfl)

@[simp]
lemma twist_hom (c : UnitCocycle f) (D : qcohPseudofunctor.DescentData f) {Y : Scheme.{u}}
    (q : Y ⟶ S) {i₁ i₂ : ι} (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (hf₁ : f₁ ≫ f i₁ = q)
    (hf₂ : f₂ ≫ f i₂ = q) :
    (c.twist D).hom q f₁ f₂ hf₁ hf₂ =
      qcohSmul _ (c.val f₁ f₂ (hf₁.trans hf₂.symm)) ≫ D.hom q f₁ f₂ hf₁ hf₂ := (rfl)

/-- Twisting by a unit cocycle carries isomorphic descent data to isomorphic descent data. -/
def twistIso (c : UnitCocycle f) {D D' : qcohPseudofunctor.DescentData f} (e : D ≅ D') :
    c.twist D ≅ c.twist D' :=
  DescentData.isoMk (fun i ↦ DescentData.isoApp e i) fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ ↦ by
    have h := DescentData.isoApp_hom_comm e q f₁ f₂ hf₁ hf₂
    simp only [Category.assoc] at h ⊢
    rw [← h, ← Category.assoc, ← Category.assoc, qcohSmul_naturality]

@[simp]
lemma twistIso_hom_hom (c : UnitCocycle f) {D D' : qcohPseudofunctor.DescentData f} (e : D ≅ D')
    (i : ι) : (c.twistIso e).hom.hom i = (DescentData.isoApp e i).hom := (rfl)

@[simp]
lemma twistIso_inv_hom (c : UnitCocycle f) {D D' : qcohPseudofunctor.DescentData f} (e : D ≅ D')
    (i : ι) : (c.twistIso e).inv.hom i = (DescentData.isoApp e i).inv := (rfl)

/-- The components `ψ i` of a morphism from a twisted descent datum `c.twist (N|_f)` to `M|_f`
satisfy `ψ i₁ = c(f₁, f₂) · ψ i₂` over every `Y` with maps `f₁`, `f₂` to the family, as
morphisms of modules `q^* N ⟶ q^* M` restricted by `pullHom`. -/
lemma pullHom_hom_eq_globalSectionsSmul_comp (c : UnitCocycle f)
    (N M : qcohPseudofunctor.obj (.mk (op S)))
    (ψ : c.twist ((qcohPseudofunctor.toDescentData f).obj N) ⟶
      (qcohPseudofunctor.toDescentData f).obj M)
    {Y : Scheme.{u}} (q : Y ⟶ S) {i₁ i₂ : ι} (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    pullHom (F := modulesPseudofunctor) (ψ.hom i₁).hom f₁ q q hf₁ hf₁ =
      globalSectionsSmul _ (c.val f₁ f₂ (hf₁.trans hf₂.symm)) ≫
        pullHom (F := modulesPseudofunctor) (ψ.hom i₂).hom f₂ q q hf₂ hf₂ := by
  have hcomm := ψ.comm q f₁ f₂ hf₁ hf₂
  rw [UnitCocycle.twist_hom] at hcomm
  have h := congrArg InducedCategory.Hom.hom
    (DescentData.pullHom_eq_comp_pullHom (F := qcohPseudofunctor) ψ.hom q f₁ f₂ hf₁ hf₂ _ _
      (qcohSmul_naturality _ (c.val f₁ f₂ (hf₁.trans hf₂.symm))) hcomm)
  exact (qcohPseudofunctor_pullHom_hom (M₁ := N) (M₂ := M) (ψ.hom i₁) f₁ q q hf₁ hf₁).symm.trans
    (h.trans (congrArg (globalSectionsSmul _ _ ≫ ·)
      (qcohPseudofunctor_pullHom_hom (M₁ := N) (M₂ := M) (ψ.hom i₂) f₂ q q hf₂ hf₂)))

/-! ### Pulling back unit cocycles -/

section Pull

variable {S' : Scheme.{u}} {p : S' ⟶ S} {ι' : Type*} {X' : ι' → Scheme.{u}}
  {f' : ∀ j, X' j ⟶ S'} {α : ι' → ι} {p' : ∀ j, X' j ⟶ X (α j)}
  (w : ∀ j, p' j ≫ f (α j) = f' j ≫ p)

/-- The pullback of a unit cocycle on `f` along a morphism of families `p' j : X' j ⟶ X (α j)`
over `p : S' ⟶ S`: its value on `f₁`, `f₂` is the value of `c` on `f₁ ≫ p' j₁`, `f₂ ≫ p' j₂`. -/
def pull (c : UnitCocycle f) : UnitCocycle f' where
  val Y j₁ j₂ f₁ f₂ h := c.val (f₁ ≫ p' j₁) (f₂ ≫ p' j₂)
    (by simp only [Category.assoc, w, reassoc_of% h])
  appTop_val Y' Y g j₁ j₂ f₁ f₂ h := by
    rw [c.appTop_val]
    exact c.val_congr _ (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
  val_self Y j g := c.val_self _
  val_mul Y j₁ j₂ j₃ f₁ f₂ f₃ h₁₂ h₂₃ := c.val_mul _ _ _ _ _

@[simp]
lemma pull_val (c : UnitCocycle f) {Y : Scheme.{u}} {j₁ j₂ : ι'} (f₁ : Y ⟶ X' j₁)
    (f₂ : Y ⟶ X' j₂) (h : f₁ ≫ f' j₁ = f₂ ≫ f' j₂) :
    (c.pull w).val f₁ f₂ h = c.val (f₁ ≫ p' j₁) (f₂ ≫ p' j₂)
      (by simp only [Category.assoc, w, reassoc_of% h]) := (rfl)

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
          (f₂ ≫ p' j₂), twist_hom, qcohSmul_naturality_assoc, pull_val]
      simp only [Category.assoc]
    -- The identity components are identities of the objects of the pulled back descent datum,
    -- which `rw` does not identify with those of the target category of the pullback functor.
    erw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    exact e.symm

/-- The forward components of the pullback-twist comparison are identities. -/
@[simp]
lemma pullFunctorObjTwistIso_hom_hom (c : UnitCocycle f)
    (D : qcohPseudofunctor.DescentData f) (i : ι') :
    (c.pullFunctorObjTwistIso w D).hom.hom i = 𝟙 _ := (rfl)

/-- The inverse components of the pullback-twist comparison are identities. -/
@[simp]
lemma pullFunctorObjTwistIso_inv_hom (c : UnitCocycle f)
    (D : qcohPseudofunctor.DescentData f) (i : ι') :
    (c.pullFunctorObjTwistIso w D).inv.hom i = 𝟙 _ := (rfl)

/-- Pull a twisted trivialization back along a morphism of families. A cocycle equality can
identify the pulled-back cocycle with the transition functions on the target family. -/
def pullbackTwistOfTrivial (c : UnitCocycle f) (d : UnitCocycle f') (hd : c.pull w = d)
    {N : QuasicoherentSheaf S}
    (eN : (qcohPseudofunctor.toDescentData f).obj N ≅
      c.twist ((qcohPseudofunctor.toDescentData f).obj (𝟙_ (QuasicoherentSheaf S)))) :
    (qcohPseudofunctor.toDescentData f').obj ((qcohPseudofunctor.map p.op.toLoc).toFunctor.obj N) ≅
      d.twist ((qcohPseudofunctor.toDescentData f').obj (𝟙_ (QuasicoherentSheaf S'))) := by
  subst d
  let e := DescentData.toDescentDataCompPullFunctorIso qcohPseudofunctor w
  let P := DescentData.pullFunctor qcohPseudofunctor w
  let D := (qcohPseudofunctor.toDescentData f).obj (𝟙_ (QuasicoherentSheaf S))
  -- The objects are given as quasi-coherent modules, as in the statement. The unit in the category
  -- `qcohPseudofunctor.obj` agrees with that of `QuasicoherentSheaf` only by unfolding.
  let eUnit := (qcohPseudofunctor.toDescentData f').mapIso
    (X := (qcohPseudofunctor.map p.op.toLoc).toFunctor.obj (𝟙_ (QuasicoherentSheaf S)))
    (Y := 𝟙_ (QuasicoherentSheaf S'))
    (Functor.Monoidal.εIso (qcohPseudofunctor.map p.op.toLoc).toFunctor).symm
  exact (e.app N).symm ≪≫ P.mapIso eN ≪≫ c.pullFunctorObjTwistIso w D ≪≫
    (c.pull w).twistIso ((e.app _).trans eUnit)

/-- The component of the pulled-back trivialization is the pullback of the original component
between the descent comparisons, followed by the tensor-unit comparison. -/
@[simp]
lemma pullbackTwistOfTrivial_hom_hom (c : UnitCocycle f) (d : UnitCocycle f') (hd : c.pull w = d)
    {N : QuasicoherentSheaf S}
    (eN : (qcohPseudofunctor.toDescentData f).obj N ≅
      c.twist ((qcohPseudofunctor.toDescentData f).obj (𝟙_ (QuasicoherentSheaf S)))) (i : ι') :
    let e := DescentData.toDescentDataCompPullFunctorIso qcohPseudofunctor w
    (pullbackTwistOfTrivial w c d hd eN).hom.hom i =
      (e.app N).inv.hom i ≫
        (qcohPseudofunctor.map (p' i).op.toLoc).toFunctor.map (eN.hom.hom (α i)) ≫
        (e.app (𝟙_ (QuasicoherentSheaf S))).hom.hom i ≫
        (qcohPseudofunctor.map (f' i).op.toLoc).toFunctor.map
          (Functor.OplaxMonoidal.η (qcohPseudofunctor.map p.op.toLoc).toFunctor) := by
  subst d
  simp only [pullbackTwistOfTrivial, Iso.trans_hom, Functor.mapIso_hom,
    twistIso_hom_hom, DescentData.isoApp_hom, DescentData.comp_hom,
    pullFunctorObjTwistIso_hom_hom, DescentData.pullFunctor_map_hom, Iso.symm_hom]
  erw [Category.id_comp, Functor.mapIso_hom, Pseudofunctor.toDescentData_map_hom]
  rw [Iso.symm_hom, Functor.Monoidal.εIso_inv]
  -- The sides differ only in the source and target objects: units of `QuasicoherentSheaf` against
  -- units of `qcohPseudofunctor.obj`, and components of descent data against their definitions.
  rfl

/-- The inverse component applies the inverse tensor-unit and descent comparisons before the
pullback of the inverse trivialization. -/
@[simp]
lemma pullbackTwistOfTrivial_inv_hom (c : UnitCocycle f) (d : UnitCocycle f') (hd : c.pull w = d)
    {N : QuasicoherentSheaf S}
    (eN : (qcohPseudofunctor.toDescentData f).obj N ≅
      c.twist ((qcohPseudofunctor.toDescentData f).obj (𝟙_ (QuasicoherentSheaf S)))) (i : ι') :
    let e := DescentData.toDescentDataCompPullFunctorIso qcohPseudofunctor w
    (pullbackTwistOfTrivial w c d hd eN).inv.hom i =
      (qcohPseudofunctor.map (f' i).op.toLoc).toFunctor.map
          (Functor.LaxMonoidal.ε (qcohPseudofunctor.map p.op.toLoc).toFunctor) ≫
        (e.app (𝟙_ (QuasicoherentSheaf S))).inv.hom i ≫
        (qcohPseudofunctor.map (p' i).op.toLoc).toFunctor.map (eN.inv.hom (α i)) ≫
        (e.app N).hom.hom i := by
  subst d
  simp only [pullbackTwistOfTrivial, Iso.trans_inv, Functor.mapIso_inv,
    twistIso_inv_hom, DescentData.isoApp_inv, DescentData.comp_hom,
    pullFunctorObjTwistIso_inv_hom, DescentData.pullFunctor_map_hom, Iso.symm_inv,
    Category.assoc]
  erw [Category.id_comp, Functor.mapIso_inv, Pseudofunctor.toDescentData_map_hom]
  rw [Iso.symm_inv, Functor.Monoidal.εIso_hom]
  -- The sides differ only in the source and target objects: units of `QuasicoherentSheaf` against
  -- units of `qcohPseudofunctor.obj`, and components of descent data against their definitions.
  rfl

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

/-- Restricting `ofIsoEnd` along `g` gives `ofIsoEnd` of the composites with `g`. -/
private lemma pullHom_ofIsoEnd ⦃Y' Y : Scheme.{u}⦄ (g : Y' ⟶ Y) ⦃i₁ i₂ : ι⦄ (f₁ : Y ⟶ X i₁)
    (f₂ : Y ⟶ X i₂) (h : f₁ ≫ f i₁ = f₂ ≫ f i₂) :
    pullHom (ofIsoEnd E E' τ f₁ f₂ h) g (g ≫ f₁) (g ≫ f₁) rfl rfl =
      ofIsoEnd E E' τ (g ≫ f₁) (g ≫ f₂) (by simp [h]) := by
  -- Restrict the four factors separately: the pullbacks of `τ` restrict to pullbacks of `τ`, and
  -- the gluing morphisms of `E` and `E'` restrict to gluing morphisms.
  rw [ofIsoEnd, Pseudofunctor.pullHom_comp (f₂ := f₁) _ _ g _ (g ≫ f₁) _ rfl rfl,
    Pseudofunctor.pullHom_comp (f₂ := f₂) _ _ g _ (g ≫ f₂) _ rfl rfl,
    Pseudofunctor.pullHom_comp (f₂ := f₂) _ _ g _ (g ≫ f₂) _ rfl rfl]
  rw [Pseudofunctor.pullHom_map, Pseudofunctor.pullHom_map,
    E.pullHom_hom g _ _ (Category.assoc _ _ _).symm f₁ f₂ rfl h.symm _ _ rfl rfl,
    E'.pullHom_hom g _ _ (Category.assoc _ _ _).symm f₂ f₁ h.symm rfl _ _ rfl rfl, ofIsoEnd]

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
      pullHom_ofIsoEnd]
  val_self Y i g := by
    rw [ofIsoVal_eq_iff, qcohSmul_one, ofIsoEnd, E.hom_self _ _ rfl, E'.hom_self _ _ rfl,
      Category.id_comp, Category.comp_id, Iso.inv_hom_id_map]
  val_mul Y i₁ i₂ i₃ f₁ f₂ f₃ h₁₂ h₂₃ := by
    -- Multiplication by the product is `ofIsoEnd f₁ f₂` followed by `ofIsoEnd f₂ f₃`, moved from
    -- `f₂^* (E'.obj i₂)` to `f₁^* (E'.obj i₁)` by the gluing morphisms of `E'`.
    rw [eq_comm, ofIsoVal_eq_iff, qcohSmul_mul, qcohSmul_ofIsoVal,
      qcohSmul_eq_hom_comp E' (f₁ ≫ f i₁) f₁ f₂ rfl h₁₂.symm, qcohSmul_ofIsoVal]
    simp only [ofIsoEnd, Category.assoc]
    -- The middle gluing morphisms of `E'` and the middle `τ i₂` cancel.
    rw [DescentData.hom_comp_hom_assoc, E'.hom_self _ f₂ h₁₂.symm, Category.id_comp,
      Iso.hom_inv_id_map_assoc]
    -- The remaining gluing morphisms of `E` and of `E'` compose.
    rw [DescentData.hom_comp_hom_assoc, DescentData.hom_comp_hom,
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

@[simp]
lemma isoTwistOfIso_hom_hom (i : ι) : (isoTwistOfIso E E' τ hE').hom.hom i = (τ i).hom := (rfl)

@[simp]
lemma isoTwistOfIso_inv_hom (i : ι) : (isoTwistOfIso E E' τ hE').inv.hom i = (τ i).inv := (rfl)

end ofIso

/-! ### Gluing -/

/-- **Unit cocycles glue to line bundles.** For an fpqc covering family `f`, the twist of the
trivial descent datum by a unit cocycle is the descent datum of an invertible sheaf on `S`. -/
theorem exists_isInvertible_iso_twist (c : UnitCocycle f)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    ∃ M : QuasicoherentSheaf S, SheafOfModules.isInvertible S M.obj ∧
      Nonempty ((qcohPseudofunctor.toDescentData f).obj M ≅
        c.twist ((qcohPseudofunctor.toDescentData f).obj (𝟙_ (QuasicoherentSheaf S)))) := by
  -- The components of the twist are the pullbacks of the structure sheaf, by `twist_obj` and
  -- `qcohPseudofunctor_map_toFunctor_obj_obj`.
  obtain ⟨L, hL⟩ := exists_invertibleSheaf_nonempty_iso_of_mem_fpqcTopology f hf
    (c.twist ((qcohPseudofunctor.toDescentData f).obj (𝟙_ (QuasicoherentSheaf S))))
    fun i ↦ SheafOfModules.isInvertible_pullback (f i) (𝟙_ S.Modules)
  exact ⟨(InvertibleSheaf.toQuasicoherent S).obj L, L.property, hL⟩

end UnitCocycle

/-! ### Unit cocycles on open covers -/

section Opens

variable {S : Scheme.{u}} {U : ι → S.Opens}

namespace UnitCocycle

/-- The value of a unit cocycle on an open cover on the intersection of two members, its
transition function. -/
def valInf (c : UnitCocycle fun a ↦ (U a).ι) (a b : ι) : Γ((U a ⊓ U b : S.Opens), ⊤) :=
  c.val (S.homOfLE inf_le_left) (S.homOfLE inf_le_right) (by simp)

/-- A unit cocycle on an open cover is determined by its transition functions. -/
lemma val_eq_appTop_valInf (c : UnitCocycle fun a ↦ (U a).ι) {Y : Scheme.{u}} {a b : ι}
    (f₁ : Y ⟶ U a) (f₂ : Y ⟶ U b) (h : f₁ ≫ (U a).ι = f₂ ≫ (U b).ι) :
    c.val f₁ f₂ h = ((isPullback_opens_inf (U a) (U b)).lift f₁ f₂ h).appTop (c.valInf a b) := by
  rw [valInf, c.appTop_val]
  exact c.val_congr _ (IsPullback.lift_fst _ _ _ _).symm (IsPullback.lift_snd _ _ _ _).symm

@[simp]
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

/-- Evaluating a unit cocycle on an open cover along `U i ⊓ U j ↪ U i, U j` gives `valInf`. -/
@[simp]
lemma val_homOfLE_inf (c : UnitCocycle (fun i ↦ (U i).ι)) (i j : ι) :
    c.val (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))
      (S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j))
      (isPullback_opens_inf (U i) (U j)).w = c.valInf i j := by
  rfl

private lemma scalar_comp_twist_iff
    (D : qcohPseudofunctor.DescentData (fun i ↦ (U i).ι))
    (c : UnitCocycle (fun i ↦ (U i).ι)) (i j : ι) (s : Γ((U i).toScheme, ⊤))
    (t : Γ((U j).toScheme, ⊤)) :
    let p := S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i)
    let q := S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)
    let h := (isPullback_opens_inf (U i) (U j)).w.symm
    (qcohPseudofunctor.map p.op.toLoc).toFunctor.map (qcohSmul (D.obj i) s) ≫
        (c.twist D).hom (p ≫ (U i).ι) p q rfl h =
      D.hom (p ≫ (U i).ι) p q rfl h ≫
        (qcohPseudofunctor.map q.op.toLoc).toFunctor.map (qcohSmul (D.obj j) t) ↔
      qcohSmul ((qcohPseudofunctor.map p.op.toLoc).toFunctor.obj (D.obj i))
        (p.appTop s * c.valInf i j) =
      qcohSmul ((qcohPseudofunctor.map p.op.toLoc).toFunctor.obj (D.obj i)) (q.appTop t) := by
  dsimp only
  rw [map_qcohSmul, map_qcohSmul, ← Category.assoc, ← qcohSmul_mul,
    val_homOfLE_inf c i j, ← qcohSmul_naturality, cancel_mono]

private lemma scalar_comp_twist
    (D : qcohPseudofunctor.DescentData (fun i ↦ (U i).ι))
    (c : UnitCocycle (fun i ↦ (U i).ι)) (i j : ι) (s : Γ((U i).toScheme, ⊤))
    (t : Γ((U j).toScheme, ⊤))
    (hs : (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).appTop s * c.valInf i j =
      (S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).appTop t) :
    let p := S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i)
    let q := S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)
    let h := (isPullback_opens_inf (U i) (U j)).w.symm
    (qcohPseudofunctor.map p.op.toLoc).toFunctor.map (qcohSmul (D.obj i) s) ≫
        (c.twist D).hom (p ≫ (U i).ι) p q rfl h =
      D.hom (p ≫ (U i).ι) p q rfl h ≫
        (qcohPseudofunctor.map q.op.toLoc).toFunctor.map (qcohSmul (D.obj j) t) :=
  (scalar_comp_twist_iff D c i j s t).mpr (by rw [hs])

/-- Chart scalars satisfying the twisted overlap equation define a morphism to the twist. -/
def smulToTwistHom
    (c : UnitCocycle (fun i ↦ (U i).ι)) (D : qcohPseudofunctor.DescentData (fun i ↦ (U i).ι))
    (s : ∀ i : ι, Γ((U i).toScheme, ⊤))
    (hs : ∀ i j, (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).appTop (s i) * c.valInf i j =
      (S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).appTop (s j)) : D ⟶ c.twist D :=
  DescentData.homMkOfIsPullback (fun i ↦ qcohSmul (D.obj i) (s i))
    (fun i j ↦ isPullback_opens_inf (U i) (U j))
    (fun i j ↦ scalar_comp_twist D c i j _ _ (hs i j))

/-- The chart component of the morphism to the twist is scalar multiplication. -/
@[simp]
lemma smulToTwistHom_hom
    (c : UnitCocycle (fun i ↦ (U i).ι)) (D : qcohPseudofunctor.DescentData (fun i ↦ (U i).ι))
    (s : ∀ i : ι, Γ((U i).toScheme, ⊤))
    (hs : ∀ i j, (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).appTop (s i) * c.valInf i j =
      (S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).appTop (s j)) (i : ι) :
    (c.smulToTwistHom D s hs).hom i = qcohSmul (D.obj i) (s i) :=
  DescentData.homMkOfIsPullback_hom ..

/-- On the underlying modules, the chart component is multiplication by the chart scalar. -/
lemma smulToTwistHom_hom_hom
    (c : UnitCocycle (fun i ↦ (U i).ι)) (D : qcohPseudofunctor.DescentData (fun i ↦ (U i).ι))
    (s : ∀ i : ι, Γ((U i).toScheme, ⊤))
    (hs : ∀ i j, (S.homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).appTop (s i) * c.valInf i j =
      (S.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).appTop (s j)) (i : ι) :
    ((c.smulToTwistHom D s hs).hom i).hom = globalSectionsSmul (D.obj i).obj (s i) :=
  congrArg InducedCategory.Hom.hom (c.smulToTwistHom_hom D s hs i)

/-- The unit cocycle on an open cover with transition functions `g a b` on `U a ⊓ U b`, given
`g a a = 1` and the cocycle identity on triple intersections. -/
def ofOpens (g : ∀ a b, Γ((U a ⊓ U b : S.Opens), ⊤)) (hg_self : ∀ a, g a a = 1)
    (hg_mul : ∀ a b d,
      (S.homOfLE (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) :
        U a ⊓ U b ⊓ U d ≤ U a ⊓ U b)).appTop (g a b) *
      (S.homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        U a ⊓ U b ⊓ U d ≤ U b ⊓ U d)).appTop (g b d) =
      (S.homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        U a ⊓ U b ⊓ U d ≤ U a ⊓ U d)).appTop (g a d)) :
    UnitCocycle fun a ↦ (U a).ι where
  val Y a b f₁ f₂ h := ((isPullback_opens_inf (U a) (U b)).lift f₁ f₂ h).appTop (g a b)
  appTop_val Y' Y k a b f₁ f₂ h := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      (isPullback_opens_inf (U a) (U b)).hom_ext
        (k := k ≫ (isPullback_opens_inf _ _).lift f₁ f₂ h)
        (l := (isPullback_opens_inf _ _).lift (k ≫ f₁) (k ≫ f₂) (by simp [h])) (by simp)
        (by simp)]
  val_self Y a k := by rw [hg_self, map_one]
  val_mul Y a b d f₁ f₂ f₃ h₁₂ h₂₃ := by
    -- All three maps to pairwise intersections factor through the triple intersection.
    have hP := isPullback_opens_inf (U a ⊓ U b) (U d)
    have h₁₂' : (isPullback_opens_inf (U a) (U b)).lift f₁ f₂ h₁₂ ≫ (U a ⊓ U b).ι =
        f₃ ≫ (U d).ι := by
      rw [← Scheme.homOfLE_ι S (inf_le_left : U a ⊓ U b ≤ U a), IsPullback.lift_fst_assoc, h₁₂,
        h₂₃]
    let t : Y ⟶ (U a ⊓ U b ⊓ U d : S.Opens) := hP.lift _ f₃ h₁₂'
    have ht₁ : t ≫ S.homOfLE (inf_le_left.trans inf_le_left) = f₁ := by
      rw [← Scheme.homOfLE_homOfLE S inf_le_left inf_le_left]
      exact (hP.lift_fst_assoc _ f₃ h₁₂' _).trans (IsPullback.lift_fst _ _ _ _)
    have ht₂ : t ≫ S.homOfLE (inf_le_left.trans inf_le_right) = f₂ := by
      rw [← Scheme.homOfLE_homOfLE S inf_le_left inf_le_right]
      exact (hP.lift_fst_assoc _ f₃ h₁₂' _).trans (IsPullback.lift_snd _ _ _ _)
    have ht₃ : t ≫ S.homOfLE inf_le_right = f₃ := hP.lift_snd _ f₃ h₁₂'
    rw [(isPullback_opens_inf (U a) (U b)).hom_ext
        (k := (isPullback_opens_inf _ _).lift f₁ f₂ h₁₂)
        (l := t ≫ S.homOfLE (le_inf (inf_le_left.trans inf_le_left)
          (inf_le_left.trans inf_le_right))) (by simp [ht₁]) (by simp [ht₂]),
      (isPullback_opens_inf (U b) (U d)).hom_ext
        (k := (isPullback_opens_inf _ _).lift f₂ f₃ h₂₃)
        (l := t ≫ S.homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right))
        (by simp [ht₂]) (by simp [ht₃]),
      (isPullback_opens_inf (U a) (U d)).hom_ext
        (k := (isPullback_opens_inf _ _).lift f₁ f₃ (h₁₂.trans h₂₃))
        (l := t ≫ S.homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right))
        (by simp [ht₁]) (by simp [ht₃]),
      Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.comp_apply, ← map_mul,
      hg_mul]

@[simp]
lemma ofOpens_val (g : ∀ a b, Γ((U a ⊓ U b : S.Opens), ⊤)) (hg_self) (hg_mul)
    {Y : Scheme.{u}} {a b : ι} (f₁ : Y ⟶ U a) (f₂ : Y ⟶ U b)
    (h : f₁ ≫ (U a).ι = f₂ ≫ (U b).ι) :
    (ofOpens g hg_self hg_mul).val f₁ f₂ h =
      ((isPullback_opens_inf (U a) (U b)).lift f₁ f₂ h).appTop (g a b) := (rfl)

@[simp]
lemma valInf_ofOpens (g : ∀ a b, Γ((U a ⊓ U b : S.Opens), ⊤)) (hg_self) (hg_mul) (a b : ι) :
    (ofOpens g hg_self hg_mul).valInf a b = g a b := by
  rw [valInf, ofOpens_val, (isPullback_opens_inf (U a) (U b)).hom_ext
    (k := (isPullback_opens_inf _ _).lift _ _ _) (l := 𝟙 _) (by simp) (by simp),
    Scheme.Hom.id_appTop, CommRingCat.id_apply]

/-- Every unit cocycle on an open cover is given by its transition functions. -/
lemma eq_ofOpens (c : UnitCocycle fun a ↦ (U a).ι) :
    c = ofOpens c.valInf c.valInf_self c.valInf_mul := by
  ext Y a b f₁ f₂ h
  rw [ofOpens_val, val_eq_appTop_valInf]

/-- The overlap transition function of a pulled-back unit cocycle agrees with pulling back the
overlap transition function along the restricted morphism. -/
@[simp]
lemma pull_valInf_eq_appTop {Z : Scheme.{u}} {κ : Type*} {U : κ → Z.Opens}
    (c : UnitCocycle fun a ↦ (U a).ι) {S : Scheme.{u}} (q : S ⟶ Z) (a b : κ) :
    (c.pull (f := fun a ↦ (U a).ι) (f' := fun a ↦ (q ⁻¹ᵁ U a).ι) (α := id)
      (p' := fun a ↦ q ∣_ U a) (fun a ↦ morphismRestrict_ι q (U a))).valInf a b =
        (q ∣_ (U a ⊓ U b)).appTop (c.valInf a b) := by
  rw [← val_homOfLE_inf, pull_val, ← val_homOfLE_inf, appTop_val]
  simp only [morphismRestrict_homOfLE q (U a ⊓ U b) (U a) inf_le_left,
    morphismRestrict_homOfLE q (U a ⊓ U b) (U b) inf_le_right]
  -- Preimage of the intersection is definitionally the intersection of the preimages.
  rfl

/-- An isomorphism from invertible descent data to a cocycle twist gives chart units
satisfying the transition equation on intersections. -/
lemma exists_units_of_iso_twist {Z : Scheme.{u}} {κ : Type*} {U : κ → Z.Opens}
    {c : UnitCocycle fun a ↦ (U a).ι}
    {D : qcohPseudofunctor.DescentData fun a ↦ (U a).ι}
    (hD : ∀ a, SheafOfModules.isInvertible (U a).toScheme (D.obj a).obj)
    (ψ : D ≅ c.twist D) :
    ∃ u : ∀ a, Γ((U a).toScheme, ⊤)ˣ,
      (∀ a, globalSectionsSmul _ (u a).val = (ψ.hom.hom a).hom) ∧
      ∀ a b,
        (Z.homOfLE (inf_le_left : U a ⊓ U b ≤ U a)).appTop (u a).val * c.valInf a b =
        (Z.homOfLE (inf_le_right : U a ⊓ U b ≤ U b)).appTop (u b).val := by
  have hex (a : κ) : ∃ u : Γ((U a).toScheme, ⊤)ˣ,
      globalSectionsSmul (D.obj a).obj u.val = (ψ.hom.hom a).hom := by
    have _ : SheafOfModules.isInvertible (U a).toScheme (D.obj a).obj := hD a
    have hunit {T : Scheme.{u}} (M : T.Modules) [SheafOfModules.isInvertible T M] (e : M ≅ M) :
        ∃ u : Γ(T, ⊤)ˣ, globalSectionsSmul M u.val = e.hom :=
      ⟨(unitsGlobalSectionsMulEquivAut M).symm (Aut.of e),
        globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm M (Aut.of e)⟩
    rw [← qcohDescentDataIsoApp_hom ψ a]
    -- The components of `c.twist D` are those of `D` (`twist_obj`).
    exact hunit (D.obj a).obj (qcohDescentDataIsoApp ψ a)
  choose u hu_eq using hex
  have hu (a : κ) : qcohSmul (D.obj a) (u a).val = ψ.hom.hom a :=
    ObjectProperty.hom_ext _ (hu_eq a)
  refine ⟨u, fun a ↦ congrArg InducedCategory.Hom.hom (hu a), fun a b ↦ ?_⟩
  let p₁ := Z.homOfLE (inf_le_left : U a ⊓ U b ≤ U a)
  let p₂ := Z.homOfLE (inf_le_right : U a ⊓ U b ≤ U b)
  let hcomm := ψ.hom.comm _ p₁ p₂ rfl (isPullback_opens_inf (U a) (U b)).w.symm
  rw [← hu a, ← hu b] at hcomm
  exact @qcohSmul_injective _ ((qcohPseudofunctor.map p₁.op.toLoc).toFunctor.obj (D.obj a))
    (@SheafOfModules.isInvertible_pullback _ _ p₁ (D.obj a).obj (hD a)) _ _
    ((scalar_comp_twist_iff D c a b _ _).mp hcomm)

end UnitCocycle

end Opens

end

end TauCeti.AlgebraicGeometry
