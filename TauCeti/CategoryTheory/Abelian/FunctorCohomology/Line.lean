/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.Corepresentable
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WangSequence

/-!
# Lines for the cohomology of functors on `C × Bℕ`

A functor on `TimesBNat C = C × Bℕ` is a functor on `C` together with an endomorphism, the action
of `1 ∈ ℕ`; a functor `U` on `C` is read on `C × Bℕ` through `TimesBNat.proj C`, with `ℕ` acting
trivially. A map `a : Y ⟶ proj ⋙ U` from a functor `Y : TimesBNat C ⥤ Type w` is a *line* for
coefficients `F : C ⥤ AddCommGrpCat` (`CategoryTheory.TimesBNat.IsLineFor F a`) if pulling back
along `a` identifies the cohomology `Extⁿ(ℤ[U], F)` of `U` on `C` with the cohomology
`Extⁿ(ℤ[Y], proj ⋙ F)` of `Y` on `C × Bℕ`, in every degree. Lines replace, one coordinate and one
endomorphism at a time, the continuous cohomology of `ℤ_p^d` in toric towers.

The basic line is the projection `X × ℕ ⟶ X` (`CategoryTheory.TimesBNat.isLineFor_prodNatFst`),
where `ℕ` acts on `X × ℕ` by translation of the second factor. The free abelian functor on
`X × ℕ` is the induced functor `ind ℤ[X] = (ℕ →₀ ℤ[X])` (`TimesBNat.prodNatCompFreeIso`), under
which the projection becomes the counit `indProj ℤ[X]`; Shapiro's lemma for `ℕ`
(`TimesBNat.isExtComparisonBijective_indProj`) then says that it is a line.

## Main definitions

* `CategoryTheory.TimesBNat.prodNat C`: the functor `X ↦ X × ℕ` from set-valued functors on `C`
  to set-valued functors on `C × Bℕ`, with its projection `TimesBNat.prodNatFst X : X × ℕ ⟶ X`.
* `CategoryTheory.TimesBNat.IsLineFor F a`: `a` is a line for the coefficients `F`.

## Main results

* `CategoryTheory.TimesBNat.prodNatCompFreeIso`: `ℤ[X × ℕ] ≅ ind ℤ[X]`, compatibly with the
  projections (`TimesBNat.prodNatCompFreeIso_hom_comp_indProj`).
* `CategoryTheory.TimesBNat.isLineFor_prodNatFst`: the projection `X × ℕ ⟶ X` is a line for every
  coefficient functor.
* `CategoryTheory.TimesBNat.IsLineFor.of_shortExact_koszulExact`: the acyclicity criterion. If
  `a : Y ⟶ proj ⋙ U` with `U` corepresentable and `ℤ[Y]` has a resolution `0 ⟶ P ⟶ P ⟶ ℤ[Y] ⟶ 0`
  with `P` acyclic, Koszul-exactness of the degree-zero data makes `a` a line.

## References

* G. Faltings, *p-adic Hodge theory*, J. Amer. Math. Soc. 1 (1988), and P. Scholze, *p-adic Hodge
  theory for rigid-analytic varieties*, Forum Math. Pi 1 (2013), Lemmas 4.5 and 5.5: the toric
  towers whose cohomology lines compute.
* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file `src/Lib/PadicComparison/ToricTower.lean`
  (declarations `New.Variety.IsLine`, `New.Variety.TimesBNat.isLine_fst`); Apache 2.0, Copyright
  2026 Anthropic, PBC. Generalized from `Type 1` to arbitrary universes; the proof here goes
  through Shapiro's lemma `TimesBNat.isExtComparisonBijective_indProj` instead.

## Provenance

Adapted from `Line.lean` of Tau Ceti pull request #46956 by Dharmavati213, with its induction
functor replaced by `TimesBNat.ind` and `TimesBNat.indAdj`. The acyclicity criterion
`IsLineFor.of_shortExact_koszulExact` and its corepresentable form are adapted from work of
weiwensangsang, stated for any acyclic resolution instead of the Wang sequence.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Functor

universe t t' w v u

namespace CategoryTheory

namespace TimesBNat

variable (C : Type u) [Category.{v} C]

/-- The functor `X ↦ X × ℕ` from set-valued functors on `C` to set-valued functors on `C × Bℕ`:
`(X × ℕ)(c, ∗)` is `X(c) × ℕ`, a morphism `f` of `C` acting on the first factor through `X(f)`
and `k ∈ ℕ` acting on the second factor by translation `n ↦ n + k`. -/
@[expose]
def prodNat : (C ⥤ Type w) ⥤ TimesBNat C ⥤ Type w where
  obj X :=
    { obj c := X.obj c.1 × ℕ
      map {c d} f := ↾fun p ↦ (X.map f.1 p.1, p.2 + Multiplicative.toAdd f.2)
      map_id c := by
        ext p
        · simp
        · simp [SingleObj.id_as_one]
      map_comp f g := by
        ext p
        · simp
        · -- Composition in `Bℕ` is multiplication in `Multiplicative ℕ`, that is, addition in `ℕ`.
          simp only [prod_comp, map_comp, comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply,
            TypeCat.Fun.coe_mk]
          rw [SingleObj.comp_as_mul, toAdd_mul]
          ring }
  map φ :=
    { app c := ↾fun p ↦ (φ.app c.1 p.1, p.2)
      naturality c d f := by
        ext p
        · simp [NatTrans.naturality_apply]
        · simp }

variable {C}

@[simp]
lemma prodNat_obj_obj (X : C ⥤ Type w) (c : TimesBNat C) :
    ((prodNat C).obj X).obj c = (X.obj c.1 × ℕ) :=
  (rfl)

/-- `X × ℕ` acts on `(x, k)` through `X` and by translation of `k`. Not a `simp` lemma, as are none
of the lemmas below evaluating maps of `X × ℕ` on elements: `simp` rewrites the types in their
left-hand sides. -/
lemma prodNat_obj_map_apply (X : C ⥤ Type w) {c d : TimesBNat C} (f : c ⟶ d) (x : X.obj c.1)
    (k : ℕ) :
    ((prodNat C).obj X).map f ((x, k) : ((prodNat C).obj X).obj c) =
      ((X.map f.1 x, k + Multiplicative.toAdd (α := ℕ) f.2) : ((prodNat C).obj X).obj d) :=
  (rfl)

/-- `φ × ℕ` acts on `(x, k)` through `φ`. -/
lemma prodNat_map_app_apply {X X' : C ⥤ Type w} (φ : X ⟶ X') (c : TimesBNat C) (x : X.obj c.1)
    (k : ℕ) :
    ((prodNat C).map φ).app c ((x, k) : ((prodNat C).obj X).obj c) =
      ((φ.app c.1 x, k) : ((prodNat C).obj X').obj c) :=
  (rfl)

/-- The projection `X × ℕ ⟶ X`, with `X` read on `C × Bℕ` through `proj C` (`ℕ` acting
trivially). -/
def prodNatFst (X : C ⥤ Type w) : (prodNat C).obj X ⟶ proj C ⋙ X where
  app _ := ↾fun p ↦ p.1

/-- The projection sends `(x, k)` to `x`. -/
lemma prodNatFst_app_apply (X : C ⥤ Type w) (c : TimesBNat C) (x : X.obj c.1) (k : ℕ) :
    (prodNatFst X).app c ((x, k) : ((prodNat C).obj X).obj c) = x :=
  (rfl)

/-- The projection `X × ℕ ⟶ X` is natural in `X`. -/
@[reassoc]
lemma prodNat_map_comp_prodNatFst {X X' : C ⥤ Type w} (φ : X ⟶ X') :
    (prodNat C).map φ ≫ prodNatFst X' = prodNatFst X ≫ (proj C).whiskerLeft φ :=
  NatTrans.ext (funext fun _ ↦ rfl)

/-- The free abelian functor on `X × ℕ` is the induced functor `ind ℤ[X] = (ℕ →₀ ℤ[X])`, the
generator of `(x, k)` corresponding to the coefficient `single k x`. -/
noncomputable def prodNatCompFreeIso (X : C ⥤ Type w) :
    (prodNat C).obj X ⋙ AddCommGrpCat.free ≅ (ind C).obj (X ⋙ AddCommGrpCat.free) :=
  NatIso.ofComponents (fun c ↦ AddEquiv.toAddCommGrpIso
    (AddMonoidHom.toAddEquiv (M := FreeAddCommGroup (X.obj c.1 × ℕ))
      (N := ℕ →₀ FreeAddCommGroup (X.obj c.1))
      (FreeAddCommGroup.lift fun p : X.obj c.1 × ℕ ↦ Finsupp.single p.2 (FreeAddCommGroup.of p.1))
      (Finsupp.liftAddHom fun k ↦ FreeAddCommGroup.map (·, k))
      (by ext; simp) (Finsupp.addHom_ext' fun k ↦ by ext; simp)))
    (fun {c d} f ↦ AddCommGrpCat.hom_ext
      -- The components are homomorphisms of free abelian groups and of finitely supported
      -- functions; `show` states naturality on these underlying types, where `simp` applies.
      (show (FreeAddCommGroup.lift fun p : X.obj d.1 × ℕ ↦
            Finsupp.single p.2 (FreeAddCommGroup.of p.1)).comp
          (FreeAddCommGroup.map fun p : X.obj c.1 × ℕ ↦
            (X.map f.1 p.1, p.2 + Multiplicative.toAdd f.2)) =
        ((Finsupp.mapDomain.addMonoidHom (· + Multiplicative.toAdd f.2)).comp
          (Finsupp.mapRange.addMonoidHom (FreeAddCommGroup.map (X.map f.1)))).comp
          (FreeAddCommGroup.lift fun p : X.obj c.1 × ℕ ↦
            Finsupp.single p.2 (FreeAddCommGroup.of p.1)) from by ext; simp))

/-- The generator of `(x, k)` corresponds to the coefficient `single k x`. -/
lemma prodNatCompFreeIso_hom_app_of (X : C ⥤ Type w) (c : TimesBNat C) (x : X.obj c.1) (k : ℕ) :
    (prodNatCompFreeIso X).hom.app c (FreeAddCommGroup.of (x, k)) =
      (Finsupp.single k (FreeAddCommGroup.of x) : ((ind C).obj (X ⋙ AddCommGrpCat.free)).obj c) :=
  FreeAddCommGroup.lift_apply_of _ _

/-- The coefficient `single k x` corresponds to the generator of `(x, k)`. -/
lemma prodNatCompFreeIso_inv_app_single (X : C ⥤ Type w) (c : TimesBNat C) (x : X.obj c.1)
    (k : ℕ) :
    (prodNatCompFreeIso X).inv.app c
        (Finsupp.single k (FreeAddCommGroup.of x) : ((ind C).obj (X ⋙ AddCommGrpCat.free)).obj c) =
      FreeAddCommGroup.of (x, k) := by
  rw [← prodNatCompFreeIso_hom_app_of]
  exact ConcreteCategory.congr_hom ((prodNatCompFreeIso X).hom_inv_id_app c) _

/-- Under `prodNatCompFreeIso`, the counit `indProj ℤ[X]` becomes the projection `X × ℕ ⟶ X`. -/
@[reassoc]
lemma prodNatCompFreeIso_hom_comp_indProj (X : C ⥤ Type w) :
    (prodNatCompFreeIso X).hom ≫ indProj (X ⋙ AddCommGrpCat.free) =
      whiskerRight (prodNatFst X) AddCommGrpCat.free :=
  NatTrans.ext (funext fun c ↦ AddCommGrpCat.hom_ext
    -- The components are homomorphisms out of a free abelian group; `show` states the identity on
    -- these underlying types, where it is checked on the generator of `(x, k)`, which goes to
    -- `single k x` and then to the generator of `x`.
    (show ((indProj (X ⋙ AddCommGrpCat.free)).app c).hom.comp
        (FreeAddCommGroup.lift fun p : X.obj c.1 × ℕ ↦
          Finsupp.single p.2 (FreeAddCommGroup.of p.1)) =
      FreeAddCommGroup.map fun p : X.obj c.1 × ℕ ↦ p.1 from by
      ext ⟨x, k⟩
      rw [AddMonoidHom.comp_apply]
      exact (congrArg ((indProj (X ⋙ AddCommGrpCat.free)).app c).hom
        (FreeAddCommGroup.lift_apply_of _ (x, k))).trans
        ((indProj_app_single _ c k _).trans (FreeAddCommGroup.map_of_apply _).symm)))

/-- A map `a : Y ⟶ proj ⋙ U` from a functor `Y : TimesBNat C ⥤ Type w` to a functor
`U : C ⥤ Type w`, read on `C × Bℕ` with `ℕ` acting trivially, is a *line* for the coefficients
`F : C ⥤ AddCommGrpCat` if restriction along `proj C` followed by pull-back along `ℤ[a]`,
`Extⁿ(ℤ[U], F) ⟶ Extⁿ(ℤ[Y], proj ⋙ F)`, is bijective for every `n`, the left side computed on `C`
and the right side on `C × Bℕ`. -/
def IsLineFor [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (TimesBNat C ⥤ AddCommGrpCat.{w})]
    (F : C ⥤ AddCommGrpCat.{w}) {Y : TimesBNat C ⥤ Type w} {U : C ⥤ Type w}
    (a : Y ⟶ proj C ⋙ U) : Prop :=
  IsExtComparisonBijective.{t, t'} (N := U ⋙ AddCommGrpCat.free) (proj C) (𝟙 (proj C ⋙ F))
    (whiskerRight a AddCommGrpCat.free)

/-- `a` is a line exactly when its comparison maps along `proj C` are bijective. -/
lemma isLineFor_iff [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    [HasExt.{t'} (TimesBNat C ⥤ AddCommGrpCat.{w})] (F : C ⥤ AddCommGrpCat.{w})
    {Y : TimesBNat C ⥤ Type w} {U : C ⥤ Type w} (a : Y ⟶ proj C ⋙ U) :
    IsLineFor.{t, t'} F a ↔ IsExtComparisonBijective.{t, t'} (N := U ⋙ AddCommGrpCat.free)
      (proj C) (𝟙 (proj C ⋙ F)) (whiskerRight a AddCommGrpCat.free) :=
  Iff.rfl

/-- **The projection `X × ℕ ⟶ X` is a line** for every coefficient functor. -/
theorem isLineFor_prodNatFst [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    [HasExt.{t'} (TimesBNat C ⥤ AddCommGrpCat.{w})] (F : C ⥤ AddCommGrpCat.{w})
    (X : C ⥤ Type w) : IsLineFor.{t, t'} F (prodNatFst X) := by
  -- The comparison along the projection is the one along `indProj ℤ[X]` (Shapiro's lemma)
  -- composed with the one along the isomorphism `ℤ[X × ℕ] ≅ ind ℤ[X]`.
  have h := (isExtComparisonBijective_indProj.{t, t'} (X ⋙ AddCommGrpCat.free) F).comp
    (isExtComparisonBijective_id_of_isIso.{t'} (𝟙 (proj C ⋙ F)) (prodNatCompFreeIso X).hom)
  -- Whiskering on the left by `𝟭` is the identity by definition.
  have hα : (prodNatCompFreeIso X).hom ≫
      (𝟭 (TimesBNat C)).whiskerLeft (indProj (X ⋙ AddCommGrpCat.free)) =
        whiskerRight (prodNatFst X) AddCommGrpCat.free :=
    prodNatCompFreeIso_hom_comp_indProj X
  rw [hα] at h
  -- `𝟭 ⋙ proj C` is `proj C` and `𝟙 ≫ 𝟙` is `𝟙` by definition; `rw` cannot rewrite them, since
  -- the composite functor occurs in the types of the coefficient maps.
  exact h

/-- **The acyclicity criterion for lines.** Let `a : Y ⟶ proj ⋙ U` with `U` corepresented by `A`.
Suppose that `ℤ[Y]` has a resolution `0 ⟶ P ⟶ P ⟶ ℤ[Y] ⟶ 0` by maps `f`, `g`, that `P` has no
higher cohomology with coefficients `proj ⋙ F`, and that pull-back along `f` is `γ - 1` for a
self-map `γ` of `Hom(P, proj ⋙ F)`. If the map `F(A) → Hom(P, proj ⋙ F)` sending `x` to the
degree-zero comparison value `ℤ[Y] ⟶ proj ⋙ F` of `x` precomposed with `g : P ⟶ ℤ[Y]`, and `γ`,
are Koszul-exact, then `a` is a line for `F`. -/
theorem IsLineFor.of_shortExact_koszulExact [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    [HasExt.{t'} (TimesBNat C ⥤ AddCommGrpCat.{w})] {F : C ⥤ AddCommGrpCat.{w}}
    {Y : TimesBNat C ⥤ Type w} {U : C ⥤ Type w} {A : C} (e : U.CorepresentableBy A)
    (a : Y ⟶ proj C ⋙ U)
    {P : TimesBNat C ⥤ AddCommGrpCat.{w}} {f : P ⟶ P} {g : P ⟶ Y ⋙ AddCommGrpCat.free}
    {hfg : f ≫ g = 0} (hS : (ShortComplex.mk f g hfg).ShortExact)
    (hP : ∀ n : ℕ, Subsingleton (Ext.{t'} P (proj C ⋙ F) (n + 1)))
    {γ : (P ⟶ proj C ⋙ F) → (P ⟶ proj C ⋙ F)} (hsub : ∀ h, f ≫ h = γ h - h)
    (hK : TauCeti.KoszulExact
      (fun x ↦ g ≫ e.extComparisonValueHom (proj C) (𝟙 (proj C ⋙ F)) a x) γ) :
    IsLineFor.{t, t'} F a := by
  have h := e.isExtComparisonBijective_of_shortExact_koszulExact (proj C) (𝟙 (proj C ⋙ F)) a hS
    hP hsub hK
  -- The associator of `proj C`, `U` and `AddCommGrpCat.free` has identity components.
  have hα : whiskerRight a AddCommGrpCat.free ≫ (associator (proj C) U AddCommGrpCat.free).hom =
      whiskerRight a AddCommGrpCat.free := by
    ext c : 2
    exact Category.comp_id _
  rw [hα] at h
  exact (isLineFor_iff F a).2 h

end TimesBNat

end CategoryTheory
