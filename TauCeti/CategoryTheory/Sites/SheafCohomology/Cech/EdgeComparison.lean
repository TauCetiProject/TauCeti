/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.Products
public import TauCeti.Algebra.Homology.TotalComplex.UpNat.ModuleCat
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Coefficients
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Exact
import TauCeti.Algebra.Homology.ShortComplex.Limit

/-!
# Čech cohomology from a resolution acyclic for the family

Let `U : ι → C` be a family of objects in a category with finite products and a terminal object
`T`, let `F` be a presheaf and `K` a presheaf of cochain complexes with an augmentation
`ε : F ⟶ K⁰`. The Čech complex of `K` is a first-quadrant bicomplex with terms `Čᵖ(U, Kᵠ)`, and its
total complex has the differential `δ + (-1)ᵖ d`. It receives two edge maps:

* a section of `Kⁿ` over `T` restricts to the members of the family, which gives an element of the
  column `p = 0` (`cechAugmentation₀`, `HomologicalComplex₂.totalCoaugmentation`);
* a Čech cochain of `F` of degree `n` gives through `ε` an element of the row `q = 0`
  (`cechRowCoaugmentation`, `HomologicalComplex₂.totalRowCoaugmentation`).

With this sign of the total differential both are cochain maps without further signs. If every `Kᵠ`
is acyclic for `U`, the first is a quasi-isomorphism, and if `0 ⟶ F ⟶ K⁰ ⟶ K¹ ⟶ ⋯` is exact at every
finite product of members of `U`, the second is one. So the cohomology of the complex `K(T)` is the
Čech cohomology of `F` for the family (`homologyIsoHomologyCechComplex`). The two hypotheses are of
different kinds: the statement about the first edge holds in any abelian category `A` with products,
while the one about the second also needs the products indexed by `Fin (n + 1) → ι` to be exact in
`A` for every `n`, since a product of quasi-isomorphisms need not be one otherwise. This holds for
modules over a ring, and for finite families in any abelian category. No exactness of the
resolution at `T` is assumed; it would force `F` itself to be acyclic for `U`
(`quasiIso_cechAugmentation_of_resolution`).

For a good cover `U` of a manifold, the sheaf `F` of locally constant real functions and the complex
`K` of sheaves of differential forms, this is the Čech–de Rham isomorphism, for which the
hypothesis on `K` comes from partitions of unity and the one on `ε` from the Poincaré lemma. For
coefficients in modules, the comparison is given by the classical zigzags of cochains
(`homologyIsoHomologyCechComplex_succ_hom_apply_eq_iff`).

The total complex is the one indexed by `ℕ`, as `K` is. The total Čech complex
`cechTotalComplexFunctor` of a complex of presheaves indexed by `ℤ`, used for hypercohomology,
extends the Čech direction by zero instead.

## Main definitions and results

* `TauCeti.CategoryTheory.cechRowCoaugmentation`: the edge map from the Čech complex of `F` to the
  row `q = 0` of the Čech bicomplex of `K`.
* `cechRowCoaugmentation_comp_flipXIso_inv_comp_cechComplexFunctorMap_app`, in the same namespace:
  under the identification of this row with the Čech complex of `K⁰`, it is induced by `F ⟶ K⁰`.
* `rowCoaugmentation_cechAugmentation₀_comp_cechComplexFunctorMapIso_hom_app`,
  `rowCoaugmentation_cechRowCoaugmentation`, in the same namespace: in each degree the two edge maps
  are the Čech augmentation of `Kᵠ` and the product of the maps `ε`.
* `TauCeti.CategoryTheory.quasiIso_totalCoaugmentation_cechAugmentation₀`,
  `TauCeti.CategoryTheory.quasiIso_totalRowCoaugmentation_cechRowCoaugmentation`: the two edge maps
  to the total complex are quasi-isomorphisms.
* `TauCeti.CategoryTheory.homologyIsoHomologyCechComplex`: the cohomology of `K(T)` is the Čech
  cohomology of `F`.
* `TauCeti.CategoryTheory.homologyIsoHomologyCechComplex_hom_naturality`,
  `TauCeti.CategoryTheory.homologyIsoHomologyCechComplex_hom_comp_homologyMap_cechComplexMap`:
  it is natural in the resolution and compatible with refinement.
* `TauCeti.CategoryTheory.homologyIsoHomologyCechComplex_zero_hom_apply_eq_iff`,
  `TauCeti.CategoryTheory.homologyIsoHomologyCechComplex_succ_hom_apply_eq_iff`: its description on
  cocycles by zigzags.

## References

* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer, 1982, Theorem 8.9 (the comparison) and Section 9 (its description by zigzags).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex₂

universe w v v' u u'

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  {A : Type u'} [Category.{v'} A] {ι κ : Type w}

section Preadditive

variable [Preadditive A] [HasZeroObject A] [HasProducts.{w} A] (U : ι → C)

/-! ### The row edge -/

section Row

variable {F : Cᵒᵖ ⥤ A} {K : Cᵒᵖ ⥤ CochainComplex A ℕ} (ε : F ⋙ CochainComplex.single₀ A ⟶ K)

/-- The edge map from the Čech complex of a presheaf `F` to the row `0` of the Čech bicomplex of a
presheaf of complexes `K`, induced by an augmentation `ε` of `K` by `F`. It applies `F ⟶ K⁰` to
each factor of a Čech cochain (`cechRowCoaugmentation_f_π`). -/
def cechRowCoaugmentation :
    (cechComplexFunctor U).obj F ⟶
      HomologicalComplex.X (HomologicalComplex₂.flip ((cechComplexFunctor U).obj K)) 0 :=
  (cechComplexFunctor U).map ε.augmentationι ≫
    (cechComplexFunctorMapIso U (HomologicalComplex.eval A (ComplexShape.up ℕ) 0)).inv.app K ≫
      (flipXIso ((cechComplexFunctor U).obj K) 0).hom

/-- Under the identification of the row `0` of the Čech bicomplex of `K` with the Čech complex of
`K⁰`, the row edge map is the map of Čech complexes induced by `F ⟶ K⁰`. -/
@[reassoc (attr := simp)]
lemma cechRowCoaugmentation_comp_flipXIso_inv_comp_cechComplexFunctorMap_app :
    cechRowCoaugmentation U ε ≫ (flipXIso ((cechComplexFunctor U).obj K) 0).inv ≫
        (cechComplexFunctorMap U (HomologicalComplex.eval A (ComplexShape.up ℕ) 0)).app K =
      (cechComplexFunctor U).map ε.augmentationι := by
  rw [← cechComplexFunctorMapIso_hom]
  simp [cechRowCoaugmentation, -cechComplexFunctorMapIso_hom]

/-- The factors of the row edge map: on the factor indexed by `a` it is the map `F ⟶ K⁰` over
`U (a 0) × ⋯ × U (a p)`. -/
@[reassoc]
lemma cechRowCoaugmentation_f_π (p : ℕ) (a : Fin (p + 1) → ι) :
    (cechRowCoaugmentation U ε).f p ≫
        (Pi.π (fun a : Fin (p + 1) → ι ↦ K.obj (op (∏ᶜ fun j ↦ U (a j)))) a).f 0 =
      Pi.π (fun a : Fin (p + 1) → ι ↦ F.obj (op (∏ᶜ fun j ↦ U (a j)))) a ≫
        ε.augmentationι.app _ := by
  let G := HomologicalComplex.eval A (ComplexShape.up ℕ) 0
  have h : (cechRowCoaugmentation U ε).f p ≫ ((cechComplexFunctorMap U G).app K).f p =
      ((cechComplexFunctor U).map ε.augmentationι).f p := by
    rw [← cechRowCoaugmentation_comp_flipXIso_inv_comp_cechComplexFunctorMap_app,
      HomologicalComplex.comp_f, HomologicalComplex.comp_f, flipXIso_inv_f]
    -- the terms of the row are those of the columns by definition, as in `flipXIso_inv_f`
    exact _ ≫= (Category.id_comp _).symm
  -- the factors of the Čech terms are only defeq to the products they are projected from, so the
  -- steps are composed as terms rather than rewrites
  exact (_ ≫= (cechComplexFunctorMap_app_f_π U G K p a).symm).trans <|
    (Category.assoc _ _ _).symm.trans <| (h =≫ _).trans <|
      cechComplexFunctor_map_f_π U F ε.augmentationι p a

/-- The row edge map lands in the kernel of the differential of `K`. -/
@[reassoc (attr := simp)]
lemma cechRowCoaugmentation_comp_d :
    cechRowCoaugmentation U ε ≫
      HomologicalComplex.d (HomologicalComplex₂.flip ((cechComplexFunctor U).obj K)) 0 1 = 0 := by
  let G (q : ℕ) := HomologicalComplex.eval A (ComplexShape.up ℕ) q
  let τ : G 0 ⟶ G 1 := HomologicalComplex.dNatTrans A (ComplexShape.up ℕ) 0 1
  have hτ : ε.augmentationι ≫ Functor.whiskerLeft K τ = 0 := by
    ext Y
    simp [τ, NatTrans.augmentationι_app]
  -- the comparison of coefficients is natural in the functor, here for the differential `G 0 ⟶ G 1`
  have h : (cechComplexFunctorMapIso U (G 0)).inv.app K ≫
      (NatTrans.mapHomologicalComplex τ _).app ((cechComplexFunctor U).obj K) =
        (cechComplexFunctor U).map (Functor.whiskerLeft K τ) ≫
          (cechComplexFunctorMapIso U (G 1)).inv.app K := by
    have := cechComplexFunctorMap_app_natTrans U (G 0) τ K
    rw [← cechComplexFunctorMapIso_hom, ← cechComplexFunctorMapIso_hom] at this
    have sq : CommSq ((cechComplexFunctorMapIso U (G 0)).app K).hom
      ((NatTrans.mapHomologicalComplex τ _).app ((cechComplexFunctor U).obj K))
      ((cechComplexFunctor U).map (Functor.whiskerLeft K τ))
      ((cechComplexFunctorMapIso U (G 1)).app K).hom := ⟨this.symm⟩
    exact sq.horiz_inv.w
  simp only [cechRowCoaugmentation, Category.assoc, flipXIso_hom_comp_flip_d]
  rw [reassoc_of% h, ← Functor.map_comp_assoc, hτ, Functor.map_zero, zero_comp]

variable {U} in
/-- The row edge maps are compatible with the maps of Čech complexes induced by a morphism of
families. -/
@[reassoc]
lemma cechRowCoaugmentation_comp_cechComplexMap {V : κ → C}
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    cechRowCoaugmentation V ε ≫ ((flipFunctor A _ _).map (cechComplexMap K φ)).f 0 =
      cechComplexMap F φ ≫ cechRowCoaugmentation U ε := by
  simp only [cechRowCoaugmentation, Category.assoc, flipXIso_hom_naturality,
    ← cechComplexMap_comp_cechComplexFunctorMapIso_inv_app_assoc]
  rw [reassoc_of% cechComplexMap_naturality]

/-- The row edge map is natural in the augmented presheaf of complexes. -/
@[reassoc]
lemma cechRowCoaugmentation_naturality {F' : Cᵒᵖ ⥤ A} {K' : Cᵒᵖ ⥤ CochainComplex A ℕ}
    (ε' : F' ⋙ CochainComplex.single₀ A ⟶ K') (f : F ⟶ F') (α : K ⟶ K')
    (h : ε ≫ α = Functor.whiskerRight f (CochainComplex.single₀ A) ≫ ε') :
    cechRowCoaugmentation U ε ≫ ((flipFunctor A _ _).map ((cechComplexFunctor U).map α)).f 0 =
      (cechComplexFunctor U).map f ≫ cechRowCoaugmentation U ε' := by
  let G := HomologicalComplex.eval A (ComplexShape.up ℕ) 0
  have hα : ε.augmentationι ≫ Functor.whiskerRight α G = f ≫ ε'.augmentationι := by
    ext Y
    have := congrArg (fun β ↦ (β.app Y).f 0) h
    simp only [NatTrans.comp_app, HomologicalComplex.comp_f] at this
    simp [G, this]
  have h' := (cechComplexFunctorMapIso U G).inv.naturality α
  simp only [Functor.comp_map, Functor.whiskeringRight_obj_map] at h'
  simp only [cechRowCoaugmentation, Category.assoc, flipXIso_hom_naturality]
  rw [← reassoc_of% h', ← Functor.map_comp_assoc, hα, Functor.map_comp_assoc]

/-- The row edge map in Čech degree `p` is `ε`: the coaugmentation of the column `Čᵖ(U, K)` of the
Čech bicomplex induced by the row edge map is the product of the maps `F ⟶ K` over the products of
`p + 1` members of `U`, where the source, a product of single complexes, is identified with the
single complex on `Čᵖ(U, F)`. -/
lemma rowCoaugmentation_cechRowCoaugmentation (p : ℕ) :
    rowCoaugmentation (HomologicalComplex₂.flip ((cechComplexFunctor U).obj K))
        (cechRowCoaugmentation U ε) (cechRowCoaugmentation_comp_d U ε) p =
      ((cechComplexFunctorMapIso U (CochainComplex.single₀ A)).hom.app F).f p ≫
        ((cechComplexFunctor U).map ε).f p := by
  let S := CochainComplex.single₀ A
  refine HomologicalComplex.from_single_hom_ext (HomologicalComplex.piX_hom_ext
    (fun a : Fin (p + 1) → ι ↦ K.obj (op (∏ᶜ fun j ↦ U (a j)))) fun a ↦ ?_)
  have h₁ := cechComplexFunctor_map_f_π U _ ε p a
  have h₂ := cechComplexFunctorMap_app_f_π U S F p a
  have h₃ : (((cechComplexFunctorMap U S).app F).f p ≫ ((cechComplexFunctor U).map ε).f p) ≫
      Pi.π (fun a : Fin (p + 1) → ι ↦ K.obj (op (∏ᶜ fun j ↦ U (a j)))) a =
        S.map (Pi.π (fun a : Fin (p + 1) → ι ↦ F.obj (op (∏ᶜ fun j ↦ U (a j)))) a) ≫
          ε.app _ :=
    -- composed as terms for the same reason as in `cechRowCoaugmentation_f_π`
    (Category.assoc _ _ _).trans <| (_ ≫= h₁).trans <| (Category.assoc _ _ _).symm.trans <|
      h₂ =≫ _
  rw [rowCoaugmentation_f_zero, cechComplexFunctorMapIso_hom]
  refine (cechRowCoaugmentation_f_π U ε p a).trans <|
    Eq.trans ?_ (congrArg (fun f ↦ f.f 0) h₃).symm
  simp only [S, NatTrans.augmentationι_app, HomologicalComplex.comp_f,
    CochainComplex.single₀_map_f_zero, CochainComplex.single₀ObjXSelf, Iso.refl_inv]
  -- the identity is that of `((CochainComplex.single₀ A).obj Y).X 0`, which is `Y` by definition
  exact _ ≫= Category.id_comp _

end Row

/-! ### The column edge -/

/-- The column edge map in internal degree `q` is the Čech augmentation of `Kᵠ`: the coaugmentation
of the row `q` of the Čech bicomplex of `K` induced by `cechAugmentation₀ U hT K` is
`cechAugmentation U hT Kᵠ`, where the row `q` is identified with the Čech complex of `Kᵠ`. -/
@[reassoc]
lemma rowCoaugmentation_cechAugmentation₀_comp_cechComplexFunctorMapIso_hom_app
    (K : Cᵒᵖ ⥤ CochainComplex A ℕ) {T : C} (hT : IsTerminal T) (q : ℕ) :
    rowCoaugmentation ((cechComplexFunctor U).obj K) (cechAugmentation₀ U hT K)
        (cechAugmentation₀_comp_d U hT K) q ≫
        (cechComplexFunctorMapIso U (HomologicalComplex.eval A (ComplexShape.up ℕ) q)).hom.app K =
      cechAugmentation U hT (K ⋙ HomologicalComplex.eval A (ComplexShape.up ℕ) q) := by
  refine HomologicalComplex.from_single_hom_ext ?_
  -- the isomorphism in `cechAugmentation₀_def` is the identity of `K(T)` by definition
  have h₀ : (cechAugmentation₀ U hT K).f q = ((cechAugmentation U hT K).f 0).f q :=
    congrArg (fun f ↦ f.f q) ((cechAugmentation₀_def U hT K).trans (Category.id_comp _))
  rw [HomologicalComplex.comp_f, rowCoaugmentation_f_zero, h₀, ← HomologicalComplex.eval_map,
    cechComplexFunctorMapIso_hom]
  exact map_cechAugmentation_f_zero_comp_cechComplexFunctorMap U
    (HomologicalComplex.eval A (ComplexShape.up ℕ) q) hT K

end Preadditive

section Abelian

variable [Abelian A] [HasProducts.{w} A] (U : ι → C) {F : Cᵒᵖ ⥤ A}
  {K : Cᵒᵖ ⥤ CochainComplex A ℕ} (ε : F ⋙ CochainComplex.single₀ A ⟶ K)

section Column

variable (K) {T : C} (hT : IsTerminal T)

/-- **The column edge map is a quasi-isomorphism for acyclic coefficients.** If each term `Kᵠ` of a
presheaf of complexes is acyclic for the family `U`, restriction to the members of `U` is a
quasi-isomorphism from `K(T)` to the total complex of the Čech bicomplex of `K`. -/
theorem quasiIso_totalCoaugmentation_cechAugmentation₀
    (hK : ∀ q, QuasiIso (cechAugmentation U hT (K ⋙ HomologicalComplex.eval A _ q))) :
    QuasiIso (totalCoaugmentation ((cechComplexFunctor U).obj K) (cechAugmentation₀ U hT K)
      (cechAugmentation₀_comp_d U hT K)) := by
  refine quasiIso_totalCoaugmentation _ _ _ fun q ↦ ?_
  have := hK q
  rw [← rowCoaugmentation_cechAugmentation₀_comp_cechComplexFunctorMapIso_hom_app] at this
  exact (quasiIso_iff_comp_right _ ((cechComplexFunctorMapIso U _).hom.app K)).1 this

end Column

variable [∀ n : ℕ, HasExactLimitsOfShape (Discrete (Fin (n + 1) → ι)) A]

/-- **The row edge map is a quasi-isomorphism for a resolution.** If the augmentation `ε` of `K` by
`F` is a quasi-isomorphism at every finite product of members of `U`, it induces a
quasi-isomorphism from the Čech complex of `F` to the total complex of the Čech bicomplex of `K`,
as products of the Čech shapes are exact. -/
theorem quasiIso_totalRowCoaugmentation_cechRowCoaugmentation
    (hε : ∀ (n : ℕ) (a : Fin (n + 1) → ι), QuasiIso (ε.app (op (∏ᶜ fun j ↦ U (a j))))) :
    QuasiIso (totalRowCoaugmentation ((cechComplexFunctor U).obj K) (cechRowCoaugmentation U ε)
      (cechRowCoaugmentation_comp_d U ε)) := by
  refine quasiIso_totalRowCoaugmentation _ _ _ fun p ↦ ?_
  have hp : QuasiIso (((cechComplexFunctor U).map ε).f p) := by
    rw [cechComplexFunctor_map_f]
    exact TauCeti.quasiIso_pi_map _ fun a ↦ hε p a
  rw [rowCoaugmentation_cechRowCoaugmentation]
  infer_instance

/-! ### The comparison -/

section Comparison

variable {T : C} (hT : IsTerminal T)
  (hK : ∀ q, QuasiIso (cechAugmentation U hT (K ⋙ HomologicalComplex.eval A _ q)))
  (hε : ∀ (n : ℕ) (a : Fin (n + 1) → ι), QuasiIso (ε.app (op (∏ᶜ fun j ↦ U (a j)))))

/-- **Čech cohomology from a resolution acyclic for the family.** Let the coefficient category `A`
be abelian, with exact products indexed by `Fin (n + 1) → ι` for every `n`. Let `ε` be an
augmentation of the presheaf of complexes `K` by the presheaf `F` which is a quasi-isomorphism at
every finite product of members of `U`, and suppose each `Kᵠ` is acyclic for `U`. Then the
cohomology of the complex `K(T)` over the terminal object is the Čech cohomology of `F` for `U`.
Classes correspond when they have the same image in the cohomology of the total complex of the Čech
bicomplex of `K` (`homologyIsoHomologyCechComplex_hom_comp_homologyMap`). -/
def homologyIsoHomologyCechComplex (n : ℕ) :
    (K.obj (op T)).homology n ≅ ((cechComplexFunctor U).obj F).homology n :=
  letI := quasiIso_totalCoaugmentation_cechAugmentation₀ U K hT hK
  letI := quasiIso_totalRowCoaugmentation_cechRowCoaugmentation U ε hε
  edgeHomologyIso ((cechComplexFunctor U).obj K) (cechAugmentation₀ U hT K)
    (cechAugmentation₀_comp_d U hT K) (cechRowCoaugmentation U ε)
    (cechRowCoaugmentation_comp_d U ε) n

/-- The comparison `homologyIsoHomologyCechComplex` is characterised by the two edge maps to the
total complex of the Čech bicomplex. -/
@[reassoc (attr := simp)]
lemma homologyIsoHomologyCechComplex_hom_comp_homologyMap (n : ℕ) :
    (homologyIsoHomologyCechComplex U ε hT hK hε n).hom ≫
        HomologicalComplex.homologyMap (totalRowCoaugmentation ((cechComplexFunctor U).obj K)
          (cechRowCoaugmentation U ε) (cechRowCoaugmentation_comp_d U ε)) n =
      HomologicalComplex.homologyMap (totalCoaugmentation ((cechComplexFunctor U).obj K)
        (cechAugmentation₀ U hT K) (cechAugmentation₀_comp_d U hT K)) n := by
  have := quasiIso_totalCoaugmentation_cechAugmentation₀ U K hT hK
  have := quasiIso_totalRowCoaugmentation_cechRowCoaugmentation U ε hε
  exact edgeHomologyIso_hom_comp_homologyMap ..

/-- The inverse of `homologyIsoHomologyCechComplex` is characterised by the two edge maps to the
total complex of the Čech bicomplex. -/
@[reassoc (attr := simp)]
lemma homologyIsoHomologyCechComplex_inv_comp_homologyMap (n : ℕ) :
    (homologyIsoHomologyCechComplex U ε hT hK hε n).inv ≫
        HomologicalComplex.homologyMap (totalCoaugmentation ((cechComplexFunctor U).obj K)
          (cechAugmentation₀ U hT K) (cechAugmentation₀_comp_d U hT K)) n =
      HomologicalComplex.homologyMap (totalRowCoaugmentation ((cechComplexFunctor U).obj K)
        (cechRowCoaugmentation U ε) (cechRowCoaugmentation_comp_d U ε)) n := by
  rw [Iso.inv_comp_eq, homologyIsoHomologyCechComplex_hom_comp_homologyMap]

/-- **The comparison is natural in the resolution**: it commutes with the maps induced by a morphism
`f` of presheaves and a morphism `α` of presheaves of complexes compatible with the
augmentations. -/
@[reassoc]
theorem homologyIsoHomologyCechComplex_hom_naturality {F' : Cᵒᵖ ⥤ A}
    {K' : Cᵒᵖ ⥤ CochainComplex A ℕ} (ε' : F' ⋙ CochainComplex.single₀ A ⟶ K')
    (hK' : ∀ q, QuasiIso (cechAugmentation U hT (K' ⋙ HomologicalComplex.eval A _ q)))
    (hε' : ∀ (n : ℕ) (a : Fin (n + 1) → ι), QuasiIso (ε'.app (op (∏ᶜ fun j ↦ U (a j)))))
    (f : F ⟶ F') (α : K ⟶ K')
    (h : ε ≫ α = Functor.whiskerRight f (CochainComplex.single₀ A) ≫ ε') (n : ℕ) :
    HomologicalComplex.homologyMap (α.app (op T)) n ≫
        (homologyIsoHomologyCechComplex U ε' hT hK' hε' n).hom =
      (homologyIsoHomologyCechComplex U ε hT hK hε n).hom ≫
        HomologicalComplex.homologyMap ((cechComplexFunctor U).map f) n := by
  have := quasiIso_totalCoaugmentation_cechAugmentation₀ U K hT hK
  have := quasiIso_totalRowCoaugmentation_cechRowCoaugmentation U ε hε
  have := quasiIso_totalCoaugmentation_cechAugmentation₀ U K' hT hK'
  have := quasiIso_totalRowCoaugmentation_cechRowCoaugmentation U ε' hε'
  exact edgeHomologyIso_hom_naturality _ _ _ _ _ n _ _ _ _ ((cechComplexFunctor U).map α) _ _
    (augmentation₀_naturality U hT K α) (cechRowCoaugmentation_naturality U ε ε' f α h)

variable {U} in
/-- **The comparison is compatible with refinement**: for a morphism from the family `U` to a family
`V`, the comparison for `V` followed by the refinement map of Čech cohomology is the comparison
for `U`. -/
@[reassoc (attr := simp)]
theorem homologyIsoHomologyCechComplex_hom_comp_homologyMap_cechComplexMap {V : κ → C}
    [∀ n : ℕ, HasExactLimitsOfShape (Discrete (Fin (n + 1) → κ)) A]
    (hKV : ∀ q, QuasiIso (cechAugmentation V hT (K ⋙ HomologicalComplex.eval A _ q)))
    (hεV : ∀ (n : ℕ) (a : Fin (n + 1) → κ), QuasiIso (ε.app (op (∏ᶜ fun j ↦ V (a j)))))
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) (n : ℕ) :
    (homologyIsoHomologyCechComplex V ε hT hKV hεV n).hom ≫
        HomologicalComplex.homologyMap (cechComplexMap F φ) n =
      (homologyIsoHomologyCechComplex U ε hT hK hε n).hom := by
  have := quasiIso_totalCoaugmentation_cechAugmentation₀ U K hT hK
  have := quasiIso_totalRowCoaugmentation_cechRowCoaugmentation U ε hε
  have := quasiIso_totalCoaugmentation_cechAugmentation₀ V K hT hKV
  have := quasiIso_totalRowCoaugmentation_cechRowCoaugmentation V ε hεV
  have h := edgeHomologyIso_hom_naturality _ _ (cechAugmentation₀_comp_d V hT K) _
    (cechRowCoaugmentation_comp_d V ε) n _ (cechAugmentation₀_comp_d U hT K) _
    (cechRowCoaugmentation_comp_d U ε) (cechComplexMap K φ) (𝟙 _) _
    ((cechAugmentation₀_comp_cechComplexMap U hT K φ).trans (Category.id_comp _).symm)
    (cechRowCoaugmentation_comp_cechComplexMap ε φ)
  rw [HomologicalComplex.homologyMap_id, Category.id_comp] at h
  exact h.symm

end Comparison

end Abelian

/-! ### Zigzags -/

section ModuleCat

variable {R : Type*} [Ring R] [HasProducts.{w} (ModuleCat.{v'} R)] (U : ι → C)
  [∀ n : ℕ, HasExactLimitsOfShape (Discrete (Fin (n + 1) → ι)) (ModuleCat.{v'} R)]
  {F : Cᵒᵖ ⥤ ModuleCat.{v'} R} {K : Cᵒᵖ ⥤ CochainComplex (ModuleCat.{v'} R) ℕ}
  (ε : F ⋙ CochainComplex.single₀ (ModuleCat.{v'} R) ⟶ K) {T : C} (hT : IsTerminal T)
  (hK : ∀ q, QuasiIso (cechAugmentation U hT (K ⋙ HomologicalComplex.eval _ _ q)))
  (hε : ∀ (n : ℕ) (a : Fin (n + 1) → ι), QuasiIso (ε.app (op (∏ᶜ fun j ↦ U (a j)))))

/-- **The comparison in degree `0`**: the class of a cocycle `e` of `K(T)` corresponds to that of a
Čech cocycle `b` of `F` exactly when the restrictions of `e` to the members of `U` are the images
of `b`. -/
theorem homologyIsoHomologyCechComplex_zero_hom_apply_eq_iff {e : (K.obj (op T)).X 0}
    {x : (K.obj (op T)).homology 0} (hx : (e, x) ∈ (K.obj (op T)).moduleCatClassGraph 0)
    {b : ((cechComplexFunctor U).obj F).X 0} {y : ((cechComplexFunctor U).obj F).homology 0}
    (hy : (b, y) ∈ ((cechComplexFunctor U).obj F).moduleCatClassGraph 0) :
    (homologyIsoHomologyCechComplex U ε hT hK hε 0).hom x = y ↔
      (cechAugmentation₀ U hT K).f 0 e = (cechRowCoaugmentation U ε).f 0 b := by
  have := quasiIso_totalCoaugmentation_cechAugmentation₀ U K hT hK
  have := quasiIso_totalRowCoaugmentation_cechRowCoaugmentation U ε hε
  exact edgeHomologyIso_zero_hom_apply_eq_iff hx hy

/-- **The zigzag formula for the comparison.** The class of a cocycle `e` of `K(T)` of degree
`n + 1` corresponds to that of a Čech cocycle `b` of `F` exactly when there are Čech cochains
`z p q ∈ Čᵖ(U, Kᵠ)`, for `p + q = n`, such that the restriction of `e` to the members of `U` is
`d (z 0 n)`, `δ (z p (q + 1)) = (-1)ᵖ d (z (p + 1) q)` for `p + q + 1 = n`, and the image of `b`
in `K⁰` is `-δ (z n 0)`. -/
theorem homologyIsoHomologyCechComplex_succ_hom_apply_eq_iff {n : ℕ}
    {e : (K.obj (op T)).X (n + 1)} {x : (K.obj (op T)).homology (n + 1)}
    (hx : (e, x) ∈ (K.obj (op T)).moduleCatClassGraph (n + 1))
    {b : ((cechComplexFunctor U).obj F).X (n + 1)}
    {y : ((cechComplexFunctor U).obj F).homology (n + 1)}
    (hy : (b, y) ∈ ((cechComplexFunctor U).obj F).moduleCatClassGraph (n + 1)) :
    (homologyIsoHomologyCechComplex U ε hT hK hε (n + 1)).hom x = y ↔
      ∃ z : ∀ p q, (((cechComplexFunctor U).obj K).X p).X q,
        (cechAugmentation₀ U hT K).f (n + 1) e =
          (((cechComplexFunctor U).obj K).X 0).d n (n + 1) (z 0 n) ∧
        (∀ p q, p + q + 1 = n → (((cechComplexFunctor U).obj K).d p (p + 1)).f (q + 1)
          (z p (q + 1)) = (-1 : ℤ) ^ p • (((cechComplexFunctor U).obj K).X (p + 1)).d q (q + 1)
            (z (p + 1) q)) ∧
        (cechRowCoaugmentation U ε).f (n + 1) b =
          -(((cechComplexFunctor U).obj K).d n (n + 1)).f 0 (z n 0) := by
  have := quasiIso_totalCoaugmentation_cechAugmentation₀ U K hT hK
  have := quasiIso_totalRowCoaugmentation_cechRowCoaugmentation U ε hε
  exact edgeHomologyIso_succ_hom_apply_eq_iff hx hy

end ModuleCat

end TauCeti.CategoryTheory
