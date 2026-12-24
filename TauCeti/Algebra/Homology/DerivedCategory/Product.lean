/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import TauCeti.Algebra.Homology.HomotopyCategory.Product
public import TauCeti.Algebra.Homology.ShortComplex.Limit

/-!
# Products in the derived category

Let `C` be an abelian category in which products indexed by `J` exist and are exact. Then the
localization functor `DerivedCategory.Q` from cochain complexes to the derived category preserves
these products: a product in `D(C)` is represented by the degreewise product of complexes. Hence
`D(C)` has the products indexed by `J`, and the functors `DerivedCategory.singleFunctor C n`
placing an object in degree `n` preserve them.

The proof uses the calculus of fractions of `Q` (`DerivedCategory.left_fac`,
`DerivedCategory.right_fac`): a family of maps `Q X ⟶ Q (Y j)` is represented by roofs
`X ⟶ Y' j ⟵ Y j` whose backward maps are quasi-isomorphisms, and a product of quasi-isomorphisms
is a quasi-isomorphism when products are exact (`TauCeti.quasiIso_limMap`). A map of complexes
vanishes in the derived category exactly when it becomes null-homotopic after composing with a
quasi-isomorphism (`DerivedCategory.Q_map_eq_zero_iff`), and null-homotopies glue along products
(`TauCeti.Algebra.Homology.HomotopyCategory.Product`).

This is the input for the fact that `Ext` commutes with products in its second variable, see
`TauCeti.Algebra.Homology.DerivedCategory.Ext.Product`.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w' w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A map of complexes vanishes in the derived category if and only if it becomes null-homotopic
after composing with a quasi-isomorphism. -/
theorem Q_map_eq_zero_iff {X Y : CochainComplex C ℤ} (f : X ⟶ Y) :
    Q.map f = 0 ↔ ∃ (Z : CochainComplex C ℤ) (s : Y ⟶ Z) (_ : QuasiIso s),
      (HomotopyCategory.quotient C _).map (f ≫ s) = 0 := by
  have e (g : X ⟶ Y) : Q.map g = 0 ↔ Qh.map ((HomotopyCategory.quotient C _).map g) = 0 := by
    rw [← Preadditive.IsIso.comp_left_eq_zero
      ((quotientCompQhIso C).hom.app X),
      ← (quotientCompQhIso C).hom.naturality g, Preadditive.IsIso.comp_right_eq_zero,
      Functor.comp_map]
  rw [e, ← Qh.map_zero, MorphismProperty.map_eq_iff_postcomp Qh
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]
  constructor
  · rintro ⟨Z, s, hs, fac⟩
    obtain ⟨Z, rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
    obtain ⟨s, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective s
    refine ⟨Z, s, (HomotopyCategory.quotient_map_mem_quasiIso_iff s).1 hs, ?_⟩
    rw [Functor.map_comp, fac, zero_comp]
  · rintro ⟨Z, s, hs, fac⟩
    refine ⟨_, (HomotopyCategory.quotient _ _).map s,
      (HomotopyCategory.quotient_map_mem_quasiIso_iff s).2 hs, ?_⟩
    rw [← Functor.map_comp, fac, zero_comp]

/-- A map of complexes which is null-homotopic vanishes in the derived category. -/
theorem Q_map_eq_zero_of_quotient_map_eq_zero {X Y : CochainComplex C ℤ} {f : X ⟶ Y}
    (hf : (HomotopyCategory.quotient C _).map f = 0) : Q.map f = 0 :=
  (Q_map_eq_zero_iff f).2 ⟨Y, 𝟙 Y, inferInstance, by rw [Category.comp_id, hf]⟩

variable {J : Type w'} [HasLimitsOfShape (Discrete J) C] [HasExactLimitsOfShape (Discrete J) C]

/-- Maps into the derived-category image of a product of complexes: surjectivity. -/
private theorem surjective_comp_Q_map_limit_π (K : Discrete J ⥤ CochainComplex C ℤ)
    (X : CochainComplex C ℤ) :
    Function.Surjective fun (φ : Q.obj X ⟶ Q.obj (limit K)) (j : Discrete J) ↦
      φ ≫ Q.map (limit.π K j) := by
  intro φ
  choose Y' g s hs fac using fun j ↦ left_fac (φ j)
  let K' : Discrete J ⥤ CochainComplex C ℤ := Discrete.functor fun j ↦ Y' ⟨j⟩
  let σ : K ⟶ K' := Discrete.natTrans fun j ↦ s j
  have hσ : QuasiIso (limMap σ) := TauCeti.quasiIso_limMap σ fun j ↦
    (isIso_Q_map_iff_quasiIso (φ := s j)).1 (hs j)
  have : IsIso (Q.map (limMap σ)) := (isIso_Q_map_iff_quasiIso (φ := limMap σ)).2 hσ
  let G : X ⟶ limit K' := limit.lift K' (Cone.mk X (Discrete.natTrans fun j ↦ g j))
  refine ⟨Q.map G ≫ inv (Q.map (limMap σ)), funext fun j ↦ ?_⟩
  have h : inv (Q.map (limMap σ)) ≫ Q.map (limit.π K j) =
      Q.map (limit.π K' j) ≫ inv (Q.map (s j)) := by
    rw [IsIso.eq_comp_inv, Category.assoc, ← Q.map_comp, IsIso.inv_comp_eq, ← Q.map_comp,
      limMap_π]
    rfl
  dsimp only
  rw [Category.assoc, h, ← Category.assoc, ← Q.map_comp, limit.lift_π, fac j]
  rfl

/-- Maps into the derived-category image of a product of complexes: injectivity. -/
private theorem eq_zero_of_comp_Q_map_limit_π (K : Discrete J ⥤ CochainComplex C ℤ)
    {X : CochainComplex C ℤ} (φ : Q.obj X ⟶ Q.obj (limit K))
    (hφ : ∀ j, φ ≫ Q.map (limit.π K j) = 0) : φ = 0 := by
  obtain ⟨X', t, ht, g, rfl⟩ := right_fac φ
  have hg (j : Discrete J) : Q.map (g ≫ limit.π K j) = 0 := by
    rw [Q.map_comp, ← Preadditive.IsIso.comp_left_eq_zero (inv (Q.map t)), ← Category.assoc,
      hφ j]
  choose Z s hs fac using fun j ↦ (Q_map_eq_zero_iff _).1 (hg j)
  let K' : Discrete J ⥤ CochainComplex C ℤ := Discrete.functor fun j ↦ Z ⟨j⟩
  let σ : K ⟶ K' := Discrete.natTrans fun j ↦ s j
  have hσ : QuasiIso (limMap σ) := TauCeti.quasiIso_limMap σ fun j ↦ hs j
  have : IsIso (Q.map (limMap σ)) := (isIso_Q_map_iff_quasiIso (φ := limMap σ)).2 hσ
  have h0 : (HomotopyCategory.quotient C _).map (g ≫ limMap σ) = 0 :=
    (isLimitOfPreserves (HomotopyCategory.quotient C _) (limit.isLimit K')).hom_ext fun j ↦ by
      rw [Functor.mapCone_π_app, zero_comp, ← Functor.map_comp, Category.assoc, limit.cone_π,
        limMap_π,
        ← Category.assoc]
      exact fac j
  have h1 := Q_map_eq_zero_of_quotient_map_eq_zero h0
  rw [Q.map_comp, Preadditive.IsIso.comp_right_eq_zero] at h1
  rw [h1, comp_zero]

/-- **The derived category has the products of complexes.** If products indexed by `J` are
exact in `C`, the localization functor `Q` from complexes to the derived category preserves
them. -/
instance : PreservesLimitsOfShape (Discrete J) (Q : CochainComplex C ℤ ⥤ DerivedCategory C) where
  preservesLimit {K} := preservesLimit_of_preserves_limit_cone (limit.isLimit K) <|
    let e (T : DerivedCategory C) := Q.objObjPreimageIso T
    { lift t := (e t.pt).inv ≫ (surjective_comp_Q_map_limit_π K (Q.objPreimage t.pt)
        fun j ↦ (e t.pt).hom ≫ t.π.app j).choose
      fac t j := by
        have := congrFun (surjective_comp_Q_map_limit_π K (Q.objPreimage t.pt)
          fun j ↦ (e t.pt).hom ≫ t.π.app j).choose_spec j
        simp only [Functor.mapCone_π_app, limit.cone_π, Category.assoc] at this ⊢
        rw [this, Iso.inv_hom_id_assoc]
      uniq t m hm := by
        rw [Iso.eq_inv_comp, ← sub_eq_zero]
        refine eq_zero_of_comp_Q_map_limit_π K _ fun j ↦ ?_
        have := congrFun (surjective_comp_Q_map_limit_π K (Q.objPreimage t.pt)
          fun j ↦ (e t.pt).hom ≫ t.π.app j).choose_spec j
        simp only [Functor.mapCone_π_app, limit.cone_π] at hm this
        rw [Preadditive.sub_comp, Category.assoc, hm j, this, sub_self] }


/-- The derived category has the products which exist in `C`, when they are exact. -/
instance : HasLimitsOfShape (Discrete J) (DerivedCategory C) where
  has_limit G := by
    let K : Discrete J ⥤ CochainComplex C ℤ := Discrete.functor fun j ↦ Q.objPreimage (G.obj ⟨j⟩)
    have : HasLimit (K ⋙ Q) := ⟨⟨⟨_, isLimitOfPreserves Q (limit.isLimit K)⟩⟩⟩
    exact hasLimit_of_iso (Discrete.natIso fun j ↦ Q.objObjPreimageIso (G.obj j) : K ⋙ Q ≅ G)

/-- The functor placing an object of `C` in degree `n` preserves the products of `C`, when they
are exact. -/
instance (n : ℤ) : PreservesLimitsOfShape (Discrete J) (singleFunctor C n) :=
  preservesLimitsOfShape_of_natIso (singleFunctorIsoCompQ C n).symm

end DerivedCategory
