/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Power

/-!
# Homomorphisms out of a line bundle and tensor products

Let `L` be a line bundle on a scheme `X` and `w : L ⊗ M ≅ D` an isomorphism of `𝒪_X`-modules.
Tensoring twice with `L` is an equivalence, so there is exactly one isomorphism
`𝓗om(L, M) ≅ L^{-2} ⊗ D` which, after contracting `L^{-2}` with two factors `L`, becomes
`l ⊗ l' ⊗ φ ↦ w(l ⊗ φ(l'))`. This defines it on all of `X` without local frames.

## Main declarations

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorZPowNegTwoContraction`: the contraction
  `L ⊗ (L ⊗ (L^{-2} ⊗ D)) ≅ D`, computed on sections by
  `tensorZPowNegTwoContraction_hom_app_tmulRight` and natural in `D` by
  `tensorZPowNegTwoContraction_naturality`;
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.ihomIsoOfTensorIso`: the isomorphism
  `𝓗om(L, M) ≅ L^{-2} ⊗ D` attached to `w : L ⊗ M ≅ D`, characterized by
  `ihomIsoOfTensorIso_hom_contraction` and `eq_ihomIsoOfTensorIso_hom` and computed on sections by
  `contraction_app_ihomIsoOfTensorIso_hom_app` and, for the inverse,
  `hom_app_ev_app_ihomIsoOfTensorIso_inv_app`; `ihomIsoOfTensorIso_trans` changes `D` along an
  isomorphism.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}}

/-- Contraction of two factors `L` with `L^{-2}`, one at a time. -/
def tensorZPowNegTwoContraction (L : InvertibleSheaf X) (D : X.Modules) :
    L.obj ⊗ (L.obj ⊗ ((L.tensorZPow (-2)).obj ⊗ D)) ≅ D :=
  whiskerLeftIso L.obj ((α_ _ _ _).symm ≪≫
    whiskerRightIso ((SheafOfModules.isInvertible X).ι.mapIso
      (tensorZPowSuccIso L (-2) ≪≫ eqToIso (congrArg L.tensorZPow (by decide)))) D) ≪≫
    (α_ L.obj (L.tensorZPow (-1)).obj D).symm ≪≫
      whiskerRightIso ((SheafOfModules.isInvertible X).ι.mapIso (tensorZPowSuccIso L (-1) ≪≫
        eqToIso ((congrArg L.tensorZPow (by decide)).trans L.tensorZPow_zero))) D ≪≫ λ_ D

/-- The contraction evaluates `L` against its dual twice: the inner factor `L` against the first
dual factor of `L^{-2} = L⁻¹ ⊗ (L⁻¹ ⊗ 𝒪_X)`, then the outer factor `L` against the second. -/
theorem tensorZPowNegTwoContraction_hom (L : InvertibleSheaf X) (D : X.Modules) :
    (tensorZPowNegTwoContraction L D).hom =
      L.obj ◁ ((α_ L.obj (L.tensorZPow (-2)).obj D).inv ≫
        ((α_ L.obj L.dual.obj (L.tensorZPow (-1)).obj).inv ≫
          (evaluationDualIso L).hom ▷ (L.tensorZPow (-1)).obj ≫ (λ_ _).hom) ▷ D) ≫
      (α_ L.obj (L.tensorZPow (-1)).obj D).inv ≫
        ((α_ L.obj L.dual.obj (𝟙_ X.Modules)).inv ≫
          (evaluationDualIso L).hom ▷ 𝟙_ X.Modules ≫ (λ_ _).hom) ▷ D ≫ (λ_ D).hom := by
  have step (n : ℕ) (h : L.tensorZPow (Int.negSucc n + 1) = TauCeti.tensorPow L.dual n) :
      ((tensorZPowSuccIso L (Int.negSucc n)).hom ≫ eqToHom h).hom =
        (α_ L.obj L.dual.obj (TauCeti.tensorPow L.dual n).obj).inv ≫
          (evaluationDualIso L).hom ▷ (TauCeti.tensorPow L.dual n).obj ≫ (λ_ _).hom := by
    simp [tensorZPowSuccIso_negSucc_hom_comp_eqToHom]
  simp only [tensorZPowNegTwoContraction, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Functor.mapIso_hom, eqToIso.hom, ObjectProperty.ι_map]
  -- The powers `L^{-2}`, `L^{-1}` and `L^0` compute to tensor powers of the dual.
  exact congrArg₂ (fun a b ↦ L.obj ◁ ((α_ L.obj (L.tensorZPow (-2)).obj D).inv ≫ a ▷ D) ≫
    (α_ L.obj (L.tensorZPow (-1)).obj D).inv ≫ b ▷ D ≫ (λ_ D).hom) (step 1 rfl) (step 0 rfl)

-- Sections of the monoidal unit over `U` are functions on `U` by definition. In the statement
-- `by exact` gives the two evaluations the type `Γ(X, U)`, which acts on `Γ(D, U)`. The three
-- functions act one at a time, so that `simp` can use a known value of one of them.
/-- On sections, the contraction evaluates the first dual factor `α` of `L^{-2}` at the inner
section `l'` and the second dual factor `β` at the outer section `l`: it sends
`l ⊗ (l' ⊗ ((α ⊗ (β ⊗ r)) ⊗ d))` to `r • α(l') • β(l) • d`. -/
@[simp]
theorem tensorZPowNegTwoContraction_hom_app_tmulRight (L : InvertibleSheaf X) (D : X.Modules)
    {U : X.Opens} (l l' : Γ(L.obj, U)) (α β : Γ(L.dual.obj, U)) (r : Γ(X, U)) (d : Γ(D, U)) :
    (tensorZPowNegTwoContraction L D).hom.app U
        (tmulRight L.obj (tmulRight L.obj (tmulRight (L.tensorZPow (-2)).obj d
          (tmulRight L.dual.obj (tmulRight L.dual.obj (L := 𝟙_ X.Modules) r β) α)) l') l) =
      r • (by exact (evaluationDualIso L).hom.app U (tmulRight L.obj α l') : Γ(X, U)) •
        (by exact (evaluationDualIso L).hom.app U (tmulRight L.obj β l) : Γ(X, U)) • d := by
  -- One evaluation: if `α` has the value `x` at `m`, then `m ⊗ (α ⊗ s)` goes to `x • s`.
  have cancel {S : X.Modules} {m : Γ(L.obj, U)} {α : Γ(L.dual.obj, U)} {x : Γ(X, U)}
      (hx : (evaluationDualIso L).hom.app U (tmulRight L.obj α m) = x) (s : Γ(S, U)) :
      ((α_ L.obj L.dual.obj S).inv ≫ (evaluationDualIso L).hom ▷ S ≫ (λ_ S).hom).app U
        (tmulRight L.obj (tmulRight L.dual.obj s α) m) = x • s := by
    simp only [Hom.comp_app, ConcreteCategory.comp_apply, associator_inv_app_tmulRight,
      whiskerRight_app_tmulRight, hx, leftUnitor_hom_app_tmulRight]
  -- Two maps `c` and `c'` applied one after the other, in the shape of the contraction.
  have contract {S T : X.Modules} {c : L.obj ⊗ S ⟶ T} {c' : L.obj ⊗ T ⟶ 𝟙_ X.Modules}
      {s : Γ(S, U)} {t : Γ(T, U)} {x : Γ(X, U)} (ht : c.app U (tmulRight L.obj s l') = t)
      (hx : c'.app U (tmulRight L.obj t l) = x) :
      (L.obj ◁ ((α_ L.obj S D).inv ≫ c ▷ D) ≫ (α_ L.obj T D).inv ≫ c' ▷ D ≫ (λ_ D).hom).app U
        (tmulRight L.obj (tmulRight L.obj (tmulRight S d s) l') l) = x • d := by
    simp only [Hom.comp_app, ConcreteCategory.comp_apply, whiskerLeft_app_tmulRight,
      associator_inv_app_tmulRight, whiskerRight_app_tmulRight, ht, hx,
      leftUnitor_hom_app_tmulRight]
  -- The outer evaluation is linear in the function `x` produced by the inner one.
  have outer (x : Γ(X, U)) {y : Γ(X, U)}
      (hy : (evaluationDualIso L).hom.app U (tmulRight L.obj β l) = y) :
      ((α_ L.obj L.dual.obj (𝟙_ X.Modules)).inv ≫ (evaluationDualIso L).hom ▷ 𝟙_ X.Modules ≫
          (λ_ _).hom).app U (tmulRight L.obj
            (x • tmulRight L.dual.obj (L := 𝟙_ X.Modules) r β) l) = r * x * y := by
    rw [tmulRight_smul, Hom.app_smul, cancel (S := 𝟙_ X.Modules) hy r]
    -- `rw` cannot reach the inner `y • r`: there `r` has the type `Γ(X, U)`, which agrees with the
    -- sections of the monoidal unit only by unfolding.
    exact (unit_smul_eq_mul X U x _).trans
      ((congrArg (x * ·) (unit_smul_eq_mul X U y r)).trans (by ring))
  rw [tensorZPowNegTwoContraction_hom]
  exact (contract (cancel rfl _) (outer _ rfl)).trans
    ((mul_smul _ _ _).trans (mul_smul _ _ _)) -- `(r * x * y) • d = r • x • y • d`

/-- The contraction is natural in the module `D`. -/
@[reassoc]
theorem tensorZPowNegTwoContraction_naturality (L : InvertibleSheaf X) {D D' : X.Modules}
    (k : D ⟶ D') :
    L.obj ◁ L.obj ◁ (L.tensorZPow (-2)).obj ◁ k ≫ (tensorZPowNegTwoContraction L D').hom =
      (tensorZPowNegTwoContraction L D).hom ≫ k := by
  -- The contraction is made of two steps of this form, and `k` moves past each of them.
  have step {S T : X.Modules} (a : L.obj ⊗ S ⟶ T) :
      L.obj ◁ S ◁ k ≫ (α_ L.obj S D').inv ≫ a ▷ D' = (α_ L.obj S D).inv ≫ a ▷ D ≫ T ◁ k := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange]
  simp only [tensorZPowNegTwoContraction_hom, Category.assoc]
  rw [← whiskerLeft_comp_assoc, step]
  simp only [whiskerLeft_comp, Category.assoc]
  -- The second step ends in the unit of `X.Modules` (`ObjectProperty.tensorUnit_obj`).
  rw [reassoc_of% step (T := 𝟙_ X.Modules), leftUnitor_naturality]

variable {L : InvertibleSheaf X} {M D D' : X.Modules}

/-- For a line bundle `L`, an isomorphism `w : L ⊗ M ≅ D` gives `𝓗om(L, M) ≅ L^{-2} ⊗ D`: the
isomorphism which becomes `l ⊗ l' ⊗ φ ↦ w(l ⊗ φ(l'))` after contraction with two factors `L`
(`contraction_app_ihomIsoOfTensorIso_hom_app`). -/
def ihomIsoOfTensorIso (w : L.obj ⊗ M ≅ D) :
    (ihom L.obj).obj M ≅ (L.tensorZPow (-2)).obj ⊗ D :=
  (tensorLeft L.obj ⋙ tensorLeft L.obj).preimageIso
    (whiskerLeftIso L.obj (asIso ((ihom.ev L.obj).app M)) ≪≫ w ≪≫
      (tensorZPowNegTwoContraction L D).symm)

/-- After contraction with two factors `L`, `ihomIsoOfTensorIso w` is evaluation in the second
factor followed by `w`. -/
@[reassoc (attr := simp)]
theorem ihomIsoOfTensorIso_hom_contraction (w : L.obj ⊗ M ≅ D) :
    L.obj ◁ L.obj ◁ (ihomIsoOfTensorIso w).hom ≫ (tensorZPowNegTwoContraction L D).hom =
      L.obj ◁ (ihom.ev L.obj).app M ≫ w.hom := by
  -- `tensorLeft L.obj` acts on morphisms by whiskering (`tensorLeft_map`), so this is the defining
  -- property of the preimage.
  have h : L.obj ◁ L.obj ◁ (ihomIsoOfTensorIso w).hom =
      L.obj ◁ (ihom.ev L.obj).app M ≫ w.hom ≫ (tensorZPowNegTwoContraction L D).inv :=
    (tensorLeft L.obj ⋙ tensorLeft L.obj).map_preimage _
  rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The contraction formula determines `ihomIsoOfTensorIso w`. -/
theorem eq_ihomIsoOfTensorIso_hom (w : L.obj ⊗ M ≅ D)
    (φ : (ihom L.obj).obj M ⟶ (L.tensorZPow (-2)).obj ⊗ D)
    (hφ : L.obj ◁ L.obj ◁ φ ≫ (tensorZPowNegTwoContraction L D).hom =
      L.obj ◁ (ihom.ev L.obj).app M ≫ w.hom) : φ = (ihomIsoOfTensorIso w).hom :=
  -- As above, `tensorLeft_map` identifies the two whiskerings with a value of the functor.
  (tensorLeft L.obj ⋙ tensorLeft L.obj).map_injective
    ((cancel_mono (tensorZPowNegTwoContraction L D).hom).1
      (hφ.trans (ihomIsoOfTensorIso_hom_contraction w).symm))

/-- Composing `w : L ⊗ M ≅ D` with an isomorphism `d : D ≅ D'` composes `ihomIsoOfTensorIso w` with
`L^{-2} ⊗ d`. -/
theorem ihomIsoOfTensorIso_trans (w : L.obj ⊗ M ≅ D) (d : D ≅ D') :
    ihomIsoOfTensorIso (w ≪≫ d) =
      ihomIsoOfTensorIso w ≪≫ whiskerLeftIso (L.tensorZPow (-2)).obj d := by
  ext1
  refine (eq_ihomIsoOfTensorIso_hom _ _ ?_).symm
  simp [tensorZPowNegTwoContraction_naturality]

/-- On sections, contracting `ihomIsoOfTensorIso w φ` with `l'` and then with `l` gives
`w(l ⊗ φ(l'))`. -/
@[simp]
theorem contraction_app_ihomIsoOfTensorIso_hom_app (w : L.obj ⊗ M ≅ D) {U : X.Opens}
    (l l' : Γ(L.obj, U)) (φ : Γ((ihom L.obj).obj M, U)) :
    (tensorZPowNegTwoContraction L D).hom.app U
        (tmulRight L.obj (tmulRight L.obj ((ihomIsoOfTensorIso w).hom.app U φ) l') l) =
      w.hom.app U (tmulRight L.obj (((ihom.ev L.obj).app M).app U (tmulRight L.obj φ l')) l) := by
  have h := congrArg (fun k ↦ k.app U (tmulRight L.obj (tmulRight L.obj φ l') l))
    (ihomIsoOfTensorIso_hom_contraction w)
  simpa only [Hom.comp_app, ConcreteCategory.comp_apply, whiskerLeft_app_tmulRight] using h

/-- On sections, the homomorphism `φ` that corresponds to `t` under `ihomIsoOfTensorIso w` has
`w(l ⊗ φ(l'))` equal to the contraction of `t` with `l'` and then with `l`. -/
@[simp↓] -- `simp` would first rewrite the source and target of the component of `ihom.ev`.
theorem hom_app_ev_app_ihomIsoOfTensorIso_inv_app (w : L.obj ⊗ M ≅ D) {U : X.Opens}
    (l l' : Γ(L.obj, U)) (t : Γ((L.tensorZPow (-2)).obj ⊗ D, U)) :
    w.hom.app U (tmulRight L.obj (((ihom.ev L.obj).app M).app U
        (tmulRight L.obj ((ihomIsoOfTensorIso w).inv.app U t) l')) l) =
      (tensorZPowNegTwoContraction L D).hom.app U (tmulRight L.obj (tmulRight L.obj t l') l) := by
  rw [← contraction_app_ihomIsoOfTensorIso_hom_app, Iso.modules_inv_hom_id_app_apply]

end TauCeti.AlgebraicGeometry.InvertibleSheaf
