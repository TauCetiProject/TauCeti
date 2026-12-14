/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Natural isomorphisms from scalar-multiple inverses after base change

If a natural transformation `u : P ⟶ B` of `ModuleCat S`-valued functors admits componentwise
morphisms `v b : B.obj b ⟶ P.obj b` composing with `u.app b` to `τ • 𝟙` in both orders, then
after any `S`-linear endofunctor `Q : ModuleCat S ⥤ ModuleCat S` and base change `K ⊗[S] -` to
an `S`-algebra `K` in which `τ` becomes a unit, `u` becomes a natural isomorphism
(`ModuleCat.tensorLeftIsoOfCompEqSmul`).

## References

* `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean`
  (`New.Variety.nonempty_completion_wittOfMaxIdeal_iso`).
-/

public section

open CategoryTheory MonoidalCategory TensorProduct

namespace ModuleCat

universe uD vD w

/-- If `u : P ⟶ B` admits componentwise maps `v b` composing with `u.app b` to `τ • 𝟙` in both
orders, then after any `S`-linear endofunctor `Q` and base change `K ⊗[S] -` to an `S`-algebra
`K` in which `τ` is a unit, `u` becomes a natural isomorphism. -/
noncomputable def tensorLeftIsoOfCompEqSmul
    {D : Type uD} [Category.{vD} D] {S K : Type w} [CommRing S] [Ring K] [Algebra S K]
    {τ : S} (hτ : IsUnit (algebraMap S K τ))
    (Q : ModuleCat.{w} S ⥤ ModuleCat.{w} S) [Q.Linear S]
    {P B : D ⥤ ModuleCat.{w} S} (u : P ⟶ B) (v : ∀ b : D, B.obj b ⟶ P.obj b)
    (huv : ∀ b : D, u.app b ≫ v b = τ • 𝟙 (P.obj b))
    (hvu : ∀ b : D, v b ≫ u.app b = τ • 𝟙 (B.obj b)) :
    P ⋙ Q ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S K) ≅
      B ⋙ Q ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S K) := by
  let G := Q ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S K)
  let sInv : ModuleCat.of S K ⟶ ModuleCat.of S K :=
    ModuleCat.ofHom (LinearMap.mulLeft S (hτ.unit⁻¹ : Kˣ).val)
  have hcancel (X : ModuleCat.{w} S) :
      G.map (τ • 𝟙 X) ≫ (sInv ▷ Q.obj X) = 𝟙 (G.obj X) := by
    have hid : G.map (τ • 𝟙 X) = τ • 𝟙 (G.obj X) := by
      simp [G, Q.map_smul]
    rw [hid, Linear.smul_comp, Category.id_comp]
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun k m ↦ ?_
    simp [sInv, ModuleCat.hom_whiskerRight, TensorProduct.smul_tmul', Algebra.smul_def,
      ← mul_assoc]
  refine NatIso.ofComponents (fun b ↦
    { hom := (CategoryTheory.Functor.whiskerRight u G).app b
      inv := G.map (v b) ≫ (sInv ▷ Q.obj (P.obj b))
      hom_inv_id := by
        rw [CategoryTheory.Functor.whiskerRight_app, ← Category.assoc, ← G.map_comp, huv b]
        exact hcancel (P.obj b)
      inv_hom_id := by
        have hex : (sInv ▷ Q.obj (P.obj b)) ≫ G.map (u.app b) =
            G.map (u.app b) ≫ (sInv ▷ Q.obj (B.obj b)) :=
          (MonoidalCategory.whisker_exchange sInv (Q.map (u.app b))).symm
        rw [CategoryTheory.Functor.whiskerRight_app, Category.assoc, hex, ← Category.assoc,
          ← G.map_comp, hvu b]
        exact hcancel (B.obj b) })
    fun f ↦ (CategoryTheory.Functor.whiskerRight u G).naturality f

/-- The forward morphism of `ModuleCat.tensorLeftIsoOfCompEqSmul` is `whiskerRight u`. -/
@[simp]
theorem tensorLeftIsoOfCompEqSmul_hom
    {D : Type uD} [Category.{vD} D] {S K : Type w} [CommRing S] [Ring K] [Algebra S K]
    {τ : S} (hτ : IsUnit (algebraMap S K τ))
    (Q : ModuleCat.{w} S ⥤ ModuleCat.{w} S) [Q.Linear S]
    {P B : D ⥤ ModuleCat.{w} S} (u : P ⟶ B) (v : ∀ b : D, B.obj b ⟶ P.obj b)
    (huv : ∀ b : D, u.app b ≫ v b = τ • 𝟙 (P.obj b))
    (hvu : ∀ b : D, v b ≫ u.app b = τ • 𝟙 (B.obj b)) :
    (tensorLeftIsoOfCompEqSmul hτ Q u v huv hvu).hom =
      Functor.whiskerRight u (Q ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S K)) :=
  (rfl)

end ModuleCat
