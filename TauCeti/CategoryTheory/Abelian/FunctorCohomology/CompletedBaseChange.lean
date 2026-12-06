/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.DerivedComplete
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BaseChange

import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Completed base change for functor cohomology modulo a uniformiser

Let `W` be a discrete valuation ring with uniformiser `π`, `S` a flat `W`-algebra, and
`Φ, Ψ : C ⥤ ModuleCat.{w} W` coefficient functors whose values are `π`-torsion-free and derived
`π`-complete, together with `j : Φ ⋙ tensorLeft (ModuleCat.of W S) ⟶ Ψ`.

If `N : C ⥤ AddCommGrpCat.{w}` has flat base change (`HasFlatBaseChange`), `j` carries the
canonical reduction modulo `π` on `Ψ` back to a reduction modulo `π` on `S ⊗[W] Φ`, and
`Extⁿ(N, Φ)` has finite rank over `W` whenever the kernel of `Extⁿ(N, j)` is `π`-divisible, then
`j` induces bijections `Extⁿ(N, S ⊗[W] Φ) → Extⁿ(N, Ψ)` in every degree `n`.

## Main results

* `TauCeti.IsDerivedComplete.restrictScalars_span_singleton`: derived completeness for
  `(algebraMap W S π)` on an `S`-module implies derived completeness for `(π)` as a `W`-module.
* `CategoryTheory.Functor.quotSMulTopFunctor` and `CategoryTheory.Functor.quotSMulTopNatTrans`:
  the objectwise quotient-by-`π` functor `M ↦ M ⧸ π • ⊤` on `ModuleCat W` and its canonical
  projection.
* `CategoryTheory.Functor.HasFlatBaseChange.isExtComparisonBijective_of_isSMulReductionMod`:
  completed base change — bijectivity of `Extⁿ(N, S ⊗[W] Φ) → Extⁿ(N, Ψ)` from bijectivity
  modulo `π`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file `src/Lib/PadicComparison/Completion.lean`
  (`New.Variety.HasFlatBaseChange.isBijective_of_isReductionMod`); Apache 2.0, Copyright 2026
  Anthropic, PBC. Generalized from `p`-complete torsion-free algebra functors to derived
  `π`-complete, `π`-torsion-free module functors over any discrete valuation ring `W`.
-/

public section

open CategoryTheory CategoryTheory.MonoidalCategory Abelian Limits TauCeti TauCeti.Abelian
open scoped Pointwise TensorProduct

universe t w v u

namespace TauCeti.IsDerivedComplete

/-- Derived completeness of an `S`-module `M` for `Ideal.span {algebraMap W S π}` implies derived
completeness for `Ideal.span {π}` as a `W`-module. -/
theorem restrictScalars_span_singleton {W S M : Type*} [CommRing W] [CommRing S] [Algebra W S]
    [AddCommGroup M] [Module W M] [Module S M] [IsScalarTower W S M] {π : W}
    (h : IsDerivedComplete (Ideal.span {algebraMap W S π}) M) :
    IsDerivedComplete (Ideal.span {π}) M := by
  rw [isDerivedComplete_iff]
  intro f hf
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hf
  have hmem : algebraMap W S (r * π) ∈ Ideal.span {algebraMap W S π} := by
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  have htel : (telescope M (r * π) : (ℕ → M) → (ℕ → M)) =
      (telescope M (algebraMap W S (r * π)) : (ℕ → M) → (ℕ → M)) := by
    ext x n
    simp only [telescope_apply, algebraMap_smul]
  exact htel.symm ▸ h.bijective hmem

end TauCeti.IsDerivedComplete

namespace CategoryTheory.Functor

variable (W : Type w) [CommRing W] (π : W)

/-- The functor `ModuleCat W ⥤ ModuleCat W` sending `M` to `M ⧸ (π • ⊤)`. -/
noncomputable def quotSMulTopFunctor : ModuleCat.{w} W ⥤ ModuleCat.{w} W where
  obj M := ModuleCat.of W (M ⧸ (π • (⊤ : Submodule W M)))
  map f := ModuleCat.ofHom <| Submodule.mapQ _ _ f.hom <| by
    rintro _ ⟨x, -, rfl⟩
    rw [Submodule.mem_comap, DistribSMul.toLinearMap_apply, LinearMap.map_smul]
    exact Submodule.smul_mem_pointwise_smul (R := W) (f.hom x) π ⊤ trivial
  map_id M := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| by ext x; rfl
  map_comp f g := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| by ext x; rfl

/-- The canonical projection `𝟭 (ModuleCat W) ⟶ quotSMulTopFunctor W π`. -/
noncomputable def quotSMulTopNatTrans : 𝟭 (ModuleCat.{w} W) ⟶ quotSMulTopFunctor W π where
  app M := ModuleCat.ofHom (π • (⊤ : Submodule W M)).mkQ
  naturality _ _ _ := ModuleCat.hom_ext <| by ext x; rfl

/-- **Completed base change.** Let `W` be a discrete valuation ring with uniformiser `π`, `S` a
flat `W`-algebra, and `Φ, Ψ : C ⥤ ModuleCat W` coefficient functors whose values are
`π`-torsion-free and derived `π`-complete. If `N` has flat base change, `j : S ⊗[W] Φ ⟶ Ψ`
pulls back the canonical mod-`π` reduction on `Ψ` to a mod-`π` reduction on `S ⊗[W] Φ`, and
`Extⁿ(N, Φ)` has finite rank over `W` whenever `ker (Extⁿ(N, j))` is `π`-divisible, then
`j` induces bijections `Extⁿ(N, S ⊗[W] Φ) → Extⁿ(N, Ψ)` in every degree `n`. -/
theorem HasFlatBaseChange.isExtComparisonBijective_of_isSMulReductionMod
    {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    [HasColimitsOfShape (Discrete C) AddCommGrpCat.{w}]
    [∀ a b : C, HasCoproductsOfShape (a ⟶ b) AddCommGrpCat.{w}]
    {W S : Type w} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [CommRing S] [Algebra W S] [Module.Flat W S] {π : W}
    {N : C ⥤ AddCommGrpCat.{w}} (hN : HasFlatBaseChange.{t} N)
    {Φ Ψ : C ⥤ ModuleCat.{w} W}
    (hW : IsDerivedComplete (Ideal.span {π}) W)
    (hS : IsDerivedComplete (Ideal.span {algebraMap W S π}) S)
    (hΦ : ∀ A : C, IsDerivedComplete (Ideal.span {π}) (Φ.obj A))
    (hΨ : ∀ A : C, IsDerivedComplete (Ideal.span {π}) (Ψ.obj A))
    (hregΦ : ∀ A : C, IsSMulRegular (Φ.obj A) π)
    (hregΨ : ∀ A : C, IsSMulRegular (Ψ.obj A) π)
    (j : 𝟭 C ⋙ (Φ ⋙ tensorLeft (ModuleCat.of W S)) ⟶ Ψ)
    (hrank : ∀ n : ℕ, IsSMulDivisible π (LinearMap.ker (extComparisonLinearMap j (𝟙 N) n)) →
      Module.rank W (ExtWithAction (moduleScalarAction Φ) N n) < Cardinal.aleph0)
    (hj : ∀ A : C, IsSMulReductionMod π
      (fun x : (Φ ⋙ tensorLeft (ModuleCat.of W S)).obj A ↦
        (π • (⊤ : Submodule W (Ψ.obj A))).mkQ (j.app A x))) :
    IsExtComparisonBijective.{t, t} (𝟭 C) (moduleCoeffMap j) (𝟙 N) := by
  let q : 𝟭 C ⋙ Ψ ⟶ Ψ ⋙ quotSMulTopFunctor W π := Ψ.whiskerLeft (quotSMulTopNatTrans W π)
  have hreg_ten (A : C) : IsSMulRegular ((Φ ⋙ tensorLeft (ModuleCat.of W S)).obj A) π := by
    have hinj := Module.Flat.lTensor_preserves_injective_linearMap
      (M := S) (LinearMap.lsmul W (Φ.obj A) π) (hregΦ A)
    have hl (u : S ⊗[W] Φ.obj A) :
        LinearMap.lTensor S (LinearMap.lsmul W (Φ.obj A) π) u = π • u := by
      induction u using TensorProduct.inductionOn with
      | tmul s m => simp
      | add u₁ u₂ h₁ h₂ => simp [h₁, h₂]
    intro x y hxy
    exact hinj (by rw [hl, hl]; exact hxy)
  have hred_q (A : C) : IsSMulReductionMod π (fun x : Ψ.obj A ↦ (moduleCoeffMap q).app A x) := by
    rw [isSMulReductionMod_iff]
    refine ⟨Submodule.mkQ_surjective _, fun y ↦ ?_⟩
    exact (Submodule.Quotient.mk_eq_zero _).trans
      (by simp [Submodule.mem_smul_pointwise_iff_exists])
  have h_src : ModShortExact π (moduleCoeffMap (j ≫ q)) :=
    modShortExact_of_isSMulRegular_of_isSMulReductionMod hreg_ten fun A ↦ hj A
  have h_tgt : ModShortExact π (moduleCoeffMap q) :=
    modShortExact_of_isSMulRegular_of_isSMulReductionMod hregΨ hred_q
  refine IsExtComparisonBijective.of_mod (q := moduleCoeffMap (j ≫ q)) (q' := moduleCoeffMap q)
    (γ := 𝟙 _) h_src h_tgt (by ext A x; rfl) (fun n hdiv ↦ ?_)
    (fun n ↦ isDerivedComplete_extWithAction hΨ N n)
    (isExtComparisonBijective_id_of_isIso (𝟙 _) (𝟙 N))
  have h_ten : IsDerivedComplete (Ideal.span {π})
      (S ⊗[W] ExtWithAction (moduleScalarAction Φ) N n) :=
    (IsDerivedComplete.baseChange (π := π) hW
      (isDerivedComplete_extWithAction hΦ N n) (hrank n hdiv) S hS).restrictScalars_span_singleton
  exact h_ten.of_linearEquiv (LinearEquiv.ofBijective _ (hN.bijective W S Φ n))

end CategoryTheory.Functor
