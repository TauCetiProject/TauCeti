/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.DerivedComplete
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BaseChange

import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.Algebra.Category.ModuleCat.QuotSMulTop

/-!
# Completed base change for functor cohomology modulo `π`

Let `W` be a discrete valuation ring, `π : W` an arbitrary element (not required to be a
uniformiser) for which `W` is derived `π`-complete, `S` a flat `W`-algebra which is derived
`(algebraMap W S π)`-complete, and `Φ, Ψ : C ⥤ ModuleCat.{w} W` coefficient functors whose values
are `π`-torsion-free and derived `π`-complete, together with
`j : Φ ⋙ tensorLeft (ModuleCat.of W S) ⟶ Ψ`.

If `N : C ⥤ AddCommGrpCat.{w}` has flat base change (`HasFlatBaseChange`), `j` carries the
canonical reduction modulo `π` on `Ψ` back to a reduction modulo `π` on `S ⊗[W] Φ`, and
`Extⁿ(N, Φ)` has finite rank over `W` whenever the kernel of `Extⁿ(N, j)` is `π`-divisible, then
`j` induces bijections `Extⁿ(N, S ⊗[W] Φ) → Extⁿ(N, Ψ)` in every degree `n`.

## Main results

* `CategoryTheory.Functor.HasFlatBaseChange.isExtComparisonBijective_of_isSMulReductionMod`:
  completed base change — bijectivity of `Extⁿ(N, S ⊗[W] Φ) → Extⁿ(N, Ψ)` from bijectivity
  modulo `π`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file `src/Lib/PadicComparison/Completion.lean`
  (`New.Variety.HasFlatBaseChange.isBijective_of_isReductionMod`); Apache 2.0, Copyright 2026
  Anthropic, PBC. Generalized from `p`-complete torsion-free algebra functors to derived
  `π`-complete, `π`-torsion-free module functors over any discrete valuation ring `W` and arbitrary
  `π : W` (dropping the uniformiser hypothesis).
-/

public section

open CategoryTheory CategoryTheory.MonoidalCategory Abelian Limits TauCeti TauCeti.Abelian
open scoped Pointwise TensorProduct

universe t w v u

namespace CategoryTheory.Functor

/-- **Completed base change.** Let `W` be a discrete valuation ring, `π : W` an element for which
`W` is derived `π`-complete, `S` a flat `W`-algebra which is derived `(algebraMap W S π)`-complete,
and `Φ, Ψ : C ⥤ ModuleCat W` coefficient functors whose values are `π`-torsion-free and derived
`π`-complete. If `N` has flat base change, `j : S ⊗[W] Φ ⟶ Ψ` pulls back the canonical mod-`π`
reduction on `Ψ` to a mod-`π` reduction on `S ⊗[W] Φ`, and `Extⁿ(N, Φ)` has finite rank over `W`
whenever `ker (Extⁿ(N, j))` is `π`-divisible, then `j` induces bijections
`Extⁿ(N, S ⊗[W] Φ) → Extⁿ(N, Ψ)` in every degree `n`. -/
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
  let q : 𝟭 C ⋙ Ψ ⟶ Ψ ⋙ TauCeti.ModuleCat.quotSMulTopFunctor W π :=
    Ψ.whiskerLeft (TauCeti.ModuleCat.quotSMulTopNatTrans W π)
  have hq_fun (A : C) : (fun x : Ψ.obj A ↦ (moduleCoeffMap q).app A x) =
      (π • (⊤ : Submodule W (Ψ.obj A))).mkQ :=
    funext fun x ↦ by simp [q, moduleCoeffMap]; rfl
  have hred_q (A : C) : IsSMulReductionMod π (fun x : Ψ.obj A ↦ (moduleCoeffMap q).app A x) := by
    rw [isSMulReductionMod_iff]
    refine ⟨?_, fun y ↦ ?_⟩
    · intro z
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (π • (⊤ : Submodule W (Ψ.obj A))) z
      exact ⟨x, hq_fun A ▸ rfl⟩
    · dsimp only
      rw [congrFun (hq_fun A) y]
      exact (Submodule.Quotient.mk_eq_zero _).trans
        (by simp [Submodule.mem_smul_pointwise_iff_exists])
  have h_src : ModShortExact π (moduleCoeffMap (j ≫ q)) :=
    modShortExact_of_isSMulRegular_of_isSMulReductionMod
      (fun A ↦ IsSMulRegular.lTensor S (hregΦ A)) fun A ↦ by
        rw [isSMulReductionMod_iff]
        have h : (fun x ↦ (moduleCoeffMap (j ≫ q)).app A x) =
            fun x ↦ (π • (⊤ : Submodule W (Ψ.obj A))).mkQ (j.app A x) :=
          funext fun x ↦ by simp [q, moduleCoeffMap]; rfl
        obtain ⟨hsurj, hker⟩ := (isSMulReductionMod_iff π _).mp (hj A)
        exact ⟨fun z ↦ by obtain ⟨x, hx⟩ := hsurj z; exact ⟨x, (congrFun h x).trans hx⟩,
          fun y ↦ by dsimp only; rw [congrFun h y]; exact hker y⟩
  have h_tgt : ModShortExact π (moduleCoeffMap q) :=
    modShortExact_of_isSMulRegular_of_isSMulReductionMod hregΨ hred_q
  refine IsExtComparisonBijective.of_mod (q := moduleCoeffMap (j ≫ q)) (q' := moduleCoeffMap q)
    (γ := 𝟙 _) h_src h_tgt (by ext A x; rfl) (fun n hdiv ↦ ?_)
    (fun n ↦ isDerivedComplete_extWithAction hΨ N n)
    (isExtComparisonBijective_id_of_isIso (𝟙 _) (𝟙 N))
  have hmap : (Ideal.span {π}).map (algebraMap W S) = Ideal.span {algebraMap W S π} := by
    rw [Ideal.map_span, Set.image_singleton]
  have h_ten : IsDerivedComplete (Ideal.span {π})
      (S ⊗[W] ExtWithAction (moduleScalarAction Φ) N n) :=
    IsDerivedComplete.of_map <| hmap.symm ▸
      IsDerivedComplete.baseChange (π := π) hW (isDerivedComplete_extWithAction hΦ N n)
        (hrank n hdiv) S hS
  exact h_ten.of_linearEquiv (LinearEquiv.ofBijective _ (hN.bijective W S Φ n))

end CategoryTheory.Functor
