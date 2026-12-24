/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ParallelogramLaw.PELData
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Base change of the class laws of PEL data

Let `D` be PEL data over a CM field `E`, and `c` a class of line bundles on a commutative group
scheme `G` over `S` with an action `ρ` of `𝓞_E`. If `c` has the class laws of `D` for `ρ`, then
the pull-back of `c` to the base change of `G` along any `s : S' ⟶ S` has the class laws of `D`
for any action of `𝓞_E` on the base change by the base changes of the endomorphisms `ρ a`, such
as `(A.endBaseChange s).comp ρ` for an abelian scheme `A`. The parallelogram law is
`TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw.baseChange`; the other two laws are
read at points of the base change, which correspond to points of `G` through the pull-back
adjunction.

## Main results

* `TauCeti.PELData.HasClassLaws.baseChange`: the class laws are stable under base change.

## References

* Adapted from the pull-back of objects in `New.ThetaObject` in
  `src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry NumberField

open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u v w

namespace TauCeti.PELData.HasClassLaws

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass

variable {E : Type u} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type v} [Fintype n] {D : PELData E Φ φ₀ n}
  {S S' : Scheme.{w}} {G : Over S} [GrpObj G] [IsCommMonObj G]
  {ρ : 𝓞 E →+* End (CommGrp.mk G)} {c : LineBundleClass G.left}

omit [GrpObj G] [IsCommMonObj G] in
/-- If `f'` on the base change of `G` along `s` is the base change of `f` on `G`, then `f'` applied
to a point `p` of the base change transposes to `f` applied to the transposed point. -/
private lemma homEquiv_symm_comp_of_eq_map (s : S' ⟶ S) {T : Over S'}
    (p : T ⟶ (Over.pullback s).obj G) {f : G ⟶ G}
    {f' : (Over.pullback s).obj G ⟶ (Over.pullback s).obj G} (hf : f' = (Over.pullback s).map f) :
    ((Over.mapPullbackAdj s).homEquiv T G).symm (p ≫ f') =
      ((Over.mapPullbackAdj s).homEquiv T G).symm p ≫ f := by
  rw [hf]
  exact Adjunction.homEquiv_naturality_right_symm _ _ _

/-- **Base change of the class laws.** Let `c` be a class on a commutative group scheme `G` with
the class laws for `D` and the action `ρ`, and `ρ'` an action of `𝓞_E` on the base change of `G`
along `s : S' ⟶ S` by the base changes of the endomorphisms `ρ a`. Then the pull-back of `c` to
the base change has the class laws for `D` and `ρ'`. -/
theorem baseChange (h : D.HasClassLaws ρ c) (s : S' ⟶ S)
    {ρ' : 𝓞 E →+* End (CommGrp.mk ((Over.pullback s).obj G))}
    (hρ : ∀ a, (ρ' a).asHom.hom.hom.hom = (Over.pullback s).map (ρ a).asHom.hom.hom.hom) :
    D.HasClassLaws ρ'
      (pullback (Limits.pullback.fst G.hom s) c : LineBundleClass (Limits.pullback G.hom s)) where
  parallelogramLaw := h.parallelogramLaw.baseChange s
  pairing_beta {T} x y := by
    have h1 := pairing_pullback_fst s c (x ≫ (ρ' D.beta).asHom.hom.hom.hom) y
    have h2 := pairing_pullback_fst s c x (y ≫ (ρ' (1 - D.beta)).asHom.hom.hom.hom)
    rw [homEquiv_symm_comp_of_eq_map s _ (hρ _)] at h1 h2
    exact h1.trans ((h.pairing_beta _ _).trans h2.symm)
  pullback_eq {T} y := by
    have h1 := pullback_left_pullback_fst s c y
    have h2 := pairing_pullback_fst s c (y ≫ (ρ' D.beta).asHom.hom.hom.hom) y
    rw [homEquiv_symm_comp_of_eq_map s _ (hρ _)] at h2
    have h3 := pullback_left_pullback_fst s c (1 : T ⟶ (Over.pullback s).obj G)
    rw [Over.mapPullbackAdj_homEquiv_symm_one] at h3
    exact h1.trans ((h.pullback_eq _).trans (congrArg₂ (· * ·) h2.symm h3.symm))

end TauCeti.PELData.HasClassLaws
