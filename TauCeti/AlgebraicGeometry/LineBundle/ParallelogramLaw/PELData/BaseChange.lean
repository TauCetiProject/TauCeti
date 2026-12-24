/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.ParallelogramLaw.PELData

/-!
# Base change of the class laws of PEL data

Let `D` be PEL data over a CM field `E`, and `c` a class of line bundles on a commutative abelian
scheme `A` over `S` with an action `ρ` of `𝓞_E`. If `c` has the class laws of `D` for `ρ`, then
the pull-back of `c` to the base change of `A` along any `s : S' ⟶ S` has the class laws of `D`
for the base-changed action. Each law is read at points of the base change, which correspond to
points of `A` through the pull-back adjunction.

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

universe u v

namespace TauCeti.PELData.HasClassLaws

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass

variable {E : Type u} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type v} [Fintype n] {D : PELData E Φ φ₀ n}
  {S S' : Scheme.{u}} {A : AbelianScheme S} [IsCommMonObj A.toOver]
  {ρ : 𝓞 E →+* End (CommGrp.mk A.toOver)} {c : LineBundleClass A.toOver.left}

/-- **Base change of the class laws.** If a class `c` on a commutative abelian scheme `A` has the
class laws for `D`, so has its pull-back to the base change of `A` along any `s : S' ⟶ S`, for the
base-changed action. -/
theorem baseChange (h : D.HasClassLaws ρ c) (s : S' ⟶ S) :
    D.HasClassLaws ((A.endBaseChange s).comp ρ)
      (pullback (Limits.pullback.fst A.toOver.hom s) c :
        LineBundleClass (Limits.pullback A.toOver.hom s)) where
  parallelogramLaw := (parallelogramLaw_iff _).2 fun T x y ↦ by
    let e := (Over.mapPullbackAdj s).homEquiv T A.toOver
    -- the points of `A.baseChange s` are by definition those of `(Over.pullback s).obj A.toOver`
    let x' : T ⟶ (Over.pullback s).obj A.toOver := x
    let y' : T ⟶ (Over.pullback s).obj A.toOver := y
    have hd : e.symm (x' / y') = e.symm x' / e.symm y' := by
      rw [div_eq_mul_inv, div_eq_mul_inv, Over.mapPullbackAdj_homEquiv_symm_mul,
        Over.mapPullbackAdj_homEquiv_symm_inv]
    -- the law for `e.symm x'` and `e.symm y'`, rewritten backwards: the goal is stated for points
    -- of `A.baseChange s`, which `simp` does not identify with points of the pullback
    have := (parallelogramLaw_iff _).1 h.parallelogramLaw _ (e.symm x') (e.symm y')
    rw [← Over.mapPullbackAdj_homEquiv_symm_mul, ← hd,
      ← Over.mapPullbackAdj_homEquiv_symm_one s (T := T), ← pullback_left_pullback_fst,
      ← pullback_left_pullback_fst, ← pullback_left_pullback_fst, ← pullback_left_pullback_fst,
      ← pullback_left_pullback_fst] at this
    exact this
  pairing_beta {T} x y := by
    have h1 := pairing_pullback_fst s c
      (x ≫ (A.endBaseChange s (ρ D.beta)).asHom.hom.hom.hom : T ⟶ (A.baseChange s).toOver) y
    have h2 := pairing_pullback_fst s c x
      (y ≫ (A.endBaseChange s (ρ (1 - D.beta))).asHom.hom.hom.hom : T ⟶ (A.baseChange s).toOver)
    rw [AbelianScheme.homEquiv_symm_comp_endBaseChange] at h1 h2
    exact h1.trans ((h.pairing_beta _ _).trans h2.symm)
  pullback_eq {T} y := by
    have h1 := pullback_left_pullback_fst s c y
    have h2 := pairing_pullback_fst s c
      (y ≫ (A.endBaseChange s (ρ D.beta)).asHom.hom.hom.hom : T ⟶ (A.baseChange s).toOver) y
    rw [AbelianScheme.homEquiv_symm_comp_endBaseChange] at h2
    have h3 := pullback_left_pullback_fst s c (1 : T ⟶ (Over.pullback s).obj A.toOver)
    rw [Over.mapPullbackAdj_homEquiv_symm_one] at h3
    exact h1.trans ((h.pullback_eq _).trans (congrArg₂ (· * ·) h2.symm h3.symm))

end TauCeti.PELData.HasClassLaws
