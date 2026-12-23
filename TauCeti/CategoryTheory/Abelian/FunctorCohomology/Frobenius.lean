/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CharP.Frobenius.PowRingHom
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Elements
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.TestRing

/-!
# The absolute Frobenius acts trivially on cohomology

Let `p` be a prime and `U` a functor on rings whose points all lie over rings in which `p`
vanishes. Its *absolute Frobenius* moves a point `x ∈ U(B)` along the `p`-th power map of `B`
(`TauCeti.powRingHom`); its `j`-th power is `TauCeti.pointsFrobenius U hU j`, natural in `B`
because ring maps commute with `p`-th powers.

The `p`-th power map of a ring is the identity on its spectrum, since a prime ideal contains `b`
exactly when it contains `b ^ p`. It therefore fixes the locally constant coefficients `LC_Λ`, and
the pull-back along `pointsFrobenius` is the identity of `Hⁿ_Λ(U)`
(`TauCeti.TestRingCat.cohomologyMap_pointsFrobenius`), by
`CategoryTheory.Functor.mk₀_whiskerRight_free_comp_eq_self` on the category of points of `U`.
This is `ShortGRH/AbelianSchemesWithThetaStructuresAndTheirCohomology` 9.1 (c) for locally
constant coefficients.

## Main definitions

* `TauCeti.pointsFrobenius U hU j`: the `j`-th power of the absolute Frobenius of `U`.

## Main results

* `TauCeti.TestRingCat.cohomologyMap_pointsFrobenius`: it pulls back to the identity of
  `Hⁿ_Λ(U)`.

## References

* `riemann-hypothesis`, https://github.com/leanprover-community/riemann-hypothesis at commit
  `bc0e48a9c6`, file `src/Lib/Shimura/CongruenceRelation/EichlerShimura.lean`
  (`New.Variety.ellAdicCohom.frobEnd`, `New.Variety.ellAdicCohom.ellAdicPull_frobEnd`); Apache 2.0,
  descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC. There the
  coefficients are `ℓ`-adic; here they are `LC_Λ`, and the argument on the category of points is
  `CategoryTheory.Functor.mk₀_whiskerRight_free_comp_eq_self`.
-/

public section

open CategoryTheory Abelian

universe t t' w v u

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

/-- The `j`-th power of the absolute Frobenius of a functor `U` on rings whose points lie over rings
in which the prime `p` vanishes: a point `x ∈ U(B)` moves along `b ↦ b ^ p ^ j`. -/
noncomputable def pointsFrobenius (U : CommRingCat.{u} ⥤ Type v)
    (hU : ∀ B : CommRingCat.{u}, U.obj B → (p : B) = 0) (j : ℕ) : U ⟶ U where
  app B := TypeCat.ofHom fun x ↦ U.map (CommRingCat.ofHom (powRingHom B p (hU B x) ^ j)) x
  naturality B C f := by
    ext x
    have h : f ≫ CommRingCat.ofHom (powRingHom C p (hU C (U.map f x)) ^ j) =
        CommRingCat.ofHom (powRingHom B p (hU B x) ^ j) ≫ f := by
      ext b
      simp [RingHom.coe_pow, iterate_powRingHom, map_pow]
    change (U.map f ≫ U.map (CommRingCat.ofHom (powRingHom C p (hU C (U.map f x)) ^ j))) x =
      (U.map (CommRingCat.ofHom (powRingHom B p (hU B x) ^ j)) ≫ U.map f) x
    rw [← U.map_comp, ← U.map_comp, h]

/-- The absolute Frobenius moves a point `x ∈ U(B)` along `b ↦ b ^ p ^ j`. -/
theorem pointsFrobenius_app_apply (U : CommRingCat.{u} ⥤ Type v)
    (hU : ∀ B : CommRingCat.{u}, U.obj B → (p : B) = 0) (j : ℕ) {B : CommRingCat.{u}}
    (x : U.obj B) :
    (pointsFrobenius U hU j).app B x = U.map (CommRingCat.ofHom (powRingHom B p (hU B x) ^ j)) x :=
  (rfl)

namespace TestRingCat

variable (Λ : Type w) [AddCommGroup Λ] [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max w u})]

/-- **The absolute Frobenius acts trivially on cohomology.** For a functor `U` on rings whose
points lie over rings in which the prime `p` vanishes, pulling back along the `j`-th power of its
absolute Frobenius is the identity of `Hⁿ_Λ(U)`: the Frobenius of a ring is the identity on its
spectrum, so it fixes the locally constant coefficients. -/
theorem cohomologyMap_pointsFrobenius {U : CommRingCat.{u} ⥤ Type (max w u)}
    (hU : ∀ B : CommRingCat.{u}, U.obj B → (p : B) = 0) (j n : ℕ)
    [HasExt.{t'} ((CommRingCat.isTestRing.ι ⋙ U).Elements ⥤ AddCommGrpCat.{max w u})] :
    cohomologyMap Λ (pointsFrobenius U hU j) n = AddMonoidHom.id _ := by
  let X := CommRingCat.isTestRing.ι ⋙ U
  -- the Frobenius of the ring of each point, as an endomorphism of the projection
  let η : Functor.Elements.π X ⟶ Functor.Elements.π X :=
    { app a := ObjectProperty.homMk
        (CommRingCat.ofHom (powRingHom a.obj.obj p (hU _ a.val) ^ j))
      naturality a b f := by
        refine ObjectProperty.hom_ext _ (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
        simp [RingHom.coe_pow, iterate_powRingHom, map_pow] }
  -- it is the identity on spectra, so it fixes locally constant functions
  have hG : Functor.whiskerRight η (locallyConstant Λ) = 𝟙 _ := by
    ext a g
    let g' : LocallyConstant (PrimeSpectrum a.obj.obj) Λ := g
    refine LocallyConstant.ext fun q ↦ (?_ : g' _ = g' q)
    congr 1
    ext x
    change (powRingHom _ p (hU _ a.val) ^ j) x ∈ q.asIdeal ↔ x ∈ q.asIdeal
    rw [RingHom.coe_pow, iterate_powRingHom]
    exact q.isPrime.pow_mem_iff_mem _ (pow_pos (Fact.out : p.Prime).pos j)
  ext x
  rw [cohomologyMap_apply, AddMonoidHom.id_apply]
  exact Functor.mk₀_whiskerRight_free_comp_eq_self.{t, t'} X η (fun a ↦ rfl) hG x

end TestRingCat

end TauCeti
