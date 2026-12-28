/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.Frobenius
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Elements
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.TestRing

/-!
# The absolute Frobenius acts trivially on cohomology

Let `p` be a prime and `U` a functor on rings whose points all lie over rings in which `p`
vanishes, with `j`-th iterated absolute Frobenius `U.iterateFrobeniusPoints hU j`
(`CategoryTheory.Functor.iterateFrobeniusPoints`), which moves points along `b ↦ b ^ p ^ j`.

The `p`-th power map of a ring is the identity on its spectrum, since a prime ideal contains `b`
exactly when it contains `b ^ p`. It therefore fixes the locally constant coefficients `LC_Λ`, and
the pull-back along `U.iterateFrobeniusPoints hU j` is the identity of `Hⁿ_Λ(U)`
(`TauCeti.TestRingCat.cohomologyMap_iterateFrobeniusPoints`), by
`CategoryTheory.Functor.mk₀_whiskerRight_free_comp_eq_self` on the category of points of `U`.

## Main results

* `TauCeti.TestRingCat.cohomologyMap_iterateFrobeniusPoints`: the iterated absolute Frobenius
  pulls back to the identity of `Hⁿ_Λ(U)`.

## References

* `riemann-hypothesis`, https://github.com/leanprover-community/riemann-hypothesis at commit
  `bc0e48a9c6`, file `src/Lib/Shimura/CongruenceRelation/EichlerShimura.lean`
  (`New.Variety.ellAdicCohom.ellAdicPull_frobEnd`); Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC. There the coefficients are
  `ℓ`-adic; here they are `LC_Λ`, and the argument on the category of points is
  `CategoryTheory.Functor.mk₀_whiskerRight_free_comp_eq_self`.
-/

public section

open CategoryTheory Abelian

universe t w u

namespace TauCeti.TestRingCat

variable {p : ℕ} [Fact p.Prime] (Λ : Type w) [AddCommGroup Λ]
  [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max w u})]

/-- **The absolute Frobenius acts trivially on cohomology.** For a functor `U` on rings whose
points lie over rings in which the prime `p` vanishes, pulling back along the `j`-th iterate of its
absolute Frobenius is the identity of `Hⁿ_Λ(U)`: the Frobenius of a ring is the identity on its
spectrum, so it fixes the locally constant coefficients. -/
theorem cohomologyMap_iterateFrobeniusPoints {U : CommRingCat.{u} ⥤ Type (max w u)}
    (hU : ∀ B : CommRingCat.{u}, U.obj B → (p : B) = 0) (j n : ℕ) :
    cohomologyMap Λ (U.iterateFrobeniusPoints hU j) n = AddMonoidHom.id _ := by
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
    -- `LC_Λ(A)` is `LocallyConstant (Spec A) Λ` by definition, and a ring map acts by pulling back
    -- along the map of spectra (`CommRingCat.locallyConstantSpec_map_apply`); that lemma does not
    -- fire through the composite `π ⋙ LC_Λ`, so the action is spelled out here
    change (g : LocallyConstant (PrimeSpectrum a.obj.obj) Λ).comap
      ⟨PrimeSpectrum.comap (powRingHom a.obj.obj p (hU _ a.val) ^ j),
        PrimeSpectrum.continuous_comap _⟩ = g
    ext q
    rw [LocallyConstant.coe_comap_apply, ContinuousMap.coe_mk]
    congr 1
    ext x
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.coe_pow, iterate_powRingHom]
    exact q.isPrime.pow_mem_iff_mem _ (pow_pos (Fact.out : p.Prime).pos j)
  ext x
  rw [cohomologyMap_apply, AddMonoidHom.id_apply]
  exact Functor.mk₀_whiskerRight_free_comp_eq_self.{t} X η
    (fun a ↦ Functor.iterateFrobeniusPoints_app_apply U hU j a.val) hG x

end TauCeti.TestRingCat
