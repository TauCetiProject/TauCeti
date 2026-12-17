/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.Category.ModuleCat.DirectedUnion
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-!
# Testing monomorphisms of coefficient functors on prime quotients

Let `η : F ⟶ G` be a natural transformation out of the category of modules over a
Noetherian commutative ring into an abelian category in which monomorphisms
are stable under filtered colimits.
If `F` is left exact and preserves filtered colimits and
`G` preserves monomorphisms, then monicity of `η.app` can be checked on the prime
quotients alone. Over a domain of dimension at most one it suffices to test the
fraction field and the quotients by maximal ideals.

The argument generalizes the coefficient reduction in Lan, *Arithmetic compactifications
of PEL-type Shimura varieties*, proof of Proposition 7.1.2.14. A Fourier–Jacobi expansion
takes values in an invariant submodule of an infinite product. Only the source of the
expansion has to commute with filtered colimits.

The two reductions also apply separately. For finitely generated modules the prime-quotient
test uses Mathlib's `IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime` and needs
no filtered-colimit hypotheses. Over any ring, `CategoryTheory.NatTrans.mono_app_of_forall_finite`
reduces monicity on all modules to monicity on finitely generated modules by writing each
module as the filtered union of its finite spans. This step does not require left exactness.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.NatTrans

universe u v

variable {C : Type*} [Category* C]

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [Abelian C]

/-- Over a commutative Noetherian ring, let `F` be left exact and `G` preserve monomorphisms,
both with values in an abelian category. If `η` is monic on modules linearly equivalent to
prime quotients, it is monic on every finitely generated module. The module and ring universes
may differ, and neither functor needs to preserve filtered colimits. -/
theorem mono_app_of_finite_of_mono_primeQuotient
    {F G : ModuleCat.{v} R ⥤ C} [PreservesFiniteLimits F] [G.PreservesMonomorphisms]
    (η : F ⟶ G) (h : ∀ (N : ModuleCat.{v} R) (p : PrimeSpectrum R),
      (N ≃ₗ[R] R ⧸ p.asIdeal) → Mono (η.app N))
    (M : ModuleCat.{v} R) [hM : Module.Finite R M] : Mono (η.app M) := by
  refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R hM
    (motive := fun N _ _ _ ↦ Mono (η.app (ModuleCat.of R N))) ?_ ?_ ?_
  · intro N _ _ _ hN
    exact (F.map_isZero (ModuleCat.isZero_iff_subsingleton.mpr hN)).mono _
  · intro N _ _ _ p e
    exact h _ p e
  · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g hf hg hex h₁ h₃
    let S := ModuleCat.shortComplexOfCompEqZero f g hex.linearMap_comp_eq_zero
    have hS := ModuleCat.shortComplex_shortExact S hex hf hg
    have hF := hS.exact.map_of_mono_of_preservesKernel F hS.mono_f inferInstance
    -- G need not preserve zero morphisms. Subtracting G(0) makes the bottom row
    -- a complex, without affecting its composite with the middle component of η.
    let T := ShortComplex.mk (G.map S.f) (G.map S.g - G.map 0) (by
      simp only [Preadditive.comp_sub, ← G.map_comp, S.zero, comp_zero, sub_self])
    let φ : S.map F ⟶ T := ShortComplex.Hom.mk (η.app S.X₁) (η.app S.X₂) (η.app S.X₃)
      (η.naturality S.f).symm (by
        dsimp only [T, ShortComplex.mk, ShortComplex.map_g]
        simp only [Preadditive.comp_sub, ← η.naturality, F.map_zero, zero_comp, sub_zero])
    have : Mono S.f := hS.mono_f
    have : Mono (S.map F).f := F.map_mono S.f
    have : Mono T.f := G.map_mono S.f
    have : Mono φ.τ₁ := h₁
    have : Mono φ.τ₃ := h₃
    exact ShortComplex.mono_τ₂_of_exact_of_mono φ hF

variable [MorphismProperty.IsStableUnderFilteredColimits.{max u v, max u v}
    (MorphismProperty.monomorphisms C)]
  {F G : ModuleCat.{max u v} R ⥤ C} [PreservesFiniteLimits F]
  [PreservesFilteredColimitsOfSize.{max u v, max u v} F] [G.PreservesMonomorphisms]

/-- Over a commutative Noetherian ring, suppose the codomain is abelian and monomorphisms
are stable under filtered colimits. If `F` is left exact and preserves filtered colimits and
`G` preserves monomorphisms, monicity of `η` on prime quotients implies monicity on all modules. -/
theorem mono_app_of_mono_primeQuotient (η : F ⟶ G)
    (h : ∀ p : PrimeSpectrum R, Mono (η.app (ModuleCat.of R (ULift.{v} (R ⧸ p.asIdeal)))))
    (M : ModuleCat.{max u v} R) : Mono (η.app M) := by
  refine η.mono_app_of_forall_finite ?_ M
  intro N hN
  refine η.mono_app_of_finite_of_mono_primeQuotient ?_ N
  intro P p e
  have := h p
  let i := (e.trans ULift.moduleEquiv.{_, _, v}.symm).toModuleIso
  exact mono_of_mono_fac (η.naturality i.hom).symm

/-- Under the hypotheses of `mono_app_of_mono_primeQuotient`, suppose the ring has no zero
divisors and dimension at most one, as for a field or a Dedekind domain. Monicity on the
fraction ring and all maximal quotients then implies monicity on every module. -/
theorem mono_app_of_mono_fractionRing_of_mono_maximalQuotient
    [NoZeroDivisors R] [Ring.KrullDimLE 1 R] {K : Type u} [CommRing K] [Algebra R K]
    [IsFractionRing R K] (η : F ⟶ G) (hK : Mono (η.app (ModuleCat.of R (ULift.{v} K))))
    (h : ∀ I : Ideal R, I.IsMaximal → Mono (η.app (ModuleCat.of R (ULift.{v} (R ⧸ I)))))
    (M : ModuleCat.{max u v} R) : Mono (η.app M) := by
  refine η.mono_app_of_mono_primeQuotient ?_ M
  intro p
  by_cases hp : p.asIdeal = ⊥
  · let i := ModuleCat.ofHom (Algebra.linearMap R K)
    have : Mono i := (ModuleCat.mono_iff_injective _).2 (IsFractionRing.injective R K)
    let e := (Submodule.quotEquivOfEqBot p.asIdeal hp).toModuleIso
    let U := ModuleCat.uliftFunctor.{v} R
    have : Mono (η.app (U.obj (ModuleCat.of R K))) := by
      rw [ModuleCat.uliftFunctor_obj]
      exact hK
    have hmono := mono_of_mono_fac (η.naturality (U.map (e.hom ≫ i))).symm
    rw [ModuleCat.uliftFunctor_obj] at hmono
    exact hmono
  · exact h _ (p.asIdeal.isMaximal_of_isPrime_of_ne_bot hp)

end CategoryTheory.NatTrans
