/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Filtered.Connected
import TauCeti.Algebra.Category.ModuleCat.DirectedUnion

/-!
# Testing monomorphisms of coefficient functors on prime quotients

Let `η : F ⟶ G` be a natural transformation out of the category of modules over a
Noetherian commutative ring into an abelian category with exact filtered colimits.
If `F` is left exact and preserves filtered colimits and
`G` preserves monomorphisms, then monicity of `η.app` can be checked on the prime
quotients alone. Over a domain of dimension at most one it suffices to test the
fraction field and the quotients by maximal ideals.

The argument generalizes the coefficient reduction in Lan, *Arithmetic compactifications
of PEL-type Shimura varieties*, proof of Proposition 7.1.2.14. A Fourier–Jacobi expansion
takes values in an invariant submodule of an infinite product. Only the source of the
expansion has to commute with filtered colimits.

The finite step uses Mathlib's
`IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime`. The passage to all modules
uses `TauCeti.ModuleCat.submoduleCoconeIsColimit` for the spans of finite subsets.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.NatTrans

universe u v

variable {C : Type*} [Category* C]

/-- Monicity on finitely generated modules implies monicity on arbitrary modules if the
source preserves filtered colimits, the target preserves monomorphisms, and filtered
colimits in the receiving category are exact. The ring need not be Noetherian. -/
theorem mono_app_of_forall_finite {R : Type*} [Ring R]
    [HasFilteredColimitsOfSize.{v, v} C] [AB5OfSize.{v, v} C]
    {F G : ModuleCat.{v} R ⥤ C} [PreservesFilteredColimitsOfSize.{v, v} F]
    [G.PreservesMonomorphisms] (η : F ⟶ G)
    (h : ∀ N : ModuleCat.{v} R, Module.Finite R N → Mono (η.app N))
    (M : ModuleCat.{v} R) : Mono (η.app M) := by
  let K (s : Finset M) := Submodule.span R (s : Set M)
  have hK : Monotone K := fun _ _ hst ↦ Submodule.span_mono (Finset.coe_subset.mpr hst)
  have htop : ⨆ s, K s = ⊤ := by
    refine top_unique fun x _ ↦ Submodule.mem_iSup_of_mem ({x} : Finset M) ?_
    exact Submodule.subset_span (by simp)
  let c := TauCeti.ModuleCat.submoduleCocone K hK ⊤ htop
  have hc : IsColimit c := TauCeti.ModuleCat.submoduleCoconeIsColimit K hK ⊤ htop
  -- Compare directly with the constant diagram at G(⊤), avoiding a colimit of G.
  let α := Functor.whiskerLeft (TauCeti.ModuleCat.submoduleFunctor K hK) η ≫ (G.mapCocone c).ι
  have (s : Finset M) : Mono (α.app s) := by
    have : Mono (c.ι.app s) := by
      have hpt := TauCeti.ModuleCat.submoduleCocone_pt K hK ⊤ htop
      rw [← mono_comp_iff_of_mono _ (eqToHom hpt),
        ← mono_comp_iff_of_isIso (eqToHom (TauCeti.ModuleCat.submoduleFunctor_obj K hK s).symm),
        TauCeti.ModuleCat.submoduleCocone_ι_app]
      exact (ModuleCat.mono_iff_injective _).2 (Submodule.inclusion_injective le_top)
    have : Mono (η.app ((TauCeti.ModuleCat.submoduleFunctor K hK).obj s)) := by
      rw [TauCeti.ModuleCat.submoduleFunctor_obj]
      exact h _ (Module.Finite.iff_fg.mpr (Submodule.fg_span s.finite_toSet))
    exact mono_comp (η.app _) (G.map (c.ι.app s))
  have := NatTrans.mono_of_mono_app α
  have := IsFiltered.isConnected (Finset M)
  have htopMono : Mono (η.app c.pt) := colim.map_mono' α (isColimitOfPreserves F hc)
    (isColimitConstCocone _ _) _ (fun s ↦ by
      rw [constCocone_ι, NatTrans.id_app, Category.comp_id]
      exact η.naturality (c.ι.app s))
  rw [TauCeti.ModuleCat.submoduleCocone_pt] at htopMono
  exact mono_of_mono_fac (η.naturality (Submodule.topEquiv (R := R) (M := M)).toModuleIso.inv).symm

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [Abelian C]

/-- Prime filtration test on finitely generated modules. Linear equivalences to
prime quotients allow the module universe to differ from that of the ring. Neither
functor has to preserve filtered colimits. -/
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

variable [HasFilteredColimitsOfSize.{u, u} C] [AB5OfSize.{u, u} C]
  {F G : ModuleCat.{u} R ⥤ C} [PreservesFiniteLimits F]
  [PreservesFilteredColimitsOfSize.{u, u} F] [G.PreservesMonomorphisms]

/-- A natural transformation from a left exact functor preserving filtered colimits to a
functor preserving monomorphisms is pointwise monic if it is monic on all prime quotients. -/
theorem mono_app_of_mono_primeQuotient (η : F ⟶ G)
    (h : ∀ p : PrimeSpectrum R, Mono (η.app (ModuleCat.of R (R ⧸ p.asIdeal))))
    (M : ModuleCat.{u} R) : Mono (η.app M) := by
  refine η.mono_app_of_forall_finite ?_ M
  intro N hN
  refine η.mono_app_of_finite_of_mono_primeQuotient ?_ N
  intro P p e
  have := h p
  exact mono_of_mono_fac (η.naturality e.toModuleIso.hom).symm

/-- Over a Noetherian domain of dimension at most one, in particular a field or a Dedekind
domain, the fraction field and the residue fields at maximal ideals suffice. -/
theorem mono_app_of_mono_fractionRing_of_mono_maximalQuotient
    [Ring.KrullDimLE 1 R] {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
    (η : F ⟶ G) (hK : Mono (η.app (ModuleCat.of R K)))
    (h : ∀ I : Ideal R, I.IsMaximal → Mono (η.app (ModuleCat.of R (R ⧸ I))))
    (M : ModuleCat.{u} R) : Mono (η.app M) := by
  have : IsDomain R := Function.Injective.isDomain (algebraMap R K) (IsFractionRing.injective R K)
  refine η.mono_app_of_mono_primeQuotient ?_ M
  intro p
  by_cases hp : p.asIdeal = ⊥
  · let i := ModuleCat.ofHom (Algebra.linearMap R K)
    have : Mono i := (ModuleCat.mono_iff_injective _).2 (IsFractionRing.injective R K)
    let e := (Submodule.quotEquivOfEqBot p.asIdeal hp).toModuleIso
    exact mono_of_mono_fac (η.naturality (e.hom ≫ i)).symm
  · exact h _ (p.asIdeal.isMaximal_of_isPrime_of_ne_bot hp)

end CategoryTheory.NatTrans
