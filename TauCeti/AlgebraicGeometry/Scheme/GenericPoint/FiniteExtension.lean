/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import TauCeti.RingTheory.AlgebraicIndependent.FiniteExtension

/-!
# Generic points over finite extensions of a field of infinite transcendence degree

Let `k` be a field, `E` a finitely generated `k`-algebra, `X` an integral scheme locally of finite
type over `E`, and `Ω` a field extension of `k` of infinite transcendence degree. Then the generic
point of `X` is the image of a morphism `Spec K ⟶ X`, for some finite field extension `K` of `Ω`,
lying over a ring map `E → K` which extends `k → Ω → K`
(`TauCeti.AlgebraicGeometry.Scheme.exists_Spec_finite_genericPoint`).

The coordinate ring `A` of a nonempty affine open subset of `X` is a finitely generated `k`-domain,
so it embeds over `k` into a finite extension `K` of `Ω`
(`TauCeti.exists_injective_algHom_of_trdeg_le`). The kernel of `A → K` is the zero ideal, the
generic point of `Spec A`, and the open immersion `Spec A ⟶ X` maps it to the generic point of `X`.

The transcendence of `Ω` cannot be dropped. If `Ω` is algebraic over `k`, then so is every finite
extension `K` of `Ω`, and the image of any morphism `Spec K ⟶ X` over `k` is a point with residue
field algebraic over `k`, that is, a closed point; it is not the generic point unless `X` is a
single point. For a flag variety over a finite extension of `ℚ_p`, the field `Ω` is the completed
maximal unramified extension of `ℚ_p`, of infinite transcendence degree.

## Main results

* `TauCeti.AlgebraicGeometry.Scheme.exists_Spec_finite_genericPoint`: the generic point of an
  integral scheme locally of finite type over `E` is defined over a finite extension of `Ω`.

## References

* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig
  varieties*, arXiv:2208.07195v3, Lemma 5.10.
-/

public section

open AlgebraicGeometry CategoryTheory Cardinal

universe u

namespace TauCeti.AlgebraicGeometry.Scheme

/-- Let `k` be a field, `E` a finitely generated `k`-algebra (for instance a finite field extension
of `k`), `X` an integral scheme locally of finite type over `E`, and `Ω` a field extension of `k` of
infinite transcendence degree. Then there are a finite field extension `K` of `Ω`, a ring map
`ι : E → K` extending `k → Ω → K`, and a morphism `Spec K ⟶ X` over `ι` whose image is the generic
point of `X`. -/
theorem exists_Spec_finite_genericPoint {k E Ω : Type u} [Field k] [CommRing E] [Algebra k E]
    [Algebra.FiniteType k E] [Field Ω] [Algebra k Ω] (hΩ : ℵ₀ ≤ Algebra.trdeg k Ω)
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of E)) [LocallyOfFiniteType f] :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra Ω K) (_ : Module.Finite Ω K) (ι : E →+* K)
      (g : Spec (.of K) ⟶ X), ι.comp (algebraMap k E) = (algebraMap Ω K).comp (algebraMap k Ω) ∧
      g ≫ f = Spec.map (CommRingCat.ofHom ι) ∧ ∀ z, g z = genericPoint X := by
  obtain ⟨_, ⟨U, hU : IsAffineOpen U, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  have : Nonempty U := ⟨⟨_, hxU⟩⟩
  have e : U ≤ f ⁻¹ᵁ ⊤ := by simp
  -- The coordinate ring `Γ(X, U)` is a finitely generated domain over `E`, hence over `k`.
  let ψ : E →+* Γ(X, U) := (f.appLE ⊤ U e).hom.comp (Scheme.ΓSpecIso (.of E)).inv.hom
  let _ : Algebra k Γ(X, U) := (ψ.comp (algebraMap k E)).toAlgebra
  have hft : Algebra.FiniteType k Γ(X, U) := by
    have h₁ : (f.appLE ⊤ U e).hom.FiniteType :=
      HasRingHomProperty.appLE (P := @LocallyOfFiniteType) (f := f) ‹_›
        ⟨⊤, isAffineOpen_top (Spec (.of E))⟩ ⟨U, hU⟩ e
    have h₂ : (Scheme.ΓSpecIso (.of E)).inv.hom.FiniteType :=
      .of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of E)).inv).2
    exact (h₁.comp h₂).comp (RingHom.finiteType_algebraMap.2 ‹_›)
  obtain ⟨K, _, _, _, _, _, h, hh⟩ := exists_injective_algHom_of_trdeg_le (k := k) (A := Γ(X, U))
    (Ω := Ω) (trdeg_lt_aleph0_of_finiteType.le.trans hΩ)
  refine ⟨K, inferInstance, inferInstance, inferInstance, h.toRingHom.comp ψ,
    Spec.map (CommRingCat.ofHom h.toRingHom) ≫ hU.fromSpec, ?_, ?_, fun z ↦ ?_⟩
  · ext c
    exact (h.commutes c).trans (IsScalarTower.algebraMap_apply k Ω K c)
  · rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU e,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp]
    -- Both sides are `Spec.map` of the composite `E ≅ Γ(Spec E, ⊤) → Γ(X, U) → K`.
    simp only [ψ, CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, Category.assoc]
  · -- The kernel of `Γ(X, U) → K` is zero, the generic point of `Spec Γ(X, U)`.
    have hz : Spec.map (CommRingCat.ofHom h.toRingHom) z = genericPoint (Spec Γ(X, U)) := by
      rw [genericPoint_eq_bot_of_affine, Spec.map_apply]
      refine PrimeSpectrum.ext ((PrimeSpectrum.comap_asIdeal _ _).trans ?_)
      have := (z : PrimeSpectrum K).isPrime
      rw [Ideal.eq_bot_of_prime (z : PrimeSpectrum K).asIdeal]
      exact Ideal.comap_bot_of_injective _ hh
    rw [Scheme.Hom.comp_apply, hz]
    exact genericPoint_eq_of_isOpenImmersion hU.fromSpec

end TauCeti.AlgebraicGeometry.Scheme
