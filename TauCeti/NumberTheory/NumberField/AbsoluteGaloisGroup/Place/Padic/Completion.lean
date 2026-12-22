/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Basic

/-!
# Decomposition and inertia groups via the local completion

Let `K` be a number field, `v` a finite place of `K` with completion `K_v`, and `Q` a prime ideal
of the integral closure of `𝓞 K` in `K^alg` lying over `v`. An embedding
`τ : Kˢ →ₐ[K] K_vˢ` of separable closures induces a map
`TauCeti.absoluteGaloisGroupMap τ : G_{K_v} → G_K` (read on Mathlib's absolute Galois groups
through `TauCeti.absoluteGaloisGroupRestrictEquiv`).

Choose an embedding `e : K^alg →+* PadicAlgCl p` whose pullback of
`PadicAlgCl.integerValuationSubring p` is the valuation subring at `Q`. It induces an isomorphism
`G_{K_v} ≃ D_Q` that matches the inertia groups
(`TauCeti.PadicAlgCl.absoluteGaloisGroupEquivDecompositionSubgroup`), and it embeds `K^alg` in
`K_v^alg` (`TauCeti.PadicAlgCl.toAlgebraicClosureAdicCompletion`). For `τ` the restriction of that
embedding to the separable closures, `TauCeti.absoluteGaloisGroupMap τ` is this isomorphism. So
every element `g` of `D_Q` is the image of some `σ ∈ G_{K_v}`, and if `g` lies in the inertia group
`I_Q` then `σ` lies in `TauCeti.inertiaSubgroup K_v`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.exists_separableClosure_hom_decompositionGroup`: there is an
  embedding `τ : Kˢ →ₐ[K] K_vˢ` such that every element of `D_Q` is the image of some
  `σ ∈ G_{K_v}`, with `σ ∈ I_{K_v}` if the element lies in `I_Q`.
-/

public section

noncomputable section

open NumberField PadicAlgCl TauCeti TauCeti.GaloisRep TauCeti.PadicAlgCl

namespace TauCeti

/-- An embedding `τ₀ : K^alg → L^alg` over `K` restricts to an embedding `τ : Kˢ → Lˢ` of separable
closures, and the map `G_L → G_K` along `τ` sends `σ` to any `g` that `τ₀` intertwines with `σ`. -/
private theorem exists_separableClosure_hom_absoluteGaloisGroupMap_eq {K L : Type*} [Field K]
    [Field L] [Algebra K L] (τ₀ : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    ∃ τ : SeparableClosure K →ₐ[K] SeparableClosure L,
      ∀ (σ : Gal(AlgebraicClosure L/L)) (g : Gal(AlgebraicClosure K/K)),
        (∀ x, τ₀ (g x) = σ (τ₀ x)) →
        (absoluteGaloisGroupRestrictEquiv K).symm
          (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv L σ)) = g := by
  let ι := τ₀.comp (separableClosure K (AlgebraicClosure K)).val
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L :=
    ι.codRestrict ((separableClosure L (AlgebraicClosure L)).toSubalgebra.restrictScalars K)
      fun x ↦ ((Algebra.IsSeparable.isSeparable K x).map (f := ι) ι.injective).tower_top L
  have hτ (x : SeparableClosure K) : (τ x : AlgebraicClosure L) = τ₀ x :=
    AlgHom.coe_codRestrict _ _ _ x
  refine ⟨τ, fun σ g h ↦ (ContinuousMulEquiv.symm_apply_eq _).mpr ?_⟩
  refine (absoluteGaloisGroupMap_eq_iff τ).mpr fun x ↦ Subtype.ext ?_
  rw [coe_absoluteGaloisGroupRestrictEquiv_apply, hτ, hτ,
    coe_absoluteGaloisGroupRestrictEquiv_apply]
  exact (h x).symm

end TauCeti

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K]

/-- **Decomposition and inertia groups arise from the local Galois group.** For a finite place `v`
of a number field `K` and a prime `Q` of the integral closure of `𝓞 K` in `K^alg` lying over `v`,
there is an embedding `τ : Kˢ →ₐ[K] K_vˢ` of separable closures such that every element of
`decompositionGroup K Q` is the image of some `σ ∈ Field.absoluteGaloisGroup K_v`, with
`σ ∈ inertiaSubgroup K_v` whenever `g ∈ inertiaGroup K Q`. -/
theorem exists_separableClosure_hom_decompositionGroup
    (v : HeightOneSpectrum (𝓞 K))
    (Q : Ideal (integralClosure (𝓞 K) (AlgebraicClosure K))) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    ∃ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
      ∀ g ∈ decompositionGroup K Q,
        ∃ σ : Field.absoluteGaloisGroup (v.adicCompletion K),
          (absoluteGaloisGroupRestrictEquiv K).symm
            (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv _ σ)) = g ∧
          (g ∈ inertiaGroup K Q → σ ∈ inertiaSubgroup (v.adicCompletion K)) := by
  -- Realize the valuation subring at `Q` as the pullback of the integers along
  -- `e : K^alg →+* PadicAlgCl p`; then `v` is the place of `K` induced by `e`.
  obtain ⟨p, -, -, hpv, hp, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  have : Fact p.Prime := ⟨hp⟩
  have hQv : (Q.valuationSubringAtPrime (AlgebraicClosure K)).IsCenteredAt v.asIdeal := by
    rw [Ideal.LiesOver.over (P := Q) (p := v.asIdeal)]
    exact Ideal.isCenteredAt_valuationSubringAtPrime.under
  have hAv : (Q.valuationSubringAtPrime (AlgebraicClosure K)).LiesOver v := hQv
  obtain ⟨e, he⟩ := hAv.exists_comap_integerValuationSubring_eq p hpv
  obtain rfl : (e.comp (algebraMap K (AlgebraicClosure K))).padicPrime p = v :=
    ValuationSubring.LiesOver.unique _
      (ValuationSubring.liesOver_comap_integerValuationSubring (K := K) p e rfl) (he.symm ▸ hAv)
  -- Take `τ` along `K^alg → K_v^alg`, and lift `g ∈ D_Q` through `G_{K_v} ≃ D_Q`.
  obtain ⟨τ, hτ⟩ := exists_separableClosure_hom_absoluteGaloisGroupMap_eq
    (toAlgebraicClosureAdicCompletion K e)
  refine ⟨τ, fun g hg ↦ ?_⟩
  rw [decompositionGroup_eq_decompositionSubgroup, ← he] at hg
  obtain ⟨σ, hσ⟩ := (absoluteGaloisGroupEquivDecompositionSubgroup K e).surjective ⟨g, hg⟩
  refine ⟨σ, hτ σ g fun x ↦ ?_, fun hgI ↦ ?_⟩
  · -- The isomorphism `G_{K_v} ≃ D_Q` is intertwined with `K^alg → K_v^alg`.
    have h := toAlgebraicClosureAdicCompletion_absoluteGaloisGroupEquivDecompositionSubgroup_apply
      K e σ x
    rwa [hσ] at h
  · -- It matches the inertia groups.
    rw [inertiaGroup_eq_map_inertiaSubgroup, ← he] at hgI
    rw [mem_inertiaSubgroup_iff_absoluteGaloisGroupEquivDecompositionSubgroup_mem K e, hσ]
    exact (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)).mp hgI

end IsDedekindDomain.HeightOneSpectrum
