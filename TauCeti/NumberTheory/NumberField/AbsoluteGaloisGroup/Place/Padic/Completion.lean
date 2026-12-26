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
embedding to the separable closures (`AlgHom.restrictSeparableClosure`),
`TauCeti.absoluteGaloisGroupMap τ` is this isomorphism. So every element `g` of `D_Q` is the
image of some `σ ∈ G_{K_v}`, and if `g` lies in the inertia group `I_Q` then `σ` lies in
`TauCeti.inertiaSubgroup K_v`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.exists_absoluteGaloisGroupMap_eq_of_mem_decompositionGroup`:
  there is an embedding `τ : Kˢ →ₐ[K] K_vˢ` such that every element of `D_Q` is the image of some
  `σ ∈ G_{K_v}`, with `σ ∈ I_{K_v}` if the element lies in `I_Q`.
* `exists_decompositionGroup_eq_map_conj_range_absoluteGaloisGroup_map`, in the same namespace:
  `D_Q` is conjugate in `G_K` to the image of Mathlib's `Field.absoluteGaloisGroup.map`.
-/

public section

noncomputable section

open NumberField PadicAlgCl TauCeti TauCeti.GaloisRep TauCeti.PadicAlgCl

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K]

/-- **Decomposition and inertia groups arise from the local Galois group.** For a finite place `v`
of a number field `K` and a prime `Q` of the integral closure of `𝓞 K` in `K^alg` lying over `v`,
there is an embedding `τ : Kˢ →ₐ[K] K_vˢ` of separable closures such that every element of
`decompositionGroup K Q` is the image of some `σ ∈ Field.absoluteGaloisGroup K_v`, with
`σ ∈ inertiaSubgroup K_v` whenever `g ∈ inertiaGroup K Q`. -/
theorem exists_absoluteGaloisGroupMap_eq_of_mem_decompositionGroup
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
  have : Fact (ringChar (𝓞 K ⧸ v.asIdeal)).Prime := ⟨CharP.prime_ringChar _⟩
  obtain ⟨e, he, hv⟩ := ValuationSubring.exists_padicEmbedding_of_liesOver v Q
  rw [← hv]
  -- Take `τ` along `K^alg → K_v^alg`, and lift `g ∈ D_Q` through `G_{K_v} ≃ D_Q`.
  refine ⟨(toAlgebraicClosureAdicCompletion K e).restrictSeparableClosure, fun g hg ↦ ?_⟩
  rw [decompositionGroup_eq_decompositionSubgroup, ← he] at hg
  obtain ⟨σ, hσ⟩ := (absoluteGaloisGroupEquivDecompositionSubgroup K e).surjective ⟨g, hg⟩
  refine ⟨σ,
    (ContinuousMulEquiv.symm_apply_eq _).mpr
      ((absoluteGaloisGroupMap_restrictSeparableClosure_eq_iff _).mpr fun x ↦ ?_), fun hgI ↦ ?_⟩
  · -- The isomorphism `G_{K_v} ≃ D_Q` is intertwined with `K^alg → K_v^alg`.
    have h := toAlgebraicClosureAdicCompletion_absoluteGaloisGroupEquivDecompositionSubgroup_apply
      K e σ x
    rw [hσ] at h
    exact h.symm
  · -- It matches the inertia groups.
    rw [inertiaGroup_eq_map_inertiaSubgroup, ← he] at hgI
    rw [mem_inertiaSubgroup_iff_absoluteGaloisGroupEquivDecompositionSubgroup_mem K e, hσ]
    exact (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)).mp hgI

/-- **The decomposition group at `Q` is conjugate to the image of the local Galois group** under
Mathlib's `Field.absoluteGaloisGroup.map`: there is `a ∈ G_K` such that `D_Q` is the conjugate by
`a` of the image of `G_{K_v}`. -/
theorem exists_decompositionGroup_eq_map_conj_range_absoluteGaloisGroup_map
    (v : HeightOneSpectrum (𝓞 K))
    (Q : Ideal (integralClosure (𝓞 K) (AlgebraicClosure K))) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    ∃ a : Field.absoluteGaloisGroup K, decompositionGroup K Q =
      (Field.absoluteGaloisGroup.map (algebraMap K (v.adicCompletion K)) :
        Field.absoluteGaloisGroup (v.adicCompletion K) →* _).range.map
          (MulAut.conj a).toMonoidHom := by
  have : Fact (ringChar (𝓞 K ⧸ v.asIdeal)).Prime := ⟨CharP.prime_ringChar _⟩
  obtain ⟨e, he, hv⟩ := ValuationSubring.exists_padicEmbedding_of_liesOver v Q
  rw [← hv]
  obtain ⟨a, ha⟩ := exists_absoluteGaloisGroup_map_eq_conj (algebraMap K _)
    (toAlgebraicClosureAdicCompletion K e).toRingHom
    (fun c ↦ ((toAlgebraicClosureAdicCompletion K e).commutes c).trans
      (IsScalarTower.algebraMap_apply K _ _ c))
    (fun σ ↦ (absoluteGaloisGroupEquivDecompositionSubgroup K e σ).val)
    (toAlgebraicClosureAdicCompletion_absoluteGaloisGroupEquivDecompositionSubgroup_apply K e)
  -- `a` compares the embedding of `K^alg` that Mathlib chooses with the one that induces `Q`.
  have hcancel (x : Field.absoluteGaloisGroup K) : MulAut.conj a (a⁻¹ * x * a) = x := by
    simp [mul_assoc]
  have hconj σ := (congrArg (MulAut.conj a) (ha σ)).trans (hcancel _)
  refine ⟨a, SetLike.ext fun g ↦ ?_⟩
  rw [decompositionGroup_eq_decompositionSubgroup, ← he]
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := (absoluteGaloisGroupEquivDecompositionSubgroup K e).surjective ⟨g, hg⟩
    exact Subgroup.mem_map.2 ⟨_, ⟨σ, rfl⟩, (hconj σ).trans (congrArg Subtype.val hσ)⟩
  · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
    exact (hconj σ).symm ▸ (absoluteGaloisGroupEquivDecompositionSubgroup K e σ).property

end IsDedekindDomain.HeightOneSpectrum
