/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding
public import TauCeti.NumberTheory.NumberField.LocalGlobal.FinitePadicExtension
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Local norms and p-adic embeddings of a number field

Let `Ω` be a normed extension of `ℚ_p`. The embeddings of a number field
`K` into `Ω` are partitioned by their induced primes `v` over `p`. The part at `v` identifies
with the embeddings of `K_v` over `ℚ_p`. The algebra structure on `K_v` is given by
`IsDedekindDomain.HeightOneSpectrum.finitePadicExtensionOfLiesOver`.

Extension uses `RingHom.adicCompletionAlgHom`, the `ℚ_p`-algebra form of
`RingHom.adicCompletionExtension`. Conversely, restriction recovers the place:
powers of an integer in the prime ideal converge to zero in the completion, hence also in
`Ω` by continuity. Density then determines the extension. When `Ω` is algebraically closed,
`Algebra.norm_eq_prod_embeddings` turns this partition into a product formula, allowing a
different integer exponent on the norm of each completion.

The decomposition of embeddings also holds when the target is a domain over `ℚ_p`
without a chosen norm. Use the spectral norm on its algebraic part.
For the decomposition by places see J. Neukirch, *Algebraic Number Theory*, Chapter II, §8.
-/

public section

open NumberField IsDedekindDomain HeightOneSpectrum
open scoped NumberField AdicCompletionExtension

namespace TauCeti.NumberField

variable (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]

variable (Ω : Type*) [NormedField Ω] [NormedAlgebra ℚ_[p] Ω]

local notation "vₚ" => Equiv.symm (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
  (Subtype.mk p Fact.out)
local notation "𝒱" => {w : HeightOneSpectrum (𝓞 K) //
  Ideal.LiesOver (HeightOneSpectrum.asIdeal w) (HeightOneSpectrum.asIdeal vₚ)}

attribute [local instance] IsDedekindDomain.HeightOneSpectrum.finitePadicExtensionOfLiesOver

/-- A local embedding restricts to a global embedding inducing the original prime. -/
theorem padicPrime_comp_algebraMap_adicCompletion (v : 𝒱)
    (g : v.val.adicCompletion K →ₐ[ℚ_[p]] Ω) :
    (g.toRingHom.comp (algebraMap K (v.val.adicCompletion K))).padicPrime p = v.val := by
  apply HeightOneSpectrum.asIdeal_injective
  symm
  apply v.val.isMaximal.eq_of_le (HeightOneSpectrum.isPrime _).ne_top
  intro x hx
  rw [RingHom.mem_padicPrime_iff, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]
  have hx' : ‖algebraMap K (v.val.adicCompletion K) (x : K)‖ < 1 :=
    (FinitePlace.norm_lt_one_iff_mem K v.val x).mpr hx
  have hg : Continuous g := g.toLinearMap.continuous_of_finiteDimensional
  have h := (hg.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr hx')
  simpa only [Function.comp_def, map_zero, map_pow, tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
    using h

/-- Restriction to the number field distinguishes the local embeddings at all primes over
`p`, even when the target does not contain every conjugate. -/
private theorem injective_restrict_adicCompletion :
    Function.Injective (fun z : Σ v : 𝒱, (v.val.adicCompletion K →ₐ[ℚ_[p]] Ω) ↦
      z.2.toRingHom.comp (algebraMap K (z.1.val.adicCompletion K))) := by
  rintro ⟨v, g⟩ ⟨w, h⟩ he
  have hv : v = w := by
    apply Subtype.ext
    rw [← padicPrime_comp_algebraMap_adicCompletion K p Ω v g,
      ← padicPrime_comp_algebraMap_adicCompletion K p Ω w h]
    exact congrArg (fun σ : K →+* Ω ↦ σ.padicPrime p) he
  subst w
  have hgh : g = h := by
    apply DFunLike.coe_injective
    exact (HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 K) K v.val).equalizer
      g.toLinearMap.continuous_of_finiteDimensional h.toLinearMap.continuous_of_finiteDimensional
      (funext fun x ↦ DFunLike.congr_fun he x)
  rw [hgh]

/-- Every embedding `K → Ω` corresponds to a place `v` over `p` and an embedding
`K_v → Ω` over `ℚ_p`. The place is the prime induced by the original embedding,
and the local embedding agrees with it on `K`. -/
theorem exists_equiv_sigma_adicCompletion :
    ∃ e : (K →+* Ω) ≃
        (Σ v : 𝒱, (v.val.adicCompletion K →ₐ[ℚ_[p]] Ω)),
      ∀ σ, (e σ).1.val = σ.padicPrime p ∧
        ∀ x : K, (e σ).2 (algebraMap K ((e σ).1.val.adicCompletion K) x) = σ x := by
  let V : (K →+* Ω) → 𝒱 := fun σ ↦ ⟨σ.padicPrime p, inferInstance⟩
  have hex (σ : K →+* Ω) :
      ∃ g : (V σ).val.adicCompletion K →ₐ[ℚ_[p]] Ω,
        ∀ x : K, g (algebraMap K ((V σ).val.adicCompletion K) x) = σ x := by
    exact ⟨σ.adicCompletionAlgHom p, σ.adicCompletionAlgHom_algebraMap p⟩
  choose g hg using hex
  let f : (K →+* Ω) →
      (Σ v : 𝒱, (v.val.adicCompletion K →ₐ[ℚ_[p]] Ω)) := fun σ ↦ ⟨V σ, g σ⟩
  let res : (Σ v : 𝒱, (v.val.adicCompletion K →ₐ[ℚ_[p]] Ω)) → (K →+* Ω) :=
    fun z ↦ z.2.toRingHom.comp (algebraMap K (z.1.val.adicCompletion K))
  have hl : Function.LeftInverse res f := fun σ ↦ RingHom.ext (hg σ)
  have hr : Function.RightInverse res f := fun z ↦
    injective_restrict_adicCompletion K p Ω (hl (res z))
  exact ⟨⟨f, res, hl, hr⟩, fun σ ↦ ⟨rfl, hg σ⟩⟩

section

variable {K p} (v : HeightOneSpectrum (𝓞 K)) [hv : v.asIdeal.LiesOver
  ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).asIdeal]

/-- Restriction to the number field identifies the embeddings of the completion
at `v` with the global embeddings inducing `v`. -/
noncomputable def adicCompletionEmbeddingEquiv :
    (v.adicCompletion K →ₐ[ℚ_[p]] Ω) ≃ {σ : K →+* Ω // σ.padicPrime p = v} :=
  Equiv.ofBijective (fun τ ↦ ⟨τ.toRingHom.comp (algebraMap K (v.adicCompletion K)),
    padicPrime_comp_algebraMap_adicCompletion K p Ω ⟨v, hv⟩ τ⟩) <| by
    constructor
    · intro τ υ h
      have e : (⟨⟨v, hv⟩, τ⟩ : Σ w : 𝒱, (w.val.adicCompletion K →ₐ[ℚ_[p]] Ω)) =
          ⟨⟨v, hv⟩, υ⟩ :=
        injective_restrict_adicCompletion K p Ω (congrArg Subtype.val h)
      exact eq_of_heq (Sigma.mk.inj e).2
    · rintro ⟨σ, rfl⟩
      refine ⟨σ.adicCompletionAlgHom p, Subtype.ext (RingHom.ext fun x ↦ ?_)⟩
      exact σ.adicCompletionAlgHom_algebraMap p x

@[simp]
theorem adicCompletionEmbeddingEquiv_apply (τ : v.adicCompletion K →ₐ[ℚ_[p]] Ω) (x : K) :
    (adicCompletionEmbeddingEquiv (p := p) Ω v τ).val x = τ (algebraMap K (v.adicCompletion K) x) :=
  (rfl)

@[simp]
theorem adicCompletionEmbeddingEquiv_symm_apply
    (σ : {σ : K →+* Ω // σ.padicPrime p = v}) (x : K) :
    (adicCompletionEmbeddingEquiv (p := p) Ω v).symm σ (algebraMap K (v.adicCompletion K) x) =
      σ.val x := by
  rw [← adicCompletionEmbeddingEquiv_apply, Equiv.apply_symm_apply]

end

variable [IsAlgClosed Ω]

/-- The product of local norms of `x` over places above `p`, raised to arbitrary integer
weights, equals the product of `σ x` over all `p`-adic embeddings, with each exponent taken
at the prime induced by `σ`. Weights need only be specified above `p`. The equality holds
also for `x = 0`. -/
theorem algebraMap_prod_norm_adicCompletion_eq_prod_embeddings
    [Fintype 𝒱] (k : 𝒱 → ℤ) (x : K) :
    letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
    algebraMap ℚ_[p] Ω (∏ v : 𝒱, Algebra.norm ℚ_[p]
      (algebraMap K (v.val.adicCompletion K) x) ^ k v) =
      ∏ σ : K →+* Ω, σ x ^ k ⟨σ.padicPrime p, inferInstance⟩ := by
  let _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
  obtain ⟨e, he⟩ := exists_equiv_sigma_adicCompletion K p Ω
  simp only [map_prod, map_zpow₀, Algebra.norm_eq_prod_embeddings ℚ_[p] Ω]
  simp_rw [← Finset.prod_zpow]
  rw [← Fintype.prod_sigma
    (fun z : Σ v : 𝒱, (v.val.adicCompletion K →ₐ[ℚ_[p]] Ω) ↦
      z.2 (algebraMap K (z.1.val.adicCompletion K) x) ^ k z.1)]
  refine (Fintype.prod_equiv e _ _ fun σ ↦ ?_).symm
  have hv : (e σ).1 = (⟨σ.padicPrime p, inferInstance⟩ : 𝒱) := Subtype.ext (he σ).1
  rw [(he σ).2, hv]

section

local notation "L" v:arg => HeightOneSpectrum.adicCompletion K (Subtype.val v)

/-- For any domain over the p-adic field, embeddings of the number field correspond to
pairs of a place above `p` and a local embedding at that place, with inverse given by
restriction. Both kinds of embedding land in the algebraic part of the domain, so no
choice of norm on the domain is necessary. -/
theorem exists_equiv_sigma_adicCompletion_of_isDomain
    (A : Type*) [CommRing A] [IsDomain A] [Algebra ℚ_[p] A] :
    ∃ a : (K →+* A) ≃ (Σ v : 𝒱, (L v →ₐ[ℚ_[p]] A)),
      ∀ (σ : K →+* A) (x : K), (a σ).2 (algebraMap K (L (a σ).1) x) = σ x := by
  let F := integralClosure ℚ_[p] A
  let : Field F := (isField_of_isIntegral_of_isField' (R := ℚ_[p]) (Field.toIsField _)).toField
  let : Algebra ℚ A := ((algebraMap ℚ_[p] A).comp (algebraMap ℚ ℚ_[p])).toAlgebra
  let : NormedField F := spectralNorm.normedField ℚ_[p] F
  let : NormedAlgebra ℚ_[p] F := spectralNorm.normedAlgebra ℚ_[p] F
  have global_mem (σ : K →+* A) (x : K) : σ x ∈ F :=
    ((IsAlgebraic.algHom σ.toRatAlgHom (Algebra.IsAlgebraic.isAlgebraic x)).tower_top
      ℚ_[p]).isIntegral
  let g : (K →+* A) ≃ (K →+* F) := {
    toFun σ := σ.codRestrict F (global_mem σ)
    invFun σ := F.val.toRingHom.comp σ
    left_inv σ := RingHom.ext fun x ↦ RingHom.codRestrict_apply σ F (global_mem σ) x
    right_inv σ := RingHom.ext fun x ↦ Subtype.ext (by simp) }
  have local_mem (v : 𝒱) (τ : L v →ₐ[ℚ_[p]] A) (x : L v) : τ x ∈ F :=
    (IsAlgebraic.algHom τ (Algebra.IsAlgebraic.isAlgebraic x)).isIntegral
  let l (v : 𝒱) : (L v →ₐ[ℚ_[p]] F) ≃ (L v →ₐ[ℚ_[p]] A) := {
    toFun τ := F.val.comp τ
    invFun τ := τ.codRestrict F (local_mem v τ)
    left_inv τ := AlgHom.ext fun x ↦ Subtype.ext
      (AlgHom.coe_codRestrict (F.val.comp τ) F (local_mem v (F.val.comp τ)) x)
    right_inv τ := AlgHom.ext fun x ↦ AlgHom.coe_codRestrict τ F (local_mem v τ) x }
  obtain ⟨a, ha⟩ := exists_equiv_sigma_adicCompletion K p F
  refine ⟨(g.trans a).trans (Equiv.sigmaCongrRight l), fun σ x ↦ ?_⟩
  exact congrArg F.val ((ha (g σ)).2 x)

end

end TauCeti.NumberField
