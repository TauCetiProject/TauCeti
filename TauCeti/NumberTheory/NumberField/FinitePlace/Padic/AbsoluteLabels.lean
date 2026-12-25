/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Norm

import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Local labels for homomorphisms from a number field algebra

Let `K` be a number field and `E` a `K`-algebra, typically an algebraic closure of `K`.
Fix a ring isomorphism `ι : C ≃+* Ω` with `Ω` an integral domain over `ℚ_[p]`.
For each place `v` above `p` and local embedding `τ : Kᵥ → Ω` over `ℚ_[p]`, suppose
given an isomorphism `j v τ` from the algebraic closure of `Kᵥ` to `Ω` extending `τ`.
This family is a hypothesis. If any `τ` exists, the hypothesis forces `Ω` to be an
algebraic closure of `ℚ_[p]`, since `Kᵥ` is finite over `ℚ_[p]`.

A ring homomorphism `σ : E → C` determines a unique triple `(v, τ, e)` with
`ι ∘ σ = j v τ ∘ e`, where `e` is a `K`-algebra map from `E` to the algebraic
closure of `Kᵥ`. For a field `E` these maps are embeddings. When `E` is the
algebraic closure of `K`, the same `e` can then be used to restrict
a global Galois action and to label an infinitesimal weight. The correspondence
requires no continuity of `ι` and no chosen norm on `Ω`.

See Buzzard and Gee, _The conjectural connections between automorphic representations
and Galois representations_, arXiv:1009.0785v3, Remark 3.2.3 (corrected version).
-/

public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField AdicCompletionExtension

namespace TauCeti.NumberField

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  {E : Type*} [Semiring E] [Algebra K E]
  {C : Type*} [Semiring C]

section

variable {Ω : Type*} [CommRing Ω] [IsDomain Ω] [Algebra ℚ_[p] Ω] (ι : C ≃+* Ω)

local notation "vₚ" => Equiv.symm (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
  (Subtype.mk p Fact.out : Nat.Primes)
local notation "𝒱" => {w : HeightOneSpectrum (𝓞 K) //
  Ideal.LiesOver (HeightOneSpectrum.asIdeal w) (HeightOneSpectrum.asIdeal vₚ)}
local notation "L" v:arg => HeightOneSpectrum.adicCompletion K (Subtype.val v)
local notation "Hom" v:arg => (L v →ₐ[ℚ_[p]] Ω)
local notation "Emb" v:arg => (E →ₐ[K] AlgebraicClosure (L v))

variable (j : ∀ v : {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).asIdeal},
    (v.val.adicCompletion K →ₐ[ℚ_[p]] Ω) → AlgebraicClosure (v.val.adicCompletion K) ≃+* Ω)
  (hj : ∀ v τ x, j v τ (algebraMap (v.val.adicCompletion K) _ x) = τ x)

-- A norm on Ω need not be given. All embeddings in the place decomposition land
-- in its algebraic part, which carries the extension of the p-adic norm.
private theorem exists_localLabelEquiv :
    ∃ a : (K →+* Ω) ≃ (Σ v : 𝒱, Hom v),
      ∀ (σ : K →+* Ω) (x : K), (a σ).2 (algebraMap K (L (a σ).1) x) = σ x := by
  let F := integralClosure ℚ_[p] Ω
  let : Field F := (isField_of_isIntegral_of_isField' (R := ℚ_[p]) (Field.toIsField _)).toField
  let : Algebra ℚ Ω := ((algebraMap ℚ_[p] Ω).comp (algebraMap ℚ ℚ_[p])).toAlgebra
  let : NormedField F := spectralNorm.normedField ℚ_[p] F
  let : NormedAlgebra ℚ_[p] F := spectralNorm.normedAlgebra ℚ_[p] F
  have global_mem (σ : K →+* Ω) (x : K) : σ x ∈ F :=
    ((IsAlgebraic.algHom σ.toRatAlgHom (Algebra.IsAlgebraic.isAlgebraic x)).tower_top
      ℚ_[p]).isIntegral
  let g : (K →+* Ω) ≃ (K →+* F) := {
    toFun σ := σ.codRestrict F (global_mem σ)
    invFun σ := F.val.toRingHom.comp σ
    left_inv σ := RingHom.ext fun x ↦ RingHom.codRestrict_apply σ F (global_mem σ) x
    right_inv σ := RingHom.ext fun x ↦ Subtype.ext (by simp) }
  have local_mem (v : 𝒱) (τ : Hom v) (x : L v) : τ x ∈ F :=
    (IsAlgebraic.algHom τ (Algebra.IsAlgebraic.isAlgebraic x)).isIntegral
  let l (v : 𝒱) : (L v →ₐ[ℚ_[p]] F) ≃ Hom v := {
    toFun τ := F.val.comp τ
    invFun τ := τ.codRestrict F (local_mem v τ)
    left_inv τ := AlgHom.ext fun x ↦ Subtype.ext
      (AlgHom.coe_codRestrict (F.val.comp τ) F (local_mem v (F.val.comp τ)) x)
    right_inv τ := AlgHom.ext fun x ↦ AlgHom.coe_codRestrict τ F (local_mem v τ) x }
  obtain ⟨a, ha⟩ := exists_equiv_sigma_adicCompletion K p F
  refine ⟨(g.trans a).trans (Equiv.sigmaCongrRight l), fun σ x ↦ ?_⟩
  exact congrArg F.val ((ha (g σ)).2 x)

include hj in
private theorem exists_adicCompletionAbsoluteLabelEquiv :
    ∃ d : (Σ v : 𝒱, Hom v × Emb v) ≃ (E →+* C),
      ∀ (v : 𝒱) (τ : Hom v) (e : Emb v) x, ι (d ⟨v, τ, e⟩ x) = j v τ (e x) := by
  obtain ⟨a, ha⟩ := exists_localLabelEquiv (K := K) (p := p) (Ω := Ω)
  let f : (Σ v : 𝒱, Hom v × Emb v) → (E →+* C) := fun z ↦
    ι.symm.toRingHom.comp ((j z.1 z.2.1).toRingHom.comp z.2.2.toRingHom)
  have hf (v : 𝒱) (τ : Hom v) (e : Emb v) (x : E) :
      ι (f ⟨v, τ, e⟩ x) = j v τ (e x) := ι.apply_symm_apply _
  let res (σ : E →+* C) :=
    ι.toRingHom.comp (σ.comp (algebraMap K E))
  have hs (z : Σ v : 𝒱, Hom v) (x : K) :
      a.symm z x = z.2 (algebraMap K (L z.1) x) := by
    obtain ⟨σ, rfl⟩ := a.surjective z
    rw [Equiv.symm_apply_apply]
    exact (ha σ x).symm
  have hr (v : 𝒱) (τ : Hom v) (e : Emb v) : a (res (f ⟨v, τ, e⟩)) = ⟨v, τ⟩ := by
    apply a.symm.injective
    rw [Equiv.symm_apply_apply]
    refine RingHom.ext fun x ↦ ?_
    simp only [res, RingHom.comp_apply, RingEquiv.coe_toRingHom]
    rw [hf, e.commutes, IsScalarTower.algebraMap_apply K (L v) (AlgebraicClosure (L v)), hj, hs]
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · rintro ⟨v, τ, e⟩ ⟨w, υ, e'⟩ h
    have h' := (hr v τ e).symm.trans ((congrArg (fun σ ↦ a (res σ)) h).trans (hr w υ e'))
    obtain ⟨rfl, hτ⟩ := Sigma.mk.inj h'
    cases hτ
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (AlgHom.ext fun x ↦ (j v τ).injective ?_)))
    rw [← hf, ← hf, h]
  · intro σ
    let z := a (res σ)
    let e : Emb z.1 := {
      toRingHom := (j z.1 z.2).symm.toRingHom.comp (ι.toRingHom.comp σ)
      commutes' x := by
        apply (j z.1 z.2).injective
        -- The raw function projection in `commutes'` hides both ring homomorphism
        -- applications from the simplifier. Expose them to cancel the equivalence.
        change j z.1 z.2 ((j z.1 z.2).symm (ι (σ _))) = _
        rw [RingEquiv.apply_symm_apply, IsScalarTower.algebraMap_apply K (L z.1)
          (AlgebraicClosure (L z.1)), hj]
        exact (ha (res σ) x).symm }
    refine ⟨⟨z.1, z.2, e⟩, RingHom.ext fun x ↦ ι.injective ?_⟩
    rw [hf]
    exact (j z.1 z.2).apply_symm_apply _

/-- Relative to `ι` and the given family `j v τ` extending the local embeddings `τ`,
the triple `(v, τ, e)` corresponds to the unique ring map `σ : E → C` satisfying
`ι ∘ σ = j v τ ∘ e`. Here `v` lies above `p` and `e` is a `K`-algebra map from `E` to the
algebraic closure of `Kᵥ`. -/
def adicCompletionAbsoluteLabelEquiv
    (hj : ∀ (v : 𝒱) (τ : Hom v) x, j v τ (algebraMap (L v) _ x) = τ x) :
    (Σ v : 𝒱, Hom v × Emb v) ≃ (E →+* C) :=
  (exists_adicCompletionAbsoluteLabelEquiv (E := E) ι j hj).choose

/-- The relation `ι ∘ σ = j v τ ∘ e` holds on all of `E`. -/
@[simp] theorem adicCompletionAbsoluteLabelEquiv_apply (v : 𝒱) (τ : Hom v) (e : Emb v)
    (x : E) :
    ι (adicCompletionAbsoluteLabelEquiv ι j hj ⟨v, τ, e⟩ x) = j v τ (e x) :=
  (exists_adicCompletionAbsoluteLabelEquiv (E := E) ι j hj).choose_spec v τ e x

/-- Precomposing the local map `e` by a `K`-algebra automorphism of `E`
precomposes the global label by that same automorphism. -/
theorem adicCompletionAbsoluteLabelEquiv_comp (v : 𝒱) (τ : Hom v) (e : Emb v)
    (γ : E ≃ₐ[K] E) :
    adicCompletionAbsoluteLabelEquiv ι j hj ⟨v, τ, e.comp γ.toAlgHom⟩ =
      (adicCompletionAbsoluteLabelEquiv ι j hj ⟨v, τ, e⟩).comp γ.toRingHom := by
  refine RingHom.ext fun x ↦ ι.injective ?_
  simp only [RingHom.comp_apply, adicCompletionAbsoluteLabelEquiv_apply, AlgHom.comp_apply,
    AlgEquiv.toAlgHom_apply, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv]

/-- Characterization of the inverse by the compatibility condition on the two maps. -/
theorem adicCompletionAbsoluteLabelEquiv_symm_apply_eq_iff (σ : E →+* C)
    (v : 𝒱) (τ : Hom v) (e : Emb v) :
    (adicCompletionAbsoluteLabelEquiv ι j hj).symm σ = ⟨v, τ, e⟩ ↔
      ∀ x, ι (σ x) = j v τ (e x) := by
  rw [Equiv.symm_apply_eq]
  constructor
  · rintro rfl x
    exact adicCompletionAbsoluteLabelEquiv_apply ι j hj v τ e x
  · intro h
    exact RingHom.ext fun x ↦ ι.injective
      ((h x).trans (adicCompletionAbsoluteLabelEquiv_apply ι j hj v τ e x).symm)

/-- In the inverse direction the recovered triple satisfies `j v τ ∘ e = ι ∘ σ`. -/
@[simp] theorem adicCompletionAbsoluteLabelEquiv_symm_apply (σ : E →+* C) (x : E) :
    j ((adicCompletionAbsoluteLabelEquiv ι j hj).symm σ).1
      ((adicCompletionAbsoluteLabelEquiv ι j hj).symm σ).2.1
      (((adicCompletionAbsoluteLabelEquiv ι j hj).symm σ).2.2 x) = ι (σ x) :=
  ((adicCompletionAbsoluteLabelEquiv_symm_apply_eq_iff ι j hj σ _ _ _).mp rfl x).symm

/-- The local embedding restricts on `K` to the transported global map. -/
@[simp] theorem adicCompletionAbsoluteLabelEquiv_symm_apply_algebraMap
    (σ : E →+* C) (x : K) :
    ((adicCompletionAbsoluteLabelEquiv ι j hj).symm σ).2.1 (algebraMap K _ x) =
      ι (σ (algebraMap K E x)) := by
  have h := adicCompletionAbsoluteLabelEquiv_symm_apply ι j hj σ (algebraMap K E x)
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K
    (L ((adicCompletionAbsoluteLabelEquiv ι j hj).symm σ).1) _ x, hj] at h
  exact h

end

variable {Ω : Type*} [NormedField Ω] [NormedAlgebra ℚ_[p] Ω] (ι : C ≃+* Ω)

variable (j : ∀ v : {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).asIdeal},
    (v.val.adicCompletion K →ₐ[ℚ_[p]] Ω) → AlgebraicClosure (v.val.adicCompletion K) ≃+* Ω)
  (hj : ∀ v τ x, j v τ (algebraMap (v.val.adicCompletion K) _ x) = τ x)

/-- The place of a global map is the prime induced on the number field. -/
@[simp] theorem adicCompletionAbsoluteLabelEquiv_symm_fst_val (σ : E →+* C) :
    ((adicCompletionAbsoluteLabelEquiv ι j hj).symm σ).1.val =
      (ι.toRingHom.comp (σ.comp (algebraMap K _))).padicPrime p := by
  let z := (adicCompletionAbsoluteLabelEquiv ι j hj).symm σ
  refine (padicPrime_comp_algebraMap_adicCompletion K p Ω z.1 z.2.1).symm.trans
    (congrArg (fun φ : K →+* Ω ↦ φ.padicPrime p) ?_)
  refine RingHom.ext fun x ↦ ?_
  simp only [z, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    RingEquiv.coe_toRingHom, adicCompletionAbsoluteLabelEquiv_symm_apply_algebraMap]

end TauCeti.NumberField
