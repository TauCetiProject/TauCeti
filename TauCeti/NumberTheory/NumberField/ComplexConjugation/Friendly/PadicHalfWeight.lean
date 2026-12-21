/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.FiniteInertia
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.Friendly.HalfWeight
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.PadicAlgCl
public import TauCeti.NumberTheory.NumberField.LocalGlobal.FinitePadicExtension
import Mathlib.Algebra.AlgebraicCard
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.AlgClEmbedding
import TauCeti.NumberTheory.Padics.HeightOneSpectrum

/-!
# Half-weight and the local norm at a self-conjugate place

The product of weighted local norms is indexed by the p-adic embeddings of a number field
in `TauCeti.NumberField.algebraMap_prod_norm_adicCompletion_eq_prod_embeddings`. Thus the
integer weight at a place above `p` determines the exponent on every embedding inducing
that place. The conjugation relation on these exponents gives twice the local weight at a
self-conjugate place, by transporting conjugations and using the existing theorem
`TauCeti.NumberField.two_nsmul_eq_of_isSelfConjugate`.

If the arithmetic Artin pullback of a local Galois character has logarithmic derivative
that local weight times the trace, it agrees with the half-weight power of the norm on
an open subgroup of the local units. This proves the final local step of the
Lawrence–Venkatesh friendly-place criterion (Lemma 2.8), taking the global conjugation
relation and the local logarithmic derivative identity as hypotheses.

## Main results

* `TauCeti.NumberField.two_nsmul_eq_of_isSelfConjugate_padicAlgCl`
* `TauCeti.NumberField.exists_openSubgroup_artinMap_eq_norm_zpow_of_isSelfConjugate`

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*, §2.4,
  proof of Lemma 2.8.
-/

public section

open NumberField IsDedekindDomain HeightOneSpectrum NumberField.ComplexEmbedding
open TauCeti.ClassFieldTheory
open scoped NumberField AdicCompletionExtension

namespace TauCeti.NumberField

variable {p : ℕ} [Fact p.Prime]

section HalfWeight

variable {K : Type*} [Field K] [NumberField K] {A : Type*} [AddRightCancelMonoid A]

/-- If `m (c ∘ σ) + m σ = w` for every complex conjugation `c` of the p-adic algebraic closure,
and `m` is constant on embeddings inducing the same prime as `σ`, then `2 • m σ = w` whenever
that prime is self-conjugate, in particular when it is friendly. -/
theorem two_nsmul_eq_of_isSelfConjugate_padicAlgCl
    {m : (K →+* PadicAlgCl p) → A} {w : A}
    (hm : ∀ c ∈ complexConjugations (PadicAlgCl p), ∀ σ, m ((c : _ →+* _).comp σ) + m σ = w)
    {σ : K →+* PadicAlgCl p}
    (hplace : ∀ σ', σ'.padicPrime p = σ.padicPrime p → m σ' = m σ)
    (hv : (σ.padicPrime p).IsSelfConjugate) :
    2 • m σ = w := by
  have : Countable (AlgebraicClosure ℚ) := Set.countable_univ_iff.mp
    ((Algebraic.countable ℚ (AlgebraicClosure ℚ)).mono fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x)
  let ιp : AlgebraicClosure ℚ →+* PadicAlgCl p :=
    (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p).toRingHom
  let m' (τ : K →+* AlgebraicClosure ℚ) : A := m (ιp.comp τ)
  have hm' (c : Gal(AlgebraicClosure ℚ/ℚ)) (hc : c ∈ complexConjugations _) (τ) :
      m' ((c : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ).comp τ) + m' τ = w := by
    obtain ⟨c', hc', hcomm⟩ :=
      exists_mem_complexConjugations_forall_apply_eq (p := p) (PadicAlgCl p) ιp hc
    have hcomp : (c' : PadicAlgCl p →+* PadicAlgCl p).comp (ιp.comp τ) =
        ιp.comp ((c : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ).comp τ) :=
      RingHom.ext fun x ↦ hcomm (τ x)
    simpa only [m', hcomp] using hm c' hc' (ιp.comp τ)
  obtain ⟨τ, hτ⟩ := (RingHom.comp_left_bijective (K := K) ιp).2 σ
  have hτ' : ιp.comp τ = σ := hτ
  have hplace' (τ' : K →+* AlgebraicClosure ℚ)
      (hτ'' : (ιp.comp τ').padicPrime p = (ιp.comp τ).padicPrime p) : m' τ' = m' τ := by
    rw [hτ'] at hτ''
    simpa only [m', hτ'] using hplace (ιp.comp τ') hτ''
  have hv' : ((ιp.comp τ).padicPrime p).IsSelfConjugate := hτ'.symm ▸ hv
  simpa only [m', hτ'] using two_nsmul_eq_of_isSelfConjugate p ιp hm' hplace' hv'

end HalfWeight

section LocalCharacter

variable {K : Type} [Field K] [NumberField K]

local notation "vₚ" => Equiv.symm (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
  (Subtype.mk p (Fact.out : p.Prime))
local notation "𝒱" => {v : HeightOneSpectrum (𝓞 K) //
  Ideal.LiesOver (HeightOneSpectrum.asIdeal v) (HeightOneSpectrum.asIdeal vₚ)}

attribute [local instance] IsDedekindDomain.HeightOneSpectrum.finitePadicExtensionOfLiesOver

/-- Suppose the integer weights at places above `p` satisfy the complex-conjugation relation
on the p-adic embeddings of `K`. At a self-conjugate place `v`, if the arithmetic Artin
pullback of a local Galois character has logarithmic derivative `k v` times the local trace,
then the global weight `w` is even, `k v = w / 2`, and this pullback agrees with the
`(w / 2)`-th power of the local norm on an open subgroup of the units. -/
theorem exists_openSubgroup_artinMap_eq_norm_zpow_of_isSelfConjugate
    (k : 𝒱 → ℤ) (w : ℤ) (v : 𝒱) (hv : v.val.IsSelfConjugate)
    (hm : ∀ c ∈ complexConjugations (PadicAlgCl p), ∀ σ : K →+* PadicAlgCl p,
      k ⟨((c : PadicAlgCl p →+* PadicAlgCl p).comp σ).padicPrime p, inferInstance⟩ +
        k ⟨σ.padicPrime p, inferInstance⟩ = w)
    (ρ : Field.absoluteGaloisGroup (v.val.adicCompletion K) →ₜ* ℚ_[p]ˣ)
    (hlog : ((TopologicalAbelianization.lift ρ).toMonoidHom.comp
      (artinMap (v.val.adicCompletion K))).logDeriv p =
        k v • Algebra.trace ℚ_[p] (v.val.adicCompletion K)) :
    Even w ∧ k v = w / 2 ∧
      ∃ U : OpenSubgroup (unitFiltration (v.val.adicCompletion K) 0),
        ∀ u ∈ U, TopologicalAbelianization.lift ρ
          (artinMap (v.val.adicCompletion K) u.val) = Algebra.normUnits ℚ_[p] u.val ^ (w / 2) := by
  have hpv : (p : 𝓞 K) ∈ v.val.asIdeal := by
    have h := (Rat.HeightOneSpectrum.liesOver_asIdeal_iff (R := 𝓞 ℚ) v.val.isPrime.ne_top
      (Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, Fact.out⟩)).mp v.property
    rwa [Rat.HeightOneSpectrum.natGenerator_primesEquiv_symm (R := 𝓞 ℚ) ⟨p, Fact.out⟩] at h
  obtain ⟨σ, hσ⟩ := TauCeti.exists_ringHom_padicAlgCl_padicPrime_eq p hpv
  let m (τ : K →+* PadicAlgCl p) := k ⟨τ.padicPrime p, inferInstance⟩
  have hplace (τ : K →+* PadicAlgCl p) (h : τ.padicPrime p = σ.padicPrime p) :
      m τ = m σ := congrArg k (Subtype.ext h)
  have hself : (σ.padicPrime p).IsSelfConjugate := hσ.symm ▸ hv
  have he : 2 • m σ = w :=
    two_nsmul_eq_of_isSelfConjugate_padicAlgCl (m := m) hm hplace hself
  have hmσ : m σ = k v := congrArg k (Subtype.ext hσ)
  have hw : 2 * k v = w := by simpa only [two_nsmul, hmσ, two_mul] using he
  have hk : k v = w / 2 := by omega
  refine ⟨⟨k v, by omega⟩, hk, ?_⟩
  rw [← hk]
  exact (ρ.finite_map_inertiaSubgroup_mul_cyclotomic_iff (k v)).mp
    ((ρ.finite_map_inertiaSubgroup_mul_cyclotomic_iff_logDeriv_eq_zsmul_trace (k v)).mpr hlog)

end LocalCharacter

end TauCeti.NumberField
