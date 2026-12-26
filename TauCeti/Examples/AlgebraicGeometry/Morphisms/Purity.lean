/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.RamificationLocus
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.FieldTheory.RatFunc.PowerTower
public import TauCeti.NumberTheory.Zsqrtd.GaloisCovering
public import TauCeti.NumberTheory.Zsqrtd.GaussianInt
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic

/-!
# Examples of purity of the branch locus

Two finite dominant maps test the statements of purity of the branch locus.

For a field of characteristic `p > 0`, the inclusion `K(uᵖ) ⊂ K(u)` induces a finite dominant
map of regular integral schemes. Both spectra have dimension zero, so the codimension-one
test for étaleness misses the ramification at their unique point. This explains the positive
dimension bound in local purity and the generic étaleness assumption in the global criterion.
The field-theoretic inputs are `TauCeti.RatFunc.finrank_adjoin_X_pow` and
`TauCeti.RatFunc.isPurelyInseparable_adjoin_X_pow`.

For the Gaussian integers, the finite map `Spec ℤ[i] ⟶ Spec ℤ` is ramified exactly at the prime
`(1 + i)`, which lies over `(2)`: its ramification and non-étale loci are `{(1 + i)}` and its
branch locus is `{(2)}`, and both points have local rings of dimension one, as the codimension-one
purity of the ramification and branch loci says. The ramification locus is the zero locus of `2i`
by `Zsqrtd.ramificationLocus_specAlgebraMap`, and `(1 + i)² = 2i`.
-/

public section

open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

/-- The finite dominant map from the spectrum of `K(u)` to that of `K(uᵖ)` in characteristic
`p` is ramified everywhere, although neither scheme has any codimension-one points.
Taking `K = 𝔽_p` and `t = uᵖ` gives the extension `𝔽_p(t^{1/p}) / 𝔽_p(t)`. -/
theorem test_purity_purely_inseparable_adjoin_X_pow (K : Type*) [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] :
    let E := IntermediateField.adjoin K {(RatFunc.X : RatFunc K) ^ p}
    let f := Spec.algebraMap E (RatFunc K)
    IsFinite f ∧ IsDominant f ∧
      IsRegular (Spec (.of E)) ∧ IsRegular (Spec (.of (RatFunc K))) ∧
      (∀ x : Spec (.of (RatFunc K)), ringKrullDim ((Spec (.of (RatFunc K))).presheaf.stalk x) = 0) ∧
      (∀ x : Spec (.of E), ringKrullDim ((Spec (.of E)).presheaf.stalk x) = 0) ∧
      f.ramificationLocus = Set.univ ∧ ¬ Etale f := by
  intro E f
  have hp := Fact.out (p := p.Prime)
  have hdeg : Module.finrank E (RatFunc K) = p := RatFunc.finrank_adjoin_X_pow K p
  have : Module.Finite E (RatFunc K) := Module.finite_of_finrank_pos (hdeg.symm ▸ hp.pos)
  have hfin : IsFinite f :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have hdom : IsDominant f :=
    ⟨(Function.surjective_to_subsingleton f).denseRange⟩
  have hdim (X : Scheme) [Subsingleton X] (x : X) :
      ringKrullDim (X.presheaf.stalk x) = 0 := by
    rw [ringKrullDim_stalk_eq_coheight, Order.coheight_eq_zero.mpr
      (fun y _ ↦ le_of_eq (Subsingleton.elim y x))]
    simp
  have hne : ¬ Etale f := by
    intro he
    have := ((Spec.locallyOfFiniteType_and_formallyUnramified_algebraMap_iff E (RatFunc K)).mp
      ⟨inferInstance, inferInstance⟩).2
    have hsurj := IsPurelyInseparable.surjective_algebraMap_of_isSeparable E (RatFunc K)
    exact hp.ne_one (hdeg.symm.trans (Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
      ⟨(algebraMap E (RatFunc K)).injective, hsurj⟩))
  refine ⟨hfin, hdom, inferInstance, inferInstance, hdim _, hdim _, ?_, hne⟩
  rw [f.ramificationLocus_eq_nonEtaleLocus]
  exact Set.Nonempty.eq_univ (Set.ne_empty_iff_nonempty.mp (mt f.nonEtaleLocus_eq_empty_iff.mp hne))

section GaussianInt

open Zsqrtd GaussianInt

/-- **Ramification of the Gaussian integers.** The finite map `Spec ℤ[i] ⟶ Spec ℤ` has
ramification locus and non-étale locus the single point `(1 + i)` of `Spec ℤ[i]`, and branch locus
the single point `(2)` of `Spec ℤ`. Both points have local rings of dimension one, as the
codimension-one purity of the ramification and branch loci predicts. In particular the map is
étale at the generic point of `Spec ℤ[i]` but not étale, being ramified at a point of codimension
one. -/
theorem test_purity_gaussianInt :
    let f := Spec.algebraMap ℤ GaussianInt
    ∃ (z : Spec (.of GaussianInt)) (w : Spec (.of ℤ)),
      z.asIdeal = Ideal.span {1 + sqrtd} ∧ w.asIdeal = Ideal.span {2} ∧
      f.ramificationLocus = {z} ∧ f.nonEtaleLocus = {z} ∧ f.branchLocus = {w} ∧
      ringKrullDim ((Spec (.of GaussianInt)).presheaf.stalk z) = 1 ∧
      ringKrullDim ((Spec (.of ℤ)).presheaf.stalk w) = 1 := by
  intro f
  let z : Spec (.of GaussianInt) := ⟨_, isMaximal_span_one_add_sqrtd.isPrime⟩
  let w : Spec (.of ℤ) := ⟨_, (Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two⟩
  -- `(1 + i)² = 2 i`, and `(1 + i)` is maximal
  have h : (2 * sqrtd : GaussianInt) = (1 + sqrtd) ^ 2 := by rw [sq]; ext <;> simp
  have hmax := isMaximal_span_one_add_sqrtd
  have hram : f.ramificationLocus = {z} := by
    rw [ramificationLocus_specAlgebraMap, h, PrimeSpectrum.zeroLocus_singleton_pow _ 2 two_pos,
      ← PrimeSpectrum.zeroLocus_span]
    exact PrimeSpectrum.zeroLocus_eq_singleton _
  have : Surjective f := (surjective_iff _).2 PrimeSpectrum.comap_surjective_of_faithfullyFlat
  refine ⟨z, w, rfl, rfl, hram, ?_, ?_, ringKrullDim_stalk_eq_one_of_asIdeal_eq_span_singleton
    (x := z) rfl (mem_nonZeroDivisors_of_ne_zero (by simp [Zsqrtd.ext_iff])) ?_,
    ringKrullDim_stalk_eq_one_of_asIdeal_eq_span_singleton (x := w) rfl
      (mem_nonZeroDivisors_of_ne_zero two_ne_zero) Int.prime_two.not_isUnit⟩
  · rw [← f.ramificationLocus_eq_nonEtaleLocus, hram]
  · rw [Scheme.Hom.branchLocus_specMap, ← Scheme.Hom.ramificationLocus_specMap, hram]
    exact Set.image_singleton.trans (congrArg _ (PrimeSpectrum.ext comap_span_one_add_sqrtd))
  · rw [← Ideal.span_singleton_eq_top]
    exact hmax.ne_top

end GaussianInt

end TauCeti.AlgebraicGeometry
