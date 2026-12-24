/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.BimoduleContinuation.Homotopy
public import TauCeti.Algebra.Homology.DG.Twisted.LeftModule
import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Lifting

/-!
# Continuation cocycles through a bimodule are unique up to homotopy

Let `mP` be a twisting cocycle on `(P, ind)` over a differential graded algebra `(𝒜, dA)`, `mQ` a
twisting cocycle on `(Q, indQ)` over `(ℬ, dB)`, and `N` a DG `(𝒜, ℬ)`-bimodule. The twisted complex
`Q → N` of `mQ` with coefficients in `N` is a DG left module over `𝒜`
(`TauCeti.isDGLeftModule_twistedDifferential`), and the rows `x ↦ (y ↦ ν x y)` of a continuation
cocycle `ν` through `N` from `mP` to `mQ` (`TauCeti.BimoduleContinuationCocycle`) are the images of
the generators under an `𝒜`-linear chain map from the free module `K_{mP}` to `Q → N`. A
parametrized cocycle between two continuation cocycles is a homotopy between these chain maps.

Since `mP` is one-sided on a finite set, `K_{mP}` is semi-free, so homotopies lift along
quasi-isomorphisms: if `φ : (Q → N) → N'` is a quasi-isomorphism of DG left modules over `𝒜` and
the rows of `ν₀` and `ν₁` become homotopic after applying `φ`, then `ν₀` and `ν₁` are joined by a
parametrized cocycle
(`TauCeti.BimoduleContinuationCocycle.nonempty_parametrizedCocycle_of_homotopy`), hence
have the same continuation map in cohomology.

## Main results

* `TauCeti.BimoduleContinuationCocycle.sum_smul_ν`: the rows of a continuation cocycle through `N`
  form a chain map from `K_{mP}` to the twisted complex of `mQ` with coefficients in `N`.
* `TauCeti.BimoduleContinuationCocycle.nonempty_parametrizedCocycle_of_homotopy`: two continuation
  cocycles whose rows are homotopic after a quasi-isomorphism are joined by a parametrized cocycle.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3, 4 and 6.
* Y. Félix, S. Halperin, J.-C. Thomas, *Rational Homotopy Theory*, GTM 205, Springer, 2001,
  Proposition 6.4.
-/

public section

open MulOpposite

namespace TauCeti

universe uR uA uB uN uN' uP

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
  {P : Type uP} {Q : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} [Fintype P] [Fintype Q]

/-- The signed extension of a family `h` on the generators, on the row of a generator of a finite
twisting cocycle: the sum of the terms `m x z • h z` with the Koszul signs of the entries. -/
private theorem rowFiniteSignedMap_toRowFinite_m {K : Type*} [AddCommGroup K] [Module R K]
    [Module A K] [IsScalarTower R A K] (m : TwistingCocycle 𝒜 dA P ind) (h : P → K) (x : P) :
    rowFiniteSignedMap (𝒜 := 𝒜) h (m.toRowFinite.m x) =
      ∑ z, (ind z - ind x + 1).negOnePow • (m.m x z • h z) := by
  rw [rowFiniteSignedMap_apply, Finsupp.sum_fintype _ _ fun _ ↦ by rw [map_zero, zero_smul]]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [TwistingCocycle.toRowFinite_m, koszulTwist_one_eq_negOnePow_smul (R := R) (m.mem_graded x z),
    smul_assoc]

namespace BimoduleContinuationCocycle

variable {mP : TwistingCocycle 𝒜 dA P ind} {mQ : TwistingCocycle ℬ dB Q indQ}
  {N : DGBimoduleCat.{uR, uA, uB, uN} hA hB}

/-- The row of a generator `x` of a continuation cocycle through `N` has the total degree `-ind x`
of the generator. -/
theorem ν_mem_twistedTotalGrading (ν : BimoduleContinuationCocycle mP mQ N) (x : P) :
    ν.ν x ∈ twistedTotalGrading N.grading indQ (-ind x) :=
  mem_twistedTotalGrading_iff.2 fun y ↦ by
    convert ν.mem_graded x y using 2
    ring

/-- **The rows of a continuation cocycle through `N` form a chain map** from the free module
`K_{mP}` to the twisted complex `Q → N` of `mQ`: the image `Σ_z mP x z • ν z` of the differential
of the generator `x` is the twisted differential of the row of `x`. -/
theorem sum_smul_ν (ν : BimoduleContinuationCocycle mP mQ N) (x : P) :
    ∑ z, mP.m x z • ν.ν z = twistedDifferential mQ.m N.grading N.differential (ν.ν x) := by
  funext y
  rw [twistedDifferential_apply, ν.continuation, Finset.sum_apply, add_assoc,
    ← Finset.sum_add_distrib]
  simp only [Pi.smul_apply]
  refine (add_eq_left.2 (Finset.sum_eq_zero fun z _ ↦ ?_)).symm
  rw [koszulTwist_one_eq_negOnePow_smul (ν.mem_graded x z), smul_comm (op (mQ.m z y)),
    Int.negOnePow_eq_neg_of_odd_sub (a := ind x - indQ z - 1) (b := indQ z - ind x)
      ⟨ind x - indQ z - 1, by ring⟩, Units.neg_smul, neg_add_cancel]

/-- **Continuation cocycles through a bimodule are detected by quasi-isomorphisms.** Let
`φ : (Q → N) → N'` be a quasi-isomorphism of DG left modules over `𝒜`, from the twisted complex of
`mQ` with coefficients in `N`: every relative cycle of `φ` is a relative boundary. Two continuation
cocycles `ν₀` and `ν₁` through `N` from `mP` to `mQ` whose rows become homotopic after `φ`, through
a homotopy `k` given on the generators, are joined by a parametrized cocycle. -/
theorem nonempty_parametrizedCocycle_of_homotopy {N' : Type uN'} [AddCommGroup N'] [Module R N']
    [Module A N'] [IsScalarTower R A N'] {𝒩' : ℤ → Submodule R N'} [SetLike.GradedSMul 𝒜 𝒩']
    [DirectSum.Decomposition 𝒩'] {dN' : N' →ₗ[R] N'} (hN' : IsDGLeftModule hA 𝒩' dN')
    {φ : (Q → N) →ₗ[A] N'}
    (hφ : LinearMap.IsHomogeneous φ (twistedTotalGrading N.grading indQ) 𝒩' 0)
    (hrel : ∀ c w, twistedDifferential mQ.m N.grading N.differential c = 0 → φ c = dN' w →
      ∃ u v, twistedDifferential mQ.m N.grading N.differential u = c ∧ φ u + dN' v = w)
    (ν₀ ν₁ : BimoduleContinuationCocycle mP mQ N) {k : P → N'} (hk : ∀ x, k x ∈ 𝒩' (-ind x - 1))
    (hkd : ∀ x, dN' (k x) + ∑ z, (ind z - ind x + 1).negOnePow • (mP.m x z • k z) =
      φ (ν₁.ν x) - φ (ν₀.ν x)) :
    Nonempty (BimoduleParametrizedCocycle ν₀ ν₁) := by
  have hrow (ν : BimoduleContinuationCocycle mP mQ N) (x : P) :
      Finsupp.linearCombination A ν.ν (mP.toRowFinite.m x) =
        twistedDifferential mQ.m N.grading N.differential (ν.ν x) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), ← ν.sum_smul_ν]
    simp only [TwistingCocycle.toRowFinite_m]
  obtain ⟨h, hh, hhd⟩ := mP.toRowFinite.exists_homotopy_of_homotopy_comp
    mP.wellFounded_mem_support_toRowFinite
    (isDGLeftModule_twistedDifferential mQ.m N.differential mQ.mem_graded mQ.twisting
      N.isDGBimodule) hN' hφ hrel ν₀.ν_mem_twistedTotalGrading ν₁.ν_mem_twistedTotalGrading
    (hrow ν₀) (hrow ν₁) hk fun x ↦ by
      rw [rowFiniteSignedMap_toRowFinite_m, hkd]
  have hmem (x : P) (y : Q) : h x y ∈ N.grading (indQ y - ind x - 1) := by
    convert mem_twistedTotalGrading_iff.1 (hh x) y using 2
    ring
  refine ⟨⟨h, hmem, fun x y ↦ ?_⟩⟩
  -- The component at `y` of the homotopy equation at `x` is the parametrized equation, with the
  -- two sums moved across, which changes their signs.
  have hxy := congrFun (hhd x) y
  rw [rowFiniteSignedMap_toRowFinite_m, Pi.add_apply, twistedDifferential_apply,
    Finset.sum_apply, Pi.sub_apply] at hxy
  have h₁ : ∑ z, (ind x - ind z).negOnePow • (mP.m x z • h z y) =
      -∑ z, ((ind z - ind x + 1).negOnePow • (mP.m x z • h z)) y := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Pi.smul_apply, Pi.smul_apply, Int.negOnePow_eq_neg_of_odd_sub (a := ind x - ind z)
      (b := ind z - ind x + 1) ⟨ind x - ind z - 1, by ring⟩, Units.neg_smul]
  have h₂ : ∑ z, (ind x - indQ z).negOnePow • (op (mQ.m z y) • h x z) =
      -∑ z, op (mQ.m z y) • (InternalGrading.ofDecomposition N.grading).koszulTwist 1 (h x z) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [koszulTwist_one_eq_negOnePow_smul (hmem x z), smul_comm (op (mQ.m z y)),
      Int.negOnePow_eq_neg_of_odd_sub (a := ind x - indQ z) (b := indQ z - ind x - 1)
        ⟨ind x - indQ z, by ring⟩, Units.neg_smul]
  rw [h₁, h₂, ← hxy]
  abel

end BimoduleContinuationCocycle

end TauCeti
