/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Classical
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Convergence
import TauCeti.Algebra.Homology.SpectralObject.StrongConvergence
import TauCeti.Algebra.Homology.SpectralSequence.FiniteConvergence
import Mathlib.Data.Fintype.Order

/-!
# Convergence of the index spectral sequence for bounded indices

Let `m` be a twisting cocycle on finitely many generators, and `ℳ` a DG right module over its
algebra. If the indices of the generators lie in an interval `(a, b]`, the index filtration of the
twisted complex `ℳ ⊗ ⟨P⟩` is finite: it vanishes at `a` and is everything at `b`
(`TauCeti.TwistingCocycle.twistedIndexSubobject_eq_bot`,
`TauCeti.TwistingCocycle.twistedIndexSubobject_eq_top`). Its spectral sequence therefore converges
with no condition on the coefficients, by the generic strong convergence of finite filtrations
(`CochainComplex.hasConvergenceBounds_spectralObject`,
`CategoryTheory.Abelian.SpectralObject.strongConvergenceOfHasConvergenceBounds`), and since there
are finitely many generators, such `a` and `b` always exist.

It follows, by the passage from a page to the abutment of a convergent spectral sequence
(`CategoryTheory.SpectralSequence.Convergence.prop_abutment_of_bounded_support`), that the
cohomology of the twisted complex vanishes in degree `n` as soon as some page vanishes in total
degree `n` (`TauCeti.TwistingCocycle.isZero_homology_of_isZero_indexSpectralSequence_page`). On the
second page this is a condition on the classical complexes with values in the cohomology of `ℳ`:
if the homology in index `q` of the classical complex with values in `H^{n+q}(ℳ)` vanishes for
every `q`, then so does the cohomology of `ℳ ⊗ ⟨P⟩` in degree `n`
(`TauCeti.TwistingCocycle.isZero_homology_of_isZero_indexCohomologyComplex_homology`).

## Main results

* `TauCeti.TwistingCocycle.isZero_homology_of_isZero_indexSpectralSequence_page`,
  `TauCeti.TwistingCocycle.isZero_homology_of_isZero_indexCohomologyComplex_homology`: vanishing of
  the cohomology of the twisted complex from vanishing of a page.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definition 3.38 and Theorem 3.39.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Theorem 5.5.1.
-/

public section

open CategoryTheory Limits Abelian.SpectralObject

namespace TauCeti

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {P : Type uP} {ind : P → ℤ} [Fintype P]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}

namespace TwistingCocycle

variable (m : TwistingCocycle 𝒜 d P ind) (hM : IsDGRightModule h ℳ dM)

/-- **The cohomology of the twisted complex vanishes where a page does**: if every object of total
degree `n` of some page `r ≥ 2` of the index spectral sequence vanishes, then the twisted complex
has no cohomology in degree `n`. -/
theorem isZero_homology_of_isZero_indexSpectralSequence_page (r : ℤ) (hr : 2 ≤ r) {n : ℤ}
    (hn : ∀ p q, p + q = n → IsZero (((m.indexSpectralSequence dM hM).page r hr).X (p, q))) :
    IsZero ((m.twistedCochainComplex dM hM).homology n) := by
  obtain ⟨a, ha⟩ := Finite.exists_ge ind
  obtain ⟨b, hb⟩ := Finite.exists_le ind
  have hbounds := CochainComplex.hasConvergenceBounds_spectralObject _
    (m.twistedIndexSubobject_mono hM)
    (m.twistedIndexSubobject_eq_bot hM fun x ↦ (sub_one_lt a).trans_le (ha x))
    (m.twistedIndexSubobject_eq_top hM hb) n
  refine IsZero.of_iso ?_ (CochainComplex.filtrationAbutmentIso _
    (m.twistedIndexSubobject_mono hM) n).symm
  exact ((CochainComplex.spectralObject _).strongConvergenceOfHasConvergenceBounds {n}
    (by rintro _ rfl; exact ⟨_, _, hbounds⟩)).toConvergence.prop_abutment_of_bounded_support
    rfl hr (IsZero (C := ModuleCat R)) (a := 0) (b := 0) (fun pq h _ ↦ hn pq.1 pq.2 h)
    (fun pq h _ _ ↦ hn pq.1 pq.2 h)

/-- **The cohomology of the twisted complex vanishes where the second page does.** If, for every
`q`, the classical complex with values in `H^{n+q}(ℳ)` has no homology in index `q`, then the
twisted complex has no cohomology in degree `n`. -/
theorem isZero_homology_of_isZero_indexCohomologyComplex_homology {n : ℤ}
    (hn : ∀ q, IsZero ((m.indexCohomologyComplex hM (n + q)).homology q)) :
    IsZero ((m.twistedCochainComplex dM hM).homology n) := by
  classical
  refine m.isZero_homology_of_isZero_indexSpectralSequence_page hM 3 (by norm_num) fun p q hpq ↦ ?_
  have hq := hn (q + 1)
  rw [show n + (q + 1) = p + 2 * q + 1 by omega] at hq
  exact hq.of_iso (m.indexSpectralSequenceSecondPageXIsoCohomology hM p q)

end TwistingCocycle

end TauCeti
