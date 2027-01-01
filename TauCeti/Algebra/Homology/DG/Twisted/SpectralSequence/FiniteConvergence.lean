/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Classical
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Continuation
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Convergence
import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Convergence
import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
import Mathlib.Data.Fintype.Order

/-!
# Convergence of the index spectral sequence for bounded indices

Let `m` be a twisting cocycle on finitely many generators, and `ℳ` a DG right module over its
algebra. If the indices of the generators lie in an interval `(a, b]`, the index filtration of the
twisted complex `ℳ ⊗ ⟨P⟩` is finite: it vanishes at `a` and is everything at `b`. Its spectral
sequence therefore converges with no condition on the coefficients, and the page from which it is
constant at `(p, q)` depends only on `a`, `b` and `q`
(`TauCeti.TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIndBounded`). Since there are
finitely many generators, such `a` and `b` always exist. This complements the isomorphisms of
`TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence`, which bound the indices on one side only
and the cohomology of the coefficients on the other.

It follows that the cohomology of the twisted complex vanishes in degree `n` as soon as some page
vanishes in total degree `n`
(`TauCeti.TwistingCocycle.isZero_homology_of_isZero_indexSpectralSequence_page`). On the second
page this is a condition on the classical complexes with values in the cohomology of `ℳ`: if the
homology in index `q` of the classical complex with values in `H^{n+q}(ℳ)` vanishes for every `q`,
then so does the cohomology of `ℳ ⊗ ⟨P⟩` in degree `n`
(`TauCeti.TwistingCocycle.isZero_homology_of_isZero_indexCohomologyComplex_homology`).

## Main definitions

* `TauCeti.TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIndBounded`: strong convergence
  when the indices of the generators are bounded on both sides.

## Main results

* `TauCeti.ContinuationCocycle.indexSpectralSequenceMap_hom_f_comp_pageXIsoGradedOfIndBounded_hom`:
  the convergence isomorphisms are natural in continuation cocycles.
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
  {P Q : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} [Fintype P] [Fintype Q]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}

namespace TwistingCocycle

variable (m : TwistingCocycle 𝒜 d P ind) (hM : IsDGRightModule h ℳ dM)

/-- **Strong convergence of the index spectral sequence for bounded indices.** If every generator
has index in `(a, b]`, then on every page `r ≥ 2` with `q - r + 2 ≤ a` and `b ≤ q + r - 1` the
object at `(p, q)` is the graded piece `F_{q+1} H^{p+q} / F_q H^{p+q}` of the filtration of the
cohomology of the twisted complex. There is no condition on the coefficients. -/
noncomputable def indexSpectralSequencePageXIsoGradedOfIndBounded {a b : ℤ} (ha : ∀ x, a < ind x)
    (hb : ∀ x, ind x ≤ b) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a)
    (hrb : b ≤ pq.2 + r - 1) :
    ((m.indexSpectralSequence dM hM).page r).X pq ≅
      cokernel ((CochainComplex.spectralObject
        (m.twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationMap pq.2 (pq.1 + pq.2)) :=
  m.indexSpectralSequencePageXIsoGradedOfIsZero hM r hr pq
    (m.isZero_homology_twistedIndexSubobject_of_lt_ind hM ha hra _)
    fun _ hi ↦ m.isZero_homology_cokernel_twistedIndexSubobject_of_ind_le hM hb (hrb.trans hi) _

/-- The strong convergence isomorphism for bounded indices is an instance of
`TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIsZero`. -/
theorem indexSpectralSequencePageXIsoGradedOfIndBounded_eq {a b : ℤ} (ha : ∀ x, a < ind x)
    (hb : ∀ x, ind x ≤ b) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a)
    (hrb : b ≤ pq.2 + r - 1) :
    m.indexSpectralSequencePageXIsoGradedOfIndBounded hM ha hb r hr pq hra hrb =
      m.indexSpectralSequencePageXIsoGradedOfIsZero hM r hr pq
        (m.isZero_homology_twistedIndexSubobject_of_lt_ind hM ha hra _)
        fun _ hi ↦
          m.isZero_homology_cokernel_twistedIndexSubobject_of_ind_le hM hb (hrb.trans hi) _ :=
  (rfl)

/-- **The cohomology of the twisted complex vanishes where a page does**: if every object of total
degree `n` of some page `r ≥ 2` of the index spectral sequence vanishes, then the twisted complex
has no cohomology in degree `n`. -/
theorem isZero_homology_of_isZero_indexSpectralSequence_page (r : ℤ) (hr : 2 ≤ r) {n : ℤ}
    (hn : ∀ p q, p + q = n → IsZero (((m.indexSpectralSequence dM hM).page r hr).X (p, q))) :
    IsZero ((m.twistedCochainComplex dM hM).homology n) := by
  obtain ⟨a, ha⟩ := Finite.exists_ge ind
  obtain ⟨b, hb⟩ := Finite.exists_le ind
  have ha' : ∀ x, a - 1 < ind x := fun x ↦ (sub_one_lt a).trans_le (ha x)
  have hbounds := CochainComplex.hasConvergenceBounds_spectralObject _
    (m.twistedIndexSubobject_mono hM) (m.twistedIndexSubobject_eq_bot hM ha')
    (m.twistedIndexSubobject_eq_top hM hb) n
  have hinf : ∀ q, IsZero ((CochainComplex.spectralObject
      (m.twistedIndexFiltrationFunctor dM hM)).EInfty q n) := fun q ↦ by
    -- On a late enough page the object at `(p, q)` is the graded piece of the abutment.
    obtain ⟨p, rfl⟩ : ∃ p, n = p + q := ⟨n - q, by ring⟩
    let s := max r (max (q - a + 3) (b - q + 1))
    have hs : r ≤ s := le_max_left _ _
    have hsa : q - a + 3 ≤ s := (le_max_left _ _).trans (le_max_right _ _)
    have hsb : b - q + 1 ≤ s := (le_max_right _ _).trans (le_max_right _ _)
    exact (((m.indexSpectralSequence dM hM).isZero_page_X_of_le hr (hn p q rfl) s hs).of_iso
      (m.indexSpectralSequencePageXIsoGradedOfIndBounded hM ha' hb s (hr.trans hs) (p, q)
        (by simp only; omega) (by simp only; omega)).symm).of_iso (EInftyIsoCokernel _ q (p + q))
  refine IsZero.of_iso ?_ (CochainComplex.filtrationAbutmentIso _
    (m.twistedIndexSubobject_mono hM) n).symm
  exact isZero_abutment_of_isZero_abutmentFiltration _ le_rfl
    (hbounds.isZero_abutmentFiltration le_rfl)
    (isIso_abutmentFiltrationι_of_isZero_EInfty _ (le_max_left (a - 1) b)
      (hbounds.isIso_abutmentFiltrationι (le_max_right _ _)) fun q _ _ ↦ hinf q)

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

namespace ContinuationCocycle

variable {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}
  (hM : IsDGRightModule h ℳ dM)

/-- **Strong convergence for bounded indices is natural in continuation cocycles.** Through the
isomorphisms `TauCeti.TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIndBounded`, the morphism
of index spectral sequences of a continuation cocycle `ν` is, on the object at `(p, q)`, the map
induced by the continuation map on the graded pieces `F_{q+1} H^{p+q} / F_q H^{p+q}`. -/
@[reassoc]
theorem indexSpectralSequenceMap_hom_f_comp_pageXIsoGradedOfIndBounded_hom
    (ν : ContinuationCocycle mP mQ) (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0) {a b : ℤ}
    (hPa : ∀ x, a < ind x) (hPb : ∀ x, ind x ≤ b) (hQa : ∀ y, a < indQ y)
    (hQb : ∀ y, indQ y ≤ b) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a)
    (hrb : b ≤ pq.2 + r - 1) :
    ((ν.indexSpectralSequenceMap hM hν).hom r hr).f pq ≫
        (mQ.indexSpectralSequencePageXIsoGradedOfIndBounded hM hQa hQb r hr pq hra hrb).hom =
      (mP.indexSpectralSequencePageXIsoGradedOfIndBounded hM hPa hPb r hr pq hra hrb).hom ≫
        abutmentGradedMap (CochainComplex.spectralObjectMap (ν.indexFiltrationMap hM hν)) pq.2
          (pq.1 + pq.2) := by
  rw [TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIndBounded_eq,
    TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIndBounded_eq]
  exact indexSpectralSequenceMap_hom_f_comp_pageXIsoGradedOfIsZero_hom hM ν hν r hr pq _ _ _ _

end ContinuationCocycle

end TauCeti
