/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Filtration
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.SpectralObject
public import TauCeti.Algebra.Homology.DG.Twisted.FirstPage
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Exhaustive

/-!
# The spectral sequence of the twisted complex

The canonical index filtration `TwistingCocycle.twistedIndexSubobject` gives a spectral sequence
of the twisted cochain complex. Strong convergence follows from the generic
`CochainComplex.filtrationSpectralSequencePageXIsoGradedOfFinite` in
`TauCeti.Algebra.Homology.SpectralSequence.Filtered.Convergence`, using
`TwistingCocycle.twistedIndexSubobject_eq_bot` and
`TwistingCocycle.twistedIndexSubobject_eq_top` to supply the finite filtration bounds.

For coefficients concentrated in cohomological degrees `≤ 0` and generators of index greater
than `a`, the twisted complex and the graded pieces of the index filtration vanish in high degrees
(`TwistingCocycle.isZero_twistedCochainComplex_X`,
`TwistingCocycle.isZero_cokernel_twistedIndexSubobject_X`), so the generic
`CochainComplex.filtrationSpectralSequencePageXIsoGradedOfExhaustive` gives a strong convergence
isomorphism `TwistingCocycle.indexSpectralSequencePageXIsoGraded` whose page bound depends only on
`a` and `(p, q)`, not on the largest index of a generator. This is the form used for continuation
systems in `TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Convergence`.

Dually, for coefficients concentrated in cohomological degrees `≥ k₀` and generators of index at
most `b`, the stage `F_p` of the index filtration vanishes in each degree `k` with `k + p < k₀`
(`TauCeti.TwistingCocycle.isZero_twistedIndexSubobject_X`), and the filtration reaches the whole
twisted complex at `b`. The same generic theorem then gives a strong convergence isomorphism
`TauCeti.TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIndBoundedAbove` whose page bound
depends only on `k₀`, `b` and `(p, q)`, not on the smallest index of a generator.

Both isomorphisms are instances of
`TauCeti.TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIsZero`, the generic theorem for
the exhaustive index filtration, whose hypotheses are the vanishing of the cohomology of a stage
`F_{q-r+2}` and of the graded pieces `F_{i+1} / F_i` with `q + r - 1 ≤ i`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definition 3.38.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Section 4.2.
-/

public section

open CategoryTheory Limits MulOpposite

universe uR uA uM uP

namespace TauCeti.TwistingCocycle

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M]
  {P : Type uP} {ind : P → ℤ}
  [Fintype P] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ] (dM : M →ₗ[R] M)
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  (m : TwistingCocycle 𝒜 d P ind) (hM : IsDGRightModule h ℳ dM)

/-- The **index spectral sequence** of the twisted complex of a twisting cocycle: the spectral
sequence of its index filtration.  On its first page, numbered `2`, the object at `(p, q)` is the
cohomology `H^{p+q}(F_{q+1} / F_q)` of a graded piece of the index filtration
(`CochainComplex.spectralSequenceFirstPageXIsoCokernel`). -/
noncomputable abbrev indexSpectralSequence :=
  CochainComplex.spectralSequence
    (CochainComplex.filtrationFunctor
      (m.twistedIndexSubobject hM) (m.twistedIndexSubobject_mono hM))

section Convergence

variable {dM}

/-- For coefficients concentrated in cohomological degrees `≤ 0`, the twisted complex vanishes in
each degree `k` with `0 < k + ind x` for every generator `x`: the component of an element of
degree `k` at `x` lies in `ℳ (k + ind x)`. -/
theorem isZero_twistedCochainComplex_X (hℳ : ∀ k, 0 < k → ℳ k = ⊥) {k : ℤ}
    (hk : ∀ x, 0 < k + ind x) : IsZero ((m.twistedCochainComplex dM hM).X k) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun f g ↦ (twistedCochainComplexXEquiv m.mem_graded m.twisting hM k).injective
    (Subtype.ext (funext fun x ↦ ?_))⟩
  have hf := mem_twistedTotalGrading_iff.mp
    (twistedCochainComplexXEquiv m.mem_graded m.twisting hM k f).property x
  have hg := mem_twistedTotalGrading_iff.mp
    (twistedCochainComplexXEquiv m.mem_graded m.twisting hM k g).property x
  rw [hℳ _ (hk x), Submodule.mem_bot] at hf hg
  rw [hf, hg]

/-- For coefficients concentrated in cohomological degrees `≤ 0`, the graded piece
`F_{i+1} / F_i` of the index filtration vanishes in each degree `k` with `0 < k + i + 1`. -/
theorem isZero_cokernel_twistedIndexSubobject_X (hℳ : ∀ k, 0 < k → ℳ k = ⊥) {i k : ℤ}
    (hik : 0 < k + (i + 1)) :
    IsZero ((cokernel (Subobject.ofLE (m.twistedIndexSubobject hM i)
      (m.twistedIndexSubobject hM (i + 1))
      (m.twistedIndexSubobject_mono hM (Int.le_add_one le_rfl)))).X k) :=
  IsZero.of_iso (isZero_twistedCochainComplex_X
      (0 : TwistingCocycle 𝒜 d {x // ind x = i + 1} fun x ↦ ind x) hM hℳ
      fun x ↦ by rw [x.property]; exact hik)
    ((HomologicalComplex.eval _ _ k).mapIso
      ((CochainComplex.cokernelFiltrationFunctorMapIso _ _ _ ≪≫
        Subobject.cokernelOfLEIsoOfEq (CochainComplex.filtrationEInt_coe _ i)
          (CochainComplex.filtrationEInt_coe _ (i + 1)) _ _).symm ≪≫
      m.twistedIndexCokernelIso dM hM i))

/-- For coefficients concentrated in cohomological degrees `≤ 0`, the graded piece
`F_{i+1} / F_i` of the index filtration has no cohomology in each degree `k` with
`0 < k + i + 1`. -/
theorem isZero_homology_cokernel_twistedIndexSubobject (hℳ : ∀ k, 0 < k → ℳ k = ⊥) {i k : ℤ}
    (hik : 0 < k + (i + 1)) :
    IsZero ((cokernel (Subobject.ofLE (m.twistedIndexSubobject hM i)
      (m.twistedIndexSubobject hM (i + 1))
      (m.twistedIndexSubobject_mono hM (Int.le_add_one le_rfl)))).homology k) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (m.isZero_cokernel_twistedIndexSubobject_X hM hℳ hik)

/-- If every generator has index greater than `a`, then each stage `F_j` of the index filtration
with `j ≤ a` is zero, so it has no cohomology. -/
theorem isZero_homology_twistedIndexSubobject_of_lt_ind {a : ℤ} (ha : ∀ x, a < ind x) {j : ℤ}
    (hj : j ≤ a) (n : ℤ) :
    IsZero ((m.twistedIndexSubobject hM j :
      CochainComplex (ModuleCat.{max uP uM} R) ℤ).homology n) :=
  Subobject.isZero_homology_of_eq_bot _ (le_bot_iff.mp ((m.twistedIndexSubobject_mono hM
    hj).trans (m.twistedIndexSubobject_eq_bot hM ha).le)) _

/-- For coefficients concentrated in cohomological degrees `≥ k₀`, the stage `F_p` of the index
filtration has no cohomology in each degree `k` with `k + p < k₀`. -/
theorem isZero_homology_twistedIndexSubobject_of_add_lt {k₀ : ℤ} (hℳ : ∀ k, k < k₀ → ℳ k = ⊥)
    {p k : ℤ} (hpk : k + p < k₀) :
    IsZero ((m.twistedIndexSubobject hM p :
      CochainComplex (ModuleCat.{max uP uM} R) ℤ).homology k) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (m.isZero_twistedIndexSubobject_X hM hℳ hpk)

/-- If every generator has index at most `b`, then each graded piece `F_{i+1} / F_i` of the index
filtration with `b ≤ i` is zero, so it has no cohomology. -/
theorem isZero_homology_cokernel_twistedIndexSubobject_of_ind_le {b : ℤ} (hb : ∀ x, ind x ≤ b)
    {i : ℤ} (hi : b ≤ i) (n : ℤ) :
    IsZero ((cokernel (Subobject.ofLE (m.twistedIndexSubobject hM i)
      (m.twistedIndexSubobject hM (i + 1))
      (m.twistedIndexSubobject_mono hM (Int.le_add_one le_rfl)))).homology n) :=
  Subobject.isZero_homology_cokernel_ofLE_of_eq
    ((m.twistedIndexSubobject_eq_top hM fun x ↦ (hb x).trans hi).trans
      (m.twistedIndexSubobject_eq_top hM fun x ↦
        (hb x).trans (hi.trans (Int.le_add_one le_rfl))).symm) _

/-- **Strong convergence of the index spectral sequence, from vanishing at both ends.** Suppose
that, on page `r ≥ 2`, the stage `F_{q-r+2}` of the index filtration has no cohomology in degree
`p + q + 1` and the graded pieces `F_{i+1} / F_i` with `q + r - 1 ≤ i` have no cohomology in degree
`p + q - 1`. Then the object at `(p, q)` is the graded piece `F_{q+1} H^{p+q} / F_q H^{p+q}` of the
filtration of the cohomology of the twisted complex: the index filtration is exhaustive
(`TwistingCocycle.exists_mem_range_twistedIndexSubobject_arrow_f`). -/
noncomputable def indexSpectralSequencePageXIsoGradedOfIsZero (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ)
    (h₀ : IsZero ((m.twistedIndexSubobject hM (pq.2 - r + 2) :
      CochainComplex (ModuleCat.{max uP uM} R) ℤ).homology (pq.1 + pq.2 + 1)))
    (h₃ : ∀ i, pq.2 + r - 1 ≤ i → IsZero ((cokernel (Subobject.ofLE (m.twistedIndexSubobject hM i)
      (m.twistedIndexSubobject hM (i + 1))
      (m.twistedIndexSubobject_mono hM (Int.le_add_one le_rfl)))).homology (pq.1 + pq.2 - 1))) :
    ((m.indexSpectralSequence dM hM).page r).X pq ≅
      cokernel ((CochainComplex.spectralObject
        (m.twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationMap pq.2 (pq.1 + pq.2)) :=
  CochainComplex.filtrationSpectralSequencePageXIsoGradedOfExhaustive
    (m.twistedIndexSubobject hM) (m.twistedIndexSubobject_mono hM) r hr pq
    (m.exists_mem_range_twistedIndexSubobject_arrow_f hM _) h₀ h₃

/-- The strong convergence isomorphism
`TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIsZero` is the generic strong convergence
isomorphism of an exhaustive filtration. -/
theorem indexSpectralSequencePageXIsoGradedOfIsZero_eq (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ)
    (h₀ : IsZero ((m.twistedIndexSubobject hM (pq.2 - r + 2) :
      CochainComplex (ModuleCat.{max uP uM} R) ℤ).homology (pq.1 + pq.2 + 1)))
    (h₃ : ∀ i, pq.2 + r - 1 ≤ i → IsZero ((cokernel (Subobject.ofLE (m.twistedIndexSubobject hM i)
      (m.twistedIndexSubobject hM (i + 1))
      (m.twistedIndexSubobject_mono hM (Int.le_add_one le_rfl)))).homology (pq.1 + pq.2 - 1))) :
    m.indexSpectralSequencePageXIsoGradedOfIsZero hM r hr pq h₀ h₃ =
      CochainComplex.filtrationSpectralSequencePageXIsoGradedOfExhaustive
        (m.twistedIndexSubobject hM) (m.twistedIndexSubobject_mono hM) r hr pq
        (m.exists_mem_range_twistedIndexSubobject_arrow_f hM _) h₀ h₃ :=
  -- The isomorphism is defined as this generic isomorphism.
  (rfl)

/-- **Strong convergence of the index spectral sequence.** Suppose that the coefficients are
concentrated in cohomological degrees `≤ 0` and that every generator has index greater than `a`.
Then, on every page `r ≥ 2` with `q - r + 2 ≤ a` and `2 ≤ p + 2q + r`, the object at `(p, q)` is
the graded piece `F_{q+1} H^{p+q} / F_q H^{p+q}` of the filtration of the cohomology of the twisted
complex. The bound on `r` does not depend on the largest index of a generator. -/
noncomputable def indexSpectralSequencePageXIsoGraded (hℳ : ∀ k, 0 < k → ℳ k = ⊥) {a : ℤ}
    (ha : ∀ x, a < ind x) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a)
    (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) :
    ((m.indexSpectralSequence dM hM).page r).X pq ≅
      cokernel ((CochainComplex.spectralObject
        (m.twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationMap pq.2 (pq.1 + pq.2)) :=
  m.indexSpectralSequencePageXIsoGradedOfIsZero hM r hr pq
    (m.isZero_homology_twistedIndexSubobject_of_lt_ind hM ha hra _)
    fun _ _ ↦ m.isZero_homology_cokernel_twistedIndexSubobject hM hℳ (by omega)

/-- The strong convergence isomorphism `TwistingCocycle.indexSpectralSequencePageXIsoGraded` is
an instance of `TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIsZero`. -/
theorem indexSpectralSequencePageXIsoGraded_eq (hℳ : ∀ k, 0 < k → ℳ k = ⊥) {a : ℤ}
    (ha : ∀ x, a < ind x) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a)
    (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) :
    m.indexSpectralSequencePageXIsoGraded hM hℳ ha r hr pq hra hrb =
      m.indexSpectralSequencePageXIsoGradedOfIsZero hM r hr pq
        (m.isZero_homology_twistedIndexSubobject_of_lt_ind hM ha hra _)
        fun _ _ ↦ m.isZero_homology_cokernel_twistedIndexSubobject hM hℳ (by omega) :=
  -- The isomorphism is defined as this generic isomorphism.
  (rfl)

/-- **Strong convergence of the index spectral sequence for coefficients cohomologically bounded
below and indices bounded above.** Suppose that the coefficients are concentrated in
cohomological degrees `≥ k₀` and that every generator has index at most `b`. Then, on every page
`r ≥ 2` with `b ≤ q + r - 1` and `p + 2q + 3 < k₀ + r`, the object at `(p, q)` is the graded piece
`F_{q+1} H^{p+q} / F_q H^{p+q}` of the filtration of the cohomology of the twisted complex. The
bound on `r` depends only on `k₀`, `b` and `(p, q)`, not on the smallest index of a generator. -/
noncomputable def indexSpectralSequencePageXIsoGradedOfIndBoundedAbove {k₀ : ℤ}
    (hℳ : ∀ k, k < k₀ → ℳ k = ⊥) {b : ℤ} (hb : ∀ x, ind x ≤ b) (r : ℤ) (hr : 2 ≤ r)
    (pq : ℤ × ℤ) (hrb : b ≤ pq.2 + r - 1) (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) :
    ((m.indexSpectralSequence dM hM).page r).X pq ≅
      cokernel ((CochainComplex.spectralObject
        (m.twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationMap pq.2 (pq.1 + pq.2)) :=
  m.indexSpectralSequencePageXIsoGradedOfIsZero hM r hr pq
    (m.isZero_homology_twistedIndexSubobject_of_add_lt hM hℳ (by omega))
    fun _ _ ↦ m.isZero_homology_cokernel_twistedIndexSubobject_of_ind_le hM hb (by omega) _

/-- The strong convergence isomorphism
`TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIndBoundedAbove` is an instance of
`TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIsZero`. -/
theorem indexSpectralSequencePageXIsoGradedOfIndBoundedAbove_eq {k₀ : ℤ}
    (hℳ : ∀ k, k < k₀ → ℳ k = ⊥) {b : ℤ} (hb : ∀ x, ind x ≤ b) (r : ℤ) (hr : 2 ≤ r)
    (pq : ℤ × ℤ) (hrb : b ≤ pq.2 + r - 1) (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) :
    m.indexSpectralSequencePageXIsoGradedOfIndBoundedAbove hM hℳ hb r hr pq hrb hrk =
      m.indexSpectralSequencePageXIsoGradedOfIsZero hM r hr pq
        (m.isZero_homology_twistedIndexSubobject_of_add_lt hM hℳ (by omega))
        fun _ _ ↦ m.isZero_homology_cokernel_twistedIndexSubobject_of_ind_le hM hb (by omega) _ :=
  -- The isomorphism is defined as this generic isomorphism.
  (rfl)

end Convergence

end TauCeti.TwistingCocycle
