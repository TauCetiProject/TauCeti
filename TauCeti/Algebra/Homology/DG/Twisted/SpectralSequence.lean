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
public import TauCeti.Algebra.Homology.DG.Module.Right.Cohomology
import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Splitting
import TauCeti.Algebra.Homology.SpectralSequence.Degeneration

/-!
# The spectral sequence of the twisted complex

The canonical index filtration `TwistingCocycle.twistedIndexSubobject` gives a spectral sequence
of the twisted cochain complex. Strong convergence follows from the generic
`CochainComplex.filtrationSpectralSequencePageXIsoGradedOfFinite` in
`TauCeti.Algebra.Homology.SpectralSequence.Filtered.Convergence`, using
`TwistingCocycle.twistedIndexSubobject_eq_bot` and
`TwistingCocycle.twistedIndexSubobject_eq_top` to supply the finite filtration bounds.

The convergence theorems below bound only the cohomology `H(ℳ)` of the coefficients, which for a
DG local system is its homology, and not the coefficients themselves. The `(i + 1)`-st graded piece
`F_{i+1} / F_i` of the index filtration is the twisted complex of the zero cocycle on the
generators of index `i + 1`, whose cohomology in degree `k` is a product of copies of
`H^{k+i+1}(ℳ)`; so it has no cohomology in degree `k` when `H^{k+i+1}(ℳ) = 0`
(`TwistingCocycle.isZero_homology_cokernel_twistedIndexSubobject_of_cohomologyGrading_eq_bot`).
The stage `F_p` is built from the graded pieces below it by short exact sequences, so it has no
cohomology in degree `k` when `H^{k+j}(ℳ) = 0` for every `j ≤ p`
(`TwistingCocycle.isZero_homology_twistedIndexSubobject_of_cohomologyGrading_eq_bot`).

When the cohomology of the coefficients vanishes in positive degrees and the generators have index
greater than `a`, the graded pieces therefore have no cohomology in high degrees, so the generic
`CochainComplex.filtrationSpectralSequencePageXIsoGradedOfExhaustive` gives a strong convergence
isomorphism `TwistingCocycle.indexSpectralSequencePageXIsoGraded` whose page bound depends only on
`a` and `(p, q)`, not on the largest index of a generator. This is the form used for continuation
systems in `TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Convergence`. It holds in
particular for coefficients concentrated in cohomological degrees `≤ 0`, for which the twisted
complex and the graded pieces themselves vanish in high degrees
(`TwistingCocycle.isZero_twistedCochainComplex_X`,
`TwistingCocycle.isZero_cokernel_twistedIndexSubobject_X`).

Dually, when the cohomology of the coefficients vanishes in degrees `< k₀` and the generators have
index at most `b`, the stage `F_p` has no cohomology in degrees `k` with `k + p < k₀`, and the
filtration reaches the whole twisted complex at `b`. The same generic theorem then gives a strong
convergence isomorphism
`TauCeti.TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIndBoundedAbove` whose page bound
depends only on `k₀`, `b` and `(p, q)`, not on the smallest index of a generator. For
coefficients concentrated in cohomological degrees `≥ k₀` the stage `F_p` itself vanishes in those
degrees (`TauCeti.TwistingCocycle.isZero_twistedIndexSubobject_X`).

These bounds on `H(ℳ)` are the conditions on the coefficients in conditions (A) and (B) of
Barraud–Damian–Humilière–Oancea, Theorem 3.49(ii). Both isomorphisms are instances of
`TauCeti.TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIsZero`, the generic theorem for
the exhaustive index filtration, whose hypotheses are the vanishing of the cohomology of a stage
`F_{q-r+2}` and of the graded pieces `F_{i+1} / F_i` with `q + r - 1 ≤ i`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definition 3.38 and Theorem 3.49.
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
    ((HomologicalComplex.eval _ _ k).mapIso (m.twistedIndexSubobjectCokernelIso dM hM i))

/-- **The graded piece `F_{i+1} / F_i` of the index filtration has no cohomology in degree `k` when
`H^{k+i+1}(ℳ) = 0`.** It is the twisted complex of the zero cocycle on the generators of index
`i + 1`, whose cohomology in degree `k` is a product of copies of `H^{k+i+1}(ℳ)`
(`TauCeti.isZero_indexGradedPieceComplex_homology`). -/
theorem isZero_homology_cokernel_twistedIndexSubobject_of_cohomologyGrading_eq_bot {i k : ℤ}
    (hH : hM.cohomologyGrading (k + (i + 1)) = ⊥) :
    IsZero ((cokernel (Subobject.ofLE (m.twistedIndexSubobject hM i)
      (m.twistedIndexSubobject hM (i + 1))
      (m.twistedIndexSubobject_mono hM (Int.le_add_one le_rfl)))).homology k) :=
  (isZero_indexGradedPieceComplex_homology hM ind hH).of_iso
    (HomologicalComplex.homologyMapIso (m.twistedIndexSubobjectCokernelIso dM hM i) k)

/-- **Vanishing of the index spectral sequence in a low coefficient degree.** If
`H^{p+2q+1}(ℳ) = 0`, the object at `(p, q)` of every page `r ≥ 2` of the index spectral sequence
vanishes: on the first page it is the cohomology in degree `p + q` of the graded piece
`F_{q+1} / F_q`, a product of copies of `H^{p+2q+1}(ℳ)`. -/
theorem isZero_indexSpectralSequence_page_X_of_cohomologyGrading_eq_bot (r : ℤ) (hr : 2 ≤ r)
    (pq : ℤ × ℤ) (hH : hM.cohomologyGrading (pq.1 + 2 * pq.2 + 1) = ⊥) :
    IsZero (((m.indexSpectralSequence dM hM).page r hr).X pq) :=
  (m.indexSpectralSequence dM hM).isZero_page_X_of_le le_rfl
    ((((m.isZero_homology_cokernel_twistedIndexSubobject_of_cohomologyGrading_eq_bot hM
      (i := pq.2) (k := pq.1 + pq.2) (by rwa [show pq.1 + pq.2 + (pq.2 + 1) =
        pq.1 + 2 * pq.2 + 1 by ring])).of_iso
        ((HomologicalComplex.homologyFunctor _ _ _).mapIso
          (m.twistedIndexSubobjectCokernelIso dM hM pq.2)).symm)).of_iso
      (m.indexSpectralSequenceFirstPageXIso dM hM pq)) r hr

/-- If every generator has index greater than `a`, then each stage `F_j` of the index filtration
with `j ≤ a` is zero, so it has no cohomology. -/
theorem isZero_homology_twistedIndexSubobject_of_lt_ind {a : ℤ} (ha : ∀ x, a < ind x) {j : ℤ}
    (hj : j ≤ a) (n : ℤ) :
    IsZero ((m.twistedIndexSubobject hM j :
      CochainComplex (ModuleCat.{max uP uM} R) ℤ).homology n) :=
  Subobject.isZero_homology_of_eq_bot _ (le_bot_iff.mp ((m.twistedIndexSubobject_mono hM
    hj).trans (m.twistedIndexSubobject_eq_bot hM ha).le)) _

/-- The complex `F_p` of the index filtration has no cohomology in degree `k` when `H^{k+j}(ℳ) = 0`
for every `j ≤ p`, by induction on `p` along the short exact sequences
`F_p ⟶ F_{p+1} ⟶ F_{p+1} / F_p`, starting below all indices, where `F_p` is zero. -/
private theorem isZero_homology_twistedIndexCochainComplex_of_cohomologyGrading_eq_bot (k : ℤ)
    (p : ℤ) (hH : ∀ j ≤ p, hM.cohomologyGrading (k + j) = ⊥) :
    IsZero ((m.twistedIndexCochainComplex hM p).homology k) := by
  obtain ⟨b, hb⟩ := (Set.finite_range ind).bddBelow
  -- Below the smallest index `b`, the complex `F_q` is zero.
  have hbot (q : ℤ) (hq : q ≤ b - 1) : IsZero ((m.twistedIndexCochainComplex hM q).homology k) :=
    (HomologicalComplex.homologyFunctor _ _ k).map_isZero
      ((m.isZero_twistedIndexFiltrationFunctor_obj dM hM fun x ↦ by
        have := hb (Set.mem_range_self x)
        omega).of_iso (m.twistedIndexFiltrationFunctorObjIso dM hM q).symm)
  induction p using Int.inductionOn' (b := b - 1) with
  | zero => exact hbot _ le_rfl
  | succ p _ ih =>
    -- The cohomology of `F_{p+1}` sits between that of `F_p` and that of `F_{p+1} / F_p`.
    have hS := m.twistedIndexShortComplex_shortExact dM hM p
    rw [twistedIndexShortComplex_def] at hS
    exact (hS.homology_exact₂ k).isZero_X₂
      ((ih fun j hj ↦ hH j (by omega)).eq_of_src _ _)
      ((isZero_indexGradedPieceComplex_homology hM ind (hH (p + 1) le_rfl)).eq_of_tgt _ _)
  | pred p _ _ => exact hbot _ (by omega)

/-- **The stage `F_p` of the index filtration has no cohomology in degree `k` when
`H^{k+j}(ℳ) = 0` for every `j ≤ p`.** The graded pieces `F_{j+1} / F_j` with `j < p` have no
cohomology in degree `k`, and `F_p` is zero below all indices. -/
theorem isZero_homology_twistedIndexSubobject_of_cohomologyGrading_eq_bot {p k : ℤ}
    (hH : ∀ j ≤ p, hM.cohomologyGrading (k + j) = ⊥) :
    IsZero ((m.twistedIndexSubobject hM p :
      CochainComplex (ModuleCat.{max uP uM} R) ℤ).homology k) :=
  (m.isZero_homology_twistedIndexCochainComplex_of_cohomologyGrading_eq_bot hM k p hH).of_iso
    (HomologicalComplex.homologyMapIso (eqToIso (CochainComplex.filtrationFunctor_obj_coe
      (m.twistedIndexSubobject hM) (m.twistedIndexSubobject_mono hM) p).symm ≪≫
        m.twistedIndexFiltrationFunctorObjIso dM hM p) k)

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

/-- **Strong convergence of the index spectral sequence.** Suppose that the cohomology of the
coefficients vanishes in positive degrees and that every generator has index greater than `a`.
Then, on every page `r ≥ 2` with `q - r + 2 ≤ a` and `2 ≤ p + 2q + r`, the object at `(p, q)` is
the graded piece `F_{q+1} H^{p+q} / F_q H^{p+q}` of the filtration of the cohomology of the twisted
complex. The bound on `r` does not depend on the largest index of a generator. -/
noncomputable def indexSpectralSequencePageXIsoGraded
    (hH : ∀ k, 0 < k → hM.cohomologyGrading k = ⊥) {a : ℤ}
    (ha : ∀ x, a < ind x) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a)
    (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) :
    ((m.indexSpectralSequence dM hM).page r).X pq ≅
      cokernel ((CochainComplex.spectralObject
        (m.twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationMap pq.2 (pq.1 + pq.2)) :=
  m.indexSpectralSequencePageXIsoGradedOfIsZero hM r hr pq
    (m.isZero_homology_twistedIndexSubobject_of_lt_ind hM ha hra _)
    fun _ _ ↦ m.isZero_homology_cokernel_twistedIndexSubobject_of_cohomologyGrading_eq_bot hM
      (hH _ (by omega))

/-- The strong convergence isomorphism `TwistingCocycle.indexSpectralSequencePageXIsoGraded` is
an instance of `TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIsZero`. -/
theorem indexSpectralSequencePageXIsoGraded_eq (hH : ∀ k, 0 < k → hM.cohomologyGrading k = ⊥)
    {a : ℤ}
    (ha : ∀ x, a < ind x) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a)
    (hrb : 2 ≤ pq.1 + 2 * pq.2 + r) :
    m.indexSpectralSequencePageXIsoGraded hM hH ha r hr pq hra hrb =
      m.indexSpectralSequencePageXIsoGradedOfIsZero hM r hr pq
        (m.isZero_homology_twistedIndexSubobject_of_lt_ind hM ha hra _)
        fun _ _ ↦ m.isZero_homology_cokernel_twistedIndexSubobject_of_cohomologyGrading_eq_bot hM
          (hH _ (by omega)) :=
  -- The isomorphism is defined as this generic isomorphism.
  (rfl)

/-- **Strong convergence of the index spectral sequence for coefficients cohomologically bounded
below and indices bounded above.** Suppose that the cohomology of the coefficients vanishes in
degrees `< k₀` and that every generator has index at most `b`. Then, on every page
`r ≥ 2` with `b ≤ q + r - 1` and `p + 2q + 3 < k₀ + r`, the object at `(p, q)` is the graded piece
`F_{q+1} H^{p+q} / F_q H^{p+q}` of the filtration of the cohomology of the twisted complex. The
bound on `r` depends only on `k₀`, `b` and `(p, q)`, not on the smallest index of a generator. -/
noncomputable def indexSpectralSequencePageXIsoGradedOfIndBoundedAbove {k₀ : ℤ}
    (hH : ∀ k, k < k₀ → hM.cohomologyGrading k = ⊥) {b : ℤ} (hb : ∀ x, ind x ≤ b) (r : ℤ)
    (hr : 2 ≤ r)
    (pq : ℤ × ℤ) (hrb : b ≤ pq.2 + r - 1) (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) :
    ((m.indexSpectralSequence dM hM).page r).X pq ≅
      cokernel ((CochainComplex.spectralObject
        (m.twistedIndexFiltrationFunctor dM hM)).abutmentFiltrationMap pq.2 (pq.1 + pq.2)) :=
  m.indexSpectralSequencePageXIsoGradedOfIsZero hM r hr pq
    (m.isZero_homology_twistedIndexSubobject_of_cohomologyGrading_eq_bot hM
      fun _ _ ↦ hH _ (by omega))
    fun _ _ ↦ m.isZero_homology_cokernel_twistedIndexSubobject_of_ind_le hM hb (by omega) _

/-- The strong convergence isomorphism
`TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIndBoundedAbove` is an instance of
`TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIsZero`. -/
theorem indexSpectralSequencePageXIsoGradedOfIndBoundedAbove_eq {k₀ : ℤ}
    (hH : ∀ k, k < k₀ → hM.cohomologyGrading k = ⊥) {b : ℤ} (hb : ∀ x, ind x ≤ b) (r : ℤ)
    (hr : 2 ≤ r)
    (pq : ℤ × ℤ) (hrb : b ≤ pq.2 + r - 1) (hrk : pq.1 + 2 * pq.2 + 3 < k₀ + r) :
    m.indexSpectralSequencePageXIsoGradedOfIndBoundedAbove hM hH hb r hr pq hrb hrk =
      m.indexSpectralSequencePageXIsoGradedOfIsZero hM r hr pq
        (m.isZero_homology_twistedIndexSubobject_of_cohomologyGrading_eq_bot hM
          fun _ _ ↦ hH _ (by omega))
        fun _ _ ↦ m.isZero_homology_cokernel_twistedIndexSubobject_of_ind_le hM hb (by omega) _ :=
  -- The isomorphism is defined as this generic isomorphism.
  (rfl)

end Convergence

end TauCeti.TwistingCocycle
