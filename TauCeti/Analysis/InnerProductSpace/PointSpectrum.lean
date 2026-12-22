/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Semisimple
public import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
public import TauCeti.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.InnerProductSpace.Symmetric.FunctionalCalculus
public import TauCeti.LinearAlgebra.Eigenspace.Nonneg
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Restricted point spectra and point-spectral subspaces

Let `A` be an endomorphism of a vector space `E` over `𝕜 = ℝ` or `ℂ`. This file sets up the
basis-free vocabulary in which spectral-subspace perturbation estimates are stated.

* The *restricted point spectrum* `A.restrictedPointSpectrum U` of `A` on a subspace `U` is the
  set of real `λ` for which some nonzero `x ∈ U` satisfies `A x = λ x`. The subspace `U` need not
  be invariant under `A`.
* `A.PointSpectrumIn U Ω` says that this restricted point spectrum is contained in a set
  `Ω ⊆ ℝ`.
* The *point-spectral subspace* `A.pointSpectralSubspace Ω` is the sum of the eigenspaces of `A`
  at the eigenvalues `λ ∈ Ω`, that is, the span of the eigenvectors with eigenvalue in `Ω`.

Eigenspaces for distinct eigenvalues are independent, so an eigenvector lying in
`A.pointSpectralSubspace Ω` has its eigenvalue in `Ω`: the point-spectral subspace selected by `Ω`
carries only point spectrum in `Ω` (`Module.End.pointSpectrumIn_pointSpectralSubspace`). This holds
for every endomorphism, in any dimension.

For a symmetric operator on a finite-dimensional inner product space, the eigenspaces at real
eigenvalues are mutually orthogonal and span `E`. Hence the point-spectral subspaces selected by
`Ω` and by its complement are orthogonal complements of each other, the point-spectral subspace is
the span of the vectors of an ordered eigenbasis whose eigenvalues lie in `Ω`, and its orthogonal
projection is the functional calculus `𝟙_Ω(A)` of the indicator function of `Ω`. When `A` is
moreover injective, its negative and positive spectral subspaces are complementary. The quadratic
form `x ↦ re ⟪A x, x⟫` is negative definite on the negative spectral subspace
`A.pointSpectralSubspace (Iio 0)` and positive definite on the positive spectral subspace
`A.pointSpectralSubspace (Ioi 0)`.

On a finite-dimensional subspace invariant under a symmetric operator, point-spectral containment
is equivalent to a quadratic-form bound: the restricted point spectrum lies in `(-∞, a]` exactly
when `re ⟪A x, x⟫ ≤ a ‖x‖²` on the subspace, and in `[a, ∞)` exactly when
`a ‖x‖² ≤ re ⟪A x, x⟫` there. The implication from the form bound to the spectral containment
needs neither symmetry, invariance, nor finite dimensionality.

Perturbation bounds for spectral subspaces assume that the spectral data being compared are
separated. Three forms of this hypothesis are named here, all stated over restricted point spectra
of two operators `A` on `E` and `B` on `F`: a *separation* `δ ≤ |μ - ν|` with no ordering, an
*ordered gap* `μ + δ ≤ ν`, and an *interval/exterior gap*, where the spectrum of `A` lies in
`[a, b]` and that of `B` outside `(a - δ, b + δ)`. The latter two imply the first.
An *internal gap* additionally records invariance of a subspace and separation of its point
spectrum from that of its orthogonal complement.

## Main definitions

* `Module.End.restrictedPointSpectrum A U`: the real eigenvalues of `A` with an eigenvector in `U`.
* `Module.End.PointSpectrumIn A U Ω`: the restricted point spectrum of `A` on `U` lies in `Ω`.
* `Module.End.pointSpectralSubspace A Ω`: the sum of the eigenspaces of `A` at eigenvalues in `Ω`.
* `Module.End.PointSpectraSeparated A U B V δ`: the restricted point spectra of `A` on `U` and of
  `B` on `V` are at distance at least `δ`.
* `Module.End.PointOrderedGap A U B V δ`: the first lies below the second with margin `δ`.
* `Module.End.PointIntervalExteriorGap A U B V a b δ`: the first lies in `[a, b]` and the second
  outside `(a - δ, b + δ)`.
* `Module.End.PointInternalGap A U δ`: invariance of `U` together with spectral separation
  between `U` and its orthogonal complement.

## Main statements

* `Module.End.mem_restrictedPointSpectrum_iff`: `λ` lies in the restricted point spectrum on `U`
  exactly when `A x = λ x` for some nonzero `x ∈ U`.
* `Module.End.pointSpectrumIn_pointSpectralSubspace`: the point-spectral subspace selected by `Ω`
  has restricted point spectrum in `Ω`.
* `Module.End.pointSpectralSubspace_conj`: conjugating by a linear equivalence transports the
  point-spectral subspaces.
* `Module.End.map_pointSpectralSubspace_le_of_commute`: an endomorphism commuting with `A`
  preserves the point-spectral subspaces of `A`.
* `Module.End.pointSpectralSubspace_sub_smul_id`: the point-spectral subspaces of `A - c` are those
  of `A` with the selected set shifted by `c`.
* `Module.End.pointSpectralSubspace_eq_eigenspace`: if `μ` is the only eigenvalue in `Ω`, the
  point-spectral subspace selected by `Ω` is the eigenspace at `μ`;
  `Module.End.pointSpectralSubspace_Ico_eq_eigenspace` specialises this to `[a, b)`.
* `Module.End.finrank_pointSpectralSubspace_eq_finsum_finrank_eigenspace`: in finite dimension, the
  dimension of `A.pointSpectralSubspace Ω` is the sum of the dimensions of `A.eigenspace μ` over
  `μ ∈ Ω`.
* `Module.End.finrank_pointSpectralSubspace_union` and
  `Module.End.finrank_pointSpectralSubspace_Iio_eq_add`: in finite dimension, these dimensions are
  additive over disjoint unions, so the eigenvalues below `b` are those below `a` and those in
  `[a, b)`.
* `LinearMap.IsSymmetric.orthogonal_pointSpectralSubspace`: for symmetric `A` in finite dimension,
  `(A.pointSpectralSubspace Ω)ᗮ = A.pointSpectralSubspace Ωᶜ`.
* `LinearMap.IsSymmetric.finrank_pointSpectralSubspace_add_finrank_pointSpectralSubspace_compl`:
  the dimensions of the point-spectral subspaces selected by `Ω` and `Ωᶜ` add up to `dim E`; for
  injective `A` the same holds for `Iio 0` and `Ioi 0`
  (`IsSymmetric.finrank_pointSpectralSubspace_Iio_zero_add_finrank_pointSpectralSubspace_Ioi_zero`).
* `LinearMap.IsSymmetric.orthogonal_pointSpectralSubspace_Iio_zero` and
  `LinearMap.IsSymmetric.orthogonal_pointSpectralSubspace_Ioi_zero`: for injective symmetric `A`,
  the negative and positive spectral subspaces are orthogonal complements.
* `LinearMap.IsSymmetric.pointSpectralSubspace_eq_eigenvectorSpan`: the point-spectral subspace is
  spanned by the vectors of the ordered eigenbasis whose eigenvalues lie in `Ω`.
* `LinearMap.IsSymmetric.coe_starProjection_pointSpectralSubspace`: its orthogonal projection is
  the functional calculus of the indicator function of `Ω`.
* `LinearMap.IsSymmetric.re_inner_apply_self_lt_zero_of_mem_pointSpectralSubspace` and
  `LinearMap.IsSymmetric.re_inner_apply_self_pos_of_mem_pointSpectralSubspace`: the quadratic form
  of a symmetric operator is negative definite on its point-spectral subspaces selected by negative
  reals, and positive definite on those selected by positive reals.
* `LinearMap.IsSymmetric.eq_starProjection_pointSpectralSubspace_Iio_zero`: for injective
  symmetric `A`, an idempotent commuting with `A`, with the form of `A` negative definite on its
  range and positive definite on its kernel, is the orthogonal projection onto the negative
  spectral subspace.
* `ContinuousLinearMap.abs_le_norm_of_mem_restrictedPointSpectrum`: every real eigenvalue of a
  bounded operator `T` has absolute value at most `‖T‖`.
* `ContinuousLinearMap.pointSpectralSubspace_inter_closedBall_norm`: consequently the
  point-spectral subspaces of `T` only see the selected reals in `[-‖T‖, ‖T‖]`.
* `ContinuousLinearMap.ker_sub_smul_id_eq_bot_of_not_hasEigenvalue`: if `μ` is not an eigenvalue
  of a bounded operator `T`, then `T - μ • id` is injective.
* `ContinuousLinearMap.isSymmetric_sub_smul_id`: shifting a symmetric bounded operator by a real
  multiple of the identity keeps it symmetric.
* `LinearMap.IsSymmetric.pointSpectrumIn_Iic_iff`, `LinearMap.IsSymmetric.pointSpectrumIn_Ici_iff`:
  on a finite-dimensional invariant subspace, point-spectral containment in a half-line is a
  quadratic-form bound.
* `LinearMap.IsSymmetric.re_inner_apply_self_nonneg_of_mem_pointSpectralSubspace`: in finite
  dimensions, the quadratic form of a symmetric operator is positive semidefinite on its
  point-spectral subspaces selected by nonnegative reals.
* `LinearMap.IsSymmetric.le_pointSpectralSubspace_of_pointSpectrumIn`: a finite-dimensional
  invariant subspace with point spectrum in `Ω` lies in the point-spectral subspace of `Ω`.
* `LinearMap.IsSymmetric.pointSpectralSubspace_eq_of_pointSpectrumIn`: a finite-dimensional
  invariant subspace with point spectrum in `Ω`, whose orthogonal complement has point spectrum
  in `Ωᶜ`, is the point-spectral subspace of `Ω`.
* `LinearMap.IsSymmetric.pointSpectralSubspace_eq_span_singleton`,
  `LinearMap.IsSymmetric.pointSpectralSubspace_Ici_eq_span_singleton`: the point-spectral subspace
  is the line through an eigenvector `θ` with eigenvalue `γ ∈ Ω` when the eigenvalues carried by
  `θᗮ` avoid `Ω`, in particular, for `Ω = [c, ∞)` with `c ≤ γ`, when the quadratic form on `θᗮ`
  stays below `c`.
* `LinearMap.IsSymmetric.norm_apply_sub_smul_le_of_pointSpectrumIn`,
  `LinearMap.IsSymmetric.mul_norm_le_norm_apply_sub_smul_of_pointSpectrumIn`: on a
  finite-dimensional invariant subspace, if every eigenvalue lies within `r` of `c` then
  `‖T x - c x‖ ≤ r ‖x‖`, and if every eigenvalue is at distance at least `r` from `c` then
  `r ‖x‖ ≤ ‖T x - c x‖`.
* `Module.End.PointOrderedGap.pointSpectraSeparated`,
  `Module.End.PointIntervalExteriorGap.pointSpectraSeparated`: ordered and interval/exterior gaps
  are separations.
* `Module.End.pointSpectrumIn_orthogonal_pointSpectralSubspace`: the orthogonal complement
  of a point-spectral subspace has no eigenvectors with eigenvalues in the selected set.
* `Module.End.pointInternalGap_pointSpectralSubspace`: a point-spectral subspace of any
  endomorphism has an internal gap when its selected and complementary *actual eigenvalues*
  are separated by the stated margin.
* `Module.End.PointOrderedGap.of_pointSpectrumIn`,
  `Module.End.PointOrderedGap.of_re_inner_apply_self`: containment on opposite sides of a cut, or
  opposite quadratic-form bounds, give an ordered gap.
* `Module.End.PointIntervalExteriorGap.of_re_inner_apply_self`: an upper quadratic-form bound
  for a bounded operator `T` on `U` and a lower one for `B` on `V` give an interval/exterior gap
  with interval `[-‖T‖, a]`.
* `Module.End.exists_pos_pointSpectraSeparated_iff_disjoint`: in finite dimension, two restricted
  point spectra are separated by a positive distance exactly when they are disjoint.
* `LinearMap.IsSymmetric.eigenvalues_ne_eigenvalues_of_disjoint`: for symmetric `A` and `B` with
  disjoint point spectra, eigenbasis eigenvalues of `A` and of `B` are distinct.

## References

* C. Davis, W. M. Kahan, *The rotation of eigenvectors by a perturbation. III*,
  SIAM J. Numer. Anal. **7** (1970), 1–46.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997), §VII.3.
-/

public section

open Module.End
open scoped InnerProductSpace
open scoped Pointwise

namespace Module.End

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-! ### The restricted point spectrum -/

/-- The *restricted point spectrum* of `A` on a subspace `U`: the real numbers `λ` for which `A`
has an eigenvector in `U` with eigenvalue `λ`. The subspace `U` need not be invariant. -/
def restrictedPointSpectrum (A : Module.End 𝕜 E) (U : Submodule 𝕜 E) : Set ℝ :=
  {μ | ∃ x ∈ U, A.HasEigenvector (μ : 𝕜) x}

variable {A : Module.End 𝕜 E} {U V : Submodule 𝕜 E} {μ : ℝ}

/-- A real number lies in the restricted point spectrum of `A` on `U` exactly when `A x = μ x`
for some nonzero `x ∈ U`. -/
theorem mem_restrictedPointSpectrum_iff :
    μ ∈ A.restrictedPointSpectrum U ↔ ∃ x ∈ U, x ≠ 0 ∧ A x = (μ : 𝕜) • x := by
  simp [restrictedPointSpectrum, hasEigenvector_iff, and_comm]

/-- A nonzero vector `x ∈ U` with `A x = μ x` places `μ` in the restricted point spectrum of `A`
on `U`. -/
theorem mem_restrictedPointSpectrum {x : E} (hxU : x ∈ U) (hx0 : x ≠ 0)
    (hx : A x = (μ : 𝕜) • x) : μ ∈ A.restrictedPointSpectrum U :=
  mem_restrictedPointSpectrum_iff.mpr ⟨x, hxU, hx0, hx⟩

/-- A real number lies in the restricted point spectrum of `A` on `U` exactly when `U` meets the
corresponding eigenspace of `A` nontrivially. -/
theorem mem_restrictedPointSpectrum_iff_inf_eigenspace_ne_bot :
    μ ∈ A.restrictedPointSpectrum U ↔ U ⊓ A.eigenspace (μ : 𝕜) ≠ ⊥ := by
  simp [restrictedPointSpectrum, Submodule.ne_bot_iff, hasEigenvector_iff, and_assoc]

/-- The restricted point spectrum is monotone in the subspace. -/
theorem restrictedPointSpectrum_mono (hUV : U ≤ V) :
    A.restrictedPointSpectrum U ⊆ A.restrictedPointSpectrum V :=
  fun _ ⟨x, hx, hxe⟩ ↦ ⟨x, hUV hx, hxe⟩

/-- The restricted point spectrum on the zero subspace is empty. -/
@[simp]
theorem restrictedPointSpectrum_bot : A.restrictedPointSpectrum ⊥ = ∅ := by
  ext μ
  simp only [mem_restrictedPointSpectrum_iff, Submodule.mem_bot, Set.mem_empty_iff_false,
    iff_false, not_exists, not_and]
  exact fun _ hx hx0 ↦ (hx0 hx).elim

/-- The restricted point spectrum on the whole space is the set of real eigenvalues. -/
@[simp]
theorem restrictedPointSpectrum_top :
    A.restrictedPointSpectrum ⊤ = {μ : ℝ | A.HasEigenvalue (μ : 𝕜)} := by
  ext μ
  simp only [mem_restrictedPointSpectrum_iff_inf_eigenspace_ne_bot, top_inf_eq, Set.mem_ofPred_eq]
  exact Iff.rfl

/-! ### Point-spectral containment -/

/-- `A.PointSpectrumIn U Ω` says that every real eigenvalue of `A` carried by an eigenvector in
`U` lies in `Ω`. -/
def PointSpectrumIn (A : Module.End 𝕜 E) (U : Submodule 𝕜 E) (Ω : Set ℝ) : Prop :=
  A.restrictedPointSpectrum U ⊆ Ω

/-- Point-spectral containment is equivalent to inclusion of the restricted point spectrum.
This provides the subset characterization without unfolding `PointSpectrumIn` in client modules. -/
theorem pointSpectrumIn_iff_restrictedPointSpectrum_subset {Ω : Set ℝ} :
    A.PointSpectrumIn U Ω ↔ A.restrictedPointSpectrum U ⊆ Ω :=
  Iff.rfl

/-- Point-spectral containment in `Ω` says that `A x = μ x` with `x ∈ U` nonzero forces
`μ ∈ Ω`. -/
theorem pointSpectrumIn_iff {Ω : Set ℝ} :
    A.PointSpectrumIn U Ω ↔ ∀ x ∈ U, x ≠ 0 → ∀ μ : ℝ, A x = (μ : 𝕜) • x → μ ∈ Ω :=
  ⟨fun h _ hxU hx0 _ hx ↦ h (mem_restrictedPointSpectrum hxU hx0 hx), fun h _ hμ ↦
    let ⟨x, hxU, hx0, hx⟩ := mem_restrictedPointSpectrum_iff.mp hμ
    h x hxU hx0 _ hx⟩

/-- Point-spectral containment passes to smaller subspaces and larger sets of values. -/
theorem PointSpectrumIn.mono {Ω Ω' : Set ℝ} (h : A.PointSpectrumIn V Ω) (hUV : U ≤ V)
    (hΩ : Ω ⊆ Ω') : A.PointSpectrumIn U Ω' :=
  (restrictedPointSpectrum_mono hUV).trans (h.trans hΩ)

/-! ### Point-spectral subspaces -/

/-- The *point-spectral subspace* of `A` selected by `Ω ⊆ ℝ`: the sum of the eigenspaces of `A`
at the eigenvalues in `Ω`, that is, the span of the eigenvectors whose eigenvalue lies in `Ω`
(`Module.End.pointSpectralSubspace_eq_span`). -/
def pointSpectralSubspace (A : Module.End 𝕜 E) (Ω : Set ℝ) : Submodule 𝕜 E :=
  ⨆ μ ∈ Ω, A.eigenspace (μ : 𝕜)

variable {Ω Ω' : Set ℝ}

/-- The point-spectral subspace selected by `Ω` is the supremum of the eigenspaces of `A` at the
eigenvalues in `Ω`. -/
theorem pointSpectralSubspace_eq_iSup :
    A.pointSpectralSubspace Ω = ⨆ μ ∈ Ω, A.eigenspace (μ : 𝕜) :=
  (rfl)

/-- The point-spectral subspace selected by `Ω` lies in `V` exactly when every eigenspace of `A`
at an eigenvalue in `Ω` does. -/
theorem pointSpectralSubspace_le_iff :
    A.pointSpectralSubspace Ω ≤ V ↔ ∀ μ ∈ Ω, A.eigenspace (μ : 𝕜) ≤ V :=
  iSup₂_le_iff

/-- The eigenspace of `A` at an eigenvalue in `Ω` lies in the point-spectral subspace. -/
theorem eigenspace_le_pointSpectralSubspace (hμ : μ ∈ Ω) :
    A.eigenspace (μ : 𝕜) ≤ A.pointSpectralSubspace Ω :=
  le_biSup (fun ν : ℝ ↦ A.eigenspace (ν : 𝕜)) hμ

/-- The point-spectral subspace selected by `Ω` is the span of the eigenvectors of `A` whose
eigenvalues lie in `Ω`. -/
theorem pointSpectralSubspace_eq_span :
    A.pointSpectralSubspace Ω =
      Submodule.span 𝕜 {x | ∃ μ ∈ Ω, A.HasEigenvector (μ : 𝕜) x} := by
  refine le_antisymm (iSup₂_le fun μ hμ x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · rcases eq_or_ne x 0 with rfl | hx0
    · exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨μ, hμ, hx, hx0⟩
  · rintro x ⟨μ, hμ, hx, -⟩
    exact eigenspace_le_pointSpectralSubspace hμ hx

/-- The point-spectral subspace selected by a single value is the eigenspace there. -/
@[simp]
theorem pointSpectralSubspace_singleton : A.pointSpectralSubspace {μ} = A.eigenspace (μ : 𝕜) :=
  iSup_singleton

/-- The point-spectral subspace is monotone in the selected set of eigenvalues. -/
theorem pointSpectralSubspace_mono (h : Ω ⊆ Ω') :
    A.pointSpectralSubspace Ω ≤ A.pointSpectralSubspace Ω' :=
  biSup_mono h

/-- The point-spectral subspace selected by the empty set is zero. -/
@[simp]
theorem pointSpectralSubspace_empty : A.pointSpectralSubspace ∅ = ⊥ := by
  simp [pointSpectralSubspace]

/-- The point-spectral subspace selected by `Ω` vanishes exactly when `A` has no eigenvalue in
`Ω`. -/
@[simp]
theorem pointSpectralSubspace_eq_bot_iff :
    A.pointSpectralSubspace Ω = ⊥ ↔ ∀ μ ∈ Ω, ¬A.HasEigenvalue (μ : 𝕜) := by
  rw [← le_bot_iff, pointSpectralSubspace_le_iff]
  simp only [le_bot_iff, hasEigenvalue_iff, not_not]

/-- The point-spectral subspace of a union is the sum of the two point-spectral subspaces. -/
@[simp]
theorem pointSpectralSubspace_union :
    A.pointSpectralSubspace (Ω ∪ Ω') = A.pointSpectralSubspace Ω ⊔ A.pointSpectralSubspace Ω' :=
  iSup_union

/-- An endomorphism commuting with `A` maps each point-spectral subspace of `A` into itself,
since it maps each eigenspace of `A` into itself. -/
theorem map_pointSpectralSubspace_le_of_commute {B : Module.End 𝕜 E} (h : Commute A B) :
    (A.pointSpectralSubspace Ω).map B ≤ A.pointSpectralSubspace Ω := by
  refine Submodule.map_le_iff_le_comap.mpr (iSup₂_le fun μ hμ x hx ↦ ?_)
  exact eigenspace_le_pointSpectralSubspace hμ
    (Module.End.mapsTo_genEigenspace_of_comm h (μ : 𝕜) 1 hx)

/-- An endomorphism maps each of its point-spectral subspaces into itself. -/
theorem map_pointSpectralSubspace_le :
    (A.pointSpectralSubspace Ω).map A ≤ A.pointSpectralSubspace Ω :=
  map_pointSpectralSubspace_le_of_commute (Commute.refl A)

/-- A linear map intertwining two endomorphisms carries each point-spectral subspace of the first
into the corresponding point-spectral subspace of the second. -/
theorem map_pointSpectralSubspace_le_of_comp_eq {E' : Type*} [AddCommGroup E'] [Module 𝕜 E']
    {B : Module.End 𝕜 E'} (U : E →ₗ[𝕜] E') (hU : B ∘ₗ U = U ∘ₗ A) (Ω : Set ℝ) :
    (A.pointSpectralSubspace Ω).map U ≤ B.pointSpectralSubspace Ω := by
  rw [Submodule.map_le_iff_le_comap]
  refine iSup₂_le fun μ hμ ↦ Submodule.map_le_iff_le_comap.mp ?_
  exact (map_genEigenspace_le U hU (μ : 𝕜) 1).trans (eigenspace_le_pointSpectralSubspace hμ)

/-- A linear equivalence intertwining two endomorphisms carries each point-spectral subspace of the
first onto the corresponding point-spectral subspace of the second. -/
theorem map_pointSpectralSubspace_of_comp_eq {E' : Type*} [AddCommGroup E'] [Module 𝕜 E']
    {B : Module.End 𝕜 E'} (U : E ≃ₗ[𝕜] E') (hU : B ∘ₗ U = U ∘ₗ A) (Ω : Set ℝ) :
    (A.pointSpectralSubspace Ω).map (U : E →ₗ[𝕜] E') = B.pointSpectralSubspace Ω := by
  refine le_antisymm (map_pointSpectralSubspace_le_of_comp_eq _ hU Ω) ?_
  have hU' : A ∘ₗ (U.symm : E' →ₗ[𝕜] E) = U.symm ∘ₗ B := by
    ext x
    apply U.injective
    simpa using (LinearMap.congr_fun hU (U.symm x)).symm
  rw [Submodule.map_equiv_eq_comap_symm, ← Submodule.map_le_iff_le_comap]
  exact map_pointSpectralSubspace_le_of_comp_eq _ hU' Ω

/-- Point-spectral subspaces selected by disjoint sets are disjoint, because eigenspaces for
distinct eigenvalues are independent. -/
theorem disjoint_pointSpectralSubspace (h : Disjoint Ω Ω') :
    Disjoint (A.pointSpectralSubspace Ω) (A.pointSpectralSubspace Ω') :=
  (A.eigenspaces_iSupIndep.comp RCLike.ofReal_injective).disjoint_biSup_biSup h

/-- **Spectral containment of point-spectral subspaces.** An eigenvector of `A` lying in the
point-spectral subspace selected by `Ω` has its eigenvalue in `Ω`. -/
theorem pointSpectrumIn_pointSpectralSubspace (A : Module.End 𝕜 E) (Ω : Set ℝ) :
    A.PointSpectrumIn (A.pointSpectralSubspace Ω) Ω := by
  intro μ hμ
  obtain ⟨x, hxΩ, hx0, hx⟩ := mem_restrictedPointSpectrum_iff.mp hμ
  by_contra hμΩ
  exact hx0 ((disjoint_pointSpectralSubspace (Set.disjoint_singleton_left.mpr hμΩ)).le_bot
    ⟨eigenspace_le_pointSpectralSubspace (Set.mem_singleton μ) (mem_eigenspace_iff.mpr hx), hxΩ⟩)

/-- The point-spectral subspace of `-A` selected by `Ω` is the point-spectral subspace of `A`
selected by `-Ω`. -/
@[simp]
theorem pointSpectralSubspace_neg :
    (-A).pointSpectralSubspace Ω = A.pointSpectralSubspace (-Ω) := by
  have h (μ : ℝ) : (-A).eigenspace (μ : 𝕜) = A.eigenspace ((-μ : ℝ) : 𝕜) := by
    ext x
    simp only [mem_eigenspace_iff, LinearMap.neg_apply, RCLike.ofReal_neg, neg_smul,
      neg_eq_iff_eq_neg]
  refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) (iSup₂_le fun μ hμ ↦ ?_)
  · rw [h]
    exact eigenspace_le_pointSpectralSubspace (Set.neg_mem_neg.mpr hμ)
  · simpa only [h, neg_neg] using
      eigenspace_le_pointSpectralSubspace (A := -A) (Set.mem_neg.mp hμ)

/-- The point-spectral subspace of `A - c` selected by `Ω` is the point-spectral subspace of `A`
selected by `Ω + c`: shifting an endomorphism by a real scalar shifts its eigenvalues. -/
@[simp]
theorem pointSpectralSubspace_sub_smul_id (c : ℝ) :
    (A - (c : 𝕜) • LinearMap.id).pointSpectralSubspace Ω =
      A.pointSpectralSubspace ((fun μ ↦ μ - c) ⁻¹' Ω) := by
  have h (μ : ℝ) :
      (A - (c : 𝕜) • LinearMap.id).eigenspace (μ : 𝕜) = A.eigenspace ((μ + c : ℝ) : 𝕜) := by
    ext x
    simp only [mem_eigenspace_iff, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      RCLike.ofReal_add, add_smul, sub_eq_iff_eq_add]
  refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) (iSup₂_le fun μ hμ ↦ ?_)
  · rw [h]
    exact eigenspace_le_pointSpectralSubspace (by simpa using hμ)
  · have hμc := h (μ - c)
    rw [sub_add_cancel] at hμc
    rw [← hμc]
    exact eigenspace_le_pointSpectralSubspace hμ

/-- If `μ ∈ Ω` is the only eigenvalue of `A` in `Ω`, the point-spectral subspace selected by `Ω`
is the eigenspace at `μ`. -/
theorem pointSpectralSubspace_eq_eigenspace (hμ : μ ∈ Ω)
    (h : ∀ ν ∈ Ω, ν ≠ μ → A.eigenspace (ν : 𝕜) = ⊥) :
    A.pointSpectralSubspace Ω = A.eigenspace (μ : 𝕜) := by
  refine le_antisymm (iSup₂_le fun ν hν ↦ ?_) (eigenspace_le_pointSpectralSubspace hμ)
  rcases eq_or_ne ν μ with rfl | hνμ
  · exact le_rfl
  · simp [h ν hν hνμ]

/-- If `μ ∈ [a, b)` is the only eigenvalue of `A` in `(a, b)` and `a` is not an eigenvalue, the
point-spectral subspace selected by `[a, b)` is the eigenspace at `μ`. -/
theorem pointSpectralSubspace_Ico_eq_eigenspace {a b : ℝ} (hμ : μ ∈ Set.Ico a b)
    (ha : ¬A.HasEigenvalue (a : 𝕜))
    (h : ∀ ν ∈ Set.Ioo a b, ν ≠ μ → ¬A.HasEigenvalue (ν : 𝕜)) :
    A.pointSpectralSubspace (Set.Ico a b) = A.eigenspace (μ : 𝕜) := by
  refine pointSpectralSubspace_eq_eigenspace hμ fun ν hν hνμ ↦ ?_
  rw [← not_ne_iff, ← hasEigenvalue_iff]
  rcases eq_or_lt_of_le hν.1 with rfl | hν₁
  · exact ha
  · exact h ν ⟨hν₁, hν.2⟩ hνμ

/-- The point-spectral subspace of the scalar `c` selected by a set containing `c` is the whole
space. -/
theorem pointSpectralSubspace_smul_id_of_mem {c : ℝ} (hc : c ∈ Ω) :
    ((c : 𝕜) • LinearMap.id : Module.End 𝕜 E).pointSpectralSubspace Ω = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ eigenspace_le_pointSpectralSubspace hc (mem_eigenspace_iff.mpr rfl)

/-- The point-spectral subspace of the scalar `c` selected by a set not containing `c` is zero. -/
theorem pointSpectralSubspace_smul_id_of_notMem {c : ℝ} (hc : c ∉ Ω) :
    ((c : 𝕜) • LinearMap.id : Module.End 𝕜 E).pointSpectralSubspace Ω = ⊥ := by
  refine eq_bot_iff.mpr (iSup₂_le fun μ hμ x hx ↦ ?_)
  have hμc : (μ : 𝕜) ≠ c := by
    rw [Ne, RCLike.ofReal_inj]
    rintro rfl
    exact hc hμ
  rw [mem_eigenspace_iff, LinearMap.smul_apply, LinearMap.id_apply] at hx
  rw [Submodule.mem_bot]
  by_contra hx0
  exact hμc (smul_left_injective 𝕜 hx0 hx.symm)

/-- The point-spectral subspace of the identity selected by a set containing `1` is the whole
space. With `Module.End.pointSpectralSubspace_neg` this also computes it for `-1`. -/
@[simp]
theorem pointSpectralSubspace_one_of_mem (h : 1 ∈ Ω) :
    (1 : Module.End 𝕜 E).pointSpectralSubspace Ω = ⊤ := by
  simpa [Module.End.one_eq_id] using pointSpectralSubspace_smul_id_of_mem (𝕜 := 𝕜) (E := E) h

/-- The point-spectral subspace of the identity selected by a set not containing `1` is zero.
With `Module.End.pointSpectralSubspace_neg` this also computes it for `-1`. -/
@[simp]
theorem pointSpectralSubspace_one_of_notMem (h : 1 ∉ Ω) :
    (1 : Module.End 𝕜 E).pointSpectralSubspace Ω = ⊥ := by
  simpa [Module.End.one_eq_id] using pointSpectralSubspace_smul_id_of_notMem (𝕜 := 𝕜) (E := E) h

/-- Conjugating an endomorphism by a linear equivalence transports its point-spectral subspaces:
the point-spectral subspace of `e ∘ A ∘ e⁻¹` selected by `Ω` is the image under `e` of that of
`A`. -/
theorem pointSpectralSubspace_conj {E' : Type*} [AddCommGroup E'] [Module 𝕜 E']
    (e : E ≃ₗ[𝕜] E') :
    (e.conj A).pointSpectralSubspace Ω = (A.pointSpectralSubspace Ω).map (e : E →ₗ[𝕜] E') := by
  have h (μ : ℝ) :
      (e.conj A).eigenspace (μ : 𝕜) = (A.eigenspace (μ : 𝕜)).map (e : E →ₗ[𝕜] E') := by
    ext x
    rw [Submodule.mem_map_equiv, mem_eigenspace_iff, mem_eigenspace_iff]
    simp [LinearEquiv.conj_apply, ← e.symm.injective.eq_iff]
  simp only [pointSpectralSubspace, Submodule.map_iSup, h]

/-- For an injective endomorphism, also selecting the eigenvalue `0` does not change a
point-spectral subspace. -/
theorem pointSpectralSubspace_insert_zero (hA : LinearMap.ker A = ⊥) :
    A.pointSpectralSubspace (insert 0 Ω) = A.pointSpectralSubspace Ω := by
  rw [Set.insert_eq, pointSpectralSubspace_union]
  simp [pointSpectralSubspace, eigenspace_zero, hA]

/-- **Spectral dimension sum formula.** For any endomorphism of a finite-dimensional space, the
dimension of the point-spectral subspace selected by `Ω` is the sum of the dimensions of its
eigenspaces at eigenvalues in `Ω` (only finitely many of which are nonzero). -/
theorem finrank_pointSpectralSubspace_eq_finsum_finrank_eigenspace [FiniteDimensional 𝕜 E]
    (A : Module.End 𝕜 E) (Ω : Set ℝ) :
    Module.finrank 𝕜 (A.pointSpectralSubspace Ω) =
      ∑ᶠ μ ∈ Ω, Module.finrank 𝕜 (A.eigenspace (μ : 𝕜)) := by
  let S : Set ℝ := Ω ∩ {μ : ℝ | A.HasEigenvalue (μ : 𝕜)}
  have hS : S.Finite :=
    (A.finite_hasEigenvalue.preimage RCLike.ofReal_injective.injOn).subset Set.inter_subset_right
  have hiSup : A.pointSpectralSubspace Ω = ⨆ μ : hS.toFinset, A.eigenspace (μ.val : 𝕜) := by
    refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_)
      (iSup_le fun μ ↦ eigenspace_le_pointSpectralSubspace (hS.mem_toFinset.mp μ.property).1)
    by_cases h : A.HasEigenvalue (μ : 𝕜)
    · exact le_iSup (fun ν : hS.toFinset ↦ A.eigenspace (ν.val : 𝕜))
        ⟨μ, hS.mem_toFinset.mpr ⟨hμ, h⟩⟩
    · rw [Module.End.hasEigenvalue_iff, not_not] at h
      simp [h]
  have hind : iSupIndep (fun μ : hS.toFinset ↦ A.eigenspace (μ.val : 𝕜)) :=
    (A.eigenspaces_iSupIndep.comp RCLike.ofReal_injective).comp Subtype.val_injective
  rw [hiSup, TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hind,
    Finset.sum_coe_sort hS.toFinset (fun μ : ℝ ↦ Module.finrank 𝕜 (A.eigenspace (μ : 𝕜)))]
  refine (finsum_mem_eq_sum_of_subset _ ?_ ?_).symm
  · rintro μ ⟨hμΩ, hμ0⟩
    rw [Set.Finite.coe_toFinset]
    refine ⟨hμΩ, ?_⟩
    rw [Set.mem_ofPred_eq, Module.End.hasEigenvalue_iff]
    rintro hbot
    exact hμ0 (by simp [hbot])
  · rw [Set.Finite.coe_toFinset]
    exact Set.inter_subset_left

/-- In finite dimension, the point-spectral subspace selected by a disjoint union of two sets has
the sum of the dimensions of the point-spectral subspaces selected by each. -/
theorem finrank_pointSpectralSubspace_union [FiniteDimensional 𝕜 E] (h : Disjoint Ω Ω') :
    Module.finrank 𝕜 (A.pointSpectralSubspace (Ω ∪ Ω')) =
      Module.finrank 𝕜 (A.pointSpectralSubspace Ω) +
        Module.finrank 𝕜 (A.pointSpectralSubspace Ω') := by
  rw [pointSpectralSubspace_union, ← Submodule.finrank_sup_add_finrank_inf_eq,
    (disjoint_pointSpectralSubspace (A := A) h).eq_bot, finrank_bot, add_zero]

/-- In finite dimension, for `a ≤ b` the eigenvalues of `A` below `b`, counted with multiplicity,
are those below `a` together with those in `[a, b)`. -/
theorem finrank_pointSpectralSubspace_Iio_eq_add [FiniteDimensional 𝕜 E] {a b : ℝ} (hab : a ≤ b) :
    Module.finrank 𝕜 (A.pointSpectralSubspace (Set.Iio b)) =
      Module.finrank 𝕜 (A.pointSpectralSubspace (Set.Iio a)) +
        Module.finrank 𝕜 (A.pointSpectralSubspace (Set.Ico a b)) := by
  rw [← finrank_pointSpectralSubspace_union, Set.Iio_union_Ico_eq_Iio hab]
  exact Set.disjoint_left.mpr fun _ hx hx' ↦ (Set.mem_Iio.mp hx).not_ge hx'.1

/-- Over `ℝ`, the point-spectral subspace selected by `[0, ∞)` is the sum
`Module.End.nonnegEigenspaces` of the eigenspaces with non-negative eigenvalue, which is defined
over any ordered ring. -/
theorem pointSpectralSubspace_Ici_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    (f : Module.End ℝ M) : f.pointSpectralSubspace (Set.Ici 0) = nonnegEigenspaces f := by
  simp [pointSpectralSubspace_eq_iSup, nonnegEigenspaces_def]

end Module.End

/-! ### Symmetric operators -/

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A : Module.End 𝕜 E}

/-- Point-spectral subspaces of a symmetric operator selected by disjoint sets are orthogonal. -/
theorem isOrtho_pointSpectralSubspace (hA : A.IsSymmetric) {Ω Ω' : Set ℝ} (h : Disjoint Ω Ω') :
    A.pointSpectralSubspace Ω ⟂ A.pointSpectralSubspace Ω' := by
  refine Submodule.isOrtho_iSup_left.mpr fun μ ↦ Submodule.isOrtho_iSup_left.mpr fun hμ ↦
    Submodule.isOrtho_iSup_right.mpr fun ν ↦ Submodule.isOrtho_iSup_right.mpr fun hν ↦ ?_
  refine hA.orthogonalFamily_eigenspaces.isOrtho ?_
  rw [Ne, RCLike.ofReal_inj]
  rintro rfl
  exact Set.disjoint_left.mp h hμ hν

variable [FiniteDimensional 𝕜 E]

/-- For a symmetric operator on a finite-dimensional space, the point-spectral subspaces selected by
`Ω` and by its complement together span the space. -/
theorem pointSpectralSubspace_sup_compl_eq_top (hA : A.IsSymmetric) (Ω : Set ℝ) :
    A.pointSpectralSubspace Ω ⊔ A.pointSpectralSubspace Ωᶜ = ⊤ := by
  rw [← Module.End.pointSpectralSubspace_union, Set.union_compl_self, eq_top_iff,
    ← Submodule.orthogonal_eq_bot_iff.mp hA.orthogonalComplement_iSup_eigenspaces_eq_bot]
  refine iSup_le fun μ ↦ ?_
  by_cases hμ : A.HasEigenvalue μ
  · rw [← RCLike.conj_eq_iff_re.mp (hA.conj_eigenvalue_eq_self hμ)]
    exact Module.End.eigenspace_le_pointSpectralSubspace (Set.mem_univ _)
  · rw [Module.End.hasEigenvalue_iff, not_not] at hμ
    simp [hμ]

/-- For an injective symmetric operator on a finite-dimensional space, the point-spectral subspaces
of the negative and of the positive eigenvalues are complementary. -/
theorem isCompl_pointSpectralSubspace_Iio_zero_Ioi_zero (hA : A.IsSymmetric)
    (hker : LinearMap.ker A = ⊥) :
    IsCompl (A.pointSpectralSubspace (Set.Iio 0)) (A.pointSpectralSubspace (Set.Ioi 0)) := by
  refine ⟨Module.End.disjoint_pointSpectralSubspace Set.Iio_disjoint_Ioi_same, ?_⟩
  rw [codisjoint_iff, ← Module.End.pointSpectralSubspace_insert_zero (Ω := Set.Ioi 0) hker,
    Set.insert_Ioi, ← Set.compl_Iio]
  exact hA.pointSpectralSubspace_sup_compl_eq_top _

/-- For a symmetric operator on a finite-dimensional space, the orthogonal complement of the
point-spectral subspace selected by `Ω` is the point-spectral subspace selected by `Ωᶜ`. -/
theorem orthogonal_pointSpectralSubspace (hA : A.IsSymmetric) (Ω : Set ℝ) :
    (A.pointSpectralSubspace Ω)ᗮ = A.pointSpectralSubspace Ωᶜ := by
  set P := A.pointSpectralSubspace Ω
  have hle : A.pointSpectralSubspace Ωᶜ ≤ Pᗮ :=
    (hA.isOrtho_pointSpectralSubspace disjoint_compl_right).ge
  calc Pᗮ = (A.pointSpectralSubspace Ωᶜ ⊔ P) ⊓ Pᗮ := by
        rw [sup_comm, hA.pointSpectralSubspace_sup_compl_eq_top, top_inf_eq]
    _ = A.pointSpectralSubspace Ωᶜ := by
        rw [sup_inf_assoc_of_le _ hle, Submodule.inf_orthogonal_eq_bot, sup_bot_eq]

/-- For a symmetric operator on a finite-dimensional space, the dimensions of the point-spectral
subspaces selected by `Ω` and by its complement add up to the dimension of the space. -/
theorem finrank_pointSpectralSubspace_add_finrank_pointSpectralSubspace_compl (hA : A.IsSymmetric)
    (Ω : Set ℝ) :
    Module.finrank 𝕜 (A.pointSpectralSubspace Ω) + Module.finrank 𝕜 (A.pointSpectralSubspace Ωᶜ) =
      Module.finrank 𝕜 E := by
  rw [← hA.orthogonal_pointSpectralSubspace]
  exact Submodule.finrank_add_finrank_orthogonal _

/-- For an injective symmetric operator on a finite-dimensional space, the numbers of negative and
of positive eigenvalues, counted with multiplicity, add up to the dimension of the space. -/
theorem finrank_pointSpectralSubspace_Iio_zero_add_finrank_pointSpectralSubspace_Ioi_zero
    (hA : A.IsSymmetric) (hker : LinearMap.ker A = ⊥) :
    Module.finrank 𝕜 (A.pointSpectralSubspace (Set.Iio 0)) +
        Module.finrank 𝕜 (A.pointSpectralSubspace (Set.Ioi 0)) =
      Module.finrank 𝕜 E :=
  Submodule.finrank_add_eq_of_isCompl (hA.isCompl_pointSpectralSubspace_Iio_zero_Ioi_zero hker)

/-- For an injective symmetric operator on a finite-dimensional space, the orthogonal complement of
the negative spectral subspace is the positive spectral subspace. -/
theorem orthogonal_pointSpectralSubspace_Iio_zero (hA : A.IsSymmetric)
    (hA' : LinearMap.ker A = ⊥) :
    (A.pointSpectralSubspace (Set.Iio 0))ᗮ = A.pointSpectralSubspace (Set.Ioi 0) := by
  rw [hA.orthogonal_pointSpectralSubspace, Set.compl_Iio, ← Set.insert_Ioi,
    Module.End.pointSpectralSubspace_insert_zero hA']

/-- For an injective symmetric operator on a finite-dimensional space, the orthogonal complement of
the positive spectral subspace is the negative spectral subspace. -/
theorem orthogonal_pointSpectralSubspace_Ioi_zero (hA : A.IsSymmetric)
    (hA' : LinearMap.ker A = ⊥) :
    (A.pointSpectralSubspace (Set.Ioi 0))ᗮ = A.pointSpectralSubspace (Set.Iio 0) := by
  rw [hA.orthogonal_pointSpectralSubspace, Set.compl_Ioi, ← Set.insert_Iio,
    Module.End.pointSpectralSubspace_insert_zero hA']

/-- For a symmetric operator on a finite-dimensional space, the point-spectral subspace selected by
`Ω` is spanned by the vectors of an ordered eigenbasis whose eigenvalues lie in `Ω`. -/
theorem pointSpectralSubspace_eq_eigenvectorSpan (hA : A.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (Ω : Set ℝ) :
    A.pointSpectralSubspace Ω = hA.eigenvectorSpan hn {i | hA.eigenvalues hn i ∈ Ω} := by
  have hle (Ω : Set ℝ) :
      hA.eigenvectorSpan hn {i | hA.eigenvalues hn i ∈ Ω} ≤ A.pointSpectralSubspace Ω := by
    intro x hx
    rw [mem_eigenvectorSpan_iff] at hx
    rw [← (hA.eigenvectorBasis hn).toBasis.sum_repr x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ ((hA.eigenvectorBasis hn).toBasis.repr x).support
    · rw [OrthonormalBasis.coe_toBasis]
      exact Submodule.smul_mem _ _ (Module.End.eigenspace_le_pointSpectralSubspace (hx hi)
        (mem_eigenspace_iff.mpr (hA.apply_eigenvectorBasis hn i)))
    · rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
      exact Submodule.zero_mem _
  set S := hA.eigenvectorSpan hn {i | hA.eigenvalues hn i ∈ Ω}
  set Sc := hA.eigenvectorSpan hn {i | hA.eigenvalues hn i ∈ Ω}ᶜ
  have htop : S ⊔ Sc = ⊤ := by
    rw [← hA.eigenvectorSpan_union, Set.union_compl_self, hA.eigenvectorSpan_univ]
  have hbot : Sc ⊓ A.pointSpectralSubspace Ω = ⊥ :=
    ((Module.End.disjoint_pointSpectralSubspace disjoint_compl_left).mono_left (hle Ωᶜ)).eq_bot
  calc A.pointSpectralSubspace Ω = (S ⊔ Sc) ⊓ A.pointSpectralSubspace Ω := by
        rw [htop, top_inf_eq]
    _ = S := by rw [sup_inf_assoc_of_le _ (hle Ω), hbot, sup_bot_eq]

/-- For a symmetric operator on a finite-dimensional space, the dimension of the point-spectral
subspace selected by `Ω` is the number of eigenvalues in `Ω`, counted with multiplicity. -/
theorem finrank_pointSpectralSubspace (hA : A.IsSymmetric) {n : ℕ} (hn : Module.finrank 𝕜 E = n)
    (Ω : Set ℝ) :
    Module.finrank 𝕜 (A.pointSpectralSubspace Ω) = {i | hA.eigenvalues hn i ∈ Ω}.ncard := by
  rw [hA.pointSpectralSubspace_eq_eigenvectorSpan hn, finrank_eigenvectorSpan]

/-- **The point-spectral projector.** For a symmetric operator `A` on a finite-dimensional space,
the orthogonal projection onto the point-spectral subspace selected by `Ω` is the functional
calculus `𝟙_Ω(A)` of the indicator function of `Ω`. -/
theorem coe_starProjection_pointSpectralSubspace (hA : A.IsSymmetric) (Ω : Set ℝ) :
    ((A.pointSpectralSubspace Ω).starProjection : E →ₗ[𝕜] E) = hA.cfc (Ω.indicator 1) := by
  refine (hA.eq_cfc_iff _).mpr fun μ x hx ↦ ?_
  have hxμ : x ∈ A.eigenspace (μ : 𝕜) := mem_eigenspace_iff.mpr hx
  by_cases hμ : μ ∈ Ω
  · rw [Set.indicator_of_mem hμ, Pi.one_apply, RCLike.ofReal_one, one_smul,
      ContinuousLinearMap.coe_coe, Submodule.starProjection_eq_self_iff]
    exact Module.End.eigenspace_le_pointSpectralSubspace hμ hxμ
  · rw [Set.indicator_of_notMem hμ, RCLike.ofReal_zero, zero_smul, ContinuousLinearMap.coe_coe,
      Submodule.starProjection_apply_eq_zero_iff, hA.orthogonal_pointSpectralSubspace]
    exact Module.End.eigenspace_le_pointSpectralSubspace hμ hxμ

/-- **The quadratic form of a symmetric operator is negative definite on a point-spectral
subspace selected by negative reals**, in particular on its negative spectral subspace. -/
theorem re_inner_apply_self_lt_zero_of_mem_pointSpectralSubspace (hA : A.IsSymmetric)
    {Ω : Set ℝ} (hΩ : Ω ⊆ Set.Iio 0) {v : E} (hv : v ∈ A.pointSpectralSubspace Ω)
    (hv0 : v ≠ 0) :
    RCLike.re ⟪A v, v⟫_𝕜 < 0 := by
  set b := hA.eigenvectorBasis (rfl : Module.finrank 𝕜 E = Module.finrank 𝕜 E)
  rw [hA.pointSpectralSubspace_eq_eigenvectorSpan rfl, mem_eigenvectorSpan_iff] at hv
  -- Off the selected eigenvalues, the coordinates of `v` vanish.
  have hcoord (i) (hi : hA.eigenvalues rfl i ∉ Ω) : b.repr v i = 0 := by
    have : i ∉ (b.toBasis.repr v).support := fun hmem ↦ hi (hv hmem)
    simpa [Finsupp.notMem_support_iff, OrthonormalBasis.coe_toBasis_repr_apply] using this
  have hterm (i) : hA.eigenvalues rfl i * ‖b.repr v i‖ ^ 2 ≤ 0 := by
    by_cases hi : hA.eigenvalues rfl i ∈ Ω
    · exact mul_nonpos_of_nonpos_of_nonneg (hΩ hi).le (sq_nonneg _)
    · simp [hcoord i hi]
  -- Some coordinate of `v` is nonzero, and its eigenvalue is selected, hence negative.
  obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
    by_contra! h
    exact hv0 (b.repr.injective (by ext i; simp [h i]))
  have hiΩ : hA.eigenvalues rfl i ∈ Ω := by
    by_contra hiΩ
    exact hi (hcoord i hiΩ)
  rw [hA.re_inner_apply_self_eq_sum_eigenvalues_mul_sq rfl]
  exact Finset.sum_neg' (fun j _ ↦ hterm j) ⟨i, Finset.mem_univ _,
    mul_neg_of_neg_of_pos (hΩ hiΩ) (by positivity)⟩

/-- **The quadratic form of a symmetric operator is positive definite on a point-spectral
subspace selected by positive reals**, in particular on its positive spectral subspace. -/
theorem re_inner_apply_self_pos_of_mem_pointSpectralSubspace (hA : A.IsSymmetric)
    {Ω : Set ℝ} (hΩ : Ω ⊆ Set.Ioi 0) {v : E} (hv : v ∈ A.pointSpectralSubspace Ω)
    (hv0 : v ≠ 0) :
    0 < RCLike.re ⟪A v, v⟫_𝕜 := by
  have hneg : v ∈ (-A).pointSpectralSubspace (-Ω) := by
    rwa [Module.End.pointSpectralSubspace_neg, neg_neg]
  have hA' : (-A).IsSymmetric := fun x y ↦ by simp [hA x y]
  have := hA'.re_inner_apply_self_lt_zero_of_mem_pointSpectralSubspace
    (fun x hx ↦ by simpa using hΩ (Set.mem_neg.mp hx)) hneg hv0
  simpa only [LinearMap.neg_apply, inner_neg_left, map_neg, neg_lt_zero] using this

/-- **Characterization of the negative spectral projection of an injective symmetric
operator.** An idempotent `p` commuting with `A`, such that the quadratic form of `A` is negative
definite on the range of `p` and positive definite on its kernel, is the orthogonal projection onto
the negative spectral subspace of `A`. -/
theorem eq_starProjection_pointSpectralSubspace_Iio_zero (hA : A.IsSymmetric)
    (hA' : LinearMap.ker A = ⊥) {p : Module.End 𝕜 E} (hp : IsIdempotentElem p)
    (hcomm : Commute A p) (hneg : ∀ x, p x ≠ 0 → RCLike.re ⟪A (p x), p x⟫_𝕜 < 0)
    (hpos : ∀ x, p x = 0 → x ≠ 0 → 0 < RCLike.re ⟪A x, x⟫_𝕜) :
    p = ((A.pointSpectralSubspace (Set.Iio 0)).starProjection : Module.End 𝕜 E) := by
  set W := A.pointSpectralSubspace (Set.Iio 0)
  have hpp (y : E) : p (p y) = p y := congr($(hp.eq) y)
  -- `p` is the identity on `W`: it preserves `W`, and the form is negative definite on `W` and
  -- positive definite on the kernel of `p`.
  have hW (w : E) (hw : w ∈ W) : p w = w := by
    have hpw : p w ∈ W := Module.End.map_pointSpectralSubspace_le_of_commute hcomm ⟨w, hw, rfl⟩
    by_contra hne
    have hd : w - p w ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    exact lt_asymm (hA.re_inner_apply_self_lt_zero_of_mem_pointSpectralSubspace subset_rfl
      (W.sub_mem hw hpw) hd) (hpos _ (by rw [map_sub, hpp, sub_self]) hd)
  -- `p` vanishes on `Wᗮ`, the positive spectral subspace, which it preserves.
  have hWperp (w : E) (hw : w ∈ Wᗮ) : p w = 0 := by
    rw [hA.orthogonal_pointSpectralSubspace_Iio_zero hA'] at hw
    have hpw := Module.End.map_pointSpectralSubspace_le_of_commute hcomm ⟨w, hw, rfl⟩
    by_contra hne
    exact lt_asymm (hneg w hne)
      (hA.re_inner_apply_self_pos_of_mem_pointSpectralSubspace subset_rfl hpw hne)
  ext x
  conv_lhs => rw [← add_sub_cancel (W.starProjection x) x]
  rw [map_add, hW _ (W.starProjection_apply_mem _),
    hWperp _ (W.sub_starProjection_mem_orthogonal _), add_zero, ContinuousLinearMap.coe_coe]

end LinearMap.IsSymmetric

/-! ### Quadratic-form bounds -/

namespace Module.End

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A : Module.End 𝕜 E} {U : Submodule 𝕜 E} {a : ℝ}

/-- An upper quadratic-form bound `re ⟪A x, x⟫ ≤ a ‖x‖²` on `U` confines the restricted point
spectrum of `A` on `U` to `(-∞, a]`. -/
theorem pointSpectrumIn_Iic_of_re_inner_apply_self_le
    (h : ∀ x ∈ U, RCLike.re ⟪A x, x⟫_𝕜 ≤ a * ‖x‖ ^ 2) : A.PointSpectrumIn U (Set.Iic a) := by
  refine pointSpectrumIn_iff.mpr fun x hxU hx0 μ hx ↦ ?_
  have := h x hxU
  rw [inner_re_symm, inner_product_apply_eigenvector hx] at this
  norm_cast at this
  exact le_of_mul_le_mul_right this (by positivity)

/-- A lower quadratic-form bound `a ‖x‖² ≤ re ⟪A x, x⟫` on `U` confines the restricted point
spectrum of `A` on `U` to `[a, ∞)`. -/
theorem pointSpectrumIn_Ici_of_le_re_inner_apply_self
    (h : ∀ x ∈ U, a * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_𝕜) : A.PointSpectrumIn U (Set.Ici a) := by
  refine pointSpectrumIn_iff.mpr fun x hxU hx0 μ hx ↦ ?_
  have := h x hxU
  rw [inner_re_symm, inner_product_apply_eigenvector hx] at this
  norm_cast at this
  exact le_of_mul_le_mul_right this (by positivity)

end Module.End

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A : Module.End 𝕜 E} {U : Submodule 𝕜 E} [FiniteDimensional 𝕜 U] {a : ℝ}

/-- The eigenvalues of the restriction of a symmetric operator to a finite-dimensional invariant
subspace `U` lie in the restricted point spectrum on `U`. -/
private theorem eigenvalues_restrict_mem (hA : A.IsSymmetric) (hU : ∀ x ∈ U, A x ∈ U)
    (i : Fin (Module.finrank 𝕜 U)) :
    (hA.restrict_invariant hU).eigenvalues rfl i ∈ A.restrictedPointSpectrum U := by
  set hB := hA.restrict_invariant hU
  refine Module.End.mem_restrictedPointSpectrum (hB.eigenvectorBasis rfl i).property ?_ ?_
  · exact_mod_cast (hB.eigenvectorBasis rfl).orthonormal.ne_zero i
  · exact congrArg Subtype.val (hB.apply_eigenvectorBasis rfl i)

/-- **Upper form bound from point spectrum.** If `U` is a finite-dimensional subspace invariant
under a symmetric operator `A`, and the restricted point spectrum of `A` on `U` lies in `(-∞, a]`,
then `re ⟪A x, x⟫ ≤ a ‖x‖²` for every `x ∈ U`. -/
theorem re_inner_apply_self_le_of_pointSpectrumIn (hA : A.IsSymmetric) (hU : ∀ x ∈ U, A x ∈ U)
    (h : A.PointSpectrumIn U (Set.Iic a)) {x : E} (hx : x ∈ U) :
    RCLike.re ⟪A x, x⟫_𝕜 ≤ a * ‖x‖ ^ 2 := by
  set hB := hA.restrict_invariant hU
  have key := LinearMap.re_inner_le_of_eigenbasis _ (hB.eigenvectorBasis rfl)
    (hB.apply_eigenvectorBasis rfl) (s := Set.univ)
    (fun i _ ↦ h (hA.eigenvalues_restrict_mem hU i)) (x := ⟨x, hx⟩)
    ((OrthonormalBasis.mem_spanIndices_iff _).mpr fun i hi ↦ (hi (Set.mem_univ i)).elim)
  simpa [Submodule.coe_inner] using key

/-- **Lower form bound from point spectrum.** If `U` is a finite-dimensional subspace invariant
under a symmetric operator `A`, and the restricted point spectrum of `A` on `U` lies in `[a, ∞)`,
then `a ‖x‖² ≤ re ⟪A x, x⟫` for every `x ∈ U`. -/
theorem le_re_inner_apply_self_of_pointSpectrumIn (hA : A.IsSymmetric) (hU : ∀ x ∈ U, A x ∈ U)
    (h : A.PointSpectrumIn U (Set.Ici a)) {x : E} (hx : x ∈ U) :
    a * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_𝕜 := by
  set hB := hA.restrict_invariant hU
  have key := LinearMap.le_re_inner_of_eigenbasis _ (hB.eigenvectorBasis rfl)
    (hB.apply_eigenvectorBasis rfl) (s := Set.univ)
    (fun i _ ↦ h (hA.eigenvalues_restrict_mem hU i)) (x := ⟨x, hx⟩)
    ((OrthonormalBasis.mem_spanIndices_iff _).mpr fun i hi ↦ (hi (Set.mem_univ i)).elim)
  simpa [Submodule.coe_inner] using key

/-- On a finite-dimensional subspace `U` invariant under a symmetric operator `A`, the restricted
point spectrum lies in `(-∞, a]` exactly when `re ⟪A x, x⟫ ≤ a ‖x‖²` on `U`. -/
theorem pointSpectrumIn_Iic_iff (hA : A.IsSymmetric) (hU : ∀ x ∈ U, A x ∈ U) :
    A.PointSpectrumIn U (Set.Iic a) ↔ ∀ x ∈ U, RCLike.re ⟪A x, x⟫_𝕜 ≤ a * ‖x‖ ^ 2 :=
  ⟨fun h _ hx ↦ hA.re_inner_apply_self_le_of_pointSpectrumIn hU h hx,
    Module.End.pointSpectrumIn_Iic_of_re_inner_apply_self_le⟩

/-- On a finite-dimensional subspace `U` invariant under a symmetric operator `A`, the restricted
point spectrum lies in `[a, ∞)` exactly when `a ‖x‖² ≤ re ⟪A x, x⟫` on `U`. -/
theorem pointSpectrumIn_Ici_iff (hA : A.IsSymmetric) (hU : ∀ x ∈ U, A x ∈ U) :
    A.PointSpectrumIn U (Set.Ici a) ↔ ∀ x ∈ U, a * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_𝕜 :=
  ⟨fun h _ hx ↦ hA.le_re_inner_apply_self_of_pointSpectrumIn hU h hx,
    Module.End.pointSpectrumIn_Ici_of_le_re_inner_apply_self⟩

/-- **The quadratic form of a symmetric operator is positive semidefinite on a point-spectral
subspace selected by nonnegative reals**, in particular on its nonnegative spectral subspace. -/
theorem re_inner_apply_self_nonneg_of_mem_pointSpectralSubspace [FiniteDimensional 𝕜 E]
    (hA : A.IsSymmetric) {Ω : Set ℝ} (hΩ : Ω ⊆ Set.Ici 0) {v : E}
    (hv : v ∈ A.pointSpectralSubspace Ω) :
    0 ≤ RCLike.re ⟪A v, v⟫_𝕜 := by
  simpa using hA.le_re_inner_apply_self_of_pointSpectrumIn (a := 0)
    (fun x hx ↦ Module.End.map_pointSpectralSubspace_le ⟨x, hx, rfl⟩)
    ((A.pointSpectrumIn_pointSpectralSubspace Ω).mono le_rfl hΩ) hv

/-- **An invariant subspace with point spectrum in `Ω` lies in the point-spectral subspace of
`Ω`.** A finite-dimensional subspace `U` invariant under a symmetric operator `A`, on which every
eigenvalue of `A` lies in `Ω`, is contained in `A.pointSpectralSubspace Ω`: it is spanned by the
eigenvectors of the restriction of `A` to `U`. -/
theorem le_pointSpectralSubspace_of_pointSpectrumIn (hA : A.IsSymmetric) (hU : ∀ x ∈ U, A x ∈ U)
    {Ω : Set ℝ} (h : A.PointSpectrumIn U Ω) : U ≤ A.pointSpectralSubspace Ω := by
  set hB := hA.restrict_invariant hU
  set b := hB.eigenvectorBasis rfl
  have hspan : U = Submodule.span 𝕜 (Set.range (U.subtype ∘ b)) := by
    rw [Set.range_comp, Submodule.span_image, ← b.coe_toBasis, b.toBasis.span_eq,
      Submodule.map_subtype_top]
  rw [hspan, Submodule.span_le, Set.range_subset_iff]
  exact fun i ↦ Module.End.eigenspace_le_pointSpectralSubspace
    (h (hA.eigenvalues_restrict_mem hU i))
    (Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val (hB.apply_eigenvectorBasis rfl i)))

end LinearMap.IsSymmetric

/-! ### Point-spectral subspaces recognised from an invariant subspace -/

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A : Module.End 𝕜 E}

/-- **Characterization of a point-spectral subspace.** For a symmetric operator `A`, a
finite-dimensional invariant subspace `U` such that every eigenvalue of `A` carried by `U` lies
in `Ω`, and every eigenvalue carried by `Uᗮ` lies outside `Ω`, is the point-spectral subspace
selected by `Ω`. The ambient space need not be finite-dimensional: an eigenvector `x` for an
eigenvalue in `Ω` splits into its orthogonal projection onto `U` and a residual in `Uᗮ`, both
eigenvectors for the same eigenvalue, and the residual must vanish. -/
theorem pointSpectralSubspace_eq_of_pointSpectrumIn (hA : A.IsSymmetric) {U : Submodule 𝕜 E}
    [FiniteDimensional 𝕜 U] (hU : ∀ x ∈ U, A x ∈ U) {Ω : Set ℝ} (h : A.PointSpectrumIn U Ω)
    (h' : A.PointSpectrumIn Uᗮ Ωᶜ) : A.pointSpectralSubspace Ω = U := by
  refine le_antisymm ?_ (hA.le_pointSpectralSubspace_of_pointSpectrumIn hU h)
  refine Module.End.pointSpectralSubspace_le_iff.mpr fun μ hμ x hx ↦ ?_
  rw [Module.End.mem_eigenspace_iff] at hx
  set p := U.starProjection x
  have hpU : p ∈ U := U.starProjection_apply_mem x
  have hq : x - p ∈ Uᗮ := U.sub_starProjection_mem_orthogonal x
  -- `A (x - p) - μ (x - p) = μ p - A p` lies in both `U` and `Uᗮ`
  have hqμ : A (x - p) - (μ : 𝕜) • (x - p) ∈ U ⊓ Uᗮ := by
    refine ⟨?_, sub_mem (hA.orthogonalComplement_mem_invtSubmodule hU hq) (Uᗮ.smul_mem _ hq)⟩
    have hdiff : A (x - p) - (μ : 𝕜) • (x - p) = (μ : 𝕜) • p - A p := by
      rw [map_sub, hx]
      module
    rw [hdiff]
    exact sub_mem (U.smul_mem _ hpU) (hU p hpU)
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hqμ
  by_contra hxU
  exact Module.End.pointSpectrumIn_iff.mp h' _ hq (fun h0 ↦ hxU (sub_eq_zero.mp h0 ▸ hpU)) μ
    hqμ hμ

/-- **The point-spectral subspace of a line of eigenvectors.** Let `θ` be an eigenvector of a
symmetric operator `A`, with eigenvalue `γ ∈ Ω`. If every eigenvalue of `A` carried by the
orthogonal complement of `θ` lies outside `Ω`, then the point-spectral subspace selected by `Ω` is
the line `𝕜 ∙ θ`; for `θ ≠ 0`, the eigenvalue `γ` is then the only eigenvalue of `A` in `Ω`, and
it is simple. -/
theorem pointSpectralSubspace_eq_span_singleton (hA : A.IsSymmetric) {θ : E} {γ : ℝ}
    (hθ : A θ = (γ : 𝕜) • θ) {Ω : Set ℝ} (hγ : γ ∈ Ω) (h : A.PointSpectrumIn (𝕜 ∙ θ)ᗮ Ωᶜ) :
    A.pointSpectralSubspace Ω = 𝕜 ∙ θ := by
  have hle : 𝕜 ∙ θ ≤ A.eigenspace (γ : 𝕜) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (Module.End.mem_eigenspace_iff.mpr hθ)
  refine hA.pointSpectralSubspace_eq_of_pointSpectrumIn (fun x hx ↦ ?_) ?_ h
  · rw [Module.End.mem_eigenspace_iff.mp (hle hx)]
    exact Submodule.smul_mem _ _ hx
  · have hγ' := A.pointSpectrumIn_pointSpectralSubspace {γ}
    rw [Module.End.pointSpectralSubspace_singleton] at hγ'
    exact hγ'.mono hle (Set.singleton_subset_iff.mpr hγ)

/-- **A spectral gap below an eigenvalue.** Let `θ` be an eigenvector of a symmetric operator `A`
with eigenvalue `γ`, and let the quadratic form of `A` be at most `a ‖u‖²` on the orthogonal
complement of `θ`. Then for every threshold `c` with `a < c ≤ γ`, the point-spectral subspace
selected by `[c, ∞)` is the line `𝕜 ∙ θ`. -/
theorem pointSpectralSubspace_Ici_eq_span_singleton (hA : A.IsSymmetric) {θ : E} {γ : ℝ}
    (hθ : A θ = (γ : 𝕜) • θ) {a c : ℝ}
    (hgap : ∀ u ∈ (𝕜 ∙ θ)ᗮ, RCLike.re ⟪A u, u⟫_𝕜 ≤ a * ‖u‖ ^ 2) (hac : a < c) (hcγ : c ≤ γ) :
    A.pointSpectralSubspace (Set.Ici c) = 𝕜 ∙ θ :=
  hA.pointSpectralSubspace_eq_span_singleton hθ hcγ
    ((Module.End.pointSpectrumIn_Iic_of_re_inner_apply_self_le hgap).mono le_rfl fun _ hμ ↦
      Set.compl_Ici (a := c) ▸ (Set.mem_Iic.mp hμ).trans_lt hac)

end LinearMap.IsSymmetric

/-! ### Norm bounds -/

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {T : Module.End 𝕜 E} {U : Submodule 𝕜 E} [FiniteDimensional 𝕜 U] {c r : ℝ}

/-- `‖T x - c x‖²` and `‖x‖²` in an ordered eigenbasis of a symmetric `T`. -/
private theorem sq_norm_apply_sub_smul_eq_sum [FiniteDimensional 𝕜 E] (hT : T.IsSymmetric) (c : ℝ)
    (x : E) :
    ‖T x - (c : 𝕜) • x‖ ^ 2 = ∑ i, (hT.eigenvalues rfl i - c) ^ 2 *
      ‖(hT.eigenvectorBasis rfl).repr x i‖ ^ 2 ∧
    ‖x‖ ^ 2 = ∑ i, ‖(hT.eigenvectorBasis rfl).repr x i‖ ^ 2 := by
  have hw (i) : (T - (c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E) (hT.eigenvectorBasis rfl i) =
      ((hT.eigenvalues rfl i - c : ℝ) : 𝕜) • hT.eigenvectorBasis rfl i := by
    simp [sub_smul]
  have h := LinearMap.sq_norm_apply_eq_sum_of_eigenbasis _ _ hw x
  simp only [RCLike.norm_ofReal, sq_abs] at h
  refine ⟨by simpa using h, ?_⟩
  rw [← (hT.eigenvectorBasis rfl).repr.norm_map, EuclideanSpace.norm_sq_eq]

/-- **Norm bound from point spectrum.** If `U` is a finite-dimensional subspace invariant under a
symmetric operator `T`, and every eigenvalue of `T` on `U` lies within `r` of `c`, then
`‖T x - c x‖ ≤ r ‖x‖` for every `x ∈ U`. -/
theorem norm_apply_sub_smul_le_of_pointSpectrumIn (hT : T.IsSymmetric) (hU : ∀ x ∈ U, T x ∈ U)
    (h : T.PointSpectrumIn U (Metric.closedBall c r)) {x : E} (hxU : x ∈ U) :
    ‖T x - (c : 𝕜) • x‖ ≤ r * ‖x‖ := by
  set hB := hT.restrict_invariant hU
  suffices ‖T.restrict hU ⟨x, hxU⟩ - (c : 𝕜) • ⟨x, hxU⟩‖ ≤ r * ‖(⟨x, hxU⟩ : U)‖ by
    simpa using this
  generalize (⟨x, hxU⟩ : U) = x
  have hev (i) : |hB.eigenvalues rfl i - c| ≤ r := by
    simpa [Real.dist_eq] using h (hT.eigenvalues_restrict_mem hU i)
  obtain ⟨hTx, hx⟩ := hB.sq_norm_apply_sub_smul_eq_sum c x
  -- Without eigenvalues the space is trivial; otherwise `r ≥ 0`.
  have hr : 0 ≤ r * ‖x‖ := by
    rcases isEmpty_or_nonempty (Fin (Module.finrank 𝕜 U)) with hι | hι
    · rw [Finset.univ_eq_empty, Finset.sum_empty, sq_eq_zero_iff, norm_eq_zero] at hx
      simp [hx]
    · obtain ⟨i⟩ := hι
      exact mul_nonneg ((abs_nonneg _).trans (hev i)) (norm_nonneg x)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero).mp ?_
  rw [hTx, mul_pow, hx, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hev i) 2

/-- **Lower norm bound from point spectrum.** If `U` is a finite-dimensional subspace invariant
under a symmetric operator `T`, and every eigenvalue of `T` on `U` is at distance at least `r`
from `c`, then `r ‖x‖ ≤ ‖T x - c x‖` for every `x ∈ U`. -/
theorem mul_norm_le_norm_apply_sub_smul_of_pointSpectrumIn (hT : T.IsSymmetric)
    (hU : ∀ x ∈ U, T x ∈ U) (h : T.PointSpectrumIn U (Metric.ball c r)ᶜ) {x : E} (hxU : x ∈ U) :
    r * ‖x‖ ≤ ‖T x - (c : 𝕜) • x‖ := by
  rcases le_or_gt r 0 with hr | hr
  · exact (mul_nonpos_of_nonpos_of_nonneg hr (norm_nonneg x)).trans (norm_nonneg _)
  set hB := hT.restrict_invariant hU
  suffices r * ‖(⟨x, hxU⟩ : U)‖ ≤ ‖T.restrict hU ⟨x, hxU⟩ - (c : 𝕜) • ⟨x, hxU⟩‖ by
    simpa using this
  generalize (⟨x, hxU⟩ : U) = x
  have hev (i) : r ≤ |hB.eigenvalues rfl i - c| := by
    simpa [Real.dist_eq] using h (hT.eigenvalues_restrict_mem hU i)
  obtain ⟨hTx, hx⟩ := hB.sq_norm_apply_sub_smul_eq_sum c x
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp ?_
  rw [hTx, mul_pow, hx, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ hr.le (hev i) 2

end LinearMap.IsSymmetric

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Every real eigenvalue of a bounded operator `T`, carried by any subspace, has absolute value
at most `‖T‖`. -/
theorem abs_le_norm_of_mem_restrictedPointSpectrum {T : E →L[𝕜] E} {U : Submodule 𝕜 E} {μ : ℝ}
    (hμ : μ ∈ restrictedPointSpectrum (T : E →ₗ[𝕜] E) U) : |μ| ≤ ‖T‖ := by
  obtain ⟨x, -, hx0, hx⟩ := mem_restrictedPointSpectrum_iff.mp hμ
  have h := T.le_opNorm x
  rw [← coe_coe, hx, norm_smul, RCLike.norm_ofReal] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hx0)

/-- A bounded operator `T` has no eigenvector for a real eigenvalue of absolute value larger than
`‖T‖`. -/
theorem eigenspace_eq_bot_of_norm_lt_abs {T : E →L[𝕜] E} {μ : ℝ} (hμ : ‖T‖ < |μ|) :
    eigenspace (T : E →ₗ[𝕜] E) (μ : 𝕜) = ⊥ := by
  by_contra h
  refine hμ.not_ge (abs_le_norm_of_mem_restrictedPointSpectrum (U := ⊤) ?_)
  rwa [mem_restrictedPointSpectrum_iff_inf_eigenspace_ne_bot, top_inf_eq]

/-- The point-spectral subspace of a bounded operator `T` selected by `Ω` only depends on the
reals of `Ω` in `[-‖T‖, ‖T‖]`, where all real eigenvalues of `T` lie. -/
@[simp]
theorem pointSpectralSubspace_inter_closedBall_norm (T : E →L[𝕜] E) (Ω : Set ℝ) :
    pointSpectralSubspace (T : E →ₗ[𝕜] E) (Ω ∩ Metric.closedBall 0 ‖T‖) =
      pointSpectralSubspace (T : E →ₗ[𝕜] E) Ω := by
  refine le_antisymm (pointSpectralSubspace_mono Set.inter_subset_left)
    (pointSpectralSubspace_le_iff.2 fun μ hμ ↦ ?_)
  by_cases h : |μ| ≤ ‖T‖
  · exact eigenspace_le_pointSpectralSubspace
      ⟨hμ, by rwa [mem_closedBall_zero_iff, Real.norm_eq_abs]⟩
  · rw [eigenspace_eq_bot_of_norm_lt_abs (not_le.1 h)]
    exact bot_le

/-- If `μ` is not an eigenvalue of `T`, then `T - μ • id` has trivial kernel. -/
theorem ker_sub_smul_id_eq_bot_of_not_hasEigenvalue {T : E →L[𝕜] E} {μ : 𝕜}
    (hT : ¬HasEigenvalue (T : E →ₗ[𝕜] E) μ) :
    LinearMap.ker ((T - μ • ContinuousLinearMap.id 𝕜 E : E →L[𝕜] E) : E →ₗ[𝕜] E) = ⊥ := by
  rw [hasEigenvalue_iff, not_not] at hT
  rw [← hT]
  ext x
  simp [sub_eq_zero]

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

open scoped ComplexConjugate in
/-- Shifting a symmetric operator by a real multiple `c` of the identity, given as a scalar fixed
by conjugation, keeps it symmetric. -/
theorem isSymmetric_sub_smul_id {T : E →L[𝕜] E} (hT : (T : E →ₗ[𝕜] E).IsSymmetric) {c : 𝕜}
    (hc : conj c = c) :
    ((T - c • ContinuousLinearMap.id 𝕜 E : E →L[𝕜] E) : E →ₗ[𝕜] E).IsSymmetric := by
  simpa using hT.sub (LinearMap.IsSymmetric.id.smul hc)

end ContinuousLinearMap

/-! ### Spectral separation -/

namespace Module.End

section Separation

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
  {A : Module.End 𝕜 E} {B : Module.End 𝕜 F} {U U' : Submodule 𝕜 E} {V V' : Submodule 𝕜 F}
  {a b δ δ' : ℝ}

/-- `A.PointSpectraSeparated U B V δ` says that the restricted point spectra of `A` on `U` and of
`B` on `V` are at distance at least `δ`: `δ ≤ |μ - ν|` for every eigenvalue `μ` of `A` carried by
`U` and every eigenvalue `ν` of `B` carried by `V`. No ordering of the two spectra is implied. -/
def PointSpectraSeparated (A : Module.End 𝕜 E) (U : Submodule 𝕜 E) (B : Module.End 𝕜 F)
    (V : Submodule 𝕜 F) (δ : ℝ) : Prop :=
  ∀ μ ∈ A.restrictedPointSpectrum U, ∀ ν ∈ B.restrictedPointSpectrum V, δ ≤ |μ - ν|

/-- Restatement of `Module.End.PointSpectraSeparated` in terms of the restricted point
spectra. -/
theorem pointSpectraSeparated_iff :
    A.PointSpectraSeparated U B V δ ↔
      ∀ μ ∈ A.restrictedPointSpectrum U, ∀ ν ∈ B.restrictedPointSpectrum V, δ ≤ |μ - ν| :=
  Iff.rfl

/-- Eigenvalues carried by separated subspaces are at distance at least `δ`. -/
theorem PointSpectraSeparated.le_abs_sub (h : A.PointSpectraSeparated U B V δ) {μ ν : ℝ}
    (hμ : μ ∈ A.restrictedPointSpectrum U) (hν : ν ∈ B.restrictedPointSpectrum V) :
    δ ≤ |μ - ν| :=
  h μ hμ ν hν

/-- Separation is symmetric in the two operators. -/
theorem PointSpectraSeparated.symm (h : A.PointSpectraSeparated U B V δ) :
    B.PointSpectraSeparated V A U δ :=
  fun ν hν μ hμ ↦ abs_sub_comm μ ν ▸ h μ hμ ν hν

/-- Separation is symmetric in the two operators. -/
theorem pointSpectraSeparated_comm :
    A.PointSpectraSeparated U B V δ ↔ B.PointSpectraSeparated V A U δ :=
  ⟨.symm, .symm⟩

/-- Separation passes to smaller subspaces and smaller distances. -/
theorem PointSpectraSeparated.mono (h : A.PointSpectraSeparated U B V δ) (hU : U' ≤ U)
    (hV : V' ≤ V) (hδ : δ' ≤ δ) : A.PointSpectraSeparated U' B V' δ' :=
  fun μ hμ ν hν ↦
    hδ.trans (h μ (restrictedPointSpectrum_mono hU hμ) ν (restrictedPointSpectrum_mono hV hν))

/-- Restricted point spectra lying in sets `Ω` and `Ω'` at distance at least `δ` from each other
are separated by `δ`. -/
theorem PointSpectraSeparated.of_pointSpectrumIn {Ω Ω' : Set ℝ} (hA : A.PointSpectrumIn U Ω)
    (hB : B.PointSpectrumIn V Ω') (hΩ : ∀ μ ∈ Ω, ∀ ν ∈ Ω', δ ≤ |μ - ν|) :
    A.PointSpectraSeparated U B V δ :=
  fun μ hμ ν hν ↦ hΩ μ (hA hμ) ν (hB hν)

/-- Restricted point spectra separated by a positive distance are disjoint. -/
theorem PointSpectraSeparated.disjoint (h : A.PointSpectraSeparated U B V δ) (hδ : 0 < δ) :
    Disjoint (A.restrictedPointSpectrum U) (B.restrictedPointSpectrum V) :=
  Set.disjoint_left.mpr fun μ hμ hν ↦ (h μ hμ μ hν).not_gt (by simpa using hδ)

/-- Point-spectral subspaces selected by sets `Ω` and `Ω'` at distance at least `δ` from each other
carry point spectra separated by `δ`. -/
theorem pointSpectraSeparated_pointSpectralSubspace (A : Module.End 𝕜 E) (B : Module.End 𝕜 F)
    {Ω Ω' : Set ℝ} (hΩ : ∀ μ ∈ Ω, ∀ ν ∈ Ω', δ ≤ |μ - ν|) :
    A.PointSpectraSeparated (A.pointSpectralSubspace Ω) B (B.pointSpectralSubspace Ω') δ :=
  .of_pointSpectrumIn (A.pointSpectrumIn_pointSpectralSubspace Ω)
    (B.pointSpectrumIn_pointSpectralSubspace Ω') hΩ

/-- `A.PointOrderedGap U B V δ` says that the restricted point spectrum of `A` on `U` lies below
that of `B` on `V` with margin `δ`: `μ + δ ≤ ν` for every eigenvalue `μ` of `A` carried by `U` and
every eigenvalue `ν` of `B` carried by `V`. -/
def PointOrderedGap (A : Module.End 𝕜 E) (U : Submodule 𝕜 E) (B : Module.End 𝕜 F)
    (V : Submodule 𝕜 F) (δ : ℝ) : Prop :=
  ∀ μ ∈ A.restrictedPointSpectrum U, ∀ ν ∈ B.restrictedPointSpectrum V, μ + δ ≤ ν

/-- Restatement of `Module.End.PointOrderedGap` in terms of the restricted point spectra. -/
theorem pointOrderedGap_iff :
    A.PointOrderedGap U B V δ ↔
      ∀ μ ∈ A.restrictedPointSpectrum U, ∀ ν ∈ B.restrictedPointSpectrum V, μ + δ ≤ ν :=
  Iff.rfl

/-- An eigenvalue of `A` carried by `U` lies at least `δ` below every eigenvalue of `B`
carried by `V`. -/
theorem PointOrderedGap.add_le (h : A.PointOrderedGap U B V δ) {μ ν : ℝ}
    (hμ : μ ∈ A.restrictedPointSpectrum U) (hν : ν ∈ B.restrictedPointSpectrum V) : μ + δ ≤ ν :=
  h μ hμ ν hν

/-- An ordered gap passes to smaller subspaces and smaller margins. -/
theorem PointOrderedGap.mono (h : A.PointOrderedGap U B V δ) (hU : U' ≤ U) (hV : V' ≤ V)
    (hδ : δ' ≤ δ) : A.PointOrderedGap U' B V' δ' := fun μ hμ ν hν ↦ by
  have := h μ (restrictedPointSpectrum_mono hU hμ) ν (restrictedPointSpectrum_mono hV hν)
  linarith

/-- **An ordered gap is a separation.** If the restricted point spectrum of `A` on `U` lies below
that of `B` on `V` with margin `δ`, the two are separated by `δ`. -/
theorem PointOrderedGap.pointSpectraSeparated (h : A.PointOrderedGap U B V δ) :
    A.PointSpectraSeparated U B V δ := fun μ hμ ν hν ↦
  (le_sub_iff_add_le'.mpr (h μ hμ ν hν)).trans ((le_abs_self _).trans_eq (abs_sub_comm ν μ))

/-- **Opposite-side containment gives an ordered gap.** If the restricted point spectrum of `A`
on `U` lies in `(-∞, a]` and that of `B` on `V` lies in `[a + δ, ∞)`, then they are ordered with
margin `δ`. -/
theorem PointOrderedGap.of_pointSpectrumIn (hA : A.PointSpectrumIn U (Set.Iic a))
    (hB : B.PointSpectrumIn V (Set.Ici (a + δ))) : A.PointOrderedGap U B V δ :=
  fun μ hμ ν hν ↦ by
    have h₁ : μ ≤ a := hA hμ
    have h₂ : a + δ ≤ ν := hB hν
    linarith

/-- The point-spectral subspaces of `A` selected by `(-∞, a]` and by `[a + δ, ∞)` carry point
spectra ordered with margin `δ`. -/
theorem pointOrderedGap_pointSpectralSubspace (A : Module.End 𝕜 E) (a δ : ℝ) :
    A.PointOrderedGap (A.pointSpectralSubspace (Set.Iic a)) A
      (A.pointSpectralSubspace (Set.Ici (a + δ))) δ :=
  .of_pointSpectrumIn (A.pointSpectrumIn_pointSpectralSubspace _)
    (A.pointSpectrumIn_pointSpectralSubspace _)

/-- `A.PointIntervalExteriorGap U B V a b δ` says that the restricted point spectrum of `A` on
`U` lies in the interval `[a, b]`, while that of `B` on `V` lies outside its enlargement
`(a - δ, b + δ)`. -/
structure PointIntervalExteriorGap (A : Module.End 𝕜 E) (U : Submodule 𝕜 E)
    (B : Module.End 𝕜 F) (V : Submodule 𝕜 F) (a b δ : ℝ) : Prop where
  /-- The restricted point spectrum of `A` on `U` lies in `[a, b]`. -/
  pointSpectrumIn_Icc : A.PointSpectrumIn U (Set.Icc a b)
  /-- The restricted point spectrum of `B` on `V` avoids `(a - δ, b + δ)`. -/
  pointSpectrumIn_compl_Ioo : B.PointSpectrumIn V (Set.Ioo (a - δ) (b + δ))ᶜ

/-- An interval/exterior gap passes to smaller subspaces and smaller margins. -/
theorem PointIntervalExteriorGap.mono (h : A.PointIntervalExteriorGap U B V a b δ) (hU : U' ≤ U)
    (hV : V' ≤ V) (hδ : δ' ≤ δ) : A.PointIntervalExteriorGap U' B V' a b δ' where
  pointSpectrumIn_Icc := h.pointSpectrumIn_Icc.mono hU subset_rfl
  pointSpectrumIn_compl_Ioo := h.pointSpectrumIn_compl_Ioo.mono hV
    (Set.compl_subset_compl.mpr (Set.Ioo_subset_Ioo (by linarith) (by linarith)))

/-- **An interval/exterior gap is a separation.** If the restricted point spectrum of `A` on `U`
lies in `[a, b]` and that of `B` on `V` lies outside `(a - δ, b + δ)`, the two are separated
by `δ`. -/
theorem PointIntervalExteriorGap.pointSpectraSeparated
    (h : A.PointIntervalExteriorGap U B V a b δ) : A.PointSpectraSeparated U B V δ := by
  refine .of_pointSpectrumIn h.pointSpectrumIn_Icc h.pointSpectrumIn_compl_Ioo ?_
  rintro μ ⟨hμa, hμb⟩ ν hν
  rw [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hν
  rcases hν with hν | hν
  · exact le_abs.mpr (Or.inl (by linarith))
  · exact le_abs.mpr (Or.inr (by linarith))

/-- The point-spectral subspaces of `A` selected by `[a, b]` and by the complement of
`(a - δ, b + δ)` satisfy the interval/exterior gap. -/
theorem pointIntervalExteriorGap_pointSpectralSubspace (A : Module.End 𝕜 E) (a b δ : ℝ) :
    A.PointIntervalExteriorGap (A.pointSpectralSubspace (Set.Icc a b)) A
      (A.pointSpectralSubspace (Set.Ioo (a - δ) (b + δ))ᶜ) a b δ :=
  ⟨A.pointSpectrumIn_pointSpectralSubspace _, A.pointSpectrumIn_pointSpectralSubspace _⟩

/-- In finite dimension, the restricted point spectrum is finite. -/
theorem finite_restrictedPointSpectrum [FiniteDimensional 𝕜 E] (A : Module.End 𝕜 E)
    (U : Submodule 𝕜 E) : (A.restrictedPointSpectrum U).Finite :=
  (A.finite_hasEigenvalue.preimage RCLike.ofReal_injective.injOn).subset
    ((restrictedPointSpectrum_mono le_top).trans restrictedPointSpectrum_top.subset)

/-- In finite dimension, two restricted point spectra are separated by some positive distance
exactly when they are disjoint. -/
theorem exists_pos_pointSpectraSeparated_iff_disjoint [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] :
    (∃ δ > 0, A.PointSpectraSeparated U B V δ) ↔
      Disjoint (A.restrictedPointSpectrum U) (B.restrictedPointSpectrum V) := by
  refine ⟨fun ⟨δ, hδ, h⟩ ↦ h.disjoint hδ, fun hd ↦ ?_⟩
  -- The set of differences `μ - ν` is finite, hence closed, and avoids `0`.
  set D := Set.image2 (· - ·) (A.restrictedPointSpectrum U) (B.restrictedPointSpectrum V)
  have hD : D.Finite :=
    (A.finite_restrictedPointSpectrum U).image2 _ (B.finite_restrictedPointSpectrum V)
  have h0 : (0 : ℝ) ∈ Dᶜ := by
    rintro ⟨μ, hμ, ν, hν, hμν⟩
    exact Set.disjoint_left.mp hd hμ (sub_eq_zero.mp hμν ▸ hν)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD.isClosed.isOpen_compl 0 h0
  refine ⟨ε, hε, fun μ hμ ν hν ↦ not_lt.mp fun hlt ↦ hball ?_ (Set.mem_image2_of_mem hμ hν)⟩
  simpa [Real.dist_eq] using hlt

end Separation

section Separation

-- Adapted from the Kitware DKPS formalization,
-- `ForTauCeti/Analysis/InnerProductSpace/Spectral/Gap.lean`.
-- Original port authors: Jon Crall and OpenAI GPT 5.6 High.

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A : Module.End 𝕜 E} {U : Submodule 𝕜 E} {δ δ' : ℝ}

/-- An invariant subspace whose restricted point spectrum is separated by at least `δ`
from the restricted point spectrum of its orthogonal complement. -/
structure PointInternalGap (A : Module.End 𝕜 E) (U : Submodule 𝕜 E) (δ : ℝ) : Prop where
  /-- The selected subspace is preserved by the operator. -/
  invariant : ∀ x ∈ U, A x ∈ U
  /-- The restricted point spectra on the subspace and its complement are separated. -/
  pointSpectraSeparated : A.PointSpectraSeparated U A Uᗮ δ

/-- Weakening the separation bound preserves an internal point-spectrum gap. -/
theorem PointInternalGap.mono_gap (h : A.PointInternalGap U δ) (hδ : δ' ≤ δ) :
    A.PointInternalGap U δ' :=
  ⟨h.invariant, h.pointSpectraSeparated.mono le_rfl le_rfl hδ⟩

/-- An invariant subspace with an ordered gap from its complement has an internal gap. -/
theorem PointInternalGap.of_pointOrderedGap (hU : ∀ x ∈ U, A x ∈ U)
    (h : A.PointOrderedGap U A Uᗮ δ) : A.PointInternalGap U δ :=
  ⟨hU, h.pointSpectraSeparated⟩

/-- Spectral containment in separated sets gives an internal point-spectrum gap. -/
theorem PointInternalGap.of_pointSpectrumIn {s t : Set ℝ}
    (hU : ∀ x ∈ U, A x ∈ U) (hs : A.PointSpectrumIn U s)
    (ht : A.PointSpectrumIn Uᗮ t)
    (hsep : ∀ a ∈ s, ∀ b ∈ t, δ ≤ |a - b|) : A.PointInternalGap U δ :=
  ⟨hU, PointSpectraSeparated.of_pointSpectrumIn hs ht hsep⟩

/-- The orthogonal complement of the point-spectral subspace selected by `Ω` carries
no eigenvalues belonging to `Ω`. No symmetry or finite-dimensionality assumption is needed. -/
theorem pointSpectrumIn_orthogonal_pointSpectralSubspace (A : Module.End 𝕜 E) (Ω : Set ℝ) :
    A.PointSpectrumIn (A.pointSpectralSubspace Ω)ᗮ Ωᶜ := by
  refine pointSpectrumIn_iff.mpr fun x hxOrth hx0 μ hxEig ↦ ?_
  by_contra hμ
  have hμΩ : μ ∈ Ω := by simpa only [Set.mem_compl_iff, not_not] using hμ
  have hxP : x ∈ A.pointSpectralSubspace Ω :=
    A.eigenspace_le_pointSpectralSubspace hμΩ (mem_eigenspace_iff.mpr hxEig)
  have hxbot : x ∈ A.pointSpectralSubspace Ω ⊓ (A.pointSpectralSubspace Ω)ᗮ :=
    ⟨hxP, hxOrth⟩
  have hxzero : x = 0 := by
    simpa only [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] using hxbot
  exact hx0 hxzero

/-- A spectral subspace of any endomorphism has an internal point-spectrum gap if the
*actual eigenvalues* selected by `Ω` are separated from those in `Ωᶜ` by at least `δ`.
The separation hypothesis only quantifies over eigenvalues of `A`, not all real numbers. -/
theorem pointInternalGap_pointSpectralSubspace (A : Module.End 𝕜 E) (Ω : Set ℝ)
    (hΩ : ∀ μ ∈ Ω ∩ A.restrictedPointSpectrum ⊤,
      ∀ ν ∈ Ωᶜ ∩ A.restrictedPointSpectrum ⊤, δ ≤ |μ - ν|) :
    A.PointInternalGap (A.pointSpectralSubspace Ω) δ := by
  refine PointInternalGap.of_pointSpectrumIn ?_ ?_ ?_ hΩ
  · intro x hx
    exact A.map_pointSpectralSubspace_le (Submodule.mem_map_of_mem hx)
  · intro μ hμ
    exact ⟨A.pointSpectrumIn_pointSpectralSubspace Ω hμ,
      A.restrictedPointSpectrum_mono le_top hμ⟩
  · intro ν hν
    exact ⟨A.pointSpectrumIn_orthogonal_pointSpectralSubspace Ω hν,
      A.restrictedPointSpectrum_mono le_top hν⟩

end Separation

section FormBound

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {A : Module.End 𝕜 E} {B : Module.End 𝕜 F}
  {U : Submodule 𝕜 E} {V : Submodule 𝕜 F} {a δ : ℝ}

/-- **Form bounds give an ordered gap.** If `re ⟪A x, x⟫ ≤ a ‖x‖²` on `U` and
`(a + δ) ‖y‖² ≤ re ⟪B y, y⟫` on `V`, then the restricted point spectra of `A` on `U` and of `B` on
`V` are ordered with margin `δ`. -/
theorem PointOrderedGap.of_re_inner_apply_self
    (hA : ∀ x ∈ U, RCLike.re ⟪A x, x⟫_𝕜 ≤ a * ‖x‖ ^ 2)
    (hB : ∀ y ∈ V, (a + δ) * ‖y‖ ^ 2 ≤ RCLike.re ⟪B y, y⟫_𝕜) : A.PointOrderedGap U B V δ :=
  .of_pointSpectrumIn (pointSpectrumIn_Iic_of_re_inner_apply_self_le hA)
    (pointSpectrumIn_Ici_of_le_re_inner_apply_self hB)

/-- **Form bounds give an interval/exterior gap.** If `re ⟪T x, x⟫ ≤ a ‖x‖²` on `U` and
`b ‖y‖² ≤ re ⟪B y, y⟫` on `V`, then the restricted point spectrum of `T` on `U` lies in
`[-‖T‖, a]` and that of `B` on `V` avoids `(-‖T‖ - (b - a), b)`. -/
theorem PointIntervalExteriorGap.of_re_inner_apply_self {T : E →L[𝕜] E} {b : ℝ}
    (hT : ∀ x ∈ U, RCLike.re ⟪T x, x⟫_𝕜 ≤ a * ‖x‖ ^ 2)
    (hB : ∀ y ∈ V, b * ‖y‖ ^ 2 ≤ RCLike.re ⟪B y, y⟫_𝕜) :
    PointIntervalExteriorGap (T : E →ₗ[𝕜] E) U B V (-‖T‖) a (b - a) := by
  refine ⟨pointSpectrumIn_iff.mpr fun x hx hx0 μ hμ ↦ ⟨?_, ?_⟩, ?_⟩
  · -- An eigenvalue is bounded in absolute value by the operator norm.
    have h := T.le_opNorm x
    rw [← ContinuousLinearMap.coe_coe, hμ, norm_smul, RCLike.norm_ofReal] at h
    linarith [neg_abs_le μ, le_of_mul_le_mul_right h (norm_pos_iff.mpr hx0)]
  · exact pointSpectrumIn_iff.mp (pointSpectrumIn_Iic_of_re_inner_apply_self_le hT) x hx hx0 μ hμ
  · refine (pointSpectrumIn_Ici_of_le_re_inner_apply_self hB).mono le_rfl fun ν hν ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and, not_lt]
    intro
    linarith [Set.mem_Ici.mp hν]

end FormBound

end Module.End

namespace LinearMap.IsSymmetric

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
  {A : E →ₗ[𝕜] E} {B : F →ₗ[𝕜] F} {n m : ℕ}

/-- If the real point spectra of symmetric `A` and `B` are disjoint, then no eigenvalue of an
ordered eigenbasis of `A` equals one of an ordered eigenbasis of `B`. -/
theorem eigenvalues_ne_eigenvalues_of_disjoint (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (hm : Module.finrank 𝕜 F = m)
    (h : Disjoint (restrictedPointSpectrum A ⊤) (restrictedPointSpectrum B ⊤)) (i : Fin n)
    (j : Fin m) : hA.eigenvalues hn i ≠ hB.eigenvalues hm j := by
  rw [restrictedPointSpectrum_top, restrictedPointSpectrum_top] at h
  exact fun hij ↦ Set.disjoint_left.mp h (hA.hasEigenvalue_eigenvalues hn i)
    (hij ▸ hB.hasEigenvalue_eigenvalues hm j)


/-- The trial-space spectral bound on the Ritz compression `X† A X`, in quadratic-form shape. -/
theorem re_inner_ritz_le_of_pointSpectrumIn (hA : A.IsSymmetric) (X : F →ₗ[𝕜] E) {α : ℝ}
    (h : Module.End.PointSpectrumIn
      (X.adjoint ∘ₗ A ∘ₗ X) ⊤ (Set.Iic α)) (y : F) :
    RCLike.re ⟪(X.adjoint ∘ₗ A ∘ₗ X) y, y⟫_𝕜 ≤ α * ‖y‖ ^ 2 :=
  (hA.adjoint_conj X).re_inner_apply_self_le_of_pointSpectrumIn
    (fun _ _ => Submodule.mem_top) h Submodule.mem_top

/-- The separated spectral bound on the orthogonal complement of an invariant subspace, in
quadratic-form shape. -/
theorem le_re_inner_of_pointSpectrumIn_orthogonal (hA : A.IsSymmetric)
    {U : Submodule 𝕜 E} (hU : U ∈ Module.End.invtSubmodule A) {β : ℝ}
    (h : Module.End.PointSpectrumIn A Uᗮ (Set.Ici β)) {y : E} (hy : y ∈ Uᗮ) :
    β * ‖y‖ ^ 2 ≤ RCLike.re ⟪A y, y⟫_𝕜 :=
  hA.le_re_inner_apply_self_of_pointSpectrumIn
    (hA.orthogonalComplement_mem_invtSubmodule hU) h hy

end LinearMap.IsSymmetric
