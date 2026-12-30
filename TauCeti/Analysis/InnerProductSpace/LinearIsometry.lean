/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Span
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.Normed.Operator.LinearIsometry
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates

/-!
# Linear isometries, orthogonal complements, and product decompositions

A linear isometry `f : E →ₗᵢ[𝕜] F` out of a complete inner product space identifies `F` with the
product of `E` and the orthogonal complement of the range of `f`, by `(u, w) ↦ f u + w`. Read
through this identification, `f` itself is the inclusion `u ↦ (u, 0)` of the first factor. This is
the normal form in which Mathlib's `Manifold.IsImmersionAt` asks for a map to be written in charts,
so this decomposition is what exhibits a linear isometry, and the maps of spheres and balls it
induces, as immersions.

A linear isometry also carries the orthogonal complement of a vector into the orthogonal
complement of its image; this is how it transports the stereographic charts of unit spheres. For
Euclidean spaces, a linear isometry matching a pair of standard basis vectors matches the
corresponding coordinates; this is how it transports the half-space charts of closed balls.

An isometry between the orthogonal complements of two unit vectors extends uniquely to
an ambient isometry sending one vector to the other. This extension works over both real
and complex inner product spaces, without completeness or dimension assumptions.

Orthogonal line coordinates associated with a unit vector identify the ambient space with
the product of its orthogonal hyperplane and the scalar line. The `L²` product version is
isometric; the ordinary product version is a continuous linear equivalence used for line
sections and product integration.

Along a smooth family of linear isometries of a finite-dimensional inner product space, the
inverses again depend smoothly on the parameter: expanding in an orthonormal basis `bᵢ`,
`(R p)⁻¹ x = ∑ i, ⟪R p bᵢ, x⟫ bᵢ`. So a smooth path of linear isometries moves the unit sphere by
diffeomorphisms.

## Main definitions

* `TauCeti.orthogonalLineIsometry` and `TauCeti.orthogonalLineEquiv`: orthogonal line coordinates.
* `TauCeti.lineOrthogonalIsometry`: isometric orthogonal line coordinates with the factors swapped,
  the scalar line first.
* `TauCeti.prodEuclideanIsometry`: a linear isometry of the `L²` product `ℝ × E` onto the Euclidean
  space of dimension `dim E + 1`.
* `LinearIsometry.orthogonalLeftInverse`: the contractive left inverse obtained by orthogonal
  projection onto the range, without completeness of the ambient space. Between
  finite-dimensional spaces it is the adjoint (`LinearIsometry.adjoint_eq_orthogonalLeftInverse`,
  `LinearIsometry.coe_adjoint_toLinearMap`).
* `LinearIsometry.prodOrthogonalRangeEquiv`: the continuous linear equivalence
  `E × (range f)ᗮ ≃L[𝕜] F` given by `(u, w) ↦ f u + w`.
* `LinearIsometry.orthogonalComplementSingletonMap`: the restriction of a linear isometry to a map
  `(𝕜 ∙ v)ᗮ →ₗᵢ[𝕜] (𝕜 ∙ w)ᗮ`, where `w` is the image of `v`.

* `LinearIsometryEquiv.extendOrthogonalComplement`: extend an isometry of orthogonal
  complements by its prescribed action on the radial line.

## Main results

* `LinearIsometry.apply_eq_of_map_single`: a linear isometry of Euclidean spaces sending the `i`-th
  standard basis vector to the `j`-th one reads the `i`-th coordinate off as the `j`-th coordinate
  of the image.
* `LinearIsometry.inner_apply_eq_zero_of_anticomm`: a map anticommuting with a linear
  isometry sends its fixed vectors to vectors orthogonal to them.
* `LinearMap.eq_of_apply_eq_of_eqOn_orthogonal`: linear maps agreeing on a vector and
  its orthogonal complement are equal, without a unit-norm assumption.
* `LinearIsometryEquiv.eq_extendOrthogonalComplement_iff`: a linear isometry equals the
  extension if and only if it agrees with it on the unit vector and its orthogonal complement.
* `LinearIsometryEquiv.inner_toLinearEquiv_conj_apply`: the matrix entries of an operator
  conjugated by a linear isometry equivalence.
* `LinearIsometryEquiv.forall_orthonormal_iff`: a condition holds along all orthonormal families
  in the target of a linear isometry equivalence exactly when it holds for the images of all
  orthonormal families in its source.
* `LinearIsometryEquiv.forall_orthonormal_sum_inner_conj_iff`,
  `LinearIsometryEquiv.forall_orthonormal_sum_re_inner_conj_iff`: a condition on the diagonal sums
  `∑ᵢ ⟪T wᵢ, wᵢ⟫` (resp. on their real parts `∑ᵢ re ⟪T wᵢ, wᵢ⟫`) of an operator along all
  orthonormal families is invariant under conjugation by a linear isometry equivalence.
* `LinearIsometryEquiv.inner_map_left_eq_of_involutive`: an involutive linear isometry equivalence
  is self-adjoint.
* `Submodule.exists_linearIsometryEquiv_prod_of_finrank_orthogonal_eq_one`: in codimension one,
  a product isometry reads the signed normal coordinate and the orthogonal projection.
* `ContDiff.linearIsometryEquiv_symm_apply`: the inverses along a smooth family of linear
  isometries of a finite-dimensional space form a smooth family.
-/

public section

noncomputable section

namespace LinearIsometry

open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- A map anticommuting with a linear isometry `R` of `E` sends the fixed vectors of `R` to vectors
orthogonal to them: `⟪v, T w⟫ = ⟪R v, R (T w)⟫ = -⟪v, T w⟫` for `v, w` fixed by `R`. For `R` the
conjugation of `ℂⁿ` and `T = i`, this is the orthogonality of `ℝⁿ` and `iℝⁿ`. -/
theorem inner_apply_eq_zero_of_anticomm (R : E →ₗᵢ[𝕜] E) {T : E → E}
    (hT : ∀ v, R (T v) = -T (R v)) {v w : E} (hv : R v = v) (hw : R w = w) :
    ⟪v, T w⟫_𝕜 = 0 := by
  have h := R.inner_map_map v (T w)
  rw [hv, hT, hw, inner_neg_right] at h
  exact self_eq_neg.1 h.symm

/-- A linear isometry `f` maps the orthogonal complement of `v` into the orthogonal complement of
`f v`. -/
theorem map_mem_orthogonal_singleton (f : E →ₗᵢ[𝕜] F) {v : E} {w : F} (hw : f v = w) {y : E}
    (hy : y ∈ (𝕜 ∙ v)ᗮ) : f y ∈ (𝕜 ∙ w)ᗮ := by
  subst hw
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hy ⊢
  rwa [f.inner_map_map]

/-- The restriction of a linear isometry `f` to a linear isometry from the orthogonal complement
of `v` to the orthogonal complement of its image `w`. -/
def orthogonalComplementSingletonMap (f : E →ₗᵢ[𝕜] F) {v : E} {w : F} (hw : f v = w) :
    (𝕜 ∙ v)ᗮ →ₗᵢ[𝕜] (𝕜 ∙ w)ᗮ where
  toLinearMap := (f.toLinearMap.domRestrict (𝕜 ∙ v)ᗮ).codRestrict (𝕜 ∙ w)ᗮ fun y ↦
    f.map_mem_orthogonal_singleton hw y.property
  norm_map' y := f.norm_map y

@[simp]
theorem coe_orthogonalComplementSingletonMap_apply (f : E →ₗᵢ[𝕜] F) {v : E} {w : F} (hw : f v = w)
    (y : (𝕜 ∙ v)ᗮ) : (f.orthogonalComplementSingletonMap hw y : F) = f y :=
  (rfl)

section ProdOrthogonalRange

variable [CompleteSpace E]

/-- The contractive left inverse of a linear isometry from a complete inner product space,
obtained by orthogonally projecting onto its range and applying the inverse isometry. The
ambient inner product space need not be complete. -/
def orthogonalLeftInverse (f : E →ₗᵢ[𝕜] F) : F →L[𝕜] E :=
  f.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (LinearMap.range f.toLinearMap).orthogonalProjectionOnto

/-- The orthogonal left inverse applies the inverse range isometry to the orthogonal projection.
-/
theorem orthogonalLeftInverse_apply (f : E →ₗᵢ[𝕜] F) (v : F) :
    f.orthogonalLeftInverse v =
      f.equivRange.symm ((LinearMap.range f.toLinearMap).orthogonalProjectionOnto v) := by
  simp only [orthogonalLeftInverse, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]

/-- The orthogonal left inverse recovers the source coordinate of an isometric image. -/
@[simp]
theorem orthogonalLeftInverse_apply_self (f : E →ₗᵢ[𝕜] F) (x : E) :
    f.orthogonalLeftInverse (f x) = x := by
  rw [orthogonalLeftInverse_apply, ← f.equivRange_apply_coe x,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    LinearIsometryEquiv.symm_apply_apply]

/-- Composing the orthogonal left inverse with the isometry is the identity operator. -/
@[simp]
theorem orthogonalLeftInverse_comp_self (f : E →ₗᵢ[𝕜] F) :
    f.orthogonalLeftInverse ∘L f.toContinuousLinearMap = .id 𝕜 E := by
  ext x
  exact f.orthogonalLeftInverse_apply_self x

/-- Applying the isometry after its orthogonal left inverse gives the orthogonal projection
onto its range. -/
@[simp]
theorem apply_orthogonalLeftInverse (f : E →ₗᵢ[𝕜] F) (v : F) :
    f (f.orthogonalLeftInverse v) =
      ((LinearMap.range f.toLinearMap).orthogonalProjectionOnto v : F) := by
  rw [orthogonalLeftInverse_apply, ← f.equivRange_apply_coe,
    LinearIsometryEquiv.apply_symm_apply]

/-- The orthogonal left inverse vanishes on vectors orthogonal to the range. -/
theorem orthogonalLeftInverse_apply_of_mem_orthogonal (f : E →ₗᵢ[𝕜] F) {v : F}
    (hv : v ∈ (LinearMap.range f.toLinearMap)ᗮ) : f.orthogonalLeftInverse v = 0 := by
  simp only [orthogonalLeftInverse_apply,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hv, map_zero]

/-- The orthogonal left inverse of a linear isometry is contractive. -/
theorem norm_orthogonalLeftInverse_apply_le (f : E →ₗᵢ[𝕜] F) (v : F) :
    ‖f.orthogonalLeftInverse v‖ ≤ ‖v‖ := by
  rw [orthogonalLeftInverse_apply, LinearIsometryEquiv.norm_map]
  exact (LinearMap.range f.toLinearMap).norm_orthogonalProjectionOnto_apply_le v

/-- Between finite-dimensional spaces, the adjoint of a linear isometry is its orthogonal left
inverse: the orthogonal projection onto its range followed by the inverse of the isometry. -/
theorem adjoint_eq_orthogonalLeftInverse [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (f : E →ₗᵢ[𝕜] F) :
    LinearMap.adjoint f.toLinearMap = f.orthogonalLeftInverse.toLinearMap := by
  refine LinearMap.ext fun y ↦ ext_inner_right 𝕜 fun x ↦ ?_
  rw [LinearMap.adjoint_inner_left, ContinuousLinearMap.coe_coe, orthogonalLeftInverse_apply,
    ← f.equivRange.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, f.equivRange_apply_coe,
    f.coe_toLinearMap]

/-- Between finite-dimensional spaces, the adjoint of a linear isometry is the orthogonal
projection onto its range followed by the inverse of the isometry, as a function. -/
theorem coe_adjoint_toLinearMap [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (f : E →ₗᵢ[𝕜] F) :
    ⇑(LinearMap.adjoint f.toLinearMap) =
      f.equivRange.symm ∘ (LinearMap.range f.toLinearMap).orthogonalProjectionOnto := by
  rw [f.adjoint_eq_orthogonalLeftInverse, ContinuousLinearMap.coe_coe]
  exact funext f.orthogonalLeftInverse_apply

/-- A linear isometry `f : E →ₗᵢ[𝕜] F` out of a complete space identifies the product of `E` with
the orthogonal complement of the range of `f` with `F`, by `(u, w) ↦ f u + w`. -/
def prodOrthogonalRangeEquiv (f : E →ₗᵢ[𝕜] F) :
    (E × (LinearMap.range f.toLinearMap)ᗮ) ≃L[𝕜] F :=
  ((f.equivRange.toContinuousLinearEquiv.prodCongr (.refl 𝕜 _)).trans
    (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).symm).trans
    (LinearMap.range f.toLinearMap).orthogonalDecomposition.symm.toContinuousLinearEquiv

@[simp]
theorem prodOrthogonalRangeEquiv_apply (f : E →ₗᵢ[𝕜] F) (u : E)
    (w : (LinearMap.range f.toLinearMap)ᗮ) : f.prodOrthogonalRangeEquiv (u, w) = f u + w := by
  simp [prodOrthogonalRangeEquiv]

/-- Through `LinearIsometry.prodOrthogonalRangeEquiv`, the linear isometry `f` is the inclusion of
the first factor. -/
theorem prodOrthogonalRangeEquiv_apply_zero (f : E →ₗᵢ[𝕜] F) (u : E) :
    f.prodOrthogonalRangeEquiv (u, 0) = f u := by
  simp

end ProdOrthogonalRange

section EuclideanSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A linear isometry of Euclidean spaces sending the `i`-th standard basis vector to the `j`-th
one reads the `i`-th coordinate of its argument off as the `j`-th coordinate of the image. -/
theorem apply_eq_of_map_single {L : EuclideanSpace 𝕜 ι →ₗᵢ[𝕜] EuclideanSpace 𝕜 κ} {i : ι} {j : κ}
    (hL : L (EuclideanSpace.single i 1) = EuclideanSpace.single j 1) (u : EuclideanSpace 𝕜 ι) :
    L u j = u i := by
  have h := L.inner_map_map (EuclideanSpace.single i 1) u
  rw [hL] at h
  simpa [EuclideanSpace.inner_single_left] using h

end EuclideanSpace

end LinearIsometry

namespace LinearMap

open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F] {x : E}

/-- Linear maps are determined by their value on a vector and their restriction to its
orthogonal complement. The vector need not be a unit vector or even nonzero. -/
theorem eq_of_apply_eq_of_eqOn_orthogonal {f g : E →ₗ[𝕜] F} (hx : f x = g x)
    (h : ∀ v : (𝕜 ∙ x)ᗮ, f v = g v) : f = g := by
  apply ext_on_codisjoint (𝕜 ∙ x).isCompl_orthogonal.codisjoint
  · exact eqOn_span' (by simpa only [Set.eqOn_singleton] using hx)
  · intro v hv
    exact h ⟨v, hv⟩

end LinearMap

namespace LinearIsometryEquiv

open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {x : E} {y : F}

/-- Extend an isometry between the orthogonal complements of two unit vectors by sending
one unit vector to the other. The extension uses Mathlib's
`Submodule.orthogonalDecomposition` and `LinearIsometryEquiv.toSpanUnitSingleton`. -/
noncomputable def extendOrthogonalComplement
    (e : (𝕜 ∙ x)ᗮ ≃ₗᵢ[𝕜] (𝕜 ∙ y)ᗮ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    E ≃ₗᵢ[𝕜] F :=
  (𝕜 ∙ x).orthogonalDecomposition.trans
    (((toSpanUnitSingleton x hx).symm.trans (toSpanUnitSingleton y hy)).withLpProdCongr 2 e |>.trans
      (𝕜 ∙ y).orthogonalDecomposition.symm)

/-- On the orthogonal direct sum, the extension acts on the radial and transverse
components separately. -/
@[simp]
theorem extendOrthogonalComplement_apply_smul_add
    (e : (𝕜 ∙ x)ᗮ ≃ₗᵢ[𝕜] (𝕜 ∙ y)ᗮ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (r : 𝕜) (v : (𝕜 ∙ x)ᗮ) :
    e.extendOrthogonalComplement hx hy (r • x + v) = r • y + e v := by
  -- Write `r • x + v` as the image of its components under the orthogonal decomposition.
  have h : r • x + (v : E) =
      (𝕜 ∙ x).orthogonalDecomposition.symm (WithLp.toLp 2 (toSpanUnitSingleton x hx r, v)) := by
    simp
  simp only [h, extendOrthogonalComplement, trans_apply, apply_symm_apply, withLpProdCongr_apply,
    WithLp.toLp_fst, WithLp.toLp_snd, symm_apply_apply]
  simp

/-- The extension sends the distinguished unit vector to the distinguished target vector. -/
@[simp]
theorem extendOrthogonalComplement_apply_self
    (e : (𝕜 ∙ x)ᗮ ≃ₗᵢ[𝕜] (𝕜 ∙ y)ᗮ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    e.extendOrthogonalComplement hx hy x = y := by
  simpa using e.extendOrthogonalComplement_apply_smul_add hx hy 1 0

/-- The extension agrees with the original isometry on the orthogonal complement. -/
@[simp]
theorem extendOrthogonalComplement_apply_coe
    (e : (𝕜 ∙ x)ᗮ ≃ₗᵢ[𝕜] (𝕜 ∙ y)ᗮ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (v : (𝕜 ∙ x)ᗮ) : e.extendOrthogonalComplement hx hy v = e v := by
  simpa using e.extendOrthogonalComplement_apply_smul_add hx hy 0 v

/-- An ambient linear isometry is the extension if and only if it agrees with it on the unit
vector and on its orthogonal complement. -/
theorem eq_extendOrthogonalComplement_iff
    (e : (𝕜 ∙ x)ᗮ ≃ₗᵢ[𝕜] (𝕜 ∙ y)ᗮ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (f : E →ₗᵢ[𝕜] F) :
    f = (e.extendOrthogonalComplement hx hy).toLinearIsometry ↔
      f x = y ∧ ∀ v : (𝕜 ∙ x)ᗮ, f v = e v := by
  refine ⟨?_, fun ⟨hfx, hf⟩ ↦ LinearIsometry.toLinearMap_injective ?_⟩
  · rintro rfl
    simp
  apply LinearMap.eq_of_apply_eq_of_eqOn_orthogonal (x := x)
  · simpa using hfx
  · simpa using hf

/-- If `T` is injective and anticommutes with an involutive linear isometry equivalence `R`,
then a vector `v` is fixed by `R` whenever `T v` is orthogonal to every fixed vector of `R`. -/
theorem apply_eq_self_of_forall_inner_eq_zero_of_anticomm {R : E ≃ₗᵢ[𝕜] E}
    (hR : Function.Involutive R) {T : E → E} (hT : Function.Injective T)
    (hRT : ∀ w, R (T w) = -T (R w)) {v : E}
    (horth : ∀ w, R w = w → ⟪w, T v⟫_𝕜 = 0) : R v = v := by
  let w := T v + R (T v)
  have hw : R w = w := by simp [w, hR (T v), add_comm]
  have hleft : ⟪w, T v⟫_𝕜 = 0 := horth w hw
  have hright : ⟪w, R (T v)⟫_𝕜 = 0 := by
    simpa only [hw] using (R.inner_map_map w (T v)).trans hleft
  have hww : ⟪w, w⟫_𝕜 = 0 := by
    calc
      _ = ⟪w, T v⟫_𝕜 + ⟪w, R (T v)⟫_𝕜 := inner_add_right _ _ _
      _ = _ := by rw [hleft, hright, add_zero]
  have hw0 : T v + R (T v) = 0 := inner_self_eq_zero.mp hww
  rw [hRT, ← sub_eq_add_neg] at hw0
  exact hT (sub_eq_zero.mp hw0).symm

end LinearIsometryEquiv

namespace LinearIsometryEquiv

open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The matrix entries of an operator conjugated by a linear isometry equivalence `U` are the
matrix entries of the operator at the pulled-back vectors. -/
theorem inner_toLinearEquiv_conj_apply (U : E ≃ₗᵢ[𝕜] F) (T : E →ₗ[𝕜] E) (a b : F) :
    ⟪U.toLinearEquiv.conj T a, b⟫_𝕜 = ⟪T (U.symm a), U.symm b⟫_𝕜 := by
  simp [LinearEquiv.conj_apply_apply, U.inner_map_eq_flip]

/-- A condition `P` holds along all orthonormal families in `F` exactly when it holds for the
images under a linear isometry equivalence `U : E ≃ₗᵢ[𝕜] F` of all orthonormal families in `E`. -/
theorem forall_orthonormal_iff (U : E ≃ₗᵢ[𝕜] F) {ι : Type*} (P : (ι → F) → Prop) :
    (∀ w : ι → F, Orthonormal 𝕜 w → P w) ↔ ∀ w : ι → E, Orthonormal 𝕜 w → P (U ∘ w) := by
  refine ⟨fun h w hw ↦ h _ (hw.comp_linearIsometryEquiv U), fun h w hw ↦ ?_⟩
  simpa [Function.comp_def] using h _ (hw.comp_linearIsometryEquiv U.symm)

/-- A condition on the diagonal sums `∑ᵢ ⟪T wᵢ, wᵢ⟫` along all orthonormal families indexed by `ι`
holds for the conjugate of `T` by a linear isometry equivalence `U` exactly when it holds for
`T`. -/
theorem forall_orthonormal_sum_inner_conj_iff (U : E ≃ₗᵢ[𝕜] F) {T : E →ₗ[𝕜] E} {ι : Type*}
    [Fintype ι] (P : 𝕜 → Prop) :
    (∀ w : ι → F, Orthonormal 𝕜 w → P (∑ i, ⟪U.toLinearEquiv.conj T (w i), w i⟫_𝕜)) ↔
      ∀ w : ι → E, Orthonormal 𝕜 w → P (∑ i, ⟪T (w i), w i⟫_𝕜) := by
  refine (U.forall_orthonormal_iff fun w ↦ P (∑ i, ⟪U.toLinearEquiv.conj T (w i), w i⟫_𝕜)).trans ?_
  simp

/-- A condition on the real parts `∑ᵢ re ⟪T wᵢ, wᵢ⟫` of the diagonal sums along all orthonormal
families indexed by `ι` holds for the conjugate of `T` by a linear isometry equivalence `U`
exactly when it holds for `T`. -/
theorem forall_orthonormal_sum_re_inner_conj_iff (U : E ≃ₗᵢ[𝕜] F) {T : E →ₗ[𝕜] E} {ι : Type*}
    [Fintype ι] (P : ℝ → Prop) :
    (∀ w : ι → F, Orthonormal 𝕜 w →
        P (∑ i, RCLike.re ⟪U.toLinearEquiv.conj T (w i), w i⟫_𝕜)) ↔
      ∀ w : ι → E, Orthonormal 𝕜 w → P (∑ i, RCLike.re ⟪T (w i), w i⟫_𝕜) := by
  simpa only [map_sum] using U.forall_orthonormal_sum_inner_conj_iff fun z ↦ P (RCLike.re z)

section Involutive

variable {R : E ≃ₗᵢ[𝕜] E}

/-- An involutive linear isometry equivalence is self-adjoint. -/
theorem inner_map_left_eq_of_involutive (hR : Function.Involutive R) (v w : E) :
    ⟪R v, w⟫_𝕜 = ⟪v, R w⟫_𝕜 := by
  rw [R.inner_map_eq_flip, R.symm_apply_eq.2 (hR w).symm]

end Involutive

end LinearIsometryEquiv

namespace Submodule

open Module
open scoped InnerProductSpace

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {e : F}

/-- The orthogonal projection onto `e^⊥` removes the `e` component. -/
theorem coe_orthogonalProjectionOnto_orthogonal_singleton (he : ‖e‖ = 1) (y : F) :
    ((𝕜 ∙ e)ᗮ.orthogonalProjectionOnto y : F) = y - ⟪e, y⟫_𝕜 • e := by
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_unit_singleton 𝕜 he]

/-- The projection of `k + c e` onto `e^⊥` is `k`, without a unit-norm assumption. -/
@[simp]
theorem orthogonalProjectionOnto_add_smul (k : (𝕜 ∙ e)ᗮ) (c : 𝕜) :
    (𝕜 ∙ e)ᗮ.orthogonalProjectionOnto ((k : F) + c • e) = k := by
  simp [map_add, map_smul, orthogonalProjectionOnto_mem_subspace_eq_self,
    orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]

end Submodule

namespace TauCeti

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The isometric form of orthogonal line coordinates, using the `L²` norm on the product.
Constructed from Mathlib's `Submodule.orthogonalDecomposition` and
`LinearIsometryEquiv.toSpanUnitSingleton`. -/
def orthogonalLineIsometry (e : E) (he : ‖e‖ = 1) :
    WithLp 2 ((ℝ ∙ e)ᗮ × ℝ) ≃ₗᵢ[ℝ] E :=
  (LinearIsometryEquiv.withLpProdCongr 2 (.refl ℝ _) (.toSpanUnitSingleton e he)).trans
    ((LinearIsometryEquiv.withLpProdComm 2 ℝ _ _).trans
      (ℝ ∙ e).orthogonalDecomposition.symm)

@[simp]
theorem orthogonalLineIsometry_apply (e : E) (he : ‖e‖ = 1)
    (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    orthogonalLineIsometry e he (WithLp.toLp 2 (y, t)) = (y : E) + t • e := by
  simp [orthogonalLineIsometry, add_comm]

/-- Orthogonal line coordinates: the transverse coordinate lies in `eᗮ` and the longitudinal
coordinate is real. This version uses the ordinary product norm;
`orthogonalLineIsometry` supplies the isometric version on the `L²` product. -/
def orthogonalLineEquiv (e : E) (he : ‖e‖ = 1) : ((ℝ ∙ e)ᗮ × ℝ) ≃L[ℝ] E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (ℝ ∙ e)ᗮ ℝ).symm.trans
    (orthogonalLineIsometry e he).toContinuousLinearEquiv

/-- The ordinary product coordinates are the isometric coordinates after changing the
product norm to the `L²` norm. -/
theorem orthogonalLineEquiv_def (e : E) (he : ‖e‖ = 1) :
    orthogonalLineEquiv e he =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (ℝ ∙ e)ᗮ ℝ).symm.trans
        (orthogonalLineIsometry e he).toContinuousLinearEquiv := (rfl)

@[simp]
theorem orthogonalLineEquiv_apply (e : E) (he : ‖e‖ = 1)
    (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    orthogonalLineEquiv e he (y, t) = (y : E) + t • e :=
  orthogonalLineIsometry_apply e he y t

/-- The longitudinal inverse coordinate is the inner product with the unit direction. -/
@[simp]
theorem orthogonalLineEquiv_symm_snd (e : E) (he : ‖e‖ = 1) (x : E) :
    ((orthogonalLineEquiv e he).symm x).2 = ⟪e, x⟫ := by
  obtain ⟨⟨y, t⟩, rfl⟩ := (orthogonalLineEquiv e he).surjective x
  have hy : ⟪e, (y : E)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
  rw [ContinuousLinearEquiv.symm_apply_apply, orthogonalLineEquiv_apply]
  simp [inner_add_right, inner_smul_right, hy, inner_self_eq_norm_sq_to_K, he]

/-- The transverse inverse coordinate is obtained by subtracting the longitudinal component. -/
@[simp]
theorem orthogonalLineEquiv_symm_fst (e : E) (he : ‖e‖ = 1) (x : E) :
    (((orthogonalLineEquiv e he).symm x).1 : E) = x - ⟪e, x⟫ • e := by
  have h := (orthogonalLineEquiv e he).apply_symm_apply x
  rw [← Prod.eta (p := (orthogonalLineEquiv e he).symm x),
    orthogonalLineEquiv_apply, orthogonalLineEquiv_symm_snd] at h
  exact eq_sub_iff_add_eq.mpr h

/-- Pythagoras in orthogonal line coordinates. -/
theorem norm_add_smul_sq (e : E) (he : ‖e‖ = 1) (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    ‖(y : E) + t • e‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 := by
  rw [← orthogonalLineIsometry_apply e he y t,
    (orthogonalLineIsometry e he).norm_map, WithLp.prod_norm_sq_eq_of_L2]
  simp

/-- A point `y + t • e` in orthogonal line coordinates lies at height `t` along `e`. -/
theorem inner_add_smul (e : E) (he : ‖e‖ = 1) (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    ⟪e, (y : E) + t • e⟫ = t := by
  rw [← orthogonalLineEquiv_apply e he, ← orthogonalLineEquiv_symm_snd e he,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Isometric orthogonal line coordinates with the factors swapped, the scalar line first:
`(t, y) ↦ t • e + y`. This is `TauCeti.orthogonalLineIsometry` precomposed with the swap of the
factors. -/
def lineOrthogonalIsometry (e : E) (he : ‖e‖ = 1) :
    WithLp 2 (ℝ × (ℝ ∙ e)ᗮ) ≃ₗᵢ[ℝ] E :=
  (LinearIsometryEquiv.withLpProdComm 2 ℝ _ _).trans (orthogonalLineIsometry e he)

@[simp]
theorem lineOrthogonalIsometry_apply (e : E) (he : ‖e‖ = 1) (t : ℝ) (y : (ℝ ∙ e)ᗮ) :
    lineOrthogonalIsometry e he (WithLp.toLp 2 (t, y)) = t • e + (y : E) := by
  simp [lineOrthogonalIsometry, add_comm]

/-- The first inverse coordinate of the swapped orthogonal line coordinates is the inner product
with the unit direction. -/
@[simp]
theorem lineOrthogonalIsometry_symm_fst (e : E) (he : ‖e‖ = 1) (x : E) :
    ((lineOrthogonalIsometry e he).symm x).fst = ⟪e, x⟫ := by
  conv_rhs => rw [← (lineOrthogonalIsometry e he).apply_symm_apply x]
  generalize (lineOrthogonalIsometry e he).symm x = z
  obtain ⟨⟨t, y⟩⟩ := z
  rw [lineOrthogonalIsometry_apply, add_comm, inner_add_smul e he, WithLp.toLp_fst]

/-- The second inverse coordinate is orthogonal projection onto the complement of the unit
direction. -/
@[simp]
theorem lineOrthogonalIsometry_symm_snd (e : E) (he : ‖e‖ = 1) (x : E) :
    ((lineOrthogonalIsometry e he).symm x).snd = (ℝ ∙ e)ᗮ.orthogonalProjectionOnto x := by
  conv_rhs => rw [← (lineOrthogonalIsometry e he).apply_symm_apply x]
  generalize (lineOrthogonalIsometry e he).symm x = z
  obtain ⟨⟨t, y⟩⟩ := z
  rw [lineOrthogonalIsometry_apply, add_comm, Submodule.orthogonalProjectionOnto_add_smul,
    WithLp.toLp_snd]

/-- In codimension one, a unit normal and a subspace give an isometric product decomposition.
The first inverse coordinate is the inner product with the normal, and the second is orthogonal
projection onto the subspace. -/
theorem _root_.Submodule.exists_linearIsometryEquiv_prod_of_finrank_orthogonal_eq_one
    (S : Submodule ℝ E) [S.HasOrthogonalProjection]
    (hS : Module.finrank ℝ Sᗮ = 1) (ν : Sᗮ) (hν : ‖ν‖ = 1) :
    ∃ e : WithLp 2 (ℝ × S) ≃ₗᵢ[ℝ] E,
      ∀ z, (e.symm z).fst = ⟪(ν : E), z⟫ ∧ (e.symm z).snd = S.orthogonalProjectionOnto z := by
  rw [← Submodule.norm_coe ν] at hν
  obtain ⟨ν, hνS⟩ := ν
  have hspan : Sᗮ = ℝ ∙ ν :=
    eq_span_singleton_of_mem_of_finrank_eq_one hS hνS (norm_ne_zero_iff.mp (by simp [hν]))
  have h : S = (ℝ ∙ ν)ᗮ := by rw [← hspan, S.orthogonal_orthogonal]
  subst S
  exact ⟨lineOrthogonalIsometry ν hν, fun z ↦
    ⟨lineOrthogonalIsometry_symm_fst ν hν z, lineOrthogonalIsometry_symm_snd ν hν z⟩⟩

/-- A unit vector in dimension `n + 1` admits orthogonal coordinates with Euclidean
transverse factor and with height along the given vector as the last coordinate. -/
theorem exists_orthogonalLineEuclideanIsometry {n : ℕ}
    (hE : Module.finrank ℝ E = n + 1) (e : E) (he : ‖e‖ = 1) :
    ∃ f : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗᵢ[ℝ] E,
      ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, ⟪e, f (WithLp.toLp 2 p)⟫ = p.2 := by
  have hne : e ≠ 0 := by
    intro h
    simp [h] at he
  let : Fact (Module.finrank ℝ E = n + 1) := ⟨hE⟩
  let b : OrthonormalBasis (Fin n) ℝ (ℝ ∙ e)ᗮ := .fromOrthogonalSpanSingleton n hne
  let f := (LinearIsometryEquiv.withLpProdCongr 2 b.repr.symm (.refl ℝ ℝ)).trans
    (orthogonalLineIsometry e he)
  refine ⟨f, fun ⟨y, t⟩ ↦ ?_⟩
  simp only [f, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.withLpProdCongr_apply,
    WithLp.toLp_fst, WithLp.toLp_snd, LinearIsometryEquiv.coe_refl, id_eq]
  rw [orthogonalLineIsometry_apply e he, inner_add_smul e he]

/-- A linear isometry of the `L²` product `ℝ × E` onto the Euclidean space `ℝᵐ`, for
`m = dim E + 1`: the coordinates in an orthonormal basis of the product. This identifies the model
space `ℝ × E` of Lipschitz domains with a Euclidean space. -/
def prodEuclideanIsometry [FiniteDimensional ℝ E] {m : ℕ} (hm : Module.finrank ℝ E + 1 = m) :
    WithLp 2 (ℝ × E) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  ((stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))).reindex (finCongr (by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × E)).finrank_eq, Module.finrank_prod, Module.finrank_self,
      add_comm, hm]))).repr

end TauCeti

/-! ### Smooth paths of linear isometries -/

open scoped InnerProductSpace in
/-- Along a smooth family of linear isometries of a finite-dimensional inner product space, the
inverses also depend smoothly on the parameter: expanding in an orthonormal basis `bᵢ`,
`(R p)⁻¹ x = ∑ i, ⟪R p bᵢ, x⟫ bᵢ`. -/
theorem ContDiff.linearIsometryEquiv_symm_apply {𝕜 F G : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {m : WithTop ℕ∞} {R : G → F ≃ₗᵢ[𝕜] F}
    (hR : ContDiff ℝ m fun p : G × F => R p.1 p.2) :
    ContDiff ℝ m fun p : G × F => (R p.1).symm p.2 := by
  let b := stdOrthonormalBasis 𝕜 F
  have hexp : (fun p : G × F => (R p.1).symm p.2) =
      fun p => ∑ i, ⟪R p.1 (b i), p.2⟫_𝕜 • b i := by
    funext p
    exact (R p.1).symm_apply_eq_sum_inner b p.2
  rw [hexp]
  exact ContDiff.sum fun i _ =>
    ((hR.comp (contDiff_fst.prodMk contDiff_const)).inner 𝕜 contDiff_snd).smul contDiff_const
