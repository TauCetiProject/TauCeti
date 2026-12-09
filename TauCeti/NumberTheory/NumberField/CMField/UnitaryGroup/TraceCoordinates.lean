/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
import Mathlib.Algebra.Module.LinearMap.Rat
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar

/-!
# The trace pairing in definite archimedean frames

In a positive definite adelic frame, the real inner product of the archimedean coordinates
is half the rational trace of the Hermitian pairing. The factor of two counts the two
embeddings at each complex place. Scaling the coordinates by `√2` makes the Euclidean
pairing equal to the trace pairing. For an integer submodule spanning over `ℚ`, the
Euclidean dual of its image is the image of the trace dual. This identifies the vectors
whose lengths enter Euclidean transference inequalities.

The trace normalization is the one used in `New.Space.exists_short_basis_stdSpace` in
`grh/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public section

open Matrix NumberField
open TauCeti.GlobalNumberFields
open scoped RealInnerProductSpace

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- The trace of the Hermitian pairing in a definite frame is twice the real Euclidean
inner product of the archimedean coordinates. -/
theorem trace_gram_eq_two_mul_inner_archCoords (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (x y : ι → E) :
    (Algebra.trace ℚ E (star x ⬝ᵥ V.gram *ᵥ y) : ℝ) =
      2 * ⟪V.archCoords x, V.archCoords y⟫ := by
  let f := algebraMap E (InfiniteAdeleRing E)
  let A := V.frame.1
  let u := (↑A⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ (f ∘ x)
  let v := (↑A⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ (f ∘ y)
  have hA : (A : Matrix ι ι (InfiniteAdeleRing E))ᴴ * V.gram.map f * A = 1 := by
    simpa [A, f, star_eq_conjTranspose] using V.star_mul_gram_mul_fst
  have hcoord (z : ι → E) : (A : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
      ((↑A⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ (f ∘ z)) = f ∘ z := by
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have hpair : f (star x ⬝ᵥ V.gram *ᵥ y) = star u ⬝ᵥ v := by
    have hstar : f ∘ star x = star (f ∘ x) :=
      funext fun i ↦ algebraMap_star_comm (x i)
    have hmap : f ∘ (V.gram *ᵥ y) = V.gram.map f *ᵥ (f ∘ y) :=
      funext fun i ↦ f.map_mulVec V.gram y i
    rw [RingHom.map_dotProduct, hstar, hmap, ← hcoord x, ← hcoord y,
      ← star_dotProduct_conjTranspose_mul_mul_mulVec, hA, one_mulVec]
  have hinner : ⟪V.archCoords x, V.archCoords y⟫ =
      ∑ w : InfinitePlace E, ∑ i : ι, ⟪V.archCoords x (i, w), V.archCoords y (i, w)⟫ := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type_right]
  rw [← infiniteAdeleTrace_algebraMap, hpair, infiniteAdeleTrace_apply, hinner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [((inferInstance : IsTotallyComplex E).isComplex w).mult_eq_two, Nat.cast_ofNat]
  congr 1
  let φ := (InfinitePlace.Completion.extensionEmbedding w).comp (Pi.evalRingHom _ w)
  have hφ (a : InfiniteAdeleRing E) :
      φ a = InfinitePlace.Completion.extensionEmbedding w (a w) := by
    simp [φ]
  rw [← hφ, RingHom.map_dotProduct, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, Pi.star_apply, hφ,
    InfiniteAdeleRing.extensionEmbedding_star_apply, archCoords_apply,
    real_inner_eq_re_inner ℂ, RCLike.inner_apply, RCLike.re_to_complex]
  rw [mul_comm]

/-- The square of the archimedean length is half the trace of the Hermitian self-pairing. -/
theorem trace_gram_self_eq_two_mul_vectorLength_sq (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (x : ι → E) :
    (Algebra.trace ℚ E (star x ⬝ᵥ V.gram *ᵥ x) : ℝ) = 2 * V.vectorLength x ^ 2 := by
  rw [V.trace_gram_eq_two_mul_inner_archCoords, real_inner_self_eq_norm_sq, vectorLength_def]

/-- The unscaled archimedean coordinates as a rational linear map. -/
noncomputable def archCoordsLinearMap {s : ι → ℤˣ} (V : FramedHermitianSpace E s) :
    (ι → E) →ₗ[ℚ] EuclideanSpace ℂ (ι × InfinitePlace E) :=
  AddMonoidHom.toRatLinearMap
    { toFun := V.archCoords
      map_zero' := V.archCoords_zero
      map_add' := V.archCoords_add }

/-- The rational linear map gives the unscaled coordinates. -/
@[simp] theorem archCoordsLinearMap_apply {s : ι → ℤˣ} (V : FramedHermitianSpace E s) (x : ι → E) :
    V.archCoordsLinearMap x = V.archCoords x := (rfl)

variable (V : FramedHermitianSpace E (1 : ι → ℤˣ))

/-- Archimedean coordinates scaled by `√2`, so that their Euclidean inner product equals the
rational trace of the Hermitian pairing. -/
noncomputable def traceCoords : (ι → E) →ₗ[ℚ] EuclideanSpace ℂ (ι × InfinitePlace E) :=
  √(2 : ℝ) • V.archCoordsLinearMap

/-- The trace coordinates are the archimedean frame coordinates scaled by `√2`. -/
theorem traceCoords_apply (x : ι → E) : V.traceCoords x = √(2 : ℝ) • V.archCoords x := (rfl)

/-- The trace coordinates embed the rational vector space into its Euclidean realization. -/
theorem traceCoords_injective : Function.Injective V.traceCoords := by
  intro x y h
  simp only [traceCoords_apply] at h
  exact V.archCoords_injective ((smul_right_injective _ (by positivity : √(2 : ℝ) ≠ 0)) h)

/-- In the normalized coordinates the real inner product is the field trace of the pairing. -/
@[simp] theorem inner_traceCoords (x y : ι → E) :
    ⟪V.traceCoords x, V.traceCoords y⟫ =
      (Algebra.trace ℚ E (star x ⬝ᵥ V.gram *ᵥ y) : ℝ) := by
  rw [traceCoords_apply, traceCoords_apply, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, Real.mul_self_sqrt (by norm_num), trace_gram_eq_two_mul_inner_archCoords]

/-- The rational points are dense in the unscaled archimedean coordinates. -/
theorem denseRange_archCoordsLinearMap {s : ι → ℤˣ} (V : FramedHermitianSpace E s) :
    DenseRange V.archCoordsLinearMap := by
  let A := V.frame.1
  have hsurj : Function.Surjective V.adeleCoords := by
    intro u
    have h (i : ι) (w : InfinitePlace E) : ∃ z : w.Completion,
        InfinitePlace.Completion.extensionEmbedding w z = u (i, w) :=
      InfinitePlace.Completion.surjective_extensionEmbedding_of_isComplex
        ((inferInstance : IsTotallyComplex E).isComplex w) _
    choose z hz using h
    refine ⟨(A : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ z, ?_⟩
    ext ⟨i, w⟩
    simp [A, mulVec_mulVec, hz]
  have hcont : Continuous V.adeleCoords := by
    have h : V.adeleCoords =
        WithLp.toLp 2 ∘ fun z (p : ι × InfinitePlace E) ↦ V.adeleCoords z p := by
      funext z
      exact (WithLp.toLp_ofLp 2 _).symm
    rw [h]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ⟨i, w⟩ ↦ ?_)
    simp only [adeleCoords_apply]
    exact (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
      ((continuous_apply w).comp ((continuous_apply i).comp
        (continuous_const.matrix_mulVec continuous_id)))
  have hcomp : ⇑V.archCoordsLinearMap =
      V.adeleCoords ∘ Pi.map (fun _ : ι ↦ algebraMap E (InfiniteAdeleRing E)) := by
    funext x
    rw [V.archCoordsLinearMap_apply, V.archCoords_eq_adeleCoords]
    rfl
  rw [hcomp]
  exact hsurj.denseRange.comp
    (DenseRange.piMap fun _ : ι ↦ InfiniteAdeleRing.denseRange_algebraMap E) hcont

/-- The rational points are dense in the trace coordinates. -/
theorem denseRange_traceCoords : DenseRange V.traceCoords := by
  let e : EuclideanSpace ℂ (ι × InfinitePlace E) ≃ₜ EuclideanSpace ℂ (ι × InfinitePlace E) :=
    Homeomorph.smulOfNeZero (√(2 : ℝ)) (by positivity)
  exact e.surjective.denseRange.comp V.denseRange_archCoordsLinearMap e.continuous

/-- The rational bilinear form obtained by taking the trace of the Hermitian pairing. -/
noncomputable def traceForm : LinearMap.BilinForm ℚ (ι → E) :=
  LinearMap.mk₂ ℚ (fun x y ↦ Algebra.trace ℚ E (star x ⬝ᵥ V.gram *ᵥ y))
    (fun x x' y ↦ by
      apply Rat.cast_injective (α := ℝ)
      simp only [Rat.cast_add, ← V.inner_traceCoords, map_add, inner_add_left])
    (fun q x y ↦ by
      apply Rat.cast_injective (α := ℝ)
      simp only [smul_eq_mul, Rat.cast_mul, ← V.inner_traceCoords, map_smul,
        ← Rat.cast_smul_eq_qsmul ℝ, real_inner_smul_left])
    (fun x y y' ↦ by
      apply Rat.cast_injective (α := ℝ)
      simp only [Rat.cast_add, ← V.inner_traceCoords, map_add, inner_add_right])
    (fun q x y ↦ by
      apply Rat.cast_injective (α := ℝ)
      simp only [smul_eq_mul, Rat.cast_mul, ← V.inner_traceCoords, map_smul,
        ← Rat.cast_smul_eq_qsmul ℝ, real_inner_smul_right])

/-- Evaluate the rational form by taking the trace of the Hermitian pairing. -/
@[simp] theorem traceForm_apply (x y : ι → E) :
    V.traceForm x y = Algebra.trace ℚ E (star x ⬝ᵥ V.gram *ᵥ y) := (rfl)

/-- The trace form of a definite framed space is nondegenerate. -/
theorem nondegenerate_traceForm : V.traceForm.Nondegenerate := by
  have h (x : ι → E) (hx : V.traceForm x x = 0) : x = 0 := by
    simpa only [V.traceForm_apply, ← V.inner_traceCoords, Rat.cast_zero, inner_self_eq_zero,
      ← V.traceCoords.map_zero, V.traceCoords_injective.eq_iff] using congrArg ((↑) : ℚ → ℝ) hx
  exact ⟨fun x hx ↦ h x (hx x), fun x hx ↦ h x (hx x)⟩

/-- Pulling back the Euclidean dual by the trace coordinates gives the trace dual, even for
an integer submodule that does not span. -/
theorem traceCoords_mem_dual_iff (L : Submodule ℤ (ι → E)) (x : ι → E) :
    V.traceCoords x ∈ ZLattice.dual (L.map (V.traceCoords.restrictScalars ℤ)) ↔
      x ∈ V.traceForm.dualSubmodule L := by
  rw [ZLattice.mem_dual, LinearMap.BilinForm.mem_dualSubmodule]
  simp only [Submodule.mem_one, V.traceForm_apply]
  constructor
  · intro h y hy
    obtain ⟨n, hn⟩ := h (V.traceCoords y) (Submodule.mem_map_of_mem hy)
    rw [V.inner_traceCoords] at hn
    exact ⟨n, by exact_mod_cast hn.symm⟩
  · intro h _ hz
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
    obtain ⟨n, hn⟩ := h y hy
    have hcast : (algebraMap ℤ ℚ) n = (n : ℚ) := map_intCast (algebraMap ℤ ℚ) n
    exact ⟨n, by simp only [LinearMap.restrictScalars_apply, V.inner_traceCoords, ← hn,
      hcast, Rat.cast_intCast]⟩

/-- The Euclidean dual of the trace-coordinate image of a rationally spanning integer
submodule is the image of its rational trace dual. In particular, every point of the
Euclidean dual comes from a vector over the number field. -/
theorem dual_map_traceCoords (L : Submodule ℤ (ι → E))
    (hL : Submodule.span ℚ (L : Set (ι → E)) = ⊤) :
    ZLattice.dual (L.map (V.traceCoords.restrictScalars ℤ)) =
      (V.traceForm.dualSubmodule L).map (V.traceCoords.restrictScalars ℤ) := by
  ext u
  constructor
  · intro hu
    -- The integer pairings with a rational basis specify a rational linear functional.
    let b := Module.Basis.ofSpan hL.ge
    have hb i : b i ∈ L := Module.Basis.ofSpan_subset hL.ge (Set.mem_range_self i)
    choose n hn using fun i ↦ ZLattice.mem_dual.mp hu (V.traceCoords (b i))
      (Submodule.mem_map_of_mem (hb i) :
        V.traceCoords (b i) ∈ L.map (V.traceCoords.restrictScalars ℤ))
    let x := (V.traceForm.toDual V.nondegenerate_traceForm).symm (b.constr ℚ fun i ↦ (n i : ℚ))
    have hx i : V.traceForm x (b i) = n i := by
      rw [LinearMap.BilinForm.apply_toDual_symm_apply, Module.Basis.constr_basis]
    let f (v : EuclideanSpace ℂ (ι × InfinitePlace E)) : (ι → E) →ₗ[ℚ] ℝ :=
      ((innerₗ _ v).restrictScalars ℚ).comp V.traceCoords
    have heq : f (V.traceCoords x) = f u := b.ext fun i ↦ by
      simp only [f, LinearMap.comp_apply, LinearMap.restrictScalars_apply, innerₗ_apply_apply]
      rw [V.inner_traceCoords, ← V.traceForm_apply, hx, hn, Rat.cast_intCast]
    -- Pairing against the dense rational image determines the ambient Euclidean vector.
    have hu' : V.traceCoords x = u := by
      have heval (y : ι → E) : ⟪V.traceCoords x, V.traceCoords y⟫ = ⟪u, V.traceCoords y⟫ :=
        LinearMap.congr_fun heq y
      have h := V.denseRange_traceCoords.equalizer (continuous_const.inner continuous_id)
        (continuous_const.inner continuous_id) (funext heval)
      exact ext_inner_right ℝ fun z ↦ congrFun h z
    exact Submodule.mem_map.mpr ⟨x, (V.traceCoords_mem_dual_iff L x).mp (hu' ▸ hu), hu'⟩
  · intro hu
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hu
    exact (V.traceCoords_mem_dual_iff L x).mpr hx

end TauCeti.FramedHermitianSpace
