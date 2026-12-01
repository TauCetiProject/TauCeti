/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Analysis.Normed.Lp.PiLp.Sign
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
import Mathlib.Algebra.Module.LinearMap.Rat
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar

/-!
# The trace pairing in signed archimedean frames

Taking the rational trace of the Hermitian pairing counts two embeddings at each complex place.
Scale the coordinates by `√2` and put the frame signs on the first argument of the real inner
product. This gives the trace pairing without changing the Euclidean lengths of the scaled
coordinates. For an integer submodule spanning over `ℚ`, the Euclidean dual of its image is
exactly the signed image of its trace dual, including for indefinite frames. This identifies
the vectors whose lengths enter Euclidean transference inequalities.

The trace normalization is the one used in `New.Space.exists_norm_sub_archCoords_le` in
`grh/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public section

open Matrix NumberField
open TauCeti.GlobalNumberFields
open scoped RealInnerProductSpace

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- The trace of the Hermitian pairing is twice the real Euclidean inner product of the
archimedean coordinates with the frame signs applied to one argument. -/
theorem trace_gram_eq_two_mul_inner_archCoords_sign {s : ι → ℤˣ}
    (V : FramedHermitianSpace E s) (x y : ι → E) :
    (Algebra.trace ℚ E (star x ⬝ᵥ V.gram *ᵥ y) : ℝ) =
      2 * ⟪V.archCoords x, PiLp.sign (𝕜 := ℝ) (s ∘ Prod.fst) (V.archCoords y)⟫ := by
  let f := algebraMap E (InfiniteAdeleRing E)
  let A := V.frame.1
  let u := (↑A⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ (f ∘ x)
  let v := (↑A⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ (f ∘ y)
  let J := diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)
  have hA : (A : Matrix ι ι (InfiniteAdeleRing E))ᴴ * V.gram.map f * A = J := by
    simpa [A, f, star_eq_conjTranspose] using V.star_mul_gram_mul_fst
  have hcoord (z : ι → E) : (A : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
      ((↑A⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ (f ∘ z)) = f ∘ z := by
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have hpair : f (star x ⬝ᵥ V.gram *ᵥ y) = star u ⬝ᵥ J *ᵥ v := by
    have hstar : f ∘ star x = star (f ∘ x) :=
      funext fun i ↦ algebraMap_star_comm (x i)
    have hmap : f ∘ (V.gram *ᵥ y) = V.gram.map f *ᵥ (f ∘ y) :=
      funext fun i ↦ f.map_mulVec V.gram y i
    rw [RingHom.map_dotProduct, hstar, hmap, ← hcoord x, ← hcoord y,
      ← star_dotProduct_conjTranspose_mul_mul_mulVec, hA]
  let t := PiLp.sign (𝕜 := ℝ) (s ∘ Prod.fst) (V.archCoords y)
  have hinner : ⟪V.archCoords x, t⟫ =
      ∑ w : InfinitePlace E, ∑ i : ι, ⟪V.archCoords x (i, w), t (i, w)⟫ := by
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
  have hs : φ ((J *ᵥ v) i) = t (i, w) := by
    dsimp only [t, J]
    rw [mulVec_diagonal, map_mul, map_intCast, PiLp.sign_apply, Function.comp_apply,
      zsmul_eq_mul, hφ, archCoords_apply]
  simp only [Function.comp_apply, hs]
  simp only [Pi.star_apply, hφ, InfiniteAdeleRing.extensionEmbedding_star_apply,
    archCoords_apply, real_inner_eq_re_inner ℂ, RCLike.inner_apply, RCLike.re_to_complex]
  rw [mul_comm]

/-- In a positive definite frame the signs are all one, so the trace is twice the ordinary
Euclidean inner product of the archimedean coordinates. -/
theorem trace_gram_eq_two_mul_inner_archCoords (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (x y : ι → E) :
    (Algebra.trace ℚ E (star x ⬝ᵥ V.gram *ᵥ y) : ℝ) =
      2 * ⟪V.archCoords x, V.archCoords y⟫ := by
  have h : (1 : ι → ℤˣ) ∘ (Prod.fst : ι × InfinitePlace E → ι) = 1 := rfl
  simpa only [h, PiLp.sign_one, LinearIsometryEquiv.coe_refl, id_eq] using
    V.trace_gram_eq_two_mul_inner_archCoords_sign x y

/-- The square of the archimedean length is half the trace of the Hermitian self-pairing. -/
theorem trace_gram_self_eq_two_mul_vectorLength_sq (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (x : ι → E) :
    (Algebra.trace ℚ E (star x ⬝ᵥ V.gram *ᵥ x) : ℝ) = 2 * V.vectorLength x ^ 2 := by
  rw [V.trace_gram_eq_two_mul_inner_archCoords, real_inner_self_eq_norm_sq, vectorLength_def]

variable {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- Archimedean coordinates scaled by `√2` to account for the two embeddings at each
complex place. -/
noncomputable def traceCoords : (ι → E) →ₗ[ℚ] EuclideanSpace ℂ (ι × InfinitePlace E) :=
  AddMonoidHom.toRatLinearMap
    { toFun := fun x ↦ √(2 : ℝ) • V.archCoords x
      map_zero' := by rw [archCoords_zero, smul_zero]
      map_add' := fun x y ↦ by rw [archCoords_add, smul_add] }

/-- The trace coordinates are the archimedean frame coordinates scaled by `√2`. -/
theorem traceCoords_apply (x : ι → E) : V.traceCoords x = √(2 : ℝ) • V.archCoords x := (rfl)

/-- The trace coordinates embed the rational vector space into its Euclidean realization. -/
theorem traceCoords_injective : Function.Injective V.traceCoords := by
  intro x y h
  simp only [traceCoords_apply] at h
  exact V.archCoords_injective ((smul_right_injective _ (by positivity : √(2 : ℝ) ≠ 0)) h)

/-- Trace coordinates with each row multiplied by its archimedean frame sign. -/
noncomputable def signedTraceCoords : (ι → E) →ₗ[ℚ] EuclideanSpace ℂ (ι × InfinitePlace E) :=
  ((PiLp.sign (𝕜 := ℝ) (s ∘ Prod.fst)).toLinearEquiv.toLinearMap.restrictScalars ℚ).comp
    V.traceCoords

/-- The signed trace coordinates are obtained by applying the diagonal sign isometry. -/
theorem signedTraceCoords_eq_sign (x : ι → E) :
    V.signedTraceCoords x = PiLp.sign (𝕜 := ℝ) (s ∘ Prod.fst) (V.traceCoords x) := (rfl)

/-- The signs preserve the Euclidean length of the scaled coordinates. -/
@[simp] theorem norm_signedTraceCoords (x : ι → E) :
    ‖V.signedTraceCoords x‖ = √(2 : ℝ) * V.vectorLength x := by
  rw [signedTraceCoords_eq_sign, LinearIsometryEquiv.norm_map, traceCoords_apply, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), vectorLength_def]

/-- In a positive definite frame the signed and unsigned trace coordinates coincide. -/
@[simp] theorem signedTraceCoords_one (W : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    W.signedTraceCoords = W.traceCoords := by
  apply LinearMap.ext
  intro x
  have h : (1 : ι → ℤˣ) ∘ (Prod.fst : ι × InfinitePlace E → ι) = 1 := rfl
  simp [signedTraceCoords_eq_sign, h]

/-- In normalized coordinates the real inner product with the signs on the first argument
is the field trace of the Hermitian pairing. -/
@[simp] theorem inner_signedTraceCoords_traceCoords (x y : ι → E) :
    ⟪V.signedTraceCoords x, V.traceCoords y⟫ =
      (Algebra.trace ℚ E (star x ⬝ᵥ V.gram *ᵥ y) : ℝ) := by
  let e := PiLp.sign (p := 2) (𝕜 := ℝ) (E := fun _ : ι × InfinitePlace E ↦ ℂ) (s ∘ Prod.fst)
  have h : ⟪e (V.traceCoords x), V.traceCoords y⟫ = ⟪V.traceCoords x, e (V.traceCoords y)⟫ := by
    conv_lhs => rw [← PiLp.sign_involutive (𝕜 := ℝ) (s ∘ Prod.fst) (V.traceCoords y)]
    exact e.inner_map_map _ _
  rw [signedTraceCoords_eq_sign, h, traceCoords_apply, traceCoords_apply, map_smul,
    real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt (by norm_num), V.trace_gram_eq_two_mul_inner_archCoords_sign]

/-- The two unsigned trace coordinates pair to the field trace in a positive definite frame. -/
@[simp] theorem inner_traceCoords (W : FramedHermitianSpace E (1 : ι → ℤˣ)) (x y : ι → E) :
    ⟪W.traceCoords x, W.traceCoords y⟫ =
      (Algebra.trace ℚ E (star x ⬝ᵥ W.gram *ᵥ y) : ℝ) := by
  simpa only [signedTraceCoords_one] using W.inner_signedTraceCoords_traceCoords x y

/-- The rational points are dense in the trace coordinates. -/
theorem denseRange_traceCoords : DenseRange V.traceCoords := by
  let A := V.frame.1
  let F : (ι → InfiniteAdeleRing E) → EuclideanSpace ℂ (ι × InfinitePlace E) :=
    fun z ↦ √(2 : ℝ) • V.adeleCoords z
  have hF : Function.Surjective F := by
    intro u
    have h (i : ι) (w : InfinitePlace E) : ∃ z : w.Completion,
        InfinitePlace.Completion.extensionEmbedding w z = (√(2 : ℝ))⁻¹ • u (i, w) :=
      InfinitePlace.Completion.surjective_extensionEmbedding_of_isComplex
        ((inferInstance : IsTotallyComplex E).isComplex w) _
    choose z hz using h
    refine ⟨(A : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ z, ?_⟩
    ext ⟨i, w⟩
    simp [F, A, mulVec_mulVec, hz]
  have hcont : Continuous F := by
    have h : V.adeleCoords =
        WithLp.toLp 2 ∘ fun z (p : ι × InfinitePlace E) ↦ V.adeleCoords z p := by
      funext z
      exact (WithLp.toLp_ofLp 2 _).symm
    have hc : Continuous V.adeleCoords := by
      rw [h]
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ⟨i, w⟩ ↦ ?_)
      simp only [adeleCoords_apply]
      exact (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
        ((continuous_apply w).comp ((continuous_apply i).comp
          (continuous_const.matrix_mulVec continuous_id)))
    exact hc.const_smul (√(2 : ℝ))
  have hcomp : ⇑V.traceCoords = F ∘ Pi.map (fun _ : ι ↦ algebraMap E (InfiniteAdeleRing E)) := by
    funext x
    rw [Function.comp_apply, V.traceCoords_apply, V.archCoords_eq_adeleCoords]
    have hx : Pi.map (fun _ : ι ↦ algebraMap E (InfiniteAdeleRing E)) x =
        algebraMap E (InfiniteAdeleRing E) ∘ x :=
      funext fun i ↦ by rw [Pi.map_apply, Function.comp_apply]
    rw [hx]
  rw [hcomp]
  exact hF.denseRange.comp (DenseRange.piMap fun _ : ι ↦ InfiniteAdeleRing.denseRange_algebraMap E)
    hcont

/-- The rational bilinear form obtained by taking the trace of the Hermitian pairing. -/
noncomputable def traceForm : LinearMap.BilinForm ℚ (ι → E) :=
  LinearMap.mk₂ ℚ (fun x y ↦ Algebra.trace ℚ E (star x ⬝ᵥ V.gram *ᵥ y))
    (fun x x' y ↦ by
      apply Rat.cast_injective (α := ℝ)
      simp only [Rat.cast_add, ← V.inner_signedTraceCoords_traceCoords, map_add, inner_add_left])
    (fun q x y ↦ by
      apply Rat.cast_injective (α := ℝ)
      simp only [smul_eq_mul, Rat.cast_mul, ← V.inner_signedTraceCoords_traceCoords, map_smul,
        ← Rat.cast_smul_eq_qsmul ℝ, real_inner_smul_left])
    (fun x y y' ↦ by
      apply Rat.cast_injective (α := ℝ)
      simp only [Rat.cast_add, ← V.inner_signedTraceCoords_traceCoords, map_add, inner_add_right])
    (fun q x y ↦ by
      apply Rat.cast_injective (α := ℝ)
      simp only [smul_eq_mul, Rat.cast_mul, ← V.inner_signedTraceCoords_traceCoords, map_smul,
        ← Rat.cast_smul_eq_qsmul ℝ, real_inner_smul_right])

/-- Evaluate the rational form by taking the trace of the Hermitian pairing. -/
@[simp] theorem traceForm_apply (x y : ι → E) :
    V.traceForm x y = Algebra.trace ℚ E (star x ⬝ᵥ V.gram *ᵥ y) := (rfl)

/-- The trace form is nondegenerate even when the frame has mixed signs. -/
theorem nondegenerate_traceForm : V.traceForm.Nondegenerate := by
  let e := PiLp.sign (p := 2) (𝕜 := ℝ) (E := fun _ : ι × InfinitePlace E ↦ ℂ) (s ∘ Prod.fst)
  have hd : DenseRange V.signedTraceCoords :=
    e.surjective.denseRange.comp V.denseRange_traceCoords e.continuous
  have hpair (x y : ι → E) (h : V.traceForm x y = 0) :
      ⟪V.signedTraceCoords x, V.traceCoords y⟫ = 0 := by
    simp only [inner_signedTraceCoords_traceCoords, ← traceForm_apply, h, Rat.cast_zero]
  constructor
  · intro x hx
    have hz := V.denseRange_traceCoords.equalizer (continuous_const.inner continuous_id)
      continuous_const (funext fun y ↦ hpair x y (hx y))
    have hzero : V.signedTraceCoords x = 0 :=
      ext_inner_right ℝ fun z ↦ by simpa only [id_eq, inner_zero_left] using congrFun hz z
    apply V.traceCoords_injective
    apply e.injective
    simpa only [signedTraceCoords_eq_sign, map_zero] using hzero
  · intro y hy
    have hz := hd.equalizer (continuous_id.inner continuous_const) continuous_const
      (funext fun x ↦ hpair x y (hy x))
    have hzero : V.traceCoords y = 0 :=
      ext_inner_left ℝ fun z ↦ by simpa only [id_eq, inner_zero_right] using congrFun hz z
    exact V.traceCoords_injective (hzero.trans V.traceCoords.map_zero.symm)

/-- A signed trace coordinate belongs to the Euclidean dual exactly when the original vector
belongs to the trace dual, even for an integer submodule that does not span. -/
theorem signedTraceCoords_mem_dual_iff (L : Submodule ℤ (ι → E)) (x : ι → E) :
    V.signedTraceCoords x ∈ ZLattice.dual (L.map (V.traceCoords.restrictScalars ℤ)) ↔
      x ∈ V.traceForm.dualSubmodule L := by
  rw [ZLattice.mem_dual, LinearMap.BilinForm.mem_dualSubmodule]
  simp only [Submodule.mem_one, V.traceForm_apply]
  constructor
  · intro h y hy
    obtain ⟨n, hn⟩ := h (V.traceCoords y) (Submodule.mem_map_of_mem hy)
    rw [V.inner_signedTraceCoords_traceCoords] at hn
    exact ⟨n, by exact_mod_cast hn.symm⟩
  · intro h _ hz
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
    obtain ⟨n, hn⟩ := h y hy
    have hcast : (algebraMap ℤ ℚ) n = (n : ℚ) := map_intCast (algebraMap ℤ ℚ) n
    exact ⟨n, by simp only [LinearMap.restrictScalars_apply,
      V.inner_signedTraceCoords_traceCoords, ← hn, hcast, Rat.cast_intCast]⟩

/-- The Euclidean dual of the trace-coordinate image of a rationally spanning integer
submodule is the signed image of its rational trace dual. In particular, every point of the
Euclidean dual comes from a vector over the number field, up to applying the frame signs. -/
theorem dual_map_traceCoords (L : Submodule ℤ (ι → E))
    (hL : Submodule.span ℚ (L : Set (ι → E)) = ⊤) :
    ZLattice.dual (L.map (V.traceCoords.restrictScalars ℤ)) =
      (V.traceForm.dualSubmodule L).map (V.signedTraceCoords.restrictScalars ℤ) := by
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
    have heq : f (V.signedTraceCoords x) = f u := b.ext fun i ↦ by
      simp only [f, LinearMap.comp_apply, LinearMap.restrictScalars_apply, innerₗ_apply_apply]
      rw [V.inner_signedTraceCoords_traceCoords, ← V.traceForm_apply, hx, hn, Rat.cast_intCast]
    -- Pairing against the dense rational image determines the ambient Euclidean vector.
    have hu' : V.signedTraceCoords x = u := by
      have heval (y : ι → E) : ⟪V.signedTraceCoords x, V.traceCoords y⟫ = ⟪u, V.traceCoords y⟫ :=
        LinearMap.congr_fun heq y
      have h := V.denseRange_traceCoords.equalizer (continuous_const.inner continuous_id)
        (continuous_const.inner continuous_id) (funext heval)
      exact ext_inner_right ℝ fun z ↦ congrFun h z
    exact Submodule.mem_map.mpr ⟨x, (V.signedTraceCoords_mem_dual_iff L x).mp (hu' ▸ hu), hu'⟩
  · intro hu
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hu
    exact (V.signedTraceCoords_mem_dual_iff L x).mpr hx

end TauCeti.FramedHermitianSpace
