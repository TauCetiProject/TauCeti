/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Analysis.Normed.Lp.PiLp.Sign
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice.Basic
import Mathlib.Algebra.Module.LinearMap.Rat
import TauCeti.Algebra.Module.Lattice
import TauCeti.Data.Matrix.DotProduct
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

At each infinite place the Hermitian pairing is bounded by the lengths of the archimedean
coordinates (`TauCeti.FramedHermitianSpace.infinitePlace_gram_le`). Lattice vectors of bounded
length therefore have integral pairings bounded at every infinite place, so matrices `Y* J Y` whose
columns are such vectors take finitely many values
(`TauCeti.FramedHermitianSpace.exists_finite_forall_gram_mem`), and lattice vectors whose lengths
have product below `1` are orthogonal
(`TauCeti.FramedHermitianSpace.gramForm_eq_zero_of_vectorLength_mul_lt_one`).

The trace coordinates of a rational basis form a real basis, so the image
of a full rational lattice is a discrete `ℤ`-lattice spanning the Euclidean space, whose real
dimension is `[E : ℚ]` times the Hermitian rank.

The trace normalization is the one used in `New.Space.exists_norm_sub_archCoords_le` and
`New.Space.exists_short_basis_stdSpace` in
`grh/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
`TauCeti.FramedHermitianSpace.gramForm_eq_zero_of_vectorLength_mul_lt_one` is ported from
`New.Space.form_eq_zero_of_norm_mul_lt_one` in
`src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean` of leanprover-community/riemann-hypothesis
at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
lsernau/grh-lean).
-/

public section

open Matrix Module NumberField
open TauCeti.GlobalNumberFields
open scoped RealInnerProductSpace

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- At a single infinite place `w`, the complex embedding `w.embedding` of the Hermitian pairing is
the complex Euclidean inner product of the local archimedean coordinates with the frame signs
applied to the second argument. -/
theorem embedding_gram_eq_inner_sign {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
    (w : InfinitePlace E) (x y : ι → E) :
    w.embedding (star x ⬝ᵥ V.gram *ᵥ y) =
      inner ℂ (V.archCoordsAt w x) (PiLp.sign (𝕜 := ℂ) s (V.archCoordsAt w y)) := by
  let φ := (InfinitePlace.Completion.extensionEmbedding w).comp (Pi.evalRingHom _ w)
  have hφ (a : InfiniteAdeleRing E) : φ a = InfinitePlace.Completion.extensionEmbedding w (a w) :=
    rfl
  rw [← InfiniteAdeleRing.extensionEmbedding_algebraMap_apply w,
    V.algebraMap_star_dotProduct_gram_mulVec, ← hφ, φ.map_dotProduct_mulVec,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, diagonal_map (map_zero φ)]
  congr 1 <;> ext i
  · simp only [map_intCast, RingHom.coe_comp, coe_units_inv, mulVec_diagonal, Function.comp_apply,
      Pi.evalRingHom_apply, PiLp.sign_apply, archCoordsAt_apply, archCoords_apply, Units.smul_def,
      zsmul_eq_mul, φ]
  · simp only [RingHom.coe_comp, coe_units_inv, Function.comp_apply, Pi.star_apply,
      Pi.evalRingHom_apply, InfiniteAdeleRing.extensionEmbedding_star_apply, archCoordsAt_apply,
      archCoords_apply, RCLike.star_def, φ]

/-- Local Cauchy–Schwarz bound for the Hermitian pairing at a single infinite place `w`. -/
theorem infinitePlace_gram_le {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
    (w : InfinitePlace E) (x y : ι → E) :
    w (star x ⬝ᵥ V.gram *ᵥ y) ≤ ‖V.archCoordsAt w x‖ * ‖V.archCoordsAt w y‖ := by
  rw [← InfinitePlace.norm_embedding_eq, V.embedding_gram_eq_inner_sign w x y]
  calc ‖inner ℂ (V.archCoordsAt w x) (PiLp.sign (𝕜 := ℂ) s (V.archCoordsAt w y))‖
      ≤ ‖V.archCoordsAt w x‖ * ‖PiLp.sign (𝕜 := ℂ) s (V.archCoordsAt w y)‖ :=
        norm_inner_le_norm _ _
    _ = ‖V.archCoordsAt w x‖ * ‖V.archCoordsAt w y‖ := by rw [LinearIsometryEquiv.norm_map]

/-- **Short lattice vectors are orthogonal.** If `y` and `y'` lie in the lattice of `V` and the
product of their lengths is less than `1`, their hermitian pairing `h_J(y', y)` is `0`. -/
theorem gramForm_eq_zero_of_vectorLength_mul_lt_one {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
    {y y' : ι → E} (hy : y ∈ V.lattice) (hy' : y' ∈ V.lattice)
    (h : V.vectorLength y' * V.vectorLength y < 1) :
    V.gramForm y' y = 0 := by
  rw [gramForm_apply]
  -- The pairing is an algebraic integer `a`; the coercion `(a : E)` is the pairing itself.
  let a : 𝓞 E := ⟨_, V.isIntegral_star_dotProduct_gram_mulVec hy hy'⟩
  have hlt (w : InfinitePlace E) : w (a : E) < 1 :=
    calc w (star y' ⬝ᵥ V.gram *ᵥ y) ≤ ‖V.archCoordsAt w y'‖ * ‖V.archCoordsAt w y‖ :=
          V.infinitePlace_gram_le w y' y
      _ ≤ V.vectorLength y' * V.vectorLength y :=
          mul_le_mul (V.norm_archCoordsAt_le_vectorLength w y')
            (V.norm_archCoordsAt_le_vectorLength w y) (norm_nonneg _) (V.vectorLength_nonneg y')
      _ < 1 := h
  by_contra hne
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace E))
  have ha : a ≠ 0 := fun ha ↦ hne (congrArg ((↑) : 𝓞 E → E) ha)
  exact (hlt w).not_ge (InfinitePlace.one_le_of_lt_one ha fun z _ ↦ hlt z)

/-- **Short lattice vectors have finitely many Gram matrices.** For every `r` there is a finite set
`S` of matrices over `E` that contains `Y* J Y` whenever the columns of `Y` lie in the lattice `Λ_W`
of a space `W` of signs `s` and have length at most `r`, `J` being the matrix of `W`. -/
theorem exists_finite_forall_gram_mem {s : ι → ℤˣ} (r : ℝ) :
    ∃ S : Set (Matrix ι ι E), S.Finite ∧ ∀ (W : FramedHermitianSpace E s) (Y : Matrix ι ι E),
      (∀ j, Y.col j ∈ W.lattice ∧ W.vectorLength (Y.col j) ≤ r) → Yᴴ * W.gram * Y ∈ S := by
  refine ⟨Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦
      {x : E | IsIntegral ℤ x ∧ ∀ φ : E →+* ℂ, ‖φ x‖ ≤ r * r},
    Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ Embeddings.finite_of_norm_le E ℂ (r * r),
    fun W Y hY i _ j _ ↦ ⟨?_, fun φ ↦ ?_⟩⟩
  · rw [conjTranspose_mul_mul_apply]
    exact W.isIntegral_star_dotProduct_gram_mulVec (hY j).1 (hY i).1
  · rw [conjTranspose_mul_mul_apply, ← InfinitePlace.apply]
    calc _ ≤ ‖W.archCoordsAt _ (Y.col i)‖ * ‖W.archCoordsAt _ (Y.col j)‖ :=
          W.infinitePlace_gram_le _ _ _
      _ ≤ W.vectorLength (Y.col i) * W.vectorLength (Y.col j) :=
        mul_le_mul (W.norm_archCoordsAt_le_vectorLength _ _)
          (W.norm_archCoordsAt_le_vectorLength _ _) (norm_nonneg _) (W.vectorLength_nonneg _)
      _ ≤ r * r := mul_le_mul (hY i).2 (hY j).2 (W.vectorLength_nonneg _)
        ((W.vectorLength_nonneg _).trans (hY i).2)

/-- The trace of the Hermitian pairing is twice the real Euclidean inner product of the
archimedean coordinates with the frame signs applied to one argument. -/
theorem trace_gram_eq_two_mul_inner_archCoords_sign {s : ι → ℤˣ}
    (V : FramedHermitianSpace E s) (x y : ι → E) :
    (Algebra.trace ℚ E (star x ⬝ᵥ V.gram *ᵥ y) : ℝ) =
      2 * ⟪V.archCoords x, PiLp.sign (𝕜 := ℝ) (s ∘ Prod.fst) (V.archCoords y)⟫ := by
  let t := PiLp.sign (𝕜 := ℝ) (s ∘ Prod.fst) (V.archCoords y)
  have hinner : ⟪V.archCoords x, t⟫ =
      ∑ w : InfinitePlace E, ∑ i : ι, ⟪V.archCoords x (i, w), t (i, w)⟫ := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type_right]
  rw [← infiniteAdeleTrace_algebraMap, infiniteAdeleTrace_apply, hinner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [((inferInstance : IsTotallyComplex E).isComplex w).mult_eq_two, Nat.cast_ofNat]
  congr 1
  rw [InfiniteAdeleRing.extensionEmbedding_algebraMap_apply w,
    V.embedding_gram_eq_inner_sign w x y, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [t, PiLp.sign_apply, Function.comp_apply, Units.smul_def, zsmul_eq_mul,
    archCoordsAt_apply, real_inner_eq_re_inner ℂ, RCLike.inner_apply, RCLike.re_to_complex]

/-- In a positive definite frame the signs are all one, so the trace is twice the ordinary
Euclidean inner product of the archimedean coordinates. -/
theorem trace_gram_eq_two_mul_inner_archCoords (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (x y : ι → E) :
    (Algebra.trace ℚ E (star x ⬝ᵥ V.gram *ᵥ y) : ℝ) =
      2 * ⟪V.archCoords x, V.archCoords y⟫ := by
  simpa only [Pi.one_comp, PiLp.sign_one, LinearIsometryEquiv.coe_refl, id_eq] using
    V.trace_gram_eq_two_mul_inner_archCoords_sign x y

/-- The square of the archimedean length is half the trace of the Hermitian self-pairing. -/
theorem trace_gram_self_eq_two_mul_vectorLength_sq (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (x : ι → E) :
    (Algebra.trace ℚ E (star x ⬝ᵥ V.gram *ᵥ x) : ℝ) = 2 * V.vectorLength x ^ 2 := by
  rw [V.trace_gram_eq_two_mul_inner_archCoords, real_inner_self_eq_norm_sq, vectorLength_def]

section Signed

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

/-- The trace length of a vector is `√2` times its length. -/
@[simp] theorem norm_traceCoords (x : ι → E) : ‖V.traceCoords x‖ = √2 * V.vectorLength x := by
  rw [traceCoords_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), vectorLength_def]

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
  simp [signedTraceCoords_eq_sign]

/-- In normalized coordinates the real inner product with the signs on the first argument
is the field trace of the Hermitian pairing. -/
@[simp] theorem inner_signedTraceCoords_traceCoords (x y : ι → E) :
    ⟪V.signedTraceCoords x, V.traceCoords y⟫ =
      (Algebra.trace ℚ E (star x ⬝ᵥ V.gram *ᵥ y) : ℝ) := by
  rw [signedTraceCoords_eq_sign, PiLp.inner_sign_left, traceCoords_apply, traceCoords_apply,
    map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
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
    have hzero : V.signedTraceCoords x = 0 :=
      V.denseRange_traceCoords.eq_zero_of_inner_left ℝ (fun y ↦ hpair x y (hx y))
    apply V.traceCoords_injective
    apply e.injective
    simpa only [signedTraceCoords_eq_sign, map_zero] using hzero
  · intro y hy
    have hzero : V.traceCoords y = 0 :=
      hd.eq_zero_of_inner_right ℝ (fun x ↦ hpair x y (hy x))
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
      exact V.denseRange_traceCoords.eq_of_inner_left ℝ heval
    exact Submodule.mem_map.mpr ⟨x, (V.signedTraceCoords_mem_dual_iff L x).mp (hu' ▸ hu), hu'⟩
  · intro hu
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hu
    exact (V.signedTraceCoords_mem_dual_iff L x).mpr hx

/-- The trace-coordinate images of a rational basis form a real basis of the Euclidean space,
for any frame signs. Pairing them against their signed versions gives the rational trace matrix,
which is invertible. -/
noncomputable def traceCoordsBasis {κ : Type*} [Fintype κ] (b : Basis κ ℚ (ι → E)) :
    Basis κ ℝ (EuclideanSpace ℂ (ι × InfinitePlace E)) := by
  classical
  refine Basis.mk (v := V.traceCoords ∘ b) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    -- Pairing the relation with each signed coordinate vector applies the trace matrix to `c`.
    let M := (algebraMap ℚ ℝ).mapMatrix (LinearMap.BilinForm.toMatrix b V.traceForm)
    have hM : M *ᵥ c = 0 := funext fun i ↦ by
      simpa only [M, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
        LinearMap.BilinForm.toMatrix_apply, V.traceForm_apply, eq_ratCast, inner_sum,
        inner_smul_right, Function.comp_apply, V.inner_signedTraceCoords_traceCoords, mul_comm,
        inner_zero_right, Pi.zero_apply] using congrArg (⟪V.signedTraceCoords (b i), ·⟫) hc
    have hdet : M.det ≠ 0 := by
      rw [← RingHom.map_det]
      exact (map_ne_zero (algebraMap ℚ ℝ)).mpr
        ((LinearMap.nondegenerate_iff_det_ne_zero b).mp V.nondegenerate_traceForm)
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hM)
  · let S := Submodule.span ℝ (Set.range (V.traceCoords ∘ b))
    have htop : ⊤ ≤ (S.restrictScalars ℚ).comap V.traceCoords := by
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span (Set.mem_range_self i)
    have hd : Dense (Set.range V.traceCoords) := V.denseRange_traceCoords
    have hS : Dense (S : Set (EuclideanSpace ℂ (ι × InfinitePlace E))) :=
      hd.mono <| Set.range_subset_iff.mpr fun x ↦ htop (Submodule.mem_top (x := x))
    exact (SetLike.coe_injective (S.isClosed_of_finiteDimensional.dense_iff.mp hS)).ge

/-- The underlying vectors of the real basis are the trace coordinates of the original basis. -/
@[simp] theorem traceCoordsBasis_apply {κ : Type*} [Fintype κ] (b : Basis κ ℚ (ι → E)) (i : κ) :
    V.traceCoordsBasis b i = V.traceCoords (b i) := by
  simp only [traceCoordsBasis, Basis.mk_apply, Function.comp_apply]

include V in
/-- The real dimension of the Euclidean space of a frame is `[E : ℚ]` times the Hermitian rank. -/
theorem finrank_euclideanSpace_eq_finrank_mul_card :
    finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E)) = finrank ℚ E * Fintype.card ι := by
  rw [finrank_eq_card_basis (V.traceCoordsBasis (Module.finBasis ℚ (ι → E))), Fintype.card_fin,
    Module.finrank_pi_fintype]
  simp [mul_comm]

include V in
/-- The real dimension `[E : ℚ] · k` of the Euclidean space of a frame is at least two once it is
positive, since a CM field has degree at least two. -/
theorem two_le_finrank_euclideanSpace
    (h : 0 < finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E))) :
    2 ≤ finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E)) := by
  rw [V.finrank_euclideanSpace_eq_finrank_mul_card] at h ⊢
  have hd : 2 ≤ finrank ℚ E := by
    have hp : 0 < finrank ℚ E := finrank_pos
    rw [IsTotallyComplex.finrank E] at hp ⊢
    omega
  exact hd.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left h))

/-- In trace coordinates a full rational lattice is the integer span of a real basis. -/
theorem map_traceCoords_eq_span_basis {L : Submodule ℤ (ι → E)} [L.IsFullLattice ℚ]
    {κ : Type*} [Fintype κ] (b : Basis κ ℤ L) :
    L.map (V.traceCoords.restrictScalars ℤ) =
      Submodule.span ℤ (Set.range (V.traceCoordsBasis (b.extendOfIsFullLattice ℚ))) := by
  conv_lhs => rw [← b.span_range_extendOfIsFullLattice (K := ℚ)]
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2
  ext j
  simp only [Function.comp_apply, LinearMap.restrictScalars_apply, traceCoordsBasis_apply]

/-- The trace-coordinate image of a full rational lattice is discrete. -/
instance discreteTopology_map_traceCoords (L : Submodule ℤ (ι → E)) [L.IsFullLattice ℚ] :
    DiscreteTopology (L.map (V.traceCoords.restrictScalars ℤ)) := by
  have : Module.Free ℤ L := Submodule.IsLattice.free ℚ L
  have : Module.Finite ℤ L := Submodule.IsLattice.finite ℚ L
  rw [V.map_traceCoords_eq_span_basis (Module.Free.chooseBasis ℤ L)]
  infer_instance

/-- The trace-coordinate image of a full rational lattice is a `ℤ`-lattice in the Euclidean
space. -/
instance isZLattice_map_traceCoords (L : Submodule ℤ (ι → E)) [L.IsFullLattice ℚ] :
    IsZLattice ℝ (L.map (V.traceCoords.restrictScalars ℤ)) where
  span_top := by
    have : Module.Free ℤ L := Submodule.IsLattice.free ℚ L
    have : Module.Finite ℤ L := Submodule.IsLattice.finite ℚ L
    rw [V.map_traceCoords_eq_span_basis (Module.Free.chooseBasis ℤ L)]
    exact ZSpan.span_top _

end Signed

end TauCeti.FramedHermitianSpace
