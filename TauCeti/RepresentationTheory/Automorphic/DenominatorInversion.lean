/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import TauCeti.Algebra.Module.ZLattice.RelativeBasis
public import TauCeti.RepresentationTheory.Automorphic.CorootDenominator
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Algebra.BigOperators.Finset.SDiff
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Regular
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
import TauCeti.LinearAlgebra.Matrix.Determinant.AddSmulOne
import TauCeti.Topology.Algebra.Module.Baire

/-!
# Inversion of Arthur's denominators

Fix a basis of simple coroots. On the interval of standard parabolics `I ⊆ J`, use the
relative coroots for `θ` and their inner-product dual basis for `θ̂`, with Euclidean measures
on the relative spaces. The two incidence functions `1 / θ` and `(-1)^dim / θ̂` are inverse
at regular parameters. This is the cancellation in the proof of Arthur's Lemma 17.4,
which inverts the formula for the coefficients of the triangular expansion of a family.

Here is a determinant proof. Write `G` for the relative Gram matrix and `x, y` for the
parameter evaluated on the relative basis and its dual. Then `G y = x`. For each intermediate
parabolic `M`, the squared covolume on `[I, M]` is a principal minor of `G`. Clearing common
factors in the convolution therefore gives the principal-minor expansion of
`det(diag(y / x) G - 1)`. On a strict interval this vanishes, since `y` is a nonzero
kernel vector. Only the two denominators on the full interval need to be nonzero.

## References

* James Arthur, *An Introduction to the Trace Formula*, Clay Mathematics Proceedings 4
  (2005), §17, Lemma 17.4, (17.7)–(17.9), pp. 97–98.
-/

public noncomputable section

open Finset MeasureTheory Submodule TauCeti ZLattice
open LinearMap (BilinForm)
open scoped RealInnerProductSpace

namespace LinearIsometry

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] (e : E →ₗᵢ[ℝ] H)

/-- Arthur's imaginary parameter at `x`, pulled back along the embedding of the
coroot space into the ambient parameter space. -/
def arthurImagFunctional (x : H) : E →ₗ[ℝ] ℂ :=
  Complex.I • Complex.ofRealCLM.toLinearMap.comp ((innerₗ H x).comp e.toLinearMap)

@[simp] theorem arthurImagFunctional_apply (x : H) (y : E) :
    e.arthurImagFunctional x y = Complex.I * ↑⟪e y, x⟫ := by
  simp [arthurImagFunctional, real_inner_comm x]

end LinearIsometry

namespace Module.Basis

variable {ι E K : Type*} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Field K] [Algebra ℝ K]
  (b : Basis ι ℝ E) (ξ : E →ₗ[ℝ] K) {I M J : Finset ι}

/-- The reciprocal of the relative coroot denominator, extended by zero off intervals. -/
def arthurInvTheta : IncidenceAlgebra K (Finset ι) where
  toFun I J := if h : I ⊆ J then
    ((b.relativeBasis h).arthurTheta volume (ξ.comp (b.relativeSpan I J).subtype))⁻¹ else 0
  eq_zero_of_not_le' _ _ h := dite_eq_right h

/-- The reciprocal of the dual denominator, with the sign of the relative dimension. -/
def signedArthurInvHatTheta : IncidenceAlgebra K (Finset ι) where
  toFun I J := if h : I ⊆ J then
    (-1) ^ #(J \ I) * ((BilinForm.dualBasis (innerₗ _) nondegenerate_inner
      (b.relativeBasis h)).arthurTheta volume (ξ.comp (b.relativeSpan I J).subtype))⁻¹ else 0
  eq_zero_of_not_le' _ _ h := dite_eq_right h

theorem arthurInvTheta_apply (h : I ⊆ J) :
    b.arthurInvTheta ξ I J =
      ((b.relativeBasis h).arthurTheta volume (ξ.comp (b.relativeSpan I J).subtype))⁻¹ :=
  dite_eq_left h

theorem signedArthurInvHatTheta_apply (h : I ⊆ J) :
    b.signedArthurInvHatTheta ξ I J =
      (-1) ^ #(J \ I) * ((BilinForm.dualBasis (innerₗ _) nondegenerate_inner
        (b.relativeBasis h)).arthurTheta volume (ξ.comp (b.relativeSpan I J).subtype))⁻¹ :=
  dite_eq_left h

/-- Only the lower endpoint enters the individual coroot factors. -/
theorem arthurInvTheta_eq_div_prod (h : I ⊆ J) :
    b.arthurInvTheta ξ I J =
      algebraMap ℝ K (covolume (span ℤ (Set.range (b.relativeBasis h)))) /
        ∏ i ∈ J \ I, ξ ((span ℝ (b '' (I : Set ι)))ᗮ.starProjection (b i)) := by
  rw [arthurInvTheta_apply _ _ h, arthurTheta_eq_prod_div_covolume, inv_div,
    ← Finset.prod_coe_sort (J \ I)]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, coe_relativeBasis_apply]

/-- Remove the last coroot factors from a relative reciprocal denominator. Only the
removed factors need to be nonzero. They are evaluated after projection off `I`,
whereas their lattice covolume uses projection off `M`. -/
theorem arthurInvTheta_mul_prod_div_covolume (h' : M ⊆ J)
    (hx : ∀ i ∈ J \ M, ξ ((span ℝ (b '' (I : Set ι)))ᗮ.starProjection (b i)) ≠ 0) :
    b.arthurInvTheta ξ I J * ((∏ i ∈ J \ M,
        ξ ((span ℝ (b '' (I : Set ι)))ᗮ.starProjection (b i))) /
      algebraMap ℝ K (covolume (span ℤ (Set.range (b.relativeBasis h'))))) =
        b.arthurInvTheta ξ I M := by
  by_cases hIJ : I ⊆ J
  case neg =>
    rw [IncidenceAlgebra.apply_eq_zero_of_not_le hIJ, zero_mul,
      IncidenceAlgebra.apply_eq_zero_of_not_le (fun hIM ↦ hIJ (hIM.trans h'))]
  have h : I ⊆ M := by
    intro i hi
    by_contra hiM
    have hmem : b i ∈ span ℝ (b '' (I : Set ι)) := subset_span (Set.mem_image_of_mem b hi)
    exact hx i (mem_sdiff.mpr ⟨hIJ hi, hiM⟩)
      (by rw [starProjection_orthogonal_apply_eq_zero hmem, map_zero])
  have hv : algebraMap ℝ K (covolume (span ℤ (Set.range (b.relativeBasis h')))) ≠ 0 :=
    (map_ne_zero _).mpr (covolume_ne_zero _ _)
  rw [arthurInvTheta_eq_div_prod _ _ (h.trans h'), arthurInvTheta_eq_div_prod _ _ h,
    ← covolume_relativeBasis_mul b h h', map_mul, ← prod_sdiff_mul_prod_sdiff h' h]
  rw [mul_comm (∏ i ∈ J \ M, _), mul_div_mul_comm, mul_assoc,
    div_mul_div_cancel₀ (prod_ne_zero_iff.mpr hx), div_self hv, mul_one]

/-- Duality inverts the lattice covolume in the reciprocal denominator. -/
theorem signedArthurInvHatTheta_eq_div_prod (h : I ⊆ J) :
    b.signedArthurInvHatTheta ξ I J =
      (-1) ^ #(J \ I) * ((algebraMap ℝ K (covolume (span ℤ (Set.range
        (b.relativeBasis h)))))⁻¹ / ∏ i, ξ (BilinForm.dualBasis (innerₗ _)
          nondegenerate_inner (b.relativeBasis h) i)) := by
  rw [signedArthurInvHatTheta_apply _ _ h, arthurTheta_eq_prod_div_covolume, inv_div,
    ← dual_span_basis, covolume_dual, map_inv₀]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply]

@[simp]
theorem arthurInvTheta_self (I : Finset ι) : b.arthurInvTheta ξ I I = 1 := by
  rw [arthurInvTheta_eq_div_prod _ _ (Subset.rfl : I ⊆ I)]
  simp

@[simp]
theorem signedArthurInvHatTheta_self (I : Finset ι) :
    b.signedArthurInvHatTheta ξ I I = 1 := by
  have : IsEmpty ↥(I \ I) := by rw [Finset.sdiff_self]; infer_instance
  rw [signedArthurInvHatTheta_eq_div_prod _ _ (Subset.rfl : I ⊆ I), Finset.prod_of_isEmpty]
  simp

/-- A coroot denominator is regular precisely off its relative coroot walls. -/
theorem arthurInvTheta_ne_zero_iff (h : I ⊆ J) :
    b.arthurInvTheta ξ I J ≠ 0 ↔
      ∀ i ∈ J \ I, ξ ((span ℝ (b '' (I : Set ι)))ᗮ.starProjection (b i)) ≠ 0 := by
  rw [arthurInvTheta_eq_div_prod _ _ h, div_ne_zero_iff, map_ne_zero, prod_ne_zero_iff,
    and_iff_right (covolume_ne_zero _ _)]

/-- The imaginary parameters regular on every relative coroot form a dense set.
The isometry embeds the coroot space in the full parameter space, allowing extra
central directions. -/
theorem dense_setOf_forall_arthurInvTheta_ne_zero [Fintype ι] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (e : E →ₗᵢ[ℝ] H) :
    Dense {x | ∀ I, b.arthurInvTheta (e.arthurImagFunctional x) I univ ≠ 0} := by
  let ι' := Σ I : Finset ι, ↥(univ \ I)
  let v := fun j : ι' ↦ e (b.relativeBasis (subset_univ j.1) j.2)
  have hn (j : ι') : _root_.innerSL ℝ (v j) ≠ 0 := by
    have hv : v j ≠ 0 := (map_ne_zero_iff e e.injective).mpr
      (by exact_mod_cast ((b.relativeBasis (subset_univ j.1)).ne_zero j.2))
    exact (map_ne_zero_iff (_root_.innerSL ℝ) (fun _ _ ↦ innerSL_inj.mp)).mpr hv
  refine (ContinuousLinearMap.dense_setOf_forall_apply_ne_zero hn).mono fun x hx I ↦ ?_
  rw [arthurInvTheta_ne_zero_iff _ _ (subset_univ I)]
  intro i hi
  have h := hx ⟨I, i, hi⟩
  simp only [v, innerSL_apply_apply, coe_relativeBasis_apply] at h
  simpa using h

/-- The singular walls of the signed dual reciprocal are the relative dual walls. -/
theorem signedArthurInvHatTheta_ne_zero_iff (h : I ⊆ J) :
    b.signedArthurInvHatTheta ξ I J ≠ 0 ↔
      ∀ i, ξ (BilinForm.dualBasis (innerₗ _) nondegenerate_inner (b.relativeBasis h) i) ≠ 0 := by
  rw [signedArthurInvHatTheta_apply _ _ h]
  simp [arthurTheta_eq_zero_iff]

-- Scale row i of the projected Gram matrix by the ratio of the dual and coroot factors.
private def arthurScaledGram (I : Finset ι) (y : ι → K) : Matrix ι ι K :=
  let p := fun i ↦ (span ℝ (b '' (I : Set ι)))ᗮ.starProjection (b i)
  Matrix.of fun i j ↦ (y i / ξ (p i)) * ((Matrix.gram ℝ p).map (algebraMap ℝ K)) i j

-- Clear the common factor in the convolution. The covolume for the bottom subinterval
-- then occurs twice, giving the Gram minor on precisely the new indices of M.
private theorem arthurInvTheta_mul_term (h₁ : I ⊆ M) (h₂ : M ⊆ J)
    (y : ι → K) (hprod : (∏ i, ξ (BilinForm.dualBasis (innerₗ _) nondegenerate_inner
      (b.relativeBasis h₂) i)) = ∏ i ∈ J \ M, y i)
    (hy : ∏ i ∈ J \ M, y i ≠ 0) :
    b.arthurInvTheta ξ I M * b.signedArthurInvHatTheta ξ M J *
        (algebraMap ℝ K (covolume (span ℤ (Set.range (b.relativeBasis (h₁.trans h₂))))) *
          ∏ i ∈ J \ I, y i) =
      (-1) ^ (#(J \ I) - #(M \ I)) * (b.arthurScaledGram ξ I y).principalMinor (M \ I) := by
  have hs : M \ I ⊆ J \ I := sdiff_subset_sdiff h₂ Subset.rfl
  have hd : (J \ I) \ (M \ I) = J \ M := sdiff_sdiff_sdiff_cancel_right h₁
  have hv : algebraMap ℝ K (covolume (span ℤ (Set.range (b.relativeBasis h₂)))) ≠ 0 :=
    (map_ne_zero _).mpr (covolume_ne_zero _ _)
  unfold arthurScaledGram
  rw [arthurInvTheta_eq_div_prod _ _ h₁, signedArthurInvHatTheta_eq_div_prod _ _ h₂,
    hprod, ← prod_sdiff (f := y) hs, ← card_sdiff_of_subset hs, hd,
    Matrix.principalMinor_mul_column, Matrix.principalMinor_map,
    ← covolume_relativeBasis_sq b h₁, ← covolume_relativeBasis_mul b h₁ h₂,
    map_mul, map_pow, prod_div_distrib]
  field_simp

-- The parameter on the relative coroots is the Gram matrix times the parameter
-- on the dual basis. After row scaling, this supplies a fixed vector.
omit [MeasurableSpace E] [BorelSpace E] in
private theorem arthurInvTheta_mulVec (h : I ⊆ J)
    (hx : ∀ i ∈ J \ I, ξ ((span ℝ (b '' (I : Set ι)))ᗮ.starProjection (b i)) ≠ 0)
    (y : ι → K) (hy : ∀ i : ↥(J \ I), y i.val =
      ξ (BilinForm.dualBasis (innerₗ _) nondegenerate_inner (b.relativeBasis h) i)) :
    let e : ↥(J \ I) → ι := Subtype.val
    ((b.arthurScaledGram ξ I y).submatrix e e).mulVec (y ∘ e) = y ∘ e := by
  intro e
  let p := fun i ↦ (span ℝ (b '' (I : Set ι)))ᗮ.starProjection (b i)
  funext i
  have hxy : ∑ j : ↥(J \ I), algebraMap ℝ K (Matrix.gram ℝ p i.val j.val) * y j.val =
      ξ (p i.val) := by
    have he := congrArg (ξ.comp (b.relativeSpan I J).subtype)
      (BilinForm.sum_apply_smul_dualBasis nondegenerate_inner (b.relativeBasis h)
        (b.relativeBasis h i))
    simpa only [map_sum, map_smul, LinearMap.comp_apply, Submodule.subtype_apply,
      Algebra.smul_def, innerₗ_apply_apply, Submodule.coe_inner, coe_relativeBasis_apply,
      Matrix.gram_apply, p, hy] using he
  simp only [arthurScaledGram, e, Function.comp_apply, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply, Matrix.of_apply, Matrix.map_apply, mul_assoc, ← Finset.mul_sum]
  rw [hxy]
  exact div_mul_cancel₀ _ (hx i.val i.property)

/-- **Arthur's denominator cancellation** on a single interval. Regularity is needed
only for the two bases of this interval. The two reciprocals include their respective
lattice covolumes. -/
theorem arthurInvTheta_mul_signedArthurInvHatTheta_apply (hx : b.arthurInvTheta ξ I J ≠ 0)
    (hy : b.signedArthurInvHatTheta ξ I J ≠ 0) :
    (b.arthurInvTheta ξ * b.signedArthurInvHatTheta ξ) I J = if I = J then 1 else 0 := by
  have h : I ⊆ J := IncidenceAlgebra.le_of_ne_zero hx
  by_cases he : I = J
  · subst J
    simp
  rw [ite_eq_right he]
  let y := Function.extend (Subtype.val : ↥(J \ I) → ι)
    (fun i ↦ ξ (BilinForm.dualBasis (innerₗ _) nondegenerate_inner (b.relativeBasis h) i)) 0
  have hy' (i : ↥(J \ I)) : y i.val =
      ξ (BilinForm.dualBasis (innerₗ _) nondegenerate_inner (b.relativeBasis h) i) :=
    Subtype.val_injective.extend_apply _ _ i
  have hy₀ (i : ι) (hi : i ∈ J \ I) : y i ≠ 0 := by
    rw [hy' ⟨i, hi⟩]
    exact (b.signedArthurInvHatTheta_ne_zero_iff ξ h).mp hy _
  let e : ↥(J \ I) → ι := Subtype.val
  have hv : algebraMap ℝ K (covolume (span ℤ (Set.range (b.relativeBasis h)))) ≠ 0 :=
    (map_ne_zero _).mpr (covolume_ne_zero _ _)
  apply mul_right_cancel₀ (mul_ne_zero hv (prod_ne_zero_iff.mpr hy₀))
  rw [zero_mul, IncidenceAlgebra.mul_apply, Finset.sum_mul]
  trans ((b.arthurScaledGram ξ I y).submatrix e e + (-1 : K) • 1).det
  · rw [Matrix.det_submatrix_add_smul_one_eq_sum_principalMinor]
    refine sum_bij' (fun M _ ↦ M \ I) (fun s _ ↦ I ∪ s) ?_ ?_ ?_ ?_ ?_
    · exact fun M hM ↦ mem_powerset.mpr (sdiff_subset_sdiff (mem_Icc.mp hM).2 Subset.rfl)
    · exact fun s hs ↦ mem_Icc.mpr ⟨subset_union_left,
        union_subset h ((mem_powerset.mp hs).trans sdiff_subset)⟩
    · exact fun M hM ↦ union_sdiff_of_subset (mem_Icc.mp hM).1
    · exact fun s hs ↦ union_sdiff_cancel_left (disjoint_sdiff.mono_right (mem_powerset.mp hs))
    · intro M hM
      obtain ⟨h₁, h₂⟩ := mem_Icc.mp hM
      refine b.arthurInvTheta_mul_term ξ h₁ h₂ y ?_ (prod_ne_zero_iff.mpr
        fun i hi ↦ hy₀ i (sdiff_subset_sdiff Subset.rfl h₁ hi))
      rw [← Finset.prod_coe_sort (J \ M)]
      refine prod_congr rfl fun i _ ↦ ?_
      have hi := sdiff_subset_sdiff (Subset.rfl : J ⊆ J) h₁ i.property
      rw [hy' ⟨i.val, hi⟩, b.coe_dualBasis_relativeBasis_eq h₂ h i.property hi]
  · refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨y ∘ e, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := sdiff_nonempty.mpr (mt (Subset.antisymm h) he)
      exact fun hz ↦ hy₀ i hi (congrFun hz ⟨i, hi⟩)
    · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        b.arthurInvTheta_mulVec ξ h ((b.arthurInvTheta_ne_zero_iff ξ h).mp hx) y hy']
      simp [e]

/-- Each relative dual vector lies on a rank-one interval ending at `J`. Thus regularity
of the dual denominator amounts to regularity of just these coroot denominators. -/
theorem signedArthurInvHatTheta_ne_zero_iff_forall_erase (h : I ⊆ J) :
    b.signedArthurInvHatTheta ξ I J ≠ 0 ↔
      ∀ i ∈ J \ I, b.arthurInvTheta ξ (J.erase i) J ≠ 0 := by
  rw [signedArthurInvHatTheta_ne_zero_iff _ _ h]
  simp only [Subtype.forall]
  refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  have hs := sdiff_erase_self (sdiff_subset hi)
  have hi' : i ∈ J \ J.erase i := by simp [hs]
  have h₁ := erase_subset i J
  have : Subsingleton ↥(J \ J.erase i) := by rw [hs]; infer_instance
  let j : ↥(J \ J.erase i) := ⟨i, hi'⟩
  have he := congrArg (ξ.comp (b.relativeSpan (J.erase i) J).subtype)
    (BilinForm.sum_apply_smul_dualBasis nondegenerate_inner (b.relativeBasis h₁)
      (b.relativeBasis h₁ j))
  rw [Fintype.sum_subsingleton _ j, map_smul, innerₗ_apply_apply] at he
  have hp := (real_inner_self_pos.mpr ((b.relativeBasis h₁).ne_zero j)).ne'
  rw [arthurInvTheta_ne_zero_iff _ _ h₁, hs]
  simp only [Finset.mem_singleton, forall_eq]
  rw [b.coe_dualBasis_relativeBasis_eq h h₁ hi hi', ← b.coe_relativeBasis_apply h₁ j]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at he
  rw [← he, smul_ne_zero_iff, and_iff_right hp]

/-- Invert the triangular relations on the interval `[I, J]`. It suffices to avoid
the coroot walls of the intervals ending at `J`, since these include the dual walls
of every subinterval. The values can lie in any module over the coefficient field. -/
theorem eq_sum_signedArthurInvHatTheta_smul {V : Type*} [AddCommMonoid V] [Module K V]
    {f g : Finset ι → V} (h : I ⊆ J)
    (hx : ∀ M ∈ Icc I J, b.arthurInvTheta ξ M J ≠ 0)
    (he : ∀ M ∈ Icc I J, f M = ∑ L ∈ Icc M J, b.arthurInvTheta ξ M L • g L) :
    g I = ∑ M ∈ Icc I J, b.signedArthurInvHatTheta ξ I M • f M := by
  -- Convolve with the signed dual reciprocals, then use the unit diagonal to
  -- identify the resulting column with g, starting at the top of the interval.
  let F : IncidenceAlgebra V (Finset ι) :=
    ⟨fun L N ↦ if L ⊆ N then f L else 0, fun _ _ hLN ↦ ite_eq_right hLN⟩
  let r := b.signedArthurInvHatTheta ξ • F
  have hr (M : Finset ι) : r M J = ∑ L ∈ Icc M J, b.signedArthurInvHatTheta ξ M L • f L := by
    rw [IncidenceAlgebra.smul_apply]
    exact sum_congr rfl fun L hL ↦ by simp [F, (mem_Icc.mp hL).2]
  rw [← hr]
  refine strongDownwardInductionOn (p := fun M ↦ M ⊆ J → I ⊆ M → g M = r M J)
    I ?_ (card_le_card h) h Subset.rfl
  intro M ih _ hMJ hIM
  have hn (L N : Finset ι) (hML : M ⊆ L) (hLN : L ⊆ N) (hNJ : N ⊆ J) :
      b.arthurInvTheta ξ L N ≠ 0 :=
    (b.arthurInvTheta_ne_zero_iff ξ hLN).mpr fun i hi ↦
      (b.arthurInvTheta_ne_zero_iff ξ (hLN.trans hNJ)).mp
        (hx L (mem_Icc.mpr ⟨hIM.trans hML, hLN.trans hNJ⟩)) i
          (sdiff_subset_sdiff hNJ Subset.rfl hi)
  have hu : (b.arthurInvTheta ξ • r) M J = f M := by
    rw [← smul_assoc, IncidenceAlgebra.smul_apply]
    refine (sum_eq_single_of_mem M (mem_Icc.mpr ⟨le_rfl, hMJ⟩) ?_).trans ?_
    · intro L hL hne
      obtain ⟨hML, hLJ⟩ := mem_Icc.mp hL
      have hy := (b.signedArthurInvHatTheta_ne_zero_iff_forall_erase ξ hML).mpr
        fun i hi ↦ hn _ _ (subset_erase.mpr ⟨hML, (mem_sdiff.mp hi).2⟩) (erase_subset i L) hLJ
      rw [smul_eq_mul, b.arthurInvTheta_mul_signedArthurInvHatTheta_apply ξ
        (hn M L Subset.rfl hML hLJ) hy, ite_eq_right (Ne.symm hne), zero_smul]
    · simp [F, hMJ]
  let := Module.addCommMonoidToAddCommGroup K (M := V)
  rw [he M (mem_Icc.mpr ⟨hIM, hMJ⟩), IncidenceAlgebra.smul_apply,
    sum_eq_sum_iff_single (mem_Icc.mpr ⟨le_rfl, hMJ⟩) ?_] at hu
  · simpa only [arthurInvTheta_self, one_smul] using hu.symm
  intro L hL hne
  obtain ⟨hML, hLJ⟩ := mem_Icc.mp hL
  rw [ih (card_le_card hLJ) (lt_of_le_of_ne hML (Ne.symm hne)) hLJ (hIM.trans hML)]

/-- **Arthur's inversion identity** for a parameter regular on all relative coroots. -/
theorem arthurInvTheta_mul_signedArthurInvHatTheta
    (hξ : ∀ I J, I ⊆ J → b.arthurInvTheta ξ I J ≠ 0) :
    b.arthurInvTheta ξ * b.signedArthurInvHatTheta ξ = 1 := by
  ext I J h
  rw [IncidenceAlgebra.one_apply]
  exact b.arthurInvTheta_mul_signedArthurInvHatTheta_apply ξ (hξ I J h)
    ((b.signedArthurInvHatTheta_ne_zero_iff_forall_erase ξ h).mpr
      fun i _ ↦ hξ _ _ (erase_subset i J))

/-- The reverse inversion, with the dual denominator and sign on the lower interval. -/
theorem signedArthurInvHatTheta_mul_arthurInvTheta
    (hξ : ∀ I J, I ⊆ J → b.arthurInvTheta ξ I J ≠ 0) :
    b.signedArthurInvHatTheta ξ * b.arthurInvTheta ξ = 1 := by
  have hreg := (b.arthurInvTheta ξ).isLeftRegular_of_forall_isLeftRegular
    (fun I ↦ by rw [arthurInvTheta_self]; exact isRegular_one.left)
  exact hreg.mul_eq_one_symm (b.arthurInvTheta_mul_signedArthurInvHatTheta ξ hξ)

end Module.Basis
