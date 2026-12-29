/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Finset.NoncommProd
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.InnerProductSpace.Spectral.Commuting
import TauCeti.Analysis.Matrix.Eigenvalues.EigenspaceProjection
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Common kernels and spectral gaps of commuting positive semidefinite matrices

For a Hermitian matrix `A` over `𝕜 = ℝ` or `ℂ`, the spectral projector
`P_A = cfc (Set.indicator {0} (1 : ℝ → ℝ)) A` is the orthogonal projection onto `ker A`
(`Matrix.IsHermitian.range_mulVecLin_cfc_indicator_zero`). A positive semidefinite matrix `A`
satisfies the quadratic gap condition `A² ≥ γ A` exactly when its spectrum lies in `{0} ∪ [γ, ∞)`
(`Matrix.PosSemidef.posSemidef_mul_self_sub_smul_iff_spectrum_subset`), equivalently when
`γ (1 - P_A) ≤ A` in the Loewner order
(`Matrix.PosSemidef.posSemidef_mul_self_sub_smul_iff_smul_one_sub_le`).

For a finite pairwise commuting family of star projections `P i` (`i ∈ s`), their ordered product
`Finset.noncommProd s P hC` is again a star projection onto the intersection of their ranges
(`Matrix.isStarProjection_noncommProd`, `Matrix.range_mulVecLin_noncommProd`). Shrinking the index
set increases the product in the Loewner order (`Matrix.noncommProd_le_noncommProd_of_subset`),
and its complementary projection obeys the union bound
`1 - ∏ i ∈ s, P i ≤ ∑ i ∈ s, (1 - P i)` (`Matrix.one_sub_noncommProd_le_sum_one_sub`).

For a finite family of positive semidefinite matrices `G i` (`i ∈ s`), the kernel of `∑ i ∈ s, G i`
is the common kernel of the terms (`Matrix.ker_mulVecLin_sum_of_posSemidef`). If each term satisfies
`G i ^ 2 ≥ γ • G i`, then `∑ i ∈ s, G i ≥ γ • ∑ i ∈ s, (1 - P_(G i))`, with no commutativity
needed. When the terms pairwise commute, they share an orthonormal eigenbasis
(`Matrix.IsHermitian.exists_orthonormalBasis_toEuclideanLin_apply_eq_smul_of_pairwise_commute`),
the kernel projector of the sum is the product `∏ i ∈ s, P_(G i)`
(`Matrix.cfc_indicator_zero_sum_eq_noncommProd`), and the sum inherits the gap
`γ (1 - ∏ i ∈ s, P_(G i)) ≤ ∑ i ∈ s, G i` and spectrum in `{0} ∪ [γ, ∞)`
(`Matrix.spectrum_sum_subset_zero_union_Ici`). When the terms are commuting star projections, the
spectrum of their sum consists of natural numbers at most `#s`
(`Matrix.spectrum_sum_subset_natCast_of_isStarProjection`).

## References

* S. Bravyi, M. B. Hastings, S. Michalakis, *Topological quantum order: stability under local
  perturbations*, [arXiv:1001.0344v1](https://arxiv.org/abs/1001.0344v1), §2.1, (2.1)–(2.3),
  pp. 7–8.
-/

public section

noncomputable section

open scoped ComplexOrder MatrixOrder

open Function

namespace Matrix

section StarProjection

variable {n R : Type*} [Fintype n]

/-- A vector is fixed by an idempotent matrix iff it lies in the range of `mulVecLin`. -/
theorem _root_.IsIdempotentElem.mulVec_eq_self_iff_exists_mulVec [Semiring R]
    {P : Matrix n n R} (hP : IsIdempotentElem P) (v : n → R) :
    P *ᵥ v = v ↔ ∃ w, P *ᵥ w = v :=
  ⟨fun h => ⟨v, h⟩, fun ⟨w, hw⟩ => by rw [← hw, mulVec_mulVec, hP.eq]⟩

/-- Two star projection matrices with the same fixed-point vectors are equal. -/
theorem eq_of_isStarProjection_of_forall_mulVec_eq_self_iff [Semiring R] [StarRing R]
    {P Q : Matrix n n R} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (h : ∀ v, P *ᵥ v = v ↔ Q *ᵥ v = v) : P = Q := by
  have hmul : ∀ {A B : Matrix n n R}, IsStarProjection B →
      (∀ v, B *ᵥ v = v → A *ᵥ v = v) → A * B = B := fun {A B} hB hBA => by
    ext i j
    have hv := hBA (fun k => B k j) (by
      ext k
      have := congrFun (congrFun hB.isIdempotentElem.eq k) j
      simpa only [Matrix.mul_apply, mulVec, dotProduct] using this)
    have := congrFun hv i
    simpa only [Matrix.mul_apply, mulVec, dotProduct] using this
  have hPQ : P * Q = Q := hmul hQ fun v hv => (h v).2 hv
  have hQP : Q * P = P := hmul hP fun v hv => (h v).1 hv
  have hstar := congrArg conjTranspose hPQ
  rw [conjTranspose_mul, ← star_eq_conjTranspose P, ← star_eq_conjTranspose Q,
    hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] at hstar
  exact hQP.symm.trans hstar

/-- Two star projection matrices whose `mulVecLin` ranges agree are equal. -/
theorem eq_of_isStarProjection_of_range_mulVecLin_eq [CommSemiring R] [StarRing R]
    {P Q : Matrix n n R} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (h : LinearMap.range P.mulVecLin = LinearMap.range Q.mulVecLin) : P = Q :=
  eq_of_isStarProjection_of_forall_mulVec_eq_self_iff hP hQ fun v => by
    rw [hP.isIdempotentElem.mulVec_eq_self_iff_exists_mulVec,
      hQ.isIdempotentElem.mulVec_eq_self_iff_exists_mulVec]
    simpa [LinearMap.mem_range] using SetLike.ext_iff.1 h v

end StarProjection

section KernelProjector

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

/-- A Hermitian matrix annihilates its zero-eigenspace projector on the left. -/
theorem IsHermitian.mul_cfc_indicator_zero (hA : A.IsHermitian) :
    A * cfc (Set.indicator {0} (1 : ℝ → ℝ)) A = 0 := by
  rw [← hA.eigenspaceProjection_eq_cfc_indicator 0, hA.mul_eigenspaceProjection 0,
    RCLike.ofReal_zero, zero_smul]

/-- A Hermitian matrix annihilates its zero-eigenspace projector on the right. -/
theorem IsHermitian.cfc_indicator_zero_mul (hA : A.IsHermitian) :
    cfc (Set.indicator {0} (1 : ℝ → ℝ)) A * A = 0 := by
  rw [← hA.eigenspaceProjection_eq_cfc_indicator 0, hA.eigenspaceProjection_mul 0,
    RCLike.ofReal_zero, zero_smul]

/-- A vector is fixed by the zero-eigenspace projector of a Hermitian matrix iff it lies in the
kernel of that matrix. -/
theorem IsHermitian.mulVec_cfc_indicator_zero_eq_self_iff (hA : A.IsHermitian) (v : n → 𝕜) :
    cfc (Set.indicator {0} (1 : ℝ → ℝ)) A *ᵥ v = v ↔ A *ᵥ v = 0 := by
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · rw [← hv, mulVec_mulVec, hA.mul_cfc_indicator_zero, zero_mulVec]
  · have hsum : A *ᵥ v = 0 := hv
    have hvE : toEuclideanLin (cfc (Set.indicator {0} (1 : ℝ → ℝ)) A) (WithLp.toLp 2 v) =
        WithLp.toLp 2 v := by
      rw [hA.toEuclideanLin_cfc_indicator, Module.End.pointSpectralSubspace_singleton,
        ContinuousLinearMap.coe_coe]
      refine Submodule.starProjection_eq_self_iff.2 ?_
      rw [Module.End.mem_eigenspace_iff, RCLike.ofReal_zero, zero_smul, toLpLin_toLp,
        hsum, WithLp.toLp_zero]
    simpa [toLpLin_toLp] using congrArg WithLp.ofLp hvE

/-- The range of the zero-eigenspace projector of a Hermitian matrix is its kernel. -/
theorem IsHermitian.range_mulVecLin_cfc_indicator_zero (hA : A.IsHermitian) :
    LinearMap.range (cfc (Set.indicator {0} (1 : ℝ → ℝ)) A).mulVecLin =
      LinearMap.ker A.mulVecLin := by
  ext v
  have hP := TauCeti.isStarProjection_cfc_indicator A ({0} : Set ℝ)
  simp only [LinearMap.mem_range, mulVecLin_apply, LinearMap.mem_ker]
  rw [← hP.isIdempotentElem.mulVec_eq_self_iff_exists_mulVec,
    hA.mulVec_cfc_indicator_zero_eq_self_iff]

/-- For a star projection `P`, the zero-eigenspace projector is `1 - P`. -/
theorem _root_.IsStarProjection.cfc_indicator_zero_eq_one_sub {P : Matrix n n 𝕜}
    (hP : IsStarProjection P) :
    cfc (Set.indicator {0} (1 : ℝ → ℝ)) P = 1 - P :=
  eq_of_isStarProjection_of_forall_mulVec_eq_self_iff
    (TauCeti.isStarProjection_cfc_indicator P ({0} : Set ℝ)) hP.one_sub fun v => by
    rw [hP.isSelfAdjoint.isHermitian.mulVec_cfc_indicator_zero_eq_self_iff,
      sub_mulVec, one_mulVec, sub_eq_self]

/-- The zero-eigenspace projector of a Hermitian matrix is nonzero iff `0` lies in its real
spectrum. -/
theorem IsHermitian.cfc_indicator_zero_ne_zero_iff_zero_mem_spectrum (hA : A.IsHermitian) :
    cfc (Set.indicator {0} (1 : ℝ → ℝ)) A ≠ 0 ↔ (0 : ℝ) ∈ spectrum ℝ A := by
  refine ⟨fun hne => ?_, fun h0 hzero => ?_⟩
  · by_contra h0
    apply hne
    rw [← hA.eigenspaceProjection_eq_cfc_indicator 0,
      hA.eigenspaceProjection_eq_zero_of_notMem_spectrum h0]
  · rw [hA.spectrum_real_eq_range_eigenvalues] at h0
    obtain ⟨i, hi⟩ := h0
    have hv : hA.eigenvectorBasis i ≠ 0 := hA.eigenvectorBasis.toBasis.ne_zero i
    apply hv
    have hmul : cfc (Set.indicator {0} (1 : ℝ → ℝ)) A *ᵥ ⇑(hA.eigenvectorBasis i) =
        ⇑(hA.eigenvectorBasis i) :=
      (hA.mulVec_cfc_indicator_zero_eq_self_iff _).2 (by
        rw [hA.mulVec_eigenvectorBasis, hi, zero_smul])
    rw [hzero, zero_mulVec] at hmul
    exact WithLp.ofLp_injective 2 (by simpa using hmul.symm)

/-- A Hermitian matrix is positive semidefinite iff its real spectrum lies in `[0, ∞)`. -/
private theorem IsHermitian.posSemidef_iff_spectrum_real_subset_Ici (hH : A.IsHermitian) :
    A.PosSemidef ↔ spectrum ℝ A ⊆ Set.Ici 0 := by
  rw [posSemidef_iff_isHermitian_and_spectrum_nonneg (𝕜 := 𝕜), and_iff_right hH]
  refine ⟨fun h x hx => ?_, fun h z hz => ?_⟩
  · have : (x : 𝕜) ∈ spectrum 𝕜 A := by
      rwa [← RCLike.algebraMap_eq_ofReal, spectrum.algebraMap_mem_iff]
    exact RCLike.ofReal_nonneg.1 (h this)
  · rw [hH.spectrum_eq_image_range] at hz
    obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hz
    exact RCLike.ofReal_nonneg.2 (h (hH.eigenvalues_mem_spectrum_real i))

/-- A positive semidefinite matrix satisfies `A² ≥ γ A` iff its real spectrum lies in
`{0} ∪ [γ, ∞)`. -/
theorem PosSemidef.posSemidef_mul_self_sub_smul_iff_spectrum_subset (hA : A.PosSemidef) (γ : ℝ) :
    (A * A - γ • A).PosSemidef ↔ spectrum ℝ A ⊆ {0} ∪ Set.Ici γ := by
  have hcont : ContinuousOn (fun x : ℝ => x) (spectrum ℝ A) := continuousOn_id
  have hc : cfc (fun x : ℝ => x * x - γ * x) A = A * A - γ • A := by
    rw [cfc_sub (fun x => x * x) (fun x => γ * x) A (hcont.mul hcont)
        (continuousOn_const.mul hcont),
      cfc_mul (fun x => x) (fun x => x) A hcont hcont,
      cfc_const_mul γ (fun x => x) A hcont, cfc_id' ℝ A hA.1.isSelfAdjoint]
  have hspec : spectrum ℝ (A * A - γ • A) = (fun x : ℝ => x * x - γ * x) '' spectrum ℝ A := by
    rw [← hc, cfc_map_spectrum (fun x : ℝ => x * x - γ * x) A hA.1.isSelfAdjoint
      (A.finite_real_spectrum.continuousOn _)]
  have hH : (A * A - γ • A).IsHermitian := by
    rw [← hc]
    exact (cfc_predicate (fun x : ℝ => x * x - γ * x) A).isHermitian
  rw [hH.posSemidef_iff_spectrum_real_subset_Ici, hspec, Set.image_subset_iff]
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have hnn : 0 ≤ x * x - γ * x := h hx
    have hx0 : 0 ≤ x := hA.1.posSemidef_iff_spectrum_real_subset_Ici.1 hA hx
    rcases eq_or_lt_of_le hx0 with rfl | hxpos
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_Ici.2 (by nlinarith))
  · rcases h hx with rfl | hγ
    · simp [Set.mem_Ici]
    · have hx0 : 0 ≤ x := hA.1.posSemidef_iff_spectrum_real_subset_Ici.1 hA hx
      exact Set.mem_Ici.2 (by nlinarith [Set.mem_Ici.1 hγ])

/-- A positive semidefinite matrix satisfies `A² ≥ γ A` iff `γ (1 - P_A) ≤ A`, where `P_A` is
the zero-eigenspace projector of `A`. -/
theorem PosSemidef.posSemidef_mul_self_sub_smul_iff_smul_one_sub_le (hA : A.PosSemidef) (γ : ℝ) :
    (A * A - γ • A).PosSemidef ↔
      γ • (1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) A) ≤ A := by
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn f
  have hc : cfc (fun x : ℝ => x - γ * (1 - Set.indicator {0} (1 : ℝ → ℝ) x)) A =
      A - γ • (1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) A) := by
    rw [cfc_sub (fun x => x) (fun x => γ * (1 - Set.indicator {0} (1 : ℝ → ℝ) x)) A
        (hcont _) (hcont _),
      cfc_const_mul γ (fun x => 1 - Set.indicator {0} (1 : ℝ → ℝ) x) A (hcont _),
      cfc_sub (fun _ => (1 : ℝ)) (Set.indicator {0} (1 : ℝ → ℝ)) A (hcont _) (hcont _),
      cfc_const_one ℝ A hA.1.isSelfAdjoint, cfc_id' ℝ A hA.1.isSelfAdjoint]
  have hspec : spectrum ℝ (A - γ • (1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) A)) =
      (fun x : ℝ => x - γ * (1 - Set.indicator {0} (1 : ℝ → ℝ) x)) '' spectrum ℝ A := by
    rw [← hc, cfc_map_spectrum _ A hA.1.isSelfAdjoint (hcont _)]
  have hH : (A - γ • (1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) A)).IsHermitian := by
    rw [← hc]
    exact (cfc_predicate (fun x : ℝ => x - γ * (1 - Set.indicator {0} (1 : ℝ → ℝ) x))
      A).isHermitian
  rw [hA.posSemidef_mul_self_sub_smul_iff_spectrum_subset, le_iff,
    hH.posSemidef_iff_spectrum_real_subset_Ici, hspec, Set.image_subset_iff]
  refine forall₂_congr fun x _ => ?_
  by_cases hx : x = 0 <;> simp [hx, Set.mem_Ici]

end KernelProjector

section CommutingProjections

variable {n ι 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- A finite product of pairwise commuting star projection matrices is a star projection. -/
theorem isStarProjection_noncommProd (s : Finset ι) (P : ι → Matrix n n 𝕜)
    (hP : ∀ i ∈ s, IsStarProjection (P i))
    (hC : (s : Set ι).Pairwise (Commute on P)) :
    IsStarProjection (s.noncommProd P hC) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    refine (hP a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))
        (hC.mono (by simp [Set.subset_insert]))) ?_
    exact Finset.noncommProd_commute s P _ (P a) fun i hi =>
      hC (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (by rintro rfl; exact ha hi)

/-- Left absorption of a factor in a finite product of pairwise commuting star projections. -/
theorem mul_noncommProd_of_mem (s : Finset ι) (P : ι → Matrix n n 𝕜)
    (hP : ∀ i ∈ s, IsStarProjection (P i))
    (hC : (s : Set ι).Pairwise (Commute on P)) {i : ι} (hi : i ∈ s) :
    P i * s.noncommProd P hC = s.noncommProd P hC := by
  classical
  rw [← Finset.mul_noncommProd_erase s hi P hC, ← mul_assoc, (hP i hi).isIdempotentElem.eq]

/-- Right absorption of a factor in a finite product of pairwise commuting star projections. -/
theorem noncommProd_mul_of_mem (s : Finset ι) (P : ι → Matrix n n 𝕜)
    (hP : ∀ i ∈ s, IsStarProjection (P i))
    (hC : (s : Set ι).Pairwise (Commute on P)) {i : ι} (hi : i ∈ s) :
    s.noncommProd P hC * P i = s.noncommProd P hC := by
  have hcomm : Commute (P i) (s.noncommProd P hC) :=
    Finset.noncommProd_commute s P hC (P i) fun j hj => by
      by_cases hij : i = j
      · subst hij; exact Commute.refl _
      · exact hC hi hj hij
  rw [← hcomm.eq, mul_noncommProd_of_mem s P hP hC hi]

/-- Multiplying a product of commuting star projections by a subproduct leaves the larger product
unchanged. -/
theorem noncommProd_mul_noncommProd_of_subset {s t : Finset ι} (ht : t ⊆ s)
    (P : ι → Matrix n n 𝕜) (hP : ∀ i ∈ s, IsStarProjection (P i))
    (hC : (s : Set ι).Pairwise (Commute on P)) :
    s.noncommProd P hC * t.noncommProd P (hC.mono (Finset.coe_subset.2 ht)) =
      s.noncommProd P hC := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ← mul_assoc,
      noncommProd_mul_of_mem s P hP hC (ht (Finset.mem_insert_self a t)),
      ih ((Finset.subset_insert a t).trans ht)]

/-- A product of commuting star projections over a larger index set is smaller in the Loewner
order than the product over a subset. -/
theorem noncommProd_le_noncommProd_of_subset {s t : Finset ι} (ht : t ⊆ s)
    (P : ι → Matrix n n 𝕜) (hP : ∀ i ∈ s, IsStarProjection (P i))
    (hC : (s : Set ι).Pairwise (Commute on P)) :
    s.noncommProd P hC ≤ t.noncommProd P (hC.mono (Finset.coe_subset.2 ht)) := by
  rw [le_iff]
  exact nonneg_iff_posSemidef.1 ((isStarProjection_noncommProd s P hP hC).sub_of_mul_eq_left
    (isStarProjection_noncommProd t P (fun i hi => hP i (ht hi))
      (hC.mono (Finset.coe_subset.2 ht)))
    (noncommProd_mul_noncommProd_of_subset ht P hP hC)).nonneg

/-- A vector is fixed by a product of pairwise commuting star projections iff it is fixed by every
factor. -/
theorem noncommProd_mulVec_eq_self_iff (s : Finset ι) (P : ι → Matrix n n 𝕜)
    (hP : ∀ i ∈ s, IsStarProjection (P i))
    (hC : (s : Set ι).Pairwise (Commute on P)) (v : n → 𝕜) :
    s.noncommProd P hC *ᵥ v = v ↔ ∀ i ∈ s, P i *ᵥ v = v := by
  refine ⟨fun hv i hi => ?_, fun hv => ?_⟩
  · rw [← hv, mulVec_mulVec, mul_noncommProd_of_mem s P hP hC hi]
  · classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ← mulVec_mulVec,
        ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))
          (hC.mono (by simp [Set.subset_insert]))
          (fun i hi => hv i (Finset.mem_insert_of_mem hi)),
        hv a (Finset.mem_insert_self a s)]

/-- The range of a product of pairwise commuting star projections is the intersection of the
ranges of the factors. -/
theorem range_mulVecLin_noncommProd (s : Finset ι) (P : ι → Matrix n n 𝕜)
    (hP : ∀ i ∈ s, IsStarProjection (P i))
    (hC : (s : Set ι).Pairwise (Commute on P)) :
    LinearMap.range (s.noncommProd P hC).mulVecLin =
      ⨅ i ∈ s, LinearMap.range (P i).mulVecLin := by
  ext v
  simp only [LinearMap.mem_range, mulVecLin_apply, Submodule.mem_iInf]
  rw [← (isStarProjection_noncommProd s P hP hC).isIdempotentElem.mulVec_eq_self_iff_exists_mulVec,
    noncommProd_mulVec_eq_self_iff s P hP hC]
  exact forall₂_congr fun i hi => (hP i hi).isIdempotentElem.mulVec_eq_self_iff_exists_mulVec v

/-- Union bound for complementary projections: for pairwise commuting star projections `P i`,
`1 - ∏ i ∈ s, P i ≤ ∑ i ∈ s, (1 - P i)` in the Loewner order. -/
theorem one_sub_noncommProd_le_sum_one_sub (s : Finset ι) (P : ι → Matrix n n 𝕜)
    (hP : ∀ i ∈ s, IsStarProjection (P i))
    (hC : (s : Set ι).Pairwise (Commute on P)) :
    1 - s.noncommProd P hC ≤ ∑ i ∈ s, (1 - P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.sum_insert ha]
    set Q := P a
    set R := s.noncommProd P (hC.mono (by simp [Set.subset_insert]))
    have hQ : IsStarProjection Q := hP a (Finset.mem_insert_self a s)
    have hR : IsStarProjection R := isStarProjection_noncommProd s P
      (fun i hi => hP i (Finset.mem_insert_of_mem hi))
      (hC.mono (by simp [Set.subset_insert]))
    have hQR : Commute Q R := Finset.noncommProd_commute s P _ Q fun i hi =>
      hC (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (by rintro rfl; exact ha hi)
    have hstep : 1 - Q * R ≤ (1 - Q) + (1 - R) := by
      rw [le_iff]
      have heq : (1 - Q) + (1 - R) - (1 - Q * R) = (1 - Q) * (1 - R) := by
        simp only [sub_mul, mul_sub, one_mul, mul_one]
        abel
      rw [heq]
      have hcomm' : Commute (1 - Q) (1 - R) := (Commute.one_left (1 - R)).sub_left
        ((Commute.one_right Q).sub_right hQR)
      exact nonneg_iff_posSemidef.1 (hQ.one_sub.mul hR.one_sub hcomm').nonneg
    exact hstep.trans (add_le_add_right (ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))
      (hC.mono (by simp [Set.subset_insert]))) _)

end CommutingProjections

section CommutingPosSemidef

variable {n ι 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- A pairwise commuting family of Hermitian matrices admits a common orthonormal eigenbasis with
real eigenvalues. -/
theorem IsHermitian.exists_orthonormalBasis_toEuclideanLin_apply_eq_smul_of_pairwise_commute
    {G : ι → Matrix n n 𝕜} (hG : ∀ i, (G i).IsHermitian)
    (hC : Pairwise (Commute on G)) :
    ∃ (e : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (lam : ι → n → ℝ),
      ∀ i j, toEuclideanLin (G i) (e j) = (lam i j : 𝕜) • e j := by
  let T (i : ι) : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n := toEuclideanLin (G i)
  have hs (i : ι) : (T i).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (hG i)
  have hc : Pairwise (Commute on T) := fun i j hij =>
    (hC hij).map (Matrix.toLpLinAlgEquiv 2)
  obtain ⟨e, d, he⟩ :=
    LinearMap.IsSymmetric.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute
      hs hc finrank_euclideanSpace.symm
  have hre (i j) : ((RCLike.re (d i j) : ℝ) : 𝕜) = d i j :=
    RCLike.conj_eq_iff_re.mp <| (hs i).conj_eigenvalue_eq_self <|
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (he i j), e.toBasis.ne_zero j⟩
  exact ⟨e, fun i j => RCLike.re (d i j), fun i j => by rw [hre]; exact he i j⟩

/-- If a Hermitian matrix is diagonalized by an orthonormal basis with real eigenvalues `d j`,
then its real spectrum is contained in the range of `d`. -/
theorem IsHermitian.spectrum_real_subset_range_of_orthonormalBasis {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (e : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (d : n → ℝ)
    (he : ∀ j, toEuclideanLin A (e j) = (d j : 𝕜) • e j) :
    spectrum ℝ A ⊆ Set.range d := by
  intro lam hlam
  rw [hA.spectrum_real_eq_range_eigenvalues] at hlam
  obtain ⟨idx, rfl⟩ := hlam
  have hex : ∃ j : n, inner 𝕜 (e j) (hA.eigenvectorBasis idx) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hA.eigenvectorBasis.toBasis.ne_zero idx <|
      (e.sum_repr' (hA.eigenvectorBasis idx)).symm.trans
        (Finset.sum_eq_zero fun j _ => by simp [hall j])
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, ?_⟩
  have hsym := isSymmetric_toEuclideanLin_iff.mpr hA (e j) (hA.eigenvectorBasis idx)
  rw [he j, inner_smul_left, hA.toEuclideanLin_eigenvectorBasis,
    inner_smul_right, RCLike.conj_ofReal] at hsym
  have : (d j : 𝕜) = (hA.eigenvalues idx : 𝕜) := mul_right_cancel₀ hj hsym
  exact_mod_cast this

omit [DecidableEq n] in
/-- A vector lies in the kernel of a sum of positive semidefinite matrices iff it lies in the
kernel of each summand. -/
theorem sum_mulVec_eq_zero_iff_of_posSemidef (s : Finset ι) {G : ι → Matrix n n 𝕜}
    (hG : ∀ i ∈ s, (G i).PosSemidef) (v : n → 𝕜) :
    (∑ i ∈ s, G i) *ᵥ v = 0 ↔ ∀ i ∈ s, G i *ᵥ v = 0 := by
  classical
  refine ⟨fun h => ?_, fun h => by
    rw [sum_mulVec]
    exact Finset.sum_eq_zero h⟩
  have hsum : ∑ i ∈ s, RCLike.re (star v ⬝ᵥ G i *ᵥ v) = 0 := by
    have h0 : RCLike.re (star v ⬝ᵥ (∑ i ∈ s, G i) *ᵥ v) = 0 := by
      simp [h]
    simpa [sum_mulVec, dotProduct_sum, map_sum] using h0
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
    (hG i hi).re_dotProduct_nonneg v).1 hsum
  intro i hi
  have hre0 : RCLike.re (star v ⬝ᵥ G i *ᵥ v) = 0 := hzero i hi
  have him0 : RCLike.im (star v ⬝ᵥ G i *ᵥ v) = 0 :=
    (RCLike.nonneg_iff.1 ((hG i hi).dotProduct_mulVec_nonneg v)).2
  have hdot : star v ⬝ᵥ G i *ᵥ v = 0 :=
    RCLike.ext (by simpa using hre0) (by simpa using him0)
  exact (hG i hi).dotProduct_mulVec_zero_iff.1 hdot

omit [DecidableEq n] in
/-- The kernel of a sum of positive semidefinite matrices is the intersection of the kernels of
its summands. -/
theorem ker_mulVecLin_sum_of_posSemidef (s : Finset ι) {G : ι → Matrix n n 𝕜}
    (hG : ∀ i ∈ s, (G i).PosSemidef) :
    LinearMap.ker (∑ i ∈ s, G i).mulVecLin = ⨅ i ∈ s, LinearMap.ker (G i).mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_iInf]
  exact sum_mulVec_eq_zero_iff_of_posSemidef s hG v

/-- The zero-eigenspace projectors of pairwise commuting Hermitian matrices pairwise commute. -/
theorem pairwise_commute_cfc_indicator_zero (s : Finset ι) {G : ι → Matrix n n 𝕜}
    (hC : (s : Set ι).Pairwise (Commute on G)) :
    (s : Set ι).Pairwise (Commute on fun i => cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i)) := by
  intro i hi j hj hij
  exact (((hC hi hj hij).cfc_real _).symm.cfc_real _).symm

/-- The zero-eigenspace projector of a sum of pairwise commuting positive semidefinite matrices
is the product of the zero-eigenspace projectors of its summands. -/
theorem cfc_indicator_zero_sum_eq_noncommProd (s : Finset ι) {G : ι → Matrix n n 𝕜}
    (hG : ∀ i ∈ s, (G i).PosSemidef) (hC : (s : Set ι).Pairwise (Commute on G)) :
    cfc (Set.indicator {0} (1 : ℝ → ℝ)) (∑ i ∈ s, G i) =
      s.noncommProd (fun i => cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i))
        (pairwise_commute_cfc_indicator_zero s hC) := by
  have hS : (∑ i ∈ s, G i).PosSemidef := posSemidef_sum s hG
  have hP : ∀ i ∈ s, IsStarProjection (cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i)) :=
    fun i _ => TauCeti.isStarProjection_cfc_indicator (G i) _
  refine eq_of_isStarProjection_of_forall_mulVec_eq_self_iff
    (TauCeti.isStarProjection_cfc_indicator _ _)
    (isStarProjection_noncommProd s _ hP (pairwise_commute_cfc_indicator_zero s hC))
    fun v => ?_
  rw [hS.1.mulVec_cfc_indicator_zero_eq_self_iff,
    noncommProd_mulVec_eq_self_iff s _ hP (pairwise_commute_cfc_indicator_zero s hC),
    sum_mulVec_eq_zero_iff_of_posSemidef s hG]
  exact forall₂_congr fun i hi => (hG i hi).1.mulVec_cfc_indicator_zero_eq_self_iff v |>.symm

/-- Lower bound by the sum of excited-state projectors: if each positive semidefinite term `G i`
satisfies `G i ^ 2 ≥ γ • G i`, then `γ • ∑ i ∈ s, (1 - P_(G i)) ≤ ∑ i ∈ s, G i`. -/
theorem smul_sum_one_sub_cfc_indicator_zero_le_sum (s : Finset ι)
    {G : ι → Matrix n n 𝕜} {γ : ℝ} (hG : ∀ i ∈ s, (G i).PosSemidef)
    (hgap : ∀ i ∈ s, (G i * G i - γ • G i).PosSemidef) :
    γ • ∑ i ∈ s, (1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i)) ≤ ∑ i ∈ s, G i := by
  rw [Finset.smul_sum]
  exact Finset.sum_le_sum fun i hi =>
    ((hG i hi).posSemidef_mul_self_sub_smul_iff_smul_one_sub_le γ).1 (hgap i hi)

/-- Lower bound by the global excited-state projector: if pairwise commuting positive semidefinite
terms `G i` satisfy `G i ^ 2 ≥ γ • G i`, then `γ • (1 - ∏ i ∈ s, P_(G i)) ≤ ∑ i ∈ s, G i`. -/
theorem smul_one_sub_noncommProd_cfc_indicator_zero_le_sum (s : Finset ι)
    {G : ι → Matrix n n 𝕜} {γ : ℝ} (hG : ∀ i ∈ s, (G i).PosSemidef)
    (hC : (s : Set ι).Pairwise (Commute on G))
    (hgap : ∀ i ∈ s, (G i * G i - γ • G i).PosSemidef) :
    γ • (1 - s.noncommProd (fun i => cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i))
      (pairwise_commute_cfc_indicator_zero s hC)) ≤ ∑ i ∈ s, G i := by
  have hP : ∀ i ∈ s, IsStarProjection (cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i)) :=
    fun i _ => TauCeti.isStarProjection_cfc_indicator (G i) _
  by_cases hγ : 0 ≤ γ
  · calc γ • (1 - s.noncommProd (fun i => cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i))
            (pairwise_commute_cfc_indicator_zero s hC))
        ≤ γ • ∑ i ∈ s, (1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i)) := by
          rw [le_iff, ← smul_sub]
          exact ((le_iff.1 (one_sub_noncommProd_le_sum_one_sub s _ hP _)).smul
            (RCLike.ofReal_nonneg.2 hγ))
      _ ≤ ∑ i ∈ s, G i :=
          smul_sum_one_sub_cfc_indicator_zero_le_sum s hG hgap
  · push Not at hγ
    have hprod := isStarProjection_noncommProd s _ hP
      (pairwise_commute_cfc_indicator_zero s hC)
    have hneg : γ • (1 - s.noncommProd (fun i => cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i))
        (pairwise_commute_cfc_indicator_zero s hC)) ≤ 0 := by
      rw [le_iff, zero_sub, ← neg_smul]
      exact (nonneg_iff_posSemidef.1 hprod.one_sub.nonneg).smul
        (neg_nonneg.2 hγ.le)
    exact hneg.trans (posSemidef_sum s hG).nonneg

omit [DecidableEq n] in
/-- A sum of pairwise commuting positive semidefinite matrices satisfying `G i ^ 2 ≥ γ • G i`
inherits the quadratic gap `(∑ G i)² ≥ γ • ∑ G i`. -/
theorem posSemidef_sum_mul_self_sub_smul (s : Finset ι) {G : ι → Matrix n n 𝕜} {γ : ℝ}
    (hG : ∀ i ∈ s, (G i).PosSemidef) (hC : (s : Set ι).Pairwise (Commute on G))
    (hgap : ∀ i ∈ s, (G i * G i - γ • G i).PosSemidef) :
    ((∑ i ∈ s, G i) * (∑ i ∈ s, G i) - γ • ∑ i ∈ s, G i).PosSemidef := by
  classical
  have hS : (∑ i ∈ s, G i).PosSemidef := posSemidef_sum s hG
  rw [hS.posSemidef_mul_self_sub_smul_iff_smul_one_sub_le,
    cfc_indicator_zero_sum_eq_noncommProd s hG hC]
  exact smul_one_sub_noncommProd_cfc_indicator_zero_le_sum s hG hC hgap

/-- A sum of pairwise commuting positive semidefinite matrices satisfying `G i ^ 2 ≥ γ • G i` has
real spectrum in `{0} ∪ [γ, ∞)`. -/
theorem spectrum_sum_subset_zero_union_Ici (s : Finset ι) {G : ι → Matrix n n 𝕜}
    {γ : ℝ} (hG : ∀ i ∈ s, (G i).PosSemidef) (hC : (s : Set ι).Pairwise (Commute on G))
    (hgap : ∀ i ∈ s, (G i * G i - γ • G i).PosSemidef) :
    spectrum ℝ (∑ i ∈ s, G i) ⊆ {0} ∪ Set.Ici γ :=
  ((posSemidef_sum s hG).posSemidef_mul_self_sub_smul_iff_spectrum_subset γ).1
    (posSemidef_sum_mul_self_sub_smul s hG hC hgap)

/-- The real spectrum of a finite sum of pairwise commuting star projections consists of natural
numbers at most the number of summands. -/
theorem spectrum_sum_subset_natCast_of_isStarProjection (s : Finset ι) {P : ι → Matrix n n 𝕜}
    (hP : ∀ i ∈ s, IsStarProjection (P i)) (hC : (s : Set ι).Pairwise (Commute on P)) :
    ∀ lam ∈ spectrum ℝ (∑ i ∈ s, P i), ∃ k : ℕ, k ≤ s.card ∧ lam = k := by
  obtain ⟨e, d, he⟩ :=
    IsHermitian.exists_orthonormalBasis_toEuclideanLin_apply_eq_smul_of_pairwise_commute
      (fun i : {i // i ∈ s} => (hP i.val i.property).isSelfAdjoint.isHermitian)
      (fun i j hij => hC i.property j.property (fun h => hij (Subtype.ext h)))
  have hd (i : {i // i ∈ s}) (j : n) : d i j = 0 ∨ d i j = 1 := by
    have hsq : toEuclideanLin (P i.val * P i.val) (e j) = toEuclideanLin (P i.val) (e j) := by
      rw [(hP i.val i.property).isIdempotentElem.eq]
    rw [toLpLin_mul_same, LinearMap.comp_apply, he i j, map_smul, he i j, smul_smul] at hsq
    have hr : d i j * d i j = d i j := by
      exact_mod_cast smul_left_injective 𝕜 (e.toBasis.ne_zero j) hsq
    exact (mul_eq_zero.1 (show d i j * (d i j - 1) = 0 by linarith)).imp id sub_eq_zero.1
  have hS : (∑ i ∈ s, P i).IsHermitian :=
    (isSelfAdjoint_sum s fun i hi => (hP i hi).isSelfAdjoint).isHermitian
  have hsum_apply (j : n) :
      toEuclideanLin (∑ i ∈ s, P i) (e j) =
        ((∑ i : {i // i ∈ s}, d i j : ℝ) : 𝕜) • e j := by
    rw [← Finset.sum_attach s P, map_sum, LinearMap.sum_apply, RCLike.ofReal_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => he i j
  intro lam hlam
  obtain ⟨j, rfl⟩ := hS.spectrum_real_subset_range_of_orthonormalBasis e _ hsum_apply hlam
  classical
  refine ⟨(Finset.univ.filter fun i : {i // i ∈ s} => d i j = 1).card,
    (Finset.card_filter_le _ _).trans_eq (by simp), ?_⟩
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hd i j with hd0 | hd1
  · simp [hd0]
  · simp [hd1]

end CommutingPosSemidef

end Matrix
