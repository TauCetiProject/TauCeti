/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.ChamberExpansion
public import TauCeti.RepresentationTheory.Automorphic.DenominatorInversion
import TauCeti.Analysis.InnerProductSpace.OrthonormalSplitting
import TauCeti.Topology.Algebra.Module.Baire

/-!
# Arthur's alternating formula for the smooth face coefficients

Arthur's (17.7) defines a coefficient by an alternating sum over larger parabolics.
The summands have poles even on walls of the dual basis. We identify this sum with
the smooth coefficient obtained by successive division in (17.9).

We label a face by the set `I` of simple coroots in its Levi. Its free coordinates
in `TauCeti.ArthurFamily.IsChamberExpansion` are thus `Iᶜ`. Restriction to this face
turns the cleared expansion into one row of a triangular system. The factorization
of lattice covolumes along a flag supplies the normalization in that row. Inverting
the system on the interval above `I` introduces the signed dual denominators.

* `Module.Basis.arthurFaceCoefficient_eq_arthurAlternatingSum` gives (17.7) for each
  face on its own regular locus. The coefficients take values in a complex normed space.
* `Module.Basis.eq_arthurFaceCoefficient_of_isChamberExpansion` compares these extensions
  with any cleared expansion having the same ratios of normalizations.
* `Module.Basis.tendsto_arthurAlternatingSum` gives the limit through regular parameters
  at every point, including the value at zero used in the splitting formula.

## References

* James Arthur, *An Introduction to the Trace Formula*, Clay Mathematics Proceedings 4
  (2005), §17, Lemmas 17.3–17.4, (17.7)–(17.9), pp. 97–98.
-/

public noncomputable section

open Finset MeasureTheory Submodule ZLattice TauCeti.ArthurFamily
open scoped ContDiff RealInnerProductSpace

namespace Module.Basis

variable {ι E K : Type*} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Field K] [Algebra ℝ K]
  (b : Basis ι ℝ E) (ξ : E →ₗ[ℝ] K) {I M J : Finset ι}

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
  have hs : M \ I ⊆ J \ I := sdiff_subset_sdiff h' Subset.rfl
  have hd : (J \ I) \ (M \ I) = J \ M := sdiff_sdiff_sdiff_cancel_right h
  have hv : algebraMap ℝ K (covolume (span ℤ (Set.range (b.relativeBasis h')))) ≠ 0 :=
    (map_ne_zero _).mpr (covolume_ne_zero _ _)
  rw [arthurInvTheta_eq_div_prod _ _ (h.trans h'), arthurInvTheta_eq_div_prod _ _ h,
    ← covolume_relativeBasis_mul b h h', map_mul, ← prod_sdiff hs, hd]
  field_simp
  rw [mul_comm _ (∏ i ∈ J \ M, _), mul_div_mul_left _ _ (prod_ne_zero_iff.mpr hx)]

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
  rw [he M (mem_Icc.mpr ⟨hIM, hMJ⟩), IncidenceAlgebra.smul_apply, Icc_eq_cons_Ioc hMJ,
    sum_cons, sum_cons, arthurInvTheta_self, one_smul, one_smul] at hu
  have ht : ∑ L ∈ Ioc M J, b.arthurInvTheta ξ M L • r L J =
      ∑ L ∈ Ioc M J, b.arthurInvTheta ξ M L • g L := by
    refine sum_congr rfl fun L hL ↦ ?_
    obtain ⟨hML, hLJ⟩ := mem_Ioc.mp hL
    rw [ih (card_le_card hLJ) hML hLJ (hIM.trans hML.le)]
  rw [ht] at hu
  let := Module.addCommMonoidToAddCommGroup K (M := V)
  exact (add_right_cancel hu).symm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (e : E →ₗᵢ[ℝ] H)

-- Evaluating a projected coroot is the same as projecting the parameter in the
-- ambient space. The embedding need not be onto.
omit [MeasurableSpace E] [BorelSpace E] [DecidableEq ι] in
private theorem apply_projected_coroot (I : Finset ι) (x : H) (i : ι) :
    let ξ := Complex.I • Complex.ofRealCLM.toLinearMap.comp ((innerₗ H x).comp e.toLinearMap)
    ξ ((span ℝ (b '' (I : Set ι)))ᗮ.starProjection (b i)) =
      Complex.I * ↑⟪e (b i), (span ℝ ((e ∘ b) '' (I : Set ι)))ᗮ.starProjection x⟫ := by
  intro ξ
  have he : e ((span ℝ (b '' (I : Set ι)))ᗮ.starProjection (b i)) =
      (span ℝ ((e ∘ b) '' (I : Set ι)))ᗮ.starProjection (e (b i)) := by
    rw [starProjection_orthogonal_val, starProjection_orthogonal_val, map_sub,
      e.map_starProjection]
    simp only [map_span, Set.image_image, LinearIsometry.coe_toLinearMap, Function.comp_def]
  simp only [ξ, LinearMap.smul_apply, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
    innerₗ_apply_apply, he, ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply, smul_eq_mul]
  rw [real_inner_comm, inner_starProjection_left_eq_right]

variable [Fintype ι]

/-- The imaginary parameters regular on every relative coroot form a dense set.
The isometry embeds the coroot space in the full parameter space, allowing extra
central directions. -/
theorem dense_setOf_forall_arthurInvTheta_ne_zero :
    let ξ := fun x : H ↦
      Complex.I • Complex.ofRealCLM.toLinearMap.comp ((innerₗ H x).comp e.toLinearMap)
    Dense {x | ∀ I, b.arthurInvTheta (ξ x) I univ ≠ 0} := by
  intro ξ
  let ι' := Σ I : Finset ι, ↥(univ \ I)
  let v := fun j : ι' ↦ e (b.relativeBasis (subset_univ j.1) j.2)
  have hn (j : ι') : _root_.innerSL ℝ (v j) ≠ 0 := by
    have hv : v j ≠ 0 := (map_ne_zero_iff e e.injective).mpr
      (by exact_mod_cast ((b.relativeBasis (subset_univ j.1)).ne_zero j.2))
    exact fun h ↦ (real_inner_self_pos.mpr hv).ne' (congr($h (v j)))
  refine (ContinuousLinearMap.dense_setOf_forall_apply_ne_zero hn).mono fun x hx I ↦ ?_
  rw [arthurInvTheta_ne_zero_iff _ _ (subset_univ I)]
  intro i hi
  have h := hx ⟨I, i, hi⟩
  simp only [v, innerSL_apply_apply, coe_relativeBasis_apply] at h
  simpa [ξ, real_inner_comm x] using h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {d : H → F}

-- Restrict the cleared expansion to I, then cancel just the factors for the
-- remaining free coordinates. Only the ratios on subfaces enter this row.
private theorem arthurInvTheta_smul_eq_sum_of_isChamberExpansion
    {a : Finset ι → ℂˣ} {q : Finset ι → H → F}
    (x : H) (I : Finset ι)
    (ha : ∀ J, I ⊆ J → (a ∅ : ℂ) / a Jᶜ = Complex.I ^ #Jᶜ /
      (covolume (span ℤ (Set.range (b.relativeBasis (subset_univ J)))) : ℂ)) :
    let ξ := Complex.I • Complex.ofRealCLM.toLinearMap.comp ((innerₗ H x).comp e.toLinearMap)
    let p := fun J : Finset ι ↦ (span ℝ ((e ∘ b) '' (J : Set ι)))ᗮ.starProjection
    IsChamberExpansion (fun i ↦ _root_.innerSL ℝ (e (b i))) a (fun t ↦ p tᶜ) d q →
    b.arthurInvTheta ξ I univ ≠ 0 →
    b.arthurInvTheta ξ I univ • d (p I x) =
      ∑ J ∈ Icc I univ, b.arthurInvTheta ξ I J • q Jᶜ x := by
  intro ξ p h hx
  have hmem : p I x ∈ (span ℝ ((e ∘ b) '' (I : Set ι)))ᗮ := starProjection_apply_mem _ _
  rw [Set.image_eq_range, mem_orthogonal_span_range_iff] at hmem
  have hp (J : Finset ι) (hIJ : I ⊆ J) : q Jᶜ (p I x) = q Jᶜ x := by
    have he : p J ∘L p I = p J :=
      starProjection_comp_starProjection_of_le (orthogonal_le (by gcongr))
    have hq := h.proj Jᶜ
    rw [compl_compl] at hq
    rw [← hq (p I x), ← ContinuousLinearMap.comp_apply, he, hq]
  have hz (i : ι) (hi : i ∉ Iᶜ) : _root_.innerSL ℝ (e (b i)) (p I x) = 0 :=
    hmem ⟨i, by simpa using hi⟩
  rw [h.eq_sum_powerset hz, smul_sum]
  symm
  refine sum_bij' (fun J _ ↦ Jᶜ) (fun t _ ↦ tᶜ) ?_ ?_ ?_ ?_ ?_
  · exact fun J hJ ↦ mem_powerset.mpr (compl_subset_compl.mpr (mem_Icc.mp hJ).1)
  · intro t ht
    exact mem_Icc.mpr ⟨by simpa using compl_subset_compl.mpr (mem_powerset.mp ht), subset_univ _⟩
  · exact fun J _ ↦ compl_compl J
  · exact fun t _ ↦ compl_compl t
  intro J hJ
  obtain ⟨hIJ, hJU⟩ := mem_Icc.mp hJ
  rw [hp J hIJ, smul_smul]
  congr 1
  have hn := (b.arthurInvTheta_ne_zero_iff ξ (subset_univ I)).mp hx
  rw [← b.arthurInvTheta_mul_prod_div_covolume ξ (I := I) hJU
    (fun i hi ↦ hn i (sdiff_subset_sdiff Subset.rfl hIJ hi)), theta_def, ha J hIJ]
  simp only [innerSL_apply_apply, ξ, b.apply_projected_coroot e I x, prod_mul_distrib,
    prod_const, ← compl_eq_univ_sdiff, div_mul_eq_mul_div, Complex.coe_algebraMap, p]

variable (hd : ContDiff ℝ ∞ d)

include hd in
private theorem exists_arthurFaceCoefficient :
    let ξ := fun x : H ↦
      Complex.I • Complex.ofRealCLM.toLinearMap.comp ((innerₗ H x).comp e.toLinearMap)
    let p := fun I : Finset ι ↦ (span ℝ ((e ∘ b) '' (I : Set ι)))ᗮ.starProjection
    ∃ q : Finset ι → H → F, (∀ I, ContDiff ℝ ∞ (q I)) ∧
      (∀ I x, q I (p I x) = q I x) ∧
      ∀ I x, b.arthurInvTheta (ξ x) I univ ≠ 0 →
        b.arthurInvTheta (ξ x) I univ • d (p I x) =
          ∑ J ∈ Icc I univ, b.arthurInvTheta (ξ x) I J • q J x := by
  intro ξ p
  let ℓ := fun i ↦ _root_.innerSL ℝ (e (b i))
  -- Scale all normalizations by the same unit so that a ∅ = 1.
  let vol := fun J : Finset ι ↦ (covolume (span ℤ
    (Set.range (b.relativeBasis (subset_univ J)))) : ℂ)
  let a := fun t : Finset ι ↦ Units.mk0 (vol tᶜ / Complex.I ^ #t)
    (div_ne_zero (Complex.ofReal_ne_zero.mpr (covolume_ne_zero _ _))
      (pow_ne_zero _ Complex.I_ne_zero))
  have ha (J : Finset ι) : (a ∅ : ℂ) / a Jᶜ = Complex.I ^ #Jᶜ / vol J := by
    have hv : vol univ = 1 := by
      unfold vol
      rw [b.covolume_relativeBasis_self univ, Complex.ofReal_one]
    simp [a, hv]
  have hmem (I : Finset ι) (x : H) :
      x ∈ (span ℝ ((e ∘ b) '' (I : Set ι)))ᗮ ↔ ∀ i ∈ I, ℓ i x = 0 := by
    rw [Set.image_eq_range, mem_orthogonal_span_range_iff]
    simp [ℓ]
  obtain ⟨y, hy⟩ := (b.dense_setOf_forall_arthurInvTheta_ne_zero e).nonempty
  have hp (t : Finset ι) (i : ι) : (ℓ i).comp (p tᶜ) = 0 ↔ i ∉ t := by
    refine ⟨fun h hi ↦ ?_, fun hi ↦ ContinuousLinearMap.ext fun x ↦
      (hmem tᶜ (p tᶜ x)).mp (starProjection_apply_mem _ _) i (mem_compl.mpr hi)⟩
    have hn := (b.arthurInvTheta_ne_zero_iff (ξ y) (subset_univ tᶜ)).mp (hy tᶜ)
      i (by simp [hi])
    apply hn
    rw [b.apply_projected_coroot e tᶜ y]
    have hz : ⟪e (b i), p tᶜ y⟫ = 0 := congr($h y)
    rw [hz, Complex.ofReal_zero, mul_zero]
  obtain ⟨q, hq, h, _⟩ := hd.exists_contDiff_isChamberExpansion a hp fun t x hx ↦
    starProjection_eq_self_iff.mpr ((hmem tᶜ x).mpr fun i hi ↦ hx i (mem_compl.mp hi))
  refine ⟨fun I ↦ q Iᶜ, fun I ↦ hq _, fun I x ↦ ?_, fun I x hx ↦
    b.arthurInvTheta_smul_eq_sum_of_isChamberExpansion e x I (fun J _ ↦ ha J) h hx⟩
  simpa only [compl_compl] using h.proj Iᶜ x

/-- The smooth face coefficient `d'_Q` for the chamber with simple coroots `e ∘ b`.
Here `I` indexes the coroots in the Levi of `Q`. The argument belongs to the ambient
parameter space, and the coefficient factors through projection off these coroots. -/
def arthurFaceCoefficient (hd : ContDiff ℝ ∞ d) (I : Finset ι) : H → F :=
  (b.exists_arthurFaceCoefficient e hd).choose I

/-- The coefficient is smooth on the whole parameter space. -/
theorem contDiff_arthurFaceCoefficient (I : Finset ι) :
    ContDiff ℝ ∞ (b.arthurFaceCoefficient e hd I) :=
  (b.exists_arthurFaceCoefficient e hd).choose_spec.1 I

/-- Projection to the face leaves its coefficient unchanged. -/
@[simp] theorem arthurFaceCoefficient_sub_starProjection (I : Finset ι) (x : H) :
    b.arthurFaceCoefficient e hd I
      (x - (span ℝ ((fun i ↦ e (b i)) '' (I : Set ι))).starProjection x) =
        b.arthurFaceCoefficient e hd I x := by
  simpa only [arthurFaceCoefficient, starProjection_orthogonal_val, Function.comp_def] using
    (b.exists_arthurFaceCoefficient e hd).choose_spec.2.1 I x

/-- Arthur's (17.9) for the chamber restricted to any face. This requires only the
coroot denominator of this face to be regular. -/
theorem arthurInvTheta_smul_eq_sum_arthurFaceCoefficient (I : Finset ι) (x : H) :
    let ξ := Complex.I • Complex.ofRealCLM.toLinearMap.comp ((innerₗ H x).comp e.toLinearMap)
    b.arthurInvTheta ξ I univ ≠ 0 →
      b.arthurInvTheta ξ I univ • d ((span ℝ ((e ∘ b) '' (I : Set ι)))ᗮ.starProjection x) =
        ∑ J ∈ Icc I univ, b.arthurInvTheta ξ I J • b.arthurFaceCoefficient e hd J x :=
  (b.exists_arthurFaceCoefficient e hd).choose_spec.2.2 I x

/-- The coefficient at the full Levi is just restriction to the central parameters. -/
@[simp] theorem arthurFaceCoefficient_univ (x : H) :
    b.arthurFaceCoefficient e hd univ x =
      d ((span ℝ ((e ∘ b) '' (↑(univ : Finset ι) : Set ι)))ᗮ.starProjection x) := by
  simpa using (b.arthurInvTheta_smul_eq_sum_arthurFaceCoefficient e hd univ x (by simp)).symm

section AlternatingSum

variable {W : Type*} [AddCommMonoid W]

/-- The alternating sum in Arthur's (17.7) at a regular parameter. Its totalized
reciprocals on the walls need not give the value of the smooth extension. -/
def arthurAlternatingSum [SMul ℂ W] (d : H → W) (I : Finset ι) (x : H) : W :=
  let ξ := Complex.I • Complex.ofRealCLM.toLinearMap.comp ((innerₗ H x).comp e.toLinearMap)
  ∑ J ∈ Icc I univ, b.signedArthurInvHatTheta ξ I J •
    b.arthurInvTheta ξ J univ • d ((span ℝ ((e ∘ b) '' (J : Set ι)))ᗮ.starProjection x)

theorem arthurAlternatingSum_def [SMul ℂ W] (d : H → W) (I : Finset ι) (x : H) :
    let ξ := Complex.I • Complex.ofRealCLM.toLinearMap.comp ((innerₗ H x).comp e.toLinearMap)
    b.arthurAlternatingSum e d I x = ∑ J ∈ Icc I univ, b.signedArthurInvHatTheta ξ I J •
      b.arthurInvTheta ξ J univ • d ((span ℝ ((e ∘ b) '' (J : Set ι)))ᗮ.starProjection x) :=
  (rfl)

@[simp] theorem arthurAlternatingSum_univ [MulAction ℂ W] (d : H → W) (x : H) :
    b.arthurAlternatingSum e d univ x =
      d ((span ℝ ((e ∘ b) '' (↑(univ : Finset ι) : Set ι)))ᗮ.starProjection x) := by
  rw [arthurAlternatingSum_def]
  simp only [Icc_self, sum_singleton, signedArthurInvHatTheta_self, arthurInvTheta_self,
    one_smul]

end AlternatingSum

/-- **Arthur's (17.7).** At a parameter regular on the faces above `I`, the smooth
coefficient is the alternating sum with the signed dual and coroot denominators.
No regularity on faces outside this interval is required. -/
theorem arthurFaceCoefficient_eq_arthurAlternatingSum (I : Finset ι) (x : H) :
    let ξ := Complex.I • Complex.ofRealCLM.toLinearMap.comp ((innerₗ H x).comp e.toLinearMap)
    (∀ J ∈ Icc I univ, b.arthurInvTheta ξ J univ ≠ 0) →
      b.arthurFaceCoefficient e hd I x = b.arthurAlternatingSum e d I x := by
  intro ξ hx
  rw [arthurAlternatingSum_def]
  refine b.eq_sum_signedArthurInvHatTheta_smul ξ
    (g := fun J ↦ b.arthurFaceCoefficient e hd J x)
    (subset_univ I) hx fun J hJ ↦
      b.arthurInvTheta_smul_eq_sum_arthurFaceCoefficient e hd J x (hx J hJ)

/-- Uniqueness of the continuous extension. Agreement on the common regular locus
of all the coefficients already suffices. -/
theorem eq_arthurFaceCoefficient (I : Finset ι) {g : H → F} (hg : Continuous g)
    (he : ∀ x, let ξ :=
      Complex.I • Complex.ofRealCLM.toLinearMap.comp ((innerₗ H x).comp e.toLinearMap)
      (∀ J, b.arthurInvTheta ξ J univ ≠ 0) → g x = b.arthurAlternatingSum e d I x) :
    g = b.arthurFaceCoefficient e hd I := by
  refine Continuous.ext_on (b.dense_setOf_forall_arthurInvTheta_ne_zero e) hg
    (b.contDiff_arthurFaceCoefficient e hd I).continuous fun x hx ↦ ?_
  exact (he x hx).trans
    (b.arthurFaceCoefficient_eq_arthurAlternatingSum e hd I x fun J _ ↦ hx J).symm

/-- Identify an existing cleared chamber coefficient with the smooth extension of
(17.7). The normalizations need only have the prescribed ratios on the subfaces of
this face. In particular a simultaneous change of scale has no effect. -/
theorem eq_arthurFaceCoefficient_of_isChamberExpansion {a : Finset ι → ℂˣ}
    {q : Finset ι → H → F} (I : Finset ι)
    (ha : ∀ J, I ⊆ J → (a ∅ : ℂ) / a Jᶜ = Complex.I ^ #Jᶜ /
      (covolume (span ℤ (Set.range (b.relativeBasis (subset_univ J)))) : ℂ))
    (h : IsChamberExpansion (fun i ↦ _root_.innerSL ℝ (e (b i))) a
      (fun t ↦ (span ℝ ((e ∘ b) '' (↑(tᶜ) : Set ι)))ᗮ.starProjection) d q) :
    q Iᶜ = b.arthurFaceCoefficient e hd I := by
  apply b.eq_arthurFaceCoefficient e hd I (h.continuous _)
  intro x ξ hx
  rw [arthurAlternatingSum_def]
  refine b.eq_sum_signedArthurInvHatTheta_smul ξ
    (g := fun J ↦ q Jᶜ x)
    (subset_univ I) (fun J _ ↦ hx J) fun J hJ ↦
      b.arthurInvTheta_smul_eq_sum_of_isChamberExpansion e x J
        (fun L hL ↦ ha L ((mem_Icc.mp hJ).1.trans hL)) h (hx J)

open Filter Topology in
/-- Limit of the alternating sum at an arbitrary parameter, in particular at zero,
through the regular locus of this coefficient. -/
theorem tendsto_arthurAlternatingSum (I : Finset ι) (x : H) :
    let ξ := fun y : H ↦
      Complex.I • Complex.ofRealCLM.toLinearMap.comp ((innerₗ H y).comp e.toLinearMap)
    Tendsto (b.arthurAlternatingSum e d I)
      (𝓝[{y | ∀ J ∈ Icc I univ, b.arthurInvTheta (ξ y) J univ ≠ 0}] x)
      (𝓝 (b.arthurFaceCoefficient e hd I x)) := by
  intro ξ
  exact (b.contDiff_arthurFaceCoefficient e hd I).continuous.continuousWithinAt.tendsto.congr'
    (eventually_mem_nhdsWithin.mono fun y hy ↦
      b.arthurFaceCoefficient_eq_arthurAlternatingSum e hd I y hy)

end Module.Basis
