/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.ChamberExpansion
public import TauCeti.RepresentationTheory.Automorphic.DenominatorInversion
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

open Finset MeasureTheory Submodule ZLattice TauCeti TauCeti.ArthurFamily
open scoped ContDiff RealInnerProductSpace

namespace LinearIsometry

variable {E H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section

variable [NormedSpace ℝ E] (e : E →ₗᵢ[ℝ] H)

/-- Arthur's imaginary parameter at `x`, pulled back along the embedding of the
coroot space into the ambient parameter space. -/
def arthurImagFunctional (x : H) : E →ₗ[ℝ] ℂ :=
  Complex.I • Complex.ofRealCLM.toLinearMap.comp ((innerₗ H x).comp e.toLinearMap)

@[simp] theorem arthurImagFunctional_apply (x : H) (y : E) :
    e.arthurImagFunctional x y = Complex.I * ↑⟪e y, x⟫ := by
  simp [arthurImagFunctional, real_inner_comm x]

end

/-- Evaluating a projected coroot amounts to projecting the parameter to the face
with free coordinates `Iᶜ`. The isometry need not be onto. -/
theorem arthurImagFunctional_apply_projected_coroot [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : E →ₗᵢ[ℝ] H) (v : ι → E)
    (I : Finset ι) (x : H) (y : E) :
    e.arthurImagFunctional x ((span ℝ (v '' (I : Set ι)))ᗮ.starProjection y) =
      Complex.I * ↑⟪e y, faceProjection ℝ (e ∘ v) Iᶜ x⟫ := by
  have he : e ((span ℝ (v '' (I : Set ι)))ᗮ.starProjection y) =
      (span ℝ ((e ∘ v) '' (I : Set ι)))ᗮ.starProjection (e y) := by
    rw [starProjection_orthogonal_val, starProjection_orthogonal_val, map_sub,
      e.map_starProjection]
    simp only [map_span, Set.image_image, LinearIsometry.coe_toLinearMap, Function.comp_def]
  rw [arthurImagFunctional_apply, he, inner_starProjection_left_eq_right]
  simp only [faceProjection_def, Set.range_comp (e ∘ v), Subtype.range_val_subtype,
    compl_compl, Finset.setOfPred_mem]

end LinearIsometry

namespace Module.Basis

variable {ι E H : Type*} [DecidableEq ι] [Fintype ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : Basis ι ℝ E) (e : E →ₗᵢ[ℝ] H)

/-- The imaginary parameters regular on every relative coroot form a dense set.
The isometry embeds the coroot space in the full parameter space, allowing extra
central directions. -/
theorem dense_setOf_forall_arthurInvTheta_ne_zero :
    Dense {x | ∀ I, b.arthurInvTheta (e.arthurImagFunctional x) I univ ≠ 0} := by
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
  simpa using h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {d : H → F}

-- Restrict the cleared expansion to I, then cancel just the factors for the
-- remaining free coordinates. Only the ratios on subfaces enter this row.
private theorem arthurInvTheta_smul_eq_sum_of_isChamberExpansion
    {a : Finset ι → ℂˣ} {q : Finset ι → H → F}
    (x : H) (I : Finset ι)
    (ha : ∀ J, I ⊆ J → (a ∅ : ℂ) / a Jᶜ = Complex.I ^ #Jᶜ /
      (covolume (span ℤ (Set.range (b.relativeBasis (subset_univ J)))) : ℂ))
    (h : IsChamberExpansion (fun i ↦ _root_.innerSL ℝ (e (b i))) a
      (faceProjection ℝ (e ∘ b)) d q)
    (hx : b.arthurInvTheta (e.arthurImagFunctional x) I univ ≠ 0) :
    b.arthurInvTheta (e.arthurImagFunctional x) I univ • d (faceProjection ℝ (e ∘ b) Iᶜ x) =
      ∑ J ∈ Icc I univ, b.arthurInvTheta (e.arthurImagFunctional x) I J • q Jᶜ x := by
  have hp (J : Finset ι) (hIJ : I ⊆ J) :
      faceProjection ℝ (e ∘ b) Jᶜ ∘L faceProjection ℝ (e ∘ b) Iᶜ =
        faceProjection ℝ (e ∘ b) Jᶜ := by
    simp only [faceProjection_def, Set.range_comp (e ∘ b), Subtype.range_val_subtype,
      compl_compl, Finset.setOfPred_mem]
    exact starProjection_comp_starProjection_of_le
      (orthogonal_le (span_mono (Set.image_mono (Finset.coe_subset.mpr hIJ))))
  have hq (J : Finset ι) (hIJ : I ⊆ J) : q Jᶜ (faceProjection ℝ (e ∘ b) Iᶜ x) = q Jᶜ x := by
    rw [← h.proj Jᶜ (faceProjection ℝ (e ∘ b) Iᶜ x), ← ContinuousLinearMap.comp_apply,
      hp J hIJ, h.proj]
  have hz : ∀ i ∉ Iᶜ, _root_.innerSL ℝ (e (b i)) (faceProjection ℝ (e ∘ b) Iᶜ x) = 0 := by
    apply (faceProjection_eq_self_iff (𝕜 := ℝ) (e ∘ b) Iᶜ _).mp
    rw [← ContinuousLinearMap.comp_apply, hp I Subset.rfl]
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
  rw [hq J hIJ, smul_smul]
  congr 1
  have hn := (b.arthurInvTheta_ne_zero_iff (e.arthurImagFunctional x) (subset_univ I)).mp hx
  rw [← b.arthurInvTheta_mul_prod_div_covolume (e.arthurImagFunctional x) (I := I) hJU
    (fun i hi ↦ hn i (sdiff_subset_sdiff Subset.rfl hIJ hi)), theta_def, ha J hIJ]
  simp only [innerSL_apply_apply, e.arthurImagFunctional_apply_projected_coroot b I x,
    prod_mul_distrib, prod_const, ← compl_eq_univ_sdiff, div_mul_eq_mul_div, Complex.coe_algebraMap]

variable (hd : ContDiff ℝ ∞ d)

include hd in
private theorem exists_arthurFaceCoefficient :
    ∃ q : Finset ι → H → F, (∀ I, ContDiff ℝ ∞ (q I)) ∧
      (∀ I x, q I (faceProjection ℝ (e ∘ b) Iᶜ x) = q I x) ∧
      ∀ I x, b.arthurInvTheta (e.arthurImagFunctional x) I univ ≠ 0 →
        b.arthurInvTheta (e.arthurImagFunctional x) I univ • d (faceProjection ℝ (e ∘ b) Iᶜ x) =
          ∑ J ∈ Icc I univ, b.arthurInvTheta (e.arthurImagFunctional x) I J • q J x := by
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
  have hv : LinearIndependent ℝ (e ∘ b) :=
    b.linearIndependent.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  obtain ⟨q, hq, h, _⟩ := hd.exists_contDiff_isChamberExpansion a
    hv.innerSL_comp_faceProjection_eq_zero_iff fun t x hx ↦
      (faceProjection_eq_self_iff _ t x).mpr hx
  exact ⟨fun I ↦ q Iᶜ, fun I ↦ hq _, fun I ↦ h.proj Iᶜ, fun I x hx ↦
    b.arthurInvTheta_smul_eq_sum_of_isChamberExpansion e x I (fun J _ ↦ ha J) h hx⟩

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
@[simp] theorem arthurFaceCoefficient_faceProjection (I : Finset ι) (x : H) :
    b.arthurFaceCoefficient e hd I (faceProjection ℝ (e ∘ b) Iᶜ x) =
      b.arthurFaceCoefficient e hd I x :=
  (b.exists_arthurFaceCoefficient e hd).choose_spec.2.1 I x

/-- Arthur's (17.9) for the chamber restricted to any face. This requires only the
coroot denominator of this face to be regular. -/
theorem arthurInvTheta_smul_eq_sum_arthurFaceCoefficient (I : Finset ι) (x : H)
    (hx : b.arthurInvTheta (e.arthurImagFunctional x) I univ ≠ 0) :
    b.arthurInvTheta (e.arthurImagFunctional x) I univ • d (faceProjection ℝ (e ∘ b) Iᶜ x) =
      ∑ J ∈ Icc I univ, b.arthurInvTheta (e.arthurImagFunctional x) I J •
        b.arthurFaceCoefficient e hd J x :=
  (b.exists_arthurFaceCoefficient e hd).choose_spec.2.2 I x hx

/-- The coefficient at the full Levi is just restriction to the central parameters. -/
@[simp] theorem arthurFaceCoefficient_univ (x : H) :
    b.arthurFaceCoefficient e hd univ x = d (faceProjection ℝ (e ∘ b) ∅ x) := by
  simpa using (b.arthurInvTheta_smul_eq_sum_arthurFaceCoefficient e hd univ x (by simp)).symm

section AlternatingSum

variable {W : Type*} [AddCommMonoid W]

/-- The alternating sum in Arthur's (17.7) at a regular parameter. Its totalized
reciprocals on the walls need not give the value of the smooth extension. -/
def arthurAlternatingSum [SMul ℂ W] (d : H → W) (I : Finset ι) (x : H) : W :=
  ∑ J ∈ Icc I univ, b.signedArthurInvHatTheta (e.arthurImagFunctional x) I J •
    b.arthurInvTheta (e.arthurImagFunctional x) J univ • d (faceProjection ℝ (e ∘ b) Jᶜ x)

theorem arthurAlternatingSum_def [SMul ℂ W] (d : H → W) (I : Finset ι) (x : H) :
    b.arthurAlternatingSum e d I x =
      ∑ J ∈ Icc I univ, b.signedArthurInvHatTheta (e.arthurImagFunctional x) I J •
        b.arthurInvTheta (e.arthurImagFunctional x) J univ • d (faceProjection ℝ (e ∘ b) Jᶜ x) :=
  (rfl)

@[simp] theorem arthurAlternatingSum_univ [MulAction ℂ W] (d : H → W) (x : H) :
    b.arthurAlternatingSum e d univ x = d (faceProjection ℝ (e ∘ b) ∅ x) := by
  rw [arthurAlternatingSum_def]
  simp only [Icc_self, sum_singleton, signedArthurInvHatTheta_self, arthurInvTheta_self,
    one_smul, compl_univ]

end AlternatingSum

/-- **Arthur's (17.7).** At a parameter regular on the faces above `I`, the smooth
coefficient is the alternating sum with the signed dual and coroot denominators.
No regularity on faces outside this interval is required. -/
theorem arthurFaceCoefficient_eq_arthurAlternatingSum (I : Finset ι) (x : H)
    (hx : ∀ J ∈ Icc I univ, b.arthurInvTheta (e.arthurImagFunctional x) J univ ≠ 0) :
    b.arthurFaceCoefficient e hd I x = b.arthurAlternatingSum e d I x := by
  rw [arthurAlternatingSum_def]
  refine b.eq_sum_signedArthurInvHatTheta_smul (e.arthurImagFunctional x)
    (g := fun J ↦ b.arthurFaceCoefficient e hd J x)
    (subset_univ I) hx fun J hJ ↦
      b.arthurInvTheta_smul_eq_sum_arthurFaceCoefficient e hd J x (hx J hJ)

/-- Uniqueness of the continuous extension. Agreement on the common regular locus
of all the coefficients already suffices. -/
theorem eq_arthurFaceCoefficient (I : Finset ι) {g : H → F} (hg : Continuous g)
    (he : ∀ x, (∀ J, b.arthurInvTheta (e.arthurImagFunctional x) J univ ≠ 0) →
      g x = b.arthurAlternatingSum e d I x) :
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
      (faceProjection ℝ (e ∘ b)) d q) :
    q Iᶜ = b.arthurFaceCoefficient e hd I := by
  apply b.eq_arthurFaceCoefficient e hd I (h.continuous _)
  intro x hx
  rw [arthurAlternatingSum_def]
  refine b.eq_sum_signedArthurInvHatTheta_smul (e.arthurImagFunctional x)
    (g := fun J ↦ q Jᶜ x)
    (subset_univ I) (fun J _ ↦ hx J) fun J hJ ↦
      b.arthurInvTheta_smul_eq_sum_of_isChamberExpansion e x J
        (fun L hL ↦ ha L ((mem_Icc.mp hJ).1.trans hL)) h (hx J)

open Filter Topology in
/-- Limit of the alternating sum at an arbitrary parameter, in particular at zero,
through the regular locus of this coefficient. -/
theorem tendsto_arthurAlternatingSum (I : Finset ι) (x : H) :
    Tendsto (b.arthurAlternatingSum e d I)
      (𝓝[{y | ∀ J ∈ Icc I univ, b.arthurInvTheta (e.arthurImagFunctional y) J univ ≠ 0}] x)
      (𝓝 (b.arthurFaceCoefficient e hd I x)) :=
  (b.contDiff_arthurFaceCoefficient e hd I).continuous.continuousWithinAt.tendsto.congr'
    (eventually_mem_nhdsWithin.mono fun y hy ↦
      b.arthurFaceCoefficient_eq_arthurAlternatingSum e hd I y hy)

end Module.Basis
