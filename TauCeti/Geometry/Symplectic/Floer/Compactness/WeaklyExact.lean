/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity
public import TauCeti.Geometry.Symplectic.Floer.ExactBubble
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Symplectic.Floer.Manifold.CauchyRiemann
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Manifold.Energy
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity

/-!
# Finite-energy planes in a closed weakly exact manifold are constant

Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact: its integral over
every sphere vanishes (`TauCeti.IsWeaklyExact`), as for the symplectic form of a closed
symplectically aspherical manifold. This file proves that every pseudoholomorphic plane
`u : ℝ × ℝ → M` of finite area, for a smooth almost complex structure `J₀` tamed by `ω`, is
constant
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_eq_of_isWeaklyExact`).

Such planes are the bubbles of Gromov–Floer compactness: where the derivatives of a sequence of
Floer solutions blow up, rescaling produces a nonconstant plane of this kind, holomorphic for the
structure frozen at the bubbling point, whose area is finite and at least a positive quantum. In the
form in which the compactness theorems produce them, such a plane has area zero
(`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_eval₂_eq_zero_of_isWeaklyExact`), so its area is
not bounded below by a positive quantum
(`TauCeti.SmoothTwoForm.IsNondegenerate.nonpos_of_ofReal_le_lintegral_eval₂_of_isWeaklyExact`). So
in a closed weakly exact manifold no bubbling occurs: a finite set of points each carrying such a
bubble is empty (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`eq_empty_of_forall_exists_ofReal_le_lintegral_eval₂_of_isWeaklyExact`). This is the input of
compactness up to breaking there, for Floer cylinders, pairs of pants, PSS planes and the families
of Floer data behind the identities of the pair-of-pants product.

The plane extends across the point at infinity
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendsto_cocompact_and_contMDiffOn_update_comp_inv`),
so it is a pseudoholomorphic sphere, presented by its restrictions to the two hemispheres in the
charts `z` and `1 / z`. On the unit circle the inversion is the complex conjugation, so these two
discs have the same boundary loop with opposite orientations, and a pair of such discs is constant
in a weakly exact manifold
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_eq_of_disc_pair`). The first disc covers the
closed unit disc of the plane and the second its complement.

The Floer equation `(du - X_K)^{0,1} = 0` with zero perturbation `K = 0` is the Cauchy–Riemann
equation `∂ₜu = J ∂ₛu` (`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_iff`),
which converts between the two forms in which the removal of singularities and the disc pair are
stated.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611 (Floer homology of symplectically aspherical manifolds, where no sphere bubbles occur).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.2 (removal of singularities) and Lemma 2.2.1
  (energy and area of `J`-holomorphic curves).
-/

public section

open Complex Function MeasureTheory Metric Set Real
open scoped Manifold
open TauCeti.Complex (contDiffAt_realChart_inv equivRealProdCLM_symm_realChart
  norm_equivRealProdCLM_symm_realChart_inv realChart realChart_apply realChart_inv_involutive)

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {u : ℝ × ℝ → M}

/-- A finite-energy `J₀`-holomorphic plane `u` in a closed manifold is a sphere: read in the chart
`1 / z` at infinity and filled at `0` with its limit `q` at infinity, it is smooth on the whole
plane and `J₀`-holomorphic on the disc of radius `2`. -/
private theorem IsNondegenerate.exists_contMDiff_update_comp_inv (hω : ω.IsNondegenerate)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u)
    (hhol : ∀ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag =
      J₀.almostComplexStructureAt (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal))
    (hint : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) :
    ∃ q, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (update (fun y ↦ u (realChart (·⁻¹) y)) 0 q) ∧
      ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2,
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (update (fun y ↦ u (realChart (·⁻¹) y)) 0 q) y stdComplexLineImag =
          J₀.almostComplexStructureAt (update (fun y ↦ u (realChart (·⁻¹) y)) 0 q y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (update (fun y ↦ u (realChart (·⁻¹) y)) 0 q) y
              stdComplexLineReal) := by
  -- A Whitney embedding `e` of `M`, with respect to which `J₀` is uniformly tame.
  obtain ⟨n, e, he, he_inj, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he1 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 e := he.of_le (by simp)
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le
    (J := fun (_ : ℝ × ℝ) ↦ J₀.almostComplexStructureAt) (D := {0}) isCompact_singleton
    isCompact_univ (fun α _ ↦
      (Floer.contDiffOn_almostComplexInChartAt_const J₀ α (n := 0)).continuousOn.mono
        (prod_mono (subset_univ _) subset_rfl)) (fun _ _ x _ ↦ hJ₀ x) he1
  -- The removal of the singularity at infinity, on the disc of radius `2⁻¹⁻¹ = 2`.
  obtain ⟨q, -, hcont, hhol₂⟩ := hω.exists_tendsto_cocompact_and_contMDiffOn_update_comp_inv
    J₀ hJ₀ (fun x ↦ (he1 x).mdifferentiableAt one_ne_zero) he_inj.injective hc
    (fun x v ↦ hJc 0 rfl x (mem_univ x) v) (T := 2⁻¹) (hu.of_le (by simp)).contMDiffOn
    (fun z _ ↦ (ω.isComplexLinearMap_perturbedMFDeriv_zero_iff u z _).2 (hhol z))
    hint.integrableOn
  rw [inv_inv] at hcont hhol₂
  refine ⟨q, contMDiffOn_univ.1 (contMDiffOn_update_of_contMDiffOn_diff_singleton isOpen_univ
    (fun y hy ↦ ?_) (hcont.contMDiffAt ((isOpen_ball.preimage
      equivRealProdCLM.symm.continuous).mem_nhds (by simp)))),
    fun y hy ↦ (ω.isComplexLinearMap_perturbedMFDeriv_zero_iff _ y _).1 (hhol₂ y hy)⟩
  -- Off `0` the filled map is the composite of `u` with the inversion.
  have hy0 : equivRealProdCLM.symm y ≠ 0 := by simpa using hy.2
  exact ((hu _).comp y (contDiffAt_realChart_inv hy0).contMDiffAt).contMDiffWithinAt

/-- **Finite-energy planes in a closed weakly exact manifold are constant.** Let `ω` be a
nondegenerate two-form on a closed manifold `M` that is weakly exact, its integral over every
sphere vanishing (`TauCeti.IsWeaklyExact`), and let `J₀` be a smooth almost complex structure on
`M` tamed by `ω`. Then every `C¹` map `u : ℝ × ℝ → M` solving the Cauchy–Riemann equation
`∂ₜu = J₀(u) ∂ₛu` with integrable area density `ω(∂ₛu, ∂ₜu)` is constant. -/
theorem IsNondegenerate.exists_forall_eq_of_isWeaklyExact (hω : ω.IsNondegenerate)
    (hW : IsWeaklyExact ω.val)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hhol : ∀ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag =
      J₀ (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal))
    (hint : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) :
    ∃ x, ∀ z, u z = x := by
  -- The plane is smooth, by elliptic regularity, and it is a sphere: its expression `u₂` in the
  -- chart `1 / z` at infinity, filled at `0`, is smooth.
  have hu' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u :=
    contMDiff_of_mfderiv_stdComplexLineImag_eq hu hhol
  have hhol' (z : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag =
      J₀.almostComplexStructureAt (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal) :=
    (hhol z).trans (J₀.almostComplexStructureAt_apply _ _).symm
  obtain ⟨q, hu₂, hhol₂⟩ := hω.exists_contMDiff_update_comp_inv hJ₀ hu' hhol' hint
  set u₂ : ℝ × ℝ → M := update (fun y ↦ u (realChart (·⁻¹) y)) 0 q
  -- The square of the Euclidean norm, in real coordinates.
  have hsq (y : ℝ × ℝ) : y.1 ^ 2 + y.2 ^ 2 = ‖equivRealProdCLM.symm y‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, equivRealProdCLM_symm_apply, normSq_add_mul_I]
  -- The two hemispheres `u` and `u₂` are holomorphic discs with opposite boundary loops: on the
  -- unit circle the inversion is the complex conjugation.
  obtain ⟨x, hx⟩ := hω.exists_forall_eq_of_disc_pair hW (hu'.of_le (by simp))
    (hu₂.of_le (by simp)) (fun z ↦ J₀.almostComplexStructureAt (u z))
    (fun y ↦ J₀.almostComplexStructureAt (u₂ y)) (fun z _ ↦ hJ₀ _) (fun y _ ↦ hJ₀ _)
    (fun z _ ↦ hhol' z) (fun y hy ↦ hhol₂ y (by
      rw [mem_preimage, mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_two, ← hsq]
      linarith))
    fun t ↦ by
      set p : ℝ × ℝ := (Real.cos (2 * π * t), Real.sin (2 * π * t))
      have hp : ‖equivRealProdCLM.symm p‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← hsq, Real.cos_sq_add_sin_sq]
      have hne : p ≠ 0 := fun h ↦ by simp [h] at hp
      have hconj : equivRealProdCLM (starRingEnd ℂ (equivRealProdCLM.symm p)) =
          (Real.cos (2 * π * t), -Real.sin (2 * π * t)) := by
        apply Prod.ext <;> simp [p]
      simp only [u₂, update_of_ne hne, realChart_apply, inv_eq_conj hp, hconj]
  -- The first hemisphere covers the closed unit disc, the second its complement.
  refine ⟨x, fun z ↦ ?_⟩
  rcases le_or_gt (z.1 ^ 2 + z.2 ^ 2) 1 with hz | hz
  · exact (hx z hz).1
  · rw [hsq, one_lt_sq_iff₀ (norm_nonneg _)] at hz
    have hy : (realChart (·⁻¹) z).1 ^ 2 + (realChart (·⁻¹) z).2 ^ 2 ≤ 1 := by
      rw [hsq, norm_equivRealProdCLM_symm_realChart_inv, sq_le_one_iff₀ (by positivity)]
      exact inv_le_one_of_one_le₀ hz.le
    have hy0 : realChart (·⁻¹) z ≠ 0 := fun h ↦ by
      have := norm_equivRealProdCLM_symm_realChart_inv z
      rw [h, map_zero, norm_zero] at this
      exact (inv_pos.2 (one_pos.trans hz)).ne this
    have h₂ := (hx _ hy).2
    simp only [u₂, update_of_ne hy0, realChart_inv_involutive z] at h₂
    exact h₂

/-- **Finite-area bubbles in a closed weakly exact manifold have zero area.** Let `ω` be a
nondegenerate two-form on a closed manifold `M` that is weakly exact, and let `J` be structures on
the tangent spaces of `M`, tamed by `ω`, which are those of a smooth almost complex structure, as
is the structure frozen at a point of the domain of a Floer problem. Then every `C¹` map
`u : ℝ × ℝ → M` solving the Cauchy–Riemann equation `∂ₜu = J(u) ∂ₛu` whose area
`∫⁻ ω(∂ₛu, ∂ₜu)` is finite has area zero. So the lower bound by a positive quantum that the bubbles
of Gromov–Floer compactness satisfy cannot hold for any bubble in `M`. -/
theorem IsNondegenerate.lintegral_eval₂_eq_zero_of_isWeaklyExact (hω : ω.IsNondegenerate)
    (hW : IsWeaklyExact ω.val) {J : (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ x, (hω.symplecticFormAt x).Tames (J x))
    (hJ₀ : ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J x v = J₀ x v)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hCR : ∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I u y stdComplexLineImag =
      J (u y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u y stdComplexLineReal))
    (hfin : ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (u y)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u y stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u y stdComplexLineImag)) ≠ ⊤) :
    ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (u y)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u y stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u y stdComplexLineImag)) = 0 := by
  obtain ⟨J₀, hJJ₀⟩ := hJ₀
  have hJ₀t (x : M) : (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x) :=
    (AlmostComplexStructure.ext fun v ↦ (hJJ₀ x v).trans
      (J₀.almostComplexStructureAt_apply x v).symm : J x = _) ▸ hJt x
  have hCR₀ (y : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) I u y stdComplexLineImag =
      J₀ (u y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u y stdComplexLineReal) := (hCR y).trans (hJJ₀ _ _)
  -- The area density is nonnegative, so its finite integral makes it integrable.
  have hA0 (y : ℝ × ℝ) : 0 ≤ SmoothBundleForm.eval₂ ω (u y)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u y stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u y stdComplexLineImag) :=
    (hω.tames_iff.2 hJ₀t).eval₂_mfderiv_nonneg (hCR₀ y)
  -- In a weakly exact manifold the plane is constant, so its area density vanishes.
  obtain ⟨x, hx⟩ := hω.exists_forall_eq_of_isWeaklyExact hW hJ₀t hu hCR₀
    ⟨(ω.continuous_eval₂_mfderiv hu).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hA0)).2 hfin.lt_top⟩
  obtain rfl : u = fun _ ↦ x := funext hx
  have hd (y v : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun _ ↦ x) y v = 0 := by
    rw [mfderiv_const]
    exact zero_apply v
  simp only [hd, SmoothBundleForm.eval₂_self, ENNReal.ofReal_zero, lintegral_zero]

/-- **No bubble of positive quantum in a closed weakly exact manifold.** Let `ω` be a nondegenerate
two-form on a closed manifold `M` that is weakly exact, and let `J` be structures on the tangent
spaces of `M`, tamed by `ω`, which are those of a smooth almost complex structure. If a `C¹` map
`u : ℝ × ℝ → M` solving the Cauchy–Riemann equation `∂ₜu = J(u) ∂ₛu` has finite area
`∫⁻ ω(∂ₛu, ∂ₜu)` at least `κ`, then `κ ≤ 0`. This is the form in which Gromov–Floer compactness
rules out bubbling points: there every bubble has area at least a positive quantum, and at most the
finite mass lost at the bubbling point. -/
theorem IsNondegenerate.nonpos_of_ofReal_le_lintegral_eval₂_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hW : IsWeaklyExact ω.val)
    {J : (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ x, (hω.symplecticFormAt x).Tames (J x))
    (hJ₀ : ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J x v = J₀ x v)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hCR : ∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I u y stdComplexLineImag =
      J (u y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u y stdComplexLineReal))
    (hfin : ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (u y)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u y stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u y stdComplexLineImag)) ≠ ⊤) {κ : ℝ}
    (hκ : ENNReal.ofReal κ ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (u y)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u y stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u y stdComplexLineImag))) :
    κ ≤ 0 := by
  rwa [hω.lintegral_eval₂_eq_zero_of_isWeaklyExact hW hJt hJ₀ hu hCR hfin, nonpos_iff_eq_zero,
    ENNReal.ofReal_eq_zero] at hκ

/-- **No bubbling points in a closed weakly exact manifold.** Let `ω` be a nondegenerate two-form
on a closed manifold `M` that is weakly exact, and let `Z` be a finite set of points, each `z ∈ Z`
with a quantum `κ z > 0`. If every `z ∈ Z` carries a `C¹` plane `w`, solving the Cauchy–Riemann
equation `∂ₜw = J(w) ∂ₛw` for structures `J` on the tangent spaces of `M`, tamed by `ω`, which are
those of a smooth almost complex structure, and whose area `∫⁻ ω(∂ₛw, ∂ₜw)` is finite and at least
`κ z`, then `Z` is empty. This is the form in which the Gromov–Floer compactness theorems with
bubbles produce their bubbling points, so in `M` they produce none. -/
theorem IsNondegenerate.eq_empty_of_forall_exists_ofReal_le_lintegral_eval₂_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hW : IsWeaklyExact ω.val) {Y : Type*} {Z : Finset Y} {κ : Y → ℝ}
    (hκ : ∀ z ∈ Z, 0 < κ z)
    (hbub : ∀ z ∈ Z, ∃ (J : (x : M) → AlmostComplexStructure (TangentSpace I x)) (w : ℝ × ℝ → M),
      (∀ x, (hω.symplecticFormAt x).Tames (J x)) ∧
      (∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J x v = J₀ x v) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w ∧
      (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
        J (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
      ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
      ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≠ ⊤) :
    Z = ∅ :=
  Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    obtain ⟨J, w, hJt, hJ₀, hw, hwhol, hκw, hfin⟩ := hbub z hz
    exact (hκ z hz).not_ge
      (hω.nonpos_of_ofReal_le_lintegral_eval₂_of_isWeaklyExact hW hJt hJ₀ hw hwhol hfin hκw)

end TauCeti.SmoothTwoForm
