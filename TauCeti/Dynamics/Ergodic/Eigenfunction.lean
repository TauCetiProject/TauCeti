/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Dynamics.Ergodic.Function
public import TauCeti.Analysis.Normed.Operator.LinearIsometry.Eigenspace
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Eigenfunctions of the Koopman operator of an ergodic map

Let `T` preserve a measure `μ`. Composition with `T` is a linear isometry of `Lᵖ(μ)`, the Koopman
operator `U f = f ∘ T` (`MeasureTheory.Lp.compMeasurePreservingₗᵢ`). A class `f` lies in its
eigenspace for `c` exactly when `f ∘ T = c f` almost everywhere
(`MeasureTheory.Lp.mem_eigenspace_compMeasurePreservingₗᵢ_iff`), and every eigenvalue has modulus
one because `U` is an isometry (`LinearIsometry.norm_eq_one_of_hasEigenvalue`). The constants are
eigenfunctions for `1` (`MeasureTheory.Lp.hasEigenvector_compMeasurePreservingₗᵢ_const`), and for
`RCLike` scalars the conjugate of an eigenfunction for `c` is an eigenfunction for `conj c`
(`MeasureTheory.Lp.hasEigenvector_compMeasurePreservingₗᵢ_star`).

For an ergodic map the eigenfunctions, with values in a normed field, are rigid.

* An eigenfunction has constant nonzero modulus
  (`Ergodic.exists_ae_eq_const_norm_of_hasEigenvector`): its modulus is invariant under `T`, hence
  almost everywhere constant. In particular it is almost everywhere nonzero
  (`Ergodic.ae_ne_zero_of_hasEigenvector`).
* Every eigenvalue is simple (`Ergodic.eigenspace_eq_span_singleton`,
  `Ergodic.finrank_eigenspace_eq_one`): the quotient of two eigenfunctions for the same eigenvalue
  is invariant, hence constant. For a finite measure the eigenfunctions for `1` are the constants
  (`Ergodic.eigenspace_one_eq_span_const`).
* For complex scalars and a finite nonzero measure the eigenvalues form a subgroup of the unit
  circle (`Ergodic.koopmanEigenvalues`): since eigenfunctions have constant modulus, the product of
  eigenfunctions for `c` and `d` is in `Lᵖ(μ)` and is an eigenfunction for `c * d`
  (`Ergodic.hasEigenvalue_mul`), and the conjugate of an eigenfunction for `c` is one for
  `c⁻¹ = conj c`.

These are the facts on which the theory of ergodic maps with discrete spectrum rests: the
eigenvalue group is the invariant of the Halmos–von Neumann theorem.

## References

* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79, Springer,
  1982, Theorem 3.1.
-/

public section

noncomputable section

open Function MeasureTheory Module.End
open scoped ENNReal ComplexConjugate

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace MeasureTheory.Lp

/-! ### Eigenfunctions of the Koopman operator of a measure-preserving map -/

/-- A class `f` lies in the eigenspace for `c` of the Koopman operator `g ↦ g ∘ T` of a
measure-preserving map if and only if `f ∘ T = c • f` almost everywhere. -/
theorem mem_eigenspace_compMeasurePreservingₗᵢ_iff {𝕜 E : Type*} [NormedCommRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (hT : MeasurePreserving T μ μ)
    {c : 𝕜} {f : Lp E p μ} :
    f ∈ eigenspace (compMeasurePreservingₗᵢ 𝕜 T hT).toLinearMap c ↔ f ∘ T =ᵐ[μ] c • ⇑f := by
  rw [mem_eigenspace_iff, LinearIsometry.coe_toLinearMap, compMeasurePreservingₗᵢ_apply, Lp.ext_iff,
    (coeFn_compMeasurePreserving f hT).congr_left, (coeFn_smul c f).congr_right]

/-- For a finite nonzero measure, a nonzero constant is an eigenfunction for `1` of the Koopman
operator of a measure-preserving map. -/
theorem hasEigenvector_compMeasurePreservingₗᵢ_const {𝕜 E : Type*} [NormedCommRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [IsFiniteMeasure μ] [NeZero μ]
    (hT : MeasurePreserving T μ μ) {c : E} (hc : c ≠ 0) :
    HasEigenvector (compMeasurePreservingₗᵢ 𝕜 T hT).toLinearMap 1 (Lp.const p μ c) := by
  refine hasEigenvector_iff.2 ⟨mem_eigenspace_iff.2 ?_, fun h ↦ hc ?_⟩
  · rw [LinearIsometry.coe_toLinearMap, compMeasurePreservingₗᵢ_apply, compMeasurePreserving_const,
      one_smul]
  have h := congrArg norm h
  rw [Lp.norm_const _ _ _ (one_pos.trans_le Fact.out).ne', norm_zero, mul_eq_zero] at h
  refine norm_eq_zero.1 (h.resolve_right ?_)
  exact (Real.rpow_pos_of_pos (measureReal_univ_pos (μ := μ)) _).ne'

/-- The complex conjugate of an eigenfunction for `c` of the Koopman operator of a
measure-preserving map is an eigenfunction for `conj c`. -/
theorem hasEigenvector_compMeasurePreservingₗᵢ_star {𝕜 : Type*} [RCLike 𝕜]
    {hT : MeasurePreserving T μ μ} {c : 𝕜} {f : Lp 𝕜 p μ}
    (hf : HasEigenvector (compMeasurePreservingₗᵢ 𝕜 T hT).toLinearMap c f) :
    HasEigenvector (compMeasurePreservingₗᵢ 𝕜 T hT).toLinearMap (conj c) (star f) := by
  obtain ⟨hfc, hf0⟩ := hasEigenvector_iff.1 hf
  refine hasEigenvector_iff.2
    ⟨(mem_eigenspace_compMeasurePreservingₗᵢ_iff hT).2 ?_, fun h ↦ hf0 ?_⟩
  · filter_upwards [hT.quasiMeasurePreserving.ae_eq_comp (coeFn_star f), coeFn_star f,
      (mem_eigenspace_compMeasurePreservingₗᵢ_iff hT).1 hfc] with x h₁ h₂ h₃
    simp only [comp_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂ h₃ ⊢
    rw [h₁, h₂, h₃, star_mul', RCLike.star_def]
  · refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
    filter_upwards [coeFn_star f, Lp.eq_zero_iff_ae_eq_zero.1 h] with x h₁ h₂
    simpa [h₁] using h₂

end MeasureTheory.Lp

/-! ### Eigenfunctions of the Koopman operator of an ergodic map -/

namespace Ergodic

variable {𝕜 : Type*} [NormedField 𝕜] (h : Ergodic T μ)
include h

/-- **Eigenfunctions of an ergodic map have constant modulus.** An eigenfunction `f ∘ T = c f` in
`Lᵖ(μ)` of the Koopman operator of an ergodic map has almost everywhere constant, nonzero
modulus. -/
theorem exists_ae_eq_const_norm_of_hasEigenvector {c : 𝕜} {f : Lp 𝕜 p μ}
    (hf : HasEigenvector (Lp.compMeasurePreservingₗᵢ 𝕜 T h.toMeasurePreserving).toLinearMap c f) :
    ∃ r : ℝ, 0 < r ∧ (fun x ↦ ‖f x‖) =ᵐ[μ] const α r := by
  have hc := LinearIsometry.norm_eq_one_of_hasEigenvalue _ (hasEigenvalue_of_hasEigenvector hf)
  -- The modulus of `f` is invariant under `T`, hence almost everywhere constant.
  obtain ⟨r, hr⟩ := h.ae_eq_const_of_ae_eq_comp_ae (Lp.aestronglyMeasurable f).norm <| by
    filter_upwards [(Lp.mem_eigenspace_compMeasurePreservingₗᵢ_iff _).1
      (hasEigenvector_iff.1 hf).1] with x hx
    simp only [comp_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
    rw [hx, norm_mul, hc, one_mul]
  refine ⟨r, lt_of_not_ge fun hr0 ↦ (hasEigenvector_iff.1 hf).2
    (Lp.eq_zero_iff_ae_eq_zero.2 ?_), hr⟩
  -- A nonpositive constant modulus forces `f = 0`.
  filter_upwards [hr] with x hx
  rw [const_apply] at hx
  rw [Pi.zero_apply, ← norm_eq_zero]
  exact le_antisymm (hx.trans_le hr0) (norm_nonneg _)

/-- An eigenfunction of the Koopman operator of an ergodic map is almost everywhere nonzero. -/
theorem ae_ne_zero_of_hasEigenvector {c : 𝕜} {f : Lp 𝕜 p μ}
    (hf : HasEigenvector (Lp.compMeasurePreservingₗᵢ 𝕜 T h.toMeasurePreserving).toLinearMap c f) :
    ∀ᵐ x ∂μ, f x ≠ 0 := by
  obtain ⟨r, hr0, hr⟩ := h.exists_ae_eq_const_norm_of_hasEigenvector hf
  filter_upwards [hr] with x hx
  rw [← norm_ne_zero_iff, hx, const_apply]
  exact hr0.ne'

/-- **Eigenvalues of an ergodic map are simple.** If `f` is an eigenfunction for `c` of the Koopman
operator of an ergodic map, then the eigenspace for `c` is the line spanned by `f`. -/
theorem eigenspace_eq_span_singleton {c : 𝕜} {f : Lp 𝕜 p μ}
    (hf : HasEigenvector (Lp.compMeasurePreservingₗᵢ 𝕜 T h.toMeasurePreserving).toLinearMap c f) :
    eigenspace (Lp.compMeasurePreservingₗᵢ 𝕜 T h.toMeasurePreserving).toLinearMap c =
      Submodule.span 𝕜 {f} := by
  refine le_antisymm (fun g hg ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
    (hasEigenvector_iff.1 hf).1)
  have hc : c ≠ 0 := by
    rintro rfl
    simpa using LinearIsometry.norm_eq_one_of_hasEigenvalue _ (hasEigenvalue_of_hasEigenvector hf)
  have hf0 := h.ae_ne_zero_of_hasEigenvector hf
  -- The quotient `g / f` is invariant under `T`, hence almost everywhere a constant `a`.
  obtain ⟨a, ha⟩ := h.ae_eq_const_of_ae_eq_comp_ae
    ((Lp.aestronglyMeasurable g).div₀ (Lp.aestronglyMeasurable f)) <| by
    filter_upwards [(Lp.mem_eigenspace_compMeasurePreservingₗᵢ_iff _).1 hg,
      (Lp.mem_eigenspace_compMeasurePreservingₗᵢ_iff _).1 (hasEigenvector_iff.1 hf).1]
      with x hgx hfx
    simp only [comp_apply, Pi.smul_apply, Pi.div_apply, smul_eq_mul] at hgx hfx ⊢
    rw [hgx, hfx, mul_div_mul_left _ _ hc]
  refine Submodule.mem_span_singleton.2 ⟨a, Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_smul a f, ha, hf0] with x hx hax hfx
  simp only [hx, Pi.smul_apply, smul_eq_mul, const_apply, Pi.div_apply] at hax ⊢
  rw [← hax, div_mul_cancel₀ _ hfx]

/-- **Eigenvalues of an ergodic map are simple.** Every eigenvalue of the Koopman operator of an
ergodic map has a one-dimensional eigenspace. -/
theorem finrank_eigenspace_eq_one {c : 𝕜}
    (hc : HasEigenvalue (Lp.compMeasurePreservingₗᵢ (E := 𝕜) (p := p) 𝕜 T
      h.toMeasurePreserving).toLinearMap c) :
    Module.finrank 𝕜 (eigenspace (Lp.compMeasurePreservingₗᵢ (E := 𝕜) (p := p) 𝕜 T
      h.toMeasurePreserving).toLinearMap c) = 1 := by
  obtain ⟨f, hf⟩ := hc.exists_hasEigenvector
  rw [h.eigenspace_eq_span_singleton hf, finrank_span_singleton (hasEigenvector_iff.1 hf).2]

/-- For an ergodic map preserving a finite measure, the eigenfunctions of the Koopman operator for
the eigenvalue `1`, that is its fixed vectors, are the constants. -/
theorem eigenspace_one_eq_span_const [IsFiniteMeasure μ] :
    eigenspace (Lp.compMeasurePreservingₗᵢ (E := 𝕜) (p := p) 𝕜 T h.toMeasurePreserving).toLinearMap
      1 = Submodule.span 𝕜 {Lp.const p μ (1 : 𝕜)} := by
  rcases eq_zero_or_neZero μ with rfl | _
  · exact Subsingleton.elim _ _
  exact h.eigenspace_eq_span_singleton
    (Lp.hasEigenvector_compMeasurePreservingₗᵢ_const _ one_ne_zero)

/-- The product of eigenfunctions of the Koopman operator of an ergodic map for `c` and `d` gives
an eigenfunction for `c * d`, so `c * d` is an eigenvalue. -/
theorem hasEigenvalue_mul {c d : 𝕜}
    (hc : HasEigenvalue (Lp.compMeasurePreservingₗᵢ (E := 𝕜) (p := p) 𝕜 T
      h.toMeasurePreserving).toLinearMap c)
    (hd : HasEigenvalue (Lp.compMeasurePreservingₗᵢ (E := 𝕜) (p := p) 𝕜 T
      h.toMeasurePreserving).toLinearMap d) :
    HasEigenvalue (Lp.compMeasurePreservingₗᵢ (E := 𝕜) (p := p) 𝕜 T
      h.toMeasurePreserving).toLinearMap (c * d) := by
  obtain ⟨f, hf⟩ := hc.exists_hasEigenvector
  obtain ⟨g, hg⟩ := hd.exists_hasEigenvector
  obtain ⟨s, -, hgs⟩ := h.exists_ae_eq_const_norm_of_hasEigenvector hg
  -- `g` has constant modulus `s`, so `f * g` is dominated by `s * |f|` and lies in `Lᵖ(μ)`.
  have hmem : MemLp (fun x ↦ f x * g x) p μ := by
    refine (Lp.memLp f).of_le_mul (c := s)
      ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable g)) ?_
    filter_upwards [hgs] with x hx
    rw [norm_mul, hx, const_apply, mul_comm]
  refine hasEigenvalue_of_hasEigenvector (x := hmem.toLp _) (hasEigenvector_iff.2 ⟨?_, ?_⟩)
  · refine (Lp.mem_eigenspace_compMeasurePreservingₗᵢ_iff _).2 ?_
    filter_upwards [h.quasiMeasurePreserving.ae_eq_comp hmem.coeFn_toLp, hmem.coeFn_toLp,
      (Lp.mem_eigenspace_compMeasurePreservingₗᵢ_iff _).1 (hasEigenvector_iff.1 hf).1,
      (Lp.mem_eigenspace_compMeasurePreservingₗᵢ_iff _).1 (hasEigenvector_iff.1 hg).1]
      with x h₁ h₂ hfx hgx
    simp only [comp_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂ hfx hgx ⊢
    rw [h₁, h₂, hfx, hgx]
    ring
  · -- If `f * g` vanished, then `f` would vanish, since `g` has nonzero constant modulus.
    refine fun h0 ↦ (hasEigenvector_iff.1 hf).2 (Lp.eq_zero_iff_ae_eq_zero.2 ?_)
    filter_upwards [hmem.coeFn_toLp, Lp.eq_zero_iff_ae_eq_zero.1 h0,
      h.ae_ne_zero_of_hasEigenvector hg] with x h₁ h₂ hgx
    exact (mul_eq_zero.1 (h₁.symm.trans h₂)).resolve_right hgx

end Ergodic

namespace Ergodic

variable [IsFiniteMeasure μ] [NeZero μ]

/-- **The eigenvalues of an ergodic map form a subgroup of the circle.** For an ergodic map
preserving a finite nonzero measure, the eigenvalues of the Koopman operator `f ↦ f ∘ T` on
`Lᵖ(μ)`, which lie on the unit circle, form a subgroup of the circle group. -/
def koopmanEigenvalues (h : Ergodic T μ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Subgroup Circle where
  carrier := {z | HasEigenvalue (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := p) ℂ T
    h.toMeasurePreserving).toLinearMap z}
  one_mem' := hasEigenvalue_of_hasEigenvector
    (Lp.hasEigenvector_compMeasurePreservingₗᵢ_const _ one_ne_zero)
  mul_mem' hz hw := by
    simpa only [Set.mem_ofPred_eq, Circle.coe_mul] using h.hasEigenvalue_mul hz hw
  inv_mem' {z} hz := by
    obtain ⟨f, hf⟩ := HasEigenvalue.exists_hasEigenvector hz
    simpa only [Set.mem_ofPred_eq, Circle.coe_inv_eq_conj] using
      hasEigenvalue_of_hasEigenvector (Lp.hasEigenvector_compMeasurePreservingₗᵢ_star hf)

/-- A point of the circle lies in `Ergodic.koopmanEigenvalues` exactly when it is an eigenvalue of
the Koopman operator. -/
@[simp]
theorem mem_koopmanEigenvalues_iff (h : Ergodic T μ) {z : Circle} :
    z ∈ h.koopmanEigenvalues p ↔ HasEigenvalue (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := p) ℂ T
      h.toMeasurePreserving).toLinearMap z :=
  Iff.rfl

/-- The complex eigenvalues of the Koopman operator of an ergodic map preserving a finite nonzero
measure are exactly the images of the elements of `Ergodic.koopmanEigenvalues`. -/
theorem image_coe_koopmanEigenvalues (h : Ergodic T μ) :
    ((↑) : Circle → ℂ) '' (h.koopmanEigenvalues p : Set Circle) = {c | HasEigenvalue
      (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := p) ℂ T h.toMeasurePreserving).toLinearMap c} := by
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun z hz ↦ h.mem_koopmanEigenvalues_iff.1 hz)
    fun c hc ↦ ?_
  have hc1 := LinearIsometry.norm_eq_one_of_hasEigenvalue _ hc
  exact ⟨⟨c, mem_sphere_zero_iff_norm.2 hc1⟩, h.mem_koopmanEigenvalues_iff.2 hc, rfl⟩

end Ergodic
