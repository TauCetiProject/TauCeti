/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Norm
public import TauCeti.Analysis.CStarAlgebra.State.Space
import TauCeti.Analysis.CStarAlgebra.MaxTensor.Comparison
import TauCeti.Analysis.CStarAlgebra.MinTensor.CrossNorm
import TauCeti.Analysis.CStarAlgebra.Representation.Domination
import TauCeti.Analysis.CStarAlgebra.Representation.VectorFunctional
import TauCeti.Analysis.CStarAlgebra.State.Excision
import TauCeti.Analysis.CStarAlgebra.State.Unitization
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# The minimal norm is the least C*-norm

Let `A` and `B` be C*-algebras, unital or not. A C*-norm on the algebraic tensor product
`A ⊗[ℂ] B` is presented as `y ↦ ‖Ψ y‖` for an injective star homomorphism `Ψ : A ⊗[ℂ] B → D` into a
normed star algebra `D` with the C*-identity, which need not be complete. This file proves
Takesaki's theorem that the minimal norm is the least of them,
`‖y‖_min ≤ ‖Ψ y‖` (`TauCeti.minTensorNorm_le_norm_apply_of_injective`). Together with the cross-norm
property (`TauCeti.norm_apply_tmul_of_injective`) and, for unital `A` and `B`, the bound
`‖Ψ y‖ ≤ ‖y‖_max` (`NonUnitalStarAlgHom.norm_apply_le_maxTensorNorm`), this is the comparison of
C*-norms on `A ⊗[ℂ] B`.

## The proof

For functionals `φ` of `A` and `ψ` of `B`, the product functional `φ ⊗ ψ` sends `a ⊗ b` to
`φ a * ψ b`.

* **Pure states.** Let `φ` and `ψ` be the restrictions to `A` and `B` of pure states of the
  unitizations, both nonzero. A net excising a pure state `χ` of `Unitization ℂ A`
  (`TauCeti.exists_tendsto_excision_of_mem_extremePoints_stateSpace`), used to compress some `e ≥ 0`
  in `A` with `χ e ≠ 0`, gives a net `g` in `A` with `‖g‖ → 1` that excises `φ`; let `h` be such a
  net for `ψ`. Then
  `(g ⊗ h) * y * (g ⊗ h) - (φ ⊗ ψ) y • (g * g ⊗ h * h)` tends to `0` in the C*-norm, and
  `‖Ψ (g * g ⊗ h * h)‖ = ‖g‖ ^ 2 * ‖h‖ ^ 2` tends to `1` because every C*-norm is a cross norm. So
  `|(φ ⊗ ψ) y| ≤ ‖Ψ y‖`.
* **States.** The bound passes to convex combinations and weak-* limits, so by the Krein–Milman
  theorem it holds for the restrictions of all states of the unitizations. These include all states
  of `A` and `B` (`TauCeti.norm_dualDistrib_le_of_mem_stateSpace`), and the bound scales to positive
  functionals (`TauCeti.norm_dualDistrib_toContinuousLinearMap_le`).
* **Representations.** For representations `π` and `ρ`, the functional `z ↦ ⟪ζ, (π ⊗ ρ) z ζ⟫` of a
  pure tensor `ζ = ξ ⊗ η` is the product of the vector functionals of `ξ` and `η`, so
  `‖(π ⊗ ρ) z ζ‖ ≤ ‖ξ‖ ‖η‖ ‖Ψ z‖`. Pure tensors span a dense subspace, and
  `NonUnitalStarAlgHom.norm_apply_le_of_forall_exists_norm_apply_apply_le` gives
  `‖(π ⊗ ρ) z‖ ≤ ‖Ψ z‖`.

## References

* C. A. Akemann, J. Anderson, G. K. Pedersen, *Excising states of C*-algebras*, Canad. J. Math. 38
  (1986), 1239–1260, for the excision of pure states.
* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  II.9.5.1–II.9.5.2.
* M. Takesaki, *Theory of Operator Algebras I*, Chapter IV, §4.
-/

public section

noncomputable section

open Filter TensorProduct WeakDual UniformSpace
open scoped ComplexOrder CStarAlgebra InnerProductSpace Topology

universe u v w

namespace TauCeti

variable {A : Type u} {B : Type v} {D : Type w} [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B] [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace ℂ D]

section StateSpace

variable [PartialOrder A] [StarOrderedRing A]

/-- Let `χ` be a pure state of `Unitization ℂ A` that does not vanish on `A`. Compressing an element
`e ≥ 0` of `A` with `χ e ≠ 0` by a net excising `χ` gives a net `g ≥ 0` in `A` whose norms tend to
`‖χ e‖`, with `g * a * g - χ a • (g * g) → 0` for every `a : A`. -/
private theorem exists_tendsto_norm_and_excision {χ : WeakDual ℂ (Unitization ℂ A)}
    (hχ : χ ∈ (stateSpace (Unitization ℂ A)).extremePoints ℝ) {a₀ : A}
    (ha₀ : χ (a₀ : Unitization ℂ A) ≠ 0) :
    ∃ (g : Finset (Unitization ℂ A) × ℕ → A) (c : ℝ), c ≠ 0 ∧ (∀ i, 0 ≤ g i) ∧
      Tendsto (fun i ↦ ‖g i‖) atTop (𝓝 c) ∧ ∀ a : A,
        Tendsto (fun i ↦ g i * a * g i - χ (a : Unitization ℂ A) • (g i * g i)) atTop (𝓝 0) := by
  obtain ⟨g, hg₀, hg₁, hgχ, hg⟩ := exists_tendsto_excision_of_mem_extremePoints_stateSpace hχ
  obtain ⟨e, he₀, hχe⟩ : ∃ e : A, 0 ≤ e ∧ χ (e : Unitization ℂ A) ≠ 0 := by
    refine ⟨star a₀ * a₀, star_mul_self_nonneg a₀, fun h ↦ ha₀ ?_⟩
    have h' := norm_apply_sq_le_of_mem_stateSpace hχ.1 (a₀ : Unitization ℂ A)
    have hstar : star (a₀ : Unitization ℂ A) * a₀ = (star a₀ * a₀ : A) := by simp
    rw [hstar, h, norm_zero] at h'
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h' (sq_nonneg _)))
  obtain ⟨G, hG⟩ : ∃ G : Finset (Unitization ℂ A) × ℕ → A,
      ∀ i, (G i : Unitization ℂ A) = g i * e * g i :=
    ⟨fun i ↦ (g i * e * g i).snd, fun i ↦ Unitization.ext (by simp) rfl⟩
  refine ⟨G, ‖χ (e : Unitization ℂ A)‖, norm_ne_zero_iff.2 hχe, fun i ↦ ?_, ?_, fun a ↦ ?_⟩
  · rw [← Unitization.inr_nonneg_iff ℂ, hG]
    exact (IsSelfAdjoint.of_nonneg (hg₀ i)).conjugate_nonneg ((Unitization.inr_nonneg_iff ℂ).2 he₀)
  · -- `g * e * g` is close to `χ e • (g * g)`, and `‖g‖ → 1`
    have h₁ : Tendsto (fun i ↦ ‖g i‖) atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hgχ.norm) tendsto_const_nhds
        (fun i ↦ norm_apply_le_of_mem_stateSpace hχ.1 (g i)) hg₁
    have h₂ : Tendsto (fun i ↦ ‖χ (e : Unitization ℂ A) • (g i * g i)‖) atTop
        (𝓝 ‖χ (e : Unitization ℂ A)‖) := by
      simpa [norm_smul, (IsSelfAdjoint.of_nonneg (hg₀ _)).norm_mul_self] using
        (h₁.pow 2).const_mul ‖χ (e : Unitization ℂ A)‖
    have h₃ : Tendsto (fun i ↦ ‖g i * e * g i‖ - ‖χ (e : Unitization ℂ A) • (g i * g i)‖) atTop
        (𝓝 0) :=
      squeeze_zero_norm (fun i ↦ (Real.norm_eq_abs _).trans_le (abs_norm_sub_norm_le _ _))
        (by simpa using (hg e).norm)
    refine (zero_add ‖χ (e : Unitization ℂ A)‖ ▸ h₃.add h₂).congr fun i ↦ ?_
    rw [sub_add_cancel, ← hG, Unitization.norm_inr]
  · refine squeeze_zero_norm (a := fun i ↦ ‖e‖ *
      ‖g i * a * g i - χ (a : Unitization ℂ A) • (g i * g i)‖ * ‖e‖) (fun i ↦ ?_)
      (by simpa using ((hg a).norm.const_mul ‖e‖).mul_const ‖e‖)
    have hfac : ((G i * a * G i - χ (a : Unitization ℂ A) • (G i * G i) : A) : Unitization ℂ A) =
        g i * e * (g i * a * g i - χ (a : Unitization ℂ A) • (g i * g i)) * (e * g i) := by
      rw [Unitization.inr_sub, Unitization.inr_smul, Unitization.inr_mul, Unitization.inr_mul,
        Unitization.inr_mul, hG]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [← Unitization.norm_inr (𝕜 := ℂ), hfac]
    have he : ‖(e : Unitization ℂ A)‖ ≤ ‖e‖ := (Unitization.norm_inr e).le
    exact norm_mul_le_of_le (norm_mul_le_of_le ((norm_mul_le_of_le (hg₁ i) he).trans_eq
      (one_mul _)) le_rfl) ((norm_mul_le_of_le he (hg₁ i)).trans_eq (mul_one _))

/-- **Excision of the restriction of a pure state of the unitization.** Let `χ` be a pure state of
`Unitization ℂ A` that does not vanish on `A`. There is a net of elements `0 ≤ g ≤ 1` of `A` with
`‖g‖ → 1` and `g * a * g - χ a • (g * g) → 0` for every `a : A`. -/
private theorem exists_tendsto_excision_of_apply_inr_ne_zero {χ : WeakDual ℂ (Unitization ℂ A)}
    (hχ : χ ∈ (stateSpace (Unitization ℂ A)).extremePoints ℝ) {a₀ : A}
    (ha₀ : χ (a₀ : Unitization ℂ A) ≠ 0) :
    ∃ g : Finset (Unitization ℂ A) × ℕ → A, (∀ i, 0 ≤ g i) ∧ (∀ i, ‖g i‖ ≤ 1) ∧
      Tendsto (fun i ↦ ‖g i‖) atTop (𝓝 1) ∧ ∀ a : A,
        Tendsto (fun i ↦ g i * a * g i - χ (a : Unitization ℂ A) • (g i * g i)) atTop (𝓝 0) := by
  obtain ⟨G, c, hc, hG₀, hnorm, hlim⟩ := exists_tendsto_norm_and_excision hχ ha₀
  refine ⟨fun i ↦ ‖G i‖⁻¹ • G i, fun i ↦ smul_nonneg (by positivity) (hG₀ i), fun i ↦ ?_, ?_,
    fun a ↦ ?_⟩
  · exact norm_inv_norm_smul_le_one (G i)
  · simpa [norm_smul, hc] using (hnorm.inv₀ hc).mul hnorm
  · have h := ((hnorm.inv₀ hc).pow 2).smul (hlim a)
    rw [smul_zero] at h
    refine h.congr fun i ↦ ?_
    rw [smul_sub, smul_mul_assoc, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_comm (χ (a : Unitization ℂ A)), sq]

/-- A bound for product functionals in the first variable passes from the restrictions to `A` of the
pure states of `Unitization ℂ A` to all states of `A`. -/
private theorem norm_dualDistrib_le_of_forall_mem_extremePoints (ψ : Module.Dual ℂ B) (y : A ⊗[ℂ] B)
    {r : ℝ} (h : ∀ χ ∈ (stateSpace (Unitization ℂ A)).extremePoints ℝ,
      ‖dualDistrib ℂ A B ((toStrongDual (pullbackFunctional A
        (Unitization.inrNonUnitalStarAlgHom ℂ A) χ) : A →ₗ[ℂ] ℂ) ⊗ₜ ψ) y‖ ≤ r)
    {φ : WeakDual ℂ A} (hφ : φ ∈ stateSpace A) :
    ‖dualDistrib ℂ A B ((toStrongDual φ : A →ₗ[ℂ] ℂ) ⊗ₜ ψ) y‖ ≤ r := by
  let T : WeakDual ℂ (Unitization ℂ A) →L[ℂ] WeakDual ℂ A :=
    pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A)
  set S : Set (WeakDual ℂ (Unitization ℂ A)) :=
    {χ | ‖dualDistrib ℂ A B ((toStrongDual (T χ) : A →ₗ[ℂ] ℂ) ⊗ₜ ψ) y‖ ≤ r} with hS
  have hlin : IsLinearMap ℝ fun χ : WeakDual ℂ (Unitization ℂ A) ↦
      dualDistrib ℂ A B ((toStrongDual (T χ) : A →ₗ[ℂ] ℂ) ⊗ₜ ψ) y :=
    { map_add χ₁ χ₂ := by
        rw [map_add T, map_add, ContinuousLinearMap.toLinearMap_add, add_tmul, map_add,
          LinearMap.add_apply]
      map_smul c χ := by
        have h : (toStrongDual (T (c • χ)) : A →ₗ[ℂ] ℂ) =
            (c : ℂ) • (toStrongDual (T χ) : A →ₗ[ℂ] ℂ) := by
          ext a
          simp [T]
        rw [h, ← smul_tmul', map_smul, LinearMap.smul_apply, Complex.coe_smul] }
  have hconv : Convex ℝ S := by
    convert (convex_closedBall (0 : ℂ) r).is_linear_preimage hlin using 1
    ext φ
    simp [hS]
  have hclosed : IsClosed S :=
    isClosed_le ((continuous_dualDistrib_toStrongDual_tmul ψ y).comp T.continuous).norm
      continuous_const
  have hle : stateSpace (Unitization ℂ A) ⊆ S := by
    rw [← closure_convexHull_extremePoints_stateSpace]
    exact closure_minimal (convexHull_min h hconv) hclosed
  obtain ⟨χ, hχ, rfl⟩ := surjOn_pullbackFunctional_inr_stateSpace hφ
  exact hle hχ

end StateSpace

/-- The error of excising an elementary tensor by an elementary tensor, in terms of the errors in
the two factors. -/
private theorem norm_apply_compress_tmul_sub_le (Ψ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D) {g : A} {h : B}
    (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) (a : A) (b : B) (c d : ℂ) :
    ‖Ψ (g ⊗ₜ h * a ⊗ₜ b * g ⊗ₜ h - (c * d) • (g ⊗ₜ h * g ⊗ₜ h))‖ ≤
      ‖g * a * g - c • (g * g)‖ * ‖b‖ + ‖c‖ * ‖h * b * h - d • (h * h)‖ := by
  have hsplit : g ⊗ₜ h * a ⊗ₜ b * g ⊗ₜ h - (c * d) • (g ⊗ₜ[ℂ] h * g ⊗ₜ h) =
      (g * a * g - c • (g * g)) ⊗ₜ (h * b * h) +
        (c • (g * g)) ⊗ₜ (h * b * h - d • (h * h)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, sub_tmul, tmul_sub, smul_tmul', tmul_smul,
      smul_smul]
    rw [sub_add_sub_cancel, mul_comm d]
  have hhb : ‖h * b * h‖ ≤ ‖b‖ := by
    simpa using norm_mul_le_of_le (norm_mul_le_of_le hh (le_refl ‖b‖)) hh
  have hgg : ‖c • (g * g)‖ ≤ ‖c‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using norm_mul_le_of_le hg hg)
  rw [hsplit, map_add]
  refine norm_add_le_of_le ((Ψ.norm_apply_tmul_le _ _).trans ?_)
    ((Ψ.norm_apply_tmul_le _ _).trans ?_) <;> gcongr

/-- If the nets `g` and `h` excise `φ` and `ψ`, then the net `g ⊗ h` excises the product functional
`φ ⊗ ψ` on `A ⊗[ℂ] B`, in the seminorm of any star homomorphism. -/
private theorem tendsto_compress_sub (Ψ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D) (φ : WeakDual ℂ A)
    (ψ : WeakDual ℂ B) {ι : Type*} {l : Filter ι} {g : ι → A} {h : ι → B}
    (hg₁ : ∀ i, ‖g i‖ ≤ 1) (hh₁ : ∀ i, ‖h i‖ ≤ 1)
    (hg : ∀ a, Tendsto (fun i ↦ g i * a * g i - φ a • (g i * g i)) l (𝓝 0))
    (hh : ∀ b, Tendsto (fun i ↦ h i * b * h i - ψ b • (h i * h i)) l (𝓝 0)) (z : A ⊗[ℂ] B) :
    Tendsto (fun i ↦ Ψ (g i ⊗ₜ h i * z * g i ⊗ₜ h i - dualDistrib ℂ A B
      ((toStrongDual φ : A →ₗ[ℂ] ℂ) ⊗ₜ (toStrongDual ψ : B →ₗ[ℂ] ℂ)) z •
        (g i ⊗ₜ h i * g i ⊗ₜ h i))) l (𝓝 0) := by
  induction z using TensorProduct.inductionOn with
  | add x z hx hz =>
    have h := hx.add hz
    rw [add_zero] at h
    refine h.congr fun i ↦ ?_
    rw [← map_add]
    congr 1
    rw [map_add, add_smul, mul_add, add_mul]
    abel
  | tmul a b =>
    have hω : dualDistrib ℂ A B ((toStrongDual φ : A →ₗ[ℂ] ℂ) ⊗ₜ (toStrongDual ψ : B →ₗ[ℂ] ℂ))
        (a ⊗ₜ b) = φ a * ψ b := by simp
    simp only [hω]
    refine squeeze_zero_norm
      (fun i ↦ norm_apply_compress_tmul_sub_le Ψ (hg₁ i) (hh₁ i) a b (φ a) (ψ b)) ?_
    simpa using ((hg a).norm.mul_const ‖b‖).add ((hh b).norm.const_mul ‖φ a‖)

omit [CStarRing D] in
/-- If compression by a contraction `G` replaces `y` by `c • (G * G)` up to an error, then `‖c‖` is
controlled by `‖Ψ y‖` and the error. -/
private theorem norm_mul_norm_apply_mul_self_le (Ψ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D) {G : A ⊗[ℂ] B}
    (hG : ‖Ψ G‖ ≤ 1) (y : A ⊗[ℂ] B) (c : ℂ) :
    ‖c‖ * ‖Ψ (G * G)‖ ≤ ‖Ψ y‖ + ‖Ψ (G * y * G - c • (G * G))‖ := by
  have hGy : ‖Ψ (G * y * G)‖ ≤ ‖Ψ y‖ := by
    rw [map_mul, map_mul]
    simpa using norm_mul_le_of_le (norm_mul_le_of_le hG (le_refl ‖Ψ y‖)) hG
  rw [← norm_smul, ← map_smul]
  refine le_trans ?_ (add_le_add_left hGy _)
  rw [map_sub]
  exact norm_le_norm_add_norm_sub _ _

section Order

variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

/-- The product functional of the restrictions of two pure states of the unitizations is contractive
for every C*-norm. -/
private theorem norm_dualDistrib_le_of_mem_extremePoints {Ψ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D}
    (hΨ : Function.Injective Ψ) {χ : WeakDual ℂ (Unitization ℂ A)}
    {ω : WeakDual ℂ (Unitization ℂ B)}
    (hχ : χ ∈ (stateSpace (Unitization ℂ A)).extremePoints ℝ)
    (hω : ω ∈ (stateSpace (Unitization ℂ B)).extremePoints ℝ) (y : A ⊗[ℂ] B) :
    ‖dualDistrib ℂ A B
      ((toStrongDual (pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) χ) :
          A →ₗ[ℂ] ℂ) ⊗ₜ
        (toStrongDual (pullbackFunctional B (Unitization.inrNonUnitalStarAlgHom ℂ B) ω) :
          B →ₗ[ℂ] ℂ)) y‖ ≤ ‖Ψ y‖ := by
  classical
  set φ := pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) χ with hφ
  set ψ := pullbackFunctional B (Unitization.inrNonUnitalStarAlgHom ℂ B) ω with hψ
  -- a functional that vanishes makes the product functional vanish
  by_cases hφ₀ : ∃ a : A, χ (a : Unitization ℂ A) ≠ 0
  swap
  · have h : (toStrongDual φ : A →ₗ[ℂ] ℂ) = 0 :=
      LinearMap.ext fun a ↦ by simpa [hφ] using not_not.1 fun h ↦ hφ₀ ⟨a, h⟩
    simp [h]
  by_cases hψ₀ : ∃ b : B, ω (b : Unitization ℂ B) ≠ 0
  swap
  · have h : (toStrongDual ψ : B →ₗ[ℂ] ℂ) = 0 :=
      LinearMap.ext fun b ↦ by simpa [hψ] using not_not.1 fun h ↦ hψ₀ ⟨b, h⟩
    simp [h]
  obtain ⟨g, hg₀, hg₁, hgn, hg⟩ :=
    exists_tendsto_excision_of_apply_inr_ne_zero hχ hφ₀.choose_spec
  obtain ⟨h, hh₀, hh₁, hhn, hh⟩ :=
    exists_tendsto_excision_of_apply_inr_ne_zero hω hψ₀.choose_spec
  have hl₁ : Tendsto Prod.fst ((atTop : Filter (Finset (Unitization ℂ A) × ℕ)) ×ˢ
    (atTop : Filter (Finset (Unitization ℂ B) × ℕ))) atTop := tendsto_fst
  have hl₂ : Tendsto Prod.snd ((atTop : Filter (Finset (Unitization ℂ A) × ℕ)) ×ˢ
    (atTop : Filter (Finset (Unitization ℂ B) × ℕ))) atTop := tendsto_snd
  have hexc := tendsto_compress_sub Ψ φ ψ (fun i ↦ hg₁ (Prod.fst i)) (fun i ↦ hh₁ (Prod.snd i))
    (fun a ↦ (show Tendsto (fun i ↦ g i * a * g i - φ a • (g i * g i)) atTop (𝓝 0) by
      simpa [hφ] using hg a).comp hl₁)
    (fun b ↦ (show Tendsto (fun i ↦ h i * b * h i - ψ b • (h i * h i)) atTop (𝓝 0) by
      simpa [hψ] using hh b).comp hl₂) y
  -- compare norms, and let the net run
  have hnorm i : ‖Ψ (g (Prod.fst i) ⊗ₜ h (Prod.snd i) * g (Prod.fst i) ⊗ₜ h (Prod.snd i))‖ =
      ‖g i.1‖ ^ 2 * ‖h i.2‖ ^ 2 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, norm_apply_tmul_of_injective hΨ,
      (IsSelfAdjoint.of_nonneg (hg₀ i.1)).norm_mul_self,
      (IsSelfAdjoint.of_nonneg (hh₀ i.2)).norm_mul_self]
  have hG i : ‖Ψ (g (Prod.fst i) ⊗ₜ h (Prod.snd i))‖ ≤ 1 :=
    (Ψ.norm_apply_tmul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hg₁ i.1)).trans (hh₁ i.2))
  have hle := fun i ↦ norm_mul_norm_apply_mul_self_le Ψ (hG i) y (dualDistrib ℂ A B
    ((toStrongDual φ : A →ₗ[ℂ] ℂ) ⊗ₜ (toStrongDual ψ : B →ₗ[ℂ] ℂ)) y)
  simp only [hnorm] at hle
  simpa using le_of_tendsto_of_tendsto' ((((hgn.comp hl₁).pow 2).mul
    ((hhn.comp hl₂).pow 2)).const_mul _) (hexc.norm.const_add ‖Ψ y‖) hle

/-- **Products of states are contractive for every C*-norm.** For an injective star homomorphism
`Ψ` from `A ⊗[ℂ] B` into a normed star algebra with the C*-identity and states `φ` of `A` and `ψ`
of `B`, the functional
`a ⊗ b ↦ φ a * ψ b` is bounded by `y ↦ ‖Ψ y‖`. -/
theorem norm_dualDistrib_le_of_mem_stateSpace {Ψ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D}
    (hΨ : Function.Injective Ψ) {φ : WeakDual ℂ A} {ψ : WeakDual ℂ B} (hφ : φ ∈ stateSpace A)
    (hψ : ψ ∈ stateSpace B) (y : A ⊗[ℂ] B) :
    ‖dualDistrib ℂ A B
      ((toStrongDual φ : A →ₗ[ℂ] ℂ) ⊗ₜ (toStrongDual ψ : B →ₗ[ℂ] ℂ)) y‖ ≤ ‖Ψ y‖ := by
  have hcomm (φ : Module.Dual ℂ A) (ψ : Module.Dual ℂ B) :
      dualDistrib ℂ B A (ψ ⊗ₜ φ) (TensorProduct.comm ℂ A B y) = dualDistrib ℂ A B (φ ⊗ₜ ψ) y := by
    rw [dualDistrib_apply_comm, TensorProduct.comm_tmul]
  refine norm_dualDistrib_le_of_forall_mem_extremePoints _ y (fun χ hχ ↦ ?_) hφ
  rw [← hcomm]
  refine norm_dualDistrib_le_of_forall_mem_extremePoints _ _ (fun ω hω ↦ ?_) hψ
  rw [hcomm]
  exact norm_dualDistrib_le_of_mem_extremePoints hΨ hχ hω y

/-- **Products of positive functionals are bounded for every C*-norm**, by the product of their
norms: `‖(φ ⊗ ψ) y‖ ≤ ‖φ‖ * ‖ψ‖ * ‖Ψ y‖` for an injective star homomorphism `Ψ` from `A ⊗[ℂ] B`
into a normed star algebra with the C*-identity. -/
theorem norm_dualDistrib_toContinuousLinearMap_le {Ψ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D}
    (hΨ : Function.Injective Ψ) (φ : A →P[ℂ] ℂ) (ψ : B →P[ℂ] ℂ) (y : A ⊗[ℂ] B) :
    ‖dualDistrib ℂ A B
      (((φ : A →L[ℂ] ℂ) : A →ₗ[ℂ] ℂ) ⊗ₜ ((ψ : B →L[ℂ] ℂ) : B →ₗ[ℂ] ℂ)) y‖ ≤
      ‖(φ : A →L[ℂ] ℂ)‖ * ‖(ψ : B →L[ℂ] ℂ)‖ * ‖Ψ y‖ := by
  by_cases hφ : (φ : A →L[ℂ] ℂ) = 0
  · rw [hφ, ContinuousLinearMap.toLinearMap_zero, zero_tmul, map_zero]
    simp
  by_cases hψ : (ψ : B →L[ℂ] ℂ) = 0
  · rw [hψ, ContinuousLinearMap.toLinearMap_zero, tmul_zero, map_zero]
    simp
  have hφ' := (φ.normalize.toWeakDual_mem_stateSpace_iff).mpr (φ.opNorm_normalize hφ)
  have hψ' := (ψ.normalize.toWeakDual_mem_stateSpace_iff).mpr (ψ.opNorm_normalize hψ)
  have h := norm_dualDistrib_le_of_mem_stateSpace hΨ hφ' hψ' y
  rw [StrongDual.toStrongDual_toWeakDual, StrongDual.toStrongDual_toWeakDual,
    PositiveContinuousLinearMap.toContinuousLinearMap_normalize,
    PositiveContinuousLinearMap.toContinuousLinearMap_normalize] at h
  have hscale : (((‖(φ : A →L[ℂ] ℂ)‖⁻¹ • (φ : A →L[ℂ] ℂ) : A →L[ℂ] ℂ) : A →ₗ[ℂ] ℂ) ⊗ₜ[ℂ]
        ((‖(ψ : B →L[ℂ] ℂ)‖⁻¹ • (ψ : B →L[ℂ] ℂ) : B →L[ℂ] ℂ) : B →ₗ[ℂ] ℂ)) =
      ((‖(φ : A →L[ℂ] ℂ)‖⁻¹ * ‖(ψ : B →L[ℂ] ℂ)‖⁻¹ : ℝ) : ℂ) •
        (((φ : A →L[ℂ] ℂ) : A →ₗ[ℂ] ℂ) ⊗ₜ[ℂ] ((ψ : B →L[ℂ] ℂ) : B →ₗ[ℂ] ℂ)) := by
    rw [Complex.ofReal_mul, ← smul_tmul_smul]
    refine congrArg₂ _ ?_ ?_ <;> ext <;> simp
  have hφ₀ : 0 < ‖(φ : A →L[ℂ] ℂ)‖ := norm_pos_iff.mpr hφ
  have hψ₀ : 0 < ‖(ψ : B →L[ℂ] ℂ)‖ := norm_pos_iff.mpr hψ
  rwa [hscale, map_smul, LinearMap.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ← mul_inv, inv_mul_le_iff₀ (by positivity)] at h

end Order

/-- Every C*-norm dominates the norm of every spatial tensor representation. -/
private theorem norm_spatialTensorHom_le_of_injective {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {Ψ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D} (hΨ : Function.Injective Ψ)
    (π : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (ρ : B →⋆ₙₐ[ℂ] (F →L[ℂ] F)) (y : A ⊗[ℂ] B) :
    ‖π.spatialTensorHom ρ y‖ ≤ ‖Ψ y‖ := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  let := CStarAlgebra.spectralOrder B
  let := CStarAlgebra.spectralOrderedRing B
  refine NonUnitalStarAlgHom.norm_apply_le_of_forall_exists_norm_apply_apply_le _ Ψ
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (TensorProduct.dense_span_coe_tmul ℂ E F))
    ?_ y
  rintro _ ⟨⟨ξ, η⟩, rfl⟩
  refine ⟨‖ξ‖ * ‖η‖, fun z ↦ ?_⟩
  set ζ : Completion (E ⊗[ℂ] F) := ((ξ ⊗ₜ[ℂ] η : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F))
  -- the vector functional of `ξ ⊗ η` is a product functional
  have hprod (x : A ⊗[ℂ] B) : ⟪ζ, π.spatialTensorHom ρ x ζ⟫_ℂ =
      dualDistrib ℂ A B (((π.vectorPositiveFunctional ξ : A →L[ℂ] ℂ) : A →ₗ[ℂ] ℂ) ⊗ₜ
        ((ρ.vectorPositiveFunctional η : B →L[ℂ] ℂ) : B →ₗ[ℂ] ℂ)) x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [ζ, NonUnitalStarAlgHom.spatialTensorHom_tmul, mapLCompletion_tmul,
        Completion.inner_coe, inner_tmul, dualDistrib_apply, PositiveLinearMap.coe_toLinearMap,
        PositiveContinuousLinearMap.coe_toPositiveLinearMap,
        NonUnitalStarAlgHom.vectorPositiveFunctional_apply]
    | add x x' hx hx' => rw [map_add, add_apply, inner_add_right, hx, hx', map_add]
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ‖π.spatialTensorHom ρ z ζ‖ ^ 2 ≤ ‖⟪ζ, π.spatialTensorHom ρ (star z * z) ζ⟫_ℂ‖ := by
        rw [norm_sq_apply_eq_re_inner_star_mul (𝕜 := ℂ)]
        exact RCLike.re_le_norm _
    _ ≤ ‖ξ‖ ^ 2 * ‖η‖ ^ 2 * ‖Ψ (star z * z)‖ := by
        rw [hprod]
        refine (norm_dualDistrib_toContinuousLinearMap_le hΨ _ _ _).trans ?_
        gcongr <;> exact NonUnitalStarAlgHom.norm_vectorPositiveFunctional_le _ _
    _ = (‖ξ‖ * ‖η‖ * ‖Ψ z‖) ^ 2 := by
        rw [map_mul, map_star, CStarRing.norm_star_mul_self]
        ring

/-- **The minimal norm is the least C*-norm** (Takesaki). For C*-algebras `A` and `B`, unital or
not, every C*-norm on `A ⊗[ℂ] B`, given by an injective star homomorphism `Ψ` into a normed star
algebra with the C*-identity, dominates the minimal norm. -/
theorem minTensorNorm_le_norm_apply_of_injective {Ψ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D}
    (hΨ : Function.Injective Ψ) (y : A ⊗[ℂ] B) : minTensorNorm A B y ≤ ‖Ψ y‖ :=
  minTensorNorm_le_of_forall fun p ↦
    norm_spatialTensorHom_le_of_injective hΨ p.left p.right y

end TauCeti
