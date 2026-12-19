/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.CentralCharge
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.PreStability

/-!
# The support property and stability conditions

Let `C` be an essentially small pretriangulated category, `Λ` an additive commutative group and
`v : K₀(C) →+ Λ` a class map. Write `Λ_ℝ = ℝ ⊗[ℤ] Λ` and, for a pre-stability condition `σ` with
central charge `Z : Λ →+ ℂ`, write `Z_ℝ = σ.realCharge : Λ_ℝ →ₗ[ℝ] ℂ` for the real-linear extension
`Z.toIntLinearMap.liftBaseChange ℝ` of `Z`. The pre-stability condition `σ` has the *support
property* with respect to a quadratic form `Q` on `Λ_ℝ` (Bayer–Macrì–Stellari, Definition A.3;
Bayer, Definition 1.1) when `Q` is negative definite on the kernel of `Z_ℝ` and
`Q (1 ⊗ v[E]) ≥ 0` for every object `E` of every slice. A *stability condition* is a pre-stability
condition with the support property for some quadratic form (Bayer, Definition 2.7).

For `ℝ ⊗[ℤ] Λ` finite-dimensional, for instance for `Λ` finitely generated, the support property for
some quadratic form is the support property in the norm form of Kontsevich–Soibelman
(Bayer–Macrì–Stellari, Definition A.2 and Lemma A.4): for a norm on `Λ_ℝ`, given as `x ↦ ‖L x‖` for
an injective linear map `L` into a normed space, there is `K > 0` with
`‖L (1 ⊗ v[E])‖ ≤ K |Z(v[E])|` for every object `E` of every slice. Since the first condition does
not mention a norm, the second holds for one norm exactly when it holds for every norm.

## Main definitions

* `TauCeti.PreStabilityCondition.realCharge σ`: the real-linear extension `Z_ℝ` of the central
  charge.
* `TauCeti.PreStabilityCondition.SupportProperty σ Q`: the support property of `σ` with respect to
  the quadratic form `Q`.
* `TauCeti.StabilityCondition v`: the stability conditions with respect to `v`.

## Main results

* `TauCeti.PreStabilityCondition.exists_supportProperty_iff_exists_norm_le`: the support property
  in its norm form.
* `TauCeti.PreStabilityCondition.supportProperty_comp_iff_injective`: for a nonnegative quadratic
  form `Q₀` on `ℂ`, such as `z ↦ |z|²`, the form `Q₀ ∘ Z_ℝ` gives the support property exactly when
  `Z_ℝ` is injective.

## References

* A. Bayer, E. Macrì, P. Stellari, *The space of stability conditions on abelian threefolds, and
  on some Calabi–Yau threefolds*, Invent. Math. 206 (2016), Appendix A, Definitions A.2 and A.3 and
  Lemma A.4.
* A. Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), Definitions 1.1 and 2.7.
* M. Kontsevich, Y. Soibelman, *Stability structures, motivic Donaldson–Thomas invariants and
  cluster transformations*, arXiv:0811.2435, §1.2.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated
open scoped TensorProduct

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  {Λ : Type*} [AddCommGroup Λ]

namespace PreStabilityCondition

variable {v : TriangulatedK0.{w} C →+ Λ} (σ : PreStabilityCondition v)

/-- The real-linear extension `Z_ℝ : ℝ ⊗[ℤ] Λ →ₗ[ℝ] ℂ` of the central charge `Z : Λ →+ ℂ` of a
pre-stability condition. -/
noncomputable def realCharge : ℝ ⊗[ℤ] Λ →ₗ[ℝ] ℂ :=
  σ.Z.toIntLinearMap.liftBaseChange ℝ

theorem realCharge_def : σ.realCharge = σ.Z.toIntLinearMap.liftBaseChange ℝ := (rfl)

@[simp]
theorem realCharge_tmul (r : ℝ) (x : Λ) : σ.realCharge (r ⊗ₜ x) = r • σ.Z x := by
  simp [realCharge_def]

/-- The support property of a pre-stability condition `σ` with respect to a quadratic form `Q` on
`ℝ ⊗[ℤ] Λ` (Bayer–Macrì–Stellari, Definition A.3; Bayer, Definition 1.1): `Q` is negative definite
on the kernel of the real-linear extension `Z_ℝ` of the central charge, and `Q (1 ⊗ v[E]) ≥ 0` for
every object `E` of every slice of `σ`. -/
structure SupportProperty (Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ)) : Prop where
  /-- `Q` is negative definite on the kernel of the real-linear extension of the central charge. -/
  Z_mem_negDefKernelCharges : σ.Z ∈ negDefKernelCharges Q
  /-- `Q` is nonnegative at the class of every object of every slice. -/
  nonneg_of_mem {φ : ℝ} {E : C} (hE : σ.slicing.P φ E) :
    0 ≤ Q ((1 : ℝ) ⊗ₜ v (TriangulatedK0.of E))

variable {σ}

/-- The support property of `σ` with respect to `Q` in terms of `Z_ℝ = σ.realCharge`: `Q x < 0` for
every nonzero `x` with `Z_ℝ x = 0`, and `Q (1 ⊗ v[E]) ≥ 0` for every object `E` of every slice. -/
theorem supportProperty_iff {Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ)} :
    σ.SupportProperty Q ↔ (∀ x, σ.realCharge x = 0 → x ≠ 0 → Q x < 0) ∧
      ∀ {φ : ℝ} {E : C}, σ.slicing.P φ E → 0 ≤ Q ((1 : ℝ) ⊗ₜ v (TriangulatedK0.of E)) := by
  rw [realCharge_def, ← mem_negDefKernelCharges]
  exact ⟨fun h ↦ ⟨h.Z_mem_negDefKernelCharges, h.nonneg_of_mem⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- **The support property in its norm form** (Bayer–Macrì–Stellari, Definition A.2 and
Lemma A.4). Let `ℝ ⊗[ℤ] Λ` be finite-dimensional (`[FiniteDimensional ℝ (ℝ ⊗[ℤ] Λ)]`, which holds
for `Λ` finitely generated) and let `L` be an injective linear map from `ℝ ⊗[ℤ] Λ` into a normed
space, so that `x ↦ ‖L x‖` is a norm on `ℝ ⊗[ℤ] Λ`. Then `σ` has the support property
with respect to some quadratic form exactly when there is `K > 0` with
`‖L (1 ⊗ v[E])‖ ≤ K |Z(v[E])|` for every object `E` of every slice of `σ`. -/
theorem exists_supportProperty_iff_exists_norm_le [FiniteDimensional ℝ (ℝ ⊗[ℤ] Λ)] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {L : ℝ ⊗[ℤ] Λ →ₗ[ℝ] V} (hL : Function.Injective L) :
    (∃ Q, σ.SupportProperty Q) ↔ ∃ K, 0 < K ∧ ∀ {φ : ℝ} {E : C}, σ.slicing.P φ E →
      ‖L ((1 : ℝ) ⊗ₜ v (TriangulatedK0.of E))‖ ≤ K * ‖σ.Z (v (TriangulatedK0.of E))‖ := by
  -- Transport to the range of `L`, a finite-dimensional normed space.
  let e := LinearEquiv.ofInjective L hL
  let T := σ.realCharge ∘ₗ e.symm.toLinearMap
  have he (x : ℝ ⊗[ℤ] Λ) : ‖e x‖ = ‖L x‖ := by simp [e]
  have hT (x : ℝ ⊗[ℤ] Λ) : T (e x) = σ.realCharge x := by simp [T]
  have hT₁ (x : Λ) : T (e ((1 : ℝ) ⊗ₜ x)) = σ.Z x := by simp [hT]
  refine ⟨fun ⟨Q, hQ⟩ ↦ ?_, fun ⟨K, _, hK⟩ ↦ ?_⟩
  · obtain ⟨hneg, hnonneg⟩ := supportProperty_iff.1 hQ
    obtain ⟨K, hK, h⟩ := (Q.comp e.symm.toLinearMap).exists_norm_le_of_negDef_on_ker (T := T)
      fun y hy hy₀ ↦ by
        simpa using hneg (e.symm y) (by simpa [T] using hy) (by simpa using hy₀)
    refine ⟨K, hK, fun hE ↦ ?_⟩
    have := h (e ((1 : ℝ) ⊗ₜ _)) (by simpa using hnonneg hE)
    rwa [he, hT₁] at this
  · obtain ⟨Q, hQ, hQ'⟩ := T.exists_negDef_on_ker_nonneg_of_norm_le K
    refine ⟨Q.comp e.toLinearMap, supportProperty_iff.2
      ⟨fun x hx hx₀ ↦ by simpa using hQ (e x) (by rwa [hT]) (by simpa using hx₀), fun hE ↦ ?_⟩⟩
    simpa using hQ' (e _) (by rw [he, hT₁]; exact hK hE)

/-- For a quadratic form `Q₀ ≥ 0` on `ℂ`, such as `z ↦ |z|²`, a pre-stability condition has the
support property with respect to `Q₀ ∘ Z_ℝ`, for `Z_ℝ` the real-linear extension of its central
charge, exactly when `Z_ℝ` is injective. -/
theorem supportProperty_comp_iff_injective {Q₀ : QuadraticForm ℝ ℂ} (hQ₀ : ∀ z, 0 ≤ Q₀ z) :
    σ.SupportProperty (Q₀.comp σ.realCharge) ↔ Function.Injective σ.realCharge := by
  refine ⟨fun h ↦ (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_,
    fun h ↦ ⟨mem_negDefKernelCharges_of_injective _ (by rwa [realCharge_def] at h),
      fun _ ↦ by rw [QuadraticMap.comp_apply]; exact hQ₀ _⟩⟩
  by_contra hx₀
  simpa [hx] using (supportProperty_iff.1 h).1 x hx hx₀

end PreStabilityCondition

variable (v : TriangulatedK0.{w} C →+ Λ) in
/-- A stability condition with respect to the class map `v : K₀(C) →+ Λ` (Bayer, Definition 2.7):
a pre-stability condition with the support property with respect to some quadratic form on
`ℝ ⊗[ℤ] Λ`. -/
@[ext]
structure StabilityCondition extends PreStabilityCondition v where
  /-- The pre-stability condition has the support property with respect to some quadratic form. -/
  exists_supportProperty :
    ∃ Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ), toPreStabilityCondition.SupportProperty Q

end TauCeti
