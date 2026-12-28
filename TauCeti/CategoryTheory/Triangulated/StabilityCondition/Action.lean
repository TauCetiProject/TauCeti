/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.Shift
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.SupportProperty
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GL2PlusCover

/-!
# The actions of the universal cover of `GL⁺(2, ℝ)` and of `ℂ` on stability conditions

Let `C` be an essentially small pretriangulated category and `v : K₀(C) →+ Λ` a class map. The
universal cover `TauCeti.GL2PlusCover` of `GL⁺(2, ℝ)`, whose elements are the pairs `(T, f)` of a
matrix of positive determinant and a phase lift of its action on `ℂ`, acts on the left on
pre-stability conditions by `(T, f) · (Z, P) = (T ∘ Z, P')` with `P' (f φ) = P φ` (Bayer,
Proposition 2.3). Bridgeland's right action (Lemma 8.2) is `σ · g = g⁻¹ • σ`. The semistable objects
of `(T, f) · σ` are those of `σ`, with their phases relabelled by `f`.

The real-linear extensions of `T ∘ Z` and of `Z` have the same kernel, so the action preserves the
support property with the same quadratic form, and it restricts to stability conditions. The complex
numbers act through the embedding `λ ↦ (exp (-iπλ), φ ↦ φ - Re λ)`, by
`λ · (Z, P) = (exp (-iπλ) Z, φ ↦ P (φ + Re λ))`. The number `2` fixes every
central charge but moves every stability condition on a category with a nonzero object. So on such a
category, as soon as there is a stability condition, the action does not factor through
`exp (-iπλ)`.

The category is not assumed to satisfy the octahedral axiom, and `Λ` is not assumed to be finitely
generated.

## Main definitions

* The instances `MulAction GL2PlusCover (PreStabilityCondition v)` and
  `MulAction GL2PlusCover (StabilityCondition v)`.
* The instances `AddAction ℂ (PreStabilityCondition v)` and `AddAction ℂ (StabilityCondition v)`.

## Main results

* `TauCeti.PreStabilityCondition.Z_smul_apply`, `TauCeti.PreStabilityCondition.slicing_smul`: the
  central charge and the slicing of `g • σ`.
* `TauCeti.PreStabilityCondition.slicing_smul_P_phaseMap`: the slice of `(T, f) • σ` of phase `f φ`
  is the slice of `σ` of phase `φ`.
* `TauCeti.PreStabilityCondition.supportProperty_smul_iff`: `g • σ` and `σ` have the support
  property with respect to the same quadratic forms.
* `TauCeti.PreStabilityCondition.Z_vadd_apply`, `TauCeti.PreStabilityCondition.slicing_vadd`, and
  `TauCeti.StabilityCondition.Z_vadd`, `TauCeti.StabilityCondition.slicing_vadd`: the formulas for
  the action of `ℂ`.
* `TauCeti.PreStabilityCondition.vadd_left_injective`, `TauCeti.PreStabilityCondition.vadd_ne_self`,
  `TauCeti.StabilityCondition.vadd_ne_self`: when `C` has a nonzero object, the action of `ℂ` is
  free: `l +ᵥ σ ≠ σ` for `l ≠ 0`.
* `TauCeti.PreStabilityCondition.slicing_intCast_vadd_P`: an integer `n` sends `P φ` to `P(φ)[n]`.
* `TauCeti.PreStabilityCondition.Z_two_vadd`, `TauCeti.PreStabilityCondition.slicing_two_vadd_P`,
  `TauCeti.StabilityCondition.two_vadd_ne_self`: `2` fixes the central charge, sends `P φ` to
  `P(φ)[2]`, and fixes no stability condition when `C` has a nonzero object.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Lemma 8.2.
* Arend Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), Proposition 2.3.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, files `GLTilde/Action/PreStability.lean`, `GLTilde/Action/Stability.lean` and
  `Complex.lean` of the folder
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Symmetry/` (MIT licence). There a
  stability condition is a locally finite pre-stability condition, and `z ∈ ℂ` acts by
  `exp (iπz)`, so its `z` is `-λ` here.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated
open scoped TensorProduct

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]

namespace PreStabilityCondition

section AddZero

variable {Λ : Type*} [AddZero Λ] {v : TriangulatedK0.{w} C →+ Λ}

/-- The pair `g = (T, f)` acts on pre-stability conditions by composing the central charge with `T`
and relabelling the phases of the slicing by `f`. -/
noncomputable instance : SMul GL2PlusCover (PreStabilityCondition v) where
  smul g σ :=
    { slicing := GL2PlusCover.phaseMapHom g • σ.slicing
      Z := (Matrix.GLPos.toComplexEnd g.proj).toAddMonoidHom.comp σ.Z
      mem_ray φ E hE hE' := by
        rw [Slicing.P_smul] at hE
        obtain ⟨m, hm, hZ⟩ := σ.mem_ray _ E hE hE'
        obtain ⟨r, hr, hT⟩ := g.isPhaseLift.exists_pos_mul_exp
          ((↑(GL2PlusCover.phaseMapHom g)⁻¹ : CircleDeg1Lift) φ)
        rw [GL2PlusCover.phaseMap_apply_phaseMapHom_inv_apply] at hT
        refine ⟨m * r, mul_pos hm hr, ?_⟩
        rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, hZ, ← Complex.real_smul,
          map_smul, hT, Complex.real_smul, Complex.ofReal_mul m r, mul_assoc] }

variable (g : GL2PlusCover) (l : ℂ) (σ : PreStabilityCondition v)

/-- The slicing of `g • σ` is that of `σ` with its phases relabelled by the phase map of `g`. -/
@[simp]
lemma slicing_smul : (g • σ).slicing = GL2PlusCover.phaseMapHom g • σ.slicing :=
  -- the field `slicing` of the instance above
  (rfl)

/-- The central charge of `g • σ` is that of `σ` followed by the action of the matrix of `g` on
`ℂ`. -/
lemma Z_smul : (g • σ).Z = (Matrix.GLPos.toComplexEnd g.proj).toAddMonoidHom.comp σ.Z :=
  -- the field `Z` of the instance above
  (rfl)

/-- The central charge of `g • σ` at `x` is the matrix of `g` applied to that of `σ` at `x`. -/
@[simp]
lemma Z_smul_apply (x : Λ) : (g • σ).Z x = Matrix.GLPos.toComplexEnd g.proj (σ.Z x) := by
  rw [Z_smul, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]

/-- The action of `g` relabels the phases of semistable objects: the slice of `g • σ` of phase
`g.phaseMap φ` is the slice of `σ` of phase `φ`. -/
lemma slicing_smul_P_phaseMap (φ : ℝ) :
    (g • σ).slicing.P (g.phaseMap φ) = σ.slicing.P φ := by
  rw [slicing_smul, ← GL2PlusCover.coe_phaseMapHom, Slicing.P_smul_apply_apply]

/-- The left action of the universal cover of `GL⁺(2, ℝ)` on pre-stability conditions (Bayer,
Proposition 2.3). -/
noncomputable instance : MulAction GL2PlusCover (PreStabilityCondition v) where
  one_smul σ := PreStabilityCondition.ext (by rw [slicing_smul, map_one, one_smul])
    (AddMonoidHom.ext fun x ↦ by
      rw [Z_smul_apply, GL2PlusCover.proj_one, map_one, one_apply_eq_self])
  mul_smul g h σ := PreStabilityCondition.ext
    (by rw [slicing_smul, slicing_smul, slicing_smul, map_mul, mul_smul])
    (AddMonoidHom.ext fun x ↦ by
      rw [Z_smul_apply, Z_smul_apply, Z_smul_apply, GL2PlusCover.proj_mul, map_mul,
        mul_apply_eq_comp])

/-- The action of `ℂ` on pre-stability conditions through its embedding
`TauCeti.GL2PlusCover.ofComplexHom` in the universal cover of `GL⁺(2, ℝ)`. -/
noncomputable instance : AddAction ℂ (PreStabilityCondition v) :=
  AddAction.compHom _ GL2PlusCover.ofComplexHom

/-- The complex number `l` acts as the element `GL2PlusCover.ofComplex l`. -/
lemma vadd_def : l +ᵥ σ = GL2PlusCover.ofComplex l • σ :=
  (AddAction.compHom_vadd_def GL2PlusCover.ofComplexHom l σ).trans (by
    rw [GL2PlusCover.ofComplexHom_apply, ofMul_vadd])

/-- The central charge of `l +ᵥ σ` is that of `σ` multiplied by `exp (-iπl)`. -/
@[simp]
lemma Z_vadd_apply (x : Λ) :
    (l +ᵥ σ).Z x = Complex.exp (-(Real.pi : ℂ) * l * Complex.I) * σ.Z x := by
  rw [vadd_def, Z_smul_apply]
  simp

/-- The slicing of `l +ᵥ σ` is `φ ↦ P (φ + Re l)`, where `P` is the slicing of `σ`. -/
@[simp]
lemma slicing_vadd : (l +ᵥ σ).slicing = σ.slicing.shift l.re := by
  rw [vadd_def, slicing_smul, GL2PlusCover.phaseMapHom_ofComplex, Slicing.translate_smul, neg_neg]

/-- When `C` has a nonzero object, different complex numbers move `σ` to different pre-stability
conditions: the slicing determines `Re l`, and the absolute value of the central charge of a
semistable object determines `Im l`. -/
theorem vadd_left_injective {E : C} (hE : ¬ IsZero E) :
    Function.Injective (fun l : ℂ ↦ l +ᵥ σ) := fun a b h ↦ by
  have hre : a.re = b.re := σ.slicing.shift_injective hE (by
    simpa using congrArg PreStabilityCondition.slicing h)
  obtain ⟨A, g, hA, hg⟩ := (σ.slicing.isGreatest_phiPlus hE).1
  have hZ := σ.Z_ne_zero_of_mem hA fun h0 ↦ hg (h0.eq_of_src _ _)
  have hnorm := congrArg (fun τ : PreStabilityCondition v ↦ ‖τ.Z (v (TriangulatedK0.of A))‖) h
  simp only [Z_vadd_apply, norm_mul, Complex.norm_exp] at hnorm
  have hexp := Real.exp_injective (mul_right_cancel₀ (norm_ne_zero_iff.2 hZ) hnorm)
  exact Complex.ext hre (by simpa [Real.pi_ne_zero] using hexp)

/-- When `C` has a nonzero object, `l +ᵥ σ` differs from `σ` for every `l ≠ 0`. -/
theorem vadd_ne_self {l : ℂ} (hl : l ≠ 0) {E : C} (hE : ¬ IsZero E) : l +ᵥ σ ≠ σ := fun h ↦
  hl (vadd_left_injective σ hE (h.trans (zero_vadd ℂ σ).symm))

/-- `2` fixes the central charge. -/
@[simp]
theorem Z_two_vadd : ((2 : ℂ) +ᵥ σ).Z = σ.Z := by
  have h : Complex.exp (-(Real.pi : ℂ) * 2 * Complex.I) = 1 :=
    Complex.exp_eq_one_iff.2 ⟨-1, by push_cast; ring⟩
  exact AddMonoidHom.ext fun x ↦ by rw [Z_vadd_apply, h, one_mul]

/-- For an integer `n`, the slice of `n +ᵥ σ` of phase `φ` is `P(φ)[n]`, where `P` is the slicing
of `σ`: it contains `X` exactly when `P φ` contains `X⟦-n⟧`. -/
theorem slicing_intCast_vadd_P (n : ℤ) (φ : ℝ) :
    ((n : ℂ) +ᵥ σ).slicing.P φ = (σ.slicing.P φ).shift (-n) := by
  rw [slicing_vadd, Slicing.shift_def, Slicing.shift_P, Complex.intCast_re]
  push_cast
  rw [sub_neg_eq_add]

/-- The slice of `2 +ᵥ σ` of phase `φ` is `P(φ)[2]`, where `P` is the slicing of `σ`: it contains
`X` exactly when `P φ` contains `X⟦-2⟧`. -/
theorem slicing_two_vadd_P (φ : ℝ) :
    ((2 : ℂ) +ᵥ σ).slicing.P φ = (σ.slicing.P φ).shift (-2 : ℤ) := by
  simpa only [Int.cast_ofNat] using slicing_intCast_vadd_P σ 2 φ

end AddZero

variable {Λ : Type*} [AddCommGroup Λ] {v : TriangulatedK0.{w} C →+ Λ}
  {σ : PreStabilityCondition v} {Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ)}

/-- The real-linear extension of the central charge of `g • σ` is that of `σ` followed by the action
of the matrix of `g` on `ℂ`. -/
@[simp]
lemma realCharge_smul (g : GL2PlusCover) (σ : PreStabilityCondition v) :
    (g • σ).realCharge = Matrix.GLPos.toComplexEnd g.proj ∘ₗ σ.realCharge := by
  ext x
  simp

/-- The action of the universal cover of `GL⁺(2, ℝ)` preserves the support property, with the same
quadratic form. -/
theorem SupportProperty.smul (h : σ.SupportProperty Q) (g : GL2PlusCover) :
    (g • σ).SupportProperty Q := by
  obtain ⟨hneg, hnonneg⟩ := supportProperty_iff.1 h
  refine supportProperty_iff.2 ⟨fun x hx ↦ hneg x ?_, fun hE ↦ ?_⟩
  · rw [realCharge_smul, LinearMap.comp_apply] at hx
    exact (map_eq_zero_iff _ g.isPhaseLift.injective).1 hx
  · rw [slicing_smul, Slicing.P_smul] at hE
    exact hnonneg hE

/-- `g • σ` has the support property with respect to `Q` exactly when `σ` does. -/
@[simp]
theorem supportProperty_smul_iff {g : GL2PlusCover} :
    (g • σ).SupportProperty Q ↔ σ.SupportProperty Q :=
  ⟨fun h ↦ by simpa only [inv_smul_smul] using h.smul g⁻¹, fun h ↦ h.smul g⟩

/-- The real-linear extension of the central charge of `l +ᵥ σ` is that of `σ` multiplied by
`exp (-iπl)`. -/
@[simp]
lemma realCharge_vadd (l : ℂ) (σ : PreStabilityCondition v) :
    (l +ᵥ σ).realCharge =
      LinearMap.mul ℝ ℂ (Complex.exp (-(Real.pi : ℂ) * l * Complex.I)) ∘ₗ σ.realCharge := by
  ext x
  simp

/-- `l +ᵥ σ` has the support property with respect to `Q` exactly when `σ` does. -/
@[simp]
theorem supportProperty_vadd_iff {l : ℂ} :
    (l +ᵥ σ).SupportProperty Q ↔ σ.SupportProperty Q := by
  rw [vadd_def, supportProperty_smul_iff]

end PreStabilityCondition

namespace StabilityCondition

variable {Λ : Type*} [AddCommGroup Λ] {v : TriangulatedK0.{w} C →+ Λ}

/-- The universal cover of `GL⁺(2, ℝ)` acts on stability conditions through its action on
pre-stability conditions, which preserves the support property. -/
noncomputable instance : SMul GL2PlusCover (StabilityCondition v) where
  smul g σ := ⟨g • σ.toPreStabilityCondition, σ.exists_supportProperty.imp fun _ h ↦ h.smul g⟩

@[simp]
lemma toPreStabilityCondition_smul (g : GL2PlusCover) (σ : StabilityCondition v) :
    (g • σ).toPreStabilityCondition = g • σ.toPreStabilityCondition :=
  -- the pre-stability condition of the instance above
  (rfl)

/-- The left action of the universal cover of `GL⁺(2, ℝ)` on stability conditions. -/
noncomputable instance : MulAction GL2PlusCover (StabilityCondition v) :=
  toPreStabilityCondition_injective.mulAction _ toPreStabilityCondition_smul

/-- The action of `ℂ` on stability conditions through its embedding
`TauCeti.GL2PlusCover.ofComplexHom` in the universal cover of `GL⁺(2, ℝ)`. -/
noncomputable instance : AddAction ℂ (StabilityCondition v) :=
  AddAction.compHom _ GL2PlusCover.ofComplexHom

variable (l : ℂ) (σ : StabilityCondition v)

/-- The complex number `l` acts as the element `GL2PlusCover.ofComplex l`. -/
lemma vadd_def : l +ᵥ σ = GL2PlusCover.ofComplex l • σ :=
  (AddAction.compHom_vadd_def GL2PlusCover.ofComplexHom l σ).trans (by
    rw [GL2PlusCover.ofComplexHom_apply, ofMul_vadd])

@[simp]
lemma toPreStabilityCondition_vadd :
    (l +ᵥ σ).toPreStabilityCondition = l +ᵥ σ.toPreStabilityCondition := by
  rw [vadd_def, toPreStabilityCondition_smul, PreStabilityCondition.vadd_def]

/-- The central charge of `l +ᵥ σ` is `exp (-iπl) • Z`, where `Z` is that of `σ`. -/
theorem Z_vadd : (l +ᵥ σ).Z = Complex.exp (-(Real.pi : ℂ) * l * Complex.I) • σ.Z :=
  AddMonoidHom.ext fun x ↦ by
    rw [toPreStabilityCondition_vadd, PreStabilityCondition.Z_vadd_apply, AddMonoidHom.smul_apply,
      smul_eq_mul]

/-- The slicing of `l +ᵥ σ` is `φ ↦ P (φ + Re l)`, where `P` is the slicing of `σ`. -/
theorem slicing_vadd : (l +ᵥ σ).slicing = σ.slicing.shift l.re := by
  rw [toPreStabilityCondition_vadd, PreStabilityCondition.slicing_vadd]

variable {l} in
/-- When `C` has a nonzero object, `l +ᵥ σ` differs from `σ` for every `l ≠ 0`. -/
theorem vadd_ne_self (hl : l ≠ 0) {E : C} (hE : ¬ IsZero E) : l +ᵥ σ ≠ σ := fun h ↦
  σ.toPreStabilityCondition.vadd_ne_self hl hE
    ((toPreStabilityCondition_vadd l σ).symm.trans (congrArg toPreStabilityCondition h))

/-- When `C` has a nonzero object, `2 +ᵥ σ` differs from `σ`, although both have the same central
charge (`TauCeti.PreStabilityCondition.Z_two_vadd`): the action of `ℂ` does not factor through
`λ ↦ exp (-iπλ)`. -/
theorem two_vadd_ne_self {E : C} (hE : ¬ IsZero E) : (2 : ℂ) +ᵥ σ ≠ σ :=
  σ.vadd_ne_self two_ne_zero hE

end StabilityCondition

end TauCeti
