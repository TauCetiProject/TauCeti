/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Examples.MeasureTheory.Group.Height
public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Arithmetic
public import TauCeti.NumberTheory.ModularForms.Adelization.Group
public import TauCeti.RepresentationTheory.Automorphic.ClassicalComponents.Basic
public import TauCeti.RepresentationTheory.Automorphic.ClassicalComponents.Growth
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Determinant

/-!
# Checks: classical components for `GL₂` over `ℚ`, and polynomial reduction

For `GL₂` over `ℚ` and an open level `J` whose determinants contain `Ô^×`, for instance `K₀(N)`,
strong approximation gives a single double coset. So the smooth functions of level `J` on
`GL₂(ℚ) \ GL₂(𝔸)` are the smooth functions on `GL₂(ℝ)` that are invariant under one arithmetic
group. The matrices of positive determinant in this group form the congruence group
`TauCeti.AdelicExamples.GL2.componentGroupReal`.

The second check is the group `ℤ`, on the diagonal in `ℝ × ℤ`. Here the finite part is not compact,
and the condition of polynomial reduction used to compare growth holds.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix TauCeti.AdelicExamples.GL2
  TauCeti.AdelicGL2
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace TauCeti.Examples.ClassicalComponents

/-! ### `GL₂` over `ℚ` -/

/-- The rational points `GL₂(ℚ)`, on the diagonal in `GL₂(ℝ) × GL₂(𝔸_f)`. -/
def rationalPoints : Subgroup (GL (Fin 2) ℝ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :=
  (glEquiv.toMonoidHom.comp ofRat).range

theorem mem_rationalPoints_iff {p : GL (Fin 2) ℝ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} :
    p ∈ rationalPoints ↔ ∃ γ : GL (Fin 2) ℚ, (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ,
      GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ) = p := by
  simp [rationalPoints]

variable {J : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}

/-- If the determinants of the open level `J` contain `Ô^×`, then `1` represents the only double
coset. -/
theorem isComponentSystem_one (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) :
    IsComponentSystem rationalPoints J fun _ : Unit ↦ 1 where
  exists_mul_mul_eq d := by
    obtain ⟨γ, g, u, -, h⟩ := exists_ofRat_mul_ofReal_mul_ofFinite_eq hJ hdet (ofFinite d)
    have h' := congrArg (fun x ↦ (glEquiv x).2) h
    simp only [glEquiv_ofRat_mul_ofReal_mul_ofFinite, glEquiv_ofFinite] at h'
    exact ⟨(), _, mem_rationalPoints_iff.mpr ⟨γ, rfl⟩, u, u.property, by simpa using h'⟩
  eq_of_mul_mul_eq _ _ _ _ := rfl

/-- The matrices of positive determinant in the arithmetic group at `g` form the image in `GL₂(ℝ)`
of the congruence group `GL₂(ℚ)⁺ ∩ g J g⁻¹`. -/
theorem mem_componentGroupReal_iff_mem_componentSubgroup_and_det_pos
    {g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} {x : GL (Fin 2) ℝ} :
    x ∈ componentGroupReal J g ↔ x ∈ componentSubgroup rationalPoints J g ∧ 0 < x.det.val := by
  simp only [mem_componentGroupReal_iff, mem_componentGroup_iff, mem_componentSubgroup_iff,
    mem_rationalPoints_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨γ, ⟨hdet, hγ⟩, rfl⟩
    exact ⟨⟨_, ⟨γ, rfl, rfl⟩, hγ⟩, by simpa [GeneralLinearGroup.map_det] using hdet⟩
  · rintro ⟨⟨_, ⟨γ, rfl, rfl⟩, hγ⟩, hdet⟩
    exact ⟨γ, ⟨by simpa [GeneralLinearGroup.map_det] using hdet, hγ⟩, rfl⟩

/-- Smooth functions of level `K₀(N)` on `GL₂(ℚ) \ GL₂(𝔸)` are the smooth functions on `GL₂(ℝ)`
invariant under the arithmetic group of level `N`. -/
def classicalEquivLevel0 {N : Ideal ℤ} (hN : N ≠ ⊥) :
    adelicSmoothFunctions.leftInvariantLevel 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) rationalPoints
        (level0 ℚ N) ≃ₗ[ℂ]
      Lie.smoothLeftInvariant 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
        (componentSubgroup rationalPoints (level0 ℚ N) 1) :=
  (adelicSmoothFunctions.classicalEquiv _ _ _ _ (isOpen_level0 ℚ hN)
    (isComponentSystem_one (isOpen_level0 ℚ hN) (map_det_level0 ℚ N).ge)).trans
      (LinearEquiv.funUnique Unit ℂ _)

/-- The equivalence at level `K₀(N)` restricts a function to `x ↦ f (x, 1)`. -/
@[simp]
theorem coe_classicalEquivLevel0_apply {N : Ideal ℤ} (hN : N ≠ ⊥)
    (f : adelicSmoothFunctions.leftInvariantLevel 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) rationalPoints
      (level0 ℚ N)) :
    (classicalEquivLevel0 hN f).val = adelicSmoothFunctions.slice _ _ 1 f.val := by
  simp [classicalEquivLevel0]

/-- The restriction to `x ↦ f (x, 1)` of the function that corresponds to `m` is `m`. -/
@[simp]
theorem slice_classicalEquivLevel0_symm {N : Ideal ℤ} (hN : N ≠ ⊥)
    (m : Lie.smoothLeftInvariant 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (componentSubgroup rationalPoints (level0 ℚ N) 1)) :
    adelicSmoothFunctions.slice _ _ 1 ((classicalEquivLevel0 hN).symm m).val = m.val := by
  rw [← coe_classicalEquivLevel0_apply hN, LinearEquiv.apply_symm_apply]

/-! ### Polynomial reduction for `ℤ` in `ℝ × ℤ` -/

/-- The height `1 + max |x| |n|` on `ℝ × ℤ`. -/
def heightRealInt : GroupHeight (Multiplicative ℝ × Multiplicative ℤ) :=
  (GroupHeight.oneAddNorm (ℝ × ℤ)).comp (MulEquiv.prodMultiplicative ℝ ℤ).symm.toMonoidHom <| by
    have h : ⇑(MulEquiv.prodMultiplicative ℝ ℤ).symm.toMonoidHom =
        fun p ↦ .ofAdd (p.1.toAdd, p.2.toAdd) := rfl
    rw [h]
    fun_prop

theorem heightRealInt_ofAdd (x : ℝ) (n : ℤ) :
    heightRealInt (.ofAdd x, .ofAdd n) = 1 + max |x| |(n : ℝ)| := by
  rw [heightRealInt, GroupHeight.comp_apply]
  exact GroupHeight.oneAddNorm_ofAdd (ℝ × ℤ) (x, n)

/-- For `ℤ` on the diagonal in `ℝ × ℤ`, and the trivial level, translation by `-n` moves `(x, n)`
over `0` and at most doubles the height. -/
theorem hasPolynomialReduction_diagonal : HasPolynomialReduction heightRealInt
    (Subgroup.zpowers (.ofAdd 1, .ofAdd 1)) ⊥ fun _ : Unit ↦ 1 := by
  refine hasPolynomialReduction_iff.mpr ⟨1, zero_le_one, 2, fun ⟨x, n⟩ ↦
    ⟨(), _, Subgroup.zpow_mem_zpowers _ (-n.toAdd), ?_, ?_⟩⟩
  · simp [← ofAdd_zsmul]
  · obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective n
    have h : ((.ofAdd 1, .ofAdd 1) ^ (-n) * (.ofAdd x, .ofAdd n) :
        Multiplicative ℝ × Multiplicative ℤ) = (.ofAdd (-n + x), .ofAdd 0) := by
      simp [← ofAdd_zsmul, ofAdd_add]
    rw [toAdd_ofAdd, h, heightRealInt_ofAdd, heightRealInt_ofAdd, Real.rpow_one, Int.cast_zero,
      abs_zero, max_eq_left (abs_nonneg _)]
    have := abs_add_le (-(n : ℝ)) x
    rw [abs_neg] at this
    linarith [le_max_left |x| |(n : ℝ)|, le_max_right |x| |(n : ℝ)|]

end TauCeti.Examples.ClassicalComponents
