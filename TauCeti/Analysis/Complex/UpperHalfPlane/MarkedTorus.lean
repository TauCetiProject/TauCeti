/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.Complex
public import TauCeti.AlgebraicTopology.Singular.Torus.PeriodLoop
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Change
import TauCeti.Geometry.Manifold.Algebra.Quotient.Dilation

/-!
# Complex tori with ordered periods

For `τ : ℍ`, the quotient of `ℂ` by `ℤ + τ ℤ` has an ordered marking in first singular homology
given by the projected segments from zero to `1` and to `τ`. A biholomorphism between such
tori lifts to an affine map of the plane. Its induced action on periods is multiplication by
the affine multiplier, so preservation of the first class forces this multiplier to be one.

For `γ = !![a, b; c, d]` in `SL(2, ℤ)`, multiplication by `1 / (c τ + d)` descends to a
biholomorphism of the tori for `τ` and `γ • τ`. The images of the two marked classes have
coordinates `(a, -c)` and `(-b, d)` in the target marking.

## Main declarations

* `UpperHalfPlane.ComplexTorus`: the quotient by `ℤ + τ ℤ`.
* `UpperHalfPlane.torusPeriod`, `UpperHalfPlane.torusPeriodClass`: the ordered period basis and
  the first homology classes of its loops.
* `UpperHalfPlane.smul_eq_iff_exists_biholomorph_map_torusPeriodClass` characterizes a fixed
  modular relation by the prescribed action on the two period classes.
* `UpperHalfPlane.exists_biholomorph_preserving_torusPeriodClass_iff`: ordered marking rigidity.
* `UpperHalfPlane.not_exists_biholomorph_shear_torusPeriodClass`: nonzero shears of the marking
  cannot be realized by biholomorphic automorphisms.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, §1.2.
* [Ordered marked tori in Lean Low-Dimensional Topology][normalized-ordered-marked-torus].
* The inverse dilation appears in shuxuezhuyi's Lean Low-Dimensional Topology.
  [Modular change of marking][genus-one-modular-marking].
  [Apache License 2.0][lean-low-dimensional-topology-license].

[normalized-ordered-marked-torus]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Euclidean/NormalizedOrderedMarkedTorus.lean
[genus-one-modular-marking]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/GenusOneModularMarking.lean#L101-L129
[lean-low-dimensional-topology-license]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE
-/

public section

noncomputable section

open TauCeti TauCeti.HurewiczOne
open scoped Manifold ContDiff MatrixGroups Pointwise

namespace UpperHalfPlane

/-- The complex torus `ℂ / (ℤ + τ ℤ)`. -/
abbrev ComplexTorus (τ : ℍ) : Type :=
  AddAction.orbitRel.Quotient τ.periodPair.lattice ℂ

/-- The integer lattice basis in marking order, first `1` and then `τ`. -/
def torusPeriod (τ : ℍ) : Module.Basis (Fin 2) ℤ τ.periodPair.lattice :=
  τ.periodPair.latticeBasis.reindex (Equiv.swap 0 1)

/-- The complex values of the normalized periods, in marking order. -/
@[simp]
theorem coe_torusPeriod (τ : ℍ) (i : Fin 2) : (τ.torusPeriod i : ℂ) = ![1, (τ : ℂ)] i := by
  fin_cases i <;> simp [torusPeriod, Module.Basis.reindex_apply]

/-- The period change carries each ordered lattice basis vector to the matching vector. -/
theorem periodChange_torusPeriod (τ σ : ℍ) (i : Fin 2) :
    τ.periodPair.periodChange σ.periodPair (τ.torusPeriod i : ℂ) = (σ.torusPeriod i : ℂ) := by
  fin_cases i <;> simp

/-- The first homology class of the period loop at index `i`, with `1` at index zero and
`τ` at index one. -/
def torusPeriodClass (τ : ℍ) (i : Fin 2) :
    ((singularChains ℤ).obj (TopCat.of τ.ComplexTorus)).homology 1 :=
  τ.periodPair.lattice.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv.symm (τ.torusPeriod i)

/-- The inverse first homology equivalence sends each ordered period to its marked class. -/
@[simp]
theorem orbitRelQuotientFirstHomologyEquiv_symm_torusPeriod (τ : ℍ) (i : Fin 2) :
    τ.periodPair.lattice.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv.symm
      (τ.torusPeriod i) = τ.torusPeriodClass i := by
  rfl

/-- The marking class is represented by the projected segment from `b` to `b + τ.torusPeriod i`
for every choice of the lift `b` of the base point. -/
theorem torusPeriodClass_eq_loopClass (τ : ℍ) (i : Fin 2) (b : ℂ) :
    τ.torusPeriodClass i = H₁AddEquivHomology ℤ _
      (loopClass ℤ
        (τ.periodPair.lattice.toAddSubgroup.orbitRelQuotientPeriodLoop b (τ.torusPeriod i))) :=
  τ.periodPair.lattice.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv_symm_apply_eq_loopClass b _

/-- The period displacement of the marked first homology class at index `i`. -/
@[simp]
theorem orbitRelQuotientFirstHomologyEquiv_torusPeriodClass (τ : ℍ) (i : Fin 2) :
    (τ.periodPair.lattice.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv
        (τ.torusPeriodClass i) : ℂ) = ![1, (τ : ℂ)] i := by
  simp only [torusPeriodClass, LinearEquiv.apply_symm_apply, coe_torusPeriod]

private theorem orbitRelQuotientFirstHomologyEquiv_zsmul_torusPeriodClass_add (τ : ℍ) (m n : ℤ) :
    (τ.periodPair.lattice.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv
      (m • τ.torusPeriodClass 0 + n • τ.torusPeriodClass 1) : ℂ) = (m : ℂ) + (n : ℂ) * τ := by
  simp only [map_add, map_zsmul, AddSubgroup.coe_add, AddSubgroupClass.coe_zsmul,
    orbitRelQuotientFirstHomologyEquiv_torusPeriodClass, Matrix.cons_val_zero, Matrix.cons_val_one,
    zsmul_eq_mul, mul_one]

private theorem orbitRelQuotientDilation_map_torusPeriodClass (γ : SL(2, ℤ)) (τ : ℍ) :
    let u := (Units.mk0 (denom γ τ) (denom_ne_zero γ τ))⁻¹
    ∃ hu : u • τ.periodPair.lattice = (γ • τ).periodPair.lattice,
      let φ :=
        τ.periodPair.lattice.orbitRelQuotientDilation (γ • τ).periodPair.lattice (n := 1) u hu
      ContinuousMap.singularHomologyMap ℤ 1 φ.toHomeomorph.toContinuousMap
          (τ.torusPeriodClass 0) =
        γ 0 0 • (γ • τ).torusPeriodClass 0 - γ 1 0 • (γ • τ).torusPeriodClass 1 ∧
      ContinuousMap.singularHomologyMap ℤ 1 φ.toHomeomorph.toContinuousMap
          (τ.torusPeriodClass 1) =
        -(γ 0 1 • (γ • τ).torusPeriodClass 0) + γ 1 1 • (γ • τ).torusPeriodClass 1 := by
  intro u
  have hu : u • τ.periodPair.lattice = (γ • τ).periodPair.lattice := by
    rw [Units.smul_def, Submodule.pointwise_smul_def, lattice_periodPair_smul γ τ,
      PeriodPair.lattice_smul]
    apply congrArg τ.periodPair.lattice.map (LinearMap.ext fun x ↦ ?_)
    rw [DistribSMul.toLinearMap_apply, LinearMap.mulLeft_apply, smul_eq_mul]
  refine ⟨hu, ?_⟩
  intro φ
  have hmap (i : Fin 2) :=
    τ.periodPair.lattice.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv_singularHomologyMap
      (γ • τ).periodPair.lattice.toAddSubgroup (AddMonoidHom.mulLeft (u : ℂ))
      (continuous_const.mul continuous_id) φ.toHomeomorph.toContinuousMap
      (fun z ↦ τ.periodPair.lattice.orbitRelQuotientDilation_mk _ u hu z) (τ.torusPeriodClass i)
  simp only [AddMonoidHom.coe_mulLeft, orbitRelQuotientFirstHomologyEquiv_torusPeriodClass] at hmap
  let a : ℂ := γ 0 0
  let b : ℂ := γ 0 1
  let c : ℂ := γ 1 0
  let d : ℂ := γ 1 1
  let z : ℂ := ↑(γ • τ)
  have hdet : a * d - b * c = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe γ
    rw [Matrix.det_fin_two] at h
    dsimp only [a, b, c, d]
    exact_mod_cast h
  have hdenom : denom γ τ = c * τ + d := ModularGroup.denom_apply γ τ
  have hdenom_ne := denom_ne_zero γ τ
  have hsmul_mul_denom : z * denom γ τ = a * τ + b := by
    rw [← eq_div_iff hdenom_ne, hdenom]
    simpa only [z, algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] using
      coe_specialLinearGroup_apply γ τ
  have hu_mul_denom : (u : ℂ) * denom γ τ = 1 := inv_mul_cancel₀ hdenom_ne
  have h₀ : (u : ℂ) = a + -c * z := by
    apply (mul_left_inj' hdenom_ne).mp
    rw [hu_mul_denom, add_mul, mul_assoc, hsmul_mul_denom, hdenom]
    linear_combination -hdet
  have h₁ : (u : ℂ) * τ = -b + d * z := by
    apply (mul_left_inj' hdenom_ne).mp
    rw [mul_right_comm (u : ℂ), hu_mul_denom, one_mul, add_mul, mul_assoc, hsmul_mul_denom, hdenom]
    linear_combination -(τ : ℂ) * hdet
  let e := (γ • τ).periodPair.lattice.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv
  refine ⟨e.injective (Subtype.ext ?_), e.injective (Subtype.ext ?_)⟩
  · simpa only [e, sub_eq_add_neg, ← neg_zsmul, Int.cast_neg, Matrix.cons_val_zero, mul_one, h₀,
      orbitRelQuotientFirstHomologyEquiv_zsmul_torusPeriodClass_add] using hmap 0
  · simpa only [e, ← neg_zsmul, Int.cast_neg, Matrix.cons_val_zero, Matrix.cons_val_one, h₁,
      orbitRelQuotientFirstHomologyEquiv_zsmul_torusPeriodClass_add] using hmap 1

/-- The modular relation for `γ = !![a, b; c, d]` holds exactly when there is a biholomorphism
whose images of the ordered period classes have columns `(a, -c)` and `(-b, d)` in the target
marking. -/
theorem smul_eq_iff_exists_biholomorph_map_torusPeriodClass (γ : SL(2, ℤ)) (τ σ : ℍ) :
    γ • τ = σ ↔
      ∃ φ : τ.ComplexTorus ≃ₘ^1⟮𝓘(ℂ), 𝓘(ℂ)⟯ σ.ComplexTorus,
        ContinuousMap.singularHomologyMap ℤ 1 φ.toHomeomorph.toContinuousMap
            (τ.torusPeriodClass 0) =
          γ 0 0 • σ.torusPeriodClass 0 - γ 1 0 • σ.torusPeriodClass 1 ∧
        ContinuousMap.singularHomologyMap ℤ 1 φ.toHomeomorph.toContinuousMap
            (τ.torusPeriodClass 1) =
          -(γ 0 1 • σ.torusPeriodClass 0) + γ 1 1 • σ.torusPeriodClass 1 := by
  constructor
  · rintro rfl
    obtain ⟨_, h⟩ := orbitRelQuotientDilation_map_torusPeriodClass γ τ
    exact ⟨_, h⟩
  · rintro ⟨φ, hα, hβ⟩
    obtain ⟨a, hmap⟩ := ContMDiff.exists_singularHomologyMap_eq_mul
      (f := φ.toHomeomorph.toContinuousMap) φ.contMDiff one_ne_zero
    have h₀ := hmap (τ.torusPeriodClass 0)
    have h₁ := hmap (τ.torusPeriodClass 1)
    simp only [hα, hβ, sub_eq_add_neg, ← neg_zsmul, Int.cast_neg,
      orbitRelQuotientFirstHomologyEquiv_zsmul_torusPeriodClass_add,
      orbitRelQuotientFirstHomologyEquiv_torusPeriodClass, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] at h₀ h₁
    rw [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    rw [← ModularGroup.denom_apply γ τ, div_eq_iff (denom_ne_zero γ τ), ModularGroup.denom_apply]
    linear_combination (τ : ℂ) * h₀ - h₁

/-- The complex tori with their ordered standard period classes admit a marking-preserving
biholomorphism exactly when their parameters agree. -/
theorem exists_biholomorph_preserving_torusPeriodClass_iff (τ σ : ℍ) :
    (∃ φ : τ.ComplexTorus ≃ₘ^1⟮𝓘(ℂ), 𝓘(ℂ)⟯ σ.ComplexTorus,
      ∀ i, ContinuousMap.singularHomologyMap ℤ 1 φ.toHomeomorph.toContinuousMap
        (τ.torusPeriodClass i) = σ.torusPeriodClass i) ↔ τ = σ := by
  simpa [Fin.forall_fin_two, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply] using
    (smul_eq_iff_exists_biholomorph_map_torusPeriodClass 1 τ σ).symm

/-- No biholomorphic automorphism of a normalized complex torus fixes the first period class
and adds a nonzero integer multiple of it to the second period class. -/
theorem not_exists_biholomorph_shear_torusPeriodClass (τ : ℍ) (n : ℤ) (hn : n ≠ 0) :
    ¬ ∃ φ : τ.ComplexTorus ≃ₘ^1⟮𝓘(ℂ), 𝓘(ℂ)⟯ τ.ComplexTorus,
      ContinuousMap.singularHomologyMap ℤ 1 φ.toHomeomorph.toContinuousMap (τ.torusPeriodClass 0) =
        τ.torusPeriodClass 0 ∧
      ContinuousMap.singularHomologyMap ℤ 1 φ.toHomeomorph.toContinuousMap (τ.torusPeriodClass 1) =
        τ.torusPeriodClass 1 + n • τ.torusPeriodClass 0 := by
  rintro ⟨φ, h₀, h₁⟩
  have h := (smul_eq_iff_exists_biholomorph_map_torusPeriodClass (ModularGroup.T ^ (-n)) τ τ).mpr
    ⟨φ, by simpa [ModularGroup.coe_T_zpow] using h₀,
      by simpa [ModularGroup.coe_T_zpow, add_comm] using h₁⟩
  rw [modular_T_zpow_smul] at h
  exact hn (by simpa using congrArg UpperHalfPlane.re h)

end UpperHalfPlane
