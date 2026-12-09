/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.SU2.RankOne
public import TauCeti.Geometry.Lie.Subgroup.Torus.Root.Isogeny
public import TauCeti.Geometry.Lie.Subgroup.Unitary.DoubleCover
import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Lie.Covering

/-!
# Checks: the double cover `SU(2) → SO(3)` as a rank-one homomorphism

A rank-one homomorphism `φ : SU(2) → G` of a root `α` (`TauCeti.IsRankOneMorphism`) has injective
differential with `dφ(diag(i, -i)) = α∨` and `α(α∨) = 2`, but `φ` itself need not be injective: its
kernel is only known to lie in the center `{1, -1}` of `SU(2)`
(`TauCeti.IsRankOneMorphism.ker_le_center`). This file checks on the double cover
`SU(2) → SO(3)` that this bound is attained, and records how the coroot is normalized there.

Let `φ` be the double cover `TauCeti.SU2.toSO3`, read on the Lie group `SU(2)`
(`TauCeti.Examples.SpecialUnitaryTwo.nativeToSO3`), and let `T' ≤ SO(3)` be the circle of rotations
about `e₃` (the range of `TauCeti.SU2.rotationTorusHom`), whose preimage is the diagonal torus `T`
of `SU(2)`. The differential of `φ` is bijective, so it carries the root `α` of `T`, with
`α(H) = 2` for `H = diag(i, -i)`, to a root `α'` of `T'`, and the invariant form `B` of `SU(2)` to
an invariant form `B'` on the Lie algebra of `SO(3)`.

* `φ` is a rank-one homomorphism of `α'`
  (`TauCeti.Examples.SpecialUnitaryTwo.isRankOneMorphism_nativeToSO3`), with coroot
  `α'∨ = dφ(H)`.
* `dφ(H) = 2 Z` for the generator `Z` of the rotations about `e₃`, `exp(t Z)` being the rotation of
  `TauCeti.SU2.rotationTorusHom` at `e^{it}`
  (`TauCeti.Examples.SpecialUnitaryTwo.lieMap_nativeToSO3_torusGenerator_eq_two_smul`), and `Z` has
  period `2π` (`lieExp_smul_half_smul_lieMap_nativeToSO3_torusGenerator_eq_one_iff`, in the same
  namespace).
  So `α'(2 Z) = 2`, and the half coroot `Z` is an integral cocharacter of `SO(3)`, whereas the half
  coroot `H / 2` of `SU(2)` is not
  (`TauCeti.Examples.SpecialUnitaryTwo.coe_lieExp_two_pi_smul_half_torusGenerator`).
* The kernel of `φ` is the whole center `{1, -1}`
  (`TauCeti.Examples.SpecialUnitaryTwo.ker_nativeToSO3_comp_eq_center`), so `φ` is not injective
  (`TauCeti.Examples.SpecialUnitaryTwo.not_injective_nativeToSO3`): the kernel bound is attained,
  and a rank-one homomorphism need not be injective.
* The element `diag(i, -i) = diag(e^{iπ/2}, e^{-iπ/2})` of `SU(2)` conjugates `E₁₂` to `-E₁₂`
  (`TauCeti.Examples.SpecialUnitaryTwo.torusExp_pi_div_two_mul_single_zero_one_mul_inv`); it is
  not central (`TauCeti.SU2.torusExp_pi_div_two_not_mem_center`), so it lies in the kernel of no
  rank-one homomorphism
  (`TauCeti.Examples.SpecialUnitaryTwo.apply_torusExp_pi_div_two_ne_one`).

## References

* B. Conrad and C. Landesman, *Compact Lie Groups*, Appendix R, Proposition R.2.1, and § 18 (the
  coroot of a root and the kernel of a rank-one homomorphism).
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, GTM 98, Springer, 1985,
  Chapter V, §§ 2 and 7.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.Examples.SpecialUnitaryTwo

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

open scoped Matrix.Norms.Operator

-- The Lie group `SU(2)` is the special unitary subgroup of `GL(2, ℂ)` for the `L∞` operator
-- topology, as in `TauCeti.RepresentationTheory.SU2.LieGroup`, while `SO(3)` carries the native
-- structure of `Matrix.specialUnitaryGroup`, built from the entrywise topology. Select the operator
-- topology for the `2 × 2` complex matrices only, so that both structures are found.
/-- The `L∞` operator topology on the `2 × 2` complex matrices. -/
local instance linftyOpTopologicalSpaceTwo : TopologicalSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.linftyOpTopologicalSpace _ _ _

/-- Conjugate transposition of the `2 × 2` complex matrices is continuous for the `L∞` operator
topology. -/
local instance linftyOpContinuousStarTwo : ContinuousStar (Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.linftyOpContinuousStar _ ℂ

open TauCeti TauCeti.SU2 Lie

/-- The model space of `SO(3)`. -/
local notation "I₃" => Matrix.specialUnitaryGroup.model (Fin 3) ℝ

/-- The rotation group `SO(3)`. -/
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The identification of the Lie group `SU(2)` with the matrix group. -/
local notation "ε" => GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ

/-- The native Lie algebra `𝔤` of the Lie group `SU(2)`. -/
local notation "𝔤" =>
  LeftInvariantDerivation 𝓘(ℝ, SU2.lieAlgebra.toSubmodule) (GLSpecialUnitary (Fin 2) ℂ)

/-- The Lie algebra `𝔰𝔬(3)` of `SO(3)`. -/
local notation "𝔰𝔬₃" => LeftInvariantDerivation I₃ SO₃

/-- The Lie algebra `𝔱` of the diagonal torus of `SU(2)`. -/
local notation "𝔱" => LieSubalgebra.toSubmodule
  (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SU2.lieAlgebra.toSubmodule)) SU2.nativeTorus)

/-- The Lie algebra `𝔱'` of the circle of rotations about `e₃`. -/
local notation "𝔱'" =>
  LieSubalgebra.toSubmodule (lieSubalgebraOfSubgroup (I := I₃) rotationTorusHom.range)

/-! ### The double cover on the Lie group `SU(2)` -/

/-- The double cover `SU(2) → SO(3)`, `TauCeti.SU2.toSO3`, read on the Lie group `SU(2)` (the
special unitary subgroup of `GL(2, ℂ)`), as a smooth homomorphism. -/
def nativeToSO3 : ContMDiffMonoidMorphism 𝓘(ℝ, SU2.lieAlgebra.toSubmodule) I₃ ∞
    (GLSpecialUnitary (Fin 2) ℂ) SO₃ :=
  ContinuousMonoidHom.toContMDiffMonoidMorphism 𝓘(ℝ, SU2.lieAlgebra.toSubmodule) I₃
    (G := GLSpecialUnitary (Fin 2) ℂ) (G' := SO₃)
    { toMonoidHom := toSO3.comp (ε : GLSpecialUnitary (Fin 2) ℂ →* SU2)
      continuous_toFun := continuous_toSO3.comp (ε).continuous }

@[simp]
theorem nativeToSO3_apply (g : GLSpecialUnitary (Fin 2) ℂ) : nativeToSO3 g = toSO3 (ε g) := by
  rw [nativeToSO3, ContinuousMonoidHom.coe_toContMDiffMonoidMorphism, ContinuousMonoidHom.coe_mk,
    MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_ofClass]

/-- The differential of the double cover is bijective, since it is a covering map. -/
theorem bijective_lieMap_nativeToSO3 : Function.Bijective (lieMap nativeToSO3) := by
  refine nativeToSO3.isLocalHomeomorph_iff_lieMap_bijective.1 ?_
  rw [show ⇑nativeToSO3 = toSO3 ∘ ε from funext nativeToSO3_apply]
  exact isCoveringMap_toSO3.isLocalHomeomorph.comp (ε).toHomeomorph.isLocalHomeomorph

/-- The preimage of the circle of rotations about `e₃` is the diagonal torus of `SU(2)`. -/
theorem comap_nativeToSO3_range_rotationTorusHom :
    rotationTorusHom.range.comap nativeToSO3.toMonoidHom = nativeTorus := by
  ext g
  rw [Subgroup.mem_comap, ContMDiffMonoidMorphism.coe_toMonoidHom, nativeToSO3_apply,
    ← Subgroup.mem_comap, comap_toSO3_range_rotationTorusHom, mem_nativeTorus_iff]

/-- The double cover sends `exp(t diag(i, -i))` to the rotation of
`TauCeti.SU2.rotationTorusHom` at `e^{2it}`. -/
theorem lieExp_smul_lieMap_nativeToSO3_torusGenerator (t : ℝ) :
    lieExp (t • lieMap nativeToSO3 SU2.torusGenerator) =
      rotationTorusHom (Circle.exp (2 * t)) := by
  rw [← map_smul, ← map_lieExp, lieExp_smul_torusGenerator, nativeToSO3_apply,
    ContinuousMulEquiv.apply_symm_apply, torusExp_def, toSO3_torusHom, ← Circle.exp_nsmul,
    nsmul_eq_mul, Nat.cast_ofNat]

/-! ### The root data of `SO(3)` -/

/-- The restriction `𝔱 ≃ 𝔱'` of the differential of the double cover, from the Lie algebra of the
diagonal torus of `SU(2)` to the Lie algebra of the circle of rotations about `e₃`. -/
def rotationTorusLieEquiv : 𝔱 ≃ₗ[ℝ] 𝔱' :=
  (LinearEquiv.ofEq _ _ (by rw [comap_nativeToSO3_range_rotationTorusHom])).trans
    (lieSubalgebraOfSubgroupComapEquiv nativeToSO3 bijective_lieMap_nativeToSO3
      isClosed_range_rotationTorusHom)

@[simp]
theorem coe_rotationTorusLieEquiv_apply (X : 𝔱) :
    (rotationTorusLieEquiv X : 𝔰𝔬₃) = lieMap nativeToSO3 X := by
  rw [rotationTorusLieEquiv, LinearEquiv.trans_apply, coe_lieSubalgebraOfSubgroupComapEquiv_apply,
    LinearEquiv.coe_ofEq_apply]

/-- The differential of the double cover, as an isomorphism of Lie algebras. -/
def nativeToSO3LieEquiv : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔬₃ :=
  LieEquiv.ofBijective (lieMap nativeToSO3) bijective_lieMap_nativeToSO3

@[simp]
theorem nativeToSO3LieEquiv_apply (X : 𝔤) : nativeToSO3LieEquiv X = lieMap nativeToSO3 X :=
  (rfl)

@[simp]
theorem nativeToSO3LieEquiv_symm_lieMap (X : 𝔤) :
    nativeToSO3LieEquiv.symm (lieMap nativeToSO3 X) = X :=
  nativeToSO3LieEquiv.symm_apply_apply X

/-- The invariant form `B'` on the Lie algebra of `SO(3)` for which the differential of the double
cover is an isometry from the invariant form `TauCeti.Examples.SpecialUnitaryTwo.form` of `SU(2)`
(`TauCeti.Examples.SpecialUnitaryTwo.isSymm_rotationForm`,
`TauCeti.Examples.SpecialUnitaryTwo.lieInvariant_rotationForm`). -/
def rotationForm : LinearMap.BilinForm ℝ 𝔰𝔬₃ :=
  form.compl₁₂ nativeToSO3LieEquiv.symm.toLinearMap nativeToSO3LieEquiv.symm.toLinearMap

@[simp]
theorem rotationForm_lieMap (X Y : 𝔤) :
    rotationForm (lieMap nativeToSO3 X) (lieMap nativeToSO3 Y) = form X Y := by
  rw [rotationForm, LinearMap.compl₁₂_apply, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom,
    nativeToSO3LieEquiv_symm_lieMap, nativeToSO3LieEquiv_symm_lieMap]

/-- `B'` is symmetric. -/
theorem isSymm_rotationForm : rotationForm.IsSymm :=
  ⟨fun X Y ↦ by
    rw [rotationForm, LinearMap.compl₁₂_apply, LinearMap.compl₁₂_apply]
    exact isSymm_form.eq _ _⟩

/-- `B'` is invariant. -/
theorem lieInvariant_rotationForm : rotationForm.lieInvariant 𝔰𝔬₃ :=
  lieInvariant_form.compl₁₂ nativeToSO3LieEquiv.symm.toLieHom

/-- The root `α'` of the circle of rotations about `e₃`: the root `α` of the diagonal torus of
`SU(2)` (`TauCeti.Examples.SpecialUnitaryTwo.root`), carried along the differential of the double
cover. -/
def rotationRoot : Module.Dual ℝ 𝔱' :=
  root ∘ₗ rotationTorusLieEquiv.symm.toLinearMap

@[simp]
theorem rotationRoot_rotationTorusLieEquiv (X : 𝔱) :
    rotationRoot (rotationTorusLieEquiv X) = root X := by
  rw [rotationRoot, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]

/-- **The double cover `SU(2) → SO(3)` is a rank-one homomorphism** of the root `α'` of the circle
of rotations about `e₃`, for the invariant form `B'`, with root vectors the images of `e₀ = J e₁`
and `e₁`. Its coroot is the image of `diag(i, -i)`. -/
theorem isRankOneMorphism_nativeToSO3 :
    IsRankOneMorphism rotationForm 𝔱' rotationRoot
      (lieMap nativeToSO3 (SU2.nativeLieEquiv.symm (suTwoEquiv (Pi.single 0 1))))
      (lieMap nativeToSO3 (SU2.nativeLieEquiv.symm (suTwoEquiv (Pi.single 1 1)))) nativeToSO3 :=
  isRankOneMorphism_id.map nativeToSO3 (lieMap nativeToSO3).toLinearMap
    bijective_lieMap_nativeToSO3.1
    (fun X ↦ by rw [lieMap_id, LieHom.coe_toLinearMap, one_apply_eq_self])
    rotationTorusLieEquiv (fun X ↦ coe_rotationTorusLieEquiv_apply X)
    (fun X Y ↦ by
      rw [coe_rotationTorusLieEquiv_apply, coe_rotationTorusLieEquiv_apply, rotationForm_lieMap])

/-! ### The coroot is twice the generator of the rotations -/

/-- Half the coroot of `SO(3)` generates the rotations about `e₃`: `exp(t dφ(diag(i, -i)) / 2)` is
the rotation of `TauCeti.SU2.rotationTorusHom` at `e^{it}`. -/
theorem lieExp_smul_half_smul_lieMap_nativeToSO3_torusGenerator (t : ℝ) :
    lieExp (t • (1 / 2 : ℝ) • lieMap nativeToSO3 SU2.torusGenerator) =
      rotationTorusHom (Circle.exp t) := by
  rw [smul_smul, lieExp_smul_lieMap_nativeToSO3_torusGenerator]
  congr 2
  ring

/-- **The coroot of `SO(3)` is twice the rotation generator.** If `Z` generates the rotations about
`e₃`, `exp(t Z)` being the rotation of `TauCeti.SU2.rotationTorusHom` at `e^{it}`, then the coroot
`dφ(diag(i, -i))` of the double cover is `2 Z`. -/
theorem lieMap_nativeToSO3_torusGenerator_eq_two_smul {Z : 𝔰𝔬₃}
    (hZ : ∀ t : ℝ, lieExp (t • Z) = rotationTorusHom (Circle.exp t)) :
    lieMap nativeToSO3 SU2.torusGenerator = (2 : ℝ) • Z := by
  refine oneParameterSubgroup_injective (I := I₃) (G := SO₃) (ContinuousMonoidHom.ext fun t ↦ ?_)
  rw [← ofAdd_toAdd t, oneParameterSubgroup_apply, oneParameterSubgroup_apply,
    lieExp_smul_lieMap_nativeToSO3_torusGenerator, smul_smul, hZ, mul_comm]

/-- **The rotation generator has period `2π`**, so half the coroot of `SO(3)` is an integral
cocharacter: `exp(t dφ(diag(i, -i)) / 2) = 1` exactly when `t ∈ 2πℤ`. -/
theorem lieExp_smul_half_smul_lieMap_nativeToSO3_torusGenerator_eq_one_iff {t : ℝ} :
    lieExp (t • (1 / 2 : ℝ) • lieMap nativeToSO3 SU2.torusGenerator) = 1 ↔
      ∃ n : ℤ, t = n * (2 * Real.pi) := by
  rw [lieExp_smul_half_smul_lieMap_nativeToSO3_torusGenerator, ← map_one rotationTorusHom,
    rotationTorusHom_injective.eq_iff, Circle.exp_eq_one]

/-! ### The kernel -/

/-- **The kernel bound is attained.** The kernel of the rank-one homomorphism `SU(2) → SO(3)`, read
on the matrix group `SU(2)`, is the whole center `{1, -1}`. -/
theorem ker_nativeToSO3_comp_eq_center :
    (nativeToSO3.toMonoidHom.comp (ε).symm.toMonoidHom).ker = Subgroup.center SU2 := by
  rw [← ker_toSO3]
  congr 1
  ext g
  simp

/-- **A rank-one homomorphism need not be injective**: the double cover `SU(2) → SO(3)` sends `-1`
to `1`. -/
theorem not_injective_nativeToSO3 : ¬Function.Injective nativeToSO3 := fun h ↦ by
  have h₁ : (ε).symm (torusExp Real.pi) = 1 := h (by
    rw [nativeToSO3_apply, nativeToSO3_apply, ContinuousMulEquiv.apply_symm_apply, map_one,
      map_one, ← MonoidHom.mem_ker, ker_toSO3, mem_center_iff, coe_torusExp_pi]
    exact Or.inr rfl)
  have h₂ := congrArg (fun g ↦ ((ε g : SU2) : Matrix (Fin 2) (Fin 2) ℂ)) h₁
  simp only [ContinuousMulEquiv.apply_symm_apply, coe_torusExp_pi, map_one] at h₂
  exact absurd (congrFun (congrFun h₂ 0) 0) (by norm_num)

/-! ### The element `diag(i, -i)`

The torus element `torusExp (π / 2) = diag(e^{iπ/2}, e^{-iπ/2})` (`TauCeti.SU2.coe_torusExp`) is
`diag(i, -i)`. -/

/-- **Conjugation by `diag(i, -i)` sends `E₁₂` to `-E₁₂`.** -/
theorem torusExp_pi_div_two_mul_single_zero_one_mul_inv :
    ((torusExp (Real.pi / 2) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single 0 1 1 *
        (((torusExp (Real.pi / 2))⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      -Matrix.single 0 1 1 := by
  rw [torusExp_mul_single_zero_one_mul_inv, show 2 * (Real.pi / 2 : ℝ) * Complex.I =
    Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I, neg_one_smul]

/-- **`diag(i, -i)` lies in the kernel of no rank-one homomorphism**, since that kernel is central
(`TauCeti.IsRankOneMorphism.ker_le_center`). -/
theorem apply_torusExp_pi_div_two_ne_one {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}
    {t : Submodule ℝ (LeftInvariantDerivation I G)} {α : Module.Dual ℝ t}
    {u w : LeftInvariantDerivation I G}
    {φ : ContMDiffMonoidMorphism 𝓘(ℝ, SU2.lieAlgebra.toSubmodule) I ∞
      (GLSpecialUnitary (Fin 2) ℂ) G}
    (hφ : IsRankOneMorphism B t α u w φ) : φ ((ε).symm (torusExp (Real.pi / 2))) ≠ 1 :=
  fun h ↦ torusExp_pi_div_two_not_mem_center (hφ.ker_le_center h)

end TauCeti.Examples.SpecialUnitaryTwo
