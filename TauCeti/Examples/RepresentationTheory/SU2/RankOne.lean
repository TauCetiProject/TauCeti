/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct.RootPlane
public import TauCeti.Geometry.Lie.RankOne
public import TauCeti.Geometry.Lie.Subgroup.Torus.Root.Character
public import TauCeti.RepresentationTheory.SU2.MaximalTorus

/-!
# Checks: the root, coroot and rank-one homomorphism of `SU(2)`

Let `𝔤` be the native Lie algebra of the Lie group `SU(2)`, with basis `e₀, e₁, e₂` the images of
`-iσ₁/2, -iσ₂/2, -iσ₃/2`, and let `T = {diag(e^{is}, e^{-is})}` be its diagonal maximal torus
(`TauCeti.SU2.nativeTorus`), whose Lie algebra `𝔱` is the line through
`H = diag(i, -i) = -2 e₂` (`TauCeti.SU2.torusGenerator`,
`TauCeti.SU2.toSubmodule_lieSubalgebraOfSubgroup_nativeTorus`). The root data of a compact Lie group
are normalized by three equations: the root character `χ_α` satisfies `dχ_α = i α`, the coroot
`α∨` satisfies `α(α∨) = 2`, and the rank-one homomorphism `φ_α : SU(2) → G` satisfies
`dφ_α(diag(i, -i)) = α∨`. This file checks these normalizations on `G = SU(2)` itself, where all of
the data are explicit.

* Transporting the dot product of `so(3) ≅ 𝔤` gives an invariant form `B` on `𝔤`, for which the
  plane `V = span(e₀, e₁)` is a root plane of `𝔱` with root `α(H) = 2`
  (`TauCeti.Examples.SpecialUnitaryTwo.isRootPlane`,
  `TauCeti.Examples.SpecialUnitaryTwo.root_torusGenerator`): every element of `𝔱` acts on `V` by
  `ad X = α(X) J` for the rotation `J e₁ = e₀`, `J e₀ = -e₁`.
* The root character is `χ_α(diag(e^{is}, e^{-is})) = e^{2is}`
  (`TauCeti.Examples.SpecialUnitaryTwo.rootCharacter_torusExp`).
* The identity of `SU(2)` is the rank-one homomorphism of `α`, with root vectors `e₀ = J e₁` and
  `e₁` (`TauCeti.Examples.SpecialUnitaryTwo.isRankOneMorphism_id`), so the coroot of `α` is
  `α∨ = H`.
* Negative controls. The trivial homomorphism sends `H` to `0`, where `α` takes the value `0 ≠ 2`,
  so it is not a rank-one homomorphism (`TauCeti.IsRankOneMorphism.ne_one`), and its kernel, all
  of `SU(2)`, is not central
  (`TauCeti.Examples.SpecialUnitaryTwo.not_ker_one_le_center`): a kernel escapes `{1, -1}` only
  when the coroot equation already fails. The half coroot `H/2` has `α(H/2) = 1` but
  `exp(2π • H/2) = -1`, so it is not an integral cocharacter
  (`TauCeti.Examples.SpecialUnitaryTwo.root_half_torusGenerator`,
  `TauCeti.Examples.SpecialUnitaryTwo.coe_lieExp_two_pi_smul_half_torusGenerator`), unlike `H`
  itself (`ContMDiffMonoidMorphism.lieExp_two_pi_smul_lieMap_torusGenerator`).
* In matrix terms, conjugation by `diag(e^{it}, e^{-it})` multiplies the root vectors `E₁₂` and
  `E₂₁` of `𝔰𝔩(2, ℂ)` by `e^{2it}` and `e^{-2it}`, and `[H, E₁₂] = 2i E₁₂`,
  `[H, E₂₁] = -2i E₂₁`
  (`TauCeti.Examples.SpecialUnitaryTwo.torusExp_mul_single_zero_one_mul_inv`,
  `TauCeti.Examples.SpecialUnitaryTwo.lie_torusGenerator_single_zero_one`): the eigenvalue of
  `ad H` is `i α(H)`, with the factor `i` of `dχ_α = i α`.

## References

* B. Conrad and C. Landesman, *Compact Lie Groups*, Appendix R, Proposition R.2.1, and § 18 (the
  coroot of a root and the kernel of a rank-one homomorphism).
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, GTM 98, Springer, 1985,
  Chapter V, § 2.
-/

public section

noncomputable section

open Module (Dual)
open scoped ContDiff Manifold

open LieAlgebra.Orthogonal

namespace TauCeti.Examples.SpecialUnitaryTwo

-- Use the operator-norm topology under which `GL(2, ℂ)` and `SU(2)` are Lie groups, as in
-- `TauCeti.RepresentationTheory.SU2.LieGroup`.
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  TauCeti.normedAlgebraRatOfReal
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

open scoped Matrix.Norms.Operator

open TauCeti TauCeti.SU2 Lie

/-- The native Lie algebra `𝔤` of the Lie group `SU(2)`. -/
local notation "𝔤" =>
  LeftInvariantDerivation 𝓘(ℝ, SU2.lieAlgebra.toSubmodule) (GLSpecialUnitary (Fin 2) ℂ)

/-- The Lie algebra `𝔱` of the diagonal torus of `SU(2)`. -/
local notation "𝔱" => LieSubalgebra.toSubmodule
  (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SU2.lieAlgebra.toSubmodule)) SU2.nativeTorus)

/-- The isomorphism of the native Lie algebra of `SU(2)` with `so(3)`, sending the images of
`-iσₐ/2` to the infinitesimal rotations `êₐ`. -/
def lieEquivSoThree : 𝔤 ≃ₗ⁅ℝ⁆ so (Fin 3) ℝ :=
  SU2.nativeLieEquiv.trans suTwoLieEquivSoThree

/-- The inverse isomorphism sends `êₐ` to the image of `-iσₐ/2`, for every coordinate vector. -/
@[simp]
theorem lieEquivSoThree_symm_soThreeEquiv (x : Fin 3 → ℝ) :
    lieEquivSoThree.symm (soThreeEquiv ℝ x) = SU2.nativeLieEquiv.symm (suTwoEquiv x) := by
  rw [LieEquiv.symm_apply_eq]
  simp [lieEquivSoThree]

/-- The isomorphism sends `diag(i, -i) = -2 (-iσ₃/2)` to `-2 Z`, for the generator
`Z = soThreeZ ℝ` of the rotations about the third axis. -/
theorem lieEquivSoThree_torusGenerator :
    lieEquivSoThree SU2.torusGenerator = (-2 : ℝ) • soThreeZ ℝ := by
  rw [lieEquivSoThree, LieEquiv.trans_apply, nativeLieEquiv_torusGenerator, map_smul,
    suTwoLieEquivSoThree_suTwoEquiv]
  congr 2
  ext i
  fin_cases i <;> rfl

/-- The invariant form `B` on the native Lie algebra of `SU(2)`: the dot product of the vectors of
`so(3)`, transported along `TauCeti.Examples.SpecialUnitaryTwo.lieEquivSoThree`
(`TauCeti.Examples.SpecialUnitaryTwo.isSymm_form`,
`TauCeti.Examples.SpecialUnitaryTwo.lieInvariant_form`). -/
def form : LinearMap.BilinForm ℝ 𝔤 :=
  (soThreeForm ℝ).compl₁₂ lieEquivSoThree.toLinearMap lieEquivSoThree.toLinearMap

/-- `B(X, Y)` is the dot product of the vectors of `X` and `Y` in `so(3)`. -/
@[simp]
theorem form_apply (X Y : 𝔤) : form X Y = soThreeForm ℝ (lieEquivSoThree X) (lieEquivSoThree Y) :=
  (rfl)

/-- `B` is symmetric. -/
theorem isSymm_form : form.IsSymm :=
  ⟨fun X Y ↦ by rw [form_apply, form_apply, isSymm_soThreeForm.eq]⟩

/-- `B` is invariant. -/
theorem lieInvariant_form : form.lieInvariant 𝔤 := fun X Y Z ↦ by
  simp only [form_apply, LieEquiv.map_lie]
  exact lieInvariant_soThreeForm _ _ _

/-- `diag(i, -i)` lies in the Lie algebra of the diagonal torus, as an element of `𝔱`. -/
abbrev torusGenerator' : 𝔱 :=
  ⟨SU2.torusGenerator, torusGenerator_mem_lieSubalgebraOfSubgroup_nativeTorus⟩

/-! ### The root plane -/

/-- The line `ℝ Z` of `so(3)` is carried onto `𝔱`. -/
theorem map_span_soThreeZ :
    (ℝ ∙ soThreeZ ℝ).map lieEquivSoThree.symm.toLinearEquiv.toLinearMap = 𝔱 := by
  have h : lieEquivSoThree.symm (soThreeZ ℝ) = (-(1 / 2) : ℝ) • SU2.torusGenerator := by
    rw [LieEquiv.symm_apply_eq, map_smul, lieEquivSoThree_torusGenerator, smul_smul]
    norm_num
  rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap,
    LieEquiv.coe_toLinearEquiv, h, Submodule.span_singleton_smul_eq (by norm_num),
    toSubmodule_lieSubalgebraOfSubgroup_nativeTorus]

/-- The restriction `ℝ Z ≃ 𝔱` of `TauCeti.Examples.SpecialUnitaryTwo.lieEquivSoThree`. -/
def torusEquiv : (ℝ ∙ soThreeZ ℝ) ≃ₗ[ℝ] 𝔱 :=
  (lieEquivSoThree.symm.toLinearEquiv.submoduleMap _).trans (LinearEquiv.ofEq _ _ map_span_soThreeZ)

/-- `TauCeti.Examples.SpecialUnitaryTwo.torusEquiv` is the restriction of the inverse of
`TauCeti.Examples.SpecialUnitaryTwo.lieEquivSoThree`. -/
@[simp]
theorem coe_torusEquiv_apply (H : ℝ ∙ soThreeZ ℝ) :
    (torusEquiv H : 𝔤) = lieEquivSoThree.symm H :=
  (rfl)

/-- The root plane `V = span(e₀, e₁)` of `𝔱`: the image of the plane `Z^⊥` of `so(3)`. -/
def rootPlane : Submodule ℝ 𝔤 :=
  (LinearMap.ker (soThreeForm ℝ (soThreeZ ℝ))).map lieEquivSoThree.symm.toLinearEquiv.toLinearMap

/-- The restriction `Z^⊥ ≃ V` of `TauCeti.Examples.SpecialUnitaryTwo.lieEquivSoThree`. -/
def planeEquiv : LinearMap.ker (soThreeForm ℝ (soThreeZ ℝ)) ≃ₗ[ℝ] rootPlane :=
  lieEquivSoThree.symm.toLinearEquiv.submoduleMap _

/-- `TauCeti.Examples.SpecialUnitaryTwo.planeEquiv` is the restriction of the inverse of
`TauCeti.Examples.SpecialUnitaryTwo.lieEquivSoThree`. -/
@[simp]
theorem coe_planeEquiv_apply (v : LinearMap.ker (soThreeForm ℝ (soThreeZ ℝ))) :
    (planeEquiv v : 𝔤) = lieEquivSoThree.symm v :=
  (rfl)

/-- The root `α` of `𝔱` on the root plane `V`, with `α(diag(i, -i)) = 2`
(`TauCeti.Examples.SpecialUnitaryTwo.root_torusGenerator`). -/
def root : Dual ℝ 𝔱 :=
  -((soThreeForm ℝ (soThreeZ ℝ)).domRestrict _ ∘ₗ torusEquiv.symm.toLinearMap)

/-- The rotation `J` of the root plane `V`, with `J e₁ = e₀`
(`TauCeti.Examples.SpecialUnitaryTwo.coe_rotation_apply`). -/
def rotation : Module.End ℝ rootPlane :=
  -(planeEquiv.conj (soThreeRotation ℝ))

/-- **The root plane of `SU(2)`.** The plane `V = span(e₀, e₁)` is a root plane of the Lie algebra
`𝔱` of the diagonal torus, for the invariant form `B`: every `X ∈ 𝔱` acts on `V` by
`ad X = α(X) J`. -/
theorem isRootPlane : IsRootPlane form 𝔱 root rootPlane rotation :=
  (isRootPlane_soThree.map lieEquivSoThree.symm (fun x y ↦ by simp) torusEquiv (fun _ ↦ rfl)
    planeEquiv (fun _ ↦ rfl)).neg

/-- **The root takes the value `2` on `diag(i, -i)`**, which is therefore the coroot `α∨`. -/
theorem root_torusGenerator : root torusGenerator' = 2 := by
  have h : torusEquiv.symm torusGenerator' =
      ⟨(-2 : ℝ) • soThreeZ ℝ, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    refine Subtype.ext ?_
    rw [coe_torusEquiv_apply, eq_comm, LieEquiv.symm_apply_eq, lieEquivSoThree_torusGenerator]
  rw [root, LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h,
    LinearMap.domRestrict_apply, map_smul, soThreeForm_apply_soThreeEquiv]
  norm_num [dotProduct, Fin.sum_univ_three]

/-- The image `e₀` of `-iσ₁/2` lies in the root plane. -/
theorem mem_rootPlane_single_zero :
    SU2.nativeLieEquiv.symm (suTwoEquiv (Pi.single 0 1)) ∈ rootPlane :=
  Submodule.mem_map.2 ⟨soThreeEquiv ℝ (Pi.single 0 1), by
    simp [dotProduct, Fin.sum_univ_three], by simp⟩

/-- The image `e₁` of `-iσ₂/2` lies in the root plane. -/
theorem mem_rootPlane_single_one :
    SU2.nativeLieEquiv.symm (suTwoEquiv (Pi.single 1 1)) ∈ rootPlane :=
  Submodule.mem_map.2 ⟨soThreeEquiv ℝ (Pi.single 1 1), by
    simp [dotProduct, Fin.sum_univ_three], by simp⟩

/-- **The rotation of the root plane** sends `e₁` to `e₀`, so `(e₀, e₁) = (J e₁, e₁)` is a pair
of root vectors. -/
theorem coe_rotation_apply :
    (rotation ⟨_, mem_rootPlane_single_one⟩ : 𝔤) =
      SU2.nativeLieEquiv.symm (suTwoEquiv (Pi.single 0 1)) := by
  have h : planeEquiv.symm ⟨_, mem_rootPlane_single_one⟩ =
      ⟨soThreeEquiv ℝ (Pi.single 1 1), by
        simp [dotProduct, Fin.sum_univ_three]⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (by rw [coe_planeEquiv_apply, lieEquivSoThree_symm_soThreeEquiv])
  rw [rotation, LinearMap.neg_apply, LinearEquiv.conj_apply_apply, h, Submodule.coe_neg,
    coe_planeEquiv_apply, coe_soThreeRotation_apply, lie_soThreeEquiv, ← map_neg, ← map_neg,
    lieEquivSoThree_symm_soThreeEquiv]
  congr 2
  ext i
  fin_cases i <;> simp [cross_apply]

/-- The root plane is not zero. -/
theorem rootPlane_ne_bot : rootPlane ≠ ⊥ := by
  refine fun h ↦ (map_ne_zero_iff _ SU2.nativeLieEquiv.symm.injective).2
    ((map_ne_zero_iff _ suTwoEquiv.injective).2 (Pi.single_ne_zero_iff.2 one_ne_zero))
    ((Submodule.mem_bot ℝ).1 (h ▸ mem_rootPlane_single_zero))

/-! ### The root character -/

/-- The torus element `diag(e^{is}, e^{-is})`, read in the special unitary subgroup of `GL(2, ℂ)`,
lies in the diagonal torus. -/
theorem symm_torusExp_mem_nativeTorus (s : ℝ) :
    (GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ).symm (SU2.torusExp s) ∈ SU2.nativeTorus :=
  lieExp_smul_torusGenerator s ▸ lieExp_smul_torusGenerator_mem_nativeTorus s

/-- **The root character of `SU(2)`** is `χ_α(diag(e^{is}, e^{-is})) = e^{2is}`: its differential is
`i α`, with `α(diag(i, -i)) = 2`. -/
theorem rootCharacter_torusExp (s : ℝ) :
    isRootPlane.rootCharacter isTorus_nativeTorus.isCompact.isClosed
        isTorus_nativeTorus.isConnected.isPreconnected rootPlane_ne_bot
        ⟨_, symm_torusExp_mem_nativeTorus s⟩ =
      Circle.exp (2 * s) := by
  rw [isRootPlane.rootCharacter_apply_of_lieExp_eq _ _ _ _ (s • torusGenerator')
    (by rw [Submodule.coe_smul, lieExp_smul_torusGenerator]), map_smul, root_torusGenerator,
    smul_eq_mul, mul_comm]

/-! ### The rank-one homomorphism -/

/-- **The identity of `SU(2)` is the rank-one homomorphism of its root**, with root vectors
`e₀ = J e₁` and `e₁`: its differential is the identity, which sends `diag(i, -i)` to the coroot
`α∨ = diag(i, -i)`. -/
theorem isRankOneMorphism_id :
    IsRankOneMorphism form 𝔱 root (SU2.nativeLieEquiv.symm (suTwoEquiv (Pi.single 0 1)))
      (SU2.nativeLieEquiv.symm (suTwoEquiv (Pi.single 1 1))) ContMDiffMonoidMorphism.id where
  injective_lieMap := by
    rw [lieMap_id]
    exact Function.injective_id
  torusGenerator_mem := by
    rw [lieMap_id]
    exact torusGenerator_mem_lieSubalgebraOfSubgroup_nativeTorus
  apply_torusGenerator := by
    simp only [lieMap_id, one_apply_eq_self]
    exact root_torusGenerator
  orthogonal_torusGenerator H hH := by
    have hmem : (H : 𝔤) ∈ ℝ ∙ SU2.torusGenerator :=
      toSubmodule_lieSubalgebraOfSubgroup_nativeTorus ▸ H.property
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
    have hH' : H = c • torusGenerator' := Subtype.ext hc.symm
    rw [hH', map_smul, root_torusGenerator, smul_eq_mul, mul_eq_zero] at hH
    rw [hH', (hH.resolve_right two_ne_zero), zero_smul, ZeroMemClass.coe_zero, map_zero,
      LinearMap.zero_apply]
  exists_pos_smul := ⟨1, one_pos, by simp, by simp⟩

/-- **Negative control: the trivial homomorphism.** Its kernel is all of `SU(2)`, which is not
contained in the center `{1, -1}`. It is not a rank-one homomorphism
(`TauCeti.IsRankOneMorphism.ne_one`): its differential sends `diag(i, -i)` to `0`, where every
functional takes the value `0 ≠ 2`. -/
theorem not_ker_one_le_center :
    ¬((1 : ContMDiffMonoidMorphism 𝓘(ℝ, SU2.lieAlgebra.toSubmodule)
        𝓘(ℝ, SU2.lieAlgebra.toSubmodule) ∞ (GLSpecialUnitary (Fin 2) ℂ)
        (GLSpecialUnitary (Fin 2) ℂ)).toMonoidHom.comp
          (GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ).symm.toMonoidHom).ker ≤
      Subgroup.center SU2 := fun h ↦
  SU2.center_ne_top (top_le_iff.1 fun _ _ ↦ h (MonoidHom.mem_ker.2 rfl))

/-! ### The half coroot -/

/-- The half coroot `diag(i, -i) / 2` pairs with the root to `1`. -/
theorem root_half_torusGenerator : root ((1 / 2 : ℝ) • torusGenerator') = 1 := by
  rw [map_smul, root_torusGenerator]
  norm_num

/-- **Negative control: the half coroot is not integral.** `exp(2π • diag(i, -i) / 2)` is the matrix
`-1`, so `diag(i, -i) / 2` does not lie in the period lattice `(2π)⁻¹ ker(exp)`, unlike the coroot
`diag(i, -i)` (`ContMDiffMonoidMorphism.lieExp_two_pi_smul_lieMap_torusGenerator`). -/
theorem coe_lieExp_two_pi_smul_half_torusGenerator :
    (((lieExp ((2 * Real.pi) • ((1 / 2 : ℝ) • SU2.torusGenerator)) :
      GLSpecialUnitary (Fin 2) ℂ) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  rw [smul_smul, show 2 * Real.pi * (1 / 2) = Real.pi by ring, lieExp_smul_torusGenerator,
    ← GLSpecialUnitary.coe_continuousMulEquiv_apply, ContinuousMulEquiv.apply_symm_apply,
    SU2.coe_torusExp_pi]

/-! ### The complex root vectors -/

/-- **Conjugation by the torus multiplies `E₁₂` by `e^{2it}`**: `diag(e^{it}, e^{-it})` conjugates
the root vector `E₁₂` of `𝔰𝔩(2, ℂ)` to `e^{2it} E₁₂`. -/
theorem torusExp_mul_single_zero_one_mul_inv (t : ℝ) :
    ((SU2.torusExp t : SU2) : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single 0 1 1 *
        (((SU2.torusExp t)⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      Complex.exp (2 * t * Complex.I) • Matrix.single 0 1 1 := by
  rw [← SU2.torusExp_neg, SU2.coe_torusExp, SU2.coe_torusExp]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single, ← Complex.exp_add]
  ring_nf

/-- **Conjugation by the torus multiplies `E₂₁` by `e^{-2it}`**. -/
theorem torusExp_mul_single_one_zero_mul_inv (t : ℝ) :
    ((SU2.torusExp t : SU2) : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single 1 0 1 *
        (((SU2.torusExp t)⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      Complex.exp (-(2 * t * Complex.I)) • Matrix.single 1 0 1 := by
  rw [← SU2.torusExp_neg, SU2.coe_torusExp, SU2.coe_torusExp]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single, ← Complex.exp_add]
  ring_nf

/-- **`ad H` has eigenvalue `2i = i α(H)` on `E₁₂`**: `[diag(i, -i), E₁₂] = 2i E₁₂`, the derivative
at `t = 0` of `torusExp_mul_single_zero_one_mul_inv`. -/
theorem lie_torusGenerator_single_zero_one :
    ⁅SU2.toMatrix (SU2.nativeLieEquiv SU2.torusGenerator),
      (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℂ)⁆ =
      (2 * Complex.I) • (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [toMatrix_nativeLieEquiv_torusGenerator, Ring.lie_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single]
  ring

/-- **`ad H` has eigenvalue `-2i = -i α(H)` on `E₂₁`**: `[diag(i, -i), E₂₁] = -2i E₂₁`. -/
theorem lie_torusGenerator_single_one_zero :
    ⁅SU2.toMatrix (SU2.nativeLieEquiv SU2.torusGenerator),
      (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℂ)⁆ =
      (-(2 * Complex.I)) • (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [toMatrix_nativeLieEquiv_torusGenerator, Ring.lie_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single]
  ring

end TauCeti.Examples.SpecialUnitaryTwo
