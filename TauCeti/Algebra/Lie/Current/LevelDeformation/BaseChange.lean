/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.BaseChange.Completion
public import TauCeti.Algebra.Lie.Current.LevelDeformation.OuterDerivation
public import TauCeti.Algebra.Lie.Derivation.BaseChange
import TauCeti.Algebra.Central.TensorProduct
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Extension of scalars for the deformation in the level

Let `L` be a Lie algebra over a commutative ring `R` with an invariant symmetric bilinear form `Φ`,
let `ĝ_Φ` be the residue central extension of the currents `L((t))`, and let `A_ℏ` be the
deformation in the level of the completed enveloping algebra `Û` at the central value `a`: the
completion of `U(ĝ_Φ)`, with `ℏ = K - a` for the central generator `K`. For a commutative
`R`-algebra `S` let `Φ_S` be the extension of `Φ` to `S ⊗[R] L`. This file extends the comparison
`S ⊗[R] U(ĝ_Φ) → U(ĝ_{Φ_S})` of enveloping algebras
(`TauCeti.CurrentAlgebra.extensionEnvelopingBaseChangeHom`) to a homomorphism of `S`-algebras

`S ⊗[R] A_ℏ → A_ℏ(S)`,

where `A_ℏ(S)` is the deformation for `Φ_S` at the image of `a`. It sends `1 ⊗ ℏ` to `ℏ`,
and modulo `ℏ` it is the comparison `S ⊗[R] Û → Û_S` of completed enveloping algebras
(`TauCeti.CurrentAlgebra.completedEnvelopingBaseChangeHom`).

## Main definitions

* `TauCeti.CurrentAlgebra.levelDeformationBaseChangeHom`: the map `S ⊗[R] A_ℏ → A_ℏ(S)`.

## Main results

* `TauCeti.CurrentAlgebra.continuous_levelDeformationBaseChangeHom_tmul`: the comparison of
  deformations is continuous on `A_ℏ`.
* `TauCeti.CurrentAlgebra.levelDeformationBaseChangeHom_one_tmul_levelParameter`: it preserves `ℏ`.
* `TauCeti.CurrentAlgebra.levelSpecialization_levelDeformationBaseChangeHom`: it commutes with the
  specialization at `ℏ = 0`.
* `TauCeti.CurrentAlgebra.completedEnvelopingBaseChangeHom_baseChange_levelDividedDerivation`: for
  `S` finite projective over `R`, the comparisons commute with the derivations `[x, -] / ℏ mod ℏ`.
* `TauCeti.CurrentAlgebra.eq_levelDeformationBaseChangeHom`: it is determined by its values on
  `U(ĝ_Φ)` and continuity.

## References

* E. Frenkel, D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §7.4, for the outer
  derivations obtained by deforming the level.
-/

public section

noncomputable section

open LieAlgebra TauCeti.UniversalEnvelopingAlgebra TensorProduct
open LieAlgebra.ofTwoCocycle (centralElement)

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {R L : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S] [LieRing L]
  [LieAlgebra R L] (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : R)

-- The extension `Φ_S` of the form to `S ⊗[R] L`, its invariance and its symmetry.
local notation "ΦS" => LinearMap.BilinForm.baseChange S Φ
local notation "hΦS" => LinearMap.BilinForm.lieInvariant.baseChange S hΦ
local notation "hΦsS" => LinearMap.BilinForm.isSymm_baseChange S hΦs
local notation "aS" => algebraMap R S a
-- The residue cocycles of `Φ` and `Φ_S`, and the enveloping algebras of the two extensions.
local notation "cR" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "cS" => twoCocycleOfBilinear S (S ⊗[R] L) ΦS hΦS hΦsS
local notation "UR" => UniversalEnvelopingAlgebra R (ofTwoCocycle cR)
local notation "US" => UniversalEnvelopingAlgebra S (ofTwoCocycle cS)
local notation "ιR" => UniversalEnvelopingAlgebra.ι R (L := ofTwoCocycle cR)
local notation "ιS" => UniversalEnvelopingAlgebra.ι S (L := ofTwoCocycle cS)
local notation "ℏR" => ιR (centralElement cR) - algebraMap R UR a
local notation "ℏS" => ιS (centralElement cS) - algebraMap S US aS

/-! ### The deformation -/

private theorem map_extensionEnvelopingBaseChangeHom_supPow_le (n : ℕ) :
    Ideal.map (extensionEnvelopingBaseChangeHom S Φ hΦ hΦs).baseChangeRingHom
        (ModuleTower.supPow (fun n : ℕ ↦ extensionOrderLeftIdeal Φ hΦ hΦs n) (ℏR) n) ≤
      ModuleTower.supPow (fun n : ℕ ↦ extensionOrderLeftIdeal ΦS hΦS hΦsS n) (ℏS) n := by
  rw [Ideal.map_le_iff_le_comap, ModuleTower.supPow_def, ModuleTower.supPow_def]
  refine ModuleTower.sup_span_pow_le_comap (Ideal.map_le_iff_le_comap.1
    (map_extensionEnvelopingBaseChangeHom_extensionOrderLeftIdeal_le S Φ hΦ hΦs n)) ?_ n
  rw [AlgHom.baseChangeRingHom_apply,
    extensionEnvelopingBaseChangeHom_one_tmul_ι_centralElement_sub_algebraMap]

/-- **Coefficient extension of the deformation in the level**: the homomorphism of `S`-algebras
`S ⊗[R] A_ℏ → A_ℏ(S)`, where `A_ℏ(S)` is the deformation for the extension of `Φ` to `S ⊗[R] L` at
the image of `a`. -/
def levelDeformationBaseChangeHom :
    S ⊗[R] LevelDeformation Φ hΦ hΦs a →ₐ[S] LevelDeformation ΦS hΦS hΦsS aS :=
  -- By definition, the unit of `A_ℏ` is the image of `1` and its multiplication is
  -- `ModuleTower.limMul`.
  Algebra.TensorProduct.algHomOfLinearMapTensorProduct
    (ModuleTower.limBaseChange (ModuleTower.supPow_antitone _
        (extensionOrderLeftIdeal_natCast_antitone ΦS hΦS hΦsS))
      (extensionEnvelopingBaseChangeHom S Φ hΦ hΦs)
      (map_extensionEnvelopingBaseChangeHom_supPow_le S Φ hΦ hΦs a))
    (ModuleTower.limBaseChange_tmul_limMul _ _ _
      (exists_forall_mul_mem_supPow_extensionOrderLeftIdeal Φ hΦ hΦs a)
      (exists_forall_mul_mem_supPow_extensionOrderLeftIdeal ΦS hΦS hΦsS aS))
    ((ModuleTower.limBaseChange_tmul_toLimQuotients _ _ _ 1 1).trans
      (congrArg _ (map_one (extensionEnvelopingBaseChangeHom S Φ hΦ hΦs))))

private theorem levelDeformationBaseChangeHom_apply (z : S ⊗[R] LevelDeformation Φ hΦ hΦs a) :
    levelDeformationBaseChangeHom S Φ hΦ hΦs a z =
      ModuleTower.limBaseChange (ModuleTower.supPow_antitone _
        (extensionOrderLeftIdeal_natCast_antitone ΦS hΦS hΦsS))
      (extensionEnvelopingBaseChangeHom S Φ hΦ hΦs)
      (map_extensionEnvelopingBaseChangeHom_supPow_le S Φ hΦ hΦs a) z :=
  Algebra.TensorProduct.algHomOfLinearMapTensorProduct_apply _ _ _ z

/-- The comparison of deformations extends the comparison of enveloping algebras, along the
canonical maps `U(ĝ) → A_ℏ`. -/
-- A pre-simplification rule, since `coe_toLevelDeformation` rewrites a subterm of the left-hand
-- side.
@[simp↓]
theorem levelDeformationBaseChangeHom_tmul_toLevelDeformation (s : S) (b : UR) :
    levelDeformationBaseChangeHom S Φ hΦ hΦs a (s ⊗ₜ toLevelDeformation Φ hΦ hΦs a b) =
      toLevelDeformation ΦS hΦS hΦsS aS
        (extensionEnvelopingBaseChangeHom S Φ hΦ hΦs (s ⊗ₜ b)) := by
  rw [levelDeformationBaseChangeHom_apply, coe_toLevelDeformation, coe_toLevelDeformation,
    ModuleTower.limBaseChange_tmul_toLimQuotients]

/-- The comparison of deformations is continuous on `A_ℏ`. -/
theorem continuous_levelDeformationBaseChangeHom_tmul (s : S) :
    Continuous fun x : LevelDeformation Φ hΦ hΦs a ↦
      levelDeformationBaseChangeHom S Φ hΦ hΦs a (s ⊗ₜ x) := by
  simp only [levelDeformationBaseChangeHom_apply]
  exact ModuleTower.continuous_limBaseChange_tmul _ _ _ s

/-- The comparison of deformations preserves the deformation parameter. -/
@[simp]
theorem levelDeformationBaseChangeHom_one_tmul_levelParameter :
    levelDeformationBaseChangeHom S Φ hΦ hΦs a (1 ⊗ₜ levelParameter Φ hΦ hΦs a) =
      levelParameter ΦS hΦS hΦsS aS := by
  rw [levelParameter_def, levelDeformationBaseChangeHom_tmul_toLevelDeformation,
    extensionEnvelopingBaseChangeHom_one_tmul_ι_centralElement_sub_algebraMap, levelParameter_def]

/-- **The comparisons commute with the specialization at `ℏ = 0`.** -/
@[simp]
theorem levelSpecialization_levelDeformationBaseChangeHom_tmul (s : S)
    (x : LevelDeformation Φ hΦ hΦs a) :
    levelSpecialization ΦS hΦS hΦsS aS (levelDeformationBaseChangeHom S Φ hΦ hΦs a (s ⊗ₜ x)) =
      completedEnvelopingBaseChangeHom S Φ hΦ hΦs a (s ⊗ₜ levelSpecialization Φ hΦ hΦs a x) := by
  refine congrFun ((denseRange_toLevelDeformation Φ hΦ hΦs a).equalizer
    ((isOpenQuotientMap_levelSpecialization ΦS hΦS hΦsS aS).continuous.comp
      (continuous_levelDeformationBaseChangeHom_tmul S Φ hΦ hΦs a s))
    ((continuous_completedEnvelopingBaseChangeHom_tmul S Φ hΦ hΦs a s).comp
      (isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a).continuous) (funext fun b ↦ ?_)) x
  simp only [Function.comp_apply, levelDeformationBaseChangeHom_tmul_toLevelDeformation,
    levelSpecialization_toLevelDeformation, coe_toCompletedEnveloping,
    completedEnvelopingBaseChangeHom_tmul_toLimQuotients, envelopingBaseChangeHom_tmul_mk]

/-- The comparisons commute with the specialization at `ℏ = 0`, on all of `S ⊗[R] A_ℏ`. -/
theorem levelSpecialization_levelDeformationBaseChangeHom
    (z : S ⊗[R] LevelDeformation Φ hΦ hΦs a) :
    levelSpecialization ΦS hΦS hΦsS aS (levelDeformationBaseChangeHom S Φ hΦ hΦs a z) =
      completedEnvelopingBaseChangeHom S Φ hΦ hΦs a
        (Algebra.TensorProduct.map (.id S S) (levelSpecialization Φ hΦ hΦs a) z) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul s x =>
    rw [levelSpecialization_levelDeformationBaseChangeHom_tmul, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply]

variable {S Φ hΦ hΦs a} in
/-- **Uniqueness of the comparison of deformations.** -/
theorem eq_levelDeformationBaseChangeHom
    {g : S ⊗[R] LevelDeformation Φ hΦ hΦs a →ₐ[S] LevelDeformation ΦS hΦS hΦsS aS}
    (hg : Continuous fun x : LevelDeformation Φ hΦ hΦs a ↦ g (1 ⊗ₜ x))
    (h : ∀ b : UR, g (1 ⊗ₜ toLevelDeformation Φ hΦ hΦs a b) =
      toLevelDeformation ΦS hΦS hΦsS aS
        (extensionEnvelopingBaseChangeHom S Φ hΦ hΦs (1 ⊗ₜ b))) :
    g = levelDeformationBaseChangeHom S Φ hΦ hΦs a := by
  refine AlgHom.toLinearMap_injective (LinearMap.ext_one_tmul fun x ↦ ?_)
  refine congrFun ((denseRange_toLevelDeformation Φ hΦ hΦs a).equalizer hg
    (continuous_levelDeformationBaseChangeHom_tmul S Φ hΦ hΦs a 1) (funext fun b ↦ ?_)) x
  exact (h b).trans (levelDeformationBaseChangeHom_tmul_toLevelDeformation S Φ hΦ hΦs a 1 b).symm

/-! ### The divided commutators -/

variable {S Φ hΦ hΦs a}

/-- The image in the deformation over `S` of a lift of a central element is a lift of a central
element. -/
theorem levelDeformationBaseChangeHom_one_tmul_mem_comap_center [Module.Finite R S]
    (x : (Subalgebra.center R (CompletedEnveloping Φ hΦ hΦs a)).comap
      (levelSpecialization Φ hΦ hΦs a)) :
    levelDeformationBaseChangeHom S Φ hΦ hΦs a (1 ⊗ₜ (x : LevelDeformation Φ hΦ hΦs a)) ∈
      (Subalgebra.center S (CompletedEnveloping ΦS hΦS hΦsS aS)).comap
        (levelSpecialization ΦS hΦS hΦsS aS) := by
  rw [Subalgebra.mem_comap, levelSpecialization_levelDeformationBaseChangeHom_tmul]
  exact Subalgebra.map_center_le_center
    (completedEnvelopingBaseChangeHom_surjective S Φ hΦ hΦs a)
    (Subalgebra.mem_map.2
      ⟨_, Algebra.TensorProduct.tmul_mem_center_baseChange 1 x.property, rfl⟩)

/-- **The comparisons commute with the divided commutators.** The extension to `S ⊗[R] Û` of the
derivation `[x, -] / ℏ mod ℏ` of `Û` is the divided commutator with the image of `x` in the
deformation over `S`. -/
theorem completedEnvelopingBaseChangeHom_baseChange_levelDividedDerivation [Module.Finite R S]
    [Module.Projective R S] [Module.Free R L] [∀ n : ℕ, Module.Free R (orderSubmodule R L n)]
    (x : (Subalgebra.center R (CompletedEnveloping Φ hΦ hΦs a)).comap
      (levelSpecialization Φ hΦ hΦs a)) (z : S ⊗[R] CompletedEnveloping Φ hΦ hΦs a) :
    completedEnvelopingBaseChangeHom S Φ hΦ hΦs a
        ((derivationLieAlgebra.baseChange S (levelDividedDerivation Φ hΦ hΦs a x) :
          Module.End S (S ⊗[R] CompletedEnveloping Φ hΦ hΦs a)) z) =
      (levelDividedDerivation ΦS hΦS hΦsS aS
          ⟨_, levelDeformationBaseChangeHom_one_tmul_mem_comap_center x⟩ :
        Module.End S (CompletedEnveloping ΦS hΦS hΦsS aS))
          (completedEnvelopingBaseChangeHom S Φ hΦ hΦs a z) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul s u =>
    obtain ⟨y, rfl⟩ := (isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a).surjective u
    obtain ⟨q, hq⟩ := AlgHom.exists_mul_eq_commutator_of_map_mem_center _
      (levelParameter Φ hΦ hΦs a)
      (exists_levelParameter_mul_eq_of_levelSpecialization_eq_zero Φ hΦ hΦs a) x.property y
    rw [derivationLieAlgebra.baseChange_tmul,
      AlgHom.centerDividedDerivation_apply_of_commutator_eq _ _ _ _ _ _ x hq,
      ← levelSpecialization_levelDeformationBaseChangeHom_tmul,
      ← levelSpecialization_levelDeformationBaseChangeHom_tmul]
    refine (AlgHom.centerDividedDerivation_apply_of_commutator_eq _ _ _ _ _ _ _ ?_).symm
    rw [← levelDeformationBaseChangeHom_one_tmul_levelParameter S Φ hΦ hΦs a, ← map_mul, ← map_mul,
      ← map_mul, ← map_sub]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hq, TensorProduct.tmul_sub]

end TauCeti.CurrentAlgebra
