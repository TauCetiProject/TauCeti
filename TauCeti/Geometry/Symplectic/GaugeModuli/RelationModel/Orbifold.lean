/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Proper.Examples
public import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Quotient
public import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.SO3.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Center
public import TauCeti.Topology.CategoryTheory.ActionGroupoid.Coarse
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.Submersion.SMul

/-!
# The twist quotient of the coprime relation moduli as an orbifold

Let `ζ` be a primitive `r`-th root of unity. The coprime relation moduli
`TauCeti.GaugeModuli.relationModuli r ζ g`, the tuples `(A₁, B₁, …, A_g, B_g)` of `SU(r)` with
`⁅A₁, B₁⁆ ⋯ ⁅A_g, B_g⁆ = ζ • 1` modulo simultaneous conjugation, is a compact smooth manifold, of
dimension `(2g - 2)(r² - 1)` in positive genus (`TauCeti.GaugeModuli.isManifold_relationModuli`,
`TauCeti.GaugeModuli.finrank_quotientModelSpace_conjAct_relationSet`). The finite group
`(Z(SU(r)) × Z(SU(r)))^g` of central twists acts on it by multiplying the entries by central
elements. For `r = 2` and `ζ = -1` its quotient is the `SO(3)` holonomy model of the flat
`SO(3)`-connections of class `w₂ ≠ 0` over a closed surface of genus `g`
(`TauCeti.GaugeModuli.relationModuliSO3EquivCenterTwistQuotient`). Some twists have fixed
points, so this is not the quotient by a free action; this file presents it as an orbifold, by a
proper étale groupoid that keeps the stabilizers.

* **Smoothness.** The central twists act by smooth maps, first on the relation set
  (`TauCeti.GaugeModuli.contMDiffConstSMul_centerTwist_relationSet`), where a twist is left
  multiplication by constants in each entry of `SU(r)^{2g}`, and then on the relation moduli
  (`TauCeti.GaugeModuli.contMDiffConstSMul_centerTwist_relationModuli`), because the quotient map
  is a surjective submersion and twists commute with conjugation.
* **The orbifold.** Hence the action groupoid of the twists on the relation moduli is a proper
  étale Lie groupoid
  (`TauCeti.GaugeModuli.isProperEtaleGroupoid_actionCategory_centerTwist_relationModuli`), of
  dimension `(2g - 2)(r² - 1)` in positive genus, which is `6g - 6` for `SU(2)`.
* **Its coarse space.** For `r = 2` the space of isomorphism classes of this groupoid is
  homeomorphic to the `SO(3)` holonomy model
  (`TauCeti.GaugeModuli.relationModuliSO3HomeomorphIsomorphismClasses`).
* **Its isotropy.** For `ζ = -1` the isotropy group at the class of a tuple is the stabilizer of
  its image in `SO(3)^{2g}` under conjugation
  (`TauCeti.GaugeModuli.stabilizerCenterTwistMulEquivAut`), and in every positive genus some
  isotropy group is the Klein four-group
  (`TauCeti.GaugeModuli.exists_relationModuli_neg_one_nonempty_aut_mulEquiv`), so the orbifold has
  points with nontrivial structure group.

As for the atlases of `relationModuli r ζ g`, which depend on the primitivity hypothesis, no global
instance is installed.

## Main results

* `TauCeti.GaugeModuli.contMDiffConstSMul_centerTwist_relationModuli`: the central twists act
  smoothly on the coprime relation moduli.
* `TauCeti.GaugeModuli.isProperEtaleGroupoid_actionCategory_centerTwist_relationModuli`: their
  action groupoid is a proper étale groupoid.
* `TauCeti.GaugeModuli.relationModuliSO3HomeomorphIsomorphismClasses`: the `SO(3)` holonomy model
  is its coarse space.
* `TauCeti.GaugeModuli.stabilizerCenterTwistMulEquivAut`,
  `TauCeti.GaugeModuli.exists_relationModuli_neg_one_nonempty_aut_mulEquiv`: its isotropy groups
  are the `SO(3)`-stabilizers, and some are Klein four-groups.

## References

* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces*, Duke
  Mathematical Journal 80 (1995), 737–756, §§1–2 (stabilizers of flat connections).
* W. M. Goldman, *Topological components of spaces of representations*, Inventiones
  Mathematicae 93 (1988), 557–607, §2 (the lift of `SO(3)`-representations to `SU(2)`).
-/

public section

noncomputable section

open CategoryTheory Function Manifold Matrix Module MulAction
open scoped ContDiff Manifold Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.GaugeModuli

variable {r g : ℕ} {ζ : ℂ}

local notation "𝓢" => Matrix.specialUnitaryGroup.model (Fin r) ℂ
-- The model space of `SU(r)`: the Lie algebra of its embedded subgroup of units.
local notation "𝔰𝔲ᵣ" => LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
  (I := 𝓘(ℝ, Matrix (Fin r) (Fin r) ℂ)) (TauCeti.GLSpecialUnitary (Fin r) ℂ))
-- The model of the atlas of the relation set, of dimension `(2g - 1)(r² - 1)`.
local notation "𝓡" => 𝓘(ℝ, Fin (finrank ℝ (Fin g → 𝔰𝔲ᵣ × 𝔰𝔲ᵣ) - finrank ℝ 𝔰𝔲ᵣ) → ℝ)
-- The model of the atlas of the relation moduli, of dimension `(2g - 2)(r² - 1)`.
local notation "𝓜" => ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace 𝓢
  (MonoidHom.ker (toPermHom (ConjAct (specialUnitaryGroup (Fin r) ℂ)) (relationSet r ζ g))))
  (Fin (finrank ℝ (Fin g → 𝔰𝔲ᵣ × 𝔰𝔲ᵣ) - finrank ℝ 𝔰𝔲ᵣ) → ℝ)
/-- The central-twist group `(Z(SU(r)) × Z(SU(r)))^g`. -/
local notation "CenterTwist" r:max g:max =>
  Fin g → Subgroup.center (specialUnitaryGroup (Fin r) ℂ) ×
    Subgroup.center (specialUnitaryGroup (Fin r) ℂ)

/-! ### Smoothness of the central twists -/

variable (g) in
/-- **The central twists act smoothly on the coprime relation set**, for the atlas
`TauCeti.GaugeModuli.relationSetChartedSpace`: in each entry of `SU(r)^{2g}` a twist is left
multiplication by a central element. -/
theorem contMDiffConstSMul_centerTwist_relationSet (hζ : IsPrimitiveRoot ζ r) :
    letI := relationSetChartedSpace g hζ
    ContMDiffConstSMul 𝓡 ∞ (CenterTwist r g) (relationSet r ζ g) := by
  let := relationSetChartedSpace g hζ
  have := isManifold_relationSet g hζ
  have hval := (isSmoothEmbedding_coe_relationSet g hζ).contMDiff
  refine ⟨fun ε ↦ (isSmoothEmbedding_coe_relationSet g hζ).contMDiff_iff_comp.2 <|
    contMDiff_pi_iff.2 fun j ↦ ?_⟩
  -- The `j`-th pair of the twisted tuple is the pair of products with the `j`-th twist.
  have hj := (contMDiff_apply (i := j)).comp hval
  exact ((contMDiff_const.mul (contMDiff_fst.comp hj)).prodMk
    (contMDiff_const.mul (contMDiff_snd.comp hj))).congr
      fun x ↦ (coe_centerTwist_smul_relationSet ε x j).symm

variable (g) in
/-- **The central twists act smoothly on the coprime relation moduli**, for the atlas
`TauCeti.GaugeModuli.relationModuliChartedSpace`. -/
theorem contMDiffConstSMul_centerTwist_relationModuli (hζ : IsPrimitiveRoot ζ r) :
    letI := relationModuliChartedSpace g hζ
    ContMDiffConstSMul 𝓘(ℝ, 𝓜) ∞ (CenterTwist r g) (relationModuli r ζ g) := by
  let := relationSetChartedSpace g hζ
  have := contMDiffConstSMul_centerTwist_relationSet g hζ
  let := relationModuliChartedSpace g hζ
  exact (isSubmersion_relationModuli_mk g hζ).contMDiffConstSMul Quotient.mk_surjective le_rfl
    fun ε x ↦ orbitRel.Quotient.smul_mk ε x

/-! ### The proper étale groupoid -/

variable (g) in
/-- **The twist quotient of the coprime relation moduli is an orbifold.** The action groupoid
of the finite group of central twists on `relationModuli r ζ g`, with the atlas
`TauCeti.GaugeModuli.relationModuliChartedSpace` on its objects, is a proper étale Lie
groupoid. Its objects have dimension `(2g - 2)(r² - 1)` in positive genus
(`TauCeti.GaugeModuli.finrank_quotientModelSpace_conjAct_relationSet`), and its coarse space is
the orbit space of the twists. -/
theorem isProperEtaleGroupoid_actionCategory_centerTwist_relationModuli
    (hζ : IsPrimitiveRoot ζ r) :
    letI := relationModuliChartedSpace g hζ
    haveI : IsManifold 𝓘(ℝ, 𝓜) ∞ (relationModuli r ζ g) := isManifold_relationModuli g hζ
    IsProperEtaleGroupoid 𝓘(ℝ, 𝓜) 𝓘(ℝ, 𝓜)
      (ActionCategory (CenterTwist r g) (relationModuli r ζ g)) := by
  let := relationModuliChartedSpace g hζ
  have := isManifold_relationModuli g hζ
  have := contMDiffConstSMul_centerTwist_relationModuli g hζ
  -- A compact manifold modelled on a finite-dimensional space is second countable.
  have := ChartedSpace.secondCountable_of_sigmaCompact 𝓜 (relationModuli r ζ g)
  exact ActionGroupoid.isProperEtaleGroupoid_of_finite _ _ _

/-! ### The coarse space -/

/-- **The `SO(3)` holonomy model is the coarse space of the twist groupoid.** The `SO(3)` holonomy
model of class `ζ` is homeomorphic to the space of isomorphism classes of the action groupoid of
the central twists on `relationModuli 2 ζ g`, by the homeomorphism sending the image of a class
`p` to the isomorphism class of `p`. -/
def relationModuliSO3HomeomorphIsomorphismClasses (ζ : ℂ) (g : ℕ) :
    relationModuliSO3 ζ g ≃ₜ
      Quotient (isIsomorphicSetoid (ActionCategory (CenterTwist 2 g) (relationModuli 2 ζ g))) :=
  (relationModuliSO3EquivCenterTwistQuotient ζ g).trans
    (ActionGroupoid.orbitQuotientHomeomorphIsomorphismClasses _ _)

@[simp]
theorem relationModuliSO3HomeomorphIsomorphismClasses_relationModuliToSO3
    (p : relationModuli 2 ζ g) :
    relationModuliSO3HomeomorphIsomorphismClasses ζ g (relationModuliToSO3 ζ g p) =
      Quotient.mk _ (ActionCategory.objEquiv _ _ p) := by
  rw [relationModuliSO3HomeomorphIsomorphismClasses, Homeomorph.trans_apply,
    relationModuliSO3EquivCenterTwistQuotient_relationModuliToSO3,
    ActionGroupoid.orbitQuotientHomeomorphIsomorphismClasses_mk]

@[simp]
theorem relationModuliSO3HomeomorphIsomorphismClasses_mk_relationSetToSO3
    (x : relationSet 2 ζ g) :
    relationModuliSO3HomeomorphIsomorphismClasses ζ g (Quotient.mk _ (relationSetToSO3 ζ g x)) =
      Quotient.mk _ (ActionCategory.objEquiv _ _ (Quotient.mk _ x : relationModuli 2 ζ g)) := by
  rw [← relationModuliToSO3_mk, relationModuliSO3HomeomorphIsomorphismClasses_relationModuliToSO3]

@[simp]
theorem relationModuliSO3HomeomorphIsomorphismClasses_symm_mk (p : relationModuli 2 ζ g) :
    (relationModuliSO3HomeomorphIsomorphismClasses ζ g).symm
        (Quotient.mk _ (ActionCategory.objEquiv _ _ p)) =
      relationModuliToSO3 ζ g p := by
  rw [Homeomorph.symm_apply_eq, relationModuliSO3HomeomorphIsomorphismClasses_relationModuliToSO3]

/-! ### Isotropy -/

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- **The isotropy groups of the twist groupoid are the `SO(3)`-stabilizers.** For
`x ∈ relationSet 2 (-1) g`, the stabilizer of the image of `x` in `SO(3)^{2g}` under conjugation
is isomorphic to the isotropy group, the automorphism group of the object, at the class of `x` in
the action groupoid of the central twists on `relationModuli 2 (-1) g`. -/
def stabilizerCenterTwistMulEquivAut (x : relationSet 2 (-1) g) :
    stabilizer (ConjAct SO3) (toSO3Tuple g x.val) ≃*
      Aut (ActionCategory.objEquiv (CenterTwist 2 g) (relationModuli 2 (-1) g)
        (Quotient.mk _ x)) :=
  (stabilizerCenterTwistEquiv x).trans (ActionCategory.stabilizerMulEquivAut _ _)

/-- The automorphism of a stabilizing rotation `R` is labelled by the central twist
`TauCeti.stabilizerCenterTwist x.val R`. -/
@[simp]
theorem stabilizerCenterTwistMulEquivAut_apply_hom_hom (x : relationSet 2 (-1) g)
    (R : stabilizer (ConjAct SO3) (toSO3Tuple g x.val)) :
    (stabilizerCenterTwistMulEquivAut x R).asIso.hom.hom = stabilizerCenterTwist x.val R := by
  rw [stabilizerCenterTwistMulEquivAut, MulEquiv.trans_apply,
    ActionCategory.stabilizerMulEquivAut_apply_hom_hom, coe_stabilizerCenterTwistEquiv_apply]

/-- The inverse of the automorphism of a stabilizing rotation `R` is labelled by the inverse of the
central twist `TauCeti.stabilizerCenterTwist x.val R`. -/
@[simp]
theorem stabilizerCenterTwistMulEquivAut_apply_inv_hom (x : relationSet 2 (-1) g)
    (R : stabilizer (ConjAct SO3) (toSO3Tuple g x.val)) :
    (stabilizerCenterTwistMulEquivAut x R).asIso.inv.hom = (stabilizerCenterTwist x.val R)⁻¹ := by
  rw [stabilizerCenterTwistMulEquivAut, MulEquiv.trans_apply,
    ActionCategory.stabilizerMulEquivAut_apply_inv_hom, coe_stabilizerCenterTwistEquiv_apply]

variable (g) in
/-- **The twist orbifold has Klein four isotropy.** In every positive genus, some point of the
action groupoid of the central twists on `relationModuli 2 (-1) g` has isotropy group isomorphic
to `Z(SU(2)) × Z(SU(2)) ≅ ℤ/2 × ℤ/2`, so the twist quotient is not a free quotient. -/
theorem exists_relationModuli_neg_one_nonempty_aut_mulEquiv :
    ∃ p : relationModuli 2 (-1) (g + 1),
      Nonempty (Aut (ActionCategory.objEquiv (CenterTwist 2 (g + 1))
        (relationModuli 2 (-1) (g + 1)) p) ≃* Subgroup.center SU2 × Subgroup.center SU2) := by
  obtain ⟨y, hy, ⟨e⟩⟩ := exists_mem_relationSetSO3_neg_one_nonempty_stabilizer_mulEquiv g
  obtain ⟨x, hx⟩ := relationSetToSO3_surjective (-1) (g + 1) ⟨y, hy⟩
  obtain rfl : toSO3Tuple (g + 1) x.val = y := by
    rw [← coe_relationSetToSO3, hx]
  exact ⟨Quotient.mk _ x, ⟨(stabilizerCenterTwistMulEquivAut x).symm.trans e⟩⟩

end TauCeti.GaugeModuli
