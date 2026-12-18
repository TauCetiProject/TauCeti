/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Conjugation.LieGroup
public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Effective
public import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Basic
public import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Manifold
import TauCeti.Geometry.Lie.Subgroup.Countable.Basic
import TauCeti.Geometry.Manifold.Instances.Unitary.Special.TangentSpace
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.GroupTheory.GroupAction.Effective
import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Center
import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# The coprime twisted relation moduli is a smooth manifold

Let `ζ` be a primitive `r`-th root of unity. The twisted relation set `TauCeti.relationSet r ζ g`
of tuples `(A₁, B₁, …, A_g, B_g)` in `SU(r)` with `⁅A₁, B₁⁆ ⋯ ⁅A_g, B_g⁆ = ζ • 1` is a compact
smooth manifold of dimension `(2g - 1)(r² - 1)`
(`TauCeti.GaugeModuli.relationSetChartedSpace`). This file shows that its quotient
`TauCeti.GaugeModuli.relationModuli r ζ g` by simultaneous conjugation is a smooth manifold of
dimension `(2g - 2)(r² - 1)`, and that the quotient map is a smooth submersion whose vertical
directions are the conjugation orbit directions. For `r = 2` and `ζ = -1` it is the space, of
dimension `6g - 6`, of the representations `π₁(Σ_g ∖ pt) → SU(2)` sending the boundary loop to
`-1` modulo conjugation. Its quotient by the finite group `(ℤ/2)^{2g}` of central sign changes is
the representation model of the flat `SO(3)`-connections on the bundle with `w₂ ≠ 0` over a closed
surface of genus `g`.

The conjugation action of `SU(r)` is not free: the center `Z(SU(r)) ≅ μ_r` acts trivially. By the
coprime stabilizer theorem (`TauCeti.relationSet_stabilizer_central`), it is exactly the
stabilizer of every point (`TauCeti.GaugeModuli.stabilizer_conjAct_relationSet`), hence the kernel
of the action (`TauCeti.GaugeModuli.ker_toPermHom_conjAct_relationSet`), so that the effective
action of `PSU(r) = SU(r) ⧸ Z(SU(r))` is free. The action is smooth
(`TauCeti.GaugeModuli.contMDiffSMul_conjAct_relationSet`), since it is the restriction of the
coordinatewise conjugation of `SU(r)^{2g}` to an embedded submanifold, and proper, since `SU(r)` is
compact. The orbit manifold theorem for actions with a single stabilizer
(`ProperSMul.orbitRelQuotientChartedSpaceOfStabilizerEq`) then charts the quotient, keeping the
ineffective kernel in the acting group. As the center is finite, its Lie algebra is zero, and the
dimension of the quotient is `(2g - 1)(r² - 1) - (r² - 1)`.

As in `TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Manifold`, the atlas depends on the
primitivity hypothesis, so no global instance is installed, and matrices carry the `ℓ²` operator
norm.

## Main definitions

* `TauCeti.GaugeModuli.relationModuliChartedSpace`: for a primitive `r`-th root of unity `ζ`, the
  atlas of `relationModuli r ζ g` as the orbit manifold of the conjugation action on the relation
  set.

## Main results

* `TauCeti.GaugeModuli.stabilizer_conjAct_relationSet`,
  `TauCeti.GaugeModuli.ker_toPermHom_conjAct_relationSet`: every point of the coprime relation set
  has stabilizer the center, which is the kernel of the conjugation action.
* `TauCeti.GaugeModuli.contMDiffSMul_conjAct_relationSet`: simultaneous conjugation is a smooth
  action on the coprime relation set.
* `TauCeti.GaugeModuli.isManifold_relationModuli`: the coprime relation moduli is a smooth
  manifold.
* `TauCeti.GaugeModuli.isSubmersion_relationModuli_mk`,
  `TauCeti.GaugeModuli.ker_mfderiv_relationModuli_mk`: the quotient map is a smooth submersion,
  whose vertical tangent vectors are the orbit directions of the conjugation action.
* `TauCeti.GaugeModuli.finrank_quotientModelSpace_conjAct_relationSet`: when the relation set is
  nonempty, for instance in positive genus (`TauCeti.nonempty_relationSet_of_pos`), the model of
  the atlas has dimension `(2g - 2)(r² - 1)`.

## References

* K. Wehrheim and C. T. Woodward, *Floer field theory for coprime rank and degree*,
  arXiv:1601.04924, §3 (Theorem 3.3.3: the moduli space has dimension `(2g - 2)(r² - 1)`).
-/

public section

noncomputable section

open Function Manifold Matrix Module MulAction
open scoped ContDiff Manifold Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.GaugeModuli

variable {r g : ℕ} {ζ : ℂ}

local notation "𝓢" => Matrix.specialUnitaryGroup.model (Fin r) ℂ
local notation "𝓢ᵍ" => ModelWithCorners.pi fun _ : Fin g ↦ ModelWithCorners.prod 𝓢 𝓢
-- The model space of `SU(r)`: the Lie algebra of its embedded subgroup of units.
local notation "𝔰𝔲ᵣ" => LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
  (I := 𝓘(ℝ, Matrix (Fin r) (Fin r) ℂ)) (TauCeti.GLSpecialUnitary (Fin r) ℂ))
-- The model of the atlas of the relation set, of dimension `(2g - 1)(r² - 1)`.
local notation "𝓡" => 𝓘(ℝ, Fin (finrank ℝ (Fin g → 𝔰𝔲ᵣ × 𝔰𝔲ᵣ) - finrank ℝ 𝔰𝔲ᵣ) → ℝ)
-- The kernel of the conjugation action on the relation set.
local notation "𝓚" =>
  MonoidHom.ker (toPermHom (ConjAct (specialUnitaryGroup (Fin r) ℂ)) (relationSet r ζ g))
-- The model of the atlas of the relation moduli, of dimension `(2g - 2)(r² - 1)`.
local notation "𝓜" => ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace 𝓢
  (MonoidHom.ker (toPermHom (ConjAct (specialUnitaryGroup (Fin r) ℂ)) (relationSet r ζ g))))
  (Fin (finrank ℝ (Fin g → 𝔰𝔲ᵣ × 𝔰𝔲ᵣ) - finrank ℝ 𝔰𝔲ᵣ) → ℝ)

/-! ### Stabilizers -/

/-- **Every point of the coprime relation set has stabilizer the center.** When `ζ` is a primitive
`r`-th root of unity, an element of `SU(r)` fixes a point of `relationSet r ζ g` under simultaneous
conjugation exactly when it is central. -/
theorem stabilizer_conjAct_relationSet (hζ : IsPrimitiveRoot ζ r) (x : relationSet r ζ g) :
    stabilizer (ConjAct (specialUnitaryGroup (Fin r) ℂ)) x =
      Subgroup.center (ConjAct (specialUnitaryGroup (Fin r) ℂ)) := by
  ext u
  obtain ⟨v, rfl⟩ := ConjAct.toConjAct.surjective u
  rw [mem_stabilizer_iff, conjAct_smul_relationSet_eq_self_iff hζ, Subgroup.mem_center_iff,
    Subgroup.mem_center_iff, ConjAct.toConjAct.surjective.forall]
  simp only [← map_mul, ConjAct.toConjAct.injective.eq_iff]

/-- **The kernel of the conjugation action on the coprime relation set is the center.** When `ζ`
is a primitive `r`-th root of unity and `relationSet r ζ g` is nonempty, the elements of `SU(r)`
acting trivially on it by simultaneous conjugation are exactly the central ones. -/
theorem ker_toPermHom_conjAct_relationSet (hζ : IsPrimitiveRoot ζ r)
    [Nonempty (relationSet r ζ g)] :
    (toPermHom (ConjAct (specialUnitaryGroup (Fin r) ℂ)) (relationSet r ζ g)).ker =
      Subgroup.center (ConjAct (specialUnitaryGroup (Fin r) ℂ)) :=
  ker_toPermHom_eq_of_forall_stabilizer_eq (stabilizer_conjAct_relationSet hζ)

/-- Every point of the coprime relation set has stabilizer the kernel of the action. -/
private theorem stabilizer_eq_ker (hζ : IsPrimitiveRoot ζ r) (x : relationSet r ζ g) :
    stabilizer (ConjAct (specialUnitaryGroup (Fin r) ℂ)) x = 𝓚 := by
  have : Nonempty (relationSet r ζ g) := ⟨x⟩
  rw [stabilizer_conjAct_relationSet hζ, ker_toPermHom_conjAct_relationSet hζ]

/-! ### The smooth proper action -/

/-- Simultaneous conjugation on the relation set is jointly continuous. -/
instance instContinuousSMulConjActRelationSet :
    ContinuousSMul (ConjAct (specialUnitaryGroup (Fin r) ℂ)) (relationSet r ζ g) :=
  -- `ConjAct (SU(r))` carries the topology of `SU(r)`, and `ConjAct.toConjAct` is the identity.
  ⟨continuous_conjAct_smul_relationSet r ζ g⟩

/-- Simultaneous conjugation on the relation set is proper, since `SU(r)` is compact. -/
instance instProperSMulConjActRelationSet :
    ProperSMul (ConjAct (specialUnitaryGroup (Fin r) ℂ)) (relationSet r ζ g) :=
  properSMul_of_compactSpace _ _

variable (g) in
/-- **Simultaneous conjugation is a smooth action on the coprime relation set**, for the atlas
`TauCeti.GaugeModuli.relationSetChartedSpace`: it is the restriction of the coordinatewise
conjugation of `SU(r)^{2g}` to an embedded submanifold. -/
theorem contMDiffSMul_conjAct_relationSet (hζ : IsPrimitiveRoot ζ r) :
    letI := relationSetChartedSpace g hζ
    ContMDiffSMul 𝓢 𝓡 ∞ (ConjAct (specialUnitaryGroup (Fin r) ℂ)) (relationSet r ζ g) := by
  let := relationSetChartedSpace g hζ
  have := isManifold_relationSet g hζ
  have hval := (isSmoothEmbedding_coe_relationSet g hζ).contMDiff.comp
    (contMDiff_snd (I := 𝓢) (M := ConjAct (specialUnitaryGroup (Fin r) ℂ)))
  refine ⟨(isSmoothEmbedding_coe_relationSet g hζ).contMDiff_iff_comp.2 <|
    contMDiff_pi_iff.2 fun j ↦ ?_⟩
  -- The `j`-th pair of the conjugated tuple is the pair of conjugates of the `j`-th pair.
  have hj := (contMDiff_apply (i := j)).comp hval
  exact (contMDiff_fst.smul (contMDiff_fst.comp hj)).prodMk
    (contMDiff_fst.smul (contMDiff_snd.comp hj))

/-! ### The orbit manifold -/

variable (g) in
/-- **The smooth atlas of the coprime relation moduli.** For a primitive `r`-th root of unity `ζ`,
every point of `relationSet r ζ g` has stabilizer the kernel of the smooth proper conjugation
action, so the orbit space `relationModuli r ζ g` is charted by the orbit manifold theorem for
actions with a single stabilizer (`ProperSMul.orbitRelQuotientChartedSpaceOfStabilizerEq`). The
model has dimension `(2g - 2)(r² - 1)` when the relation set is nonempty
(`TauCeti.GaugeModuli.finrank_quotientModelSpace_conjAct_relationSet`). -/
@[instance_reducible]
def relationModuliChartedSpace (hζ : IsPrimitiveRoot ζ r) :
    ChartedSpace 𝓜 (relationModuli r ζ g) :=
  letI := relationSetChartedSpace g hζ
  haveI := isManifold_relationSet g hζ
  haveI := contMDiffSMul_conjAct_relationSet g hζ
  ProperSMul.orbitRelQuotientChartedSpaceOfStabilizerEq 𝓢 𝓡 (relationSet r ζ g)
    (stabilizer_eq_ker hζ)

variable (g) in
/-- **The coprime relation moduli is a smooth manifold**, for the atlas
`TauCeti.GaugeModuli.relationModuliChartedSpace`. -/
theorem isManifold_relationModuli (hζ : IsPrimitiveRoot ζ r) :
    letI := relationModuliChartedSpace g hζ
    IsManifold 𝓘(ℝ, 𝓜) ∞ (relationModuli r ζ g) :=
  letI := relationSetChartedSpace g hζ
  haveI := isManifold_relationSet g hζ
  haveI := contMDiffSMul_conjAct_relationSet g hζ
  ProperSMul.isManifold_orbitRelQuotientOfStabilizerEq (stabilizer_eq_ker hζ)

variable (g) in
/-- **The quotient map onto the coprime relation moduli is a smooth submersion**, for the atlases
`TauCeti.GaugeModuli.relationSetChartedSpace` and
`TauCeti.GaugeModuli.relationModuliChartedSpace`. -/
theorem isSubmersion_relationModuli_mk (hζ : IsPrimitiveRoot ζ r) :
    letI := relationSetChartedSpace g hζ
    letI := relationModuliChartedSpace g hζ
    IsSubmersion 𝓡 𝓘(ℝ, 𝓜) ∞ (Quotient.mk _ : relationSet r ζ g → relationModuli r ζ g) :=
  letI := relationSetChartedSpace g hζ
  haveI := isManifold_relationSet g hζ
  haveI := contMDiffSMul_conjAct_relationSet g hζ
  ProperSMul.isSubmersion_orbitRelQuotientMkOfStabilizerEq (stabilizer_eq_ker hζ)

/-- **The vertical tangent vectors of the quotient map are the orbit directions.** The kernel of
the differential at `x` of the quotient map `relationSet r ζ g → relationModuli r ζ g` is the
tangent space at `x` of its conjugation orbit, spanned by the fundamental vector fields of the
Lie algebra `𝔰𝔲(r)`. -/
theorem ker_mfderiv_relationModuli_mk (hζ : IsPrimitiveRoot ζ r) (x : relationSet r ζ g) :
    letI := relationSetChartedSpace g hζ
    haveI := isManifold_relationSet g hζ
    haveI := contMDiffSMul_conjAct_relationSet g hζ
    letI := relationModuliChartedSpace g hζ
    (mfderiv 𝓡 𝓘(ℝ, 𝓜) (Quotient.mk _ : relationSet r ζ g → relationModuli r ζ g) x).ker =
      (InfinitesimalAction.fundamental 𝓢 (ConjAct (specialUnitaryGroup (Fin r) ℂ)) 𝓡
        (relationSet r ζ g)).orbitTangent x :=
  letI := relationSetChartedSpace g hζ
  haveI := isManifold_relationSet g hζ
  haveI := contMDiffSMul_conjAct_relationSet g hζ
  ProperSMul.ker_mfderiv_orbitRelQuotientMkOfStabilizerEq (stabilizer_eq_ker hζ) x

variable (r g) in
/-- **The dimension of the coprime relation moduli.** When `ζ` is a primitive `r`-th root of unity
and `relationSet r ζ g` is nonempty, for instance in positive genus
(`TauCeti.nonempty_relationSet_of_pos`), the model of the atlas
`TauCeti.GaugeModuli.relationModuliChartedSpace` has dimension `(2g - 2)(r² - 1)`: the center of
`SU(r)`, which acts trivially, is finite and contributes no dimension, so the dimension is
`dim relationSet r ζ g - dim SU(r) = (2g - 1)(r² - 1) - (r² - 1)`. For `r = 2` and `ζ = -1` it is
`6g - 6`. -/
theorem finrank_quotientModelSpace_conjAct_relationSet (hζ : IsPrimitiveRoot ζ r)
    [Nonempty (relationSet r ζ g)] :
    finrank ℝ 𝓜 = (2 * g - 2) * (r ^ 2 - 1) := by
  have : T2Space (ConjAct (specialUnitaryGroup (Fin r) ℂ)) := (𝓢).t2Space_of_lieGroup ∞
  -- The center of `SU(r)` is finite, so its Lie algebra is zero.
  have hK : TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓢) 𝓚 = ⊥ := by
    rw [ker_toPermHom_conjAct_relationSet hζ]
    have : Finite (Subgroup.center (ConjAct (specialUnitaryGroup (Fin r) ℂ))) :=
      inferInstanceAs (Finite (Subgroup.center (specialUnitaryGroup (Fin r) ℂ)))
    exact TauCeti.Lie.lieSubalgebraOfSubgroup_eq_bot_of_countable (Set.toFinite _).countable
  have hsu : finrank ℝ 𝔰𝔲ᵣ = r ^ 2 - 1 := by
    have := specialUnitaryGroup.finrank_groupLieAlgebra (n := Fin r)
    rw [Fintype.card_fin] at this
    rw [sq]
    -- The Lie algebra of `SU(r)` is the tangent space at `1`, which is by definition the model
    -- space `𝔰𝔲ᵣ` of its smooth structure.
    exact this
  have hR := finrank_sub_finrank_specialUnitary r g
  simp only [ProperSMul.QuotientModelSpace, Subgroup.QuotientModelSpace, finrank_euclideanSpace,
    Fintype.card_fin, finrank_fin_fun]
  rw [hR, hK, hsu, LieSubalgebra.bot_toSubmodule, finrank_bot, Nat.sub_zero, ← Nat.sub_one_mul,
    Nat.sub_sub]

end TauCeti.GaugeModuli
