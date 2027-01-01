/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Unitary.Special
public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.RepresentationTheory.SU2.Basic
public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.Geometry.Manifold.Algebra.CommutatorProduct
import TauCeti.Geometry.Manifold.Instances.Unitary.Special.TangentSpace
import TauCeti.Geometry.Manifold.NormalForm.Submersion
import TauCeti.Geometry.Manifold.RegularValue.ManifoldLevel
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Submersion
import TauCeti.LinearAlgebra.Matrix.Commute
import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Center
import TauCeti.RepresentationTheory.SU2.Adjoint
import TauCeti.Topology.Algebra.Group.Preconnected

/-!
# The coprime twisted relation set is a smooth manifold

Let `ζ` be a primitive `r`-th root of unity. The twisted relation set
`TauCeti.relationSet r ζ g` of tuples `(A₁, B₁, …, A_g, B_g)` in `SU(r)` with
`⁅A₁, B₁⁆ ⋯ ⁅A_g, B_g⁆ = ζ • 1` is the fibre over the central element `ζ • 1` of the ordered
commutator product `TauCeti.commutatorProduct g : SU(r)^{2g} → SU(r)`, which is smooth for the
native Lie-group structure of `SU(r)` (`TauCeti.contMDiff_commutatorProduct`). This file shows
that every point of this fibre is a regular point
(`TauCeti.GaugeModuli.isRegularPoint_commutatorProduct_of_mem_relationSet`), so that the relation
set is a compact embedded submanifold of `SU(r)^{2g}` of dimension `(2g - 1)(r² - 1)`.

Regularity holds at every tuple `x` whose trace-free centralizer vanishes
(`TauCeti.GaugeModuli.isRegularPoint_commutatorProduct`), which by Schur's lemma includes every
point of the coprime relation set. It is the matrix computation of
`TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Submersion`, read on the manifolds. A
tangent vector of `SU(r)` at `P` is, in the matrices, of the form `Z P` with `Z ∈ 𝔰𝔲(r)`
(`Matrix.specialUnitaryGroup.mem_range_mfderiv_val_iff_mul_star`). The derivative of the matrix
commutator product at `x` reaches every such vector along some direction `(Aⱼ ξⱼ, Bⱼ ηⱼ)` with
`ξⱼ, ηⱼ ∈ 𝔰𝔲(r)` (`TauCeti.GaugeModuli.range_fderiv_matrixCommutatorProduct_mul`), which is the
velocity at `t = 0` of the curve `t ↦ (Aⱼ exp (t ξⱼ), Bⱼ exp (t ηⱼ))ⱼ` in `SU(r)^{2g}`. The
inclusion of `SU(r)` into the matrices being an immersion, the manifold derivative of the
commutator product is onto.

The atlas is the regular-fibre atlas of `TauCeti.regularFiberChartedSpace`, transported to
`relationSet r ζ g` along the identity of points. No global instance is installed, since the
atlas depends on the primitivity hypothesis. Its tangent space at `x` is the kernel of the
derivative of the commutator product, the space of first-order deformations of `x` preserving the
relation. In the holonomy description of the fixed-determinant moduli space of a surface of genus
`g`, this is the smooth manifold of framed central-curvature connections, on which the projective
unitary group acts freely (`TauCeti.isCancelSMul_psu_relationSet`).

As for the smooth structure of `SU(r)`, matrices carry the `ℓ²` operator norm: the statements are
made with `open scoped Matrix.Norms.L2Operator` and the local instance
`Matrix.l2OpNormedAlgebraReal`.

## Main definitions

* `TauCeti.GaugeModuli.relationSetChartedSpace`: for a primitive `r`-th root of unity `ζ`, the
  atlas of `relationSet r ζ g` as a regular fibre of the commutator product.

## Main results

* `TauCeti.GaugeModuli.isRegularPoint_commutatorProduct`,
  `TauCeti.GaugeModuli.isRegularPoint_commutatorProduct_of_mem_relationSet`: the commutator
  product is a submersion at every tuple with vanishing trace-free centralizer, in particular at
  every point of the coprime twisted relation set.
* `TauCeti.GaugeModuli.map_nhds_commutatorProduct`: the commutator product is open at every tuple
  with vanishing trace-free centralizer.
* `TauCeti.GaugeModuli.map_nhds_commutatorProduct_of_not_commute`,
  `TauCeti.GaugeModuli.map_nhds_commutatorElement`: in `SU(2)`, the commutator product is open at
  every tuple with a noncommuting pair, and the commutator at every noncommuting pair.
* `TauCeti.GaugeModuli.dense_setOf_commutatorProduct_ne_one`: in positive genus, the tuples of
  `SU(2)` with nontrivial commutator product are dense.
* `TauCeti.GaugeModuli.isManifold_relationSet`,
  `TauCeti.GaugeModuli.isSmoothEmbedding_coe_relationSet`: the coprime twisted relation set is a
  smooth manifold, smoothly embedded in `SU(r)^{2g}`.
* `TauCeti.GaugeModuli.range_mfderiv_coe_relationSet`: its tangent space at `x` is the kernel of
  the derivative of the commutator product at `x`.
* `TauCeti.GaugeModuli.finrank_specialUnitaryModel`,
  `TauCeti.GaugeModuli.finrank_sub_finrank_specialUnitary`: the model space of `SU(r)` has
  dimension `r² - 1`, and the model of the atlas has dimension `(2g - 1)(r² - 1)`.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §3.
* K. Wehrheim and C. T. Woodward, *Floer field theory for coprime rank and degree*,
  arXiv:1601.04924, §3 (Theorem 3.3.3 and Remark 3.3.7).
-/

public section

noncomputable section

open Function Matrix Module NormedSpace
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

variable (g) in
private theorem contMDiff_commutatorProduct_specialUnitaryGroup :
    ContMDiff 𝓢ᵍ 𝓢 ∞ (commutatorProduct (G := specialUnitaryGroup (Fin r) ℂ) g) :=
  contMDiff_commutatorProduct g

/-- The curve `t ↦ (Aⱼ exp (t ξⱼ), Bⱼ exp (t ηⱼ))ⱼ` in `SU(r)^{2g}` through
`x = (Aⱼ, Bⱼ)ⱼ`, for directions `w = (ξⱼ, ηⱼ)ⱼ` in `𝔰𝔲(r)`. -/
private def tupleExpCurve
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (w : Fin g → specialUnitaryLieAlgebra (Fin r) × specialUnitaryLieAlgebra (Fin r)) (t : ℝ) :
    Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ :=
  fun j ↦
    (specialUnitaryGroup.mulExpCurve (x j).1
        (mem_specialUnitaryLieAlgebra_iff.mp (w j).1.property) t,
      specialUnitaryGroup.mulExpCurve (x j).2
        (mem_specialUnitaryLieAlgebra_iff.mp (w j).2.property) t)

private theorem tupleExpCurve_zero
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (w : Fin g → specialUnitaryLieAlgebra (Fin r) × specialUnitaryLieAlgebra (Fin r)) :
    tupleExpCurve x w 0 = x :=
  funext fun j ↦ Prod.ext (by simp [tupleExpCurve]) (by simp [tupleExpCurve])

private theorem contMDiff_tupleExpCurve
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (w : Fin g → specialUnitaryLieAlgebra (Fin r) × specialUnitaryLieAlgebra (Fin r)) :
    ContMDiff 𝓘(ℝ) 𝓢ᵍ ∞ (tupleExpCurve x w) :=
  contMDiff_pi_iff.2 fun _ ↦ (specialUnitaryGroup.contMDiff_mulExpCurve _ _).prodMk
    (specialUnitaryGroup.contMDiff_mulExpCurve _ _)

/-- Read in the matrices, the commutator product along `tupleExpCurve x w` has velocity at `t = 0`
the derivative of the matrix commutator product in the direction `(Aⱼ ξⱼ, Bⱼ ηⱼ)ⱼ`. -/
private theorem hasDerivAt_commutatorProduct_tupleExpCurve
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (w : Fin g → specialUnitaryLieAlgebra (Fin r) × specialUnitaryLieAlgebra (Fin r)) :
    HasDerivAt (fun t ↦ ((commutatorProduct g (tupleExpCurve x w t) :
      specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ))
      (fderiv ℝ (matrixCommutatorProduct r g)
        (fun j ↦ (((x j).1 : Matrix (Fin r) (Fin r) ℂ), ((x j).2 : Matrix (Fin r) (Fin r) ℂ)))
        (fun j ↦ ((x j).1 * ((w j).1 : Matrix (Fin r) (Fin r) ℂ),
          (x j).2 * ((w j).2 : Matrix (Fin r) (Fin r) ℂ)))) 0 := by
  let c : ℝ → Fin g → Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ := fun t j ↦
    (((tupleExpCurve x w t j).1 : Matrix (Fin r) (Fin r) ℂ),
      ((tupleExpCurve x w t j).2 : Matrix (Fin r) (Fin r) ℂ))
  have hc : HasDerivAt c (fun j ↦ ((x j).1 * ((w j).1 : Matrix (Fin r) (Fin r) ℂ),
      (x j).2 * ((w j).2 : Matrix (Fin r) (Fin r) ℂ))) 0 :=
    hasDerivAt_pi.2 fun j ↦ (specialUnitaryGroup.hasDerivAt_coe_mulExpCurve _ _).prodMk
      (specialUnitaryGroup.hasDerivAt_coe_mulExpCurve _ _)
  have hc0 : c 0 = fun j ↦ (((x j).1 : Matrix (Fin r) (Fin r) ℂ),
      ((x j).2 : Matrix (Fin r) (Fin r) ℂ)) := by
    simp [c, tupleExpCurve_zero]
  have h := ((contDiff_matrixCommutatorProduct (n := 1)).differentiable one_ne_zero
    (c 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  rw [hc0] at h
  exact h.congr_of_eventuallyEq (.of_forall fun t ↦ (matrixCommutatorProduct_coe _).symm)

/-- The derivative of the commutator product at `x`, read in the matrices, sends the velocity of
`tupleExpCurve x w` to the derivative of the matrix commutator product in the direction
`(Aⱼ ξⱼ, Bⱼ ηⱼ)ⱼ`. -/
private theorem mfderiv_val_mfderiv_commutatorProduct_tupleExpCurve
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (w : Fin g → specialUnitaryLieAlgebra (Fin r) × specialUnitaryLieAlgebra (Fin r)) :
    mfderiv 𝓢 𝓘(ℝ, Matrix (Fin r) (Fin r) ℂ) Subtype.val (commutatorProduct g x)
        (mfderiv 𝓢ᵍ 𝓢 (commutatorProduct g) x
          (mfderiv 𝓘(ℝ) 𝓢ᵍ (tupleExpCurve x w) 0 (1 : ℝ))) =
      fderiv ℝ (matrixCommutatorProduct r g)
        (fun j ↦ (((x j).1 : Matrix (Fin r) (Fin r) ℂ), ((x j).2 : Matrix (Fin r) (Fin r) ℂ)))
        (fun j ↦ ((x j).1 * ((w j).1 : Matrix (Fin r) (Fin r) ℂ),
          (x j).2 * ((w j).2 : Matrix (Fin r) (Fin r) ℂ))) := by
  have hcp := contMDiff_commutatorProduct_specialUnitaryGroup (r := r) g
  have hγ := contMDiff_tupleExpCurve x w
  -- Two chain rules along the curve, at its base point; that point is `x`, but only
  -- propositionally, so it is generalized first.
  suffices key : ∀ y, tupleExpCurve x w 0 = y →
      mfderiv 𝓢 𝓘(ℝ, Matrix (Fin r) (Fin r) ℂ) Subtype.val (commutatorProduct g y)
        (mfderiv 𝓢ᵍ 𝓢 (commutatorProduct g) y
          (mfderiv 𝓘(ℝ) 𝓢ᵍ (tupleExpCurve x w) 0 (1 : ℝ))) =
      deriv (fun t ↦ ((commutatorProduct g (tupleExpCurve x w t) :
        specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)) 0 by
    rw [key x (tupleExpCurve_zero x w), (hasDerivAt_commutatorProduct_tupleExpCurve x w).deriv]
  rintro _ rfl
  have h1 := mfderiv_comp_apply (0 : ℝ) (specialUnitaryGroup.contMDiff_val.mdifferentiableAt
    (x := (commutatorProduct g ∘ tupleExpCurve x w) 0) (by simp))
    ((hcp.comp hγ).mdifferentiableAt (by simp)) (1 : ℝ)
  have h2 := mfderiv_comp_apply (0 : ℝ) (hcp.mdifferentiableAt (x := tupleExpCurve x w 0) (by simp))
    (hγ.mdifferentiableAt (by simp)) (1 : ℝ)
  rw [h2, mfderiv_eq_fderiv] at h1
  exact h1.symm.trans (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (F := Matrix (Fin r) (Fin r) ℂ))

/-- **The commutator product is a submersion at a point with vanishing trace-free centralizer.**
Let `x = (A₁, B₁, …, A_g, B_g)` be a tuple in `SU(r)` such that the only trace-free matrix
commuting with every `Aⱼ` and `Bⱼ` is `0`. Then the manifold derivative at `x` of the ordered
commutator product `SU(r)^{2g} → SU(r)` is surjective. -/
theorem isRegularPoint_commutatorProduct
    {x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ}
    (hcent : ∀ Y : Matrix (Fin r) (Fin r) ℂ, (∀ j, Commute Y ((x j).1 : Matrix (Fin r) (Fin r) ℂ) ∧
      Commute Y ((x j).2 : Matrix (Fin r) (Fin r) ℂ)) → Y.trace = 0 → Y = 0) :
    IsRegularPoint 𝓢ᵍ 𝓢 (commutatorProduct g) x := by
  set P := commutatorProduct g x
  rw [isRegularPoint_iff]
  intro v
  -- The image `V` of `v` in the matrices is `Z P` for some `Z ∈ 𝔰𝔲(r)`.
  set V : Matrix (Fin r) (Fin r) ℂ := mfderiv 𝓢 𝓘(ℝ, Matrix (Fin r) (Fin r) ℂ) Subtype.val P v
  have hZ := specialUnitaryGroup.mem_range_mfderiv_val_iff_mul_star.mp ⟨v, rfl⟩
  set Z : specialUnitaryLieAlgebra (Fin r) :=
    ⟨V * star (P : Matrix (Fin r) (Fin r) ℂ), mem_specialUnitaryLieAlgebra_iff.mpr hZ⟩
  have hZP : (Z : Matrix (Fin r) (Fin r) ℂ) * P = V := by
    simp only [Z]
    rw [Matrix.mul_assoc, specialUnitaryGroup.star_mul_self, Matrix.mul_one]
  -- The derivative of the matrix commutator product reaches `Z P` along some direction `w`.
  obtain ⟨w, hw⟩ : (Z : Matrix (Fin r) (Fin r) ℂ) * P ∈ Set.range fun w : Fin g →
      specialUnitaryLieAlgebra (Fin r) × specialUnitaryLieAlgebra (Fin r) ↦
        fderiv ℝ (matrixCommutatorProduct r g)
          (fun j ↦ (((x j).1 : Matrix (Fin r) (Fin r) ℂ), ((x j).2 : Matrix (Fin r) (Fin r) ℂ)))
          (fun j ↦ ((x j).1 * ((w j).1 : Matrix (Fin r) (Fin r) ℂ),
            (x j).2 * ((w j).2 : Matrix (Fin r) (Fin r) ℂ))) := by
    rw [range_fderiv_matrixCommutatorProduct_mul hcent]
    exact ⟨Z, rfl⟩
  -- The derivative of the inclusion of `SU(r)` being injective, the velocity of the exponential
  -- curve in the direction `w` is a preimage of `v`.
  refine ⟨mfderiv 𝓘(ℝ) 𝓢ᵍ (tupleExpCurve x w) 0 (1 : ℝ), ?_⟩
  exact (specialUnitaryGroup.isImmersion_val.isImmersionAt P).mfderiv_injective (by simp)
    ((mfderiv_val_mfderiv_commutatorProduct_tupleExpCurve x w).trans (hw.trans hZP))

open Filter Set Topology in
/-- **The commutator product is open at a tuple with vanishing trace-free centralizer.** If the only
trace-free matrix commuting with every entry of the tuple `x` in `SU(r)` is `0`, then the ordered
commutator product `SU(r)^{2g} → SU(r)` maps the neighbourhoods of `x` onto the neighbourhoods of
its value, since it is a submersion at `x`. -/
theorem map_nhds_commutatorProduct
    {x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ}
    (hcent : ∀ Y : Matrix (Fin r) (Fin r) ℂ, (∀ j, Commute Y ((x j).1 : Matrix (Fin r) (Fin r) ℂ) ∧
      Commute Y ((x j).2 : Matrix (Fin r) (Fin r) ℂ)) → Y.trace = 0 → Y = 0) :
    map (commutatorProduct g) (𝓝 x) = 𝓝 (commutatorProduct g x) := by
  have hsm := ((contMDiff_commutatorProduct (G := specialUnitaryGroup (Fin r) ℂ)
    (I := specialUnitaryGroup.model (Fin r) ℂ) (n := ∞) g).contMDiffOn
      |>.isSubmersionAt_iff_surjective_mfderiv isOpen_univ (mem_univ x) (by simp)).2
    (isRegularPoint_iff.1 (isRegularPoint_commutatorProduct hcent))
  exact hsm.map_nhds_eq

/-! ### Openness of the commutator product of `SU(2)` -/

section SU2

open Filter Set Topology
open scoped commutatorElement

/-- **The commutator product of `SU(2)` is open at every tuple with a noncommuting pair**, since the
trace-free centralizer of such a tuple vanishes
(`TauCeti.eq_zero_of_commute_of_trace_eq_zero_fin_two`). -/
theorem map_nhds_commutatorProduct_of_not_commute {x : Fin g → SU2 × SU2}
    (hx : ∃ j, ¬Commute (x j).1 (x j).2) :
    map (commutatorProduct g) (𝓝 x) = 𝓝 (commutatorProduct g x) := by
  obtain ⟨j, hj⟩ := hx
  exact map_nhds_commutatorProduct fun Y hY ↦ eq_zero_of_commute_of_trace_eq_zero_fin_two
    (fun h ↦ hj (Subtype.ext h.eq)) (hY j).1 (hY j).2

/-- The commutator `SU(2) × SU(2) → SU(2)` is open at every noncommuting pair. -/
theorem map_nhds_commutatorElement {p : SU2 × SU2} (hp : ¬Commute p.1 p.2) :
    map (fun q : SU2 × SU2 ↦ ⁅q.1, q.2⁆) (𝓝 p) = 𝓝 ⁅p.1, p.2⁆ := by
  have h := map_nhds_commutatorProduct_of_not_commute (x := fun _ : Fin 1 ↦ p) ⟨0, hp⟩
  have hnhds : map (fun (q : SU2 × SU2) (_ : Fin 1) ↦ q) (𝓝 p) = 𝓝 fun _ ↦ p :=
    (Homeomorph.funUnique (Fin 1) (SU2 × SU2)).symm.map_nhds_eq p
  have hone (q : SU2 × SU2) : commutatorProduct 1 (fun _ ↦ q) = ⁅q.1, q.2⁆ := by
    simp [commutatorProduct_apply]
  simpa only [← hnhds, Filter.map_map, Function.comp_def, hone] using h

/-- In positive genus, the tuples of `SU(2)` with nontrivial commutator product are dense. Tuples
whose first pair does not commute are dense, and near such a tuple the commutator product is open,
so it is not locally constant. -/
theorem dense_setOf_commutatorProduct_ne_one (hg : 1 ≤ g) :
    Dense {x : Fin g → SU2 × SU2 | commutatorProduct g x ≠ 1} := by
  have : Nontrivial SU2 := ⟨SU2.negOne, 1, SU2.negOne_ne_one⟩
  have hd : Dense {x : Fin g → SU2 × SU2 | ¬Commute (x ⟨0, hg⟩).1 (x ⟨0, hg⟩).2} :=
    (dense_setOf_not_commute SU2.center_ne_top).preimage (isOpenMap_eval (⟨0, hg⟩ : Fin g))
  refine dense_closure.1 (hd.mono fun x hx ↦ ?_)
  by_cases h1 : commutatorProduct g x = 1
  · have hne : (𝓝[≠] (1 : SU2)).NeBot := inferInstance
    have hfreq : ∃ᶠ y in map (commutatorProduct g) (𝓝 x), y ≠ 1 := by
      rw [map_nhds_commutatorProduct_of_not_commute ⟨_, hx⟩, h1]
      exact frequently_mem_iff_neBot.2 hne
    exact mem_closure_iff_frequently.2 (frequently_map.1 hfreq)
  · exact subset_closure h1

end SU2

/-! ### The coprime relation set -/

/-- **The commutator product is a submersion along the coprime relation set.** For a primitive
`r`-th root of unity `ζ`, the manifold derivative of the ordered commutator product
`SU(r)^{2g} → SU(r)` is surjective at every point of `relationSet r ζ g`: by Schur's lemma, the
trace-free centralizer of such a point vanishes. -/
theorem isRegularPoint_commutatorProduct_of_mem_relationSet (hζ : IsPrimitiveRoot ζ r)
    {x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ}
    (hx : x ∈ relationSet r ζ g) :
    IsRegularPoint 𝓢ᵍ 𝓢 (commutatorProduct g) x :=
  isRegularPoint_commutatorProduct (eq_zero_of_commute_relationSet_of_trace_eq_zero hζ hx)

/-- The central element `ζ • 1` of `SU(r)`, for an `r`-th root of unity `ζ`. -/
private def scalarOne (hζ : IsPrimitiveRoot ζ r) : specialUnitaryGroup (Fin r) ℂ :=
  specialUnitaryGroup.scalarCenter (n := Fin r) (c := ζ)
    (by rw [Fintype.card_fin]; exact hζ.pow_eq_one)

private theorem coe_scalarOne (hζ : IsPrimitiveRoot ζ r) :
    (scalarOne hζ : Matrix (Fin r) (Fin r) ℂ) = ζ • 1 := by
  rw [scalarOne, specialUnitaryGroup.coe_scalarCenter, scalar_apply, smul_one_eq_diagonal]

/-- The relation set is the fibre of the commutator product over `ζ • 1`. -/
private theorem mem_relationSet_iff_eq_scalarOne (hζ : IsPrimitiveRoot ζ r)
    {x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ} :
    x ∈ relationSet r ζ g ↔ commutatorProduct g x = scalarOne hζ := by
  rw [mem_relationSet, ← coe_scalarOne hζ, Subtype.ext_iff]

variable (g) in
/-- The identity of points, from the relation set to the fibre of the commutator product. -/
private def relationSetHomeomorphFiber (hζ : IsPrimitiveRoot ζ r) :
    relationSet r ζ g ≃ₜ {x // commutatorProduct g x = scalarOne hζ} :=
  (Homeomorph.refl _).subtype fun _ ↦ mem_relationSet_iff_eq_scalarOne hζ

private theorem coe_relationSetHomeomorphFiber (hζ : IsPrimitiveRoot ζ r) (x : relationSet r ζ g) :
    (relationSetHomeomorphFiber g hζ x : Fin g → specialUnitaryGroup (Fin r) ℂ ×
      specialUnitaryGroup (Fin r) ℂ) = x :=
  (rfl)

private theorem one_le_infty : (1 : ℕ∞ω) ≤ ∞ := by simp

variable (g) in
private theorem isRegularValue_commutatorProduct (hζ : IsPrimitiveRoot ζ r) :
    IsRegularValue 𝓢ᵍ 𝓢 (commutatorProduct g) (scalarOne hζ) :=
  isRegularValue_iff.2 fun _ hx ↦
    isRegularPoint_commutatorProduct_of_mem_relationSet hζ
      ((mem_relationSet_iff_eq_scalarOne hζ).2 hx)

variable (g) in
/-- The regular-fibre atlas of the commutator product over `ζ • 1`. -/
@[instance_reducible]
private def fiberChartedSpace (hζ : IsPrimitiveRoot ζ r) :
    ChartedSpace (Fin (finrank ℝ (Fin g → 𝔰𝔲ᵣ × 𝔰𝔲ᵣ) - finrank ℝ 𝔰𝔲ᵣ) → ℝ)
      {x // commutatorProduct g x = scalarOne hζ} :=
  regularFiberChartedSpace one_le_infty (contMDiff_commutatorProduct_specialUnitaryGroup g)
    (BoundarylessManifold.isInteriorPoint (I := 𝓢)) (isRegularValue_commutatorProduct g hζ)

variable (g) in
private theorem isManifold_fiber (hζ : IsPrimitiveRoot ζ r) :
    letI := fiberChartedSpace g hζ
    IsManifold 𝓘(ℝ, Fin (finrank ℝ (Fin g → 𝔰𝔲ᵣ × 𝔰𝔲ᵣ) - finrank ℝ 𝔰𝔲ᵣ) → ℝ) ∞
      {x // commutatorProduct g x = scalarOne hζ} :=
  isManifold_regularFiber one_le_infty (contMDiff_commutatorProduct_specialUnitaryGroup g)
    (BoundarylessManifold.isInteriorPoint (I := 𝓢)) (isRegularValue_commutatorProduct g hζ)

variable (g) in
/-- **The smooth atlas of the coprime twisted relation set.** For a primitive `r`-th root of unity
`ζ`, the relation set `relationSet r ζ g` is the fibre of the commutator product
`SU(r)^{2g} → SU(r)` over the regular value `ζ • 1`; this is its regular-fibre atlas
(`TauCeti.regularFiberChartedSpace`), modelled on `ℝ^d` with
`d = dim SU(r)^{2g} - dim SU(r) = (2g - 1)(r² - 1)`
(`TauCeti.GaugeModuli.finrank_sub_finrank_specialUnitary`). -/
@[instance_reducible]
def relationSetChartedSpace (hζ : IsPrimitiveRoot ζ r) :
    ChartedSpace (Fin (finrank ℝ (Fin g → 𝔰𝔲ᵣ × 𝔰𝔲ᵣ) - finrank ℝ 𝔰𝔲ᵣ) → ℝ)
      (relationSet r ζ g) :=
  letI := fiberChartedSpace g hζ
  (relationSetHomeomorphFiber g hζ).pullbackChartedSpace

variable (g) in
/-- **The coprime twisted relation set is a smooth manifold**, for the atlas
`TauCeti.GaugeModuli.relationSetChartedSpace`. -/
theorem isManifold_relationSet (hζ : IsPrimitiveRoot ζ r) :
    letI := relationSetChartedSpace g hζ
    IsManifold 𝓘(ℝ, Fin (finrank ℝ (Fin g → 𝔰𝔲ᵣ × 𝔰𝔲ᵣ) - finrank ℝ 𝔰𝔲ᵣ) → ℝ) ∞
      (relationSet r ζ g) :=
  letI := fiberChartedSpace g hζ
  haveI := isManifold_fiber g hζ
  (relationSetHomeomorphFiber g hζ).pullback_isManifold _ _

variable (g) in
/-- **The coprime twisted relation set is an embedded submanifold of `SU(r)^{2g}`**: for the atlas
`TauCeti.GaugeModuli.relationSetChartedSpace`, its inclusion is a smooth embedding. -/
theorem isSmoothEmbedding_coe_relationSet (hζ : IsPrimitiveRoot ζ r) :
    letI := relationSetChartedSpace g hζ
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (finrank ℝ (Fin g → 𝔰𝔲ᵣ × 𝔰𝔲ᵣ) - finrank ℝ 𝔰𝔲ᵣ) → ℝ)
      𝓢ᵍ ∞ (Subtype.val : relationSet r ζ g → _) := by
  let := relationSetChartedSpace g hζ
  let := fiberChartedSpace g hζ
  have := isManifold_fiber g hζ
  have := isManifold_relationSet g hζ
  -- The atlas is pulled back along the identity of points to the fibre, so the inclusion of the
  -- relation set is the inclusion of the fibre after a diffeomorphism, which is the identity of
  -- points.
  convert isSmoothEmbedding_comp_diffeomorph
    ((relationSetHomeomorphFiber g hζ).pullbackDiffeomorph _ ∞)
    (isSmoothEmbedding_coe_regularFiber one_le_infty
      (contMDiff_commutatorProduct_specialUnitaryGroup g)
      (BoundarylessManifold.isInteriorPoint (I := 𝓢))
      (isRegularValue_commutatorProduct g hζ)) using 1
  funext x
  rw [Function.comp_apply, Homeomorph.coe_pullbackDiffeomorph, coe_relationSetHomeomorphFiber]

/-- **The tangent spaces of the coprime twisted relation set.** For the atlas
`TauCeti.GaugeModuli.relationSetChartedSpace`, the tangent space of `relationSet r ζ g` at `z`,
embedded in the tangent space of `SU(r)^{2g}`, is the kernel of the derivative of the commutator
product at `z`: the first-order deformations of `z` preserving the relation. -/
theorem range_mfderiv_coe_relationSet (hζ : IsPrimitiveRoot ζ r) (z : relationSet r ζ g) :
    letI := relationSetChartedSpace g hζ
    (mfderiv 𝓘(ℝ, Fin (finrank ℝ (Fin g → 𝔰𝔲ᵣ × 𝔰𝔲ᵣ) - finrank ℝ 𝔰𝔲ᵣ) → ℝ) 𝓢ᵍ
      Subtype.val z).range = (mfderiv 𝓢ᵍ 𝓢 (commutatorProduct g) z.val).ker := by
  let := relationSetChartedSpace g hζ
  have h := isRegularPoint_commutatorProduct_of_mem_relationSet hζ z.property
  refine h.range_mfderiv_eq_ker_mfderiv
    (.of_forall fun q : relationSet r ζ g ↦ (mem_relationSet_iff_eq_scalarOne hζ).1 q.property)
    ((isSmoothEmbedding_coe_relationSet g hζ).isImmersion.mfderiv_injective (by simp) z) ?_
  rw [finrank_fin_fun]
  have := h.finrank_le
  omega

variable (r) in
/-- **The dimension of `SU(r)`.** The model space of the smooth structure of `SU(r)` has dimension
`r² - 1`. -/
theorem finrank_specialUnitaryModel : finrank ℝ 𝔰𝔲ᵣ = r ^ 2 - 1 := by
  have := specialUnitaryGroup.finrank_groupLieAlgebra (n := Fin r)
  rw [Fintype.card_fin, ← sq] at this
  -- The Lie algebra of `SU(r)` is the tangent space at `1`, which is by definition the model
  -- space `𝔰𝔲ᵣ` of its smooth structure.
  exact this

variable (r g) in
/-- **The dimension of the coprime twisted relation set.** The model of the atlas
`TauCeti.GaugeModuli.relationSetChartedSpace` has dimension
`dim SU(r)^{2g} - dim SU(r) = (2g - 1)(r² - 1)`. -/
theorem finrank_sub_finrank_specialUnitary :
    finrank ℝ (Fin g → 𝔰𝔲ᵣ × 𝔰𝔲ᵣ) - finrank ℝ 𝔰𝔲ᵣ = (2 * g - 1) * (r ^ 2 - 1) := by
  -- Only the natural-number arithmetic `g (k + k) - k = (2g - 1) k`, with `k = r² - 1`, remains.
  simp [Module.finrank_pi_fintype, Module.finrank_prod, finrank_specialUnitaryModel, Nat.sub_mul]
  ring_nf

end TauCeti.GaugeModuli
