/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.DistinctTriples
public import TauCeti.Topology.Algebra.GroupAction.Transitive
public import TauCeti.Topology.Compactification.OnePoint.Stabilizer
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Point stabilizers and orbit maps of the Möbius action

Over an algebraically closed proper normed field `𝕜`, such as `ℂ`, the subgroup of `PSL(2, 𝕜)`
fixing `∞` is the affine group of the line, the maps `z ↦ a * z + b` with `a ≠ 0`
(`OnePoint.pslStabilizerInftyEquiv`), and the subgroup fixing `0` and `∞` is the group `𝕜ˣ` of
dilations `z ↦ a * z` (`OnePoint.pslFixingZeroInftyEquiv`). This file shows that these algebraic
identifications are also topological, for the subspace topologies of the stabilizers in
`PSL(2, 𝕜)`, with its quotient topology from `SL(2, 𝕜)`, and the topology of `𝕜ˣ` as a unit group,
and that the orbit maps `g ↦ g • x` are locally trivial with these stabilizers as fibres.

* The stabilizer of `∞` is homeomorphic to `𝕜 × 𝕜ˣ` by the coefficients `(b, a)` of
  `z ↦ a * z + b` (`OnePoint.pslStabilizerInftyHomeomorph`). The group law becomes that of the
  semidirect product `𝕜 ⋊ 𝕜ˣ`, `(b, a) * (b', a') = (b + a * b', a * a')`
  (`OnePoint.pslStabilizerInftyHomeomorph_mul`).
* The subgroup fixing `0` and `∞` is isomorphic to `𝕜ˣ` as a topological group
  (`OnePoint.pslFixingZeroInftyContinuousMulEquiv`).
* For distinct points `x` and `y`, the orbit map `g ↦ g • x` is trivial over the complement of `y`:
  the elements with `g • x ≠ y` are homeomorphic to the product of that complement with the
  stabilizer of `x`, equivariantly for the right action of the stabilizer
  (`OnePoint.pslOrbitTrivialization`). The section used is `p ↦ h τ_c h⁻¹`, where `h` carries `0`
  and `∞` to `x` and `y` and `τ_c` is the translation by the finite point `c = h⁻¹ • p`.

The coefficients depend continuously on the transformation, because `a * z + b` is its value at `z`
and the Möbius action is jointly continuous (`OnePoint.instContinuousSMulPSL`), while the inclusion
of `𝕜` in `OnePoint 𝕜` is an open embedding. Conversely the transformation depends continuously on
its coefficients, because it is the transformation carrying `(0, 1, ∞)` to `(b, a + b, ∞)`, and the
transformation carrying `(0, 1, ∞)` to a triple of distinct points depends continuously on the
triple (`OnePoint.continuous_of_psl_smul_eq`, a consequence of
`OnePoint.pslHomeomorphDistinctTriples`). No square root of the determinant is chosen.

Since `PSL(2, 𝕜)` also acts transitively on `OnePoint 𝕜` (`OnePoint.instIsPretransitivePSL`), the
orbit map `g ↦ g • x` moreover identifies the quotient of `PSL(2, 𝕜)` by the stabilizer of `x`
with `OnePoint 𝕜` (`TauCeti.quotientStabilizerHomeomorphOfSigmaCompact`). For the Riemann sphere
the stabilizers are the reparametrization groups `ℂ ⋊ ℂˣ` and `ℂˣ` of a genus-zero domain with one
and two marked points.

## Main declarations

* `OnePoint.pslStabilizerInftyHomeomorph`: the stabilizer of `∞` in `PSL(2, 𝕜)` is homeomorphic to
  `𝕜 × 𝕜ˣ`.
* `OnePoint.pslFixingZeroInftyContinuousMulEquiv`: the subgroup of `PSL(2, 𝕜)` fixing `0` and `∞`
  is isomorphic to `𝕜ˣ` as a topological group.
* `OnePoint.pslOrbitTrivialization`: the trivialization of the orbit map of `x` over the complement
  of `y`.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §2 (the Möbius transformations of the Riemann sphere).
* Alan Beardon, *The Geometry of Discrete Groups*, Graduate Texts in Mathematics 91, Springer,
  1983, §§3.2 and 4.3 (stabilizers of points of the Riemann sphere).
-/

public section

open Function Topology MulAction
open scoped MatrixGroups

namespace OnePoint

open Matrix

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The point of `X` underlying a finite point of `OnePoint X`. -/
private noncomputable def finitePart {X : Type*} {p : OnePoint X} (hp : p ≠ ∞) : X :=
  (ne_infty_iff_exists.1 hp).choose

private theorem coe_finitePart {X : Type*} {p : OnePoint X} (hp : p ≠ ∞) :
    ((finitePart hp : X) : OnePoint X) = p :=
  (ne_infty_iff_exists.1 hp).choose_spec

/-- A family of points of the projective line that are never `∞` is continuous with values in `𝕜`
exactly when it is continuous with values in `OnePoint 𝕜`. -/
private theorem continuous_of_continuous_coe {X : Type*} [TopologicalSpace X] {f : X → 𝕜}
    (hf : Continuous fun x ↦ (f x : OnePoint 𝕜)) : Continuous f :=
  isOpenEmbedding_coe.isEmbedding.continuous_iff.2 hf

/-- The affine map `z ↦ a * z + b` of the line. -/
private noncomputable def affineOfCoeffs (p : 𝕜 × 𝕜ˣ) : 𝕜 ≃ᵃ[𝕜] 𝕜 :=
  AffineEquiv.constVAdd 𝕜 𝕜 p.1 * AffineEquiv.homothetyUnitsMulHom 0 p.2

private theorem affineOfCoeffs_apply (p : 𝕜 × 𝕜ˣ) (z : 𝕜) :
    affineOfCoeffs p z = p.2 * z + p.1 := by
  rw [affineOfCoeffs, AffineEquiv.coe_mul, Function.comp_apply,
    AffineEquiv.homothetyUnitsMulHom_apply_ring]
  simp [add_comm]

/-- The coefficients `(b, a)` of an affine map `z ↦ a * z + b` of the line. -/
private noncomputable def coeffsOfAffine (φ : 𝕜 ≃ᵃ[𝕜] 𝕜) : 𝕜 × 𝕜ˣ :=
  (φ 0, φ.isUnit_linear_one.unit)

/-- An affine map of the line is determined by its coefficients. -/
private noncomputable def affineEquivCoeffs : (𝕜 ≃ᵃ[𝕜] 𝕜) ≃ 𝕜 × 𝕜ˣ where
  toFun := coeffsOfAffine
  invFun := affineOfCoeffs
  left_inv φ := by
    ext z
    rw [affineOfCoeffs_apply, AffineEquiv.apply_eq_linear_one_mul_add φ z]
    rfl
  right_inv p := by
    have h1 := AffineEquiv.apply_eq_linear_one_mul_add (affineOfCoeffs p) 1
    rw [affineOfCoeffs_apply, affineOfCoeffs_apply, mul_zero, zero_add, mul_one, mul_one,
      add_left_inj] at h1
    refine Prod.ext ?_ (Units.ext ?_)
    · simp [coeffsOfAffine, affineOfCoeffs_apply]
    · simp [coeffsOfAffine, ← h1]

variable [IsAlgClosed 𝕜]

/-- Every unit of an algebraically closed field is a square. -/
private theorem exists_sq_eq_units (r : 𝕜ˣ) : ∃ k : 𝕜ˣ, k ^ 2 = r := by
  obtain ⟨k, hk⟩ := IsAlgClosed.isSquare (r : 𝕜)
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
  exact ⟨Units.mk0 k hk0, Units.ext (by simp [hk, sq])⟩

variable [DecidableEq 𝕜]

/-! ### The stabilizer of `∞` -/

variable (𝕜) in
/-- The coefficients `(b, a)` of an element `z ↦ a * z + b` of the stabilizer of `∞`, as an
equivalence. -/
private noncomputable def stabilizerInftyCoeffs :
    stabilizer PSL(2, 𝕜) (∞ : OnePoint 𝕜) ≃ 𝕜 × 𝕜ˣ :=
  (pslStabilizerInftyEquiv exists_sq_eq_units).toEquiv.trans affineEquivCoeffs

private theorem stabilizerInftyCoeffs_symm_smul_coe (p : 𝕜 × 𝕜ˣ) (z : 𝕜) :
    ((stabilizerInftyCoeffs 𝕜).symm p : PSL(2, 𝕜)) • (z : OnePoint 𝕜) =
      ((p.2 * z + p.1 : 𝕜) : OnePoint 𝕜) := by
  simp [stabilizerInftyCoeffs, affineEquivCoeffs, affineOfCoeffs_apply]

private theorem stabilizerInftyCoeffs_smul_coe (g : stabilizer PSL(2, 𝕜) (∞ : OnePoint 𝕜))
    (z : 𝕜) :
    (g : PSL(2, 𝕜)) • (z : OnePoint 𝕜) =
      (((stabilizerInftyCoeffs 𝕜 g).2 * z + (stabilizerInftyCoeffs 𝕜 g).1 : 𝕜) :
        OnePoint 𝕜) := by
  rw [← stabilizerInftyCoeffs_symm_smul_coe, Equiv.symm_apply_apply]

variable [ProperSpace 𝕜]

/-- The triple `(0, 1, ∞)` as a point of `OnePoint.distinctTriples 𝕜`. -/
private def zeroOneInfty : distinctTriples 𝕜 :=
  ⟨_, mem_distinctTriples.2 (zeroOneInftyTriple 𝕜).property⟩

omit [IsAlgClosed 𝕜] in
/-- The action of an element of a subgroup of `PSL(2, 𝕜)` on a fixed point is continuous in the
element. -/
private theorem continuous_coe_smul {S : Subgroup PSL(2, 𝕜)} (x : OnePoint 𝕜) :
    Continuous fun g : S ↦ (g : PSL(2, 𝕜)) • x :=
  continuous_subtypeVal.smul continuous_const

/-- The coefficients of an element of the stabilizer of `∞` depend continuously on it. -/
private theorem continuous_stabilizerInftyCoeffs : Continuous (stabilizerInftyCoeffs 𝕜) := by
  -- The value `a * z + b` at `z` of the transformation depends continuously on it.
  have hval (z : 𝕜) : Continuous fun g ↦
      ((stabilizerInftyCoeffs 𝕜 g).2 * z + (stabilizerInftyCoeffs 𝕜 g).1 : 𝕜) :=
    continuous_of_continuous_coe <| (continuous_coe_smul _).congr
      fun g ↦ stabilizerInftyCoeffs_smul_coe g z
  -- The coefficients are the value at `0` and the difference of the values at `1` and `0`.
  have h1 : Continuous fun g ↦ (stabilizerInftyCoeffs 𝕜 g).1 :=
    (hval 0).congr fun g ↦ by rw [mul_zero, zero_add]
  have h2 : Continuous fun g ↦ (stabilizerInftyCoeffs 𝕜 g).2 :=
    Units.isEmbedding_val₀.continuous_iff.2 <| ((hval 1).sub (hval 0)).congr fun g ↦ by simp
  exact h1.prodMk h2

/-- The element of the stabilizer of `∞` with given coefficients depends continuously on them. -/
private theorem continuous_stabilizerInftyCoeffs_symm :
    Continuous (stabilizerInftyCoeffs 𝕜).symm := by
  -- It is the transformation carrying `(0, 1, ∞)` to `(b, a + b, ∞)`.
  refine Continuous.subtype_mk (continuous_of_psl_smul_eq zeroOneInfty
    (s := fun p ↦ ((stabilizerInftyCoeffs 𝕜).symm p : PSL(2, 𝕜)))
    (p := fun p : 𝕜 × 𝕜ˣ ↦ ![(p.1 : OnePoint 𝕜), ((p.2 + p.1 : 𝕜) : OnePoint 𝕜), ∞])
    ?_ fun p i ↦ ?_) _
  · refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_coe.comp continuous_fst
    · exact continuous_coe.comp ((Units.continuous_val.comp continuous_snd).add continuous_fst)
    · exact continuous_const
  · have hinf := mem_stabilizer_iff.1 ((stabilizerInftyCoeffs 𝕜).symm p).property
    fin_cases i <;> simp [zeroOneInfty, stabilizerInftyCoeffs_symm_smul_coe, hinf]

variable (𝕜) in
/-- **The stabilizer of `∞` in `PSL(2, 𝕜)` is homeomorphic to `𝕜 × 𝕜ˣ`**, over an algebraically
closed proper normed field such as `ℂ`. An element fixing `∞` acts on the affine part of the
projective line as `z ↦ a * z + b` for a unique pair `(b, a)` with `a ≠ 0`
(`OnePoint.pslStabilizerInftyHomeomorph_smul_coe`), and the homeomorphism sends it to `(b, a)`.
The group law becomes that of the semidirect product `𝕜 ⋊ 𝕜ˣ`
(`OnePoint.pslStabilizerInftyHomeomorph_mul`). -/
noncomputable def pslStabilizerInftyHomeomorph :
    stabilizer PSL(2, 𝕜) (∞ : OnePoint 𝕜) ≃ₜ 𝕜 × 𝕜ˣ where
  toEquiv := stabilizerInftyCoeffs 𝕜
  continuous_toFun := continuous_stabilizerInftyCoeffs
  continuous_invFun := continuous_stabilizerInftyCoeffs_symm

/-- The homeomorphism `OnePoint.pslStabilizerInftyHomeomorph` is the coefficient equivalence. -/
private theorem toEquiv_pslStabilizerInftyHomeomorph :
    (pslStabilizerInftyHomeomorph 𝕜).toEquiv = stabilizerInftyCoeffs 𝕜 :=
  (rfl)

/-- The element of the stabilizer of `∞` with coefficients `(b, a)` acts on the affine part of the
projective line as `z ↦ a * z + b`. -/
@[simp]
theorem pslStabilizerInftyHomeomorph_symm_smul_coe (p : 𝕜 × 𝕜ˣ) (z : 𝕜) :
    ((pslStabilizerInftyHomeomorph 𝕜).symm p : PSL(2, 𝕜)) • (z : OnePoint 𝕜) =
      ((p.2 * z + p.1 : 𝕜) : OnePoint 𝕜) := by
  rw [← Homeomorph.coe_symm_toEquiv, toEquiv_pslStabilizerInftyHomeomorph,
    stabilizerInftyCoeffs_symm_smul_coe]

/-- An element of the stabilizer of `∞` with coefficients `(b, a)` acts on the affine part of the
projective line as `z ↦ a * z + b`. -/
theorem pslStabilizerInftyHomeomorph_smul_coe (g : stabilizer PSL(2, 𝕜) (∞ : OnePoint 𝕜))
    (z : 𝕜) :
    (g : PSL(2, 𝕜)) • (z : OnePoint 𝕜) =
      (((pslStabilizerInftyHomeomorph 𝕜 g).2 * z + (pslStabilizerInftyHomeomorph 𝕜 g).1 : 𝕜) :
        OnePoint 𝕜) := by
  rw [← pslStabilizerInftyHomeomorph_symm_smul_coe, Homeomorph.symm_apply_apply]

/-- **Characterization of the coefficients.** The coefficients of an element `g` of the stabilizer
of `∞` are `(b, a)` exactly when `g` acts on the affine part of the projective line as
`z ↦ a * z + b`. -/
theorem pslStabilizerInftyHomeomorph_eq_iff (g : stabilizer PSL(2, 𝕜) (∞ : OnePoint 𝕜))
    (p : 𝕜 × 𝕜ˣ) :
    pslStabilizerInftyHomeomorph 𝕜 g = p ↔
      ∀ z : 𝕜, (g : PSL(2, 𝕜)) • (z : OnePoint 𝕜) = ((p.2 * z + p.1 : 𝕜) : OnePoint 𝕜) := by
  refine ⟨fun h z ↦ by rw [pslStabilizerInftyHomeomorph_smul_coe, h], fun h ↦ ?_⟩
  have h' (z : 𝕜) := (pslStabilizerInftyHomeomorph_smul_coe g z).symm.trans (h z)
  simp only [coe_eq_coe] at h'
  have h0 := h' 0
  simp only [mul_zero, zero_add] at h0
  refine Prod.ext h0 (Units.ext ?_)
  simpa [h0] using h' 1

/-- The coefficient `b` of an element of the stabilizer of `∞` is the image of `0`. -/
theorem coe_fst_pslStabilizerInftyHomeomorph (g : stabilizer PSL(2, 𝕜) (∞ : OnePoint 𝕜)) :
    ((pslStabilizerInftyHomeomorph 𝕜 g).1 : OnePoint 𝕜) =
      (g : PSL(2, 𝕜)) • ((0 : 𝕜) : OnePoint 𝕜) := by
  simp [pslStabilizerInftyHomeomorph_smul_coe g 0]

/-- **The stabilizer of `∞` is the semidirect product `𝕜 ⋊ 𝕜ˣ`.** The coefficients of a composite
of `z ↦ a * z + b` and `z ↦ a' * z + b'` are `(b + a * b', a * a')`. -/
theorem pslStabilizerInftyHomeomorph_mul (g h : stabilizer PSL(2, 𝕜) (∞ : OnePoint 𝕜)) :
    pslStabilizerInftyHomeomorph 𝕜 (g * h) =
      ((pslStabilizerInftyHomeomorph 𝕜 g).1 +
          (pslStabilizerInftyHomeomorph 𝕜 g).2 * (pslStabilizerInftyHomeomorph 𝕜 h).1,
        (pslStabilizerInftyHomeomorph 𝕜 g).2 * (pslStabilizerInftyHomeomorph 𝕜 h).2) := by
  rw [pslStabilizerInftyHomeomorph_eq_iff]
  intro z
  rw [Subgroup.coe_mul, mul_smul, pslStabilizerInftyHomeomorph_smul_coe h,
    pslStabilizerInftyHomeomorph_smul_coe g, Units.val_mul]
  congr 1
  ring

/-- The identity has coefficients `(0, 1)`. -/
@[simp]
theorem pslStabilizerInftyHomeomorph_one :
    pslStabilizerInftyHomeomorph 𝕜 1 = (0, 1) := by
  rw [pslStabilizerInftyHomeomorph_eq_iff]
  simp

/-! ### The subgroup fixing `0` and `∞` -/

/-- The dilation factor of an element fixing `0` and `∞` depends continuously on it. -/
private theorem continuous_pslFixingZeroInftyEquiv :
    Continuous (pslFixingZeroInftyEquiv (K := 𝕜) exists_sq_eq_units) :=
  -- The dilation factor is the image of `1`.
  Units.isEmbedding_val₀.continuous_iff.2 <| continuous_of_continuous_coe <|
    (continuous_coe_smul _).congr fun g ↦ by
      rw [Function.comp_apply, ← coe_pslFixingZeroInftyEquiv_mul, mul_one]

/-- The dilation with a given factor depends continuously on it. -/
private theorem continuous_pslFixingZeroInftyEquiv_symm :
    Continuous (pslFixingZeroInftyEquiv (K := 𝕜) exists_sq_eq_units).symm := by
  -- It is the transformation carrying `(0, 1, ∞)` to `(0, a, ∞)`.
  refine Continuous.subtype_mk (continuous_of_psl_smul_eq zeroOneInfty
    (s := fun a ↦ ((pslFixingZeroInftyEquiv exists_sq_eq_units).symm a : PSL(2, 𝕜)))
    (p := fun a : 𝕜ˣ ↦ ![((0 : 𝕜) : OnePoint 𝕜), ((a : 𝕜) : OnePoint 𝕜), ∞])
    ?_ fun a i ↦ ?_) _
  · refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_coe.comp Units.continuous_val
    · exact continuous_const
  · have hfix := ((pslFixingZeroInftyEquiv (K := 𝕜) exists_sq_eq_units).symm a).property
    rw [mem_fixingSubgroup_iff] at hfix
    fin_cases i <;> simp [zeroOneInfty, hfix]

variable (𝕜) in
/-- **The subgroup of `PSL(2, 𝕜)` fixing `0` and `∞` is isomorphic to `𝕜ˣ` as a topological
group**, over an algebraically closed proper normed field such as `ℂ`. An element fixing `0` and
`∞` acts as the dilation `z ↦ a * z` for a unique unit `a`, which is its image `a = g • 1`
(`OnePoint.coe_pslFixingZeroInftyContinuousMulEquiv`). The underlying group isomorphism is
`OnePoint.pslFixingZeroInftyEquiv`. -/
noncomputable def pslFixingZeroInftyContinuousMulEquiv :
    fixingSubgroup PSL(2, 𝕜) {((0 : 𝕜) : OnePoint 𝕜), ∞} ≃ₜ* 𝕜ˣ where
  toMulEquiv := pslFixingZeroInftyEquiv exists_sq_eq_units
  continuous_toFun := continuous_pslFixingZeroInftyEquiv
  continuous_invFun := continuous_pslFixingZeroInftyEquiv_symm

/-- An element of `PSL(2, 𝕜)` fixing `0` and `∞` acts as the dilation by its image under
`OnePoint.pslFixingZeroInftyContinuousMulEquiv`. -/
@[simp]
theorem coe_pslFixingZeroInftyContinuousMulEquiv_mul
    (g : fixingSubgroup PSL(2, 𝕜) {((0 : 𝕜) : OnePoint 𝕜), ∞}) (z : 𝕜) :
    (((pslFixingZeroInftyContinuousMulEquiv 𝕜 g : 𝕜) * z : 𝕜) : OnePoint 𝕜) =
      (g : PSL(2, 𝕜)) • (z : OnePoint 𝕜) :=
  coe_pslFixingZeroInftyEquiv_mul _ g z

/-- The dilation factor of an element of `PSL(2, 𝕜)` fixing `0` and `∞` is the image of `1`. -/
theorem coe_pslFixingZeroInftyContinuousMulEquiv
    (g : fixingSubgroup PSL(2, 𝕜) {((0 : 𝕜) : OnePoint 𝕜), ∞}) :
    ((pslFixingZeroInftyContinuousMulEquiv 𝕜 g : 𝕜) : OnePoint 𝕜) =
      (g : PSL(2, 𝕜)) • ((1 : 𝕜) : OnePoint 𝕜) := by
  rw [← coe_pslFixingZeroInftyContinuousMulEquiv_mul, mul_one]

/-- The element of `PSL(2, 𝕜)` fixing `0` and `∞` attached to a unit `a` acts as the dilation
`z ↦ a * z`. -/
@[simp]
theorem pslFixingZeroInftyContinuousMulEquiv_symm_smul_coe (a : 𝕜ˣ) (z : 𝕜) :
    ((pslFixingZeroInftyContinuousMulEquiv 𝕜).symm a : PSL(2, 𝕜)) • (z : OnePoint 𝕜) =
      ((a * z : 𝕜) : OnePoint 𝕜) :=
  pslFixingZeroInftyEquiv_symm_smul_coe _ a z

/-- The underlying group isomorphism of `OnePoint.pslFixingZeroInftyContinuousMulEquiv` is
`OnePoint.pslFixingZeroInftyEquiv`. -/
theorem toMulEquiv_pslFixingZeroInftyContinuousMulEquiv (hK : ∀ r : 𝕜ˣ, ∃ k : 𝕜ˣ, k ^ 2 = r) :
    (pslFixingZeroInftyContinuousMulEquiv 𝕜).toMulEquiv = pslFixingZeroInftyEquiv hK :=
  (rfl)


/-! ### The orbit maps -/

/-- **The orbit map of a point is an open quotient map**: `g ↦ g • x` is a continuous open
surjection from `PSL(2, 𝕜)` onto the projective line, by the open mapping theorem for the
σ-compact group `PSL(2, 𝕜)` acting transitively on the compact Hausdorff space `OnePoint 𝕜`. It
identifies the quotient by the stabilizer of `x` with `OnePoint 𝕜`
(`TauCeti.quotientStabilizerHomeomorphOfSigmaCompact`). -/
theorem isOpenQuotientMap_psl_smul (x : OnePoint 𝕜) :
    IsOpenQuotientMap fun g : PSL(2, 𝕜) ↦ g • x :=
  TauCeti.isOpenQuotientMap_smul_of_sigmaCompact PSL(2, 𝕜) x

omit [ProperSpace 𝕜] in
/-- Some element of `PSL(2, 𝕜)` carries `0` to `x` and `∞` to `y`, for distinct `x` and `y`. -/
private theorem exists_psl_smul_zero_infty_eq {x y : OnePoint 𝕜} (hxy : x ≠ y) :
    ∃ h : PSL(2, 𝕜), h • ((0 : 𝕜) : OnePoint 𝕜) = x ∧ h • (∞ : OnePoint 𝕜) = y :=
  MulAction.is_two_pretransitive_iff.mp
    (MulAction.isMultiplyPretransitive_of_le' (n := 3) (by norm_num) (by simp))
    (coe_ne_infty (0 : 𝕜)) hxy

/-- The translation `z ↦ z + c`, as an element of `PSL(2, 𝕜)`. -/
private noncomputable def translation (c : 𝕜) : PSL(2, 𝕜) :=
  (pslStabilizerInftyHomeomorph 𝕜).symm (c, 1)

private theorem continuous_translation : Continuous (translation (𝕜 := 𝕜)) :=
  continuous_subtypeVal.comp
    ((pslStabilizerInftyHomeomorph 𝕜).symm.continuous.comp (continuous_id.prodMk continuous_const))

variable {x y : OnePoint 𝕜}

/-- The element of `PSL(2, 𝕜)` normalizing `x` and `y` to `0` and `∞`, chosen once. -/
private noncomputable def normalizer (hxy : x ≠ y) : PSL(2, 𝕜) :=
  (exists_psl_smul_zero_infty_eq hxy).choose

omit [ProperSpace 𝕜] in
private theorem normalizer_smul_zero (hxy : x ≠ y) :
    normalizer hxy • ((0 : 𝕜) : OnePoint 𝕜) = x :=
  (exists_psl_smul_zero_infty_eq hxy).choose_spec.1

omit [ProperSpace 𝕜] in
private theorem normalizer_smul_infty (hxy : x ≠ y) : normalizer hxy • (∞ : OnePoint 𝕜) = y :=
  (exists_psl_smul_zero_infty_eq hxy).choose_spec.2

omit [ProperSpace 𝕜] in
private theorem normalizer_inv_smul_ne_infty (hxy : x ≠ y) {p : OnePoint 𝕜} (hp : p ≠ y) :
    (normalizer hxy)⁻¹ • p ≠ ∞ := by
  rwa [Ne, inv_smul_eq_iff, normalizer_smul_infty]

/-- A continuous section over the complement of `y` of the orbit map `g ↦ g • x`: the conjugate by
the normalizer of the translation by the finite point `normalizer⁻¹ • p`. -/
private noncomputable def orbitSection (hxy : x ≠ y) (p : {p : OnePoint 𝕜 // p ≠ y}) :
    PSL(2, 𝕜) :=
  normalizer hxy * translation (finitePart (normalizer_inv_smul_ne_infty hxy p.property)) *
    (normalizer hxy)⁻¹

private theorem orbitSection_smul (hxy : x ≠ y) (p : {p : OnePoint 𝕜 // p ≠ y}) :
    orbitSection hxy p • x = p := by
  rw [orbitSection, mul_smul, mul_smul, inv_smul_eq_iff.2 (normalizer_smul_zero hxy).symm,
    translation,
    pslStabilizerInftyHomeomorph_symm_smul_coe, Units.val_one, one_mul, zero_add, coe_finitePart,
    ← mul_smul, mul_inv_cancel, one_smul]

private theorem continuous_orbitSection (hxy : x ≠ y) : Continuous (orbitSection hxy) := by
  have hfin : Continuous fun p : {p : OnePoint 𝕜 // p ≠ y} ↦
      finitePart (normalizer_inv_smul_ne_infty hxy p.property) :=
    continuous_of_continuous_coe <|
      ((continuous_const_smul (normalizer hxy)⁻¹).comp continuous_subtypeVal).congr
        fun p ↦ (coe_finitePart _).symm
  exact (continuous_const.mul (continuous_translation.comp hfin)).mul continuous_const

variable (hxy : x ≠ y)

/-- The element `s(g • x)⁻¹ * g` of the stabilizer of `x`, for the section `s` over the
complement of `y`. -/
private theorem orbitSection_inv_mul_mem_stabilizer (g : {g : PSL(2, 𝕜) // g • x ≠ y}) :
    (orbitSection hxy ⟨(g : PSL(2, 𝕜)) • x, g.property⟩)⁻¹ * g ∈ stabilizer PSL(2, 𝕜) x := by
  rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, orbitSection_smul]

private theorem orbitSection_mul_smul_ne (q : {p : OnePoint 𝕜 // p ≠ y} ×
    stabilizer PSL(2, 𝕜) x) :
    (orbitSection hxy q.1 * q.2) • x ≠ y := by
  rw [mul_smul, mem_stabilizer_iff.1 q.2.property, orbitSection_smul]
  exact q.1.property

/-- **The orbit map of the Möbius action is trivial over the complement of a point.** For distinct
points `x` and `y` of the projective line, the elements `g` of `PSL(2, 𝕜)` with `g • x ≠ y` form,
through the orbit map `g ↦ g • x`, a trivial bundle over the complement of `y` with fibre the
stabilizer of `x`. The homeomorphism sends `g` to `(g • x, s(g • x)⁻¹ * g)` for a continuous
section `s` of the orbit map over the complement of `y`, and is equivariant for the right action
of the stabilizer (`OnePoint.pslOrbitTrivialization_symm_mul`). Every point of the projective
line lies in the complement of some other point, so these trivializations cover the orbit map. -/
noncomputable def pslOrbitTrivialization :
    {g : PSL(2, 𝕜) // g • x ≠ y} ≃ₜ {p : OnePoint 𝕜 // p ≠ y} × stabilizer PSL(2, 𝕜) x where
  toFun g := (⟨(g : PSL(2, 𝕜)) • x, g.property⟩, ⟨_, orbitSection_inv_mul_mem_stabilizer hxy g⟩)
  invFun q := ⟨orbitSection hxy q.1 * q.2, orbitSection_mul_smul_ne hxy q⟩
  left_inv g := Subtype.ext (mul_inv_cancel_left _ _)
  right_inv q := by
    have h1 : (⟨(orbitSection hxy q.1 * q.2) • x, orbitSection_mul_smul_ne hxy q⟩ :
        {p : OnePoint 𝕜 // p ≠ y}) = q.1 := by
      refine Subtype.ext ?_
      rw [Subtype.coe_mk, mul_smul, mem_stabilizer_iff.1 q.2.property, orbitSection_smul]
    refine Prod.ext h1 (Subtype.ext ?_)
    simp only [h1, inv_mul_cancel_left]
  continuous_toFun := by
    have hpt : Continuous fun g : {g : PSL(2, 𝕜) // g • x ≠ y} ↦
        (⟨(g : PSL(2, 𝕜)) • x, g.property⟩ : {p : OnePoint 𝕜 // p ≠ y}) :=
      (continuous_subtypeVal.smul continuous_const).subtype_mk _
    exact hpt.prodMk ((((continuous_orbitSection hxy).comp hpt).inv.mul
      continuous_subtypeVal).subtype_mk (orbitSection_inv_mul_mem_stabilizer hxy))
  continuous_invFun :=
    (((continuous_orbitSection hxy).comp continuous_fst).mul
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk (orbitSection_mul_smul_ne hxy)

/-- The inverse of `OnePoint.pslOrbitTrivialization` multiplies the section by the fibre
coordinate. -/
private theorem coe_pslOrbitTrivialization_symm_apply
    (q : {p : OnePoint 𝕜 // p ≠ y} × stabilizer PSL(2, 𝕜) x) :
    ((pslOrbitTrivialization hxy).symm q : PSL(2, 𝕜)) = orbitSection hxy q.1 * q.2 :=
  (rfl)

/-- The first component of `OnePoint.pslOrbitTrivialization` is the orbit map. -/
@[simp]
theorem coe_pslOrbitTrivialization_fst (g : {g : PSL(2, 𝕜) // g • x ≠ y}) :
    ((pslOrbitTrivialization hxy g).1 : OnePoint 𝕜) = (g : PSL(2, 𝕜)) • x :=
  (rfl)

/-- The inverse of `OnePoint.pslOrbitTrivialization` lies over the given point: it carries `x` to
the first component. -/
@[simp]
theorem pslOrbitTrivialization_symm_smul (q : {p : OnePoint 𝕜 // p ≠ y} ×
    stabilizer PSL(2, 𝕜) x) :
    ((pslOrbitTrivialization hxy).symm q : PSL(2, 𝕜)) • x = q.1 := by
  rw [← coe_pslOrbitTrivialization_fst hxy, Homeomorph.apply_symm_apply]

/-- **Equivariance of `OnePoint.pslOrbitTrivialization`** for the right action of the stabilizer
of `x`: multiplying the fibre coordinate on the right by `k` multiplies the element by `k`. -/
theorem pslOrbitTrivialization_symm_mul (p : {p : OnePoint 𝕜 // p ≠ y})
    (k k' : stabilizer PSL(2, 𝕜) x) :
    ((pslOrbitTrivialization hxy).symm (p, k * k') : PSL(2, 𝕜)) =
      ((pslOrbitTrivialization hxy).symm (p, k) : PSL(2, 𝕜)) * k' := by
  simp only [coe_pslOrbitTrivialization_symm_apply, Subgroup.coe_mul, mul_assoc]

end OnePoint
