/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.DistinctTriples
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Basic
import TauCeti.Topology.Constructions.Pi

/-!
# The moduli space `M(0, 4)` of four ordered distinct points on the Riemann sphere

The ordered quadruples of distinct points of the projective line `OnePoint 𝕜` form an open subset
`OnePoint.distinctQuadruples 𝕜` of `Fin 4 → OnePoint 𝕜`, on which `PSL(2, 𝕜)` acts by moving each
point. The cross ratio `OnePoint.crossRatio` is a complete invariant of this action, and it
identifies the orbits with the points other than `0`, `1`, `∞` (`OnePoint.crossRatioEquiv`, for
`PGL(2, K)` acting on `Fin 4 ↪ OnePoint K`). This file shows that, over a proper algebraically
closed normed field `𝕜` such as `ℂ`, this identification is topological.

A quadruple `x` is the image of `(0, 1, ∞, z)` under exactly one Möbius transformation `g`, namely
the one carrying `0`, `1`, `∞` to the first three points of `x`, and then `z` is the cross ratio of
`x`. So `x ↦ (g, z)` is a bijection from the quadruples onto `PSL(2, 𝕜) × (OnePoint 𝕜 ∖ {0, 1, ∞})`.
It is a homeomorphism (`OnePoint.distinctQuadruplesHomeomorph`): `g` depends continuously on the
first three points by `OnePoint.pslHomeomorphDistinctTriples`, the cross ratio is `g⁻¹ • x 3`, and
the inverse `(g, z) ↦ g • (0, 1, ∞, z)` is continuous since the Möbius action is jointly
continuous. In particular, the cross ratio depends continuously on four distinct points
(`OnePoint.continuousOn_crossRatio`).

The homeomorphism is equivariant for the left multiplication of `PSL(2, 𝕜)` on the first factor
(`OnePoint.distinctQuadruplesHomeomorph_smul`), so it trivializes the action over the cross ratio.
Passing to orbits, the cross ratio is a homeomorphism from the orbit space, with its quotient
topology, onto `OnePoint 𝕜 ∖ {0, 1, ∞}` (`OnePoint.crossRatioHomeomorph`). For the Riemann
sphere this identifies the moduli space `M(0, 4)` of four ordered distinct points with the
thrice-punctured sphere `OnePoint ℂ ∖ {0, 1, ∞}` as a topological space, with the normalization
`(0, 1, ∞, z) ↦ z`.

## Main definitions

* `OnePoint.distinctQuadruples`: the ordered quadruples of distinct points, as an open subset of
  `Fin 4 → OnePoint 𝕜`, with the action of `PSL(2, 𝕜)` moving each point.
* `OnePoint.zeroOneInftyQuadruple z`: the quadruple `(0, 1, ∞, z)`.
* `OnePoint.distinctQuadruplesEquivEmbedding`: the quadruples of distinct points as the embeddings
  `Fin 4 ↪ OnePoint 𝕜`.
* `OnePoint.firstTriple x`: the first three points of a quadruple, as a triple of distinct points.
* `OnePoint.distinctQuadruplesHomeomorph`: the homeomorphism from the quadruples onto
  `PSL(2, 𝕜) × (OnePoint 𝕜 ∖ {0, 1, ∞})` sending `x` to the Möbius transformation carrying
  `0`, `1`, `∞` to its first three points and to its cross ratio.
* `OnePoint.crossRatioHomeomorph`: the cross ratio, as a homeomorphism from the orbit space of
  `PSL(2, 𝕜)` on the quadruples onto `OnePoint 𝕜 ∖ {0, 1, ∞}`.

## Main results

* `OnePoint.distinctQuadruplesHomeomorph_smul`: the homeomorphism is `PSL(2, 𝕜)`-equivariant.
* `OnePoint.crossRatio_eq_fst_distinctQuadruplesHomeomorph_inv_smul`: the cross ratio of `x` is
  `g⁻¹ • x 3`, for `g` the Möbius transformation carrying `0`, `1`, `∞` to the first three points.
* `OnePoint.crossRatioHomeomorph_mk`: `OnePoint.crossRatioHomeomorph` agrees with the bijection
  `OnePoint.crossRatioEquiv` on the orbits of `PGL(2, 𝕜)` on embeddings.
* `OnePoint.continuous_crossRatio_distinctQuadruples`, `OnePoint.continuousOn_crossRatio`: the
  cross ratio is continuous on ordered quadruples of distinct points.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Appendix D.1 (the moduli space of four marked points on the
  sphere and its cross ratio coordinate).
-/

public section

open Function Topology TopologicalSpace
open scoped MatrixGroups

namespace OnePoint

open Matrix

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]

variable (𝕜) in
/-- The ordered quadruples of distinct points of the projective line `OnePoint 𝕜`, the injective
maps `Fin 4 → OnePoint 𝕜`, as an open subset of `Fin 4 → OnePoint 𝕜`. -/
def distinctQuadruples : Opens (Fin 4 → OnePoint 𝕜) :=
  ⟨{p | Injective p}, TauCeti.isOpen_setOf_injective⟩

/-- A quadruple lies in `OnePoint.distinctQuadruples 𝕜` exactly when its points are distinct. -/
@[simp]
theorem mem_distinctQuadruples {p : Fin 4 → OnePoint 𝕜} :
    p ∈ distinctQuadruples 𝕜 ↔ Injective p :=
  Iff.rfl

/-- The underlying set of `OnePoint.distinctQuadruples 𝕜` is the set of injective quadruples. -/
@[simp]
theorem coe_distinctQuadruples :
    (distinctQuadruples 𝕜 : Set (Fin 4 → OnePoint 𝕜)) = {p | Injective p} :=
  (rfl)

/-- The ordered quadruple `(0, 1, ∞, z)` of distinct points, for a point `z` other than `0`, `1`,
`∞`. -/
def zeroOneInftyQuadruple
    (z : ({((0 : 𝕜) : OnePoint 𝕜), ((1 : 𝕜) : OnePoint 𝕜), ∞}ᶜ : Set (OnePoint 𝕜))) :
    distinctQuadruples 𝕜 :=
  ⟨zeroOneInftyEmbedding z, mem_distinctQuadruples.2 (zeroOneInftyEmbedding z).injective⟩

/-- The points of the quadruple `(0, 1, ∞, z)`. -/
@[simp]
theorem coe_zeroOneInftyQuadruple
    (z : ({((0 : 𝕜) : OnePoint 𝕜), ((1 : 𝕜) : OnePoint 𝕜), ∞}ᶜ : Set (OnePoint 𝕜))) :
    (zeroOneInftyQuadruple z : Fin 4 → OnePoint 𝕜) =
      ![((0 : 𝕜) : OnePoint 𝕜), ((1 : 𝕜) : OnePoint 𝕜), ∞, z] :=
  funext (zeroOneInftyEmbedding_apply z)

/-- The quadruple `(0, 1, ∞, z)` depends continuously on `z`. -/
@[fun_prop]
theorem continuous_zeroOneInftyQuadruple :
    Continuous (zeroOneInftyQuadruple (𝕜 := 𝕜)) := by
  refine continuous_induced_rng.2 ?_
  simp only [comp_def, coe_zeroOneInftyQuadruple]
  fun_prop

/-- The first three points of an ordered quadruple of distinct points, as an ordered triple of
distinct points. -/
def firstTriple (x : distinctQuadruples 𝕜) : distinctTriples 𝕜 :=
  ⟨(x : Fin 4 → OnePoint 𝕜) ∘ Fin.castSucc,
    mem_distinctTriples.2 ((mem_distinctQuadruples.1 x.property).comp (Fin.castSucc_injective 3))⟩

/-- The points of `OnePoint.firstTriple x` are the first three points of `x`. -/
@[simp]
theorem coe_firstTriple (x : distinctQuadruples 𝕜) :
    (firstTriple x : Fin 3 → OnePoint 𝕜) = (x : Fin 4 → OnePoint 𝕜) ∘ Fin.castSucc :=
  (rfl)

/-- The first three points of an ordered quadruple of distinct points depend continuously on it. -/
@[fun_prop]
theorem continuous_firstTriple : Continuous (firstTriple (𝕜 := 𝕜)) := by
  have h : Continuous fun x : distinctQuadruples 𝕜 ↦ (x : Fin 4 → OnePoint 𝕜) ∘ Fin.castSucc :=
    continuous_pi fun _ ↦ (continuous_apply _).comp continuous_subtypeVal
  exact h.subtype_mk _

variable (𝕜) in
/-- The ordered quadruples of distinct points of `OnePoint 𝕜` are the embeddings
`Fin 4 ↪ OnePoint 𝕜`. -/
def distinctQuadruplesEquivEmbedding : distinctQuadruples 𝕜 ≃ (Fin 4 ↪ OnePoint 𝕜) :=
  Equiv.subtypeInjectiveEquivEmbedding (Fin 4) (OnePoint 𝕜)

/-- The embedding of an ordered quadruple of distinct points has the same points. -/
@[simp]
theorem coe_distinctQuadruplesEquivEmbedding_apply (x : distinctQuadruples 𝕜) :
    ⇑(distinctQuadruplesEquivEmbedding 𝕜 x) = (x : Fin 4 → OnePoint 𝕜) :=
  (rfl)

/-- The quadruple of distinct points given by an embedding has the same points. -/
@[simp]
theorem coe_distinctQuadruplesEquivEmbedding_symm_apply (f : Fin 4 ↪ OnePoint 𝕜) :
    ((distinctQuadruplesEquivEmbedding 𝕜).symm f : Fin 4 → OnePoint 𝕜) = f :=
  (rfl)

variable [DecidableEq 𝕜]

/-- `PSL(2, 𝕜)` acts on the ordered quadruples of distinct points by moving each point. -/
noncomputable instance : MulAction PSL(2, 𝕜) (distinctQuadruples 𝕜) where
  smul g x :=
    ⟨g • (x : Fin 4 → OnePoint 𝕜),
      mem_distinctQuadruples.2 ((MulAction.injective g).comp (mem_distinctQuadruples.1 x.property))⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)

/-- The action of `PSL(2, 𝕜)` on ordered quadruples of distinct points moves each point. -/
@[simp]
theorem coe_smul_distinctQuadruples (g : PSL(2, 𝕜)) (x : distinctQuadruples 𝕜) :
    ((g • x : distinctQuadruples 𝕜) : Fin 4 → OnePoint 𝕜) = g • (x : Fin 4 → OnePoint 𝕜) :=
  (rfl)

/-- The action of `PSL(2, 𝕜)` on ordered quadruples of distinct points is jointly continuous. -/
instance : ContinuousSMul PSL(2, 𝕜) (distinctQuadruples 𝕜) :=
  IsEmbedding.subtypeVal.isInducing.continuousSMul continuous_id
    fun {g x} ↦ coe_smul_distinctQuadruples g x

variable [IsAlgClosed 𝕜]

/-- The Möbius transformation carrying `0`, `1`, `∞` to the first three points of `x`. -/
private noncomputable def normalization (x : distinctQuadruples 𝕜) : PSL(2, 𝕜) :=
  (pslHomeomorphDistinctTriples (zeroOneInftyDistinctTriple 𝕜)).symm (firstTriple x)

private theorem continuous_normalization : Continuous (normalization (𝕜 := 𝕜)) :=
  (pslHomeomorphDistinctTriples (zeroOneInftyDistinctTriple 𝕜)).symm.continuous.comp
    continuous_firstTriple

/-- The Möbius transformation `g` carries `0`, `1`, `∞` to the first three points of `x` exactly
when it is `normalization x`. -/
private theorem normalization_eq_iff (x : distinctQuadruples 𝕜) (g : PSL(2, 𝕜)) :
    normalization x = g ↔ g • ((0 : 𝕜) : OnePoint 𝕜) = (x : Fin 4 → OnePoint 𝕜) 0 ∧
      g • ((1 : 𝕜) : OnePoint 𝕜) = (x : Fin 4 → OnePoint 𝕜) 1 ∧
      g • (∞ : OnePoint 𝕜) = (x : Fin 4 → OnePoint 𝕜) 2 := by
  rw [normalization, pslHomeomorphDistinctTriples_symm_eq_iff]
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
  · simpa using h 0
  · simpa using h 1
  · simpa using h 2
  · fin_cases i <;> simpa

/-- The cross ratio of `x` is the image of its last point under the inverse of the Möbius
transformation carrying `0`, `1`, `∞` to its first three points. -/
private theorem crossRatio_eq_normalization_inv_smul (x : distinctQuadruples 𝕜) :
    crossRatio ((x : Fin 4 → OnePoint 𝕜) 0) ((x : Fin 4 → OnePoint 𝕜) 1)
      ((x : Fin 4 → OnePoint 𝕜) 2) ((x : Fin 4 → OnePoint 𝕜) 3) =
      (normalization x)⁻¹ • (x : Fin 4 → OnePoint 𝕜) 3 := by
  obtain ⟨h0, h1, h2⟩ := (normalization_eq_iff x _).1 rfl
  exact crossRatio_eq_psl_smul _ (inv_smul_eq_iff.2 h0.symm) (inv_smul_eq_iff.2 h1.symm)
    (inv_smul_eq_iff.2 h2.symm)

/-- **The cross ratio is continuous on ordered quadruples of distinct points**, over a proper
algebraically closed normed field such as `ℂ`. -/
theorem continuous_crossRatio_distinctQuadruples :
    Continuous fun x : distinctQuadruples 𝕜 ↦
      crossRatio ((x : Fin 4 → OnePoint 𝕜) 0) ((x : Fin 4 → OnePoint 𝕜) 1)
        ((x : Fin 4 → OnePoint 𝕜) 2) ((x : Fin 4 → OnePoint 𝕜) 3) := by
  simp_rw [crossRatio_eq_normalization_inv_smul]
  exact continuous_normalization.inv.smul ((continuous_apply 3).comp continuous_subtypeVal)

/-- **The cross ratio is continuous on ordered quadruples of distinct points**, as a function of
four points of the projective line over a proper algebraically closed normed field such as `ℂ`. -/
theorem continuousOn_crossRatio :
    ContinuousOn (fun p : Fin 4 → OnePoint 𝕜 ↦ crossRatio (p 0) (p 1) (p 2) (p 3))
      {p | Injective p} := by
  rw [← coe_distinctQuadruples, continuousOn_iff_continuous_domRestrict]
  exact continuous_crossRatio_distinctQuadruples

/-- **The ordered quadruples of distinct points of the projective line are homeomorphic to
`PSL(2, 𝕜) × (OnePoint 𝕜 ∖ {0, 1, ∞})`**, over a proper algebraically closed normed field such as
`ℂ`. The homeomorphism sends a quadruple `x` to the unique Möbius transformation carrying `0`, `1`,
`∞` to its first three points, and to its cross ratio; the inverse sends `(g, z)` to
`g • (0, 1, ∞, z)`. -/
noncomputable def distinctQuadruplesHomeomorph :
    distinctQuadruples 𝕜 ≃ₜ
      PSL(2, 𝕜) × ({((0 : 𝕜) : OnePoint 𝕜), ((1 : 𝕜) : OnePoint 𝕜), ∞}ᶜ : Set (OnePoint 𝕜)) where
  toFun x := (normalization x, ⟨_, crossRatio_mem_compl (distinctQuadruplesEquivEmbedding 𝕜 x)⟩)
  invFun p := p.1 • zeroOneInftyQuadruple p.2
  left_inv x := by
    obtain ⟨h0, h1, h2⟩ := (normalization_eq_iff x _).1 rfl
    refine Subtype.ext (funext fun i ↦ ?_)
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simp [crossRatio_eq_normalization_inv_smul]
  right_inv := by
    rintro ⟨g, z⟩
    have hg : normalization (g • zeroOneInftyQuadruple z) = g :=
      (normalization_eq_iff _ g).2 (by simp)
    refine Prod.ext hg (Subtype.ext ?_)
    simp
  continuous_toFun :=
    continuous_normalization.prodMk
      (continuous_crossRatio_distinctQuadruples.subtype_mk fun x ↦
        crossRatio_mem_compl (distinctQuadruplesEquivEmbedding 𝕜 x))
  continuous_invFun := continuous_fst.smul (continuous_zeroOneInftyQuadruple.comp continuous_snd)

/-- The first component of `OnePoint.distinctQuadruplesHomeomorph x` is the unique Möbius
transformation carrying `0`, `1`, `∞` to the first three points of `x`. -/
theorem fst_distinctQuadruplesHomeomorph_eq_iff (x : distinctQuadruples 𝕜) (g : PSL(2, 𝕜)) :
    (distinctQuadruplesHomeomorph x).1 = g ↔
      g • ((0 : 𝕜) : OnePoint 𝕜) = (x : Fin 4 → OnePoint 𝕜) 0 ∧
        g • ((1 : 𝕜) : OnePoint 𝕜) = (x : Fin 4 → OnePoint 𝕜) 1 ∧
        g • (∞ : OnePoint 𝕜) = (x : Fin 4 → OnePoint 𝕜) 2 :=
  normalization_eq_iff x g

/-- The first component of `OnePoint.distinctQuadruplesHomeomorph x` is the image of the first
three points of `x` under the inverse of `OnePoint.pslHomeomorphDistinctTriples` based at
`(0, 1, ∞)`. -/
theorem fst_distinctQuadruplesHomeomorph (x : distinctQuadruples 𝕜) :
    (distinctQuadruplesHomeomorph x).1 =
      (pslHomeomorphDistinctTriples (zeroOneInftyDistinctTriple 𝕜)).symm (firstTriple x) :=
  (rfl)

/-- The first component of `OnePoint.distinctQuadruplesHomeomorph x` carries `0` to the first
point of `x`. -/
@[simp]
theorem fst_distinctQuadruplesHomeomorph_smul_zero (x : distinctQuadruples 𝕜) :
    (distinctQuadruplesHomeomorph x).1 • ((0 : 𝕜) : OnePoint 𝕜) = (x : Fin 4 → OnePoint 𝕜) 0 :=
  ((fst_distinctQuadruplesHomeomorph_eq_iff x _).1 rfl).1

/-- The first component of `OnePoint.distinctQuadruplesHomeomorph x` carries `1` to the second
point of `x`. -/
@[simp]
theorem fst_distinctQuadruplesHomeomorph_smul_one (x : distinctQuadruples 𝕜) :
    (distinctQuadruplesHomeomorph x).1 • ((1 : 𝕜) : OnePoint 𝕜) = (x : Fin 4 → OnePoint 𝕜) 1 :=
  ((fst_distinctQuadruplesHomeomorph_eq_iff x _).1 rfl).2.1

/-- The first component of `OnePoint.distinctQuadruplesHomeomorph x` carries `∞` to the third
point of `x`. -/
@[simp]
theorem fst_distinctQuadruplesHomeomorph_smul_infty (x : distinctQuadruples 𝕜) :
    (distinctQuadruplesHomeomorph x).1 • (∞ : OnePoint 𝕜) = (x : Fin 4 → OnePoint 𝕜) 2 :=
  ((fst_distinctQuadruplesHomeomorph_eq_iff x _).1 rfl).2.2

/-- **The cross ratio of a quadruple is the image of its last point under the inverse of the
Möbius transformation carrying `0`, `1`, `∞` to its first three points**, the first component of
`OnePoint.distinctQuadruplesHomeomorph`. -/
theorem crossRatio_eq_fst_distinctQuadruplesHomeomorph_inv_smul (x : distinctQuadruples 𝕜) :
    crossRatio ((x : Fin 4 → OnePoint 𝕜) 0) ((x : Fin 4 → OnePoint 𝕜) 1)
      ((x : Fin 4 → OnePoint 𝕜) 2) ((x : Fin 4 → OnePoint 𝕜) 3) =
      (distinctQuadruplesHomeomorph x).1⁻¹ • (x : Fin 4 → OnePoint 𝕜) 3 :=
  crossRatio_eq_normalization_inv_smul x

/-- The second component of `OnePoint.distinctQuadruplesHomeomorph x` is the cross ratio of `x`. -/
@[simp]
theorem coe_snd_distinctQuadruplesHomeomorph (x : distinctQuadruples 𝕜) :
    ((distinctQuadruplesHomeomorph x).2 : OnePoint 𝕜) =
      crossRatio ((x : Fin 4 → OnePoint 𝕜) 0) ((x : Fin 4 → OnePoint 𝕜) 1)
        ((x : Fin 4 → OnePoint 𝕜) 2) ((x : Fin 4 → OnePoint 𝕜) 3) :=
  (rfl)

/-- The inverse of `OnePoint.distinctQuadruplesHomeomorph` sends `(g, z)` to `g • (0, 1, ∞, z)`. -/
@[simp]
theorem distinctQuadruplesHomeomorph_symm_apply (g : PSL(2, 𝕜))
    (z : ({((0 : 𝕜) : OnePoint 𝕜), ((1 : 𝕜) : OnePoint 𝕜), ∞}ᶜ : Set (OnePoint 𝕜))) :
    distinctQuadruplesHomeomorph.symm (g, z) = g • zeroOneInftyQuadruple z :=
  (rfl)

/-- **Equivariance.** `OnePoint.distinctQuadruplesHomeomorph` intertwines the action of
`PSL(2, 𝕜)` on quadruples with its left multiplication on the first factor: moving a quadruple by
`g` composes its normalizing transformation with `g` and keeps its cross ratio. -/
@[simp]
theorem distinctQuadruplesHomeomorph_smul (g : PSL(2, 𝕜)) (x : distinctQuadruples 𝕜) :
    distinctQuadruplesHomeomorph (g • x) =
      (g * (distinctQuadruplesHomeomorph x).1, (distinctQuadruplesHomeomorph x).2) := by
  rw [← Homeomorph.eq_symm_apply, distinctQuadruplesHomeomorph_symm_apply, mul_smul,
    ← distinctQuadruplesHomeomorph_symm_apply, Prod.mk.eta, Homeomorph.symm_apply_apply]

/-- **The moduli space `M(0, 4)` of four ordered distinct points on the projective line, as a
topological space.** Over a proper algebraically closed normed field such as `ℂ`, the cross ratio
is a homeomorphism from the orbit space of `PSL(2, 𝕜)` on ordered quadruples of distinct points,
with its quotient topology, onto `OnePoint 𝕜 ∖ {0, 1, ∞}`; the inverse sends `z` to the orbit of
`(0, 1, ∞, z)`. For `𝕜 = ℂ` this is `M(0, 4) = OnePoint ℂ ∖ {0, 1, ∞}`. -/
noncomputable def crossRatioHomeomorph :
    MulAction.orbitRel.Quotient PSL(2, 𝕜) (distinctQuadruples 𝕜) ≃ₜ
      ({((0 : 𝕜) : OnePoint 𝕜), ((1 : 𝕜) : OnePoint 𝕜), ∞}ᶜ : Set (OnePoint 𝕜)) where
  toFun := Quotient.lift (fun x ↦ (distinctQuadruplesHomeomorph x).2) fun x y hxy ↦ by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hxy)
    rw [distinctQuadruplesHomeomorph_smul]
  invFun z := Quotient.mk'' (zeroOneInftyQuadruple z)
  left_inv q := by
    induction q using Quotient.inductionOn' with | h x =>
    refine (Quotient.sound' (MulAction.orbitRel_apply.2
      (MulAction.mem_orbit_iff.2 ⟨(distinctQuadruplesHomeomorph x).1, ?_⟩))).symm
    rw [← distinctQuadruplesHomeomorph_symm_apply, Quotient.mk''_eq_mk, Quotient.lift_mk,
      Prod.mk.eta]
    exact distinctQuadruplesHomeomorph.symm_apply_apply x
  right_inv z := by
    simpa using congrArg Prod.snd (distinctQuadruplesHomeomorph.apply_symm_apply (1, z))
  continuous_toFun :=
    (continuous_snd.comp distinctQuadruplesHomeomorph.continuous).quotient_lift _
  continuous_invFun := continuous_quotient_mk'.comp continuous_zeroOneInftyQuadruple

/-- The orbit of an ordered quadruple of distinct points corresponds to its cross ratio. -/
@[simp]
theorem coe_crossRatioHomeomorph_mk (x : distinctQuadruples 𝕜) :
    (crossRatioHomeomorph
        (Quotient.mk'' x : MulAction.orbitRel.Quotient PSL(2, 𝕜) (distinctQuadruples 𝕜)) :
        OnePoint 𝕜) =
      crossRatio ((x : Fin 4 → OnePoint 𝕜) 0) ((x : Fin 4 → OnePoint 𝕜) 1)
        ((x : Fin 4 → OnePoint 𝕜) 2) ((x : Fin 4 → OnePoint 𝕜) 3) :=
  (rfl)

/-- `OnePoint.crossRatioHomeomorph` agrees with the bijection `OnePoint.crossRatioEquiv`: the
orbit of a quadruple `x` under `PSL(2, 𝕜)` and the orbit of the corresponding embedding under
`PGL(2, 𝕜)` correspond to the same point. -/
theorem crossRatioHomeomorph_mk (x : distinctQuadruples 𝕜) :
    crossRatioHomeomorph
        (Quotient.mk'' x : MulAction.orbitRel.Quotient PSL(2, 𝕜) (distinctQuadruples 𝕜)) =
      crossRatioEquiv (Quotient.mk'' (distinctQuadruplesEquivEmbedding 𝕜 x) :
        MulAction.orbitRel.Quotient PGL(2, 𝕜) (Fin 4 ↪ OnePoint 𝕜)) :=
  Subtype.ext (by simp)

/-- A point other than `0`, `1`, `∞` corresponds to the orbit of the quadruple `(0, 1, ∞, z)`. -/
@[simp]
theorem crossRatioHomeomorph_symm_apply
    (z : ({((0 : 𝕜) : OnePoint 𝕜), ((1 : 𝕜) : OnePoint 𝕜), ∞}ᶜ : Set (OnePoint 𝕜))) :
    crossRatioHomeomorph.symm z =
      (Quotient.mk'' (zeroOneInftyQuadruple z) :
        MulAction.orbitRel.Quotient PSL(2, 𝕜) (distinctQuadruples 𝕜)) :=
  (rfl)

end OnePoint
