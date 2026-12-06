/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.ContinuousSMul
public import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity
public import TauCeti.Topology.Constructions.Pi
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Topology.Algebra.Group.SigmaCompact
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# `PSL(2, ℂ)` is the space of ordered triples of distinct points of the Riemann sphere

Over an algebraically closed field `𝕜`, exactly one element of `PSL(2, 𝕜)` carries `0`, `1`, `∞`
to three given pairwise distinct points of the projective line `OnePoint 𝕜`
(`OnePoint.existsUnique_psl_smul_zero_one_infty_eq`), and exactly one carries a given ordered
triple of distinct points to another (`OnePoint.existsUnique_psl_smul_eq_of_injective`). So for
every ordered triple `b` of distinct points, the orbit map `g ↦ (g • b 0, g • b 1, g • b 2)` is a
bijection from `PSL(2, 𝕜)` onto the ordered triples of distinct points, the injective maps
`Fin 3 → OnePoint 𝕜`. This file shows that when `𝕜` is moreover a proper normed field, such as
`ℂ`, this bijection is a homeomorphism, for the quotient topology of
`PSL(2, 𝕜) = SL(2, 𝕜) ⧸ {±1}` and the subspace topology of the triples in `Fin 3 → OnePoint 𝕜`
(`OnePoint.pslHomeomorphDistinctTriples`).

For the Riemann sphere this identifies the automorphism group `PSL(2, ℂ)` with the space of ordered
triples of distinct points, the identification through which automorphisms of a genus-zero domain
are normalized by fixing three marked points; in particular the transformation carrying `0`, `1`,
`∞` to a given triple depends continuously on the triple.

The orbit map is continuous because the Möbius action is jointly continuous
(`OnePoint.instContinuousSMulPSL`). Its inverse is continuous by the open mapping theorem for
group actions (`isOpenMap_smul_of_sigmaCompact`): `PSL(2, 𝕜)` is σ-compact, as a quotient of the
closed subgroup `SL(2, 𝕜)` of the σ-compact space of matrices, and the triples form an open subset
of the compact Hausdorff space `Fin 3 → OnePoint 𝕜`, hence a locally compact Hausdorff, and so
Baire, space on which the group acts transitively.

## Main definitions

* `OnePoint.distinctTriples`: the ordered triples of distinct points, as an open subset of
  `Fin 3 → OnePoint 𝕜`.
* `OnePoint.zeroOneInftyDistinctTriples`: the ordered triple `(0, 1, ∞)`, as a point of
  `OnePoint.distinctTriples 𝕜`.
* `OnePoint.pslHomeomorphDistinctTriples`: for an ordered triple `b` of distinct points, the
  homeomorphism `g ↦ (g • b 0, g • b 1, g • b 2)` from `PSL(2, 𝕜)` onto the ordered triples of
  distinct points.

## Main results

* `OnePoint.pslHomeomorphDistinctTriples_apply_coe`: the homeomorphism moves each point of `b`.
* `OnePoint.pslHomeomorphDistinctTriples_symm_smul` and
  `OnePoint.pslHomeomorphDistinctTriples_symm_eq_iff`: its inverse sends a triple `p` to the unique
  element of `PSL(2, 𝕜)` carrying `b` to `p`.
* `OnePoint.pslHomeomorphDistinctTriples_symm_eq_mul_inv`: changing the base triple multiplies
  the inverse on the right by a fixed element.
* `OnePoint.continuous_of_psl_smul_eq`: a family of elements of `PSL(2, 𝕜)` carrying a fixed
  triple of distinct points to a continuously moving triple is continuous.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §2 (the Möbius transformations of the Riemann sphere).
* Alan Beardon, *The Geometry of Discrete Groups*, Graduate Texts in Mathematics 91, Springer,
  1983, Theorem 3.2.2 (sharp triple transitivity).
-/

public section

open Function Topology TopologicalSpace
open scoped MatrixGroups

namespace OnePoint

open Matrix

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]

variable (𝕜) in
/-- The ordered triples of distinct points of the projective line `OnePoint 𝕜`, the injective maps
`Fin 3 → OnePoint 𝕜`, as an open subset of `Fin 3 → OnePoint 𝕜`: the case `n = 3` of
`TauCeti.injectiveTupleOpens`. -/
def distinctTriples : Opens (Fin 3 → OnePoint 𝕜) :=
  TauCeti.injectiveTupleOpens (OnePoint 𝕜) 3

/-- A triple lies in `OnePoint.distinctTriples 𝕜` exactly when its points are distinct. -/
@[simp]
theorem mem_distinctTriples {p : Fin 3 → OnePoint 𝕜} : p ∈ distinctTriples 𝕜 ↔ Injective p :=
  TauCeti.mem_injectiveTupleOpens

/-- The underlying set of `OnePoint.distinctTriples 𝕜` is the set of injective triples. -/
@[simp]
theorem coe_distinctTriples :
    (distinctTriples 𝕜 : Set (Fin 3 → OnePoint 𝕜)) = {p | Injective p} :=
  TauCeti.coe_injectiveTupleOpens 3

variable (𝕜) in
/-- The ordered triple `(0, 1, ∞)` of distinct points of the projective line, as a point of
`OnePoint.distinctTriples 𝕜`. -/
def zeroOneInftyDistinctTriples : distinctTriples 𝕜 :=
  ⟨zeroOneInftyTriple 𝕜, mem_distinctTriples.2 (zeroOneInftyTriple 𝕜).property⟩

/-- The points of the ordered triple `(0, 1, ∞)` in `OnePoint.distinctTriples 𝕜`. -/
@[simp]
theorem coe_zeroOneInftyDistinctTriples :
    (zeroOneInftyDistinctTriples 𝕜 : Fin 3 → OnePoint 𝕜) =
      ![((0 : 𝕜) : OnePoint 𝕜), ((1 : 𝕜) : OnePoint 𝕜), ∞] :=
  coe_zeroOneInftyTriple

variable [DecidableEq 𝕜]

/-- `PSL(2, 𝕜)` acts on the ordered triples of distinct points by moving each point. This is the
action whose orbit map is `OnePoint.pslHomeomorphDistinctTriples`. -/
@[instance_reducible]
private noncomputable def distinctTriplesMulAction :
    MulAction PSL(2, 𝕜) (distinctTriples 𝕜) where
  smul g p :=
    ⟨g • (p : Fin 3 → OnePoint 𝕜), mem_distinctTriples.2 <|
      (MulAction.injective g).comp (mem_distinctTriples.1 p.property)⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)

attribute [local instance] distinctTriplesMulAction

private theorem coe_smul_distinctTriple (g : PSL(2, 𝕜)) (p : distinctTriples 𝕜) :
    ((g • p : distinctTriples 𝕜) : Fin 3 → OnePoint 𝕜) = g • (p : Fin 3 → OnePoint 𝕜) :=
  (rfl)

variable [IsAlgClosed 𝕜]

/-- The orbit map of an ordered triple of distinct points is bijective. -/
private theorem bijective_smul_distinctTriple (b : distinctTriples 𝕜) :
    Bijective fun g : PSL(2, 𝕜) ↦ g • b := by
  refine ⟨fun g h hgh ↦ ?_, fun p ↦ ?_⟩
  · -- Both `g` and `h` carry `b` to the same triple.
    have hgh' := congrArg Subtype.val hgh
    simp only [coe_smul_distinctTriple] at hgh'
    exact (existsUnique_psl_smul_eq_of_injective (mem_distinctTriples.1 b.property)
      (mem_distinctTriples.1 (g • b).property)).unique rfl hgh'.symm
  · obtain ⟨g, hg, -⟩ := existsUnique_psl_smul_eq_of_injective (mem_distinctTriples.1 b.property)
      (mem_distinctTriples.1 p.property)
    exact ⟨g, Subtype.ext hg⟩

/-- **`PSL(2, 𝕜)` is homeomorphic to the space of ordered triples of distinct points of the
projective line**, over a proper algebraically closed normed field such as `ℂ`. For an ordered
triple `b` of distinct points, the homeomorphism sends `g` to `(g • b 0, g • b 1, g • b 2)`; the
inverse sends a triple `p` to the unique element of `PSL(2, 𝕜)` carrying `b` to `p`, which
therefore depends continuously on `p`. For `b = (0, 1, ∞)` this identifies the automorphism group
of the Riemann sphere with its ordered triples of distinct points. -/
noncomputable def pslHomeomorphDistinctTriples (b : distinctTriples 𝕜) :
    PSL(2, 𝕜) ≃ₜ distinctTriples 𝕜 :=
  haveI : ContinuousSMul PSL(2, 𝕜) (distinctTriples 𝕜) :=
    IsEmbedding.subtypeVal.isInducing.continuousSMul continuous_id
      fun {g p} ↦ coe_smul_distinctTriple g p
  haveI : MulAction.IsPretransitive PSL(2, 𝕜) (distinctTriples 𝕜) :=
    ⟨fun p q ↦ ⟨_, ((bijective_smul_distinctTriple p).2 q).choose_spec⟩⟩
  -- The triples form an open subset of a compact Hausdorff space, so a Baire space.
  haveI : LocallyCompactSpace (distinctTriples 𝕜) :=
    (distinctTriples 𝕜).isOpen.locallyCompactSpace
  (Equiv.ofBijective _ (bijective_smul_distinctTriple b)).toHomeomorphOfContinuousOpen
    (continuous_id.smul continuous_const) (isOpenMap_smul_of_sigmaCompact b)

/-- The homeomorphism `OnePoint.pslHomeomorphDistinctTriples b` moves each point of `b`. -/
@[simp]
theorem pslHomeomorphDistinctTriples_apply_coe (b : distinctTriples 𝕜) (g : PSL(2, 𝕜))
    (i : Fin 3) :
    (pslHomeomorphDistinctTriples b g : Fin 3 → OnePoint 𝕜) i = g • (b : Fin 3 → OnePoint 𝕜) i :=
  (rfl)

/-- The inverse of `OnePoint.pslHomeomorphDistinctTriples b` sends a triple `p` to an element of
`PSL(2, 𝕜)` carrying each point of `b` to the corresponding point of `p`. -/
@[simp]
theorem pslHomeomorphDistinctTriples_symm_smul (b p : distinctTriples 𝕜) (i : Fin 3) :
    (pslHomeomorphDistinctTriples b).symm p • (b : Fin 3 → OnePoint 𝕜) i =
      (p : Fin 3 → OnePoint 𝕜) i := by
  rw [← pslHomeomorphDistinctTriples_apply_coe, Homeomorph.apply_symm_apply]

/-- The inverse of `OnePoint.pslHomeomorphDistinctTriples b` sends a triple `p` to the unique
element of `PSL(2, 𝕜)` carrying `b` to `p`. -/
theorem pslHomeomorphDistinctTriples_symm_eq_iff (b p : distinctTriples 𝕜) (g : PSL(2, 𝕜)) :
    (pslHomeomorphDistinctTriples b).symm p = g ↔
      ∀ i, g • (b : Fin 3 → OnePoint 𝕜) i = (p : Fin 3 → OnePoint 𝕜) i := by
  rw [Homeomorph.symm_apply_eq, Subtype.ext_iff, funext_iff]
  simp only [pslHomeomorphDistinctTriples_apply_coe, eq_comm]

/-- **Change of the base triple.** The element carrying `b` to `p` is the element carrying another
base triple `b'` to `p`, composed with the inverse of the one carrying `b'` to `b`. -/
theorem pslHomeomorphDistinctTriples_symm_eq_mul_inv (b b' p : distinctTriples 𝕜) :
    (pslHomeomorphDistinctTriples b).symm p =
      (pslHomeomorphDistinctTriples b').symm p * ((pslHomeomorphDistinctTriples b').symm b)⁻¹ := by
  rw [pslHomeomorphDistinctTriples_symm_eq_iff]
  intro i
  rw [mul_smul, inv_smul_eq_iff.mpr (pslHomeomorphDistinctTriples_symm_smul b' b i).symm,
    pslHomeomorphDistinctTriples_symm_smul]

/-- **Continuity of the Möbius transformation through three moving points.** A family of elements
of `PSL(2, 𝕜)` carrying a fixed triple `b` of distinct points of the projective line to a
continuously moving triple `p` is continuous. -/
theorem continuous_of_psl_smul_eq {X : Type*} [TopologicalSpace X] {s : X → PSL(2, 𝕜)}
    (b : distinctTriples 𝕜) {p : X → Fin 3 → OnePoint 𝕜} (hp : Continuous p)
    (hs : ∀ x i, s x • (b : Fin 3 → OnePoint 𝕜) i = p x i) : Continuous s := by
  -- The moving triple stays distinct, as the image of `b` by a bijection.
  have hinj (x : X) : Injective (p x) := by
    have : p x = s x • (b : Fin 3 → OnePoint 𝕜) := funext fun i ↦ (hs x i).symm
    rw [this]
    exact (MulAction.injective (s x)).comp (mem_distinctTriples.1 b.property)
  have hmem (x : X) : p x ∈ distinctTriples 𝕜 := mem_distinctTriples.2 (hinj x)
  have hs' : s = fun x ↦ (pslHomeomorphDistinctTriples b).symm ⟨p x, hmem x⟩ :=
    funext fun x ↦ ((pslHomeomorphDistinctTriples_symm_eq_iff _ _ _).2 (hs x)).symm
  rw [hs']
  exact (pslHomeomorphDistinctTriples b).symm.continuous.comp (hp.subtype_mk hmem)

end OnePoint
