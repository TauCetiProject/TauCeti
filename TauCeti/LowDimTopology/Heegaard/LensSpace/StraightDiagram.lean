/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.LensSpace.Diagram
public import TauCeti.LowDimTopology.Heegaard.StraightDiagram
public import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The lens space region system is the straight genus-one diagram

Fix `p ≥ 1`, a unit `q` of `ℤ/p` and an integer `m` lifting it. On the torus `T² = ℝ² / ℤ²` the
straight circles `α` of direction `(1, 0)` and `β` of direction `(m, p)`, with a basepoint, form
the genus-one Heegaard diagram of the lens space `L(p, q)` of
`TauCeti.LowDimTopology.Heegaard.StraightDiagram`. The incidence data
`TauCeti.HeegaardRegionSystem.lensSpace p q r` of
`TauCeti.LowDimTopology.Heegaard.LensSpace.Diagram` records the same diagram combinatorially.
This file compares the two: it extracts the region system's generators and its group
`CurveHomology` of `1`-cycles of `α ∪ β` from the torus.

**Generators.** In genus one the tori `T_α` and `T_β` are the curves themselves, so the
generators of the diagram are the intersection points of `α` and `β`. These are the points
`x_j = [(j / p, 0)]`, `j ∈ ℤ/p` (`TauCeti.lensSpaceTorusPointEquiv`), and the generator of the
region system at the point `j` corresponds to `x_j`
(`TauCeti.HeegaardRegionSystem.lensSpaceStraightGeneratorEquiv`). The successor maps of the
region system are those of the oriented curves: moving `x_j` by `1 / p` along `α` reaches
`x_{alphaNext j} = x_{j + 1}`, and moving it by `1 / p` along `β` reaches
`x_{betaNext j} = x_{j + q}`
(`TauCeti.HeegaardRegionSystem.lensSpaceTorusPoint_add_straightCircleHom_alphaNext`,
`TauCeti.HeegaardRegionSystem.lensSpaceTorusPoint_add_straightCircleHom_betaNext`), with no
intersection point in between
(`TauCeti.lensSpaceTorusPoint_add_straightCircleHom_one_zero_notMem`,
`TauCeti.lensSpaceTorusPoint_add_straightCircleHom_notMem`).

**Cycles of `α ∪ β`.** The `α`-arc of the region system starting at `x_j` lifts to the
displacement `(1 / p, 0)` in `ℝ²`, and the `β`-arc starting at `x_j` to `(m / p, 1)`. A `1`-cycle
`c` with `α`-coefficients of total `A` and `β`-coefficients of total `B` is a closed loop in `T²`,
so its total displacement `((A + m B) / p, B)` is an integer vector, its class in
`H₁(T²) = ℤ²` (`TauCeti.HeegaardRegionSystem.lensSpaceArcClass`). The boundary of every domain has
class zero, and the whole curves `α` and `β` have classes `(1, 0)` and `(m, p)`. So the class
descends to an isomorphism from `CurveHomology` onto `H₁(T²) / ⟨[α], [β]⟩ = ℤ² / ⟨(1, 0), (m, p)⟩`
(`TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologyStraightEquiv`). By the Mayer–Vietoris
sequence this quotient is the first homology of the represented lens space; that identification
is not formalized here. Read in `ℤ/p` through
`TauCeti.lensQuotientEquiv`, it is `-q⁻¹` times the identification
`TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologyEquiv` of the region system.

**The classes `ε`.** Under these identifications the class `ε(x, y)` of the region system, built
from paths in the arcs of `α ∪ β`, is the class `ε(x, y)` of the torus diagram, built from the
lattice displacement of a loop along `α` and back along `β`
(`TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologyStraightEquiv_epsilon`).

The regions of the region system, the components of the complement of `α ∪ β`, are not compared
with the parallelograms of the torus here.

## Main definitions

* `TauCeti.HeegaardRegionSystem.lensSpaceStraightGeneratorEquiv`: the generators of the region
  system are the intersection points of the straight circles.
* `TauCeti.HeegaardRegionSystem.lensSpaceArcClass`: the class in `H₁(T²) = ℤ²` of a cycle of
  `α ∪ β`.
* `TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologyStraightEquiv`: `CurveHomology` is
  `ℤ² / ⟨(1, 0), (m, p)⟩`.

## Main results

* `TauCeti.HeegaardRegionSystem.lensSpaceArcClass_domainBoundary`: boundaries of domains have
  class zero in `H₁(T²)`.
* `TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologyStraightEquiv_epsilon`: the two classes
  `ε(x, y)` agree.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1 (pointed Heegaard diagrams and
  the tori `T_α`, `T_β`), §2.4 (Definition 2.11 of `ε(x, y)`) and §3.1 (the genus-one diagrams of
  lens spaces).
-/

public section

noncomputable section

namespace TauCeti

namespace HeegaardRegionSystem

variable {p : ℕ} [NeZero p] {q : (ZMod p)ˣ} {r : ZMod p} {m : ℤ}

/-! ### Generators and arcs -/

omit [NeZero p] in
/-- An integer `m` lifting a unit `q` of `ℤ/p` is coprime to `p`: the straight circle `β` of
direction `(m, p)` is then a simple closed curve. -/
theorem isCoprime_of_intCast_eq_unit (hm : (m : ZMod p) = q) : IsCoprime m p :=
  ((ZMod.isUnit_intCast_iff_isCoprime m p).1 (hm ▸ q.isUnit)).symm

/-- **The generators of the lens space diagram are the intersection points.** For an integer `m`
lifting the unit `q` of `ℤ/p`, the generator of `lensSpace p q r` at the point `j` corresponds to
the intersection point `x_j = [(j / p, 0)]` of the straight circles of directions `(1, 0)` and
`(m, p)` (`coe_lensSpaceStraightGeneratorEquiv_apply`). -/
def lensSpaceStraightGeneratorEquiv (hm : (m : ZMod p) = q) :
    (lensSpace p q r).Generator ≃ straightDiagramGenerators ![1, 0] ![m, (p : ℤ)] :=
  (Equiv.ofBijective _ (lensSpaceGenerator_bijective (p := p) (q := q) (r := r))).symm.trans
    (lensSpaceTorusPointEquiv p (isCoprime_of_intCast_eq_unit hm)).toEquiv

@[simp]
theorem lensSpaceStraightGeneratorEquiv_lensSpaceGenerator (hm : (m : ZMod p) = q)
    (a : ZMod p) :
    lensSpaceStraightGeneratorEquiv hm (lensSpaceGenerator p q r a) =
      lensSpaceTorusPointEquiv p (isCoprime_of_intCast_eq_unit hm) a := by
  simp [lensSpaceStraightGeneratorEquiv, Equiv.ofBijective_symm_apply_apply]

theorem coe_lensSpaceStraightGeneratorEquiv_apply (hm : (m : ZMod p) = q)
    (x : (lensSpace p q r).Generator) :
    (lensSpaceStraightGeneratorEquiv hm x : UnitAddTorus (Fin 2)) =
      lensSpaceTorusPoint p ((lensSpace p q r).point x 0) := by
  obtain ⟨a, rfl⟩ := lensSpaceGenerator_bijective.2 x
  simp

/-- **The successor along `α`.** Moving the intersection point `x_j` by `1 / p` along the circle
`α` of direction `(1, 0)` reaches the point `x_{alphaNext j}` that follows it along `α` in the
region system. -/
theorem lensSpaceTorusPoint_add_straightCircleHom_alphaNext (j : ZMod p) :
    lensSpaceTorusPoint p j +
        straightCircleHom UnitAddCircle ![1, 0] (((p : ℝ)⁻¹ : ℝ) : UnitAddCircle) =
      lensSpaceTorusPoint p ((lensSpace p q r).alphaNext j) := by
  rw [lensSpace_alphaNext_apply, lensSpaceTorusPoint_add_straightCircleHom_one_zero_inv]

/-- **The successor along `β`.** Moving the intersection point `x_j` by `1 / p` along the circle
`β` of direction `(m, p)` reaches the point `x_{betaNext j}` that follows it along `β` in the
region system. -/
theorem lensSpaceTorusPoint_add_straightCircleHom_betaNext (hm : (m : ZMod p) = q)
    (j : ZMod p) :
    lensSpaceTorusPoint p j +
        straightCircleHom UnitAddCircle ![m, (p : ℤ)] (((p : ℝ)⁻¹ : ℝ) : UnitAddCircle) =
      lensSpaceTorusPoint p ((lensSpace p q r).betaNext j) := by
  rw [lensSpace_betaNext_apply, ← hm, lensSpaceTorusPoint_add_straightCircleHom_inv]

/-! ### The class of a cycle in the torus -/

/-- For a cycle of `α ∪ β`, `p` divides `A + m B`, where `A` and `B` are the totals of its `α`- and
`β`-coefficients: its boundary, weighted by `j ∈ ℤ/p` at the point `j`, has weighted sum
`A + q B`. -/
private theorem natCast_dvd_sum_add_mul_sum (hm : (m : ZMod p) = q)
    {c : (ZMod p → ℤ) × (ZMod p → ℤ)} (hc : c ∈ (lensSpace p q r).arcCycles) :
    (p : ℤ) ∣ ∑ j, c.fst j + m * ∑ j, c.snd j := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h := congrArg (fun f : ZMod p → ℤ ↦ ∑ j, (f j : ZMod p) * j) (mem_arcCycles_iff.mp hc)
  simp only [Pi.add_apply, alphaArcBoundary_apply, betaArcBoundary_apply,
    lensSpace_alphaNext_symm_apply, lensSpace_betaNext_symm_apply, Int.cast_add, Int.cast_sub,
    add_mul, Finset.sum_add_distrib, ZMod.sum_intCast_sub_mul, Pi.zero_apply, Int.cast_zero,
    zero_mul, Finset.sum_const_zero, one_mul] at h
  push_cast
  rw [hm]
  linear_combination h

/-- For a cycle of `α ∪ β`, `p ((A + m B) / p) = A + m B`, where `A` and `B` are the totals of its
`α`- and `β`-coefficients. -/
private theorem natCast_mul_sum_add_mul_sum_ediv (hm : (m : ZMod p) = q)
    {c : (ZMod p → ℤ) × (ZMod p → ℤ)} (hc : c ∈ (lensSpace p q r).arcCycles) :
    (p : ℤ) * ((∑ j, c.fst j + m * ∑ j, c.snd j) / p) = ∑ j, c.fst j + m * ∑ j, c.snd j :=
  Int.mul_ediv_cancel' (natCast_dvd_sum_add_mul_sum hm hc)

variable (r) in
/-- **The class of a cycle of `α ∪ β` in `H₁(T²) = ℤ²`.** In the straight diagram of
directions `(1, 0)` and `(m, p)`, the `α`-arc starting at `x_j` lifts to the displacement
`(1 / p, 0)` and the `β`-arc starting at `x_j` to `(m / p, 1)`. A cycle whose `α`- and
`β`-coefficients have totals `A` and `B` is a closed loop of total displacement
`((A + m B) / p, B)`, an integer vector (`natCast_mul_lensSpaceArcClass_apply_zero`,
`lensSpaceArcClass_apply_one`), which is its class in `H₁(T²) = ℤ²`. -/
def lensSpaceArcClass (hm : (m : ZMod p) = q) : (lensSpace p q r).arcCycles →+ (Fin 2 → ℤ) where
  toFun c := ![(∑ j, (c : (ZMod p → ℤ) × (ZMod p → ℤ)).fst j +
      m * ∑ j, (c : (ZMod p → ℤ) × (ZMod p → ℤ)).snd j) / p,
    ∑ j, (c : (ZMod p → ℤ) × (ZMod p → ℤ)).snd j]
  map_zero' := by
    ext i
    fin_cases i <;> simp
  map_add' c d := by
    have hp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    ext i
    fin_cases i
    · refine mul_left_cancel₀ hp ?_
      simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.add_apply, mul_add,
        natCast_mul_sum_add_mul_sum_ediv hm (c + d).property,
        natCast_mul_sum_add_mul_sum_ediv hm c.property,
        natCast_mul_sum_add_mul_sum_ediv hm d.property]
      simp only [AddSubgroup.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Finset.sum_add_distrib]
      ring
    · simp [Finset.sum_add_distrib]

/-- The second coordinate of the class of a cycle is the total of its `β`-coefficients. -/
@[simp]
theorem lensSpaceArcClass_apply_one (hm : (m : ZMod p) = q) (c : (lensSpace p q r).arcCycles) :
    lensSpaceArcClass r hm c 1 = ∑ j, (c : (ZMod p → ℤ) × (ZMod p → ℤ)).snd j :=
  (rfl)

/-- `p` times the first coordinate of the class of a cycle is `A + m B`, for `A` and `B` the
totals of its `α`- and `β`-coefficients. -/
theorem natCast_mul_lensSpaceArcClass_apply_zero (hm : (m : ZMod p) = q)
    (c : (lensSpace p q r).arcCycles) :
    (p : ℤ) * lensSpaceArcClass r hm c 0 =
      ∑ j, (c : (ZMod p → ℤ) × (ZMod p → ℤ)).fst j +
        m * ∑ j, (c : (ZMod p → ℤ) × (ZMod p → ℤ)).snd j :=
  natCast_mul_sum_add_mul_sum_ediv hm c.property

/-- **Boundaries of domains are null-homologous in the torus.** The boundary of every domain of
the lens space diagram has class zero in `H₁(T²)`. -/
theorem lensSpaceArcClass_domainBoundary (hm : (m : ZMod p) = q) (D : ZMod p → ℤ) :
    lensSpaceArcClass r hm ⟨_, (lensSpace p q r).domainBoundary_mem_arcCycles D⟩ = 0 := by
  have h (d : ZMod p) : ∑ j, D (j - d) = ∑ j, D j := (Equiv.subRight d).sum_comp D
  ext i
  fin_cases i <;> simp [lensSpaceArcClass, h]

/-- **The class of `α`.** The cycle running once around `α` has class `(1, 0)`. -/
theorem lensSpaceArcClass_alpha (hm : (m : ZMod p) = q) :
    lensSpaceArcClass r hm ⟨_, (lensSpace p q r).one_zero_mem_arcCycles⟩ = ![1, 0] := by
  have hp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  ext i
  fin_cases i <;> simp [lensSpaceArcClass, Int.ediv_self hp]

/-- **The class of `β`.** The cycle running once around `β` has class `(m, p)`. -/
theorem lensSpaceArcClass_beta (hm : (m : ZMod p) = q) :
    lensSpaceArcClass r hm ⟨_, (lensSpace p q r).zero_one_mem_arcCycles⟩ = ![m, (p : ℤ)] := by
  have hp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  ext i
  fin_cases i <;> simp [lensSpaceArcClass, Int.mul_ediv_cancel _ hp]

/-- The class of a relation, a domain boundary plus whole curves, lies in `⟨(1, 0), (m, p)⟩`. -/
private theorem lensSpaceArcClass_mem_span (hm : (m : ZMod p) = q)
    (c : (lensSpace p q r).arcCycles)
    (hc : (c : (ZMod p → ℤ) × (ZMod p → ℤ)) ∈ (lensSpace p q r).arcRelations) :
    lensSpaceArcClass r hm c ∈ Submodule.span ℤ {![1, 0], ![m, (p : ℤ)]} := by
  obtain ⟨D, hD⟩ := mem_arcRelations_iff.mp hc
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := mem_curveCycles_iff_exists.mp hD
  have hc' : c = ⟨_, (lensSpace p q r).domainBoundary_mem_arcCycles D⟩ +
      (a 0 • ⟨_, (lensSpace p q r).one_zero_mem_arcCycles⟩ +
        b 0 • ⟨_, (lensSpace p q r).zero_one_mem_arcCycles⟩) := by
    refine Subtype.ext (eq_add_of_sub_eq' (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)))
    · simpa [Subsingleton.elim ((lensSpace p q r).alpha j) 0] using ha j
    · simpa [Subsingleton.elim ((lensSpace p q r).beta j) 0] using hb j
  rw [hc', map_add, lensSpaceArcClass_domainBoundary, zero_add, map_add, map_zsmul, map_zsmul,
    lensSpaceArcClass_alpha, lensSpaceArcClass_beta]
  exact Submodule.mem_span_pair.mpr ⟨a 0, b 0, rfl⟩

/-! ### `CurveHomology` and `H₁(T²) / ⟨[α], [β]⟩` -/

variable (r) in
/-- The class map `CurveHomology → ℤ² / ⟨(1, 0), (m, p)⟩` induced by `lensSpaceArcClass`. -/
private def lensSpaceStraightClassHom (hm : (m : ZMod p) = q) :
    (lensSpace p q r).CurveHomology →+
      (Fin 2 → ℤ) ⧸ (Submodule.span ℤ {![1, 0], ![m, (p : ℤ)]}).toAddSubgroup :=
  CurveHomology.lift _ ((QuotientAddGroup.mk' _).comp (lensSpaceArcClass r hm)) fun c hc ↦
    (QuotientAddGroup.eq_zero_iff _).mpr (lensSpaceArcClass_mem_span hm c hc)

private theorem lensSpaceStraightClassHom_mk (hm : (m : ZMod p) = q)
    (c : (lensSpace p q r).arcCycles) :
    lensSpaceStraightClassHom r hm (CurveHomology.mk _ c) =
      QuotientAddGroup.mk (lensSpaceArcClass r hm c) :=
  CurveHomology.lift_mk _ _ _ c

private theorem lensQuotientEquiv_lensSpaceStraightClassHom (hm : (m : ZMod p) = q)
    (ξ : (lensSpace p q r).CurveHomology) :
    lensQuotientEquiv p m (lensSpaceStraightClassHom r hm ξ) =
      ((-q⁻¹ : (ZMod p)ˣ) : ZMod p) * lensSpaceCurveHomologyEquiv p q r ξ := by
  obtain ⟨c, rfl⟩ := CurveHomology.mk_surjective _ ξ
  rw [lensSpaceStraightClassHom_mk, lensQuotientEquiv_mk, lensSpaceArcClass_apply_one,
    lensSpaceCurveHomologyEquiv_mk, Units.val_neg, neg_mul_neg, ← mul_assoc, Units.inv_mul,
    one_mul, Int.cast_sum]

variable (r) in
/-- **`CurveHomology` is `H₁(T²) / ⟨[α], [β]⟩`.** For an integer `m` lifting the
unit `q` of `ℤ/p`, the class of a cycle of `α ∪ β` in `H₁(T²) = ℤ²` (`lensSpaceArcClass`)
induces an isomorphism from the group `CurveHomology` of the lens space diagram onto
`H₁(T²) / ⟨[α], [β]⟩ = ℤ² / ⟨(1, 0), (m, p)⟩`. It carries the classes `ε` of the region system to
those of the straight diagram (`lensSpaceCurveHomologyStraightEquiv_epsilon`). The identification
of this quotient with the first homology of the lens space, by the Mayer–Vietoris sequence, is not
formalized here. -/
def lensSpaceCurveHomologyStraightEquiv (hm : (m : ZMod p) = q) :
    (lensSpace p q r).CurveHomology ≃+
      (Fin 2 → ℤ) ⧸ (Submodule.span ℤ {![1, 0], ![m, (p : ℤ)]}).toAddSubgroup :=
  AddEquiv.ofBijective (lensSpaceStraightClassHom r hm) <| by
    have h : ⇑(lensQuotientEquiv p m) ∘ lensSpaceStraightClassHom r hm =
        (Units.mulLeft (-q⁻¹)) ∘ lensSpaceCurveHomologyEquiv p q r :=
      funext (lensQuotientEquiv_lensSpaceStraightClassHom hm)
    have hb := (Units.mulLeft (-q⁻¹)).bijective.comp (lensSpaceCurveHomologyEquiv p q r).bijective
    rw [← h] at hb
    exact (Function.Bijective.of_comp_iff' (lensQuotientEquiv p m).bijective _).mp hb

/-- The class of a cycle of `α ∪ β` is the class of its displacement in `ℤ²`. -/
@[simp]
theorem lensSpaceCurveHomologyStraightEquiv_mk (hm : (m : ZMod p) = q)
    (c : (lensSpace p q r).arcCycles) :
    lensSpaceCurveHomologyStraightEquiv r hm (CurveHomology.mk _ c) =
      QuotientAddGroup.mk (lensSpaceArcClass r hm c) :=
  lensSpaceStraightClassHom_mk hm c

/-- Read in `ℤ/p` through `TauCeti.lensQuotientEquiv`, the isomorphism
`lensSpaceCurveHomologyStraightEquiv` is `-q⁻¹` times the identification
`lensSpaceCurveHomologyEquiv` of `CurveHomology` with `ℤ/p`. -/
theorem lensQuotientEquiv_lensSpaceCurveHomologyStraightEquiv (hm : (m : ZMod p) = q)
    (ξ : (lensSpace p q r).CurveHomology) :
    lensQuotientEquiv p m (lensSpaceCurveHomologyStraightEquiv r hm ξ) =
      -((q⁻¹ : (ZMod p)ˣ) * lensSpaceCurveHomologyEquiv p q r ξ) := by
  rw [← neg_mul, ← Units.val_neg]
  exact lensQuotientEquiv_lensSpaceStraightClassHom hm ξ

/-- **The classes `ε` agree.** Under the identification of `CurveHomology` with
`ℤ² / ⟨(1, 0), (m, p)⟩`, the class `ε(x, y)` of two generators of the lens space region system,
built from paths in the arcs of `α ∪ β`, is the class `ε(x, y)` of the corresponding intersection
points of the straight diagram, the lattice displacement of a loop from `x` to `y` along `α` and
back along `β`. -/
theorem lensSpaceCurveHomologyStraightEquiv_epsilon (hm : (m : ZMod p) = q)
    (x y : (lensSpace p q r).Generator) :
    lensSpaceCurveHomologyStraightEquiv r hm ((lensSpace p q r).epsilon x y) =
      straightDiagramEpsilon (by simp [isCoprime_one_left])
        (by simpa using isCoprime_of_intCast_eq_unit hm)
        (by simp [NeZero.ne p]) (lensSpaceStraightGeneratorEquiv hm x)
        (lensSpaceStraightGeneratorEquiv hm y) := by
  obtain ⟨a, rfl⟩ := lensSpaceGenerator_bijective.2 x
  obtain ⟨b, rfl⟩ := lensSpaceGenerator_bijective.2 y
  refine (lensQuotientEquiv p m).injective ?_
  rw [lensQuotientEquiv_lensSpaceCurveHomologyStraightEquiv, lensSpaceCurveHomologyEquiv_epsilon,
    lensSpaceStraightGeneratorEquiv_lensSpaceGenerator,
    lensSpaceStraightGeneratorEquiv_lensSpaceGenerator,
    lensQuotientEquiv_straightDiagramEpsilon_lensSpaceTorusPointEquiv, hm, ZMod.inv_coe_unit]
  simp

end HeegaardRegionSystem

end TauCeti
