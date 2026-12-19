/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.LowDimTopology.Heegaard.Curve.System
public import TauCeti.Topology.Instances.AddCircle.StraightCircle
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.Data.ZMod.IntCast
import TauCeti.Topology.Instances.AddCircle.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Genus-one Heegaard diagrams with straight attaching circles

On the torus `T² = ℝ² / ℤ²` (`UnitAddTorus (Fin 2)`), let `α` and `β` be the straight circles of
directions `u` and `v`, integer vectors with coprime coordinates, so that both are embedded circles
through `0` (`TauCeti.straightCircleHom`). Together with a basepoint off `α ∪ β` they form a
genus-one Heegaard diagram. For `u = (1, 0)` and `v = (q, p)` it is the standard diagram of the
lens space `L(p, q)`, for `v = (0, 1)` that of `S³`; in general the represented manifold has
`H₁ = H₁(T²) / ⟨[α], [β]⟩ = ℤ² / ⟨u, v⟩`, the classes of `α` and `β` being their directions.

In genus one the tori `T_α` and `T_β` of the symmetric product are the curves themselves, so the
generators of the Heegaard Floer complex are the intersection points of `α` and `β`, the subgroup
`TauCeti.straightDiagramGenerators u v` of `T²`. They are counted by the determinant: there are
`|u₀ v₁ - u₁ v₀|` of them (`TauCeti.natCard_straightDiagramGenerators`), infinitely many when the
curves are parallel, since they then coincide.

For two generators `x` and `y`, Ozsváth and Szabó's class `ε(x, y)` is the class of the loop
running from `x` to `y` along `α` and back from `y` to `x` along `β`, in
`H₁(T²) / ⟨[α], [β]⟩`. Lift the arc of `α` to the segment from a lift of `x` to it plus `s u`, and
the arc of `β` to the segment from there on by `t v`; the loop closes up in `T²`, so `s u + t v` is
an integer vector `n`, the class of the loop in `H₁(T²) = ℤ²`, and `ε(x, y)` is its class in
`ℤ² / ⟨u, v⟩` (`TauCeti.straightDiagramEpsilon_eq`). Changing the arcs by whole turns changes `n`
by multiples of `u` and `v`. Here `ε` is defined as `ε(x, y) = E (y - x)` for the isomorphism
`E = TauCeti.straightCircleInfQuotientEquiv` of the generators with `ℤ² / ⟨u, v⟩`
(`TauCeti.straightDiagramEpsilon_def`), which reads the displacement of the loop through `0` and
`y - x`. Consequently:

* `ε(x, y) + ε(y, w) = ε(x, w)` (`TauCeti.straightDiagramEpsilon_add_straightDiagramEpsilon`);
* `ε(x, y) = 0` in `ℤ² / ⟨u, v⟩` only for `x = y` (`TauCeti.straightDiagramEpsilon_eq_zero_iff`);
* `y ↦ ε(x, y)` is a bijection from the generators onto `ℤ² / ⟨u, v⟩`
  (`TauCeti.straightDiagramEpsilon_bijective`).

These are statements about classes in `ℤ² / ⟨u, v⟩` only. Informally, through the identification
of `ℤ² / ⟨u, v⟩` with `H₁` of the represented manifold and Ozsváth and Szabó's correspondence
between `ε` and spin^c structures, they say that distinct generators lie in distinct spin^c
structures, so that no Whitney disc joins two of them, and that each spin^c structure carries
exactly one generator; the correspondence is not formalized here.

These are the geometric counterparts, for these diagrams, of the statements about the incidence
data `TauCeti.HeegaardRegionSystem.lensSpace` proved in
`TauCeti.LowDimTopology.Heegaard.LensSpace.Diagram`; the two diagrams are compared in
`TauCeti.LowDimTopology.Heegaard.LensSpace.StraightDiagram`. The identification of `ℤ² / ⟨u, v⟩`
with the first homology of the represented three-manifold, by the Mayer–Vietoris sequence, is made
for `u = (1, 0)` and `v = (q, p)` in `TauCeti.LowDimTopology.Heegaard.DehnFilling.Diagram`.

For the lens space diagram, `u = (1, 0)` and `v = (q, p)` with `p ≠ 0` coprime to `q`,
`ℤ² / ⟨u, v⟩` is `ℤ/p` through the second coordinate (`TauCeti.lensQuotientEquiv`). The
intersection points are then the `p` points `x_j = [(j / p, 0)]`, `j ∈ ℤ/p`
(`TauCeti.lensSpaceTorusPointEquiv`). Moving `x_j` by `1 / p` along `α` reaches `x_{j + 1}` and
moving it by `1 / p` along `β` reaches `x_{j + q}`, with no intersection point in between
(`TauCeti.lensSpaceTorusPoint_add_straightCircleHom_one_zero_notMem`,
`TauCeti.lensSpaceTorusPoint_add_straightCircleHom_notMem`), and
`ε(x_a, x_b) = -q⁻¹ (b - a)` in `ℤ/p`
(`TauCeti.lensQuotientEquiv_straightDiagramEpsilon_lensSpaceTorusPointEquiv`). The examples
`(1, 0), (0, 1)` with its single generator and `(1, 0), (1, 3)` with its three generators are
worked out at the end: in the second, the generator `y = [(1/3, 0)]` has
`ε(0, y) = 2` and `ε(y, 0) = 1` in `ℤ/3` (`TauCeti.lensQuotientEquiv_straightDiagramEpsilon_three`).

The two straight circles, parametrized by `TauCeti.straightCircleHom`, also form a system of circles
`TauCeti.straightCurveSystem` in the sense of `TauCeti.LowDimTopology.Heegaard.Curve.System`, from
which the intersection data of the diagram are extracted; its generators are counted by the same
determinant (`TauCeti.card_generator_straightCurveSystem`), so the two examples have one and three
generators.

## Main definitions

* `TauCeti.straightDiagramGenerators`: the intersection points of the straight circles.
* `TauCeti.straightDiagramEpsilon`: the class `ε(x, y) ∈ ℤ² / ⟨u, v⟩` of two generators.
* `TauCeti.lensQuotientEquiv`: `ℤ² / ⟨(1, 0), (q, p)⟩ ≃ ℤ/p`.
* `TauCeti.lensSpaceTorusPoint`, `TauCeti.lensSpaceTorusPointEquiv`: the intersection points
  `x_j = [(j / p, 0)]` of the lens space diagram.
* `TauCeti.straightCurveSystem`: the straight circles as a system of circles.

## Main results

* `TauCeti.natCard_straightDiagramGenerators`: there are `|u₀ v₁ - u₁ v₀|` generators.
* `TauCeti.straightDiagramEpsilon_eq`: `ε(x, y)` is the class of the lattice displacement of a
  loop along `α` from `x` to `y` and back along `β`.
* `TauCeti.straightDiagramEpsilon_add_straightDiagramEpsilon`,
  `TauCeti.straightDiagramEpsilon_eq_zero_iff`, `TauCeti.straightDiagramEpsilon_bijective`: `ε`
  is additive and sorts the generators bijectively into the classes of `ℤ² / ⟨u, v⟩`.
* `TauCeti.lensQuotientEquiv_straightDiagramEpsilon_lensSpaceTorusPointEquiv`: in the lens space
  diagram, `ε(x_a, x_b) = -q⁻¹ (b - a)` in `ℤ/p`.
* `TauCeti.card_generator_straightCurveSystem`: the intersection data extracted from the straight
  circles have `|u₀ v₁ - u₁ v₀|` generators.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (Definition 2.11 of `ε(x, y)`)
  and §3.1 (the genus-one diagrams of lens spaces).
-/

public section

noncomputable section

namespace TauCeti

variable (u v : Fin 2 → ℤ)

/-- The generators of the genus-one Heegaard diagram on `T² = ℝ² / ℤ²` whose attaching circles are
the straight circles `α` and `β` of directions `u` and `v`: the intersection points of `α` and
`β`, a subgroup of the torus. -/
abbrev straightDiagramGenerators : AddSubgroup (UnitAddTorus (Fin 2)) :=
  straightCircle UnitAddCircle u ⊓ straightCircle UnitAddCircle v

theorem mem_straightDiagramGenerators_iff {x : UnitAddTorus (Fin 2)} :
    x ∈ straightDiagramGenerators u v ↔
      (∃ σ, straightCircleHom UnitAddCircle u σ = x) ∧
        ∃ τ, straightCircleHom UnitAddCircle v τ = x :=
  AddSubgroup.mem_inf

/-- **The number of generators.** A genus-one diagram with straight attaching circles of primitive
directions `u` and `v` has `|u₀ v₁ - u₁ v₀|` generators. When the directions are parallel the
curves coincide, there are infinitely many, and `Nat.card` takes the junk value `0`. -/
theorem natCard_straightDiagramGenerators {u v : Fin 2 → ℤ} (hu : IsCoprime (u 0) (u 1))
    (hv : IsCoprime (v 0) (v 1)) :
    Nat.card (straightDiagramGenerators u v) = (u 0 * v 1 - u 1 * v 0).natAbs :=
  natCard_straightCircle_inf 1 one_ne_zero hu hv

section Epsilon

variable {u v} (hu : IsCoprime (u 0) (u 1)) (hv : IsCoprime (v 0) (v 1))
  (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0)

/-- The class `ε(x, y) ∈ ℤ² / ⟨u, v⟩` of two generators `x` and `y` of the genus-one diagram with
straight attaching circles of directions `u` and `v`: the class of a loop from `x` to `y` along `α`
and back along `β` (`TauCeti.straightDiagramEpsilon_eq`). -/
def straightDiagramEpsilon (x y : straightDiagramGenerators u v) :
    (Fin 2 → ℤ) ⧸ (Submodule.span ℤ {u, v}).toAddSubgroup :=
  straightCircleInfQuotientEquiv 1 one_ne_zero hu hv hdet (y - x)

/-- `ε(x, y)` is the class of `y - x` under the isomorphism
`TauCeti.straightCircleInfQuotientEquiv` of the generators with `ℤ² / ⟨u, v⟩`. -/
theorem straightDiagramEpsilon_def (x y : straightDiagramGenerators u v) :
    straightDiagramEpsilon hu hv hdet x y =
      straightCircleInfQuotientEquiv 1 one_ne_zero hu hv hdet (y - x) :=
  (rfl)

/-- **`ε(x, y)` is the lattice displacement of a loop.** Let `s`, `t` be real and `n` integral with
`s u + t v = n`. If moving `x` by `s` along the direction `u` reaches `y`, then moving `y` by `t`
along the direction `v` returns to `x` (`TauCeti.straightCircleHom_add_straightCircleHom_eq_zero`),
and `ε(x, y)` is the class of `n`. -/
theorem straightDiagramEpsilon_eq {x y : straightDiagramGenerators u v} {s t : ℝ}
    {n : Fin 2 → ℤ} (hn : ∀ i, s * u i + t * v i = n i)
    (hxy : (x : UnitAddTorus (Fin 2)) + straightCircleHom UnitAddCircle u (s : UnitAddCircle) = y) :
    straightDiagramEpsilon hu hv hdet x y = QuotientAddGroup.mk n :=
  straightCircleInfQuotientEquiv_apply 1 one_ne_zero hu hv hdet (y - x) hn
    (by rw [mul_one, AddSubgroup.coe_sub, ← hxy, add_sub_cancel_left])

@[simp]
theorem straightDiagramEpsilon_self (x : straightDiagramGenerators u v) :
    straightDiagramEpsilon hu hv hdet x x = 0 := by
  rw [straightDiagramEpsilon_def, sub_self, map_zero]

/-- `ε(x, y) + ε(y, w) = ε(x, w)`. -/
@[simp]
theorem straightDiagramEpsilon_add_straightDiagramEpsilon (x y w : straightDiagramGenerators u v) :
    straightDiagramEpsilon hu hv hdet x y + straightDiagramEpsilon hu hv hdet y w =
      straightDiagramEpsilon hu hv hdet x w := by
  rw [straightDiagramEpsilon_def, straightDiagramEpsilon_def, straightDiagramEpsilon_def, ← map_add,
    sub_add_sub_cancel']

@[simp]
theorem neg_straightDiagramEpsilon (x y : straightDiagramGenerators u v) :
    -straightDiagramEpsilon hu hv hdet x y = straightDiagramEpsilon hu hv hdet y x := by
  rw [straightDiagramEpsilon_def, straightDiagramEpsilon_def, ← map_neg, neg_sub]

/-- **Distinct generators have distinct classes.** `ε(x, y) = 0` exactly when `x = y`. -/
@[simp]
theorem straightDiagramEpsilon_eq_zero_iff {x y : straightDiagramGenerators u v} :
    straightDiagramEpsilon hu hv hdet x y = 0 ↔ x = y := by
  rw [straightDiagramEpsilon_def, AddEquivClass.map_eq_zero_iff, sub_eq_zero, eq_comm]

/-- **One generator in each class.** For every generator `x`, `y ↦ ε(x, y)` is a bijection from
the generators onto `ℤ² / ⟨u, v⟩`. -/
theorem straightDiagramEpsilon_bijective (x : straightDiagramGenerators u v) :
    Function.Bijective (straightDiagramEpsilon hu hv hdet x) :=
  (straightCircleInfQuotientEquiv 1 one_ne_zero hu hv hdet).bijective.comp
    (Equiv.subRight x).bijective

end Epsilon

/-! ### Lens space diagrams -/

section Lens

variable (p : ℕ) (q : ℤ)

/-- An integer vector lies in the lattice spanned by `(1, 0)` and `(q, p)` exactly when its second
coordinate is divisible by `p`. -/
theorem mem_span_lens_iff {n : Fin 2 → ℤ} :
    n ∈ Submodule.span ℤ {![1, 0], ![q, (p : ℤ)]} ↔ (p : ℤ) ∣ n 1 := by
  rw [Submodule.mem_span_pair]
  refine ⟨fun ⟨c, d, h⟩ ↦ ⟨d, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨n 0 - k * q, k, ?_⟩⟩
  · rw [← h]
    simp [mul_comm]
  · ext i
    fin_cases i <;> simp [hk, mul_comm]

/-- The quotient of `ℤ²` by the lattice spanned by `(1, 0)` and `(q, p)` is `ℤ/p`, through the
second coordinate (`TauCeti.lensQuotientEquiv_mk`). For `u = (1, 0)` and `v = (q, p)` it is the
first homology `ℤ/p` of the lens space `L(p, q)` presented by the diagram. -/
def lensQuotientEquiv :
    (Fin 2 → ℤ) ⧸ (Submodule.span ℤ {![1, 0], ![q, (p : ℤ)]}).toAddSubgroup ≃+ ZMod p :=
  let φ : (Fin 2 → ℤ) →+ ZMod p := (Int.castAddHom (ZMod p)).comp (Pi.evalAddMonoidHom _ 1)
  have hφ : Function.Surjective φ := fun z ↦ by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨![0, k], by simp [φ]⟩
  (QuotientAddGroup.quotientAddEquivOfEq (by
    ext n
    rw [Submodule.mem_toAddSubgroup, mem_span_lens_iff, AddMonoidHom.mem_ker,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [φ])).trans (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ)

@[simp]
theorem lensQuotientEquiv_mk (n : Fin 2 → ℤ) :
    lensQuotientEquiv p q (QuotientAddGroup.mk n) = n 1 := by
  rw [lensQuotientEquiv, AddEquiv.trans_apply, QuotientAddGroup.quotientAddEquivOfEq_mk]
  exact (QuotientAddGroup.quotientKerEquivOfSurjective_apply_mk _ _ n).trans (by simp)

variable {p q}

/-- **The generators of a lens space diagram.** The genus-one diagram with straight attaching
circles of directions `(1, 0)` and `(q, p)`, `q` coprime to `p`, has `p` generators. -/
theorem natCard_straightDiagramGenerators_lens (hpq : IsCoprime q p) :
    Nat.card (straightDiagramGenerators ![1, 0] ![q, (p : ℤ)]) = p := by
  rw [natCard_straightDiagramGenerators isCoprime_one_left (by simpa using hpq)]
  simp

/-- **The generators of a lens space diagram are the elements of `ℤ/p`.** For the diagram with
straight attaching circles of directions `(1, 0)` and `(q, p)`, `p ≠ 0` and `q` coprime to `p`, and
any generator `x`, the classes `ε(x, y) ∈ ℤ/p` of the generators `y` are the elements of `ℤ/p`, each
exactly once. -/
theorem lensQuotientEquiv_comp_straightDiagramEpsilon_bijective (hpq : IsCoprime q p) (hp : p ≠ 0)
    (x : straightDiagramGenerators ![1, 0] ![q, (p : ℤ)]) :
    Function.Bijective (lensQuotientEquiv p q ∘
      straightDiagramEpsilon isCoprime_one_left (by simpa using hpq) (by simpa using hp) x) :=
  (lensQuotientEquiv p q).bijective.comp (straightDiagramEpsilon_bijective _ _ _ x)

end Lens

/-! ### The intersection points of a lens space diagram -/

section LensPoints

variable (p : ℕ) [NeZero p]

/-- The point `x_j = [(j / p, 0)]` of the torus `ℝ² / ℤ²`, for `j ∈ ℤ/p`: the image of
`ZMod.toAddCircle j = [j / p]` on the straight circle `α` of direction `(1, 0)`. For `p` coprime to
`q`, these are the intersection points of `α` with the straight circle of direction `(q, p)`
(`TauCeti.lensSpaceTorusPointEquiv`). -/
def lensSpaceTorusPoint : ZMod p →+ UnitAddTorus (Fin 2) :=
  (straightCircleHom UnitAddCircle ![1, 0]).comp ZMod.toAddCircle

variable {p}

/-- `x_j` is the point of `α` at time `[j / p]`. -/
theorem lensSpaceTorusPoint_apply (j : ZMod p) :
    lensSpaceTorusPoint p j = straightCircleHom UnitAddCircle ![1, 0] (ZMod.toAddCircle j) :=
  (rfl)

@[simp]
theorem lensSpaceTorusPoint_apply_zero (j : ZMod p) :
    lensSpaceTorusPoint p j 0 = ZMod.toAddCircle j := by
  simp [lensSpaceTorusPoint_apply]

@[simp]
theorem lensSpaceTorusPoint_apply_one (j : ZMod p) : lensSpaceTorusPoint p j 1 = 0 := by
  simp [lensSpaceTorusPoint_apply]

theorem lensSpaceTorusPoint_injective : Function.Injective (lensSpaceTorusPoint p) :=
  (straightCircleHom_injective (by simp [isCoprime_one_left])).comp (ZMod.toAddCircle_injective p)

/-- The straight circle of direction `(q, p)` meets `α` at time `[k / p]` in the point `x_{q k}`. -/
theorem straightCircleHom_toAddCircle_eq_lensSpaceTorusPoint (q : ℤ) (k : ZMod p) :
    straightCircleHom UnitAddCircle ![q, (p : ℤ)] (ZMod.toAddCircle k) =
      lensSpaceTorusPoint p (q * k) := by
  ext i
  fin_cases i <;> simp [← map_zsmul, zsmul_eq_mul]

variable {q : ℤ}

/-- For `q` coprime to `p`, each `x_j` is an intersection point of the straight circles of
directions `(1, 0)` and `(q, p)`. -/
theorem lensSpaceTorusPoint_mem_straightDiagramGenerators (hq : IsCoprime q p) (j : ZMod p) :
    lensSpaceTorusPoint p j ∈ straightDiagramGenerators ![1, 0] ![q, (p : ℤ)] := by
  obtain ⟨a, b, hab⟩ := hq
  have ha : (q : ZMod p) * a = 1 := by rw [mul_comm]; exact ZMod.intCast_mul_intCast_eq_one hab
  refine (mem_straightDiagramGenerators_iff _ _).2 ⟨⟨ZMod.toAddCircle j, rfl⟩,
    ZMod.toAddCircle ((a : ZMod p) * j), ?_⟩
  rw [straightCircleHom_toAddCircle_eq_lensSpaceTorusPoint, ← mul_assoc, ha, one_mul]

variable (p) in
/-- **The intersection points of a lens space diagram.** For `q` coprime to `p`, the straight
circles of directions `(1, 0)` and `(q, p)` meet exactly in the `p` points `x_j = [(j / p, 0)]`,
`j ∈ ℤ/p`, and `j ↦ x_j` is an isomorphism from `ℤ/p` onto the group of these intersection
points. -/
def lensSpaceTorusPointEquiv (hq : IsCoprime q p) :
    ZMod p ≃+ straightDiagramGenerators ![1, 0] ![q, (p : ℤ)] :=
  have hcard : Nat.card (straightDiagramGenerators ![1, 0] ![q, (p : ℤ)]) = p :=
    natCard_straightDiagramGenerators_lens hq
  have : Finite (straightDiagramGenerators ![1, 0] ![q, (p : ℤ)]) :=
    Nat.finite_of_card_ne_zero (hcard.trans_ne (NeZero.ne p))
  AddEquiv.ofBijective ((lensSpaceTorusPoint p).codRestrict _
      (lensSpaceTorusPoint_mem_straightDiagramGenerators hq))
    (Function.Injective.bijective_of_nat_card_le
      (fun _ _ h ↦ lensSpaceTorusPoint_injective (congrArg Subtype.val h))
      (by rw [hcard, Nat.card_zmod]))

@[simp]
theorem coe_lensSpaceTorusPointEquiv_apply (hq : IsCoprime q p) (j : ZMod p) :
    (lensSpaceTorusPointEquiv p hq j : UnitAddTorus (Fin 2)) = lensSpaceTorusPoint p j :=
  (rfl)

/-- **The arcs of `α`.** Moving `x_j` by `1 / p` along `α` reaches `x_{j + 1}`. -/
theorem lensSpaceTorusPoint_add_straightCircleHom_one_zero_inv (j : ZMod p) :
    lensSpaceTorusPoint p j +
        straightCircleHom UnitAddCircle ![1, 0] (((p : ℝ)⁻¹ : ℝ) : UnitAddCircle) =
      lensSpaceTorusPoint p (j + 1) := by
  rw [map_add, ← ZMod.toAddCircle_one, lensSpaceTorusPoint_apply, lensSpaceTorusPoint_apply]

/-- **The arcs of `β`.** Moving `x_j` by `1 / p` along the straight circle `β` of direction
`(q, p)` reaches `x_{j + q}`. -/
theorem lensSpaceTorusPoint_add_straightCircleHom_inv (q : ℤ) (j : ZMod p) :
    lensSpaceTorusPoint p j +
        straightCircleHom UnitAddCircle ![q, (p : ℤ)] (((p : ℝ)⁻¹ : ℝ) : UnitAddCircle) =
      lensSpaceTorusPoint p (j + q) := by
  rw [← ZMod.toAddCircle_one, straightCircleHom_toAddCircle_eq_lensSpaceTorusPoint, mul_one,
    map_add]

/-- **No intersection point inside an arc of `α`.** For `0 < s < 1 / p`, the point reached from
`x_j` by moving `s` along `α` is not an intersection point: `x_{j + 1}` is the next intersection
point after `x_j` along `α`. -/
theorem lensSpaceTorusPoint_add_straightCircleHom_one_zero_notMem (hq : IsCoprime q p)
    (j : ZMod p) {s : ℝ} (hs₀ : 0 < s) (hs : s < (p : ℝ)⁻¹) :
    lensSpaceTorusPoint p j + straightCircleHom UnitAddCircle ![1, 0] (s : UnitAddCircle) ∉
      straightDiagramGenerators ![1, 0] ![q, (p : ℤ)] := by
  intro h
  obtain ⟨k, hk⟩ := (lensSpaceTorusPointEquiv p hq).surjective ⟨_, h⟩
  have hk' := congrArg Subtype.val hk
  rw [coe_lensSpaceTorusPointEquiv_apply, ← sub_eq_iff_eq_add', ← map_sub] at hk'
  have hσ := straightCircleHom_injective (G := UnitAddCircle) (u := ![1, 0])
    (by simp [isCoprime_one_left]) hk'
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hp₁ : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.one_le)
  rw [ZMod.toAddCircle_apply, AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
    ⟨by positivity, by rw [zero_add, div_lt_one hp]; exact_mod_cast ZMod.val_lt (k - j)⟩
    ⟨hs₀.le, by linarith⟩] at hσ
  rw [← hσ, div_eq_mul_inv] at hs₀ hs
  have h0 : 0 < (k - j).val := by
    exact_mod_cast pos_of_mul_pos_left hs₀ (inv_nonneg.mpr hp.le)
  have h1 : (k - j).val < 1 := by
    exact_mod_cast (mul_lt_mul_iff_left₀ (inv_pos.mpr hp)).mp (hs.trans_eq (one_mul _).symm)
  omega

/-- **No intersection point inside an arc of `β`.** For `0 < t < 1 / p`, the point reached from
`x_j` by moving `t` along the straight circle of direction `(q, p)` is not an intersection point:
its second coordinate `[p t]` is nonzero, while every intersection point lies on `α`. So
`x_{j + q}` is the next intersection point after `x_j` along this circle. -/
theorem lensSpaceTorusPoint_add_straightCircleHom_notMem (j : ZMod p) {t : ℝ}
    (ht₀ : 0 < t) (ht : t < (p : ℝ)⁻¹) :
    lensSpaceTorusPoint p j + straightCircleHom UnitAddCircle ![q, (p : ℤ)] (t : UnitAddCircle) ∉
      straightDiagramGenerators ![1, 0] ![q, (p : ℤ)] := by
  rintro ⟨⟨σ, hσ⟩, -⟩
  have h1 := congrFun hσ 1
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  simp only [straightCircleHom_apply, Matrix.cons_val_one, Matrix.cons_val_zero, zero_smul,
    Pi.add_apply, lensSpaceTorusPoint_apply_one, zero_add, ← AddCircle.coe_zsmul,
    zsmul_eq_mul, Int.cast_natCast] at h1
  rw [← AddCircle.coe_zero, AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) ⟨le_rfl, by simp⟩
    ⟨by positivity, by
      rw [zero_add]
      calc (p : ℝ) * t < p * (p : ℝ)⁻¹ := mul_lt_mul_of_pos_left ht hp
        _ = 1 := mul_inv_cancel₀ hp.ne'⟩] at h1
  exact (mul_pos hp ht₀).ne' h1.symm

/-- **The classes `ε` of a lens space diagram.** In the diagram with straight attaching circles of
directions `(1, 0)` and `(q, p)`, `q` coprime to `p`, the class `ε(x_a, x_b)`, read in `ℤ/p`
through `TauCeti.lensQuotientEquiv`, is `-q⁻¹ (b - a)`. The loop from `0` to `x_1` along `α` and
back along the circle of direction `(q, p)` lifts to `(1 / p) (1, 0) + (-c / p) (q, p) = (d, -c)`
for `c q + d p = 1`, and `-c = -q⁻¹` in `ℤ/p`. -/
theorem lensQuotientEquiv_straightDiagramEpsilon_lensSpaceTorusPointEquiv (hq : IsCoprime q p)
    (a b : ZMod p) :
    lensQuotientEquiv p q (straightDiagramEpsilon (by simp [isCoprime_one_left])
        (by simpa using hq) (by simp [NeZero.ne p]) (lensSpaceTorusPointEquiv p hq a)
        (lensSpaceTorusPointEquiv p hq b)) =
      -((q : ZMod p)⁻¹ * (b - a)) := by
  -- With `c q + d p = 1` and `k = (b - a).val`, the loop from `x_a` to `x_b` along `α` and back
  -- lifts to `(k / p) (1, 0) + (-c k / p) (q, p) = (d k, -c k)`.
  obtain ⟨c, d, hcd⟩ := id hq
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hcd' : (c : ℝ) * q + d * p = 1 := by exact_mod_cast hcd
  rw [straightDiagramEpsilon_eq _ _ _ (s := (b - a).val / p) (t := -(c * (b - a).val) / p)
    (n := ![d * (b - a).val, -(c * (b - a).val)]) (fun i ↦ ?_) ?_, lensQuotientEquiv_mk]
  · have hc : (q : ZMod p)⁻¹ = c := ZMod.inv_eq_of_mul_eq_one _ _ _ <| by
      rw [mul_comm]; exact ZMod.intCast_mul_intCast_eq_one hcd
    simp [hc]
  · rw [coe_lensSpaceTorusPointEquiv_apply, coe_lensSpaceTorusPointEquiv_apply,
      ← ZMod.toAddCircle_apply, ← lensSpaceTorusPoint_apply, ← map_add, add_sub_cancel]
  · fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Int.cast_one, mul_one, Int.cast_mul,
        Int.cast_natCast]
      field_simp
      linear_combination -((b - a).val : ℝ) * hcd'
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_natCast,
        Int.cast_neg, Int.cast_mul, Int.cast_zero, mul_zero, zero_add]
      field_simp

end LensPoints

/-! ### Examples -/

/-- The genus-one diagram of `S³`, with straight attaching circles of directions `(1, 0)` and
`(0, 1)`, has a single generator. -/
theorem natCard_straightDiagramGenerators_sphere :
    Nat.card (straightDiagramGenerators ![1, 0] ![0, 1]) = 1 := by
  simpa using natCard_straightDiagramGenerators_lens (p := 1) (q := 0) isCoprime_one_right

/-- The point `[(1/3, 0)]` is a generator of the diagram of `L(3, 1)` with straight attaching
circles of directions `(1, 0)` and `(1, 3)`. -/
theorem mem_straightDiagramGenerators_three :
    (fun i ↦ ((![1 / 3, 0] i : ℝ) : UnitAddCircle)) ∈
      straightDiagramGenerators ![1, 0] ![1, 3] := by
  -- `3 • [1/3] = [1] = 0` in `ℝ / ℤ`.
  have h3 : (3 : ℤ) • ((3⁻¹ : ℝ) : UnitAddCircle) = 0 := by
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
    norm_num
  refine (mem_straightDiagramGenerators_iff _ _).2 ⟨⟨((1 / 3 : ℝ) : UnitAddCircle), ?_⟩,
    ((1 / 3 : ℝ) : UnitAddCircle), ?_⟩ <;> ext i <;> fin_cases i <;> simp [h3]

/-- **The classes `ε` in the diagram of `L(3, 1)`.** In the diagram with straight attaching circles
of directions `(1, 0)` and `(1, 3)`, let `y = [(1/3, 0)]`. The arc of `α` from `0` to `y` lifts to
the displacement `(1/3, 0)` and the arc of `β` back to `0` to `(-1/3, -1)`, of sum `(0, -1)`. So
in `ℤ² / ⟨(1, 0), (1, 3)⟩ = ℤ/3`, read through the second coordinate, `ε(0, y) = -1 = 2`, and
`ε(y, 0) = 1`. -/
theorem lensQuotientEquiv_straightDiagramEpsilon_three
    {y : straightDiagramGenerators ![1, 0] ![1, 3]}
    (hy : (y : UnitAddTorus (Fin 2)) = fun i ↦ ((![1 / 3, 0] i : ℝ) : UnitAddCircle)) :
    lensQuotientEquiv 3 1 (straightDiagramEpsilon (by simp [isCoprime_one_left])
        (by simp [isCoprime_one_left]) (by simp) 0 y) = 2 ∧
      lensQuotientEquiv 3 1 (straightDiagramEpsilon (by simp [isCoprime_one_left])
        (by simp [isCoprime_one_left]) (by simp) y 0) = 1 := by
  have h : straightDiagramEpsilon (by simp [isCoprime_one_left]) (by simp [isCoprime_one_left])
      (by simp) 0 y =
      QuotientAddGroup.mk ![0, -1] := by
    refine straightDiagramEpsilon_eq _ _ _ (s := 1 / 3) (t := -1 / 3) (fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · rw [hy]
      ext i
      fin_cases i <;> simp
  rw [← neg_straightDiagramEpsilon _ _ _ 0 y, h, ← QuotientAddGroup.mk_neg, lensQuotientEquiv_mk,
    lensQuotientEquiv_mk]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.neg_apply, Int.cast_neg, Int.cast_one,
    neg_neg]
  decide

/-! ### The straight diagram as a system of circles -/

section CurveSystem

variable {u v}

/-- The generators of the straight diagram are the common points of the two straight circles. -/
theorem coe_straightDiagramGenerators :
    (straightDiagramGenerators u v : Set (UnitAddTorus (Fin 2))) =
      Set.range (straightCircleHom UnitAddCircle u) ∩
        Set.range (straightCircleHom UnitAddCircle v) := by
  ext x
  simp only [SetLike.mem_coe, mem_straightDiagramGenerators_iff, Set.mem_inter_iff,
    Set.mem_range]

/-- The genus-one diagram on `T²` whose attaching circles are the straight circles of primitive,
non-parallel directions `u` and `v`, parametrized by `TauCeti.straightCircleHom`, as a system of
circles. Its intersection data are extracted by
`TauCeti.HeegaardCurveSystem.toHeegaardIntersectionSystem`. -/
def straightCurveSystem (hu : IsCoprime (u 0) (u 1)) (hv : IsCoprime (v 0) (v 1))
    (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    HeegaardCurveSystem 1 UnitAddCircle (UnitAddTorus (Fin 2)) where
  alpha := ⟨fun _ => straightCircleHom UnitAddCircle u, fun _ => straightCircleHom_injective hu,
    Subsingleton.pairwise⟩
  beta := ⟨fun _ => straightCircleHom UnitAddCircle v, fun _ => straightCircleHom_injective hv,
    Subsingleton.pairwise⟩
  finite_inter _ _ := by
    rw [← coe_straightDiagramGenerators]
    have : Finite (straightDiagramGenerators u v) := Nat.finite_of_card_ne_zero <| by
      rw [natCard_straightDiagramGenerators hu hv]
      exact Int.natAbs_ne_zero.2 hdet
    exact Set.toFinite _

/-- The `α`-circle of `TauCeti.straightCurveSystem` is the straight circle of direction `u`. -/
@[simp]
theorem straightCurveSystem_alpha_curve (hu : IsCoprime (u 0) (u 1)) (hv : IsCoprime (v 0) (v 1))
    (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0) (i : Fin 1) :
    (straightCurveSystem hu hv hdet).alpha.curve i = straightCircleHom UnitAddCircle u :=
  (rfl)

/-- The `β`-circle of `TauCeti.straightCurveSystem` is the straight circle of direction `v`. -/
@[simp]
theorem straightCurveSystem_beta_curve (hu : IsCoprime (u 0) (u 1)) (hv : IsCoprime (v 0) (v 1))
    (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0) (j : Fin 1) :
    (straightCurveSystem hu hv hdet).beta.curve j = straightCircleHom UnitAddCircle v :=
  (rfl)

/-- **The straight diagram has `|u₀ v₁ - u₁ v₀|` generators**, counted through the intersection
data extracted from its circles. -/
theorem card_generator_straightCurveSystem (hu : IsCoprime (u 0) (u 1))
    (hv : IsCoprime (v 0) (v 1)) (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    Fintype.card (straightCurveSystem hu hv hdet).toHeegaardIntersectionSystem.Generator =
      (u 0 * v 1 - u 1 * v 0).natAbs := by
  rw [HeegaardCurveSystem.card_generator, Matrix.permanent_unique, Matrix.of_apply]
  simp only [straightCurveSystem_alpha_curve, straightCurveSystem_beta_curve]
  rw [← coe_straightDiagramGenerators, SetLike.coe_sort_coe,
    natCard_straightDiagramGenerators hu hv]

/-- The diagram of `S³` drawn with straight circles of directions `(1, 0)` and `(0, 1)` has a single
generator. -/
theorem card_generator_straightCurveSystem_sphere :
    Fintype.card (straightCurveSystem (u := ![1, 0]) (v := ![0, 1]) (by simp [isCoprime_one_left])
      (by simp [isCoprime_one_right]) (by simp)).toHeegaardIntersectionSystem.Generator = 1 := by
  rw [card_generator_straightCurveSystem]
  simp

/-- The diagram of `L(3, 1)` drawn with straight circles of directions `(1, 0)` and `(1, 3)` has
three generators. -/
theorem card_generator_straightCurveSystem_three :
    Fintype.card (straightCurveSystem (u := ![1, 0]) (v := ![1, 3]) (by simp [isCoprime_one_left])
      (by simp [isCoprime_one_left]) (by simp)).toHeegaardIntersectionSystem.Generator = 3 := by
  rw [card_generator_straightCurveSystem]
  simp

end CurveSystem

end TauCeti
