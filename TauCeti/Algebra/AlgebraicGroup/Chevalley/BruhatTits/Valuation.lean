/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BruhatTits.RootDatum
public import TauCeti.GroupTheory.BruhatTits.Valuation
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Presentation.Commutator
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.ClosedImmersion

/-!
# The Chevalley valuation of the root datum of a Chevalley group

Let `D` be a Chevalley datum, `K` a field and `ω` a nontrivial real valuation of `K`. The root
datum of `D` in `D.points K` has a valuation in the sense of Bruhat–Tits, which gives the root
element `x_γ(c)` the value `ω c`. This file constructs it.

The axiom (V3) is the integral form of Chevalley's commutator formula: the commutator of `x_α(u)`
and `x_β(v)` is a product of elements `x_{jα + kβ}(n uʲ vᵏ)` with `n` an integer, and `ω n ≥ 0`. So
it holds in every residue characteristic. The axiom (V2) says that an element of `T n_γ(1)` rescales
the parameter of a root subgroup by a unit, and (V5) that
`x_{-γ}(d) x_γ(c) x_{-γ}(e) ∈ T n_γ(1)` only for `d = -c⁻¹`.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.bruhatTitsValuation`: the valuation `x_γ(c) ↦ ω c`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.bruhatTitsValuation_apply`: its values.
* `TauCeti.DynkinType.ChevalleyDatum.rootSubgroupPoints_mem_filtration_bruhatTitsValuation_iff`:
  `x_γ(c)` lies in the filtration subgroup of level `r` exactly when `r ≤ ω c`.
* `TauCeti.DynkinType.ChevalleyDatum.valueSet_bruhatTitsValuation`: every value set is `ω (Kˣ)`.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local. I*, Publ. Math. IHÉS 41 (1972),
  Définition 6.2.1, pp. 116–117, and 6.2.3, pp. 117–118.
* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3.
-/

public section

open Multiplicative
open scoped Pointwise commutatorElement

namespace TauCeti.DynkinType.ChevalleyDatum

universe v

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) {K : Type v} [Field K]
  (ω : AddValuation K (WithTop ℝ))

/-! ### The value of a root element -/

/-- An integral multiple of `x` has value at least that of `x`. -/
private theorem le_apply_of_mem_zmultiples {x w : K} (hw : w ∈ AddSubgroup.zmultiples x) :
    ω x ≤ ω w := by
  let S : AddSubgroup K :=
    { carrier := {y | ω x ≤ ω y}
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ ω.map_le_add ha hb
      neg_mem' := fun {y} hy ↦ by rwa [Set.mem_ofPred_eq, ω.map_neg] }
  exact AddSubgroup.zmultiples_le_of_mem (H := S) (le_refl (ω x)) hw

/-- The estimate behind (V3): an integral multiple of `uᵖ v^q` has value at least `p k + q l` if
`u` and `v` have value at least `k` and `l`. -/
private theorem coe_le_apply_of_mem_zmultiples {u v w : K} {p q : ℕ} {k l : ℝ}
    (hu : (k : WithTop ℝ) ≤ ω u) (hv : (l : WithTop ℝ) ≤ ω v)
    (hw : w ∈ AddSubgroup.zmultiples (u ^ p * v ^ q)) :
    ((p * k + q * l : ℝ) : WithTop ℝ) ≤ ω w := by
  refine le_trans ?_ (le_apply_of_mem_zmultiples ω hw)
  rw [ω.map_mul, ω.map_pow, ω.map_pow, ← nsmul_eq_mul, ← nsmul_eq_mul, WithTop.coe_add,
    WithTop.coe_nsmul, WithTop.coe_nsmul]
  gcongr

/-- The value `ω c` of an element `x_γ(c)` of the root subgroup of `γ`. Outside the root subgroup it
is not meaningful. -/
private noncomputable def rootValue (γ : Fin t.numRoots) (g : D.points K) : WithTop ℝ :=
  ω (Function.invFun (D.rootSubgroupPoints γ K) g).toAdd

private theorem rootValue_rootSubgroupPoints (γ : Fin t.numRoots) (a : Multiplicative K) :
    D.rootValue ω γ (D.rootSubgroupPoints γ K a) = ω a.toAdd := by
  rw [rootValue, Function.leftInverse_invFun (D.rootSubgroupPoints_injective γ K)]

/-- Conjugation by an element of `T n_γ(1)` changes the values on the root subgroup of `-γ` by a
constant. -/
private theorem exists_rootValue_eq_add {γ δ : Fin t.numRoots} {m : D.points K}
    (hm : m ∈ MulOpposite.op (D.weylElement γ K 1) • ((D.torusPoints K).range : Set (D.points K)))
    (hδ : (t.simplyConnectedRootDatum ht).reflectionPerm γ δ = γ) :
    ∃ c : ℝ, ∀ a : Multiplicative K, D.rootValue ω δ (D.rootSubgroupPoints δ K a) =
      D.rootValue ω γ (m * D.rootSubgroupPoints δ K a * m⁻¹) + c := by
  obtain ⟨x, hx⟩ := D.exists_unit_conj_rootSubgroupPoints_of_mem_op_smul hm δ
  rw [hδ] at hx
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ω.ne_top_iff.mpr x.ne_zero)
  refine ⟨-r, fun a ↦ ?_⟩
  rw [← ofAdd_toAdd a, hx, rootValue_rootSubgroupPoints, rootValue_rootSubgroupPoints, toAdd_ofAdd,
    toAdd_ofAdd, ω.map_mul, ← hr, add_right_comm, ← WithTop.coe_add, add_neg_cancel,
    WithTop.coe_zero, zero_add]

section Valuation

variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem exists_eq_rootSubgroupPoints {γ : Fin t.numRoots} {g : D.points K}
    (hg : g ∈ (D.bruhatTitsRootDatum K R).U γ) : ∃ a, g = D.rootSubgroupPoints γ K a := by
  rw [bruhatTitsRootDatum_U] at hg
  exact hg.imp fun _ ↦ Eq.symm

/-- `x_{-γ}(-c⁻¹) x_γ(c) x_{-γ}(-c⁻¹)` is the Weyl element `n_{-γ}(-c⁻¹)`, which lies in the
reflection coset of `γ`. -/
private theorem mul_mul_mem_reflectionCoset {γ δ : Fin t.numRoots}
    (hδ : (t.simplyConnectedRootDatum ht).reflectionPerm γ γ = δ) {c : K} (hc : c ≠ 0) :
    D.rootSubgroupPoints δ K (ofAdd (-c⁻¹)) * D.rootSubgroupPoints γ K (ofAdd c) *
        D.rootSubgroupPoints δ K (ofAdd (-c⁻¹)) ∈
      (D.bruhatTitsRootDatum K R).reflectionCoset γ := by
  have hγ : (t.simplyConnectedRootDatum ht).reflectionPerm δ δ = γ := by
    rw [← hδ, RootPairing.reflectionPerm_reflectionPerm_self]
  have hcoset : (D.bruhatTitsRootDatum K R).reflectionCoset δ =
      (D.bruhatTitsRootDatum K R).reflectionCoset γ := by
    rw [← (D.bruhatTitsRootDatum K R).reflectionCoset_reflectionPerm_self γ,
      reflectionPerm_rootPairingBaseChange, hδ]
  have h := D.weylElement_mem_op_smul δ (-(Units.mk0 c hc)⁻¹)
  rw [← D.bruhatTitsRootDatum_reflectionCoset K R, hcoset, weylElement_def, hγ] at h
  simpa using h

/-- The estimate (V5): if `x_{-γ}(d) x_γ(c) x_{-γ}(e)` lies in the reflection coset of `γ`, then
`d = -c⁻¹`, so `x_{-γ}(d)` has value `-ω c`. -/
private theorem rootValue_eq_neg {γ δ : Fin t.numRoots}
    (hδ : (t.rootPairingOver ht R).reflectionPerm γ γ = δ) {u u' u'' : D.points K}
    (hu : u ∈ (D.bruhatTitsRootDatum K R).U γ) (hu' : u' ∈ (D.bruhatTitsRootDatum K R).U δ)
    (hu'' : u'' ∈ (D.bruhatTitsRootDatum K R).U δ)
    (h : u' * u * u'' ∈ (D.bruhatTitsRootDatum K R).reflectionCoset γ) :
    D.rootValue ω δ u' = -D.rootValue ω γ u := by
  have hmem (a : Multiplicative K) :
      D.rootSubgroupPoints δ K a ∈ (D.bruhatTitsRootDatum K R).U δ := by simp
  obtain ⟨c, rfl⟩ := D.exists_eq_rootSubgroupPoints R hu
  subst hδ
  have hc0 : c.toAdd ≠ 0 := fun hc ↦
    (D.bruhatTitsRootDatum K R).ne_one_of_mul_mul_mem_reflectionCoset hu' hu'' h
      (by simp [toAdd_eq_zero.mp hc])
  rw [(D.bruhatTitsRootDatum K R).eq_of_mul_mul_mem_reflectionCoset hu' hu'' (hmem _) (hmem _) h
    (D.mul_mul_mem_reflectionCoset R (c := c.toAdd)
      (by rw [reflectionPerm_rootPairingBaseChange]) hc0),
    rootValue_rootSubgroupPoints, rootValue_rootSubgroupPoints, toAdd_ofAdd, ω.map_neg, ω.map_inv]

/-! ### The valuation -/

/-- **The Chevalley valuation of the root datum of a Chevalley group** ([Bruhat–Tits I], 6.2.3): for
a nontrivial real valuation `ω` of the field `K`, the root element `x_γ(c)` has value `ω c`. -/
noncomputable def bruhatTitsValuation (hω : ∃ x : K, x ≠ 0 ∧ ω x ≠ 0) :
    BruhatTits.Valuation (D.bruhatTitsRootDatum K R) where
  toFun γ u := D.rootValue ω γ u
  three_le_encard_range γ := by
    obtain ⟨x, hx0, hx⟩ := hω
    have he (c : K) : ω c ∈ Set.range fun u : (D.bruhatTitsRootDatum K R).U γ ↦
        D.rootValue ω γ u :=
      ⟨⟨D.rootSubgroupPoints γ K (ofAdd c), by simp⟩, D.rootValue_rootSubgroupPoints ω γ _⟩
    refine (Set.encard_eq_three.mpr ⟨ω 0, ω 1, ω x, ?_, ?_, ?_, rfl⟩).symm.le.trans
      (Set.encard_le_encard (Set.insert_subset (he 0) (Set.pair_subset (he 1) (he x))))
    · simp
    · rwa [ω.map_zero, ne_comm, Ne, ω.top_iff]
    · rwa [ω.map_one, ne_comm]
  min_le_apply_mul γ u v := by
    obtain ⟨a, ha⟩ := D.exists_eq_rootSubgroupPoints R u.property
    obtain ⟨b, hb⟩ := D.exists_eq_rootSubgroupPoints R v.property
    rw [Subgroup.coe_mul, ha, hb, ← map_mul]
    simp only [rootValue_rootSubgroupPoints, toAdd_mul]
    exact ω.map_add _ _
  apply_le_apply_inv γ u := by
    obtain ⟨a, ha⟩ := D.exists_eq_rootSubgroupPoints R u.property
    rw [Subgroup.coe_inv, ha, ← map_inv, rootValue_rootSubgroupPoints,
      rootValue_rootSubgroupPoints, toAdd_inv, ω.map_neg]
  apply_eq_top_iff γ u := by
    obtain ⟨a, ha⟩ := D.exists_eq_rootSubgroupPoints R u.property
    rw [← OneMemClass.coe_eq_one, ha, rootValue_rootSubgroupPoints, ω.top_iff,
      rootSubgroupPoints_eq_one_iff, toAdd_eq_zero]
  exists_apply_eq_apply_conj_add γ m hm := by
    rw [bruhatTitsRootDatum_reflectionCoset] at hm
    obtain ⟨c, hc⟩ := D.exists_rootValue_eq_add ω hm
      (δ := (t.rootPairingOver ht R).reflectionPerm γ γ) (by simp)
    refine ⟨c, fun u _ ↦ ?_⟩
    obtain ⟨a, ha⟩ := D.exists_eq_rootSubgroupPoints R u.property
    simpa only [ha] using hc a
  commutator_mem i j hij k l u v hu hv := by
    obtain ⟨a, ha⟩ := D.exists_eq_rootSubgroupPoints R u.property
    obtain ⟨b, hb⟩ := D.exists_eq_rootSubgroupPoints R v.property
    rw [ha, rootValue_rootSubgroupPoints] at hu
    rw [hb, rootValue_rootSubgroupPoints] at hv
    rw [ha, hb]
    refine D.commutatorElement_rootSubgroupPoints_mem (u := a.toAdd) (v := b.toAdd)
      (t.root_add_root_ne_zero_of_rootPairingOver_ne_neg_smul ht R hij) fun δ p q hp hq hδ w hw ↦ ?_
    refine Subgroup.subset_closure ⟨δ, p, q, hp, hq,
      (t.root_rootPairingOver_eq_nsmul_add_nsmul_iff ht R i j δ p q).mpr hδ, by simp, ?_⟩
    rw [rootValue_rootSubgroupPoints]
    exact coe_le_apply_of_mem_zmultiples ω hu hv hw
  apply_eq_two_smul i j h := absurd h (t.root_rootPairingOver_ne_two_smul ht R i j)
  apply_reflectionPerm_left_eq_neg_of_mul_mul_mem_reflectionCoset _ u u' u'' h :=
    D.rootValue_eq_neg ω R rfl u.property u'.property u''.property h

variable (hω : ∃ x : K, x ≠ 0 ∧ ω x ≠ 0)

/-- The Chevalley valuation gives the root element `x_γ(c)` the value `ω c`. -/
@[simp]
theorem bruhatTitsValuation_apply {γ : Fin t.numRoots} (a : Multiplicative K)
    (h : D.rootSubgroupPoints γ K a ∈ (D.bruhatTitsRootDatum K R).U γ) :
    D.bruhatTitsValuation ω R hω γ ⟨D.rootSubgroupPoints γ K a, h⟩ = ω a.toAdd :=
  D.rootValue_rootSubgroupPoints ω γ a

/-- A root element `x_γ(c)` lies in the filtration subgroup of level `r` exactly when
`r ≤ ω c`. -/
theorem rootSubgroupPoints_mem_filtration_bruhatTitsValuation_iff {γ : Fin t.numRoots}
    {a : Multiplicative K} {r : ℝ} :
    D.rootSubgroupPoints γ K a ∈ (D.bruhatTitsValuation ω R hω).filtration γ r ↔
      (r : WithTop ℝ) ≤ ω a.toAdd := by
  simp

/-- The filtration subgroup of level `r` of the root subgroup of `γ` consists of the root elements
`x_γ(c)` with `r ≤ ω c`. -/
theorem mem_filtration_bruhatTitsValuation_iff {γ : Fin t.numRoots} {r : ℝ} {g : D.points K} :
    g ∈ (D.bruhatTitsValuation ω R hω).filtration γ r ↔
      ∃ c : K, (r : WithTop ℝ) ≤ ω c ∧ D.rootSubgroupPoints γ K (ofAdd c) = g := by
  constructor
  · intro hg
    obtain ⟨a, rfl⟩ := D.exists_eq_rootSubgroupPoints R
      ((D.bruhatTitsValuation ω R hω).filtration_le_U γ r hg)
    exact ⟨a.toAdd, (D.rootSubgroupPoints_mem_filtration_bruhatTitsValuation_iff ω R hω).mp hg, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact (D.rootSubgroupPoints_mem_filtration_bruhatTitsValuation_iff ω R hω).mpr hc

/-- Every value set of the Chevalley valuation is the value set `ω (Kˣ)` of `ω`. -/
@[simp]
theorem valueSet_bruhatTitsValuation (γ : Fin t.numRoots) :
    (D.bruhatTitsValuation ω R hω).valueSet γ = {r : ℝ | ∃ x : K, x ≠ 0 ∧ ω x = r} := by
  ext r
  rw [BruhatTits.Valuation.mem_valueSet_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, hu⟩
    obtain ⟨a, rfl⟩ := D.exists_eq_rootSubgroupPoints R hg
    rw [bruhatTitsValuation_apply] at hu
    exact ⟨_, ω.ne_top_iff.mp (hu ▸ WithTop.coe_ne_top), hu⟩
  · rintro ⟨x, -, hx⟩
    exact ⟨⟨D.rootSubgroupPoints γ K (ofAdd x), by simp⟩, by simpa using hx⟩

end Valuation

end TauCeti.DynkinType.ChevalleyDatum
