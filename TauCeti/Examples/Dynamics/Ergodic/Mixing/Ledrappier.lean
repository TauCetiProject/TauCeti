/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Dynamics.Ergodic.Action.Mixing.Order
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Ledrappier's shift is not mixing of order two

Ledrappier's subgroup `TauCeti.Examples.Ledrappier.ledrappier` consists of the configurations
`x : ℤ × ℤ → ZMod 2` with `x (a, b) + x (a + 1, b) + x (a, b + 1) = 0` for all `a`, `b`. It is a
closed subgroup of the compact group `ℤ × ℤ → ZMod 2`, hence a compact group, and `ℤ × ℤ` acts on
it by translation, `(v +ᵥ x) p = x (p - v)`. Equip it with its Haar probability measure `μ`
(`TauCeti.Examples.Ledrappier.haar`), which every translation preserves, being a continuous additive
automorphism (`TauCeti.Examples.Ledrappier.instVAddInvariantMeasureHaar`).

In characteristic `2` the defining relation propagates to
`x (a, b + 2 ^ n) = x (a, b) + x (a + 2 ^ n, b)` (`TauCeti.Examples.Ledrappier.apply_add_two_pow`),
so the three coordinates at `(0, 0)`, `(2 ^ n, 0)` and `(0, 2 ^ n)` always sum to `0`. The first
two coordinates are uniformly distributed on `ZMod 2 × ZMod 2` under `μ`: the map to them is a
surjective continuous homomorphism, so it carries `μ` to an invariant probability on a group of
four elements. So the set `A` where the coordinate at the origin vanishes has measure `1 / 2`,
while its translates by `(0, 0)`, `(2 ^ n, 0)` and `(0, 2 ^ n)` meet in measure `1 / 4`, not
`(1 / 2) ^ 3 = 1 / 8`. These translations escape every compact set relative to each other, so the
action is not mixing of order `2` (`TauCeti.Examples.Ledrappier.not_isMixingOfOrderVAdd_two`).
That the action is mixing of order `1`, which makes the orders distinct conditions, is not proved
here.

## References

* F. Ledrappier, *Un champ markovien peut être d'entropie nulle et mélangeant*,
  C. R. Acad. Sci. Paris Sér. A 287 (1978), 561–563.
* K. Schmidt, *Dynamical Systems of Algebraic Origin*, Progress in Mathematics 128,
  Birkhäuser, 1995.
-/

public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped Pointwise

namespace TauCeti.Examples.Ledrappier

/-- **Ledrappier's subgroup**: the configurations `x : ℤ × ℤ → ZMod 2` with
`x (a, b) + x (a + 1, b) + x (a, b + 1) = 0` for all `a`, `b`. -/
def ledrappier : AddSubgroup (ℤ × ℤ → ZMod 2) where
  carrier := {x | ∀ a b : ℤ, x (a, b) + x (a + 1, b) + x (a, b + 1) = 0}
  add_mem' {x y} hx hy a b := by
    simp only [Pi.add_apply]
    linear_combination hx a b + hy a b
  zero_mem' a b := by simp
  neg_mem' {x} hx a b := by
    simp only [Pi.neg_apply]
    linear_combination -hx a b

/-- Membership in Ledrappier's subgroup is the defining relation. -/
@[simp]
theorem mem_ledrappier {x : ℤ × ℤ → ZMod 2} :
    x ∈ ledrappier ↔ ∀ a b : ℤ, x (a, b) + x (a + 1, b) + x (a, b + 1) = 0 :=
  Iff.rfl

/-- Ledrappier's subgroup is closed: it is cut out by continuous equations in a discrete group. -/
theorem isClosed_ledrappier : IsClosed (ledrappier : Set (ℤ × ℤ → ZMod 2)) := by
  have : (ledrappier : Set (ℤ × ℤ → ZMod 2)) =
      ⋂ a : ℤ, ⋂ b : ℤ, {x | x (a, b) + x (a + 1, b) + x (a, b + 1) = 0} := by
    ext x
    simp [mem_ledrappier]
  rw [this]
  exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_eq (by fun_prop) (by fun_prop)

/-- Ledrappier's subgroup is compact, as a closed subset of the compact group
`ℤ × ℤ → ZMod 2`. -/
instance instCompactSpace : CompactSpace ledrappier :=
  isCompact_iff_compactSpace.1 isClosed_ledrappier.isCompact

/-- **Propagation in characteristic `2`.** In Ledrappier's subgroup,
`x (a, b + 2 ^ n) = x (a, b) + x (a + 2 ^ n, b)`. -/
theorem apply_add_two_pow (x : ledrappier) (n : ℕ) (a b : ℤ) :
    x.val (a, b + 2 ^ n) = x.val (a, b) + x.val (a + 2 ^ n, b) := by
  induction n generalizing a b with
  | zero =>
    have h := mem_ledrappier.1 x.property a b
    rw [pow_zero]
    linear_combination h - CharTwo.add_self_eq_zero (x.val (a, b)) -
      CharTwo.add_self_eq_zero (x.val (a + 1, b))
  | succ n ih =>
    have e : (2 : ℤ) ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    rw [e, ← add_assoc, ih a (b + 2 ^ n), ih a b, ih (a + 2 ^ n) b, add_assoc a]
    linear_combination CharTwo.add_self_eq_zero (x.val (a + 2 ^ n, b))

/-- The coordinates at `(0, 0)`, `(2 ^ n, 0)` and `(0, 2 ^ n)` of a point of Ledrappier's subgroup
sum to `0`. -/
theorem apply_zero_add_apply_add_apply (x : ledrappier) (n : ℕ) :
    x.val (0, 0) + x.val (2 ^ n, 0) + x.val (0, 2 ^ n) = 0 := by
  have h := apply_add_two_pow x n 0 0
  simp only [zero_add] at h
  linear_combination h + CharTwo.add_self_eq_zero (x.val (0, 0)) +
    CharTwo.add_self_eq_zero (x.val (2 ^ n, 0))

/-! ### The translation action -/

/-- `ℤ × ℤ` acts on Ledrappier's subgroup by translation, `(v +ᵥ x) p = x (p - v)`. -/
instance instAddAction : AddAction (ℤ × ℤ) ledrappier where
  vadd v x := ⟨fun p ↦ x.val (p - v), by
    obtain ⟨v₁, v₂⟩ := v
    rw [mem_ledrappier]
    intro a b
    have h := mem_ledrappier.1 x.property (a - v₁) (b - v₂)
    simp only [Prod.mk_sub_mk]
    rwa [show a + 1 - v₁ = a - v₁ + 1 by ring, show b + 1 - v₂ = b - v₂ + 1 by ring]⟩
  zero_vadd x := Subtype.ext <| funext fun p ↦ congrArg x.val (sub_zero p)
  add_vadd v w x := Subtype.ext <| funext fun p ↦ congrArg x.val (sub_sub p v w).symm

/-- The translate `v +ᵥ x` reads `x` at `p - v`. -/
@[simp]
theorem coe_vadd_apply (v : ℤ × ℤ) (x : ledrappier) (p : ℤ × ℤ) :
    (v +ᵥ x).val p = x.val (p - v) :=
  (rfl)

/-- Each translation is continuous on Ledrappier's subgroup. -/
instance instContinuousConstVAdd : ContinuousConstVAdd (ℤ × ℤ) ledrappier :=
  ⟨fun v ↦ continuous_induced_rng.2 <| continuous_pi fun p ↦ by
    simpa only [Function.comp_def, coe_vadd_apply] using
      (continuous_apply (p - v)).comp continuous_subtypeVal⟩

/-! ### The Haar measure and the law of two coordinates -/

/-- The Haar probability measure on Ledrappier's subgroup. -/
noncomputable def haar : Measure ledrappier :=
  Measure.addHaarMeasure (⊤ : PositiveCompacts ledrappier)

/-- The Haar measure of the compact group `ledrappier` is normalized to total mass `1`. -/
instance instIsProbabilityMeasureHaar : IsProbabilityMeasure haar :=
  ⟨by
    unfold haar
    simpa using Measure.addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts ledrappier))⟩

/-- The Haar measure is a Haar measure: translation invariant and finite on compact sets. -/
instance instIsAddHaarMeasureHaar : haar.IsAddHaarMeasure := by
  unfold haar
  infer_instance

/-- Translation by `v` as a continuous additive automorphism of Ledrappier's subgroup. -/
def translate (v : ℤ × ℤ) : ledrappier ≃ₜ+ ledrappier where
  toFun x := v +ᵥ x
  invFun x := -v +ᵥ x
  left_inv := neg_vadd_vadd v
  right_inv := vadd_neg_vadd v
  map_add' x y := Subtype.ext <| funext fun p ↦ by simp
  continuous_toFun := continuous_const_vadd v
  continuous_invFun := continuous_const_vadd (-v)

/-- `translate v` is translation by `v`. -/
@[simp]
theorem translate_apply (v : ℤ × ℤ) (x : ledrappier) : translate v x = v +ᵥ x :=
  (rfl)

/-- The inverse of `translate v` is translation by `-v`. -/
@[simp]
theorem translate_symm_apply (v : ℤ × ℤ) (x : ledrappier) : (translate v).symm x = -v +ᵥ x :=
  (rfl)

/-- The Haar measure is invariant under the translation action of `ℤ × ℤ`. -/
instance instVAddInvariantMeasureHaar : VAddInvariantMeasure (ℤ × ℤ) ledrappier haar :=
  ⟨fun v s hs ↦ by
    -- `translate v` carries the Haar probability measure to a Haar probability measure.
    have hmap : haar.map (translate v) = haar :=
      Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _
    have hmeas : Measurable (translate v) := (translate v).continuous.measurable
    have h := congrArg (· s) hmap
    rw [Measure.map_apply hmeas hs] at h
    exact h⟩

/-- The coordinates at `(0, 0)` and `(2 ^ n, 0)`, as an additive homomorphism. -/
def coordPair (n : ℕ) : ledrappier →+ ZMod 2 × ZMod 2 :=
  ((Pi.evalAddMonoidHom (fun _ ↦ ZMod 2) (0, 0)).prod
    (Pi.evalAddMonoidHom (fun _ ↦ ZMod 2) (2 ^ n, 0))).comp ledrappier.subtype

/-- `coordPair n` reads the coordinates at `(0, 0)` and `(2 ^ n, 0)`. -/
@[simp]
theorem coordPair_apply (n : ℕ) (x : ledrappier) :
    coordPair n x = (x.val (0, 0), x.val (2 ^ n, 0)) :=
  (rfl)

/-- The pair of coordinates is continuous. -/
theorem continuous_coordPair (n : ℕ) : Continuous (coordPair n) :=
  ((continuous_apply _).comp continuous_subtypeVal).prodMk
    ((continuous_apply _).comp continuous_subtypeVal)

/-- The `3`-periodic point `x (a, b) = φ (a + 2 b)` of Ledrappier's subgroup that vanishes exactly
where `a + 2 b ≡ c` modulo `3`. -/
private def periodic (c : ZMod 3) : ledrappier :=
  ⟨fun p ↦ if ((p.1 + 2 * p.2 : ℤ) : ZMod 3) = c then 0 else 1, fun a b ↦ by
    have h1 : ((a + 1 + 2 * b : ℤ) : ZMod 3) = ((a + 2 * b : ℤ) : ZMod 3) + 1 := by
      push_cast; ring
    have h2 : ((a + 2 * (b + 1) : ℤ) : ZMod 3) = ((a + 2 * b : ℤ) : ZMod 3) + 2 := by
      push_cast; ring
    simp only [h1, h2]
    generalize ((a + 2 * b : ℤ) : ZMod 3) = t
    revert t c
    decide⟩

private theorem coordPair_periodic (n : ℕ) (c : ZMod 3) :
    coordPair n (periodic c) =
      (if (0 : ZMod 3) = c then 0 else 1, if ((2 ^ n : ℤ) : ZMod 3) = c then 0 else 1) := by
  simp [coordPair_apply, periodic]

/-- **Every pair of values occurs.** The coordinates at `(0, 0)` and `(2 ^ n, 0)` of points of
Ledrappier's subgroup take every value in `ZMod 2 × ZMod 2`, already on the `3`-periodic points. -/
theorem coordPair_surjective (n : ℕ) : Function.Surjective (coordPair n) := by
  have hr : (2 : ZMod 3) ^ n ≠ 0 :=
    ((isUnit_iff_exists_inv.2 ⟨2, by decide⟩ : IsUnit (2 : ZMod 3)).pow n).ne_zero
  -- The periodic points vanishing at `2 ^ n` and at `0` give `(1, 0)` and `(0, 1)`.
  have e₁ : coordPair n (periodic ((2 ^ n : ℤ) : ZMod 3)) = (1, 0) := by
    rw [coordPair_periodic]
    simp [Ne.symm hr]
  have e₂ : coordPair n (periodic 0) = (0, 1) := by
    rw [coordPair_periodic]
    simp [hr]
  rintro ⟨s, t⟩
  refine ⟨s.val • periodic ((2 ^ n : ℤ) : ZMod 3) + t.val • periodic 0, ?_⟩
  rw [map_add, map_nsmul, map_nsmul, e₁, e₂]
  revert s t
  decide

/-- **The two coordinates are uniformly distributed.** Under the Haar measure, the pair of
coordinates at `(0, 0)` and `(2 ^ n, 0)` takes each value with probability `1 / 4`. -/
theorem haar_coordPair_preimage_singleton (n : ℕ) (q : ZMod 2 × ZMod 2) :
    haar (coordPair n ⁻¹' {q}) = 4⁻¹ := by
  set ν := haar.map (coordPair n)
  have hm : Measurable (coordPair n) := (continuous_coordPair n).measurable
  have : ν.IsAddLeftInvariant :=
    isAddLeftInvariant_map (coordPair n).toAddHom hm (coordPair_surjective n)
  have : IsProbabilityMeasure ν := inferInstance
  -- By invariance all four singletons have the same measure, and they sum to `1`.
  have hq (q : ZMod 2 × ZMod 2) : ν {q} = ν {0} := by
    rw [← measure_preimage_add ν q {q}]
    congr 1
    ext p
    simp
  have hsum : ∑ q : ZMod 2 × ZMod 2, ν {q} = 1 := by
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  simp only [hq, Finset.sum_const, Finset.card_univ] at hsum
  rw [← Measure.map_apply hm (measurableSet_singleton q), hq]
  have hcard : Fintype.card (ZMod 2 × ZMod 2) = 4 := by simp [Fintype.card_prod, ZMod.card]
  rw [hcard, nsmul_eq_mul] at hsum
  push_cast at hsum
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hsum)

/-- Under the Haar measure, the pair of coordinates at `(0, 0)` and `(2 ^ n, 0)` takes each value
with probability `1 / 4`, as a real number. -/
theorem measureReal_coordPair_preimage_singleton (n : ℕ) (q : ZMod 2 × ZMod 2) :
    haar.real (coordPair n ⁻¹' {q}) = 1 / 4 := by
  rw [measureReal_def, haar_coordPair_preimage_singleton]
  norm_num

/-! ### Failure of mixing of order two -/

/-- The set of points of Ledrappier's subgroup whose coordinate at the origin vanishes. -/
private def originZero : Set ledrappier := {x | x.val (0, 0) = 0}

/-- Membership in `originZero` is the vanishing of the coordinate at the origin. -/
private theorem mem_originZero {x : ledrappier} : x ∈ originZero ↔ x.val (0, 0) = 0 :=
  Iff.rfl

/-- `originZero` is measurable. -/
private theorem measurableSet_originZero : MeasurableSet originZero :=
  (measurable_pi_apply (0, 0)).comp measurable_subtypeVal (measurableSet_singleton 0)

/-- The translate of `originZero` by `v` is the set where the coordinate at `v` vanishes. -/
private theorem vadd_originZero (v : ℤ × ℤ) : v +ᵥ originZero = {x | x.val v = 0} := by
  ext y
  rw [mem_vadd_set_iff_neg_vadd_mem, mem_originZero, coe_vadd_apply, mem_ofPred_eq,
    show ((0, 0) : ℤ × ℤ) - -v = v by ext <;> simp]

/-- The configuration `(0, 0)`, `(2 ^ n, 0)`, `(0, 2 ^ n)` of three translations. -/
private def config (n : ℕ) : Fin 3 → ℤ × ℤ :=
  ![(0, 0), (2 ^ n, 0), (0, 2 ^ n)]

/-- The three translates of `originZero` by `config n` meet where the coordinates at `(0, 0)` and
`(2 ^ n, 0)` vanish: the third coordinate is then `0` as well. -/
private theorem iInter_vadd_originZero (n : ℕ) :
    ⋂ i, config n i +ᵥ originZero = coordPair n ⁻¹' {(0, 0)} := by
  ext y
  have h := apply_zero_add_apply_add_apply y n
  suffices y.val (0, 0) = 0 ∧ y.val (2 ^ n, 0) = 0 ∧ y.val (0, 2 ^ n) = 0 ↔
      y.val (0, 0) = 0 ∧ y.val (2 ^ n, 0) = 0 by
    simpa [config, vadd_originZero, Fin.forall_fin_succ]
  exact ⟨fun h' ↦ ⟨h'.1, h'.2.1⟩, fun h' ↦ ⟨h'.1, h'.2, by simpa [h'.1, h'.2] using h⟩⟩

/-- Under the Haar measure, the three translates of `originZero` by `config n` meet in measure
`1 / 4`. -/
private theorem measureReal_iInter_vadd_originZero (n : ℕ) :
    haar.real (⋂ i, config n i +ᵥ originZero) = 1 / 4 := by
  rw [iInter_vadd_originZero, measureReal_coordPair_preimage_singleton]

/-- Under the Haar measure, the coordinate at the origin vanishes with probability `1 / 2`. -/
private theorem measureReal_originZero : haar.real originZero = 1 / 2 := by
  have h : originZero = coordPair 0 ⁻¹' {(0, 0)} ∪ coordPair 0 ⁻¹' {(0, 1)} := by
    ext y
    simp only [mem_originZero, mem_union, mem_preimage, mem_singleton_iff,
      coordPair_apply, Prod.mk.injEq]
    generalize y.val (0, 0) = s
    generalize y.val (2 ^ 0, 0) = t
    revert s t
    decide
  have hm : Measurable (coordPair 0) := (continuous_coordPair 0).measurable
  rw [h, measureReal_union (Disjoint.preimage _ (by simp))
      (hm (measurableSet_singleton _)), measureReal_coordPair_preimage_singleton,
    measureReal_coordPair_preimage_singleton]
  norm_num

/-- The configurations `config n` spread out: all their relative displacements escape every finite
set of `ℤ × ℤ`. -/
private theorem tendsto_config : Tendsto config atTop (addMixingConfigurations (ℤ × ℤ) 2) := by
  rw [tendsto_addMixingConfigurations_iff]
  intro i j hij
  rw [cocompact_eq_cofinite, ← Nat.cofinite_eq_atTop]
  refine Function.Injective.tendsto_cofinite fun m n hmn ↦ ?_
  fin_cases i <;> fin_cases j <;> simp_all [config]

/-- **Ledrappier's shift is not mixing of order two.** Under the Haar measure, the translation
action of `ℤ × ℤ` on Ledrappier's subgroup is not mixing of order `2`: the translates by `(0, 0)`,
`(2 ^ n, 0)` and `(0, 2 ^ n)` of the set where the coordinate at the origin vanishes, of measure
`1 / 2` each, meet in measure `1 / 4`, not `1 / 8`. -/
theorem not_isMixingOfOrderVAdd_two : ¬ IsMixingOfOrderVAdd (ℤ × ℤ) ledrappier haar 2 := by
  intro h
  have key := (h.tendsto (A := fun _ ↦ originZero) fun _ ↦ measurableSet_originZero).comp
    tendsto_config
  have := tendsto_nhds_unique tendsto_const_nhds
    (key.congr fun n ↦ measureReal_iInter_vadd_originZero n)
  simp only [measureReal_originZero, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  norm_num at this

end TauCeti.Examples.Ledrappier
