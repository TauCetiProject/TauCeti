/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Cup.Length
import Mathlib.Topology.Covering.FundamentalGroupCircle
import TauCeti.Topology.Circle.AddCircle

/-!
# The angle class of a map to the circle

Let `p > 0` and let `f : X → ℝ / pℤ` be a continuous map from a topological space to the circle
`AddCircle p`. For two points `x₀, x₁` the difference `f(x₁) - f(x₀)` has a unique representative
in `[-p/2, p/2)`. These representatives form an Alexander–Spanier `1`-cochain with real
coefficients,

`(x₀, x₁) ↦ the representative of f(x₁) - f(x₀) in [-p/2, p/2)`

(`TauCeti.AlexanderSpanier.angleCochain f`). Near every point the values of `f` stay in a short
arc, where the representatives add up exactly, so its coboundary is locally zero. Its class is the
**angle class** `[f] ∈ H¹(X; ℝ)` (`TauCeti.AlexanderSpanier.angleClass R f`), which plays the role
of the pullback along `f` of the angle form `dθ` of the circle, with `θ` the coordinate on
`ℝ / pℤ`. It is natural in `X`
(`TauCeti.AlexanderSpanier.cohomologyMap_angleClass`) and additive in `f`
(`TauCeti.AlexanderSpanier.angleClass_add`).

The angle class detects whether `f` lifts to `ℝ`: it vanishes exactly when `f = (↑) ∘ g` for a
continuous `g : X → ℝ` (`TauCeti.AlexanderSpanier.angleClass_eq_zero_iff`). If the angle cocycle is
the coboundary of a `0`-cochain `ψ` modulo locally zero cochains, then near each point `x` the
function `ψ` differs from `ψ(x)` by the small representatives of `f - f(x)`; so `ψ` is continuous,
and `↑ψ - f` is locally constant and lifts to a locally constant function to `ℝ`. Conversely the
small differences of a continuous lift represent the angle cocycle near every point.

The identity of the circle does not lift: a lift would give the loop that winds once around the
circle the winding number `0` (`AddCircle.windingNumber_eq_div`). So the angle class of the circle
itself is nonzero (`TauCeti.AlexanderSpanier.angleClass_id_ne_zero`), the group `H¹(ℝ / pℤ; ℝ)` is
nontrivial, and the circle, like every space with a map to the circle that does not lift to `ℝ`,
has cup length at least one (`TauCeti.AlexanderSpanier.one_le_cupLength_addCircle`, from
`TauCeti.AlexanderSpanier.one_le_cupLength_of_ne_zero`). This is the input of the
cup-length bound `Flow.cupLength_add_one_le_encard`: a flow on a nonempty compact space carrying a
nonzero class of positive degree, such as the angle class of a map to the circle that does not lift
to `ℝ`, with a continuous function strictly decreasing along its nonconstant orbits, has at least
two rest points.

Conversely, the circle is the union of the two compact contractible arcs `[0, p/2]` and
`[p/2, p]`, so every product of two classes of positive degree vanishes
(`TauCeti.AlexanderSpanier.cupLength_add_one_le_of_contractibleSpace`). Hence the circle has cup
length at most one with any coefficients (`TauCeti.AlexanderSpanier.cupLength_addCircle_le_one`),
and exactly one with real coefficients (`TauCeti.AlexanderSpanier.cupLength_addCircle`). So the
bound for flows on the circle is two rest points, which the gradient flow of a height function
attains.

## Main definitions

* `TauCeti.AlexanderSpanier.angleCochain f`: the angle cocycle of a map `f` to `AddCircle p`,
  characterized by `TauCeti.AlexanderSpanier.angleCochain_eq_iff`.
* `TauCeti.AlexanderSpanier.angleClass R f`: its class in `H¹(X; ℝ)`, with `R`-module structure.

## Main results

* `TauCeti.AlexanderSpanier.cohomologyMap_angleClass`: naturality, `g^*[f] = [f ∘ g]`.
* `TauCeti.AlexanderSpanier.angleClass_add`, `TauCeti.AlexanderSpanier.angleClass_neg`,
  `TauCeti.AlexanderSpanier.angleClass_sub`: `[f + g] = [f] + [g]`, `[-f] = -[f]` and
  `[f - g] = [f] - [g]`.
* `TauCeti.AlexanderSpanier.angleClass_eq_zero_iff`: `[f] = 0` exactly when `f` has a continuous
  lift to `ℝ`.
* `TauCeti.AlexanderSpanier.angleClass_id_ne_zero`: the angle class of the circle is nonzero.
* `TauCeti.AlexanderSpanier.angleClass_ne_zero_of_comp_eq_id`: so is the angle class of every map
  to the circle with a continuous section.
* `TauCeti.AlexanderSpanier.nontrivial_cohomology_one_addCircle`: `H¹(ℝ / pℤ; ℝ) ≠ 0`.
* `TauCeti.AlexanderSpanier.one_le_cupLength_addCircle`: the circle has cup length at least one.
* `TauCeti.AlexanderSpanier.cupLength_addCircle_le_one`,
  `TauCeti.AlexanderSpanier.cupLength_addCircle`: it has cup length at most one, and exactly one
  with real coefficients.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw–Hill, 1966, Chapter 6, Sections 6.4 and 6.6.
* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

noncomputable section

open CategoryTheory Filter HomologicalComplex Set Topology

universe w u v

namespace TauCeti.AlexanderSpanier

variable {p : ℝ} [hp : Fact (0 < p)] {X : Type u} [TopologicalSpace X]

/-! ### Representatives in `[-p/2, p/2)` -/

omit hp in
/-- A real number of absolute value less than `p / 2` lies in `[-p/2, -p/2 + p)`. -/
private lemma mem_Ico_of_abs_lt {t : ℝ} (ht : |t| < p / 2) : t ∈ Ico (-(p / 2)) (-(p / 2) + p) :=
  ⟨(abs_lt.1 ht).1.le, by linarith [(abs_lt.1 ht).2]⟩

/-- The number `0` lies in `[-p/2, -p/2 + p)`. -/
private lemma zero_mem_Ico_half : (0 : ℝ) ∈ Ico (-(p / 2)) (-(p / 2) + p) :=
  mem_Ico_of_abs_lt (by simpa using hp.out)

/-- The representative in `[-p/2, p/2)` of `f(y) - f(x)` depends continuously on `y` at `x`. -/
private lemma continuousAt_equivIco_neg_half_sub (f : C(X, AddCircle p)) (x : X) :
    ContinuousAt (fun y ↦ (AddCircle.equivIco p (-(p / 2)) (f y - f x) : ℝ)) x :=
  AddCircle.continuousAt_equivIco_sub f.continuous.continuousAt <| by
    rw [AddCircle.coe_neg, neg_ne_zero]
    exact AddCircle.coe_half_period_ne_zero hp.out.ne'

/-! ### The angle cocycle -/

/-- The **angle cochain** of a map `f : X → AddCircle p`: the Alexander–Spanier `1`-cochain sending
a pair `(x₀, x₁)` to the representative in `[-p/2, p/2)` of `f(x₁) - f(x₀)`. -/
def angleCochain (f : C(X, AddCircle p)) (y : Fin 2 → X) : ℝ :=
  AddCircle.equivIco p (-(p / 2)) (f (y 1) - f (y 0))

/-- The angle cochain of `f` on `(x₀, x₁)` represents `f(x₁) - f(x₀)`. -/
@[simp]
theorem coe_angleCochain (f : C(X, AddCircle p)) (y : Fin 2 → X) :
    (angleCochain f y : AddCircle p) = f (y 1) - f (y 0) :=
  AddCircle.coe_equivIco

/-- The angle cochain takes values in `[-p/2, p/2)`. -/
theorem angleCochain_mem_Ico (f : C(X, AddCircle p)) (y : Fin 2 → X) :
    angleCochain f y ∈ Ico (-(p / 2)) (p / 2) := by
  have h := (AddCircle.equivIco p (-(p / 2)) (f (y 1) - f (y 0))).property
  rw [angleCochain]
  exact ⟨h.1, by linarith [h.2]⟩

/-- The angle cochain of `f` on `(x₀, x₁)` is the unique number in `[-p/2, p/2)` representing
`f(x₁) - f(x₀)`. -/
theorem angleCochain_eq_iff (f : C(X, AddCircle p)) {y : Fin 2 → X} {a : ℝ} :
    angleCochain f y = a ↔ a ∈ Ico (-(p / 2)) (p / 2) ∧ (a : AddCircle p) = f (y 1) - f (y 0) := by
  refine ⟨fun h ↦ h ▸ ⟨angleCochain_mem_Ico f y, coe_angleCochain f y⟩, fun ⟨ha, h⟩ ↦ ?_⟩
  rw [angleCochain, ← h, AddCircle.equivIco_coe_of_mem ⟨ha.1, by linarith [ha.2]⟩]

/-- The angle cochain of `f` on `(x₀, x₁)` equals each number of absolute value less than `p / 2`
representing `f(x₁) - f(x₀)`. -/
theorem angleCochain_eq_of_abs_lt (f : C(X, AddCircle p)) {y : Fin 2 → X} {a : ℝ}
    (ha : |a| < p / 2) (h : (a : AddCircle p) = f (y 1) - f (y 0)) : angleCochain f y = a :=
  (angleCochain_eq_iff f).2 ⟨⟨(abs_lt.1 ha).1.le, (abs_lt.1 ha).2⟩, h⟩

/-- The pullback along `g` of the angle cochain of `f` is the angle cochain of `f ∘ g`. -/
theorem angleCochain_comp {Y : Type*} [TopologicalSpace Y] (f : C(X, AddCircle p)) (g : C(Y, X)) :
    (fun y ↦ angleCochain f (g ∘ y)) = angleCochain (f.comp g) :=
  (rfl)

/-- Near every point the angle cochain is small: for `0 < ε ≤ p / 2`, every point has a
neighbourhood on whose pairs the angle cochain has absolute value less than `ε`. -/
theorem exists_mem_nhds_abs_angleCochain_lt (f : C(X, AddCircle p)) (x : X) {ε : ℝ}
    (hε : 0 < ε) (hεp : ε ≤ p / 2) :
    ∃ U ∈ 𝓝 x, ∀ y : Fin 2 → X, (∀ i, y i ∈ U) → |angleCochain f y| < ε := by
  set r : X → ℝ := fun z ↦ AddCircle.equivIco p (-(p / 2)) (f z - f x)
  have hr0 : r x = 0 := by
    simpa [r] using AddCircle.equivIco_coe_of_mem (zero_mem_Ico_half (p := p))
  have hU : r ⁻¹' Metric.ball 0 (ε / 2) ∈ 𝓝 x :=
    continuousAt_equivIco_neg_half_sub f x (hr0 ▸ Metric.ball_mem_nhds _ (half_pos hε))
  refine ⟨_, hU, fun y hy ↦ ?_⟩
  have h₀ : |r (y 0)| < ε / 2 := by simpa [Real.dist_eq] using hy 0
  have h₁ : |r (y 1)| < ε / 2 := by simpa [Real.dist_eq] using hy 1
  have hsub : |r (y 1) - r (y 0)| < ε := by
    calc |r (y 1) - r (y 0)| ≤ |r (y 1)| + |r (y 0)| := abs_sub _ _
      _ < ε := by linarith
  rwa [angleCochain_eq_of_abs_lt f (hsub.trans_le hεp) (by
    simp only [r, AddCircle.coe_sub, AddCircle.coe_equivIco]; abel)]

variable (R : Type w) [Ring R] [Module R ℝ]

/-- The angle cochain is a cocycle: its coboundary is locally zero. -/
theorem cochainComplex_d_cochainClass_angleCochain (f : C(X, AddCircle p)) :
    ((cochainComplex R X ℝ).d 1 2).hom (cochainClass R X ℝ 1 (angleCochain f)) = 0 := by
  rw [cochainComplex_d_cochainClass, cochainClass_eq_zero_iff, isLocallyZero_iff]
  intro x
  obtain ⟨U, hU, hφU⟩ := exists_mem_nhds_abs_angleCochain_lt f x
    (div_pos hp.out (by norm_num : (0 : ℝ) < 6)) (by linarith [hp.out])
  refine ⟨U, hU, fun y hy ↦ ?_⟩
  have h i : |angleCochain f (y ∘ Fin.succAbove i)| < p / 6 := hφU _ fun j ↦ hy _
  have habs : |∑ i : Fin (1 + 2), (-1 : ℤ) ^ (i : ℕ) • angleCochain f (y ∘ Fin.succAbove i)| <
      p / 2 := by
    calc _ ≤ ∑ i : Fin (1 + 2), |(-1 : ℤ) ^ (i : ℕ) • angleCochain f (y ∘ Fin.succAbove i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _i : Fin (1 + 2), p / 6 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
            simpa [abs_zsmul] using h i
      _ = p / 2 := by simp; ring
  refine (AddCircle.coe_eq_coe_iff_of_mem_Ico (mem_Ico_of_abs_lt habs) zero_mem_Ico_half).1 ?_
  have h21 : Fin.succAbove (2 : Fin (2 + 1)) 1 = 1 := rfl
  simp [Fin.sum_univ_succ, h21]

/-! ### The angle class -/

/-- The **angle class** `[f] ∈ H¹(X; ℝ)` of a map `f : X → AddCircle p`: the Alexander–Spanier class
of the angle cocycle `TauCeti.AlexanderSpanier.angleCochain f`. -/
def angleClass (f : C(X, AddCircle p)) : cohomology R X ℝ 1 :=
  ((cochainComplex R X ℝ).homologyπ 1).hom ((cochainComplex R X ℝ).moduleCatCyclesMk
    (cochainClass R X ℝ 1 (angleCochain f)) 2 (by simp)
    (cochainComplex_d_cochainClass_angleCochain R f))

/-- The angle class is the class of the angle cocycle. -/
theorem angleClass_def (f : C(X, AddCircle p)) :
    angleClass R f = ((cochainComplex R X ℝ).homologyπ 1).hom
      ((cochainComplex R X ℝ).moduleCatCyclesMk (cochainClass R X ℝ 1 (angleCochain f)) 2
        (by simp) (cochainComplex_d_cochainClass_angleCochain R f)) :=
  (rfl)

/-- **Naturality** of the angle class: the pullback of `[f]` along a continuous map `g` is the angle
class of `f ∘ g`. -/
@[simp]
theorem cohomologyMap_angleClass {Y : Type u} [TopologicalSpace Y] (g : C(Y, X))
    (f : C(X, AddCircle p)) :
    (cohomologyMap R ℝ g 1).hom (angleClass R f) = angleClass R (f.comp g) := by
  simp only [angleClass_def, cohomologyMap, homologyMap_homologyπ_moduleCatCyclesMk,
    cochainComplexMap_f_cochainClass, angleCochain_comp]

/-- The angle class is additive: `[f + g] = [f] + [g]`. -/
@[simp]
theorem angleClass_add (f g : C(X, AddCircle p)) :
    angleClass R (f + g) = angleClass R f + angleClass R g := by
  simp only [angleClass_def, ← map_add]
  congr 1
  apply (cochainComplex R X ℝ).moduleCat_iCycles_injective
  rw [map_add, iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk,
    ← map_add, cochainClass_eq_cochainClass_iff, isLocallyZero_iff]
  intro x
  have hε : (0 : ℝ) < p / 4 := by linarith [hp.out]
  obtain ⟨U, hU, hfU⟩ := exists_mem_nhds_abs_angleCochain_lt f x hε (by linarith [hp.out])
  obtain ⟨V, hV, hgV⟩ := exists_mem_nhds_abs_angleCochain_lt g x hε (by linarith [hp.out])
  refine ⟨U ∩ V, inter_mem hU hV, fun y hy ↦ ?_⟩
  have hf := hfU y fun i ↦ (hy i).1
  have hg := hgV y fun i ↦ (hy i).2
  rw [Pi.sub_apply, Pi.add_apply, sub_eq_zero]
  refine angleCochain_eq_of_abs_lt _ ((abs_add_le _ _).trans_lt (by linarith)) ?_
  simp only [AddCircle.coe_add, coe_angleCochain, ContinuousMap.add_apply]
  abel

/-- If the angle cochain of `f` agrees, up to a locally zero cochain, with the coboundary
`(x₀, x₁) ↦ ψ(x₁) - ψ(x₀)` of a function `ψ : X → ℝ`, then `f` has a continuous lift to `ℝ`. -/
private lemma exists_lift_of_isLocallyZero (f : C(X, AddCircle p)) (ψ : X → ℝ)
    (h : IsLocallyZero ((fun y : Fin 2 → X ↦ ψ (y 1) - ψ (y 0)) - angleCochain f)) :
    ∃ g : C(X, ℝ), ∀ x, (g x : AddCircle p) = f x := by
  have key (x : X) : ∀ᶠ z in 𝓝 x,
      ψ z = ψ x + (AddCircle.equivIco p (-(p / 2)) (f z - f x) : ℝ) := by
    obtain ⟨V, hV, hψV⟩ := isLocallyZero_iff.1 h x
    filter_upwards [hV] with z hz
    have h := hψV ![x, z] fun i ↦ by fin_cases i <;> simp [mem_of_mem_nhds hV, hz]
    simp only [Pi.sub_apply, angleCochain, Matrix.cons_val_one, Matrix.cons_val_zero,
      sub_eq_zero] at h
    linarith
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun x ↦
    (continuousAt_const.add (continuousAt_equivIco_neg_half_sub f x)).congr
      (by filter_upwards [key x] with z hz using hz.symm)
  have hlc : IsLocallyConstant fun z ↦ (ψ z : AddCircle p) - f z := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [key x] with z hz
    rw [hz, AddCircle.coe_add, AddCircle.coe_equivIco]
    abel
  refine ⟨⟨fun z ↦ ψ z - AddCircle.equivIco p 0 ((ψ z : AddCircle p) - f z),
    hψc.sub (hlc.comp _).continuous⟩, fun z ↦ ?_⟩
  simp

/-- The angle cochain of a map with a continuous lift `g` to `ℝ` agrees, up to a locally zero
cochain, with the coboundary `(x₀, x₁) ↦ g(x₁) - g(x₀)` of the lift. -/
private lemma isLocallyZero_sub_angleCochain (f : C(X, AddCircle p)) (g : C(X, ℝ))
    (hg : ∀ x, (g x : AddCircle p) = f x) :
    IsLocallyZero ((fun y : Fin 2 → X ↦ g (y 1) - g (y 0)) - angleCochain f) := by
  rw [isLocallyZero_iff]
  intro x
  have hε : (0 : ℝ) < p / 4 := by linarith [hp.out]
  refine ⟨g ⁻¹' Metric.ball (g x) (p / 4),
    g.continuous.continuousAt (Metric.ball_mem_nhds _ hε), fun y hy ↦ ?_⟩
  have h₀ : |g (y 0) - g x| < p / 4 := by simpa [Real.dist_eq] using hy 0
  have h₁ : |g (y 1) - g x| < p / 4 := by simpa [Real.dist_eq] using hy 1
  have habs : |g (y 1) - g (y 0)| < p / 2 := by
    calc |g (y 1) - g (y 0)| = |(g (y 1) - g x) - (g (y 0) - g x)| := by ring_nf
      _ ≤ |g (y 1) - g x| + |g (y 0) - g x| := abs_sub _ _
      _ < p / 2 := by linarith
  rw [Pi.sub_apply, angleCochain_eq_of_abs_lt f habs (by rw [AddCircle.coe_sub, hg, hg]),
    sub_self]

/-- The coboundary of the `0`-cochain class of `ψ : X → ℝ` is the angle cocycle of `f`, as a cycle,
exactly when `(x₀, x₁) ↦ ψ(x₁) - ψ(x₀)` agrees with the angle cochain of `f` up to a locally zero
cochain. -/
private lemma toCycles_eq_angleCocycle_iff (f : C(X, AddCircle p)) (ψ : X → ℝ) :
    ((cochainComplex R X ℝ).toCycles 0 1).hom (cochainClass R X ℝ 0 fun y ↦ ψ (y 0)) =
        (cochainComplex R X ℝ).moduleCatCyclesMk (cochainClass R X ℝ 1 (angleCochain f)) 2
          (by simp) (cochainComplex_d_cochainClass_angleCochain R f) ↔
      IsLocallyZero ((fun y : Fin 2 → X ↦ ψ (y 1) - ψ (y 0)) - angleCochain f) := by
  rw [← ((cochainComplex R X ℝ).moduleCat_iCycles_injective 1).eq_iff,
    moduleCat_iCycles_toCycles_apply, iCycles_moduleCatCyclesMk,
    cochainComplex_d_zero_cochainClass, cochainClass_eq_cochainClass_iff]

/-- **The angle class detects lifts.** The angle class of `f : X → AddCircle p` vanishes exactly
when `f` lifts along `ℝ → AddCircle p` to a continuous map `X → ℝ`. -/
theorem angleClass_eq_zero_iff (f : C(X, AddCircle p)) :
    angleClass R f = 0 ↔ ∃ g : C(X, ℝ), ∀ x, (g x : AddCircle p) = f x := by
  rw [angleClass_def, moduleCat_homologyπ_eq_zero_iff _ (m := 0) (by simp)]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨ψ', rfl⟩ := cochainClass_surjective (R := R) 0 c
    obtain ⟨ψ, rfl⟩ : ∃ ψ : X → ℝ, ψ' = fun y ↦ ψ (y 0) := ⟨fun x ↦ ψ' fun _ ↦ x,
      funext fun y ↦ congrArg ψ' (funext fun i ↦ by rw [Fin.fin_one_eq_zero i])⟩
    exact exists_lift_of_isLocallyZero f ψ ((toCycles_eq_angleCocycle_iff R f ψ).1 hc)
  · rintro ⟨g, hg⟩
    exact ⟨_, (toCycles_eq_angleCocycle_iff R f g).2 (isLocallyZero_sub_angleCochain f g hg)⟩

/-- The constant map to `0` has angle class zero. -/
@[simp]
theorem angleClass_zero : angleClass R (0 : C(X, AddCircle p)) = 0 :=
  (angleClass_eq_zero_iff R 0).2 ⟨0, fun _ ↦ by simp⟩

/-- The angle class of `-f` is `-[f]`. -/
@[simp]
theorem angleClass_neg (f : C(X, AddCircle p)) : angleClass R (-f) = -angleClass R f :=
  eq_neg_of_add_eq_zero_left (by rw [← angleClass_add, neg_add_cancel, angleClass_zero])

/-- The angle class is subtractive: `[f - g] = [f] - [g]`. -/
@[simp]
theorem angleClass_sub (f g : C(X, AddCircle p)) :
    angleClass R (f - g) = angleClass R f - angleClass R g := by
  rw [sub_eq_add_neg, angleClass_add, angleClass_neg, sub_eq_add_neg]

/-! ### The circle -/

/-- **The angle class of the circle is nonzero**: the identity of `AddCircle p` has nonzero angle
class. -/
theorem angleClass_id_ne_zero : angleClass R (ContinuousMap.id (AddCircle p)) ≠ 0 := by
  rw [Ne, angleClass_eq_zero_iff]
  rintro ⟨g, hg⟩
  have h := AddCircle.windingNumber_eq_div (AddCircle.zsmulLoop p 0 1)
    (g.comp (AddCircle.zsmulLoop p 0 1).toContinuousMap) (funext fun t ↦ hg _)
  simp [AddCircle.windingNumber_zsmulLoop] at h

/-- **A map to the circle with a continuous section has nonzero angle class.** If
`f : X → ℝ / pℤ` has a continuous right inverse `s`, for instance when `f` is a retraction of `X`
onto an embedded circle, then `[f] ≠ 0` in `H¹(X; ℝ)`: pulling `[f]` back along `s` gives the
nonzero class of the identity of the circle. -/
theorem angleClass_ne_zero_of_comp_eq_id {X : Type} [TopologicalSpace X] {f : C(X, AddCircle p)}
    {s : C(AddCircle p, X)} (h : f.comp s = ContinuousMap.id (AddCircle p)) :
    angleClass R f ≠ 0 := fun hf ↦ angleClass_id_ne_zero R <| by
  rw [← h, ← cohomologyMap_angleClass, hf, map_zero]

/-- **The first Alexander–Spanier cohomology of the circle is nonzero**: `H¹(ℝ / pℤ; ℝ) ≠ 0`. -/
theorem nontrivial_cohomology_one_addCircle : Nontrivial (cohomology R (AddCircle p) ℝ 1) :=
  ⟨⟨_, 0, angleClass_id_ne_zero R⟩⟩

/-- **The circle has cup length at least one.** -/
theorem one_le_cupLength_addCircle (R : Type w) [CommRing R] [Algebra R ℝ] :
    1 ≤ cupLength R (AddCircle p) ℝ :=
  one_le_cupLength_of_ne_zero one_ne_zero (angleClass_id_ne_zero R)

/-- The image in `ℝ / pℤ` of an interval `[a, b]` shorter than the period is a compact arc
homeomorphic to `[a, b]`, hence contractible. -/
private lemma isCompact_range_coe_Icc_and_contractibleSpace {a b : ℝ} (hab : a ≤ b)
    (hbp : b < a + p) :
    IsCompact (range fun x : Icc a b ↦ ((x : ℝ) : AddCircle p)) ∧
      ContractibleSpace (range fun x : Icc a b ↦ ((x : ℝ) : AddCircle p)) := by
  have hc : Continuous fun x : Icc a b ↦ ((x : ℝ) : AddCircle p) :=
    (AddCircle.continuous_mk' p).comp continuous_subtypeVal
  have hi : Function.Injective fun x : Icc a b ↦ ((x : ℝ) : AddCircle p) := fun x y hxy ↦
    Subtype.ext <| (AddCircle.coe_eq_coe_iff_of_mem_Ico ⟨x.property.1, x.property.2.trans_lt hbp⟩
      ⟨y.property.1, y.property.2.trans_lt hbp⟩).1 hxy
  have := (convex_Icc a b).contractibleSpace (nonempty_Icc.2 hab)
  exact ⟨isCompact_range hc,
    (hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.symm.contractibleSpace⟩

/-- **The circle has cup length at most one**, with coefficients in any algebra `Λ`: it is the
union of the two compact contractible arcs `[0, p/2]` and `[p/2, p]`, so every product of two
classes of positive degree vanishes. -/
theorem cupLength_addCircle_le_one (R : Type w) [CommRing R] (Λ : Type v) [Ring Λ] [Algebra R Λ] :
    cupLength R (AddCircle p) Λ ≤ 1 := by
  have hp0 := hp.out
  obtain ⟨hK₀, hc₀⟩ := isCompact_range_coe_Icc_and_contractibleSpace (p := p) (a := 0)
    (b := p / 2) (by positivity) (by linarith)
  obtain ⟨hK₁, hc₁⟩ := isCompact_range_coe_Icc_and_contractibleSpace (p := p) (a := p / 2)
    (b := p) (by linarith) (by linarith)
  let K : Fin 2 → Set (AddCircle p) :=
    ![range fun x : Icc 0 (p / 2) ↦ ((x : ℝ) : AddCircle p),
      range fun x : Icc (p / 2) p ↦ ((x : ℝ) : AddCircle p)]
  -- Every point of the circle has a representative in `[0, p)`, which lies in one of the arcs.
  have hKX : ⋃ i, K i = univ := by
    refine eq_univ_of_forall fun y ↦ mem_iUnion.2 ?_
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico 0 p, (t : AddCircle p) = y :=
      ⟨_, by simpa using (AddCircle.equivIco p 0 y).property, AddCircle.coe_equivIco⟩
    rcases le_total t (p / 2) with h | h
    · exact ⟨0, ⟨t, ht.1, h⟩, rfl⟩
    · exact ⟨1, ⟨t, h, ht.2.le⟩, rfl⟩
  have h := cupLength_add_one_le_of_contractibleSpace (R := R) (Λ := Λ) two_ne_zero
    (K := K) (Fin.forall_fin_two.2 ⟨hK₀, hK₁⟩) (Fin.forall_fin_two.2 ⟨hc₀, hc₁⟩) hKX
  rw [show ((2 : ℕ) : ℕ∞) = 1 + 1 from rfl] at h
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 h

/-- **The circle has cup length one** in real Alexander–Spanier cohomology. -/
theorem cupLength_addCircle (R : Type w) [CommRing R] [Algebra R ℝ] :
    cupLength R (AddCircle p) ℝ = 1 :=
  le_antisymm (cupLength_addCircle_le_one R ℝ) (one_le_cupLength_addCircle R)

end TauCeti.AlexanderSpanier
