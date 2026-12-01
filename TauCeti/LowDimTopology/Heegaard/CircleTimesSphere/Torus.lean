/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
public import TauCeti.LowDimTopology.Heegaard.CircleTimesSphere
public import TauCeti.LowDimTopology.Heegaard.StraightDiagram

/-!
# The genus-one diagram of `S¹ × S²` drawn on the torus

On the torus `T² = ℝ² / ℤ²` let `α` be the straight circle `y = 0` of direction `(1, 0)`, and for
a real `ε` let `β` be the graph of `y = ε sin (2π x)` (`TauCeti.circleTimesSphereHeight`), both
oriented by increasing `x`. This is the genus-one Heegaard diagram of `S¹ × S²` recorded
combinatorially by `TauCeti.HeegaardRegionSystem.circleTimesSphere`. This file draws it.

* **Two generators.** For `0 < |ε| < 1` the circles meet in exactly the two points
  `p₀ = (0, 0)` and `p₁ = (1/2, 0)` (`TauCeti.circleTimesSphereTorusPoint`,
  `TauCeti.range_graphCircleMap_circleTimesSphereHeight_inter_straightCircle`,
  `TauCeti.ncard_range_graphCircleMap_circleTimesSphereHeight_inter_straightCircle`). They meet
  transversally: at `p_a` the curve `β` has slope `2π ε (-1)ᵃ ≠ 0`
  (`TauCeti.hasDerivAt_circleTimesSphereHeight_coe_div_two`), so it crosses `α` upwards at one
  point and downwards at the other.
* **No generators before the isotopy.** The parallel copy of `α` at height `1/2` does not meet `α`
  (`TauCeti.range_graphCircleMap_half_inter_straightCircle`), and the graphs of
  `(1 - s) / 2 + s ε sin (2π x)` form an isotopy of embedded circles from it to `β`
  (`TauCeti.continuous_circleTimesSphereIsotopy`,
  `TauCeti.isClosedEmbedding_circleTimesSphereIsotopy`). So the diagram presents the same
  manifold with no generator and with two: the set of generators is not an invariant of the
  three-manifold.
* **First homology.** The circles `α` and `β` both have class `(1, 0)` in `H₁(T²; ℤ) = ℤ²`
  (`TauCeti.torusFirstHomologyEquiv_loopClass`, `TauCeti.torusFirstHomologyEquiv_graphLoop`), so
  they span the subgroup `⟨(1, 0)⟩` (`TauCeti.span_classes_circleTimesSphere`), and
  `H₁(T²) / ⟨[α], [β]⟩ = ℤ² / ⟨(1, 0)⟩ ≅ ℤ` through the second coordinate
  (`TauCeti.lensQuotientEquiv` for `p = 0`, `q = 1`; `L(0, 1) = S¹ × S²`). This is the first
  homology of `S¹ × S²`, by the Mayer–Vietoris sequence of the splitting, which is not formalized
  here.
* **The class `ε(p₀, p₁)`.** The loop from `p₀` to `p₁` along `α` and back along `β` is
  null-homologous in the torus (`TauCeti.torusFirstHomologyEquiv_circleTimesSphereLoop`), so the
  two generators have the same class `ε(p₀, p₁) = 0`: they lie in the same spin^c structure, the
  torsion one, in agreement with `HF̂(S¹ × S²) ≅ 𝔽₂²` being supported there.

The comparison with the incidence data `TauCeti.HeegaardRegionSystem.circleTimesSphere r` reads its
generators and successor maps off the drawing. The generator at the intersection point `a` is the
point `p_a` (`TauCeti.circleTimesSphereGeneratorEquiv`). Moving from `p_a` by `1/2` along `α`, or
along `β`, reaches `p_{1-a}`, the successor `alphaNext a` or `betaNext a`
(`TauCeti.circleTimesSphereTorusPoint_add_alphaNext`,
`TauCeti.graphCircleMap_circleTimesSphereHeight_betaNext`), and the arcs in between contain no
other intersection point (`TauCeti.circleTimesSphereTorusPoint_add_notMem`,
`TauCeti.graphCircleMap_circleTimesSphereHeight_add_notMem`). The regions and the domain
comparison are not treated here.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1 (Heegaard diagrams), §2.4
  (Definition 2.11 of `ε(x, y)`) and §3.1 (the genus-one diagram of `S¹ × S²`).
-/

public section

noncomputable section

open Real Set

namespace TauCeti

/-! ### The attaching circle `β` -/

/-- The function `θ ↦ ε sin (2π θ)` on the circle `ℝ / ℤ`, whose graph in the torus is the attaching
circle `β` of the genus-one diagram of `S¹ × S²`. -/
def circleTimesSphereHeight (ε : ℝ) : C(UnitAddCircle, ℝ) where
  toFun := Function.Periodic.lift (f := fun t : ℝ ↦ ε * sin (2 * π * t)) (c := 1) fun t ↦ by
    simp only [mul_add, mul_one, sin_add_two_pi]
  continuous_toFun := continuous_coinduced_dom.2 (by
    change Continuous fun t : ℝ ↦ ε * sin (2 * π * t)
    fun_prop)

@[simp]
theorem circleTimesSphereHeight_coe (ε t : ℝ) :
    circleTimesSphereHeight ε (t : UnitAddCircle) = ε * sin (2 * π * t) :=
  (rfl)

@[simp]
theorem circleTimesSphereHeight_zero (ε : ℝ) : circleTimesSphereHeight ε 0 = 0 := by
  simpa using circleTimesSphereHeight_coe ε 0

theorem abs_circleTimesSphereHeight_le (ε : ℝ) (θ : UnitAddCircle) :
    |circleTimesSphereHeight ε θ| ≤ |ε| := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [circleTimesSphereHeight_coe, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg ε) (abs_sin_le_one _)

/-- The point `1/2` of the circle `ℝ / ℤ` is not `0`: it has order two. -/
private theorem coe_half_ne_zero : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := fun h ↦ by
  have h₂ := AddCircle.addOrderOf_period_div (p := (1 : ℝ)) (n := 2) two_pos
  rw [Nat.cast_ofNat, h, addOrderOf_zero] at h₂
  exact absurd h₂ (by norm_num)

/-- **The zeros of the height.** For `ε ≠ 0`, the function `ε sin (2π θ)` vanishes exactly at the
points `0` and `1/2` of the circle. -/
theorem circleTimesSphereHeight_eq_zero_iff {ε : ℝ} (hε : ε ≠ 0) {θ : UnitAddCircle} :
    circleTimesSphereHeight ε θ = 0 ↔ θ = 0 ∨ θ = ((1 / 2 : ℝ) : UnitAddCircle) := by
  constructor
  · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    intro h
    rw [circleTimesSphereHeight_coe, mul_eq_zero, or_iff_right hε, sin_eq_zero_iff] at h
    obtain ⟨n, hn⟩ := h
    -- `2 π t = n π`, so `t = n / 2`; its class is `0` or `1/2` by the parity of `n`.
    have ht : (t : ℝ) = n / 2 := by
      field_simp
      nlinarith [pi_pos]
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
    · left
      refine (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨m, ?_⟩
      change ((m : ℤ) • (1 : ℝ)) = t
      rw [ht]
      push_cast
      ring
    · right
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      refine ⟨m, ?_⟩
      rw [ht]
      push_cast
      ring
  · rintro (rfl | rfl)
    · exact circleTimesSphereHeight_zero ε
    · rw [circleTimesSphereHeight_coe, show 2 * π * (1 / 2 : ℝ) = π by ring, sin_pi, mul_zero]

/-- For `0 < |ε| < 1`, the height `ε sin (2π θ)` takes an integer value exactly at `0` and `1/2`. -/
theorem setOf_exists_int_circleTimesSphereHeight_eq {ε : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| < 1) :
    {θ | ∃ n : ℤ, circleTimesSphereHeight ε θ = n} = {0, ((1 / 2 : ℝ) : UnitAddCircle)} := by
  ext θ
  rw [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, ← circleTimesSphereHeight_eq_zero_iff hε]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun h ↦ ⟨0, by simp [h]⟩⟩
  have h := abs_lt.1 ((abs_circleTimesSphereHeight_le ε θ).trans_lt hε₁)
  rw [hn] at h ⊢
  have hn0 : n = 0 := by
    have h1 : (-1 : ℝ) < n := h.1
    have h2 : (n : ℝ) < 1 := h.2
    have : -1 < n := by exact_mod_cast h1
    have : n < 1 := by exact_mod_cast h2
    omega
  simp [hn0]

/-! ### The two intersection points -/

/-- The intersection points `p₀ = (0, 0)` and `p₁ = (1/2, 0)` of the attaching circles of the
genus-one diagram of `S¹ × S²`: the point `(a / 2, 0)` of the torus. -/
def circleTimesSphereTorusPoint (a : Fin 2) : UnitAddTorus (Fin 2) :=
  ![(((a : ℕ) / 2 : ℝ) : UnitAddCircle), 0]

@[simp]
theorem circleTimesSphereTorusPoint_zero : circleTimesSphereTorusPoint 0 = 0 := by
  ext i
  fin_cases i <;> simp [circleTimesSphereTorusPoint]

@[simp]
theorem circleTimesSphereTorusPoint_one :
    circleTimesSphereTorusPoint 1 = ![((1 / 2 : ℝ) : UnitAddCircle), 0] := by
  simp [circleTimesSphereTorusPoint]

theorem circleTimesSphereTorusPoint_injective : Function.Injective circleTimesSphereTorusPoint := by
  intro a b h
  fin_cases a <;> fin_cases b
  · rfl
  · exact (coe_half_ne_zero (by simpa using (congrFun h 0).symm)).elim
  · exact (coe_half_ne_zero (by simpa using congrFun h 0)).elim
  · rfl

/-- The point `1/2` of the circle `ℝ / ℤ` is its own negative: it has order two. -/
private theorem coe_inv_two_add_coe_inv_two :
    ((2⁻¹ : ℝ) : UnitAddCircle) + ((2⁻¹ : ℝ) : UnitAddCircle) = 0 := by
  have h₂ := AddCircle.addOrderOf_period_div (p := (1 : ℝ)) (n := 2) two_pos
  rw [Nat.cast_ofNat, one_div] at h₂
  rw [← two_nsmul, ← h₂, addOrderOf_nsmul_eq_zero]

/-- The height `ε sin (2π θ)` vanishes over `a / 2`. -/
theorem circleTimesSphereHeight_coe_div_two (ε : ℝ) (a : Fin 2) :
    circleTimesSphereHeight ε (((a : ℕ) / 2 : ℝ) : UnitAddCircle) = 0 := by
  rw [circleTimesSphereHeight_coe, show 2 * π * ((a : ℕ) / 2 : ℝ) = (a : ℕ) * π by ring,
    sin_nat_mul_pi, mul_zero]

/-- The point `p_a` is the point of `β` over `a / 2`. -/
theorem graphCircleMap_circleTimesSphereHeight_coe_div_two (ε : ℝ) (a : Fin 2) :
    graphCircleMap (circleTimesSphereHeight ε) (((a : ℕ) / 2 : ℝ) : UnitAddCircle) =
      circleTimesSphereTorusPoint a := by
  have h := circleTimesSphereHeight_coe_div_two ε a
  ext i
  fin_cases i <;> simp [circleTimesSphereTorusPoint, h, -circleTimesSphereHeight_coe]

/-- **The generators of the diagram of `S¹ × S²`.** For `0 < |ε| < 1`, the graph `β` of
`ε sin (2π x)` meets the straight circle `α = {y = 0}` exactly in the two points `(0, 0)` and
`(1/2, 0)`. -/
theorem range_graphCircleMap_circleTimesSphereHeight_inter_straightCircle {ε : ℝ} (hε : ε ≠ 0)
    (hε₁ : |ε| < 1) :
    range (graphCircleMap (circleTimesSphereHeight ε)) ∩ straightCircle UnitAddCircle ![1, 0] =
      range circleTimesSphereTorusPoint := by
  have h₀ : graphCircleMap (circleTimesSphereHeight ε) 0 = circleTimesSphereTorusPoint 0 := by
    simpa using graphCircleMap_circleTimesSphereHeight_coe_div_two ε 0
  have h₁ : graphCircleMap (circleTimesSphereHeight ε) ((1 / 2 : ℝ) : UnitAddCircle) =
      circleTimesSphereTorusPoint 1 := by
    simpa using graphCircleMap_circleTimesSphereHeight_coe_div_two ε 1
  rw [range_graphCircleMap_inter_straightCircle, setOf_exists_int_circleTimesSphereHeight_eq hε hε₁,
    image_pair, h₀, h₁]
  ext x
  simp [Fin.exists_fin_two, eq_comm]

/-- For `0 < |ε| < 1`, the attaching circles of the diagram of `S¹ × S²` meet in two points. -/
theorem ncard_range_graphCircleMap_circleTimesSphereHeight_inter_straightCircle {ε : ℝ}
    (hε : ε ≠ 0) (hε₁ : |ε| < 1) :
    (range (graphCircleMap (circleTimesSphereHeight ε)) ∩
      straightCircle UnitAddCircle ![1, 0]).ncard = 2 := by
  rw [range_graphCircleMap_circleTimesSphereHeight_inter_straightCircle hε hε₁,
    ncard_range_of_injective circleTimesSphereTorusPoint_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- **Transversality.** Over `a / 2` the curve `β` has slope `2π ε (-1)ᵃ`, so for `ε ≠ 0` it
crosses the horizontal circle `α` transversally at `p_a`, upwards at one of the two points and
downwards at the other. -/
theorem hasDerivAt_circleTimesSphereHeight_coe_div_two (ε : ℝ) (a : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ circleTimesSphereHeight ε t) (2 * π * ε * (-1) ^ (a : ℕ))
      ((a : ℕ) / 2) := by
  have h := (((hasDerivAt_id' ((a : ℕ) / 2 : ℝ)).const_mul (2 * π)).sin).const_mul ε
  simp only [circleTimesSphereHeight_coe]
  convert h using 1
  rw [show 2 * π * ((a : ℕ) / 2 : ℝ) = (a : ℕ) * π by ring, cos_nat_mul_pi]
  ring

/-! ### The isotopy from a parallel copy of `α` -/

/-- **Before the isotopy there are no generators.** The parallel copy of `α` at height `1/2` does
not meet `α`. -/
theorem range_graphCircleMap_half_inter_straightCircle :
    range (graphCircleMap fun _ ↦ (1 / 2 : ℝ)) ∩ straightCircle UnitAddCircle ![1, 0] = ∅ :=
  range_graphCircleMap_const_inter_straightCircle coe_half_ne_zero

/-- The isotopy from the parallel copy of `α` at height `1/2` to the attaching circle `β`: at the
time `s` it is the graph of `(1 - s) / 2 + s ε sin (2π x)`. -/
def circleTimesSphereIsotopy (ε s : ℝ) : UnitAddCircle → UnitAddTorus (Fin 2) :=
  graphCircleMap fun θ ↦ AffineMap.lineMap (1 / 2) (circleTimesSphereHeight ε θ) s

theorem continuous_circleTimesSphereIsotopy (ε : ℝ) :
    Continuous fun p : ℝ × UnitAddCircle ↦ circleTimesSphereIsotopy ε p.1 p.2 :=
  continuous_graphCircleMap_lineMap continuous_const (circleTimesSphereHeight ε).continuous

/-- Every stage of the isotopy is an embedded circle. -/
theorem isClosedEmbedding_circleTimesSphereIsotopy (ε s : ℝ) :
    Topology.IsClosedEmbedding (circleTimesSphereIsotopy ε s) :=
  isClosedEmbedding_graphCircleMap (by fun_prop)

/-- The isotopy starts at the parallel copy of `α` at height `1/2`. -/
@[simp]
theorem circleTimesSphereIsotopy_zero (ε : ℝ) :
    circleTimesSphereIsotopy ε 0 = graphCircleMap fun _ ↦ (1 / 2 : ℝ) := by
  simp [circleTimesSphereIsotopy]

/-- The isotopy ends at the attaching circle `β`. -/
@[simp]
theorem circleTimesSphereIsotopy_one (ε : ℝ) :
    circleTimesSphereIsotopy ε 1 = graphCircleMap (circleTimesSphereHeight ε) := by
  simp [circleTimesSphereIsotopy]

/-! ### First homology and the class `ε(p₀, p₁)` -/

/-- **The classes of the attaching circles.** The circles `α` and `β` both have class `(1, 0)` in
`H₁(T²; ℤ) = ℤ²`, so they span the subgroup `⟨(1, 0)⟩`, and `H₁(T²) / ⟨[α], [β]⟩` is
`ℤ² / ⟨(1, 0)⟩ ≅ ℤ` (`TauCeti.lensQuotientEquiv 0 1`). -/
theorem span_classes_circleTimesSphere (ε : ℝ) :
    Submodule.span ℤ
        {torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)
          (HurewiczOne.H₁AddEquivHomology ℤ _ (HurewiczOne.loopClass ℤ
            (X := TopCat.of (UnitAddTorus (Fin 2))) (torusLoop (fun _ ↦ (1 : ℝ)) ![1, 0]))),
        torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)
          (HurewiczOne.H₁AddEquivHomology ℤ _ (HurewiczOne.loopClass ℤ
            (X := TopCat.of (UnitAddTorus (Fin 2)))
            (graphLoop (circleTimesSphereHeight ε) (circleTimesSphereHeight_zero ε))))} =
      Submodule.span ℤ {![1, 0]} := by
  rw [torusFirstHomologyEquiv_loopClass, torusFirstHomologyEquiv_graphLoop, pair_eq_singleton]

/-- The arc of `α` from `p₀ = (0, 0)` to `p₁ = (1/2, 0)`, in the direction of increasing `x`. -/
def circleTimesSphereAlphaArc :
    Path (0 : UnitAddTorus (Fin 2)) (circleTimesSphereTorusPoint 1) where
  toFun t := ![(((t : ℝ) / 2 : ℝ) : UnitAddCircle), 0]
  continuous_toFun := by fun_prop
  source' := by
    ext i
    fin_cases i <;> simp
  target' := by simp

/-- The arc of `β` from `p₀ = (0, 0)` to `p₁ = (1/2, 0)`, in the direction of increasing `x`. -/
def circleTimesSphereBetaArc (ε : ℝ) :
    Path (0 : UnitAddTorus (Fin 2)) (circleTimesSphereTorusPoint 1) where
  toFun t := graphCircleMap (circleTimesSphereHeight ε) (((t : ℝ) / 2 : ℝ) : UnitAddCircle)
  continuous_toFun :=
    (continuous_graphCircleMap (circleTimesSphereHeight ε).continuous).comp (by fun_prop)
  source' := by
    simpa using graphCircleMap_circleTimesSphereHeight_coe_div_two ε 0
  target' := by
    simpa using graphCircleMap_circleTimesSphereHeight_coe_div_two ε 1

/-- The loop from `p₀` to `p₁` along `α` and back to `p₀` along `β`, whose class modulo the
classes of `α` and `β` is `ε(p₀, p₁)`. -/
def circleTimesSphereLoop (ε : ℝ) : Path (0 : UnitAddTorus (Fin 2)) 0 :=
  circleTimesSphereAlphaArc.trans (circleTimesSphereBetaArc ε).symm

/-- The lift to `ℝ²` of the loop `TauCeti.circleTimesSphereLoop`: the segment from `0` to `(1/2, 0)`
followed by the arc `t ↦ (t / 2, ε sin (π t))` run backwards. -/
private def circleTimesSphereLoopLift (ε : ℝ) :
    Path (0 : Fin 2 → ℝ) fun i ↦ ((0 : Fin 2 → ℤ) i : ℝ) * 1 :=
  let L₁ : Path (0 : Fin 2 → ℝ) ![1 / 2, 0] :=
    { toFun t := ![(t : ℝ) / 2, 0]
      continuous_toFun := by fun_prop
      source' := by
        ext i
        fin_cases i <;> simp
      target' := by simp }
  let L₂ : Path (0 : Fin 2 → ℝ) ![1 / 2, 0] :=
    { toFun t := ![(t : ℝ) / 2, ε * sin (2 * π * ((t : ℝ) / 2))]
      continuous_toFun := by fun_prop
      source' := by
        ext i
        fin_cases i <;> simp
      target' := by
        ext i
        fin_cases i
        · simp
        · simp [show (2 : ℝ) * π * 2⁻¹ = π by ring] }
  (L₁.trans L₂.symm).cast rfl (by ext; simp)

/-- **The two generators have the same class.** The loop from `p₀` to `p₁` along `α` and back
along `β` is null-homologous in the torus. So `ε(p₀, p₁) = 0`: the two generators of the diagram
of `S¹ × S²` lie in the same spin^c structure. -/
theorem torusFirstHomologyEquiv_circleTimesSphereLoop (ε : ℝ) :
    torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)
        (HurewiczOne.H₁AddEquivHomology ℤ _ (HurewiczOne.loopClass ℤ
          (X := TopCat.of (UnitAddTorus (Fin 2))) (circleTimesSphereLoop ε))) = 0 := by
  rw [loopClass_eq_loopClass_torusLoop_of_lift (p := fun _ ↦ 1) ℤ (circleTimesSphereLoopLift ε),
    torusFirstHomologyEquiv_loopClass]
  intro s
  ext i
  simp only [circleTimesSphereLoop, circleTimesSphereLoopLift, Path.cast_coe, Path.trans_apply,
    Path.symm_apply]
  split_ifs <;> fin_cases i <;> simp [circleTimesSphereAlphaArc, circleTimesSphereBetaArc]

/-! ### Comparison with the incidence data -/

/-- **The generators of the incidence data are the intersection points.** The generator of
`TauCeti.HeegaardRegionSystem.circleTimesSphere r` at the intersection point `a` corresponds to the
point `p_a` of the drawn diagram with `0 < |ε| < 1`. -/
def circleTimesSphereGeneratorEquiv (r : Fin 3) {ε : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| < 1) :
    (HeegaardRegionSystem.circleTimesSphere r).Generator ≃
      ↥(range (graphCircleMap (circleTimesSphereHeight ε)) ∩
        straightCircle UnitAddCircle ![1, 0]) :=
  (Equiv.ofBijective _ (HeegaardRegionSystem.circleTimesSphereGenerator_bijective r)).symm.trans
    ((Equiv.ofInjective _ circleTimesSphereTorusPoint_injective).trans
      (Set.equivOfEq
        (range_graphCircleMap_circleTimesSphereHeight_inter_straightCircle hε hε₁).symm))

theorem coe_circleTimesSphereGeneratorEquiv (r : Fin 3) {ε : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| < 1)
    (a : Fin 2) :
    (circleTimesSphereGeneratorEquiv r hε hε₁
        (HeegaardRegionSystem.circleTimesSphereGenerator r a) : UnitAddTorus (Fin 2)) =
      circleTimesSphereTorusPoint a := by
  have hb := HeegaardRegionSystem.circleTimesSphereGenerator_bijective r
  have h :
      (Equiv.ofBijective _ hb).symm (HeegaardRegionSystem.circleTimesSphereGenerator r a) = a :=
    (Equiv.ofBijective _ hb).symm_apply_apply a
  rw [circleTimesSphereGeneratorEquiv, Equiv.trans_apply, h, Equiv.trans_apply,
    Set.equivOfEq_apply, Equiv.ofInjective_apply]

/-- **The successor along `α`.** Moving from `p_a` by `1/2` along `α` reaches the successor
`alphaNext a` of `a` in the incidence data. -/
theorem circleTimesSphereTorusPoint_add_alphaNext (r : Fin 3) (a : Fin 2) :
    circleTimesSphereTorusPoint a + ![((1 / 2 : ℝ) : UnitAddCircle), 0] =
      circleTimesSphereTorusPoint ((HeegaardRegionSystem.circleTimesSphere r).alphaNext a) := by
  rw [HeegaardRegionSystem.circleTimesSphere_alphaNext]
  fin_cases a
  · simp
  · ext i
    fin_cases i <;> simp [coe_inv_two_add_coe_inv_two]

/-- **The successor along `β`.** Moving from `p_a` by `1/2` along `β`, the graph of
`ε sin (2π x)`, reaches the successor `betaNext a` of `a` in the incidence data. -/
theorem graphCircleMap_circleTimesSphereHeight_betaNext (r : Fin 3) (ε : ℝ) (a : Fin 2) :
    graphCircleMap (circleTimesSphereHeight ε)
        ((((a : ℕ) / 2 + 1 / 2 : ℝ)) : UnitAddCircle) =
      circleTimesSphereTorusPoint ((HeegaardRegionSystem.circleTimesSphere r).betaNext a) := by
  rw [HeegaardRegionSystem.circleTimesSphere_betaNext]
  fin_cases a
  · simpa using graphCircleMap_circleTimesSphereHeight_coe_div_two ε 1
  · simp only [Fin.mk_one, Equiv.swap_apply_right]
    rw [← graphCircleMap_circleTimesSphereHeight_coe_div_two ε 0]
    congr 1
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨1, by norm_num⟩

/-- For `ε ≠ 0` and `0 < t < 1/2`, the height of `β` over `a / 2 + t` does not vanish. -/
theorem circleTimesSphereHeight_add_ne_zero {ε : ℝ} (hε : ε ≠ 0) (a : Fin 2) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    circleTimesSphereHeight ε ((((a : ℕ) / 2 + t : ℝ)) : UnitAddCircle) ≠ 0 := by
  rw [circleTimesSphereHeight_coe, show 2 * π * ((a : ℕ) / 2 + t) = 2 * π * t + (a : ℕ) * π by ring,
    sin_add_nat_mul_pi]
  have hsin : 0 < sin (2 * π * t) :=
    sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos, ht.1]) (by nlinarith [pi_pos, ht.2])
  exact mul_ne_zero hε (mul_ne_zero (pow_ne_zero _ (by norm_num)) hsin.ne')

/-- **No intersection point inside the arcs of `β`.** For `0 < |ε| < 1` and `0 < t < 1/2`, the
point of `β` over `a / 2 + t`, strictly between `p_a` and its successor, is not on `α`. -/
theorem graphCircleMap_circleTimesSphereHeight_add_notMem {ε : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| < 1)
    (a : Fin 2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    graphCircleMap (circleTimesSphereHeight ε) ((((a : ℕ) / 2 + t : ℝ)) : UnitAddCircle) ∉
      straightCircle UnitAddCircle ![1, 0] := by
  rw [graphCircleMap_mem_straightCircle_iff_of_abs_lt_one
    ((abs_circleTimesSphereHeight_le ε _).trans_lt hε₁)]
  exact circleTimesSphereHeight_add_ne_zero hε a ht

/-- **No intersection point inside the arcs of `α`.** For `0 < |ε| < 1` and `0 < t < 1/2`, the
point `p_a + (t, 0)` of `α`, strictly between `p_a` and its successor, is not on `β`. -/
theorem circleTimesSphereTorusPoint_add_notMem {ε : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| < 1) (a : Fin 2)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    circleTimesSphereTorusPoint a + ![(t : UnitAddCircle), 0] ∉
      range (graphCircleMap (circleTimesSphereHeight ε)) := by
  rintro ⟨θ, hθ⟩
  have h₀ : θ = ((((a : ℕ) / 2 + t : ℝ)) : UnitAddCircle) := by
    simpa [circleTimesSphereTorusPoint] using congrFun hθ 0
  refine graphCircleMap_circleTimesSphereHeight_add_notMem hε hε₁ a ht ?_
  rw [← h₀, hθ, mem_straightCircle_one_zero_iff]
  simp [circleTimesSphereTorusPoint]

end TauCeti
