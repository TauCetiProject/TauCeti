/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.ConnectingOrbit
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Exact.ShiftedCylinder
public import TauCeti.Geometry.Symplectic.Floer.Continuation.ModuliSpace
public import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.EReal
import TauCeti.Dynamics.Flow.LevelCrossing
import TauCeti.Dynamics.Flow.OrbitType
import TauCeti.Geometry.Symplectic.Floer.Stationary

/-!
# Connecting orbits of shifted cylinders and continuation cylinders

Let `ω = dα` be a nondegenerate exact two-form on a manifold `M`, let `Q ⊆ M` be compact, and let
`(G, J)` be a homotopy of Floer data that is constant for `s ≤ -r` and for `s ≥ r`. The translations
in `s` form a flow on the compact space of pairs `(σ, u)` of a shift `σ ∈ [-∞, ∞]` and a solution
`u`, with values in `Q`, of the Floer equation of the data shifted by `σ`
(`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Exact.ShiftedCylinder`). This file
describes its rest points and its connecting orbits.

* The rest points are the stationary cylinders over the one-periodic orbits in `Q` of the
  Hamiltonians `H₀` and `H₁` of the two ends.
* A connecting orbit runs from a rest point over `-∞` to one over `-∞`, or from `+∞` to `+∞`, or
  from `-∞` to `+∞`. In the first two cases it consists of Floer cylinders of one end, and in the
  last case all its shifts are finite.
* An orbit from the rest point over `-∞` of an orbit `x₀` of `H₀` to the rest point over `+∞` of an
  orbit `x₁` of `H₁` passes through the shift `0` exactly once, at a continuation cylinder from `x₀`
  to `x₁`. So the space of these connecting orbits is the product of `ℝ` with the space of
  continuation cylinders (`TauCeti.SmoothTwoForm.continuationCylinderSpace`), and its quotient by
  the translations is the space of continuation cylinders.

The quotient of the connecting orbits is what the compactification of a flow by broken orbits
applies to. The last item identifies it with the moduli space that defines the continuation map,
whose elements are not divided by translations.

## Main definitions

* `SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.connectingOrbitHomeomorph`: the homeomorphism from
  the points on connecting orbits to `ℝ` times the space of continuation cylinders.
* `SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.connectingOrbitQuotientHomeomorph`: the
  homeomorphism from the connecting orbits modulo translations to the space of continuation
  cylinders.

## Main results

* `SmoothTwoForm.mem_periodicSolutions_of_shiftedCylinderFlow_eq` and
  `SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.exists_shiftedCylinderFlow_eq`: the rest points
  are the stationary cylinders over the one-periodic orbits of the ends.
* `SmoothTwoForm.finite_setOf_shiftedCylinderFlow_eq`: there are finitely many rest points if the
  one-periodic orbits in `Q` are isolated.
* `SmoothTwoForm.fst_eq_bot_or_eq_coe_or_eq_top_of_mem_unstableSet_inter_stableSet`: the ends
  over which an orbit runs.
* `SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.mem_unstableSet_iff` and
  `SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.mem_stableSet_iff`: a cylinder tends to a rest
  point exactly when its shift does and its loops converge pointwise.
* `mem_continuationCylinderSpace_iff_mem_unstableSet_inter_stableSet`, in the namespace
  `SmoothTwoForm.IsNondegenerate.IsFloerHomotopy`: the points at shift `0` of the connecting orbits
  from `-∞` to `+∞` are the continuation cylinders.

The last result and the two homeomorphisms need neither exactness of `ω` nor compactness of `Q`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer, 2014,
  Chapter 11, on the solutions of the Floer equation with parameters.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 3, on the moduli spaces of
  continuation cylinders.
-/

public section

open Filter Function Set Topology TopologicalSpace
open scoped Manifold NNReal

namespace TauCeti.SmoothTwoForm

open Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {G : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Q : Set M} {r : ℝ≥0}
  {σ : EReal}

/-! ### Rest points -/

/-- The loop of a rest point of the translation flow is a one-periodic orbit of the Hamiltonian of
its end. -/
theorem mem_periodicSolutions_of_shiftedCylinderFlow_eq {x : shiftedCylinderSpace ω r G J Q}
    (hx : ∀ c, shiftedCylinderFlow ω r G J Q c x = x) :
    (fun t ↦ x.val.2 (0, t)) ∈
      periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G (shiftPoint r x.val.1 (0, t)))) 1 :=
  have hx' := forall_shiftedCylinderFlow_eq_iff.1 hx
  mem_periodicSolutions_of_forall_apply_eq (H := fun t ↦ G (shiftPoint r x.val.1 (0, t)))
    (J := fun t ↦ J (shiftPoint r x.val.1 (0, t)))
    ((isShiftedFloerCylinder_val x).contMDiff.mdifferentiable (by simp))
    (isShiftedFloerCylinder_val x).apply_add_one
    ((isShiftedFloerCylinder_val x).isComplexLinearMap_of_eq_bot_or_eq_top hx'.1) hx'.2

/-- **The rest points are finite in number** when the one-periodic orbits in `Q` of the
Hamiltonians of the ends are isolated. -/
theorem finite_setOf_shiftedCylinderFlow_eq [T2Space M]
    [CompactSpace (shiftedCylinderSpace ω r G J Q)]
    (hiso : ∀ σ : EReal, σ = ⊥ ∨ σ = ⊤ → ∀ y ∈
      periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G (shiftPoint r σ (0, t)))) 1,
      (∀ t, y t ∈ Q) → ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G (shiftPoint r σ (0, t)))) 1,
        (∀ t, y' t ∈ Q) → y' 0 = p → y' = y) :
    {x : shiftedCylinderSpace ω r G J Q | ∀ c, shiftedCylinderFlow ω r G J Q c x = x}.Finite := by
  -- Near a rest point `x`, every rest point lies over the same end and has the same orbit.
  refine Flow.finite_setOf_forall_apply_eq _ fun x hx ↦ ?_
  have hx' := forall_shiftedCylinderFlow_eq_iff.1 hx
  have hend : ∀ᶠ y : shiftedCylinderSpace ω r G J Q in 𝓝 x,
      (y.val.1 = ⊥ ∨ y.val.1 = ⊤) → y.val.1 = x.val.1 := by
    have hc := (continuous_fst.comp continuous_subtypeVal).tendsto x
    rcases hx'.1 with h | h
    · filter_upwards [hc.eventually_ne (by simp [h] : _ ≠ (⊤ : EReal))] with y hy hy'
      exact (hy'.resolve_right hy).trans h.symm
    · filter_upwards [hc.eventually_ne (by simp [h] : _ ≠ (⊥ : EReal))] with y hy hy'
      exact (hy'.resolve_left hy).trans h.symm
  have hev := (((continuous_eval_const ((0 : ℝ), (0 : ℝ))).comp
    (continuous_snd.comp continuous_subtypeVal)).tendsto x).eventually
      (hiso _ hx'.1 _ (mem_periodicSolutions_of_shiftedCylinderFlow_eq hx)
        fun t ↦ (isShiftedFloerCylinder_val x).mem _)
  filter_upwards [hend, hev] with y hye hy hyfix
  have hy' := forall_shiftedCylinderFlow_eq_iff.1 hyfix
  have horb := mem_periodicSolutions_of_shiftedCylinderFlow_eq hyfix
  rw [hye hy'.1] at horb
  refine shiftedCylinderSpace_ext (hye hy'.1) fun ⟨s, t⟩ ↦ ?_
  rw [hy'.2, hx'.2]
  exact congrFun (hy _ horb (fun t ↦ (isShiftedFloerCylinder_val y).mem _) rfl) t

/-! ### The ends of a connecting orbit -/

/-- The rest points between which a cylinder runs lie over the same end as the cylinder, except for
the cylinders at a finite shift, which run from `-∞` to `+∞`. -/
theorem fst_eq_bot_or_eq_coe_or_eq_top_of_mem_unstableSet_inter_stableSet
    {x y y' : shiftedCylinderSpace ω r G J Q}
    (hx : x ∈ (shiftedCylinderFlow ω r G J Q).unstableSet y ∩
      (shiftedCylinderFlow ω r G J Q).stableSet y') :
    (x.val.1 = ⊥ ∧ y.val.1 = ⊥ ∧ y'.val.1 = ⊥) ∨
      ((∃ s : ℝ, x.val.1 = s) ∧ y.val.1 = ⊥ ∧ y'.val.1 = ⊤) ∨
        (x.val.1 = ⊤ ∧ y.val.1 = ⊤ ∧ y'.val.1 = ⊤) := by
  have hfst (z : shiftedCylinderSpace ω r G J Q) :=
    (continuous_fst.comp continuous_subtypeVal).tendsto z
  have h₀ := (hfst y).comp (Flow.mem_unstableSet.1 hx.1)
  have h₁ := (hfst y').comp (Flow.mem_stableSet.1 hx.2)
  simp only [comp_def, fst_shiftedCylinderFlow] at h₀ h₁
  generalize x.val.1 = σ at h₀ h₁ ⊢
  induction σ with
  | bot =>
    simp only [EReal.bot_add, tendsto_const_nhds_iff] at h₀ h₁
    exact .inl ⟨rfl, h₀.symm, h₁.symm⟩
  | coe s =>
    have h₀' := EReal.tendsto_translationFlow_atBot s
    have h₁' := EReal.tendsto_translationFlow_atTop s
    simp only [EReal.translationFlow_apply] at h₀' h₁'
    exact .inr (.inl ⟨⟨s, rfl⟩, tendsto_nhds_unique h₀ h₀', tendsto_nhds_unique h₁ h₁'⟩)
  | top =>
    simp only [EReal.top_add_coe, tendsto_const_nhds_iff] at h₀ h₁
    exact .inr (.inr ⟨rfl, h₀.symm, h₁.symm⟩)

namespace IsNondegenerate.IsFloerHomotopy

variable [FiniteDimensional ℝ E] [I.Boundaryless] {hω : ω.IsNondegenerate}

/-- **Every one-periodic orbit in `Q` of the Hamiltonian of an end gives a rest point**: the
stationary cylinder over it. -/
theorem exists_shiftedCylinderFlow_eq (h : hω.IsFloerHomotopy r G J) (hσ : σ = ⊥ ∨ σ = ⊤)
    {x : ℝ → M} (hx : x ∈
      periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G (shiftPoint r σ (0, t)))) 1)
    (hxQ : ∀ t, x t ∈ Q) :
    ∃ p : shiftedCylinderSpace ω r G J Q, p.val.1 = σ ∧ (∀ z, p.val.2 z = x z.2) ∧
      ∀ c, shiftedCylinderFlow ω r G J Q c p = p := by
  have hxs : ContMDiff 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) x :=
    contMDiff_infty.2 fun n ↦ (hω.contMDiff_of_forall_hasMFDerivAt_hamiltonianVectorField n
      ((h.contMDiff_shiftPoint_zero_prodMk σ).of_le (by exact_mod_cast le_top))
      (mem_periodicSolutions.1 hx).1).of_le
        (by exact_mod_cast n.le_succ)
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) fun z : ℝ × ℝ ↦ x z.2 :=
    hxs.comp contDiff_snd.contMDiff
  refine ⟨⟨(σ, ⟨fun z ↦ x z.2, hu.continuous⟩), mem_shiftedCylinderSpace.2 ⟨hu,
    fun _ t ↦ periodic_of_mem_periodicSolutions hx t, fun z ↦ hxQ z.2, fun z ↦ ?_⟩⟩, rfl,
    fun _ ↦ rfl, forall_shiftedCylinderFlow_eq_iff.2 ⟨hσ, fun _ _ ↦ rfl⟩⟩
  have hz := isComplexLinearMap_perturbedMFDeriv_comp_snd_of_mem_periodicSolutions
    (H := fun t ↦ G (shiftPoint r σ (0, t))) hx z (J (shiftPoint r σ (0, z.2)) (x z.2))
  simp only [← shiftPoint_eq_of_eq_bot_or_eq_top hσ] at hz
  exact hz

/-! ### Convergence to a rest point -/

section PointwiseConvergence

variable [T2Space M]

/-- The translates of `x` converge to a rest point along `atBot` or `atTop` exactly when their
shifts converge and the loops of `x` converge pointwise. -/
private theorem tendsto_shiftedCylinderFlow_iff (h : hω.IsFloerHomotopy r G J)
    (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q) {l : Filter ℝ}
    (hl : ∀ a, Tendsto (a + ·) l l) {x y : shiftedCylinderSpace ω r G J Q}
    (hy : ∀ c, shiftedCylinderFlow ω r G J Q c y = y) :
    Tendsto (fun c ↦ shiftedCylinderFlow ω r G J Q c x) l (𝓝 y) ↔
      Tendsto (fun c : ℝ ↦ x.val.1 + c) l (𝓝 y.val.1) ∧
        ∀ t, Tendsto (fun s ↦ x.val.2 (s, t)) l (𝓝 (y.val.2 (0, t))) := by
  rw [h.tendsto_shiftedCylinderSpace_iff hα hQ]
  simp only [fst_shiftedCylinderFlow, snd_shiftedCylinderFlow_apply]
  refine and_congr_right fun _ ↦ ⟨fun hx t ↦ by simpa using hx (0, t), fun hx z ↦ ?_⟩
  rw [show y.val.2 z = y.val.2 (0, z.2) from (forall_shiftedCylinderFlow_eq_iff.1 hy).2 z.1 z.2]
  exact ((hx z.2).comp (hl z.1)).congr fun c ↦ by simp [Prod.add_def]

/-- **Convergence to a rest point in backward time.** A shifted cylinder lies in the unstable set of
a rest point `y` exactly when its shift tends to that of `y` in backward time and its loops
`x(s, ·)` converge pointwise to the loop of `y` as `s → -∞`. -/
theorem mem_unstableSet_iff (h : hω.IsFloerHomotopy r G J) (hα : mextDeriv α.val = ω.val)
    (hQ : IsCompact Q) {x y : shiftedCylinderSpace ω r G J Q}
    (hy : ∀ c, shiftedCylinderFlow ω r G J Q c y = y) :
    x ∈ (shiftedCylinderFlow ω r G J Q).unstableSet y ↔
      Tendsto (fun c : ℝ ↦ x.val.1 + c) atBot (𝓝 y.val.1) ∧
        ∀ t, Tendsto (fun s ↦ x.val.2 (s, t)) atBot (𝓝 (y.val.2 (0, t))) :=
  Flow.mem_unstableSet.trans <| h.tendsto_shiftedCylinderFlow_iff hα hQ
    (fun a ↦ tendsto_atBot_add_const_left _ a tendsto_id) hy

/-- **Convergence to a rest point in forward time.** A shifted cylinder lies in the stable set of a
rest point `y` exactly when its shift tends to that of `y` in forward time and its loops `x(s, ·)`
converge pointwise to the loop of `y` as `s → ∞`. -/
theorem mem_stableSet_iff (h : hω.IsFloerHomotopy r G J) (hα : mextDeriv α.val = ω.val)
    (hQ : IsCompact Q) {x y : shiftedCylinderSpace ω r G J Q}
    (hy : ∀ c, shiftedCylinderFlow ω r G J Q c y = y) :
    x ∈ (shiftedCylinderFlow ω r G J Q).stableSet y ↔
      Tendsto (fun c : ℝ ↦ x.val.1 + c) atTop (𝓝 y.val.1) ∧
        ∀ t, Tendsto (fun s ↦ x.val.2 (s, t)) atTop (𝓝 (y.val.2 (0, t))) :=
  Flow.mem_stableSet.trans <| h.tendsto_shiftedCylinderFlow_iff hα hQ
    (fun a ↦ tendsto_atTop_add_const_left _ a tendsto_id) hy

end PointwiseConvergence

/-! ### Connecting orbits from `-∞` to `+∞` -/

section ConnectingOrbit

variable {p q : shiftedCylinderSpace ω r G J Q} {x₀ x₁ : ℝ → M}

/-- **The connecting orbits at shift `0` are the continuation cylinders.** Let `p` and `q` be the
rest points over `-∞` and `+∞` of the loops `x₀` and `x₁`. A pair `(0, u)` lies on an orbit from `p`
to `q` exactly when `u` is a continuation cylinder from `x₀` to `x₁` with values in `Q`. -/
theorem mem_continuationCylinderSpace_iff_mem_unstableSet_inter_stableSet
    (h : hω.IsFloerHomotopy r G J) (hp : p.val.1 = ⊥) (hx₀ : ∀ z, p.val.2 z = x₀ z.2)
    (hq : q.val.1 = ⊤) (hx₁ : ∀ z, q.val.2 z = x₁ z.2) {u : C(ℝ × ℝ, M)} :
    u ∈ continuationCylinderSpace ω G J Q x₀ x₁ ↔
      ∃ hu : ((0, u) : EReal × C(ℝ × ℝ, M)) ∈ shiftedCylinderSpace ω r G J Q,
        ⟨(0, u), hu⟩ ∈ (shiftedCylinderFlow ω r G J Q).unstableSet p ∩
          (shiftedCylinderFlow ω r G J Q).stableSet q := by
  have hp' : ∀ c, shiftedCylinderFlow ω r G J Q c p = p :=
    forall_shiftedCylinderFlow_eq_iff.2 ⟨.inl hp, fun _ _ ↦ by rw [hx₀, hx₀]⟩
  have hq' : ∀ c, shiftedCylinderFlow ω r G J Q c q = q :=
    forall_shiftedCylinderFlow_eq_iff.2 ⟨.inr hq, fun _ _ ↦ by rw [hx₁, hx₁]⟩
  -- Both limits are limits of the loops, since the shifts `0 + c` tend to `∓∞`.
  simp only [mem_continuationCylinderSpace, mem_inter_iff, Flow.mem_unstableSet, Flow.mem_stableSet,
    tendsto_shiftedCylinderFlow_iff_forall_tendsto_prod
      (fun _ ↦ tendsto_fst.atBot_add tendsto_snd) hp',
    tendsto_shiftedCylinderFlow_iff_forall_tendsto_prod
      (fun _ ↦ tendsto_fst.atTop_add tendsto_snd) hq',
    hp, hq, hx₀, hx₁, zero_add, EReal.tendsto_coe_atBot, EReal.tendsto_coe_atTop, true_and]
  constructor
  · rintro ⟨hu, huQ⟩
    exact ⟨mem_shiftedCylinderSpace.2 (h.isShiftedFloerCylinder_zero hu.contMDiff_one
      hu.apply_add_one huQ hu.isComplexLinearMap), hu.tendsto_atBot, hu.tendsto_atTop⟩
  · rintro ⟨hu, hup, huq⟩
    have hu' := mem_shiftedCylinderSpace.1 hu
    exact ⟨⟨hu'.contMDiff.of_le (by simp), hu'.apply_add_one,
      by simpa only [shiftPoint_zero] using hu'.isComplexLinearMap, hup, huq⟩, hu'.mem⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The shifts along an orbit from `-∞` to `+∞` are finite. -/
theorem _root_.TauCeti.SmoothTwoForm.exists_fst_eq_coe_of_mem_unstableSet_inter_stableSet
    (hp : p.val.1 = ⊥) (hq : q.val.1 = ⊤) {x : shiftedCylinderSpace ω r G J Q}
    (hx : x ∈ (shiftedCylinderFlow ω r G J Q).unstableSet p ∩
      (shiftedCylinderFlow ω r G J Q).stableSet q) : ∃ s : ℝ, x.val.1 = s := by
  rcases fst_eq_bot_or_eq_coe_or_eq_top_of_mem_unstableSet_inter_stableSet hx with h | h | h
  · exact absurd (hq.symm.trans h.2.2) top_ne_bot
  · exact h.1
  · exact absurd (hp.symm.trans h.2.1) bot_ne_top

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The function `-tanh σ` of the shift is continuous. -/
private theorem continuousOn_neg_tanh (S : Set (shiftedCylinderSpace ω r G J Q)) :
    ContinuousOn (fun x : shiftedCylinderSpace ω r G J Q ↦ -EReal.tanh x.val.1) S :=
  (EReal.continuous_tanh.comp (continuous_fst.comp continuous_subtypeVal)).neg.continuousOn

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Along an orbit from `-∞` to `+∞` the function `-tanh σ` of the shift decreases strictly. -/
private theorem strictAnti_neg_tanh (hp : p.val.1 = ⊥) (hq : q.val.1 = ⊤)
    (x : shiftedCylinderSpace ω r G J Q)
    (hx : x ∈ (shiftedCylinderFlow ω r G J Q).unstableSet p ∩
      (shiftedCylinderFlow ω r G J Q).stableSet q) :
    StrictAnti fun c ↦ -EReal.tanh (shiftedCylinderFlow ω r G J Q c x).val.1 := by
  obtain ⟨s, hs⟩ := exists_fst_eq_coe_of_mem_unstableSet_inter_stableSet hp hq hx
  intro a b hab
  simp only [fst_shiftedCylinderFlow, hs, ← EReal.coe_add, neg_lt_neg_iff, EReal.tanh_lt_tanh_iff]
  exact EReal.coe_lt_coe (by simpa using hab)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- An orbit from `-∞` to `+∞` passes through the shift `0`. -/
private theorem exists_neg_tanh_eq_zero (hp : p.val.1 = ⊥) (hq : q.val.1 = ⊤)
    (x : shiftedCylinderSpace ω r G J Q)
    (hx : x ∈ (shiftedCylinderFlow ω r G J Q).unstableSet p ∩
      (shiftedCylinderFlow ω r G J Q).stableSet q) :
    ∃ c, -EReal.tanh (shiftedCylinderFlow ω r G J Q c x).val.1 = 0 := by
  obtain ⟨s, hs⟩ := exists_fst_eq_coe_of_mem_unstableSet_inter_stableSet hp hq hx
  refine ⟨-s, ?_⟩
  rw [fst_shiftedCylinderFlow, hs, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, EReal.tanh_zero,
    neg_zero]

variable (h : hω.IsFloerHomotopy r G J) (hp : p.val.1 = ⊥)
  (hx₀ : ∀ z, p.val.2 z = x₀ z.2) (hq : q.val.1 = ⊤) (hx₁ : ∀ z, q.val.2 z = x₁ z.2)

/-- The points at shift `0` of the orbits from `p` to `q`, as continuation cylinders. -/
private noncomputable def shiftZeroHomeomorph :
    ↥((shiftedCylinderFlow ω r G J Q).unstableSet p ∩ (shiftedCylinderFlow ω r G J Q).stableSet q ∩
        {x | -EReal.tanh x.val.1 = 0}) ≃ₜ continuationCylinderSpace ω G J Q x₀ x₁ where
  toFun x := ⟨x.val.val.2, (h.mem_continuationCylinderSpace_iff_mem_unstableSet_inter_stableSet
    hp hx₀ hq hx₁).2 (by
      obtain ⟨⟨⟨σ, u⟩, hu⟩, hx, hσ⟩ := x
      obtain rfl : σ = 0 := by simpa using hσ
      exact ⟨hu, hx⟩)⟩
  invFun u :=
    have hu := (h.mem_continuationCylinderSpace_iff_mem_unstableSet_inter_stableSet
      hp hx₀ hq hx₁).1 u.property
    ⟨⟨(0, u.val), hu.choose⟩, hu.choose_spec, by simp⟩
  left_inv x := by
    obtain ⟨⟨⟨σ, u⟩, hu⟩, hx, hσ⟩ := x
    obtain rfl : σ = 0 := by simpa using hσ
    rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_snd.comp
    (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  continuous_invFun := ((continuous_const.prodMk continuous_subtypeVal).subtype_mk _).subtype_mk _

/-- The inverse sends a continuation cylinder `u` to the point `(0, u)`. -/
private theorem coe_shiftZeroHomeomorph_symm_apply (u : continuationCylinderSpace ω G J Q x₀ x₁) :
    ((h.shiftZeroHomeomorph hp hx₀ hq hx₁).symm u).val.val = (0, u.val) :=
  rfl

/-- **The connecting orbits from `-∞` to `+∞` are the product of `ℝ` with the space of continuation
cylinders.** Let `p` and `q` be the rest points over `-∞` and `+∞` of the loops `x₀` and `x₁`. A
point `(s, u)` on an orbit from `p` to `q` is sent to the pair of its shift `s`, which is finite,
and of the continuation cylinder `u(· - s, ·)`. -/
noncomputable def connectingOrbitHomeomorph :
    ↥((shiftedCylinderFlow ω r G J Q).unstableSet p ∩
        (shiftedCylinderFlow ω r G J Q).stableSet q) ≃ₜ
      ℝ × continuationCylinderSpace ω G J Q x₀ x₁ :=
  (Flow.homeomorphProdLevelSlice (Flow.isInvariant_unstableSet_inter_stableSet _ p q)
    (continuousOn_neg_tanh _) (strictAnti_neg_tanh hp hq) (exists_neg_tanh_eq_zero hp hq)).trans
      ((Homeomorph.refl ℝ).prodCongr (h.shiftZeroHomeomorph hp hx₀ hq hx₁))

/-- The inverse sends `(s, u)` to the translate of `u` by `s`, at the shift `s`. -/
@[simp]
theorem coe_connectingOrbitHomeomorph_symm_apply
    (y : ℝ × continuationCylinderSpace ω G J Q x₀ x₁) :
    ((h.connectingOrbitHomeomorph hp hx₀ hq hx₁).symm y).val.val =
      ((y.1 : EReal), translationFlow ((1, 0) : ℝ × ℝ) y.1 y.2.val) := by
  rw [connectingOrbitHomeomorph, Homeomorph.symm_trans_apply,
    Flow.homeomorphProdLevelSlice_symm_apply, Homeomorph.prodCongr_symm, Homeomorph.coe_prodCongr,
    Prod.map_fst, Prod.map_snd, Homeomorph.refl_symm, Homeomorph.refl_apply, id_eq]
  refine Prod.ext ?_ ?_
  · rw [fst_shiftedCylinderFlow, coe_shiftZeroHomeomorph_symm_apply, zero_add]
  · rw [snd_shiftedCylinderFlow, coe_shiftZeroHomeomorph_symm_apply]

/-- The first coordinate of a point on an orbit from `-∞` to `+∞` is its shift. -/
@[simp]
theorem coe_connectingOrbitHomeomorph_fst
    (x : ↥((shiftedCylinderFlow ω r G J Q).unstableSet p ∩
      (shiftedCylinderFlow ω r G J Q).stableSet q)) :
    ((h.connectingOrbitHomeomorph hp hx₀ hq hx₁ x).1 : EReal) = x.val.val.1 := by
  have h' := h.coe_connectingOrbitHomeomorph_symm_apply hp hx₀ hq hx₁
    (h.connectingOrbitHomeomorph hp hx₀ hq hx₁ x)
  rw [Homeomorph.symm_apply_apply] at h'
  exact (congrArg Prod.fst h').symm

/-- The second coordinate of a point on an orbit from `-∞` to `+∞` is its cylinder, translated back
to the shift `0`. -/
@[simp]
theorem coe_connectingOrbitHomeomorph_snd
    (x : ↥((shiftedCylinderFlow ω r G J Q).unstableSet p ∩
      (shiftedCylinderFlow ω r G J Q).stableSet q)) :
    ((h.connectingOrbitHomeomorph hp hx₀ hq hx₁ x).2 : C(ℝ × ℝ, M)) =
      translationFlow ((1, 0) : ℝ × ℝ) (-(h.connectingOrbitHomeomorph hp hx₀ hq hx₁ x).1)
        x.val.val.2 := by
  have h' := h.coe_connectingOrbitHomeomorph_symm_apply hp hx₀ hq hx₁
    (h.connectingOrbitHomeomorph hp hx₀ hq hx₁ x)
  rw [Homeomorph.symm_apply_apply] at h'
  rw [congrArg Prod.snd h', ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]

/-- In these coordinates the translation flow is the addition on `ℝ`, and it fixes the continuation
cylinder. -/
@[simp]
theorem connectingOrbitHomeomorph_shiftedCylinderFlow (c : ℝ)
    (x : ↥((shiftedCylinderFlow ω r G J Q).unstableSet p ∩
      (shiftedCylinderFlow ω r G J Q).stableSet q)) :
    h.connectingOrbitHomeomorph hp hx₀ hq hx₁
        ((shiftedCylinderFlow ω r G J Q).restrict
          (Flow.isInvariant_unstableSet_inter_stableSet _ p q) c x) =
      (c + (h.connectingOrbitHomeomorph hp hx₀ hq hx₁ x).1,
        (h.connectingOrbitHomeomorph hp hx₀ hq hx₁ x).2) := by
  simp only [connectingOrbitHomeomorph, Homeomorph.trans_apply, Flow.homeomorphProdLevelSlice_flow,
    Homeomorph.coe_prodCongr, Prod.map_apply', Homeomorph.refl_apply, id_eq]

/-- **Orbits from `-∞` to `+∞` modulo translations are continuation cylinders.** Let `p` and `q` be
the rest points over `-∞` and `+∞` of the loops `x₀` and `x₁`. The space of unparametrized orbits
from `p` to `q` is homeomorphic to the space of continuation cylinders from `x₀` to `x₁` with values
in `Q`: an orbit is sent to its cylinder at the shift `0`. -/
noncomputable def connectingOrbitQuotientHomeomorph :
    Quotient (Flow.connectingOrbitSetoid (shiftedCylinderFlow ω r G J Q) p q) ≃ₜ
      continuationCylinderSpace ω G J Q x₀ x₁ :=
  (Flow.orbitQuotientHomeomorphLevelSlice (Flow.isInvariant_unstableSet_inter_stableSet _ p q)
    (continuousOn_neg_tanh _) (strictAnti_neg_tanh hp hq) (exists_neg_tanh_eq_zero hp hq)).trans
      (h.shiftZeroHomeomorph hp hx₀ hq hx₁)

/-- The inverse sends a continuation cylinder `u` to the class of the orbit through `(0, u)`. -/
@[simp]
theorem connectingOrbitQuotientHomeomorph_symm_apply
    (u : continuationCylinderSpace ω G J Q x₀ x₁) :
    (h.connectingOrbitQuotientHomeomorph hp hx₀ hq hx₁).symm u =
      Quotient.mk _ ((h.connectingOrbitHomeomorph hp hx₀ hq hx₁).symm (0, u)) := by
  rw [connectingOrbitQuotientHomeomorph, Homeomorph.symm_trans_apply,
    Flow.orbitQuotientHomeomorphLevelSlice_symm_apply]
  refine congrArg _ (Subtype.ext (Subtype.ext ?_))
  rw [coe_connectingOrbitHomeomorph_symm_apply, Flow.map_zero_apply, EReal.coe_zero,
    coe_shiftZeroHomeomorph_symm_apply]

/-- The class of a point on an orbit from `-∞` to `+∞` is sent to the cylinder of the point,
translated back to the shift `0`. -/
@[simp]
theorem connectingOrbitQuotientHomeomorph_mk
    (x : ↥((shiftedCylinderFlow ω r G J Q).unstableSet p ∩
      (shiftedCylinderFlow ω r G J Q).stableSet q)) :
    h.connectingOrbitQuotientHomeomorph hp hx₀ hq hx₁ (Quotient.mk _ x) =
      (h.connectingOrbitHomeomorph hp hx₀ hq hx₁ x).2 := by
  rw [← Homeomorph.eq_symm_apply, connectingOrbitQuotientHomeomorph_symm_apply, Quotient.eq,
    Flow.orbitRelOn_apply]
  -- The two points differ by the translation by the shift of `x`.
  refine ⟨(h.connectingOrbitHomeomorph hp hx₀ hq hx₁ x).1, Subtype.ext (Prod.ext ?_ ?_)⟩
  · rw [fst_shiftedCylinderFlow, coe_connectingOrbitHomeomorph_symm_apply,
      ← coe_connectingOrbitHomeomorph_fst h hp hx₀ hq hx₁, EReal.coe_zero, zero_add]
  · rw [snd_shiftedCylinderFlow, coe_connectingOrbitHomeomorph_symm_apply,
      coe_connectingOrbitHomeomorph_snd, ← Flow.map_add, ← Flow.map_add, add_zero, add_neg_cancel,
      Flow.map_zero_apply]

end ConnectingOrbit

end IsNondegenerate.IsFloerHomotopy

end TauCeti.SmoothTwoForm
