/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Basic
public import TauCeti.Topology.Homotopy.LocallyEquiconnected.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.OfCompactT2

/-!
# Cap classes of converging and breaking cylinders

A cylinder `u : ℝ × ℝ → M` whose loops converge to loops `γ₀` at `s → -∞` and `γ₁` at `s → ∞`
sweeps out a free homotopy of loops from `γ₁` to `γ₀` (`TauCeti.cylinderLoopHomotopy`), along which
cap classes of `γ₁` lift to cap classes of `γ₀`
(`TauCeti.Floer.SphericalCapClass.transportAlong`); for Floer cylinders between periodic orbits
this lift gives the class of the cylinder relative to caps of its ends
(`TauCeti.Floer.cylinderClass`). The coefficients of capped Floer theory are indexed by these
classes, so the classes must be conserved by the limits of compactness theorems: when Floer
cylinders converge, without breaking, to a cylinder, they have its class, and when they break into
two cylinders at an intermediate orbit, their class is the sum of the classes of the two pieces.
This file proves both statements for continuous cylinders in a locally equiconnected space,
such as a closed manifold (`Manifold.locallyEquiconnectedSpace`), under the convergence that
compactness theorems provide. Closeness of points of `M` is measured by the neighbourhoods of the
diagonal of `M × M`; on a compact Hausdorff space these are the entourages of its unique uniform
structure, so this is uniform convergence.

* **Close free homotopies transport caps alike.** If an equiconnecting map `l` of `M`
  (`TauCeti.IsEquiconnecting`) is defined at every pair `(F p, G p)` of values of two free
  homotopies of loops `F` and `G` with the same ends, then `p ↦ l (F p, G p) μ` deforms `F` into
  `G` through free homotopies with the same ends, so lifting caps along `F` and along `G` agrees
  (`TauCeti.Floer.RawCap.transportAlong_eq_of_isEquiconnecting`,
  `TauCeti.Floer.SphericalCapClass.transportAlong_eq_of_isEquiconnecting`). Hence free homotopies
  converging to each other uniformly eventually transport caps alike
  (`TauCeti.Floer.SphericalCapClass.eventually_transportAlong_eq`).
* **Convergence without breaking.** If the cylinders `u_k` converge uniformly to a cylinder `g`
  with the same asymptotic loops after translations `τ_k`, that is `u_k(s + τ_k, t) → g(s, t)`
  uniformly on `ℝ × [0, 1]`, then eventually lifting caps along `u_k` is lifting caps along `g`
  (`TauCeti.Floer.SphericalCapClass.eventually_transportAlong_cylinderLoopHomotopy_eq`): the
  translation is a reparametrization of the time of the free homotopy of `g`, which does not change
  the lift.
* **Breaking into two cylinders.** Let `g₁` have the loop `γ'` at `-∞` and `γ₁` at `∞`, and `g₀` the
  loop `γ₀` at `-∞` and `γ'` at `∞`. If, for cuts `m_k` with `m_k - τ₀_k → ∞` and `τ₁_k - m_k → ∞`,
  the cylinders `u_k` are uniformly close to `g₀(s - τ₀_k, t)` below the cut and to
  `g₁(s - τ₁_k, t)` above it, as a sequence converging to the broken trajectory `(g₁, g₀)` is,
  then eventually lifting caps along `u_k` is lifting them along `g₁` and then along `g₀`
  (`TauCeti.Floer.SphericalCapClass.eventually_transportAlong_cylinderLoopHomotopy_eq_trans`). The
  comparison is the concatenation of the free homotopies of `g₁` and `g₀`, read along the mean
  `(sigmoid (r + τ₁_k) + sigmoid (r + τ₀_k)) / 2` of the two translated logit coordinates, which is
  uniformly close to the loops of `u_k` by uniform continuity of the concatenation.

For cylinders between periodic orbits these give the conservation of classes under convergence
(`TauCeti.Floer.eventually_cylinderClass_transportAlong_cylinderLoopHomotopy_eq`) and their
additivity under breaking, for any cap class of the orbit at which the cylinders break
(`TauCeti.Floer.eventually_cylinderClass_transportAlong_cylinderLoopHomotopy_eq_add`): the geometric
counterpart of the breaking law `TauCeti.Floer.OrbitCapClass.cylinderClass_transportAlong_trans` for
homotopies.

## Main results

* `TauCeti.Floer.SphericalCapClass.transportAlong_eq_of_isEquiconnecting`,
  `TauCeti.Floer.SphericalCapClass.eventually_transportAlong_eq`: close free homotopies of loops
  transport caps alike.
* `TauCeti.Floer.SphericalCapClass.eventually_transportAlong_cylinderLoopHomotopy_eq`,
  `TauCeti.Floer.eventually_cylinderClass_transportAlong_cylinderLoopHomotopy_eq`: cylinders
  converging after translation to a cylinder eventually have its class.
* `TauCeti.Floer.SphericalCapClass.eventually_transportAlong_cylinderLoopHomotopy_eq_trans`,
  `TauCeti.Floer.eventually_cylinderClass_transportAlong_cylinderLoopHomotopy_eq_add`: cylinders
  breaking into two cylinders eventually have the sum of their classes.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 12.1, on capped orbits and the classes of Floer
  cylinders.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, §3.1, on convergence to broken trajectories.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory ContinuousMap Filter Set Topology unitInterval
open scoped SetRel Topology.Homotopy Uniformity

namespace TauCeti.Floer

/-! ### Close free homotopies of loops -/

section Close

variable {X : Type*} [TopologicalSpace X] {x y : X} {γ₀ : Path x x} {γ₁ : Path y y}
  {W : Set (X × X)} {l : X × X → I → X}

/-- The free homotopies of loops `p ↦ l (F p, G p) μ`, `μ ∈ [0, 1]`, joining `F` to `G` along the
connecting paths of an equiconnecting map `l` defined at every pair of values of `F` and `G`. -/
private def equiconnectingHomotopy (hl : IsEquiconnecting W l)
    (F G : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (hFG : ∀ p, (F p, G p) ∈ W) (μ : I) :
    HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1 where
  toFun p := l (F p, G p) μ
  continuous_toFun := hl.continuous_comp F.continuous G.continuous continuous_const hFG
  map_zero_left t := by simp [hl.apply_self]
  map_one_left t := by simp [hl.apply_self]
  prop' r := by
    have hF : F (r, 0) = F (r, 1) := by simpa using F.prop r
    have hG : G (r, 0) = G (r, 1) := by simpa using G.prop r
    simp [hF, hG]

private theorem equiconnectingHomotopy_apply (hl : IsEquiconnecting W l)
    (F G : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (hFG : ∀ p, (F p, G p) ∈ W) (μ : I) (p : I × I) :
    equiconnectingHomotopy hl F G hFG μ p = l (F p, G p) μ :=
  (rfl)

namespace RawCap

/-- **Close free homotopies of loops transport raw caps alike.** If an equiconnecting map `l` is
defined at every pair `(F p, G p)` of values of two free homotopies of loops `F` and `G` from `γ₀`
to `γ₁`, then lifting a raw cap of `γ₀` along `F` and along `G` gives the same raw cap of `γ₁`:
the connecting paths of `l` deform `F` into `G` through free homotopies with the same ends. -/
theorem transportAlong_eq_of_isEquiconnecting (hl : IsEquiconnecting W l)
    {F G : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1}
    (hFG : ∀ p, (F p, G p) ∈ W) (D : RawCap γ₀) :
    transportAlong F D = transportAlong G D := by
  have h₀ : equiconnectingHomotopy hl F G hFG 0 = F := HomotopyWith.ext fun p => by
    rw [equiconnectingHomotopy_apply, hl.apply_zero _ (hFG p)]
  have h₁ : equiconnectingHomotopy hl F G hFG 1 = G := HomotopyWith.ext fun p => by
    rw [equiconnectingHomotopy_apply, hl.apply_one _ (hFG p)]
  have h := transportAlong_eq_of_continuous (equiconnectingHomotopy hl F G hFG) (by
    simp only [equiconnectingHomotopy_apply]
    exact hl.continuous_comp (F.continuous.comp continuous_snd) (G.continuous.comp continuous_snd)
      continuous_fst fun q => hFG q.2) D
  rwa [h₀, h₁] at h

end RawCap

end Close

namespace SphericalCapClass

section Close

variable {X : Type} [TopologicalSpace X] {x y : X} {γ₀ : Path x x} {γ₁ : Path y y}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}

/-- **Close free homotopies of loops transport cap classes alike.** If an equiconnecting map `l`
is defined at every pair `(F p, G p)` of values of two free homotopies of loops `F` and `G` from
`γ₀` to `γ₁`, then lifting cap classes along `F` and along `G` agrees. -/
theorem transportAlong_eq_of_isEquiconnecting {W : Set (X × X)} {l : X × X → I → X}
    (hl : IsEquiconnecting W l)
    {F G : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1}
    (hFG : ∀ p, (F p, G p) ∈ W) (q : SphericalCapClass ω c γ₀) :
    transportAlong F q = transportAlong G q := by
  induction q using induction_on with | h D =>
  rw [transportAlong_mk, transportAlong_mk, RawCap.transportAlong_eq_of_isEquiconnecting hl hFG]

/-- **Uniformly close free homotopies of loops eventually transport cap classes alike.** In a
locally equiconnected space, if free homotopies of loops `F k` and `G k` from `γ₀` to `γ₁` become
uniformly close, in that for every neighbourhood `W` of the diagonal eventually every pair of
values `(F k p, G k p)` lies in `W`, then eventually lifting cap classes along `F k` and along
`G k` agrees. -/
theorem eventually_transportAlong_eq [LocallyEquiconnectedSpace X] {ι : Type*} {l : Filter ι}
    {F G : ι → HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1}
    (hFG : ∀ W ∈ 𝓝ˢ (diagonal X), ∀ᶠ k in l, ∀ p, (F k p, G k p) ∈ W) :
    ∀ᶠ k in l, transportAlong (ω := ω) (c := c) (F k) = transportAlong (G k) := by
  obtain ⟨W, e, he⟩ := LocallyEquiconnectedSpace.exists_isEquiconnecting (X := X)
  filter_upwards [hFG W (he.isOpen.mem_nhdsSet.2 he.diagonal_subset)] with k hk
  exact funext (transportAlong_eq_of_isEquiconnecting he hk)

end Close

end SphericalCapClass

/-! ### Reading cylinders along translated logit coordinates -/

section Reparam

/-- The mean `(sigmoid (r + a) + sigmoid (r + b)) / 2` of two translates of the sigmoid, as a
point of the unit interval. -/
private def sigmoidMean (a b r : ℝ) : I :=
  ⟨(Real.sigmoid (r + a) + Real.sigmoid (r + b)) / 2, by
    constructor <;>
      linarith [Real.sigmoid_pos (r + a), Real.sigmoid_pos (r + b),
        Real.sigmoid_le_one (r + a), Real.sigmoid_le_one (r + b)]⟩

private theorem coe_sigmoidMean (a b r : ℝ) :
    (sigmoidMean a b r : ℝ) = (Real.sigmoid (r + a) + Real.sigmoid (r + b)) / 2 :=
  (rfl)

private theorem continuous_sigmoidMean (a b : ℝ) : Continuous (sigmoidMean a b) :=
  ((_root_.continuous_sigmoid.comp (continuous_id.add continuous_const)).add
    (_root_.continuous_sigmoid.comp (continuous_id.add continuous_const))).div_const 2
    |>.subtype_mk _

private theorem tendsto_sigmoidMean_atBot (a b : ℝ) :
    Tendsto (sigmoidMean a b) atBot (𝓝 0) := by
  refine tendsto_subtype_rng.2 ?_
  have h := ((Real.tendsto_sigmoid_atBot.comp (tendsto_atBot_add_const_right _ a tendsto_id)).add
    (Real.tendsto_sigmoid_atBot.comp (tendsto_atBot_add_const_right _ b tendsto_id))).div_const 2
  simp only [coe_sigmoidMean, Set.Icc.coe_zero]
  simpa [Function.comp_def] using h

private theorem tendsto_sigmoidMean_atTop (a b : ℝ) :
    Tendsto (sigmoidMean a b) atTop (𝓝 1) := by
  refine tendsto_subtype_rng.2 ?_
  have h := ((Real.tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_right _ a tendsto_id)).add
    (Real.tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_right _ b tendsto_id))).div_const 2
  simp only [coe_sigmoidMean, Set.Icc.coe_one]
  norm_num [Function.comp_def] at h
  exact h

/-- The reparametrization of the unit interval which reads the logit coordinate `r` at the mean
`(sigmoid (r + a) + sigmoid (r + b)) / 2` of two of its translates. -/
private def sigmoidMeanPath (a b : ℝ) : Path (0 : I) 1 :=
  Path.ofTendstoAtBotAtTop (continuous_sigmoidMean a b) (tendsto_sigmoidMean_atBot a b)
    (tendsto_sigmoidMean_atTop a b)

private theorem sigmoidMeanPath_symm_sigmoid (a b s : ℝ) :
    sigmoidMeanPath a b (σ (sigmoid s)) = sigmoidMean a b (-s) := by
  rw [← sigmoid_neg, sigmoidMeanPath, Path.ofTendstoAtBotAtTop_apply_sigmoid]

/-- The mean of a translate of the sigmoid with itself is that translate: at the point
`1 - sigmoid s`, reading the logit coordinate translated by `a` gives `1 - sigmoid (s - a)`. -/
private theorem sigmoidMean_self_neg (a s : ℝ) : sigmoidMean a a (-s) = σ (sigmoid (s - a)) := by
  ext
  rw [coe_sigmoidMean, coe_symm_eq, coe_sigmoid, show -s + a = -(s - a) by ring, Real.sigmoid_neg]
  ring

/-- A point of the unit interval is an end point or the point `1 - sigmoid s` for a height `s`,
at which the free homotopy of a cylinder passes through its loop at height `s`. -/
private theorem eq_zero_or_eq_one_or_exists_eq_symm_sigmoid (τ : I) :
    τ = 0 ∨ τ = 1 ∨ ∃ s, τ = σ (sigmoid s) := by
  rcases eq_or_ne τ 0 with rfl | h₀
  · exact .inl rfl
  rcases eq_or_ne τ 1 with rfl | h₁
  · exact .inr (.inl rfl)
  have hmem : σ τ ∈ range sigmoid := by
    rw [range_sigmoid]
    exact ⟨unitInterval.pos_iff_ne_zero.2 (mt symm_eq_zero.1 h₁),
      unitInterval.lt_one_iff_ne_one.2 (mt symm_eq_one.1 h₀)⟩
  obtain ⟨s, hs⟩ := hmem
  exact .inr (.inr ⟨s, by rw [hs, symm_symm]⟩)

end Reparam

/-! ### Converging and breaking cylinders -/

section Cylinder

variable {M : Type} [TopologicalSpace M] {x₀ x₁ : M} {γ₀ : Path x₀ x₀} {γ₁ : Path x₁ x₁}
  {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → M}

section Trans

variable {x' : M} {γ' : Path x' x'} {g₀ g₁ : ℝ × ℝ → M} (hg₀ : Continuous g₀)
  (hg₀per : ∀ s, g₀ (s, 0) = g₀ (s, 1))
  (hg₀₀ : Tendsto (cylinderLoops g₀ hg₀) atBot (𝓝 γ₀.toContinuousMap))
  (hg₀₁ : Tendsto (cylinderLoops g₀ hg₀) atTop (𝓝 γ'.toContinuousMap)) (hg₁ : Continuous g₁)
  (hg₁per : ∀ s, g₁ (s, 0) = g₁ (s, 1))
  (hg₁₀ : Tendsto (cylinderLoops g₁ hg₁) atBot (𝓝 γ'.toContinuousMap))
  (hg₁₁ : Tendsto (cylinderLoops g₁ hg₁) atTop (𝓝 γ₁.toContinuousMap))

include hg₁per hg₁₀ hg₁₁ in
/-- The concatenation of the free homotopies of a cylinder `g₁` with ends `γ'` at `-∞` and `γ₁` at
`∞` and a cylinder `g₀` with ends `γ₀` and `γ'` passes through the loop of `g₁` at height `s` at the
parameter `(1 - sigmoid s) / 2`. -/
private theorem trans_cylinderLoopHomotopy_apply_of_coe_eq_one_sub (s : ℝ) {y : I}
    (hy : (y : ℝ) = (1 - Real.sigmoid s) / 2) (t : I) :
    ((cylinderLoopHomotopy hg₁ hg₁per hg₁₀ hg₁₁).trans
      (cylinderLoopHomotopy hg₀ hg₀per hg₀₀ hg₀₁)) (y, t) = g₁ (s, t) := by
  rw [HomotopyWith.trans_apply, ← cylinderLoopHomotopy_apply_symm_sigmoid hg₁ hg₁per hg₁₀ hg₁₁ s t]
  split_ifs with h
  swap
  · exact absurd (by rw [hy]; linarith [Real.sigmoid_pos s]) h
  congr 2
  ext
  simp only [coe_symm_eq, coe_sigmoid, hy]
  ring

include hg₀per hg₀₀ hg₀₁ in
/-- The concatenation of the free homotopies of a cylinder `g₁` with ends `γ'` at `-∞` and `γ₁` at
`∞` and a cylinder `g₀` with ends `γ₀` and `γ'` passes through the loop of `g₀` at height `s` at the
parameter `(2 - sigmoid s) / 2`. -/
private theorem trans_cylinderLoopHomotopy_apply_of_coe_eq_two_sub (s : ℝ) {y : I}
    (hy : (y : ℝ) = (2 - Real.sigmoid s) / 2) (t : I) :
    ((cylinderLoopHomotopy hg₁ hg₁per hg₁₀ hg₁₁).trans
      (cylinderLoopHomotopy hg₀ hg₀per hg₀₀ hg₀₁)) (y, t) = g₀ (s, t) := by
  rw [HomotopyWith.trans_apply, ← cylinderLoopHomotopy_apply_symm_sigmoid hg₀ hg₀per hg₀₀ hg₀₁ s t]
  split_ifs with h
  · exact absurd h (by rw [hy]; linarith [Real.sigmoid_lt_one s])
  congr 2
  ext
  simp only [coe_symm_eq, coe_sigmoid, hy]
  ring

/-- **The comparison at one member of a breaking sequence.** Let `u` be close, for a
neighbourhood `V` of the diagonal, to `g₀(s - τ₀, t)` below the cut `m` and to `g₁(s - τ₁, t)`
above it, and let `δ` be a modulus of continuity of the concatenation `T` of the free homotopies of
`g₁` and `g₀` for `V`, with `sigmoid (τ₀ - m) < δ` and `sigmoid (m - τ₁) < δ`. Then the free
homotopy of `u` is `V ○ V`-close to `T` read along the mean of the logit coordinates translated by
`τ₁` and `τ₀`. -/
private theorem mem_cylinderLoopHomotopy_trans_reparamTime {u : ℝ × ℝ → M} (hu : Continuous u)
    (hper : ∀ s, u (s, 0) = u (s, 1))
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 γ₁.toContinuousMap)) {τ₀ τ₁ m δ : ℝ}
    {V W : Set (M × M)} (hVW : V ○ V ⊆ W) (hW : ∀ z, (z, z) ∈ W)
    (hδ : ∀ y z t : I, dist y z < δ →
      (((cylinderLoopHomotopy hg₁ hg₁per hg₁₀ hg₁₁).trans
          (cylinderLoopHomotopy hg₀ hg₀per hg₀₀ hg₀₁)) (y, t),
        ((cylinderLoopHomotopy hg₁ hg₁per hg₁₀ hg₁₁).trans
          (cylinderLoopHomotopy hg₀ hg₀per hg₀₀ hg₀₁)) (z, t)) ∈ V)
    (hδ₀ : Real.sigmoid (τ₀ - m) < δ) (hδ₁ : Real.sigmoid (m - τ₁) < δ)
    (hu₀ : ∀ s ≤ m, ∀ t : I, (u (s, t), g₀ (s - τ₀, t)) ∈ V)
    (hu₁ : ∀ s, m ≤ s → ∀ t : I, (u (s, t), g₁ (s - τ₁, t)) ∈ V) (p : I × I) :
    (cylinderLoopHomotopy hu hper h₀ h₁ p,
      ((cylinderLoopHomotopy hg₁ hg₁per hg₁₀ hg₁₁).trans
          (cylinderLoopHomotopy hg₀ hg₀per hg₀₀ hg₀₁)).reparamTime (sigmoidMeanPath τ₁ τ₀)
        (sigmoidMeanPath τ₁ τ₀).continuous (sigmoidMeanPath τ₁ τ₀).source
        (sigmoidMeanPath τ₁ τ₀).target p) ∈ W := by
  obtain ⟨r, t⟩ := p
  rcases eq_zero_or_eq_one_or_exists_eq_symm_sigmoid r with rfl | rfl | ⟨s, rfl⟩
  · simpa using hW (γ₁ t)
  · simpa using hW (γ₀ t)
  rw [HomotopyWith.reparamTime_apply, sigmoidMeanPath_symm_sigmoid,
    cylinderLoopHomotopy_apply_symm_sigmoid]
  -- the sigmoid at the reflected height: `sigmoid (-s + a) = 1 - sigmoid (s - a)`
  have hneg : ∀ a, Real.sigmoid (-s + a) = 1 - Real.sigmoid (s - a) := fun a => by
    rw [← Real.sigmoid_neg]
    ring_nf
  rcases le_total m s with hs | hs
  · -- above the cut, `u` is close to `g₁` read at `(1 - sigmoid (s - τ₁)) / 2`
    obtain ⟨y, hy⟩ : ∃ y : I, (y : ℝ) = (1 - Real.sigmoid (s - τ₁)) / 2 :=
      ⟨⟨_, by constructor <;> linarith [Real.sigmoid_pos (s - τ₁), Real.sigmoid_le_one (s - τ₁)]⟩,
        rfl⟩
    refine hVW (SetRel.prodMk_mem_comp (hu₁ s hs t) ?_)
    rw [← trans_cylinderLoopHomotopy_apply_of_coe_eq_one_sub hg₀ hg₀per hg₀₀ hg₀₁ hg₁ hg₁per hg₁₀
      hg₁₁ _ hy t]
    refine hδ _ _ _ ?_
    rw [Subtype.dist_eq, Real.dist_eq, hy, coe_sigmoidMean, hneg, hneg,
      show (1 - Real.sigmoid (s - τ₁)) / 2 - (1 - Real.sigmoid (s - τ₁) +
        (1 - Real.sigmoid (s - τ₀))) / 2 = -((1 - Real.sigmoid (s - τ₀)) / 2) by ring, abs_neg,
      abs_of_pos (by linarith [Real.sigmoid_lt_one (s - τ₀)]), ← hneg]
    linarith [Real.sigmoid_le (show -s + τ₀ ≤ τ₀ - m by linarith), Real.sigmoid_pos (-s + τ₀)]
  · -- below the cut, `u` is close to `g₀` read at `(2 - sigmoid (s - τ₀)) / 2`
    obtain ⟨y, hy⟩ : ∃ y : I, (y : ℝ) = (2 - Real.sigmoid (s - τ₀)) / 2 :=
      ⟨⟨_, by constructor <;> linarith [Real.sigmoid_pos (s - τ₀), Real.sigmoid_le_one (s - τ₀)]⟩,
        rfl⟩
    refine hVW (SetRel.prodMk_mem_comp (hu₀ s hs t) ?_)
    rw [← trans_cylinderLoopHomotopy_apply_of_coe_eq_two_sub hg₀ hg₀per hg₀₀ hg₀₁ hg₁ hg₁per hg₁₀
      hg₁₁ _ hy t]
    refine hδ _ _ _ ?_
    rw [Subtype.dist_eq, Real.dist_eq, hy, coe_sigmoidMean, hneg, hneg,
      show (2 - Real.sigmoid (s - τ₀)) / 2 - (1 - Real.sigmoid (s - τ₁) +
        (1 - Real.sigmoid (s - τ₀))) / 2 = Real.sigmoid (s - τ₁) / 2 by ring,
      abs_of_pos (by linarith [Real.sigmoid_pos (s - τ₁)])]
    linarith [Real.sigmoid_le (show s - τ₁ ≤ m - τ₁ by linarith), Real.sigmoid_pos (s - τ₁)]

end Trans

variable {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

namespace SphericalCapClass

/-- **Cylinders converging to a cylinder transport cap classes as their limit.** Let `u k` be
cylinders whose loops converge to `γ₀` at `-∞` and to `γ₁` at `∞`, and `g` a cylinder with the
same asymptotic loops, in a locally
equiconnected space, and suppose that the translates `u k (s + τ k, t)` converge to `g (s, t)`
uniformly on `ℝ × [0, 1]`: for every neighbourhood `W` of the diagonal, eventually every pair
`(u k (s, t), g (s - τ k, t))` lies in `W`. Then eventually lifting cap classes of `γ₁` along
`u k` is lifting them along `g`. -/
theorem eventually_transportAlong_cylinderLoopHomotopy_eq [LocallyEquiconnectedSpace M]
    (hu : ∀ k, Continuous (u k)) (hper : ∀ k s, u k (s, 0) = u k (s, 1))
    (h₀ : ∀ k, Tendsto (cylinderLoops (u k) (hu k)) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : ∀ k, Tendsto (cylinderLoops (u k) (hu k)) atTop (𝓝 γ₁.toContinuousMap))
    {g : ℝ × ℝ → M} (hg : Continuous g) (hgper : ∀ s, g (s, 0) = g (s, 1))
    (hg₀ : Tendsto (cylinderLoops g hg) atBot (𝓝 γ₀.toContinuousMap))
    (hg₁ : Tendsto (cylinderLoops g hg) atTop (𝓝 γ₁.toContinuousMap)) (τ : ι → ℝ)
    (hconv : ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ k in l, ∀ s (t : I), (u k (s, t), g (s - τ k, t)) ∈ W) :
    ∀ᶠ k in l, transportAlong (ω := ω) (c := c)
        (cylinderLoopHomotopy (hu k) (hper k) (h₀ k) (h₁ k)) =
      transportAlong (cylinderLoopHomotopy hg hgper hg₀ hg₁) := by
  set G := cylinderLoopHomotopy hg hgper hg₀ hg₁
  -- compare with the free homotopy of `g` read along the logit coordinate translated by `τ k`
  have hclose : ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ k in l, ∀ p,
      (cylinderLoopHomotopy (hu k) (hper k) (h₀ k) (h₁ k) p,
        G.reparamTime (sigmoidMeanPath (τ k) (τ k)) (sigmoidMeanPath _ _).continuous
          (sigmoidMeanPath _ _).source (sigmoidMeanPath _ _).target p) ∈ W := by
    intro W hW
    filter_upwards [hconv W hW] with k hk ⟨r, t⟩
    have hdiag : ∀ z : M, (z, z) ∈ W := fun z => subset_of_mem_nhdsSet hW (mem_diagonal z)
    rcases eq_zero_or_eq_one_or_exists_eq_symm_sigmoid r with rfl | rfl | ⟨s, rfl⟩
    · simpa using hdiag (γ₁ t)
    · simpa using hdiag (γ₀ t)
    · rw [HomotopyWith.reparamTime_apply, sigmoidMeanPath_symm_sigmoid, sigmoidMean_self_neg,
        cylinderLoopHomotopy_apply_symm_sigmoid, cylinderLoopHomotopy_apply_symm_sigmoid]
      exact hk s t
  filter_upwards [eventually_transportAlong_eq hclose] with k hk
  rw [hk]
  exact funext fun q => transportAlong_reparamTime G _ _ _ q

/-- **Cylinders breaking into two cylinders transport cap classes along the broken trajectory.** Let
`u k` be cylinders whose loops converge to `γ₀` at `-∞` and to `γ₁` at `∞`, in a compact R₁ locally
equiconnected space such as a closed manifold, `g₁` a cylinder with ends `γ'` at `-∞` and `γ₁` at
`∞`, and `g₀` a cylinder with ends `γ₀` and `γ'`. Suppose that for shifts `τ₀ k`, `τ₁ k` and cuts `m
k` with `m k - τ₀ k → ∞` and `τ₁ k - m k → ∞`, the cylinders `u k` converge uniformly to the
translate `g₀ (s - τ₀ k, t)` below the cut and to the translate `g₁ (s - τ₁ k, t)` above it: for
every neighbourhood `W` of the diagonal, eventually every pair `(u k (s, t), g₀ (s - τ₀ k, t))` with
`s ≤ m k`, and every pair `(u k (s, t), g₁ (s - τ₁ k, t))` with `m k ≤ s`, lies in `W`. This is how
a sequence of Floer cylinders converges to the broken trajectory `(g₁, g₀)`. Then eventually lifting
cap classes of `γ₁` along `u k` is lifting them along the concatenation of `g₁` and `g₀`, that is
along `g₁` and then along `g₀` (`TauCeti.Floer.SphericalCapClass.transportAlong_trans`). -/
theorem eventually_transportAlong_cylinderLoopHomotopy_eq_trans [CompactSpace M] [R1Space M]
    [LocallyEquiconnectedSpace M] {x' : M} {γ' : Path x' x'}
    (hu : ∀ k, Continuous (u k)) (hper : ∀ k s, u k (s, 0) = u k (s, 1))
    (h₀ : ∀ k, Tendsto (cylinderLoops (u k) (hu k)) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : ∀ k, Tendsto (cylinderLoops (u k) (hu k)) atTop (𝓝 γ₁.toContinuousMap))
    {g₀ g₁ : ℝ × ℝ → M} (hg₀ : Continuous g₀) (hg₀per : ∀ s, g₀ (s, 0) = g₀ (s, 1))
    (hg₀₀ : Tendsto (cylinderLoops g₀ hg₀) atBot (𝓝 γ₀.toContinuousMap))
    (hg₀₁ : Tendsto (cylinderLoops g₀ hg₀) atTop (𝓝 γ'.toContinuousMap)) (hg₁ : Continuous g₁)
    (hg₁per : ∀ s, g₁ (s, 0) = g₁ (s, 1))
    (hg₁₀ : Tendsto (cylinderLoops g₁ hg₁) atBot (𝓝 γ'.toContinuousMap))
    (hg₁₁ : Tendsto (cylinderLoops g₁ hg₁) atTop (𝓝 γ₁.toContinuousMap)) {τ₀ τ₁ m : ι → ℝ}
    (hτ₀ : Tendsto (fun k => m k - τ₀ k) l atTop) (hτ₁ : Tendsto (fun k => τ₁ k - m k) l atTop)
    (hconv₀ : ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ k in l, ∀ s ≤ m k, ∀ t : I,
      (u k (s, t), g₀ (s - τ₀ k, t)) ∈ W)
    (hconv₁ : ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ k in l, ∀ s, m k ≤ s → ∀ t : I,
      (u k (s, t), g₁ (s - τ₁ k, t)) ∈ W) :
    ∀ᶠ k in l, transportAlong (ω := ω) (c := c)
        (cylinderLoopHomotopy (hu k) (hper k) (h₀ k) (h₁ k)) =
      transportAlong ((cylinderLoopHomotopy hg₁ hg₁per hg₁₀ hg₁₁).trans
        (cylinderLoopHomotopy hg₀ hg₀per hg₀₀ hg₀₁)) := by
  set T := (cylinderLoopHomotopy hg₁ hg₁per hg₁₀ hg₁₁).trans
    (cylinderLoopHomotopy hg₀ hg₀per hg₀₀ hg₀₁)
  -- compare with `T` read along the mean of the logit coordinates translated by `τ₁ k`, `τ₀ k`
  have hclose : ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ k in l, ∀ p,
      (cylinderLoopHomotopy (hu k) (hper k) (h₀ k) (h₁ k) p,
        T.reparamTime (sigmoidMeanPath (τ₁ k) (τ₀ k)) (sigmoidMeanPath _ _).continuous
          (sigmoidMeanPath _ _).source (sigmoidMeanPath _ _).target p) ∈ W := by
    intro W hW
    -- on the compact R₁ space `M` the neighbourhoods of the diagonal are the entourages of
    -- `uniformSpaceOfCompactR1`, so `W` contains the composite `V ○ V` of a smaller one
    obtain ⟨V, hV, hVW⟩ : ∃ V ∈ 𝓝ˢ (diagonal M), V ○ V ⊆ W := by
      let _ : UniformSpace M := uniformSpaceOfCompactR1
      exact comp_mem_uniformity_sets hW
    -- `T` is uniformly continuous in its first coordinate, uniformly in the second
    obtain ⟨δ, hδ, hTδ⟩ : ∃ δ > 0, ∀ y z t : I, dist y z < δ → (T (y, t), T (z, t)) ∈ V := by
      have h : Prod.map T T ⁻¹' V ∈ 𝓤 (I × I) := by
        rw [← nhdsSet_diagonal_eq_uniformity]
        refine (T.continuous.prodMap T.continuous).tendsto_nhdsSet (s := diagonal (I × I))
          (t := diagonal M) ?_ hV
        intro p hp
        exact congrArg T hp
      obtain ⟨δ, hδ, hδV⟩ := Metric.mem_uniformity_dist.1 h
      exact ⟨δ, hδ, fun y z t hyz => hδV (by simpa [Prod.dist_eq] using hyz)⟩
    -- the sigmoids of the gaps between the cuts and the shifts tend to `0`
    have hσ₀ : ∀ᶠ k in l, Real.sigmoid (τ₀ k - m k) < δ := by
      have h : Tendsto (fun k => τ₀ k - m k) l atBot :=
        (tendsto_neg_atTop_atBot.comp hτ₀).congr fun k => neg_sub (m k) (τ₀ k)
      exact (Real.tendsto_sigmoid_atBot.comp h).eventually (gt_mem_nhds hδ)
    have hσ₁ : ∀ᶠ k in l, Real.sigmoid (m k - τ₁ k) < δ := by
      have h : Tendsto (fun k => m k - τ₁ k) l atBot :=
        (tendsto_neg_atTop_atBot.comp hτ₁).congr fun k => neg_sub (τ₁ k) (m k)
      exact (Real.tendsto_sigmoid_atBot.comp h).eventually (gt_mem_nhds hδ)
    filter_upwards [hconv₀ V hV, hconv₁ V hV, hσ₀, hσ₁] with k hk₀ hk₁ hkσ₀ hkσ₁
    exact mem_cylinderLoopHomotopy_trans_reparamTime hg₀ hg₀per hg₀₀ hg₀₁ hg₁ hg₁per hg₁₀ hg₁₁
      (hu k) (hper k) (h₀ k) (h₁ k) hVW
      (fun z => subset_of_mem_nhdsSet hW (mem_diagonal z)) hTδ hkσ₀ hkσ₁ hk₀ hk₁
  filter_upwards [eventually_transportAlong_eq hclose] with k hk
  rw [hk]
  exact funext fun q => transportAlong_reparamTime T _ _ _ q

end SphericalCapClass

/-! ### Classes of cylinders between periodic orbits -/

section Orbit

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [ChartedSpace H M] {Y : ℝ → (x : M) → TangentSpace IM x}
  {y₀ y₁ : contractiblePeriodicSolutions Y 1}

/-- **Cylinders between orbits converging to a cylinder eventually have its class.** Let `u k` be
cylinders between the orbits `y₀` at `s → -∞`, the output, and `y₁` at `s → ∞`, the input, and `g` a
cylinder between the same orbits, in a path-connected locally equiconnected space, such that the
translates `u k (s + τ k, t)` converge to `g (s, t)` uniformly on `ℝ × [0, 1]`. Then eventually the
class of `u k` relative to cap classes `q₁` of `y₁` and `q₀` of `y₀` is the class of `g`. -/
theorem eventually_cylinderClass_transportAlong_cylinderLoopHomotopy_eq [PathConnectedSpace M]
    [LocallyEquiconnectedSpace M] (hu : ∀ k, Continuous (u k))
    (hper : ∀ k s, u k (s, 0) = u k (s, 1))
    (h₀ : ∀ k, Tendsto (cylinderLoops (u k) (hu k)) atBot (𝓝 (orbitLoop y₀).toContinuousMap))
    (h₁ : ∀ k, Tendsto (cylinderLoops (u k) (hu k)) atTop (𝓝 (orbitLoop y₁).toContinuousMap))
    {g : ℝ × ℝ → M} (hg : Continuous g) (hgper : ∀ s, g (s, 0) = g (s, 1))
    (hg₀ : Tendsto (cylinderLoops g hg) atBot (𝓝 (orbitLoop y₀).toContinuousMap))
    (hg₁ : Tendsto (cylinderLoops g hg) atTop (𝓝 (orbitLoop y₁).toContinuousMap)) (τ : ι → ℝ)
    (hconv : ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ k in l, ∀ s (t : I), (u k (s, t), g (s - τ k, t)) ∈ W)
    (q₁ : OrbitCapClass ω c y₁) (q₀ : OrbitCapClass ω c y₀) :
    ∀ᶠ k in l, cylinderClass
        (OrbitCapClass.transportAlong (cylinderLoopHomotopy (hu k) (hper k) (h₀ k) (h₁ k))) q₁ q₀ =
      cylinderClass (OrbitCapClass.transportAlong (cylinderLoopHomotopy hg hgper hg₀ hg₁))
        q₁ q₀ := by
  filter_upwards [SphericalCapClass.eventually_transportAlong_cylinderLoopHomotopy_eq (ω := ω)
    (c := c) hu hper h₀ h₁ hg hgper hg₀ hg₁ τ hconv] with k hk
  have h : OrbitCapClass.transportAlong (ω := ω) (c := c)
      (cylinderLoopHomotopy (hu k) (hper k) (h₀ k) (h₁ k)) =
        OrbitCapClass.transportAlong (cylinderLoopHomotopy hg hgper hg₀ hg₁) :=
    funext fun q => OrbitCapClass.toSphericalCapClass.injective (by
      rw [OrbitCapClass.toSphericalCapClass_transportAlong,
        OrbitCapClass.toSphericalCapClass_transportAlong, hk])
  rw [h]

/-- **Classes add when cylinders between orbits break into two cylinders.** Let `u k` be cylinders
between the orbits `y₀` at `-∞` and `y₁` at `∞` in a closed manifold, or any compact R₁ locally
equiconnected space, `g₁` a cylinder between an orbit `y'` at `-∞` and `y₁` at `∞`, and `g₀` a
cylinder between `y₀` and `y'`, and suppose that the `u k` converge to the broken trajectory `(g₁,
g₀)`: for shifts `τ₀ k`, `τ₁ k` and cuts `m k` with `m k - τ₀ k → ∞` and `τ₁ k - m k → ∞`, they
converge uniformly to `g₀ (s - τ₀ k, t)` below the cut and to `g₁ (s - τ₁ k, t)` above it. Then
eventually the class of `u k` relative to cap classes `q₁` of `y₁` and `q₀` of `y₀` is the class of
`g₁` relative to `q₁` and `q'` plus the class of `g₀` relative to `q'` and `q₀`, for any cap class
`q'` of `y'`. -/
theorem eventually_cylinderClass_transportAlong_cylinderLoopHomotopy_eq_add
    [PathConnectedSpace M] [CompactSpace M] [R1Space M] [LocallyEquiconnectedSpace M]
    {Y' : ℝ → (x : M) → TangentSpace IM x} {y' : contractiblePeriodicSolutions Y' 1}
    (hu : ∀ k, Continuous (u k)) (hper : ∀ k s, u k (s, 0) = u k (s, 1))
    (h₀ : ∀ k, Tendsto (cylinderLoops (u k) (hu k)) atBot (𝓝 (orbitLoop y₀).toContinuousMap))
    (h₁ : ∀ k, Tendsto (cylinderLoops (u k) (hu k)) atTop (𝓝 (orbitLoop y₁).toContinuousMap))
    {g₀ g₁ : ℝ × ℝ → M} (hg₀ : Continuous g₀) (hg₀per : ∀ s, g₀ (s, 0) = g₀ (s, 1))
    (hg₀₀ : Tendsto (cylinderLoops g₀ hg₀) atBot (𝓝 (orbitLoop y₀).toContinuousMap))
    (hg₀₁ : Tendsto (cylinderLoops g₀ hg₀) atTop (𝓝 (orbitLoop y').toContinuousMap))
    (hg₁ : Continuous g₁) (hg₁per : ∀ s, g₁ (s, 0) = g₁ (s, 1))
    (hg₁₀ : Tendsto (cylinderLoops g₁ hg₁) atBot (𝓝 (orbitLoop y').toContinuousMap))
    (hg₁₁ : Tendsto (cylinderLoops g₁ hg₁) atTop (𝓝 (orbitLoop y₁).toContinuousMap))
    {τ₀ τ₁ m : ι → ℝ} (hτ₀ : Tendsto (fun k => m k - τ₀ k) l atTop)
    (hτ₁ : Tendsto (fun k => τ₁ k - m k) l atTop)
    (hconv₀ : ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ k in l, ∀ s ≤ m k, ∀ t : I,
      (u k (s, t), g₀ (s - τ₀ k, t)) ∈ W)
    (hconv₁ : ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ k in l, ∀ s, m k ≤ s → ∀ t : I,
      (u k (s, t), g₁ (s - τ₁ k, t)) ∈ W)
    (q₁ : OrbitCapClass ω c y₁) (q' : OrbitCapClass ω c y') (q₀ : OrbitCapClass ω c y₀) :
    ∀ᶠ k in l, cylinderClass
        (OrbitCapClass.transportAlong (cylinderLoopHomotopy (hu k) (hper k) (h₀ k) (h₁ k))) q₁ q₀ =
      cylinderClass (OrbitCapClass.transportAlong (cylinderLoopHomotopy hg₁ hg₁per hg₁₀ hg₁₁))
          q₁ q' +
        cylinderClass (OrbitCapClass.transportAlong (cylinderLoopHomotopy hg₀ hg₀per hg₀₀ hg₀₁))
          q' q₀ := by
  filter_upwards [SphericalCapClass.eventually_transportAlong_cylinderLoopHomotopy_eq_trans
    (ω := ω) (c := c) hu hper h₀ h₁ hg₀ hg₀per hg₀₀ hg₀₁ hg₁ hg₁per hg₁₀ hg₁₁ hτ₀ hτ₁ hconv₀
    hconv₁] with k hk
  have h : OrbitCapClass.transportAlong (ω := ω) (c := c)
      (cylinderLoopHomotopy (hu k) (hper k) (h₀ k) (h₁ k)) =
        OrbitCapClass.transportAlong ((cylinderLoopHomotopy hg₁ hg₁per hg₁₀ hg₁₁).trans
          (cylinderLoopHomotopy hg₀ hg₀per hg₀₀ hg₀₁)) :=
    funext fun q => OrbitCapClass.toSphericalCapClass.injective (by
      rw [OrbitCapClass.toSphericalCapClass_transportAlong,
        OrbitCapClass.toSphericalCapClass_transportAlong, hk])
  rw [h, OrbitCapClass.cylinderClass_transportAlong_trans]

end Orbit

end Cylinder

end TauCeti.Floer
