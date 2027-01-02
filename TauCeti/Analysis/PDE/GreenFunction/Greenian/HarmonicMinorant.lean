/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.Greenian
public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
import Mathlib.Order.PartialSups
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic.PoissonModification
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.PDE.Harnack.Convergence

/-!
# The greatest harmonic minorant of a superharmonic function is harmonic

Let `s : ℝⁿ → EReal` be superharmonic on an open set `Ω` and suppose that `s` has a harmonic
minorant `h` on `Ω`. The greatest harmonic minorant `TauCeti.greatestHarmonicMinorant s Ω` is
defined as the pointwise supremum of the real harmonic minorants of `s`. This file shows that it
is finite on `Ω`, harmonic there, and equal on `Ω` to the upper envelope of all the subharmonic
minorants of `s` (`TauCeti.ESubharmonicOn`). So it is itself a harmonic minorant of `s`, the
greatest one. Applied to `Φ(· - x)`, which is superharmonic for `n ≥ 2`
(`TauCeti.isSuperharmonicOn_fundamentalSolution_sub`), on a Greenian set, this makes the corrector
`h_x` in the Green function `G_Ω(x, y) = Φ(x - y) - h_x(y)` finite and harmonic.

## The argument

This is Perron's argument (Perron 1923; Gilbarg–Trudinger, Theorem 2.12). The argument and its
split into lemmas adapt the proof of the abstract Perron theorem
`TauCeti.harmonicOnNhd_sSup_of_forall_exists_harmonicOnNhd_ball` in
`TauCeti/Analysis/PDE/Perron/Basic.lean`, with the abstract harmonic lifting used there replaced by
the Poisson modification of an extended-real subharmonic function.

Let `u` be the upper envelope of the family `M` of subharmonic minorants of `s` on `Ω`. The family
is closed under pointwise maxima (`TauCeti.ESubharmonicOn.sup`) and contains `h`. If `w ∈ M` lies
above `h`, its Poisson modification on a ball `B` with `closure B ⊆ Ω` is again in `M`: it is
subharmonic, and it lies below the Poisson modification of `s`, which lies below `s`. It is
harmonic in `B` and lies above `w`.

Fix such a ball, and a point `x₀ ∈ B` with `s x₀ < ⊤`, which exists because the poles of `s` form
a null set. Choose members `v k` of `M` with `v k x₀ → u x₀`, replace them by their running maxima
raised to `h`, and modify each in `B`. The modifications increase and are bounded at `x₀` by
`s x₀`, so by Harnack's convergence theorem they converge in `B` to a harmonic function
`W ≤ u` with `W x₀ = u x₀`. If `W z < u z` at some `z ∈ B`, a member `v` of `M` with
`W z < v z` can be added to the running maxima. The resulting harmonic limit `W' ≥ W` agrees with
`W` at `x₀`, so by the strong maximum principle `W' = W` on `B`, contradicting `W' z ≥ v z > W z`.
Hence `u = W` in `B`, so `u` is real-valued and harmonic on `Ω`. As a harmonic minorant of `s` it
lies below the greatest harmonic minorant, and every harmonic minorant lies in `M`, so the two
agree on `Ω`.

## Main statements

* `TauCeti.IsSuperharmonicOn.greatestHarmonicMinorant_eq_iSup`: on `Ω`, the greatest harmonic
  minorant is the upper envelope of the subharmonic minorants.
* `TauCeti.IsSuperharmonicOn.coe_toReal_greatestHarmonicMinorant`: it is finite on `Ω`.
* `TauCeti.IsSuperharmonicOn.harmonicOnNhd_toReal_greatestHarmonicMinorant`: it is harmonic
  on `Ω`.

## References

* D. H. Armitage and S. J. Gardiner, *Classical Potential Theory*, Springer Monographs in
  Mathematics, Springer, 2001, Chapter 3 (Perron families and greatest harmonic minorants).
* O. Perron, *Eine neue Behandlung der ersten Randwertaufgabe für Δu = 0*, Math. Z. 18 (1923).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 2.8, Theorem 2.12.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace Metric Set Filter Topology

variable {n : ℕ} {s : EuclideanSpace ℝ (Fin n) → EReal} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {h : EuclideanSpace ℝ (Fin n) → ℝ} {c x₀ y : EuclideanSpace ℝ (Fin n)} {r : ℝ}

/-! ### The upper envelope of the subharmonic minorants -/

/-- The subharmonic minorants of `s` on `Ω`. -/
private def subharmonicMinorants (s : EuclideanSpace ℝ (Fin n) → EReal)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n) → EReal) :=
  {u | ESubharmonicOn u Ω ∧ ∀ z ∈ Ω, u z ≤ s z}

/-- The upper envelope of the subharmonic minorants of `s` on `Ω`. -/
private def envelope (s : EuclideanSpace ℝ (Fin n) → EReal) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : EReal :=
  ⨆ u ∈ subharmonicMinorants s Ω, u y

private lemma le_envelope {u : EuclideanSpace ℝ (Fin n) → EReal}
    (hu : u ∈ subharmonicMinorants s Ω) (y : EuclideanSpace ℝ (Fin n)) : u y ≤ envelope s Ω y :=
  le_iSup₂ (f := fun u (_ : u ∈ subharmonicMinorants s Ω) ↦ u y) u hu

private lemma envelope_le (hy : y ∈ Ω) : envelope s Ω y ≤ s y :=
  iSup₂_le fun _ hu ↦ hu.2 y hy

private lemma coe_mem_subharmonicMinorants (hh : HarmonicOnNhd h Ω)
    (hhs : ∀ z ∈ Ω, (h z : EReal) ≤ s z) :
    (fun z ↦ (h z : EReal)) ∈ subharmonicMinorants s Ω :=
  ⟨hh.subharmonicOn.eSubharmonicOn, hhs⟩

private lemma sup_mem_subharmonicMinorants {u v : EuclideanSpace ℝ (Fin n) → EReal}
    (hu : u ∈ subharmonicMinorants s Ω) (hv : v ∈ subharmonicMinorants s Ω) :
    u ⊔ v ∈ subharmonicMinorants s Ω :=
  ⟨hu.1.sup hv.1, fun z hz ↦ sup_le (hu.2 z hz) (hv.2 z hz)⟩

/-- A function lying above a real function on `Ω` is finite somewhere on each component. -/
private lemma exists_ne_bot_of_coe_le {w : EuclideanSpace ℝ (Fin n) → EReal}
    (hwh : ∀ z ∈ Ω, (h z : EReal) ≤ w z) :
    ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, w y ≠ ⊥ := fun x hx ↦
  ⟨x, mem_connectedComponentIn hx, ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hwh x hx)⟩

/-- Poisson modification on a ball keeps a subharmonic minorant of `s` lying above a real
function a subharmonic minorant of `s`. -/
private lemma poissonModification_mem_subharmonicMinorants (hn : n ≠ 0)
    (hs : IsSuperharmonicOn s Ω) (hΩ : IsOpen Ω) (hsub : closedBall c r ⊆ Ω)
    {w : EuclideanSpace ℝ (Fin n) → EReal} (hw : w ∈ subharmonicMinorants s Ω)
    (hwh : ∀ z ∈ Ω, (h z : EReal) ≤ w z) :
    poissonModification w c r ∈ subharmonicMinorants s Ω :=
  ⟨hw.1.poissonModification hn (exists_ne_bot_of_coe_le hwh) hΩ hsub, fun z hz ↦
    (hw.1.poissonModification_le_poissonModification (exists_ne_bot_of_coe_le hwh) hs hΩ hsub
      hw.2 z hz).trans (hs.poissonModification_le hn hsub z)⟩

/-- Inside the ball, Poisson modifications are real, so comparisons pass to real parts. -/
private lemma toReal_poissonModification_le {u v : EuclideanSpace ℝ (Fin n) → EReal}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball c r)
    (huv : poissonModification u c r x ≤ poissonModification v c r x) :
    (poissonModification u c r x).toReal ≤ (poissonModification v c r x).toReal := by
  simp only [poissonModification_of_mem hx, EReal.toReal_coe, EReal.coe_le_coe_iff] at huv ⊢
  exact huv

/-- Modifying an increasing sequence of subharmonic minorants of `s` above `h` in a ball gives
an increasing sequence of harmonic functions in the ball. If `s x₀ < ⊤` at some point `x₀` of the
ball, their supremum `W` is harmonic in the ball, lies above each modification, and lies below
the upper envelope of the subharmonic minorants. -/
private lemma harmonicOnNhd_iSup_poissonModification (hn : n ≠ 0) (hs : IsSuperharmonicOn s Ω)
    (hΩ : IsOpen Ω) (hsub : closedBall c r ⊆ Ω) (hx₀ : x₀ ∈ ball c r) (hsx₀ : s x₀ ≠ ⊤)
    {w : ℕ → EuclideanSpace ℝ (Fin n) → EReal} (hw : ∀ k, w k ∈ subharmonicMinorants s Ω)
    (hwh : ∀ k, ∀ z ∈ Ω, (h z : EReal) ≤ w k z) (hmono : Monotone w) :
    HarmonicOnNhd (fun x ↦ ⨆ k, (poissonModification (w k) c r x).toReal) (ball c r) ∧
      ∀ x ∈ ball c r, (∀ k, w k x ≤ (poissonModification (w k) c r x).toReal ∧
        (poissonModification (w k) c r x).toReal ≤
          ⨆ k, (poissonModification (w k) c r x).toReal) ∧
        ((⨆ k, (poissonModification (w k) c r x).toReal : ℝ) : EReal) ≤ envelope s Ω x := by
  have hball : ball c r ⊆ Ω := ball_subset_closedBall.trans hsub
  have hcoe : ∀ k, ∀ x ∈ ball c r,
      (((poissonModification (w k) c r x).toReal : ℝ) : EReal) = poissonModification (w k) c r x :=
    fun k x hx ↦ by simp only [poissonModification_of_mem hx, EReal.toReal_coe]
  have hmem : ∀ k, poissonModification (w k) c r ∈ subharmonicMinorants s Ω := fun k ↦
    poissonModification_mem_subharmonicMinorants hn hs hΩ hsub (hw k) (hwh k)
  have hharm : ∀ k, HarmonicOnNhd (fun x ↦ (poissonModification (w k) c r x).toReal)
      (ball c r) := fun k ↦ harmonicOnNhd_toReal_poissonModification (w k) c r
  have hmonoL : ∀ x ∈ ball c r, Monotone fun k ↦ (poissonModification (w k) c r x).toReal :=
    fun x hx i j hij ↦ toReal_poissonModification_le hx <|
      (hw i).1.poissonModification_mono (exists_ne_bot_of_coe_le (hwh i)) (hw j).1 hΩ hsub
        (fun z _ ↦ hmono hij z) x (hball hx)
  have hbdd : BddAbove (range fun k ↦ (poissonModification (w k) c r x₀).toReal) :=
    ⟨(s x₀).toReal, forall_mem_range.2 fun k ↦ by
      have hle := (hmem k).2 x₀ (hball hx₀)
      rw [← hcoe k x₀ hx₀] at hle
      simpa using EReal.toReal_le_toReal hle (EReal.coe_ne_bot _) hsx₀⟩
  have hU := (convex_ball c r).isPreconnected
  have htend := tendstoLocallyUniformlyOn_iSup_of_monotone isOpen_ball hU hharm hmonoL hx₀ hbdd
  refine ⟨harmonicOnNhd_iSup_of_monotone isOpen_ball hU hharm hmonoL hx₀ hbdd, fun x hx ↦ ?_⟩
  have hlim := htend.tendsto_at hx
  refine ⟨fun k ↦ ⟨?_, (hmonoL x hx).ge_of_tendsto hlim k⟩, ?_⟩
  · rw [hcoe k x hx]
    exact (hw k).1.le_poissonModification hn hsub x
  · exact le_of_tendsto' ((continuous_coe_real_ereal.tendsto _).comp hlim) fun k ↦
      (hcoe k x hx).trans_le (le_envelope (hmem k) x)

/-- There is an increasing sequence of subharmonic minorants of `s` above `h` whose values at
`x₀` have supremum at least the upper envelope there. -/
private lemma exists_monotone_envelope_le_iSup (hh : HarmonicOnNhd h Ω)
    (hhs : ∀ z ∈ Ω, (h z : EReal) ≤ s z) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ w : ℕ → EuclideanSpace ℝ (Fin n) → EReal, (∀ k, w k ∈ subharmonicMinorants s Ω) ∧
      (∀ k, ∀ z ∈ Ω, (h z : EReal) ≤ w k z) ∧ Monotone w ∧
        envelope s Ω x₀ ≤ ⨆ k, w k x₀ := by
  have hhM := coe_mem_subharmonicMinorants hh hhs
  -- Members `v k` of the family whose values at `x₀` tend to the envelope there.
  obtain ⟨_, -, hlim, hvS⟩ := exists_seq_tendsto_sSup (S := (fun u ↦ u x₀) ''
    subharmonicMinorants s Ω) ⟨_, mem_image_of_mem _ hhM⟩ (OrderTop.bddAbove _)
  choose v hv hvx₀ using hvS
  rw [sSup_image] at hlim
  -- Their running maxima, raised to `h`.
  refine ⟨fun k ↦ (fun z ↦ (h z : EReal)) ⊔ partialSups v k, fun k ↦ ?_,
    fun k z _ ↦ le_sup_left (a := (h z : EReal)),
    fun i j hij ↦ sup_le_sup_left ((partialSups v).monotone hij) _,
    le_of_tendsto' hlim fun k ↦ (hvx₀ k).symm.trans_le <| (le_partialSups v k x₀).trans <|
      (le_sup_right (b := partialSups v k x₀)).trans
        (le_iSup (fun k ↦ ((fun z ↦ (h z : EReal)) ⊔ partialSups v k) x₀) k)⟩
  refine sup_mem_subharmonicMinorants hhM ?_
  rw [partialSups_apply]
  exact Finset.sup'_induction _ _ (fun a ha b hb ↦ sup_mem_subharmonicMinorants ha hb)
    fun i _ ↦ hv i

/-- If the supremum `W` of the Poisson modifications in a ball of an increasing sequence of
subharmonic minorants of `s` above `h` reaches the upper envelope at one point `x₀` of the ball
with `s x₀ < ⊤`, then it lies above the envelope on the whole ball. -/
private lemma envelope_le_iSup_poissonModification (hn : n ≠ 0) (hs : IsSuperharmonicOn s Ω)
    (hΩ : IsOpen Ω) (hsub : closedBall c r ⊆ Ω) (hx₀ : x₀ ∈ ball c r) (hsx₀ : s x₀ ≠ ⊤)
    {w : ℕ → EuclideanSpace ℝ (Fin n) → EReal} (hw : ∀ k, w k ∈ subharmonicMinorants s Ω)
    (hwh : ∀ k, ∀ z ∈ Ω, (h z : EReal) ≤ w k z) (hmono : Monotone w)
    (hWx₀ : envelope s Ω x₀ ≤ ((⨆ k, (poissonModification (w k) c r x₀).toReal : ℝ) : EReal))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball c r) :
    envelope s Ω z ≤ ((⨆ k, (poissonModification (w k) c r z).toReal : ℝ) : EReal) := by
  have hball : ball c r ⊆ Ω := ball_subset_closedBall.trans hsub
  obtain ⟨hW, -⟩ := harmonicOnNhd_iSup_poissonModification hn hs hΩ hsub hx₀ hsx₀ hw hwh hmono
  set W := fun x ↦ ⨆ k, (poissonModification (w k) c r x).toReal
  by_contra hlt
  -- Otherwise some member `v'` of the family has `W z < v' z`.
  obtain ⟨v', hv', hv'z⟩ : ∃ v' ∈ subharmonicMinorants s Ω, (W z : EReal) < v' z := by
    simpa only [envelope, lt_iSup_iff, exists_prop] using not_le.1 hlt
  -- Add `v'` to the sequence, and let `W'` be the supremum of the new modifications.
  set w' : ℕ → EuclideanSpace ℝ (Fin n) → EReal := fun k ↦ w k ⊔ v'
  have hw' : ∀ k, w' k ∈ subharmonicMinorants s Ω := fun k ↦
    sup_mem_subharmonicMinorants (hw k) hv'
  have hw'h : ∀ k, ∀ z ∈ Ω, (h z : EReal) ≤ w' k z := fun k z hz ↦
    (hwh k z hz).trans le_sup_left
  obtain ⟨hW', hW'prop⟩ := harmonicOnNhd_iSup_poissonModification hn hs hΩ hsub hx₀ hsx₀ hw'
    hw'h fun i j hij ↦ sup_le_sup_right (hmono hij) _
  set W' := fun x ↦ ⨆ k, (poissonModification (w' k) c r x).toReal
  have hWW' : ∀ x ∈ ball c r, W x ≤ W' x := fun x hx ↦ ciSup_le fun k ↦
    (toReal_poissonModification_le hx <| (hw k).1.poissonModification_mono
      (exists_ne_bot_of_coe_le (hwh k)) (hw' k).1 hΩ hsub (fun _ _ ↦ le_sup_left) x
        (hball hx)).trans ((hW'prop x hx).1 k).2
  have hW'x₀ : W' x₀ ≤ W x₀ := EReal.coe_le_coe_iff.1 ((hW'prop x₀ hx₀).2.trans hWx₀)
  -- The harmonic function `W - W' ≤ 0` vanishes at `x₀`, so it vanishes on the ball by the
  -- strong maximum principle; but `W' z ≥ v' z > W z`.
  have hmax : IsMaxOn (W - W') (ball c r) x₀ := fun x hx ↦ by
    simp only [mem_ofPred_eq, Pi.sub_apply]
    linarith [hWW' x hx, hWW' x₀ hx₀]
  have heq := eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen isOpen_ball hx₀
    (convex_ball c r).isPreconnected (hW.sub hW') hmax hz
  simp only [Function.const_apply, Pi.sub_apply] at heq
  have hv'W' : v' z ≤ W' z := (le_sup_right (a := w 0 z)).trans
    (((hW'prop z hz).1 0).1.trans (EReal.coe_le_coe_iff.2 ((hW'prop z hz).1 0).2))
  have hW'W : W' z ≤ W z := by linarith [hWW' x₀ hx₀]
  exact (hv'W'.trans (EReal.coe_le_coe_iff.2 hW'W)).not_gt hv'z

/-- On a ball whose closure lies in `Ω`, the upper envelope of the subharmonic minorants agrees
with a harmonic function. -/
private lemma exists_harmonicOnNhd_eqOn_envelope (hn : n ≠ 0) (hs : IsSuperharmonicOn s Ω)
    (hΩ : IsOpen Ω) (hh : HarmonicOnNhd h Ω) (hhs : ∀ z ∈ Ω, (h z : EReal) ≤ s z) (hr : 0 < r)
    (hsub : closedBall c r ⊆ Ω) :
    ∃ W : EuclideanSpace ℝ (Fin n) → ℝ, HarmonicOnNhd W (ball c r) ∧
      ∀ y ∈ ball c r, envelope s Ω y = W y := by
  obtain ⟨x₀, hx₀, hsx₀⟩ := hs.exists_mem_ne_top_of_isOpen hΩ isOpen_ball ⟨c, mem_ball_self hr⟩
    (ball_subset_closedBall.trans hsub)
  obtain ⟨w, hw, hwh, hmono, hx₀w⟩ := exists_monotone_envelope_le_iSup hh hhs x₀
  obtain ⟨hW, hWprop⟩ :=
    harmonicOnNhd_iSup_poissonModification hn hs hΩ hsub hx₀ hsx₀ hw hwh hmono
  -- The limit `W` of the modifications reaches the envelope at `x₀`, hence everywhere.
  have hWx₀ := hx₀w.trans <| iSup_le fun k ↦
    ((hWprop x₀ hx₀).1 k).1.trans (EReal.coe_le_coe_iff.2 ((hWprop x₀ hx₀).1 k).2)
  exact ⟨_, hW, fun y hy ↦ le_antisymm
    (envelope_le_iSup_poissonModification hn hs hΩ hsub hx₀ hsx₀ hw hwh hmono hWx₀ hy)
    (hWprop y hy).2⟩

/-- Near each point of `Ω`, the upper envelope of the subharmonic minorants agrees with a
harmonic function. -/
private lemma exists_harmonicAt_eventuallyEq_envelope (hs : IsSuperharmonicOn s Ω)
    (hΩ : IsOpen Ω) (hh : HarmonicOnNhd h Ω) (hhs : ∀ z ∈ Ω, (h z : EReal) ≤ s z) (hy : y ∈ Ω) :
    ∃ W : EuclideanSpace ℝ (Fin n) → ℝ, HarmonicAt W y ∧
      ∀ᶠ z in 𝓝 y, envelope s Ω z = W z := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- In `ℝ⁰` every point is `y`, where the envelope lies between `h y` and `s y < ⊤`.
    have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun a b ↦ by ext i; exact i.elim0⟩
    obtain ⟨y', -, hy'⟩ := hs.exists_ne_top y hy
    rw [Subsingleton.elim y' y] at hy'
    have htop : envelope s Ω y ≠ ⊤ := ne_top_of_le_ne_top hy' (envelope_le hy)
    have hbot : envelope s Ω y ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot (h y))
      (le_envelope (coe_mem_subharmonicMinorants hh hhs) y)
    refine ⟨fun _ ↦ (envelope s Ω y).toReal, harmonicAt_const _, .of_forall fun z ↦ ?_⟩
    rw [Subsingleton.elim z y, EReal.coe_toReal htop hbot]
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hy)
  obtain ⟨W, hW, heq⟩ := exists_harmonicOnNhd_eqOn_envelope hn hs hΩ hh hhs hr hsub
  exact ⟨W, hW y (mem_ball_self hr), eventually_of_mem (ball_mem_nhds y hr) heq⟩

private lemma coe_toReal_envelope (hs : IsSuperharmonicOn s Ω) (hΩ : IsOpen Ω)
    (hh : HarmonicOnNhd h Ω) (hhs : ∀ z ∈ Ω, (h z : EReal) ≤ s z) (hy : y ∈ Ω) :
    ((envelope s Ω y).toReal : EReal) = envelope s Ω y := by
  obtain ⟨W, -, heq⟩ := exists_harmonicAt_eventuallyEq_envelope hs hΩ hh hhs hy
  rw [heq.self_of_nhds, EReal.toReal_coe]

private lemma harmonicOnNhd_toReal_envelope (hs : IsSuperharmonicOn s Ω) (hΩ : IsOpen Ω)
    (hh : HarmonicOnNhd h Ω) (hhs : ∀ z ∈ Ω, (h z : EReal) ≤ s z) :
    HarmonicOnNhd (fun y ↦ (envelope s Ω y).toReal) Ω := fun y hy ↦ by
  obtain ⟨W, hW, heq⟩ := exists_harmonicAt_eventuallyEq_envelope hs hΩ hh hhs hy
  exact (harmonicAt_congr_nhds (heq.mono fun z hz ↦ by simp only [hz, EReal.toReal_coe])).2 hW

private lemma greatestHarmonicMinorant_eq_envelope (hs : IsSuperharmonicOn s Ω) (hΩ : IsOpen Ω)
    (hh : HarmonicOnNhd h Ω) (hhs : ∀ z ∈ Ω, (h z : EReal) ≤ s z) (hy : y ∈ Ω) :
    greatestHarmonicMinorant s Ω y = envelope s Ω y := by
  refine le_antisymm (greatestHarmonicMinorant_le fun h' hh' hle ↦
    le_envelope (coe_mem_subharmonicMinorants hh' hle) y) ?_
  rw [← coe_toReal_envelope hs hΩ hh hhs hy]
  exact le_greatestHarmonicMinorant (harmonicOnNhd_toReal_envelope hs hΩ hh hhs)
    (fun z hz ↦ (coe_toReal_envelope hs hΩ hh hhs hz).trans_le (envelope_le hz)) y

/-! ### The greatest harmonic minorant -/

/-- **The greatest harmonic minorant is the upper envelope of the subharmonic minorants.** If `s`
is superharmonic on an open set `Ω` and has a harmonic minorant there, then on `Ω` its greatest
harmonic minorant is the supremum of all its subharmonic minorants on `Ω`. -/
theorem IsSuperharmonicOn.greatestHarmonicMinorant_eq_iSup (hs : IsSuperharmonicOn s Ω)
    (hΩ : IsOpen Ω) (hh : HarmonicOnNhd h Ω) (hhs : ∀ z ∈ Ω, (h z : EReal) ≤ s z) (hy : y ∈ Ω) :
    greatestHarmonicMinorant s Ω y =
      ⨆ (u : EuclideanSpace ℝ (Fin n) → EReal) (_ : ESubharmonicOn u Ω ∧ ∀ z ∈ Ω, u z ≤ s z),
        u y :=
  greatestHarmonicMinorant_eq_envelope hs hΩ hh hhs hy

/-- **The greatest harmonic minorant is finite.** If `s` is superharmonic on an open set `Ω` and
has a harmonic minorant there, then its greatest harmonic minorant is finite on `Ω`. -/
theorem IsSuperharmonicOn.coe_toReal_greatestHarmonicMinorant (hs : IsSuperharmonicOn s Ω)
    (hΩ : IsOpen Ω) (hh : HarmonicOnNhd h Ω) (hhs : ∀ z ∈ Ω, (h z : EReal) ≤ s z) (hy : y ∈ Ω) :
    ((greatestHarmonicMinorant s Ω y).toReal : EReal) = greatestHarmonicMinorant s Ω y := by
  rw [greatestHarmonicMinorant_eq_envelope hs hΩ hh hhs hy, coe_toReal_envelope hs hΩ hh hhs hy]

/-- **The greatest harmonic minorant is harmonic.** If `s` is superharmonic on an open set `Ω`,
then the real part of its greatest harmonic minorant is harmonic on `Ω`. When `s` has a harmonic
minorant on `Ω`, the greatest harmonic minorant is finite
(`TauCeti.IsSuperharmonicOn.coe_toReal_greatestHarmonicMinorant`) and lies below `s`
(`TauCeti.greatestHarmonicMinorant_le_self`), so it is the greatest harmonic minorant of `s`.
Otherwise it is identically `⊥`, with real part `0`. -/
theorem IsSuperharmonicOn.harmonicOnNhd_toReal_greatestHarmonicMinorant
    (hs : IsSuperharmonicOn s Ω) (hΩ : IsOpen Ω) :
    HarmonicOnNhd (fun y ↦ (greatestHarmonicMinorant s Ω y).toReal) Ω := by
  by_cases hmin : ∃ h : EuclideanSpace ℝ (Fin n) → ℝ, HarmonicOnNhd h Ω ∧
      ∀ z ∈ Ω, (h z : EReal) ≤ s z
  · obtain ⟨h, hh, hhs⟩ := hmin
    exact fun y hy ↦ (harmonicAt_congr_nhds (eventually_of_mem (hΩ.mem_nhds hy) fun z hz ↦ by
      simp only [greatestHarmonicMinorant_eq_envelope hs hΩ hh hhs hz])).2
      (harmonicOnNhd_toReal_envelope hs hΩ hh hhs y hy)
  · -- Without a harmonic minorant the supremum is empty.
    have hbot : ∀ y, greatestHarmonicMinorant s Ω y = ⊥ := fun y ↦
      le_bot_iff.1 (greatestHarmonicMinorant_le fun h hh hhs ↦ absurd ⟨h, hh, hhs⟩ hmin)
    simp only [hbot, EReal.toReal_bot]
    exact harmonicOnNhd_const 0

end TauCeti
