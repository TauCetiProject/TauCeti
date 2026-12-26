/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Covering.Basic
public import TauCeti.Analysis.Complex.Conformal.Koebe
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Calculus.Deriv.Inverse
import TauCeti.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Topology.Covering.LocalSection
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Holomorphic covers between plane sets

A holomorphic map `p` of a plane set `U` into a plane set `Ω` is called here a *holomorphic cover*
if every holomorphic map of an open disc into `Ω` lifts through `p` to a holomorphic map into `U`,
with any prescribed lift of one value. If `Ω` is open then so is `U`, and `p` restricts to a
covering map `U → Ω` (`TauCeti.IsHolomorphicCoverOn.isCoveringMap`); it need not be surjective, and
`U` need not be connected.

Stating the lifting property for whole discs, instead of small unspecified neighbourhoods, makes the
notion stable under composition and under restriction of the target with no topological hypotheses.
By Montel's theorem applied to the lifts, a nonconstant locally uniform limit on the unit disc of
holomorphic covers whose sources contain the disc and shrink to it is again a holomorphic cover.

## Main declarations

* `TauCeti.IsHolomorphicCoverOn p U Ω`: `p` is a holomorphic cover of `Ω` by `U`.
* `TauCeti.IsHolomorphicCoverOn.of_leftInvOn`: a biholomorphic map is a holomorphic cover.
* `TauCeti.IsHolomorphicCoverOn.comp`: holomorphic covers compose.
* `TauCeti.IsHolomorphicCoverOn.restrictPreimage`: a holomorphic cover of `Ω` restricts to one
  of any subset of `Ω`.
* `TauCeti.IsHolomorphicCoverOn.exists_section`: holomorphic sections over discs.
* `TauCeti.IsHolomorphicCoverOn.isOpen_source`: the source of a holomorphic cover of an open set is
  open.
* `TauCeti.IsHolomorphicCoverOn.div_le_norm_deriv`: a lower bound for the derivative of a
  holomorphic cover whose source lies in a disc.
* `TauCeti.IsHolomorphicCoverOn.surjOn`: a holomorphic cover of a preconnected open set by a
  nonempty set is surjective.
* `TauCeti.IsHolomorphicCoverOn.isCoveringMap`: a holomorphic cover of an open set is a covering
  map.
* `TauCeti.IsHolomorphicCoverOn.of_tendstoLocallyUniformlyOn`: a nonconstant locally uniform limit
  on the unit disc of holomorphic covers whose sources contain the unit disc and shrink to it is a
  holomorphic cover.
* `TauCeti.isHolomorphicCoverOn_koebeMap`: the Koebe map is a holomorphic cover of the unit disc
  minus its branch value.

## References

* Y. Fisher, J. H. Hubbard, B. S. Wittner, *A proof of the uniformization theorem for arbitrary
  plane domains*, Proc. Amer. Math. Soc. 104 (1988), 413–418.
-/

public section

namespace TauCeti

open Complex Set Metric Filter Topology

/-- A map `p` is a **holomorphic cover** of `Ω ⊆ ℂ` by `U ⊆ ℂ` if it is holomorphic on `U`, maps `U`
into `Ω`, and every holomorphic map of an open disc into `Ω` lifts through `p` to a holomorphic map
of the disc into `U`, with any prescribed lift of one value. Surjectivity onto `Ω` is not
required. -/
structure IsHolomorphicCoverOn (p : ℂ → ℂ) (U Ω : Set ℂ) : Prop where
  /-- A holomorphic cover is holomorphic on its source. -/
  differentiableOn : DifferentiableOn ℂ p U
  /-- A holomorphic cover maps its source into its target. -/
  mapsTo : MapsTo p U Ω
  /-- A holomorphic map of a disc into the target lifts through a holomorphic cover, with any
  prescribed lift of one value. -/
  exists_lift ⦃c : ℂ⦄ ⦃r : ℝ⦄ ⦃f : ℂ → ℂ⦄ (hf : DifferentiableOn ℂ f (ball c r))
    (hfΩ : MapsTo f (ball c r) Ω) ⦃w z : ℂ⦄ (hw : w ∈ ball c r) (hz : z ∈ U) (hpz : p z = f w) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c r) ∧ MapsTo g (ball c r) U ∧
      EqOn (p ∘ g) f (ball c r) ∧ g w = z

namespace IsHolomorphicCoverOn

variable {p q : ℂ → ℂ} {U V Ω Ω' : Set ℂ}

/-- A holomorphic map with a holomorphic inverse is a holomorphic cover. -/
theorem of_leftInvOn {g : ℂ → ℂ} (hp : DifferentiableOn ℂ p U) (hpU : MapsTo p U Ω)
    (hg : DifferentiableOn ℂ g Ω) (hgΩ : MapsTo g Ω U) (hpg : LeftInvOn p g Ω)
    (hgp : LeftInvOn g p U) : IsHolomorphicCoverOn p U Ω where
  differentiableOn := hp
  mapsTo := hpU
  exists_lift _ _ f hf hfΩ _ _ _ hz hpz := ⟨g ∘ f, hg.comp hf hfΩ, hgΩ.comp hfΩ,
    fun _ hx => hpg (hfΩ hx), by rw [Function.comp_apply, ← hpz, hgp hz]⟩

/-- **Composition.** If `q` is a holomorphic cover of `U` by `V` and `p` one of `Ω` by `U`, then
`p ∘ q` is a holomorphic cover of `Ω` by `V`. -/
theorem comp (hp : IsHolomorphicCoverOn p U Ω) (hq : IsHolomorphicCoverOn q V U) :
    IsHolomorphicCoverOn (p ∘ q) V Ω := by
  refine ⟨hp.differentiableOn.comp hq.differentiableOn hq.mapsTo, hp.mapsTo.comp hq.mapsTo, ?_⟩
  intro c r f hf hfΩ w z hw hz hpz
  obtain ⟨g, hg, hgU, hpg, hgw⟩ := hp.exists_lift hf hfΩ hw (hq.mapsTo hz) hpz
  obtain ⟨h, hh, hhV, hqh, hhw⟩ := hq.exists_lift hg hgU hw hz hgw.symm
  exact ⟨h, hh, hhV, fun x hx => (congrArg p (hqh hx)).trans (hpg hx), hhw⟩

/-- **Restriction of the target.** A holomorphic cover of `Ω` restricts, over a subset `Ω'` of `Ω`,
to a holomorphic cover of `Ω'`. -/
theorem restrictPreimage (hp : IsHolomorphicCoverOn p U Ω) (hΩ' : Ω' ⊆ Ω) :
    IsHolomorphicCoverOn p (U ∩ p ⁻¹' Ω') Ω' := by
  refine ⟨hp.differentiableOn.mono inter_subset_left, fun _ hz => hz.2, ?_⟩
  intro c r f hf hfΩ w z hw hz hpz
  obtain ⟨g, hg, hgU, hpg, hgw⟩ := hp.exists_lift hf (hfΩ.mono_right hΩ') hw hz.1 hpz
  refine ⟨g, hg, fun x hx => ⟨hgU hx, ?_⟩, hpg, hgw⟩
  rw [mem_preimage, ← Function.comp_apply (f := p), hpg hx]
  exact hfΩ hx

/-- A holomorphic cover has, over a disc contained in its target, a holomorphic section through
every point lying over that disc. -/
theorem exists_section (hp : IsHolomorphicCoverOn p U Ω) {c : ℂ} {r : ℝ} (hΩ : ball c r ⊆ Ω)
    {z : ℂ} (hz : z ∈ U) (hpz : p z ∈ ball c r) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c r) ∧ MapsTo g (ball c r) U ∧
      LeftInvOn p g (ball c r) ∧ g (p z) = z := by
  obtain ⟨g, hg, hgU, hpg, hgz⟩ :=
    hp.exists_lift differentiableOn_id ((mapsTo_id _).mono_right hΩ) hpz hz (id_eq _).symm
  exact ⟨g, hg, hgU, fun x hx => by simpa using hpg hx, hgz⟩

/-- The source of a holomorphic cover is a neighbourhood of each of its points lying over an
interior point of the target: it contains the image of a holomorphic section over a disc, which is
open. -/
theorem mem_nhds (hp : IsHolomorphicCoverOn p U Ω) {z : ℂ} (hz : z ∈ U) (hΩ : Ω ∈ 𝓝 (p z)) :
    U ∈ 𝓝 z := by
  obtain ⟨r, hr, hrΩ⟩ := Metric.mem_nhds_iff.mp hΩ
  obtain ⟨g, hg, hgU, hpg, hgz⟩ := hp.exists_section hrΩ hz (mem_ball_self hr)
  exact mem_of_superset ((isOpen_image_of_differentiableOn_of_injOn isOpen_ball hg
    hpg.injOn).mem_nhds ⟨p z, mem_ball_self hr, hgz⟩) hgU.image_subset

/-- The source of a holomorphic cover of an open set is open. -/
theorem isOpen_source (hp : IsHolomorphicCoverOn p U Ω) (hΩ : IsOpen Ω) : IsOpen U :=
  isOpen_iff_mem_nhds.mpr fun _ hz => hp.mem_nhds hz (hΩ.mem_nhds (hp.mapsTo hz))

/-- Over a disc about `p z` contained in the target, a holomorphic cover `p` has a holomorphic
section `g` through `z` whose derivative at `p z` is the inverse of the derivative of `p` at `z`. -/
private theorem exists_section_deriv (hp : IsHolomorphicCoverOn p U Ω) {z : ℂ} (hz : z ∈ U) {r : ℝ}
    (hr : 0 < r) (hΩ : ball (p z) r ⊆ Ω) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (p z) r) ∧ MapsTo g (ball (p z) r) U ∧ g (p z) = z ∧
      deriv p z * deriv g (p z) = 1 := by
  obtain ⟨g, hg, hgU, hpg, hgz⟩ := hp.exists_section hΩ hz (mem_ball_self hr)
  have hb : ball (p z) r ∈ 𝓝 (p z) := ball_mem_nhds _ hr
  have hpd : DifferentiableAt ℂ p z :=
    hp.differentiableOn.differentiableAt (hp.mem_nhds hz (mem_of_superset hb hΩ))
  refine ⟨g, hg, hgU, hgz, ?_⟩
  simpa only [hgz] using hpg.deriv_mul_deriv_eq_one hb (by rwa [hgz]) (hg.differentiableAt hb)

/-- A holomorphic cover has nonvanishing derivative at every point over the interior of its
target. -/
theorem deriv_ne_zero (hp : IsHolomorphicCoverOn p U Ω) {z : ℂ} (hz : z ∈ U)
    (hΩ : Ω ∈ 𝓝 (p z)) : deriv p z ≠ 0 := by
  obtain ⟨r, hr, hrΩ⟩ := Metric.mem_nhds_iff.mp hΩ
  obtain ⟨g, -, -, -, hmul⟩ := hp.exists_section_deriv hz hr hrΩ
  exact left_ne_zero_of_mul_eq_one hmul

/-- **A holomorphic cover with a small source and a large target expands.** If the source `U` lies
in the closed disc of radius `R` about `z ∈ U`, and the target contains the disc of radius `r`
about `p z`, then `r / R ≤ ‖deriv p z‖`. This is the Schwarz lemma for a section of `p`. -/
theorem div_le_norm_deriv (hp : IsHolomorphicCoverOn p U Ω) {z : ℂ} (hz : z ∈ U) {r R : ℝ}
    (hUR : U ⊆ closedBall z R) (hΩ : ball (p z) r ⊆ Ω) : r / R ≤ ‖deriv p z‖ := by
  have hR : 0 ≤ R := nonneg_of_mem_closedBall (hUR hz)
  rcases le_or_gt r 0 with hr | hr
  · exact (div_nonpos_of_nonpos_of_nonneg hr hR).trans (norm_nonneg _)
  obtain ⟨g, hg, hgU, hgz, hmul⟩ := hp.exists_section_deriv hz hr hΩ
  have hle : ‖deriv g (p z)‖ ≤ R / r :=
    norm_deriv_le_div_of_mapsTo_ball hg (by rw [hgz]; exact hgU.mono_right hUR) hr
  replace hmul := congrArg norm hmul
  rw [norm_mul, norm_one] at hmul
  refine div_le_of_le_mul₀ hR (norm_nonneg _) ?_
  rw [le_div_iff₀ hr] at hle
  nlinarith [mul_le_mul_of_nonneg_left hle (norm_nonneg (deriv p z))]

/-- A holomorphic cover of a preconnected open set by a nonempty set is surjective. -/
theorem surjOn (hp : IsHolomorphicCoverOn p U Ω) (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hU : U.Nonempty) : SurjOn p U Ω := by
  -- A disc in `Ω` meeting the image lies in the image.
  have key : ∀ w r, ball w r ⊆ Ω → (ball w r ∩ p '' U).Nonempty → ball w r ⊆ p '' U := by
    rintro w r hr ⟨_, hx, z, hz, rfl⟩ y hy
    obtain ⟨g, -, hgU, hpg, -⟩ := hp.exists_section hr hz hx
    exact ⟨g y, hgU hy, hpg hy⟩
  have hopen : IsOpen (p '' U) := Metric.isOpen_iff.mpr fun w hw => by
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp hΩ w (hp.mapsTo.image_subset hw)
    exact ⟨r, hr, key w r hrΩ ⟨w, mem_ball_self hr, hw⟩⟩
  obtain ⟨z, hz⟩ := hU
  refine hΩc.subset_of_closure_inter_subset hopen ⟨p z, hp.mapsTo hz, z, hz, rfl⟩ ?_
  rintro w ⟨hw, hwΩ⟩
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp hΩ w hwΩ
  exact key w r hrΩ (mem_closure_iff_nhds.mp hw _ (ball_mem_nhds w hr)) (mem_ball_self hr)

/-- **A holomorphic cover of an open plane set is a covering map.** -/
theorem isCoveringMap (hp : IsHolomorphicCoverOn p U Ω) (hΩ : IsOpen Ω) :
    IsCoveringMap (hp.mapsTo.restrict p U Ω) := by
  classical
  have := hΩ.locallyConnectedSpace
  refine .of_isLocallyInjective_of_forall_exists_section
    (hp.differentiableOn.continuousOn.mapsToRestrict hp.mapsTo) ?_ (T2Space.isSeparatedMap _) ?_
  · -- The derivative does not vanish, so `p` is locally injective.
    refine isLocallyInjective_iff_nhds.mpr fun z => ?_
    obtain ⟨W, hW, hinj⟩ := (exists_injOn_nhds_iff_deriv_ne_zero
      (hp.differentiableOn.analyticAt ((hp.isOpen_source hΩ).mem_nhds z.property))).mpr
        (hp.deriv_ne_zero z.property (hΩ.mem_nhds (hp.mapsTo z.property)))
    exact ⟨_, preimage_coe_mem_nhds_subtype.mpr (mem_nhdsWithin_of_mem_nhds hW),
      fun x hx y hy hxy => Subtype.ext (hinj hx hy (congrArg Subtype.val hxy))⟩
  · intro x
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp hΩ x x.property
    refine ⟨Subtype.val ⁻¹' ball (x : ℂ) r,
      continuous_subtypeVal.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr), fun z hz => ?_⟩
    obtain ⟨g, hg, hgU, hpg, hgz⟩ := hp.exists_section hrΩ z.property hz
    let s : Ω → U := fun y => if hy : (y : ℂ) ∈ ball (x : ℂ) r then ⟨g y, hgU hy⟩ else z
    have hs : ∀ y : Ω, (y : ℂ) ∈ ball (x : ℂ) r → (s y : ℂ) = g y := fun y hy =>
      congrArg Subtype.val (dite_eq_left hy)
    refine ⟨s, ?_, fun y hy => Subtype.ext ?_, Subtype.ext ((hs _ hz).trans hgz)⟩
    · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
      exact (hg.continuousOn.comp continuous_subtypeVal.continuousOn fun _ hy => hy).congr hs
    · exact (congrArg p (hs y hy)).trans (hpg hy)

/-- Points of nearby fibres: if `F z₀` is interior to `Ω`, `q n → F` at `z₀` and the
sources of the holomorphic covers `q n` are uniformly bounded, then the fibres of `q n` over `F z₀`
contain points converging to `z₀`. -/
private theorem exists_tendsto_fibre {F : ℂ → ℂ} {q : ℕ → ℂ → ℂ} {V : ℕ → Set ℂ} {M : ℝ}
    (hq : ∀ n, IsHolomorphicCoverOn (q n) (V n) Ω) (hVM : ∀ n, V n ⊆ closedBall 0 M)
    {z₀ : ℂ} (hz₀ : ∀ n, z₀ ∈ V n) (hF : Ω ∈ 𝓝 (F z₀))
    (hlim : Tendsto (fun n => q n z₀) atTop (𝓝 (F z₀))) :
    ∃ u : ℕ → ℂ, Tendsto u atTop (𝓝 z₀) ∧ ∀ᶠ n in atTop, u n ∈ V n ∧ q n (u n) = F z₀ := by
  obtain ⟨r, hr, hrΩ⟩ := Metric.mem_nhds_iff.mp hF
  have hr2 : 0 < r / 2 := half_pos hr
  have hdist : Tendsto (fun n => dist (F z₀) (q n z₀)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := F z₀)).dist hlim
  -- Follow the section of `q n` through `z₀` over a disc about `q n z₀`.
  have hex : ∀ n, ∃ u : ℂ, dist (F z₀) (q n z₀) < r / 2 →
      u ∈ V n ∧ q n u = F z₀ ∧ dist u z₀ ≤ 2 * M / (r / 2) * dist (F z₀) (q n z₀) := by
    intro n
    by_cases hn : dist (F z₀) (q n z₀) < r / 2
    · have hsub : ball (q n z₀) (r / 2) ⊆ Ω := by
        refine (ball_subset_ball' ?_).trans hrΩ
        rw [dist_comm]
        linarith
      obtain ⟨g, hg, hgV, hqg, hgz⟩ := (hq n).exists_section hsub (hz₀ n) (mem_ball_self hr2)
      refine ⟨g (F z₀), fun _ => ⟨hgV hn, hqg hn, ?_⟩⟩
      have hmaps : MapsTo g (ball (q n z₀) (r / 2)) (closedBall (g (q n z₀)) (2 * M)) :=
        mapsTo_closedBall_of_forall_norm_le
          (fun x hx => mem_closedBall_zero_iff.mp (hVM n (hgV hx))) (mem_ball_self hr2)
      simpa only [hgz] using dist_le_div_mul_dist_of_mapsTo_ball hg hmaps hn
    · exact ⟨z₀, fun h => absurd h hn⟩
  choose u hu using hex
  have hev : ∀ᶠ n in atTop, dist (F z₀) (q n z₀) < r / 2 := hdist.eventually_lt_const hr2
  refine ⟨u, ?_, hev.mono fun n hn => ⟨(hu n hn).1, (hu n hn).2.1⟩⟩
  exact tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hev.mono fun n hn => (hu n hn).2.2) (by simpa using hdist.const_mul (2 * M / (r / 2)))

/-- **Locally uniform limits of holomorphic covers.** Let `q n` be holomorphic covers of a set `Ω`
whose sources contain the unit disc and lie in discs `closedBall 0 (ρ n)` with `ρ n → 1`. If
`q n` converges locally uniformly on the unit disc to `F`, and `F` is not constant there, then `F`
is a holomorphic cover of `Ω` by the unit disc. -/
theorem of_tendstoLocallyUniformlyOn {F : ℂ → ℂ} {q : ℕ → ℂ → ℂ} {V : ℕ → Set ℂ} {ρ : ℕ → ℝ}
    (hq : ∀ n, IsHolomorphicCoverOn (q n) (V n) Ω) (hV : ∀ n, ball 0 1 ⊆ V n)
    (hVρ : ∀ n, V n ⊆ closedBall 0 (ρ n)) (hρ : Tendsto ρ atTop (𝓝 1))
    (hlim : TendstoLocallyUniformlyOn q F atTop (ball 0 1))
    (hF : ¬ ∃ v, ∀ z ∈ ball (0 : ℂ) 1, F z = v) : IsHolomorphicCoverOn F (ball 0 1) Ω := by
  have hqd : ∀ n, DifferentiableOn ℂ (q n) (ball 0 1) := fun n =>
    (hq n).differentiableOn.mono (hV n)
  have hFd : DifferentiableOn ℂ F (ball 0 1) := 
    _root_.TendstoLocallyUniformlyOn.differentiableOn hlim (.of_forall hqd) isOpen_ball
  -- By Hurwitz's theorem `F` omits every value omitted by all the `q n`.
  have hFΩ : MapsTo F (ball 0 1) Ω := fun z hz => by
    by_contra hv
    exact hurwitz_forall_ne isOpen_ball (convex_ball 0 1).isPreconnected (.of_forall hqd) hlim
      (.of_forall fun n x hx h => hv (mem_of_eq_of_mem h.symm ((hq n).mapsTo (hV n hx))))
      (fun h => hF ⟨_, h⟩) z hz rfl
  -- `F` is an open map, so its values are interior points of `Ω`.
  have hFo : IsOpen (F '' ball 0 1) :=
    ((hFd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball 0 1).isPreconnected).resolve_left hF _ subset_rfl isOpen_ball
  obtain ⟨M, hM⟩ := hρ.bddAbove_range
  have hVM : ∀ n, V n ⊆ closedBall 0 M := fun n =>
    (hVρ n).trans (closedBall_subset_closedBall (hM (mem_range_self n)))
  refine ⟨hFd, hFΩ, fun c r f hf hfΩ w z₀ hw hz₀ hFz => ?_⟩
  obtain ⟨u, hu, huV⟩ := exists_tendsto_fibre hq hVM (fun n => hV n hz₀)
    (mem_of_superset (hFo.mem_nhds (mem_image_of_mem F hz₀)) hFΩ.image_subset)
    (hlim.tendsto_at hz₀)
  obtain ⟨N, hN⟩ := eventually_atTop.mp huV
  -- Lift `f` through `q (n + N)` from `u (n + N)`, and extract a limit of the lifts.
  choose g hg hgV hqg hgw using fun n => (hq (n + N)).exists_lift hf hfΩ hw
    (hN (n + N) (Nat.le_add_left N n)).1 ((hN (n + N) (Nat.le_add_left N n)).2.trans hFz)
  obtain ⟨φ, G, hφ, hG, hgG⟩ := montel isOpen_ball hg (isLocallyBoundedOn_of_forall_norm_le
    fun n x hx => mem_closedBall_zero_iff.mp (hVM _ (hgV n hx)))
  have hφN : Tendsto (fun n => φ n + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  have hGw : G w = z₀ := tendsto_nhds_unique (hgG.tendsto_at hw)
    ((hu.comp hφN).congr fun n => (hgw (φ n)).symm)
  have hGball : MapsTo G (ball c r) (ball 0 1) :=
    mapsTo_ball_of_forall_norm_le (convex_ball c r).isPreconnected isOpen_ball hG
      (fun x hx => le_of_tendsto_of_tendsto' (hgG.tendsto_at hx).norm (hρ.comp hφN)
        fun n => mem_closedBall_zero_iff.mp (hVρ _ (hgV _ hx))) hw (hGw ▸ hz₀)
  refine ⟨G, hG, hGball, fun x hx => ?_, hGw⟩
  -- Pass to the limit in `q n (g n x) = f x`.
  have hsub : TendstoLocallyUniformlyOn (fun n => q (φ n + N)) F atTop (ball 0 1) :=
    TendstoLocallyUniformlyOn.comp_tendsto hlim hφN
  have hin : Tendsto (fun n => g (φ n) x) atTop (𝓝[ball 0 1] G x) := by
    rw [isOpen_ball.nhdsWithin_eq (hGball hx)]
    exact hgG.tendsto_at hx
  have hqG : Tendsto (fun n => q (φ n + N) (g (φ n) x)) atTop (𝓝 (F (G x))) :=
    hsub.tendsto_comp (hFd.continuousOn _ (hGball hx)) (hGball hx) hin
  exact tendsto_nhds_unique hqG (tendsto_const_nhds.congr fun n => (hqg (φ n) hx).symm)

end IsHolomorphicCoverOn

/-- The Koebe map is a holomorphic cover of the unit disc minus its branch value. -/
theorem isHolomorphicCoverOn_koebeMap {b : ℂ} (hb : ‖b‖ < 1) :
    IsHolomorphicCoverOn (koebeMap b) (ball 0 1 ∩ koebeMap b ⁻¹' {-b ^ 2}ᶜ)
      (ball 0 1 \ {-b ^ 2}) where
  differentiableOn := (differentiableOn_koebeMap hb).mono inter_subset_left
  mapsTo _ hz := ⟨mapsTo_koebeMap hb hz.1, hz.2⟩
  exists_lift c r f hf hfm w z hw hz hzw := by
    obtain ⟨g, hg, hgm, he, hgw⟩ := exists_lift_koebeMap
      (((convex_ball c r).isSimplyConnected ⟨w, hw⟩).hasHolomorphicSquareRoots isOpen_ball) hb hf
      (fun x hx => (hfm hx).1) (fun x hx => (hfm hx).2) hw hz.1 hzw
    refine ⟨g, hg, fun x hx => ⟨hgm hx, ?_⟩, he, hgw⟩
    rw [mem_preimage, ← Function.comp_apply (f := koebeMap b), he hx]
    exact (hfm hx).2

end TauCeti
