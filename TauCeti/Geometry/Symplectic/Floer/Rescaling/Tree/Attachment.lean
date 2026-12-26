/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Geometry.Symplectic.Floer.Compactness.Attachment
import TauCeti.Geometry.Symplectic.Floer.Compactness.RemovableSingularity.Discrete
import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree.Energy
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.Topology.Algebra.Order.Field

/-!
# The spheres of a bubble tree are attached to each other and to the limit

Let `uₙ` be Floer solutions in a closed manifold `M`, for fixed data `K = K_s ds + K_t dt` and
`J(z, x)`, which converge off finitely many bubbling points to a map `f`. At every bubbling point
`z` the rescaled solutions carry a bubble tree (`TauCeti.SmoothTwoForm.IsBubbleTree`): finitely many
spheres, holomorphic for the structure `J(z, ·)` frozen at `z`, with the masses at their bubbling
points. The tree does not say how the spheres fit together. This file proves that they form, with
`f`, a nodal configuration without loss of energy: the root sphere passes at infinity through `f z`,
every other sphere passes at infinity through the point of its parent at which it bubbles off, and
the mass of every bubbling point is the area of its sphere plus the masses of the bubbling points of
that sphere. The declarations below are in the namespace `TauCeti.SmoothTwoForm`.

* **A level is attached** (`IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel`). Let the
  rescalings `w ↦ uₙ(sₙ + εₙ w)` concentrate a mass `m` at `w₀` and converge near `w₀` to a map `f`
  with `f y → p` as `y → w₀`. A level at `w₀` (`TauCeti.SmoothTwoForm.IsBubbleLevel`), normalised by
  an energy `a` with `m < a + δ`, has the limit `p` at infinity. The threshold `δ` depends only on
  the data. This is the attachment of a bubble in a soft rescaling
  (`IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested`), whose hypotheses on
  the neck between the level and its parent follow from the level and the concentration of `m`
  (`IsBubbleLevel.exists_pos_eventually_setIntegral_neck_lt` and the two theorems on collars after
  it).
* **Attached trees** (`IsAttachedBubbleTree`). An attached bubble tree at `p : M` is a bubble tree
  whose root sphere has the limit `p` at infinity, whose mass is the area of the root sphere `v`
  plus the masses `m' z` of its bubbling points, and whose child at every bubbling point `z` is a
  bubble tree attached at `v z`.
* **Bubble trees of small mass gap are attached**
  (`IsNondegenerate.exists_pos_forall_isAttachedBubbleTree`). The mass gap bounds the energy of the
  necks of a tree, so for a gap below a threshold depending only on the data the first statement and
  the energy identity `IsNondegenerate.exists_pos_forall_eq_integral_add_sum_of_isBubbleLevel` apply
  at every level.
* **Attached trees at all the bubbling points**
  (`IsNondegenerate.exists_strictMono_forall_mem_exists_isAttachedBubbleTree`). Along one
  subsequence, solutions which converge to `f` off a finite set `Z` and concentrate masses at the
  points of `Z` carry at every `z ∈ Z` a bubble tree attached at `f z`. For the limit of
  Gromov–Floer compactness, `f` is the extension of the limit over `Z` by removal of singularities
  (`IsNondegenerate.exists_eventuallyEq_and_contMDiffOn_of_finite_energy_of_finite`), and the
  extended limit and the trees are found together by
  `IsNondegenerate.exists_contMDiffOn_and_exists_strictMono_isAttachedBubbleTree`.

## Main definitions

* `IsAttachedBubbleTree`: a bubble tree attached at a point, without loss of energy.

## Main results

* `IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel`: a level is attached at the value of its
  parent at the bubbling point.
* `IsNondegenerate.exists_pos_forall_isAttachedBubbleTree`: a bubble tree of small mass gap is
  attached.
* `IsNondegenerate.exists_strictMono_forall_mem_exists_isAttachedBubbleTree`: one subsequence
  carries attached bubble trees at all the bubbling points.
* `IsNondegenerate.exists_contMDiffOn_and_exists_strictMono_isAttachedBubbleTree`: a limit off
  finitely many bubbling points extends to a solution, which carries attached bubble trees at these
  points.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.7 (bubbles connect) and the proof of
  Theorem 5.3.1 (the bubble tree of a sequence of pseudoholomorphic spheres).
* T. H. Parker and J. G. Wolfson, *Pseudo-holomorphic maps and bubble trees*, J. Geom. Anal. **3**
  (1993), 63–98.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

/-! ### Attached bubble trees -/

section Def

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup F]

/-- **A bubble tree attached at a point.** Let `w ↦ uₙ(sₙ + εₙ w)` be rescalings of maps `uₙ`, `w₀`
a point of the rescaled plane and `m` a mass. A bubble tree at `w₀` of mass `m` with mass gap `η`,
attached at `p : M`, is a bubble tree (`TauCeti.SmoothTwoForm.IsBubbleTree`) with the following two
properties, for the sphere `v` and the masses `m'` at the bubbling points `Z` of its level at `w₀`:

* it is connected: `v` has the limit `p` at infinity, and the tree at every `z ∈ Z` is attached at
  `v z`;
* no energy is lost: `m` is the area of `v` plus `∑ z ∈ Z, m' z`, and likewise in the tree at every
  `z ∈ Z`. -/
inductive IsAttachedBubbleTree (ω : SmoothTwoForm I M) (Ks Kt : ℕ → ℝ × ℝ → M → ℝ)
    (J₀ : SmoothAlmostComplexStructure I M) (e : M → F) (η : ℝ) (u : ℕ → ℝ × ℝ → M) :
    (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → ℝ → M → Prop
  /-- An attached bubble tree is a level with limit `p` at infinity satisfying the conditions of a
  bubble tree, whose mass is the area of its sphere plus the masses of its bubbling points, with a
  bubble tree attached at `v z` for each of its bubbling points `z`. -/
  | intro {s : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ} {p : M} (ε' : ℕ → ℝ)
      (s' : ℕ → ℝ × ℝ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m' : ℝ × ℝ → ℝ) (a : ℝ)
      (level : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v p m' a)
      (unit : 0 < a ∧ m ≤ a + η)
      (mass : ∀ z ∈ Z, η ≤ m' z ∧ m' z + η ≤ m)
      (energy : m = (∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) + ∑ z ∈ Z, m' z)
      (child : ∀ z ∈ Z, IsAttachedBubbleTree ω Ks Kt J₀ e η u (fun n ↦ s n + ε n • s' n)
        (fun n ↦ ε n * ε' n) z (m' z) (v z)) :
      IsAttachedBubbleTree ω Ks Kt J₀ e η u s ε w₀ m p

variable {ω : SmoothTwoForm I M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}
  {e : M → F} {η : ℝ} {u : ℕ → ℝ × ℝ → M} {s : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ} {p : M}

/-- An attached bubble tree is a bubble tree. -/
theorem IsAttachedBubbleTree.isBubbleTree
    (h : IsAttachedBubbleTree ω Ks Kt J₀ e η u s ε w₀ m p) :
    IsBubbleTree ω Ks Kt J₀ e η u s ε w₀ m := by
  induction h with
  | intro ε' s' Z v m' a level unit mass _ _ ih => exact .intro ε' s' Z v _ m' a level unit mass ih

/-- An attached bubble tree along a sequence is an attached bubble tree along every subsequence. -/
theorem IsAttachedBubbleTree.comp_strictMono
    (h : IsAttachedBubbleTree ω Ks Kt J₀ e η u s ε w₀ m p) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsAttachedBubbleTree ω (Ks ∘ ψ) (Kt ∘ ψ) J₀ e η (u ∘ ψ) (s ∘ ψ) (ε ∘ ψ) w₀ m p := by
  induction h with
  | intro ε' s' Z v m' a level unit mass energy _ ih =>
    exact .intro (ε' ∘ ψ) (s' ∘ ψ) Z v m' a (level.comp_strictMono hψ) unit mass energy ih

end Def

/-! ### Levels and trees of small mass gap are attached -/

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- Read in complex coordinates, punctured neighbourhoods of a point of the plane are punctured
neighbourhoods. -/
private theorem tendsto_equivRealProdCLM_nhdsNE (z : ℝ × ℝ) :
    Tendsto equivRealProdCLM (𝓝[≠] (equivRealProdCLM.symm z)) (𝓝[≠] z) := by
  simpa [Tendsto] using (equivRealProdCLM.toHomeomorph.map_punctured_nhds_eq
    (equivRealProdCLM.symm z)).le

/-- The real coordinates of `r w`, for a real factor `r ≠ 0`, tend to infinity as `w → ∞`. -/
private theorem tendsto_equivRealProdCLM_smul_cocompact {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun w : ℂ ↦ equivRealProdCLM (r • w)) (cocompact ℂ) (cocompact (ℝ × ℝ)) :=
  equivRealProdCLM.toHomeomorph.isClosedEmbedding.tendsto_cocompact.comp
    (Homeomorph.smulOfNeZero r hr).isClosedEmbedding.tendsto_cocompact

/-- **A level of a bubble tree is attached at its bubbling point.** Under the hypotheses on the data
of `IsNondegenerate.exists_pos_forall_eq_integral_add_sum_of_isBubbleLevel`, there is `δ > 0` with
the following property. Let `uₙ` be eventually `C³` solutions of the Floer equation on the discs
`B_{εₙ ρ}(sₙ + εₙ w₀)`, which eventually lie in `D`, for scales `εₙ > 0` converging to some `ε₀` and
centres `sₙ + εₙ w₀ → z₀`. Suppose that the rescalings `w ↦ uₙ(sₙ + εₙ w)` concentrate a mass `m` at
`w₀`: for small `r > 0` the energies of `uₙ` over the discs `B_{εₙ r}(sₙ + εₙ w₀)` converge to
`m + g r`, with `g r → 0` as `r → 0⁺`; and that they converge through `e`, at the points `y ≠ w₀`
near `w₀`, to a map `f` with `f y → p` as `y → w₀`. Let a level at `w₀` of these rescalings
(`TauCeti.SmoothTwoForm.IsBubbleLevel`) have the limit `q` at infinity and normalisation `a`, with
`m < a + δ`. Then `p = q`: the sphere of the level passes at infinity through the limit of its
parent at the bubbling point. -/
theorem IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃s : ℕ → ℝ × ℝ⦄
      ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄
      ⦃a m ε₀ ρ : ℝ⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃g : ℝ → ℝ⦄ ⦃f : ℝ × ℝ → M⦄ ⦃p : M⦄,
      IsBubbleLevel ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e u s ε w₀ ε' s' Z v q m' a →
      (∀ᶠ n in atTop, 0 < ε n) → Tendsto ε atTop (𝓝 ε₀) →
      Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 z₀) → 0 < ρ →
      (∀ᶠ n in atTop, ball (s n + ε n • w₀) (ε n * ρ) ⊆ D) →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (ball (s n + ε n • w₀) (ε n * ρ))) →
      (∀ᶠ n in atTop, ∀ y ∈ ball (s n + ε n • w₀) (ε n * ρ),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
          (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
        ω.floerEnergyDensity Ks Kt (u n) y) atTop (𝓝 (m + g r))) →
      Tendsto g (𝓝[>] 0) (𝓝 0) → m < a + δ →
      (∀ᶠ y in 𝓝[≠] w₀, Tendsto (fun n ↦ e (u n (s n + ε n • y))) atTop (𝓝 (e (f y)))) →
      Tendsto f (𝓝[≠] w₀) (𝓝 p) → p = q := by
  obtain ⟨δ, hδ, hatt⟩ :=
    hω.exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested he he_inj hV hD hDV hJ hXs hXt hJt
      hc hJc hBs hBt
  refine ⟨δ, hδ, fun J₀ u s ε w₀ ε' s' Z v q m' a m ε₀ ρ z₀ g f p h hε hε₀ hsw hρ hBD hu hfl hm
    hg hma hf hp ↦ ?_⟩
  have hz₀ : z₀ ∈ V := hDV (hD.isClosed.mem_of_tendsto hsw
    ((hBD.and hε).mono fun n hn ↦ hn.1 (mem_ball_self (mul_pos hn.2 hρ))))
  have hBV := hBD.mono fun n hn ↦ hn.trans hDV
  have hu₁ := hu.mono fun n hn ↦ hn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hXs' α := (hXs α).continuousOn
  have hXt' α := (hXt α).continuousOn
  -- The soft rescaling hypotheses on the neck, for the composed centres and `8` times the composed
  -- scales, so that the neck stays off the unit disc of the level.
  obtain ⟨r, hr, hneck⟩ := h.exists_pos_eventually_setIntegral_neck_lt hω hJt hXs' hXt' hε hρ hBV
    hu₁ hfl hm hg hma
  have h2 (n) : 8 * (ε n * ε' n) / 4 = 2 * (ε n * ε' n) := by ring
  have h8 := tendsto_equivRealProdCLM_smul_cocompact (r := 8) (by norm_num)
  refine hatt (u := u) (l := atTop) (Ω := fun n ↦ ball (s n + ε n • w₀) (ε n * ρ))
    (s := fun n ↦ equivRealProdCLM.symm (s n + ε n • s' n))
    (c' := fun n ↦ equivRealProdCLM.symm (s n)) (ε := fun n ↦ 8 * (ε n * ε' n)) (κ := ε) (ρ := r)
    (z₀ := equivRealProdCLM.symm w₀) (f := fun w ↦ f (equivRealProdCLM w))
    (g := fun w ↦ v (equivRealProdCLM ((8 : ℝ) • w))) ?_ hε hr (.of_forall fun _ ↦ isOpen_ball)
    hBD hu hfl
    (by simpa only [h2] using hneck.mono fun _ hn ↦ hn.1)
    (by simpa only [h2] using hneck.mono fun _ hn ↦ hn.2) (fun η hη ↦ ?_)
    (fun η hη ↦ h.eventually_eventually_setIntegral_outer_collar_lt hω hJt hXs' hXt' hε hρ hBV hu₁
      hfl hm hg hη) ?_ ?_ ?_ ?_ ?_
  · -- The ratio of the scales is `8 ε'ₙ`.
    have h0 := tendsto_mul_nhdsGT_zero (.of_forall fun _ ↦ (by norm_num : (0 : ℝ) < 8))
      tendsto_const_nhds h.tendsto_scale
    exact h0.congr' (hε.mono fun n hn ↦ by field_simp)
  · -- The inner collars, at the radii `8 R`.
    have h1 := (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 8)).eventually
      (h.eventually_eventually_setIntegral_inner_collar_lt hω hJt hXs' hXt' hε hρ hBV hu₁ hfl
        (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt) he_inj hV hz₀ hε₀ hsw hη)
    simpa only [id_eq, mul_assoc] using h1
  · -- Read in the parent, the centres of the level are its centres `s'ₙ`, which tend to `w₀`.
    refine ((equivRealProdCLM.symm.continuous.tendsto w₀).comp h.tendsto_center).congr'
      (hε.mono fun n hn ↦ ?_)
    simp only [comp_apply, ← map_sub, add_sub_cancel_left, map_smul, inv_smul_smul₀ hn.ne']
  · -- Near `w₀`, the parent converges to `f`.
    filter_upwards [(tendsto_equivRealProdCLM_nhdsNE w₀).eventually hf] with y hy
    simpa only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply] using hy
  · exact hp.comp (tendsto_equivRealProdCLM_nhdsNE w₀)
  · -- Near infinity, the level converges to `v`.
    filter_upwards [h8.eventually Z.finite_toSet.isCompact.compl_mem_cocompact] with w hw
    refine (h.tendstoLocallyUniformlyOn.tendsto_at hw).congr fun n ↦ ?_
    simp only [comp_apply, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, mul_smul,
      smul_comm (8 : ℝ)]
  · exact h.tendsto_cocompact.comp h8

/-- **A bubble tree of small mass gap is attached.** Under the hypotheses on the data of
`IsNondegenerate.exists_pos_forall_eq_integral_add_sum_of_isBubbleLevel`, there is `δ > 0` with the
following property. Let `uₙ` be eventually `C³` solutions of the Floer equation on the discs
`B_{εₙ ρ}(sₙ + εₙ w₀)`, which eventually lie in `D`, for scales `εₙ > 0` converging to some `ε₀` and
centres `sₙ + εₙ w₀ → z₀`, whose rescalings `w ↦ uₙ(sₙ + εₙ w)` concentrate a mass `m` at `w₀`, and
converge through `e`, at the points `y ≠ w₀` near `w₀`, to a map `f` with `f y → p` as `y → w₀`.
Then every bubble tree (`TauCeti.SmoothTwoForm.IsBubbleTree`) at `w₀` of mass `m` of these
rescalings, with mass gap `η < δ`, is attached at `p`
(`TauCeti.SmoothTwoForm.IsAttachedBubbleTree`): the spheres of the tree are connected to each other
and to `p`, and no energy is lost between them. -/
theorem IsNondegenerate.exists_pos_forall_isAttachedBubbleTree
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃η : ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃m : ℝ⦄, η < δ →
      IsBubbleTree ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e η u s ε w₀ m →
      ∀ ⦃ε₀ ρ : ℝ⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃g : ℝ → ℝ⦄ ⦃f : ℝ × ℝ → M⦄ ⦃p : M⦄,
      (∀ᶠ n in atTop, 0 < ε n) → Tendsto ε atTop (𝓝 ε₀) →
      Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 z₀) → 0 < ρ →
      (∀ᶠ n in atTop, ball (s n + ε n • w₀) (ε n * ρ) ⊆ D) →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (ball (s n + ε n • w₀) (ε n * ρ))) →
      (∀ᶠ n in atTop, ∀ y ∈ ball (s n + ε n • w₀) (ε n * ρ),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
          (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
        ω.floerEnergyDensity Ks Kt (u n) y) atTop (𝓝 (m + g r))) →
      Tendsto g (𝓝[>] 0) (𝓝 0) →
      (∀ᶠ y in 𝓝[≠] w₀, Tendsto (fun n ↦ e (u n (s n + ε n • y))) atTop (𝓝 (e (f y)))) →
      Tendsto f (𝓝[≠] w₀) (𝓝 p) →
      IsAttachedBubbleTree ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e η u s ε w₀ m p := by
  obtain ⟨δ₁, hδ₁, hatt⟩ := hω.exists_pos_forall_eq_of_isBubbleLevel he he_inj hV hD hDV hJ hXs hXt
    hJt hc hJc hBs hBt
  obtain ⟨δ₂, hδ₂, hen⟩ := hω.exists_pos_forall_eq_integral_add_sum_of_isBubbleLevel he he_inj hV hD
    hDV hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun J₀ η u s ε w₀ m hη h ↦ ?_⟩
  obtain ⟨hη₁, hη₂⟩ := lt_min_iff.1 hη
  induction h with
  | @intro s ε w₀ m ε' s' Z v q m' a hL hunit hmass _ ih =>
    intro ε₀ ρ z₀ g f p hε hε₀ hsw hρ hBD hu hfl hm hg hf hp
    obtain rfl := hatt hL hε hε₀ hsw hρ hBD hu hfl hm hg (by linarith [hunit.2]) hf hp
    refine .intro ε' s' Z v m' a hL hunit hmass
      (hen hL hε hε₀ hsw hρ hBD hu hfl hm hg (by linarith [hunit.2])) fun z hz ↦ ?_
    -- At a bubbling point `z`, the composed rescalings concentrate the mass `m' z` and converge to
    -- the sphere `v` off `Z`, on composed discs inside those of the parent.
    have hκ := hL.tendsto_mul_scale hε hε₀
    have hsub : ∀ᶠ n in atTop, ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * 1) ⊆
        ball (s n + ε n • w₀) (ε n * ρ) := by
      filter_upwards [hL.eventually_closedBall_subset_ball hε (1 + ‖z‖) hρ,
        hκ.eventually self_mem_nhdsWithin] with n hn (hκn : 0 < ε n * ε' n)
      refine (ball_subset_closedBall.trans (closedBall_subset_closedBall' ?_)).trans hn
      rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hκn.le, mul_add]
    have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
    have hg₀ := (hL.integrable.integrableOn (s := univ)).tendsto_setIntegral_ball_nhds_zero z
    rw [Measure.restrict_univ] at hg₀
    refine ih z hz (f := v) (g := fun r ↦ ∫ y in ball z r,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y)
      (hκ.eventually self_mem_nhdsWithin) (tendsto_nhds_of_tendsto_nhdsWithin hκ)
      (hL.tendsto_add_smul hε₀ hsw z) one_pos ?_ ?_ ?_ (hL.tendsto_setIntegral_ball z hz)
      (hg₀.mono_left nhdsWithin_le_nhds) ?_
      ((hL.contMDiff.continuous.tendsto z).mono_left nhdsWithin_le_nhds)
    · filter_upwards [hsub, hBD] with n h₁ h₂ using h₁.trans h₂
    · filter_upwards [hsub, hu] with n h₁ h₂ using h₂.mono h₁
    · filter_upwards [hsub, hfl] with n h₁ h₂ using fun y hy ↦ h₂ y (h₁ hy)
    · filter_upwards [nhdsNE_le_cofinite z Z.eventually_cofinite_notMem] with y hy
      exact hL.tendstoLocallyUniformlyOn.tendsto_at hy

/-- **Attached bubble trees at all the bubbling points at once.** Let the Floer data `J`, `K_s`,
`K_t` on an open set `U` of the plane and the smooth Floer solutions `uₙ` on `U` satisfy the
hypotheses of `IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree`, with masses
`m z > 0` at the points `z` of a finite set `Z ⊆ U`. Suppose moreover that near every `z ∈ Z` the
`uₙ` converge through `e`, off `z`, to a map `f` which is continuous at `z`. Then along one
subsequence `φ` every `z ∈ Z` carries a bubble tree of mass `m z` attached at `f z`
(`TauCeti.SmoothTwoForm.IsAttachedBubbleTree`), for the structure `J₀ = J(z, ·)` frozen at `z`, with
a mass gap `η > 0` depending on `z`: the spheres of the tree are connected to each other and to
`f z`, and their areas account for the whole mass `m z`. -/
theorem IsNondegenerate.exists_strictMono_forall_mem_exists_isAttachedBubbleTree
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJc : ∀ D, IsCompact D → D ⊆ U → ∃ c > 0, ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ D, IsCompact D → D ⊆ U → ∃ B, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    {u : ℕ → ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)} {m b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) U)
    (hfl : ∀ n, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
      (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity Ks Kt (u n)) U) (hZU : ↑Z ⊆ U)
    (hJ₀ : ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hb : IntegrableOn b (U \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r,
      ω.floerEnergyDensity Ks Kt (u n) y) atTop (𝓝 (m z + ∫ y in ball z r \ {z}, b y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z)
    (hconv : ∀ z ∈ Z, ∀ᶠ y in 𝓝[≠] z, Tendsto (fun n ↦ e (u n y)) atTop (𝓝 (e (f y))))
    (hf : ∀ z ∈ Z, ContinuousAt f z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M,
      (∀ x v, J z x v = J₀ x v) ∧ ∃ η > 0,
        IsAttachedBubbleTree ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e η (u ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z
          (m z) (f z) := by
  -- About every `z ∈ Z`, a disc in `U` and the threshold of the previous theorem on it.
  have hdisc (z : ℝ × ℝ) (hz : z ∈ Z) : ∃ ρ > 0, closedBall z ρ ⊆ U :=
    Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds (hZU hz))
  choose! ρ hρ hρU using hdisc
  have hthr (z : ℝ × ℝ) (hz : z ∈ Z) :=
    let ⟨_, hc, hJcD⟩ := hJc _ (isCompact_closedBall z (ρ z)) (hρU z hz)
    let ⟨_, hBD⟩ := hB _ (isCompact_closedBall z (ρ z)) (hρU z hz)
    hω.exists_pos_forall_isAttachedBubbleTree he he_inj hU (isCompact_closedBall z (ρ z))
      (hρU z hz) hJ hXs hXt hJt hc hJcD (fun y hy x ↦ (hBD y hy x).1) fun y hy x ↦ (hBD y hy x).2
  choose! θ hθ hatt using hthr
  -- Bubble trees of mass gap below the thresholds, for the constant family over `Unit`.
  have hπ (α : M) : MapsTo (fun q : (Unit × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ ×ˢ U) ×ˢ (extChartAt I α).target) (U ×ˢ (extChartAt I α).target) :=
    fun q hq ↦ ⟨hq.1.2, hq.2⟩
  obtain ⟨φ, hφ, htree⟩ := exists_strictMono_forall_mem_exists_isBubbleTree_parametric
    (J := fun (_ : Unit) ↦ J) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (p₀ := ()) (p := fun _ ↦ ()) hω
    he he_inj (isOpen_univ.prod hU) univ_mem hU subset_rfl
    (fun α ↦ Floer.contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) (hπ α))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs α) (hπ α))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt α) (hπ α))
    (fun _ _ ↦ hJt) (fun D hD hDU ↦ (hJc D hD hDU).imp fun _ h ↦ ⟨h.1, fun _ _ ↦ h.2⟩)
    (fun D hD hDU ↦ (hB D hD hDU).imp fun _ h _ _ ↦ h) tendsto_const_nhds hu hfl hint hZU hJ₀
    hb hm hm₀ hθ
  refine ⟨φ, hφ, fun z hz ↦ ?_⟩
  obtain ⟨J₀, hJ₀z, η, hη, hηθ, hT⟩ := htree z hz
  have hBU : ball z (ρ z) ⊆ U := ball_subset_closedBall.trans (hρU z hz)
  -- The solutions themselves are the rescaling `w ↦ uₙ(0 + 1 • w)`.
  refine ⟨J₀, hJ₀z, η, hη, hatt z hz hηθ hT (ε₀ := 1) (ρ := ρ z) (z₀ := z) (f := f)
    (g := fun r ↦ ∫ y in ball z r \ {z}, b y) (.of_forall fun _ ↦ one_pos) tendsto_const_nhds
    (by simp) (hρ z hz) ?_ ?_ ?_ ?_ ?_ ?_ ((hf z hz).tendsto.mono_left nhdsWithin_le_nhds)⟩
  · simp only [zero_add, one_smul, one_mul]
    exact .of_forall fun _ ↦ ball_subset_closedBall
  · simp only [zero_add, one_smul, one_mul]
    exact .of_forall fun n ↦ ((hu (φ n)).mono hBU).of_le (WithTop.coe_le_coe.2 le_top)
  · simp only [zero_add, one_smul, one_mul]
    exact .of_forall fun n y hy ↦ hfl (φ n) y (hBU hy)
  · simp only [zero_add, one_smul, one_mul]
    exact (hm z hz).mono fun r hr ↦ hr.comp hφ.tendsto_atTop
  · obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1
      (hU.sdiff (Z.finite_toSet.sdiff (t := {z})).isClosed) z ⟨hZU hz, fun h ↦ h.2 rfl⟩
    exact tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero hr
      (hb.mono_set fun y hy ↦ ⟨(hrU hy.1).1, fun hyZ ↦ (hrU hy.1).2 ⟨hyZ, hy.2⟩⟩)
  · simp only [zero_add, one_smul]
    exact (hconv z hz).mono fun y hy ↦ hy.comp hφ.tendsto_atTop

/-- **The limit of Floer solutions with its attached bubble trees.** Let the Floer data `J`, `K_s`,
`K_t` on an open set `U` of the plane and the smooth Floer solutions `uₙ` on `U` satisfy the
hypotheses of `IsNondegenerate.exists_strictMono_forall_mem_exists_isAttachedBubbleTree`, with data
of class `C³`. Let the `uₙ` converge through `e`, pointwise on `U \ Z` for a finite set `Z ⊆ U`, to
a `C¹` solution `v` on `U \ Z` with integrable energy density, and let them lose a mass `m z > 0`
at every `z ∈ Z`: for small `r > 0` the energies of `uₙ` over `B_r(z)` converge to `m z` plus the
energy of `v` over the punctured disc. Then:

* `v` extends across `Z`: it has the germ, off `Z`, of a map `w` which is `C³` and solves the Floer
  equation on all of `U`, whose energy density is integrable on `U` and whose energy there is that
  of `v` on `U \ Z`;
* for small `r > 0` the energies of `uₙ` over `B_r(z)`, `z ∈ Z`, converge to `m z` plus the energy
  of `w` over `B_r(z)`;
* along one subsequence `φ`, every `z ∈ Z` carries a bubble tree of mass `m z` attached at `w z`
  (`TauCeti.SmoothTwoForm.IsAttachedBubbleTree`), for the structure `J(z, ·)` frozen at `z`, with a
  mass gap `η > 0`. -/
theorem IsNondegenerate.exists_contMDiffOn_and_exists_strictMono_isAttachedBubbleTree
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hJ : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJc : ∀ D, IsCompact D → D ⊆ U → ∃ c > 0, ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ D, IsCompact D → D ⊆ U → ∃ B, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    {u : ℕ → ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)} {m : ℝ × ℝ → ℝ} {v : ℝ × ℝ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) U)
    (hfl : ∀ n, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
      (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity Ks Kt (u n)) U) (hZU : ↑Z ⊆ U)
    (hJ₀ : ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (U \ ↑Z))
    (hvfl : ∀ y ∈ U \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
      (ω.perturbedMFDeriv Ks Kt v y).toLinearMap)
    (hvint : IntegrableOn (ω.floerEnergyDensity Ks Kt v) (U \ ↑Z))
    (hconv : ∀ y ∈ U \ ↑Z, Tendsto (fun n ↦ e (u n y)) atTop (𝓝 (e (v y))))
    (hm : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r,
      ω.floerEnergyDensity Ks Kt (u n) y) atTop
      (𝓝 (m z + ∫ y in ball z r \ {z}, ω.floerEnergyDensity Ks Kt v y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ w : ℝ × ℝ → M, (∀ y ∈ U \ ↑Z, w =ᶠ[𝓝 y] v) ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 w U ∧
      (∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (w y))
        (ω.perturbedMFDeriv Ks Kt w y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity Ks Kt w) U ∧
      ∫ y in U, ω.floerEnergyDensity Ks Kt w y = ∫ y in U \ ↑Z, ω.floerEnergyDensity Ks Kt v y ∧
      (∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r,
        ω.floerEnergyDensity Ks Kt (u n) y) atTop
        (𝓝 (m z + ∫ y in ball z r, ω.floerEnergyDensity Ks Kt w y))) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M,
        (∀ x v, J z x v = J₀ x v) ∧ ∃ η > 0,
          IsAttachedBubbleTree ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e η (u ∘ φ) (fun _ ↦ 0)
            (fun _ ↦ 1) z (m z) (w z) := by
  have : T2Space M := .of_injective_continuous he_inj
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt)
  obtain ⟨w, hwv, hw, hwfl, hwint, hwE, hwZ⟩ :=
    hω.exists_eventuallyEq_and_contMDiffOn_of_finite_energy_of_finite (ℓ := 3) le_rfl hU hJ hXs hXt
      hJt hZU hv hvfl hvint
  obtain ⟨φ, hφ, htree⟩ := hω.exists_strictMono_forall_mem_exists_isAttachedBubbleTree he he_inj hU
    (fun α ↦ (hJ α).of_le (by norm_num)) (fun α ↦ (hXs α).of_le (by norm_num))
    (fun α ↦ (hXt α).of_le (by norm_num)) hJt hJc hB hu hfl hint hZU hJ₀ hvint hm hm₀ (f := w)
    (fun z hz ↦ by
      filter_upwards [nhdsNE_le_cofinite z Z.eventually_cofinite_notMem,
        nhdsWithin_le_nhds (hU.mem_nhds (hZU hz))] with y hyZ hyU
      rw [(hwv y ⟨hyU, hyZ⟩).eq_of_nhds]
      exact hconv y ⟨hyU, hyZ⟩)
    fun z hz ↦ hw.continuousOn.continuousAt (hU.mem_nhds (hZU hz))
  refine ⟨w, hwv, hw, hwfl, hwint, hwE, fun z hz ↦ ?_, φ, hφ, htree⟩
  filter_upwards [hm z hz, hwZ z hz] with r hr hwr
  rwa [← hwr.1]

end TauCeti.SmoothTwoForm
