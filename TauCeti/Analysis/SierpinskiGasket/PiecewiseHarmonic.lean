/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.LevelForm
public import TauCeti.Analysis.SierpinskiGasket.OscillationDecay
import Mathlib.Topology.ExtendFrom
import TauCeti.Analysis.SierpinskiGasket.Holder
import TauCeti.Analysis.SierpinskiGasket.Neighbors
import TauCeti.Analysis.SierpinskiGasket.Renormalisation
import TauCeti.Data.Set.UnionLift
import TauCeti.Topology.LimUnder
import TauCeti.Topology.UniformSpace.Extension

/-!
# Piecewise harmonic functions on the Sierpiński gasket

A function `g` *follows the rule from level `m`* (`FollowsRuleFrom m g`) when its restriction
`g ∘ F_w` to every cell of level `m` follows the `(2/5, 2/5, 1/5)` rule. These are the piecewise
harmonic functions of level `m`: they are harmonic inside each cell of level `m`, with arbitrary
values at the vertices `V_m`. The condition weakens as `m` grows (`FollowsRuleFrom.mono`), and for
`m = 0` it is `FollowsRule` (`followsRuleFrom_zero_iff`).

Every function `f` on `V_m` has exactly one such extension to the gasket. It is constructed here as
`harmonicExtension m f`: the values on `V_*` are computed level by level with the rule, and the
values elsewhere are limits along `V_*`. On an attractor `K` of the Sierpiński system it is the
only function that is continuous on `K`, follows the rule from level `m`, and agrees with `f` on
`V_m` (`FollowsRuleFrom.eqOn_harmonicExtension_of_isAttractor`), and as a function on the plane it
depends only on the values of `f` on `V_m` (`harmonicExtension_congr`). Its values lie between the
bounds of `f` on `V_m` (`FollowsRuleFrom.mapsTo_of_isAttractor`).

If `g` follows the rule from level `m`, the level forms satisfy `E_n(u, g) = E_m(u, g)` for every
`u` and every `n ≥ m` (`FollowsRuleFrom.energyForm_eq`), so the energies of `g` are constant from
level `m` on.

## Main definitions

* `TauCeti.SierpinskiGasket.FollowsRuleFrom`: the rule in every cell of level `m` and beyond.
* `TauCeti.SierpinskiGasket.harmonicExtension`: the piecewise harmonic extension of the values of
  a function on `V_m`.

## Main results

* `TauCeti.SierpinskiGasket.FollowsRuleFrom.mapsTo_of_isAttractor`: the maximum principle.
* `TauCeti.SierpinskiGasket.continuousOn_harmonicExtension`: the extension is continuous on the
  gasket.
* `TauCeti.SierpinskiGasket.FollowsRuleFrom.eqOn_harmonicExtension_of_isAttractor`: uniqueness.
* `TauCeti.SierpinskiGasket.FollowsRuleFrom.energyForm_eq`: the level forms are constant from
  level `m` on.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Theorem 4.7, Corollary 6.14 and Proposition 7.2.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  p. 1200.
-/

public section

noncomputable section

open Set Topology

namespace TauCeti.SierpinskiGasket

/-! ### The rule from a level on -/

/-- `g` *follows the `(2/5, 2/5, 1/5)` rule from level `m`* when its restriction to every cell of
level `m` follows the rule: `g` is piecewise harmonic, with no condition relating its values at
the vertices of level `m`. -/
def FollowsRuleFrom (m : ℕ) (g : Plane → ℝ) : Prop :=
  ∀ w : List (Fin 3), w.length = m → FollowsRule (g ∘ sierpinskiIFS.wordMap w)

/-- The defining property of `FollowsRuleFrom`. -/
theorem followsRuleFrom_iff {m : ℕ} {g : Plane → ℝ} :
    FollowsRuleFrom m g ↔
      ∀ w : List (Fin 3), w.length = m → FollowsRule (g ∘ sierpinskiIFS.wordMap w) :=
  Iff.rfl

/-- Following the rule from level `0` is following the rule. -/
@[simp]
theorem followsRuleFrom_zero_iff {g : Plane → ℝ} : FollowsRuleFrom 0 g ↔ FollowsRule g := by
  simp [followsRuleFrom_iff, List.length_eq_zero_iff]

/-- A function follows the rule from level `m` exactly when, in every cell of level at least `m`,
its value at the midpoint of each side is given by the rule. -/
theorem followsRuleFrom_iff_forall_le_length {m : ℕ} {g : Plane → ℝ} :
    FollowsRuleFrom m g ↔ ∀ w : List (Fin 3), m ≤ w.length → ∀ i : Fin 3,
      g (sierpinskiIFS.wordMap w (midpoint ℝ (corner (i + 1)) (corner (i + 2)))) =
        2 / 5 * (g (sierpinskiIFS.wordMap w (corner (i + 1))) +
          g (sierpinskiIFS.wordMap w (corner (i + 2)))) +
          1 / 5 * g (sierpinskiIFS.wordMap w (corner i)) := by
  constructor
  · intro h w hw i
    have := followsRule_iff.1 (h (w.take m) (by simpa using hw)) (w.drop m) i
    simpa only [Function.comp_apply, IFS.wordMap_take_wordMap_drop] using this
  · refine fun h w hw ↦ followsRule_iff.2 fun u i ↦ ?_
    simpa only [Function.comp_apply, IFS.wordMap_append] using h (w ++ u) (by simp [hw]) i

/-- Constant functions follow the rule from every level. -/
@[simp]
theorem followsRuleFrom_const (m : ℕ) (c : ℝ) : FollowsRuleFrom m fun _ ↦ c :=
  fun _ _ ↦ followsRule_const c

namespace FollowsRuleFrom

variable {m n : ℕ} {f g : Plane → ℝ} {K : Set Plane}

/-- The rule from level `m` implies the rule from every later level. -/
theorem mono (hg : FollowsRuleFrom m g) (hmn : m ≤ n) : FollowsRuleFrom n g :=
  followsRuleFrom_iff_forall_le_length.2 fun w hw ↦
    followsRuleFrom_iff_forall_le_length.1 hg w (hmn.trans hw)

/-- Following the rule from level `m` depends only on the values on `V_*`. -/
theorem congr (hg : FollowsRuleFrom m g) (h : EqOn f g vertexSet) : FollowsRuleFrom m f :=
  fun w hw ↦ (hg w hw).congr fun _ hx ↦ h (mapsTo_wordMap_vertexSet w hx)

/-- The restriction of a function following the rule from level `m + 1` to a cell of level `1`
follows the rule from level `m`. -/
theorem comp_cellMap (hg : FollowsRuleFrom (m + 1) g) (i : Fin 3) :
    FollowsRuleFrom m (g ∘ cellMap i) := fun w hw ↦ by
  simpa [IFS.wordMap_cons, Function.comp_assoc] using hg (i :: w) (by simp [hw])

/-- The sum of two functions following the rule from level `m` follows it from level `m`. -/
theorem add (hf : FollowsRuleFrom m f) (hg : FollowsRuleFrom m g) : FollowsRuleFrom m (f + g) :=
  fun w hw ↦ (hf w hw).add (hg w hw)

/-- A scalar multiple of a function following the rule from level `m` follows it from level
`m`. -/
theorem const_smul (hg : FollowsRuleFrom m g) (c : ℝ) : FollowsRuleFrom m (c • g) :=
  fun w hw ↦ (hg w hw).const_smul c

/-- The negative of a function following the rule from level `m` follows it from level `m`. -/
theorem neg (hg : FollowsRuleFrom m g) : FollowsRuleFrom m (-g) := fun w hw ↦ (hg w hw).neg

/-- The difference of two functions following the rule from level `m` follows it from level
`m`. -/
theorem sub (hf : FollowsRuleFrom m f) (hg : FollowsRuleFrom m g) : FollowsRuleFrom m (f - g) :=
  fun w hw ↦ (hf w hw).sub (hg w hw)

/-- A finite linear combination of functions following the rule from level `m` follows it from
level `m`. -/
theorem sum_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ) {g : ι → Plane → ℝ}
    (hg : ∀ i ∈ s, FollowsRuleFrom m (g i)) :
    FollowsRuleFrom m fun x ↦ ∑ i ∈ s, c i * g i x := by
  rw [followsRuleFrom_iff_forall_le_length]
  intro w hw i
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  linear_combination c j * followsRuleFrom_iff_forall_le_length.1 (hg j hj) w hw i

/-! ### The maximum principle and uniqueness -/

/-- **The maximum principle on the vertices of a cell.** In a cell of level `m`, a function
following the rule from level `m` stays, at the vertices of `V_*`, in every closed interval
containing its values at the three corners of the cell. -/
theorem wordMap_mem_Icc (hg : FollowsRuleFrom m g) {w : List (Fin 3)} (hw : w.length = m)
    {a b : ℝ} (h : ∀ i, g (sierpinskiIFS.wordMap w (corner i)) ∈ Icc a b) {x : Plane}
    (hx : x ∈ vertexSet) : g (sierpinskiIFS.wordMap w x) ∈ Icc a b :=
  Icc_subset_Icc (Finset.le_inf' _ _ fun i _ ↦ (h i).1) (Finset.sup'_le _ _ fun i _ ↦ (h i).2)
    ((hg w hw).mapsTo_vertexSet hx)

/-- **The maximum principle on `V_*`.** A function following the rule from level `m` stays on
`V_*` in every closed interval containing its values on `V_m`. -/
theorem mapsTo_vertexSet (hg : FollowsRuleFrom m g) {a b : ℝ}
    (h : MapsTo g (vertices m) (Icc a b)) : MapsTo g vertexSet (Icc a b) := by
  intro x hx
  obtain ⟨w, rfl, y, hy, rfl⟩ := exists_mem_wordMap_image_vertexSet hx m
  exact hg.wordMap_mem_Icc rfl (fun i ↦ h (wordMap_corner_mem_vertices w i)) hy

/-- **The maximum principle on the gasket.** A function continuous on an attractor `K` and
following the rule from level `m` stays on `K` in every closed interval containing its values on
`V_m`. -/
theorem mapsTo_of_isAttractor (hK : sierpinskiIFS.IsAttractor K) (hg : FollowsRuleFrom m g)
    (hc : ContinuousOn g K) {a b : ℝ} (h : MapsTo g (vertices m) (Icc a b)) :
    MapsTo g K (Icc a b) := by
  rw [← closure_vertexSet hK] at hc ⊢
  simpa only [isClosed_Icc.closure_eq] using (hg.mapsTo_vertexSet h).closure_of_continuousOn hc

/-- Two functions following the rule from level `m` that agree on `V_m` agree on `V_*`. -/
theorem eqOn_vertexSet (hf : FollowsRuleFrom m f) (hg : FollowsRuleFrom m g)
    (h : EqOn f g (vertices m)) : EqOn f g vertexSet := by
  intro x hx
  have := (hf.sub hg).mapsTo_vertexSet (a := 0) (b := 0) (fun y hy ↦ by simp [h hy]) hx
  simpa [sub_eq_zero] using this

/-- **Uniqueness of the piecewise harmonic extension.** Two functions continuous on an attractor
`K` and following the rule from level `m` that agree on `V_m` agree on `K`. -/
theorem eqOn_of_isAttractor (hK : sierpinskiIFS.IsAttractor K) (hf : FollowsRuleFrom m f)
    (hg : FollowsRuleFrom m g) (hfK : ContinuousOn f K) (hgK : ContinuousOn g K)
    (h : EqOn f g (vertices m)) : EqOn f g K :=
  (hf.eqOn_vertexSet hg h).of_subset_closure hfK hgK (vertexSet_subset_of_isAttractor hK)
    (closure_vertexSet hK).ge

/-- In a cell of level `m + k`, a function following the rule from level `m` and bounded by `B` on
`V_m` oscillates by at most `(3/5)^k (2 B)` at the vertices. -/
private theorem abs_wordMap_sub_wordMap_le (hg : FollowsRuleFrom m g) {B : ℝ}
    (hB : ∀ x ∈ vertices m, |g x| ≤ B) {k : ℕ} {w : List (Fin 3)} (hw : w.length = m + k)
    {x y : Plane} (hx : x ∈ vertexSet) (hy : y ∈ vertexSet) :
    |g (sierpinskiIFS.wordMap w x) - g (sierpinskiIFS.wordMap w y)| ≤ (3 / 5) ^ k * (2 * B) := by
  have hu : (w.take m).length = m := by simp [hw]
  have hv : (w.drop m).length = k := by simp [hw]
  have h (i : Fin 3) := abs_le.1 (hB _ (hu ▸ wordMap_corner_mem_vertices (w.take m) i))
  have key := (hg _ hu).abs_wordMap_sub_wordMap_le (w.drop m) hx hy
  simp only [Function.comp_apply, IFS.wordMap_take_wordMap_drop, hv] at key
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [two_mul, ← sub_neg_eq_add]
  exact sub_le_sub (Finset.sup'_le _ _ fun i _ ↦ (h i).2) (Finset.le_inf' _ _ fun i _ ↦ (h i).1)

/-- **Uniform continuity on the vertices.** A function following the rule from level `m` is
uniformly continuous on `V_*`. -/
theorem uniformContinuousOn_vertexSet (hg : FollowsRuleFrom m g) :
    UniformContinuousOn g vertexSet := by
  obtain ⟨B, hB⟩ := ((vertices m).image fun x ↦ |g x|).exists_le
  replace hB (x : Plane) (hx : x ∈ vertices m) : |g x| ≤ B :=
    hB _ (Finset.mem_image_of_mem _ hx)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB _ (corner_mem_vertices m 0))
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (4 * B + 1) by positivity)
    (show (3 / 5 : ℝ) < 1 by norm_num)
  refine ⟨√3 / 2 * (1 / 2) ^ (m + k), by positivity, fun x hx y hy hxy ↦ ?_⟩
  have h := le_two_mul_of_dist_lt (d := fun x y ↦ |g x - g y|) (B := (3 / 5) ^ k * (2 * B))
    (fun z hz ↦ ?_) subset_rfl (fun z hz ↦ exists_mem_wordMap_image_vertexSet hz (m + k))
    (fun x _ y _ z _ ↦ abs_sub_le _ _ _) ?_ hx hy hxy
  · rw [lt_div_iff₀ (by positivity)] at hk
    rw [Real.dist_eq]
    linarith [pow_pos (show (0 : ℝ) < 3 / 5 by norm_num) k]
  · obtain ⟨n, hn⟩ := mem_vertexSet.1 hz
    exact mem_convexHull_of_mem_vertices hn
  · rintro w hw - - ⟨x, hx, rfl⟩ - - ⟨y, hy, rfl⟩
    exact hg.abs_wordMap_sub_wordMap_le hB hw hx hy

/-! ### The level forms -/

/-- **The level forms are constant from level `m` on.** If `g` follows the rule from level `m`,
then `E_n(u, g) = E_m(u, g)` for every `u` and every `n ≥ m`. -/
theorem energyForm_eq (hg : FollowsRuleFrom m g) (hmn : m ≤ n) (u : Plane → ℝ) :
    energyForm n u g = energyForm m u g := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih]
    exact energyForm_succ_of_rule (fun w ↦
      followsRuleFrom_iff_forall_le_length.1 hg (List.ofFn w) (by simpa using hn)) u

/-- The energies of a function following the rule from level `m` are constant from level `m`
on. -/
theorem energy_eq (hg : FollowsRuleFrom m g) (hmn : m ≤ n) : energy n g = energy m g := by
  rw [← energyForm_self, hg.energyForm_eq hmn, energyForm_self]

end FollowsRuleFrom

/-! ### The piecewise harmonic extension -/

/-- The stages of the extension of the values of `f` on `V_m`: `f` itself up to level `m`, and
then the values on `V_(n+1)` are computed from those on `V_n` by the rule. -/
private def extensionStage (m : ℕ) (f : Plane → ℝ) : ℕ → Plane → ℝ
  | 0 => f
  | n + 1 => if m ≤ n then ruleExtension n (extensionStage m f n) else f

private theorem extensionStage_succ (f : Plane → ℝ) {m n : ℕ} (h : m ≤ n) :
    extensionStage m f (n + 1) = ruleExtension n (extensionStage m f n) :=
  ite_eq_left h

private theorem extensionStage_of_le (f : Plane → ℝ) {m n : ℕ} (h : n ≤ m) :
    extensionStage m f n = f := by
  cases n with
  | zero => rfl
  | succ n => exact ite_eq_right (by lia)

private theorem exists_eqOn_extensionStage (m : ℕ) (f : Plane → ℝ) :
    ∃ g : Plane → ℝ, ∀ n, EqOn g (extensionStage m f n) (vertices n) :=
  exists_forall_eqOn_of_monotone (fun _ _ h ↦ monotone_vertices h) fun n ↦ by
    rcases le_or_gt m n with h | h
    · rw [extensionStage_succ f h]
      exact eqOn_ruleExtension _ _
    · rw [extensionStage_of_le f h, extensionStage_of_le f h.le]
      exact fun _ _ ↦ rfl

/-- A function whose values on `V_*` are the extension by the rule of the values of `f` on
`V_m`. -/
private def vertexExtension (m : ℕ) (f : Plane → ℝ) : Plane → ℝ :=
  (exists_eqOn_extensionStage m f).choose

private theorem vertexExtension_eqOn (m : ℕ) (f : Plane → ℝ) (n : ℕ) :
    EqOn (vertexExtension m f) (extensionStage m f n) (vertices n) :=
  (exists_eqOn_extensionStage m f).choose_spec n

private theorem vertexExtension_eqOn_self (m : ℕ) (f : Plane → ℝ) :
    EqOn (vertexExtension m f) f (vertices m) := by
  simpa only [extensionStage_of_le f le_rfl] using vertexExtension_eqOn m f m

private theorem followsRuleFrom_vertexExtension (m : ℕ) (f : Plane → ℝ) :
    FollowsRuleFrom m (vertexExtension m f) := by
  rw [followsRuleFrom_iff_forall_le_length]
  intro w hw i
  obtain ⟨n, v, rfl⟩ : ∃ n, ∃ v : Fin n → Fin 3, List.ofFn v = w := ⟨_, w.get, List.ofFn_get w⟩
  rw [List.length_ofFn] at hw
  have hc (j : Fin 3) := vertexExtension_eqOn m f n (mem_vertices.2 ⟨v, j, rfl⟩)
  rw [hc, hc, hc, vertexExtension_eqOn m f (n + 1) (wordMap_midpoint_mem_vertices_succ v i),
    extensionStage_succ f hw]
  exact ruleExtension_wordMap_midpoint _ v i

/-- **The piecewise harmonic extension** of the values of `f` on `V_m`: on `V_*` its values are
computed from those on `V_m` by the `(2/5, 2/5, 1/5)` rule, level by level, and at the other points
of the gasket they are limits along `V_*`. Off the gasket its values carry no meaning. -/
def harmonicExtension (m : ℕ) (f : Plane → ℝ) : Plane → ℝ :=
  extendFrom vertexSet (vertexExtension m f)

private theorem harmonicExtension_eqOn_vertexSet (m : ℕ) (f : Plane → ℝ) :
    EqOn (harmonicExtension m f) (vertexExtension m f) vertexSet :=
  extendFrom_extends
    (followsRuleFrom_vertexExtension m f).uniformContinuousOn_vertexSet.continuousOn

/-- The piecewise harmonic extension follows the rule from level `m`. -/
theorem followsRuleFrom_harmonicExtension (m : ℕ) (f : Plane → ℝ) :
    FollowsRuleFrom m (harmonicExtension m f) :=
  (followsRuleFrom_vertexExtension m f).congr (harmonicExtension_eqOn_vertexSet m f)

/-- The piecewise harmonic extension of the values of `f` on `V_m` agrees with `f` on `V_m`. -/
theorem eqOn_harmonicExtension (m : ℕ) (f : Plane → ℝ) :
    EqOn (harmonicExtension m f) f (vertices m) := fun _ hx ↦
  (harmonicExtension_eqOn_vertexSet m f (vertices_subset_vertexSet m hx)).trans
    (vertexExtension_eqOn_self m f hx)

/-- The piecewise harmonic extension of the values of `f` on `V_m` depends only on these
values. -/
theorem harmonicExtension_congr {m : ℕ} {f g : Plane → ℝ} (h : EqOn f g (vertices m)) :
    harmonicExtension m f = harmonicExtension m g := by
  have hV : EqOn (vertexExtension m f) (vertexExtension m g) vertexSet :=
    (followsRuleFrom_vertexExtension m f).eqOn_vertexSet (followsRuleFrom_vertexExtension m g)
      ((vertexExtension_eqOn_self m f).trans (h.trans (vertexExtension_eqOn_self m g).symm))
  funext x
  simp only [harmonicExtension, extendFrom]
  exact Filter.limUnder_congr hV.eventuallyEq_nhdsWithin

/-- The piecewise harmonic extension is continuous on the gasket. -/
theorem continuousOn_harmonicExtension {K : Set Plane} (hK : sierpinskiIFS.IsAttractor K) (m : ℕ)
    (f : Plane → ℝ) : ContinuousOn (harmonicExtension m f) K := by
  obtain ⟨g, hg, hgf⟩ := (followsRuleFrom_vertexExtension m f).uniformContinuousOn_vertexSet
    |>.exists_continuousOn_closure_eqOn
  rw [closure_vertexSet hK] at hg
  refine hg.congr fun _ hx ↦ extendFrom_eq ((closure_vertexSet hK).ge hx) ?_
  exact ((hg _ hx).mono (vertexSet_subset_of_isAttractor hK)).congr' <|
    hgf.eventuallyEq_nhdsWithin

variable {K : Set Plane} {m : ℕ} {f g : Plane → ℝ}

/-- **The piecewise harmonic extension is characterised** as the only function continuous on the
gasket `K` that follows the rule from level `m` and agrees with `f` on `V_m`. -/
theorem FollowsRuleFrom.eqOn_harmonicExtension_of_isAttractor (hK : sierpinskiIFS.IsAttractor K)
    (hg : FollowsRuleFrom m g) (hc : ContinuousOn g K) (h : EqOn g f (vertices m)) :
    EqOn g (harmonicExtension m f) K :=
  hg.eqOn_of_isAttractor hK (followsRuleFrom_harmonicExtension m f) hc
    (continuousOn_harmonicExtension hK m f)
    (h.trans (eqOn_harmonicExtension m f).symm)

end TauCeti.SierpinskiGasket
