/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Opposite
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Path

/-!
# Continuation trajectories read backwards

Let `X₀` and `X₁` be pseudo-gradients adapted to Morse functions `f₀` and `f₁` on a compact
boundaryless manifold `M`, and record broken trajectories on levels `c₀` and `c₁`. A point of the
continuation space `N(p, r)` from `p` to `r` along the identity of `M`
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`) is a broken half-trajectory of `X₀`
leaving `p` and a broken half-trajectory of `-X₁` leaving `r` with the same end. Read backwards, it
is a broken half-trajectory of `-X₁` leaving `r` and a broken half-trajectory of `-(-X₀)` leaving
`p` with the same end: a point of the continuation space from `r` to `p` of the reversed pair
`(-X₁, -X₀)`, adapted to `(-f₁, -f₀)`, on the levels `-c₁` and `-c₀`.

The half-trajectories of `-(-X₀)` on the levels `-(-c₀)` are those of `X₀` on the levels `c₀`
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellNegNegHomeomorph`): the two Latour cells only
differ in how their levels are indexed. So exchanging the two half-trajectories is a homeomorphism
from the continuation space of `(X₀, X₁)` from `p` to `r` onto that of `(-X₁, -X₀)` from `r` to
`p` (`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceNegHomeomorph`). It keeps the
boundaries, and it exchanges the two kinds of composition maps: breaking at the source along a
broken trajectory of `X₀` becomes breaking at the target along the same trajectory read backwards,
a broken trajectory of `-X₀`, and breaking at the target along a broken trajectory of `X₁` becomes
breaking at the source along its backward reading, a broken trajectory of `-X₁` (the two theorems
`morseContinuationSpaceNegHomeomorph_morseContinuationSpaceSourceComp` and
`morseContinuationSpaceNegHomeomorph_morseContinuationSpaceTargetComp` in the namespace
`TauCeti.IsAdaptedPseudoGradient`).
The Moore path of a configuration read backwards is the reversal of its Moore path
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationPath_morseContinuationSpaceNegHomeomorph`).

These identifications are used to build, from a continuation chain system of `(f₀, f₁)`, one of
`(-f₁, -f₀)` (`TauCeti.IsAdaptedPseudoGradient.negContinuationChainSystem`), and to identify its
continuation cocycle with the transposed continuation cocycle of `(f₀, f₁)`.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseLatourCellNegNegHomeomorph`: the Latour cells of `X` on the levels `c` are those of `-(-X)`
  on the levels `-(-c)`.
* `morseContinuationSpaceNegHomeomorph`: a continuation configuration of `(X₀, X₁)` read backwards
  is one of `(-X₁, -X₀)`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseContinuationSpaceNegHomeomorph_mem_morseContinuationSpaceBoundary_iff`: reading backwards
  keeps the boundaries.
* `morseContinuationSpaceNegHomeomorph_morseContinuationSpaceSourceComp`,
  `morseContinuationSpaceNegHomeomorph_morseContinuationSpaceTargetComp`: reading backwards
  exchanges the composition maps breaking at the source and at the target.
* `morseContinuationPath_morseContinuationSpaceNegHomeomorph`: the Moore path of a configuration
  read backwards is the reversed Moore path.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 9 (continuation
  maps, and the continuation trajectories of `-f` in the proof of Poincaré duality).
-/

public section

noncomputable section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {ι : Type*}

namespace IsAdaptedPseudoGradient

/-! ### The Latour cells of `-(-X)` -/

section NegNeg

variable {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : IsAdaptedPseudoGradient f X)
  (hf : IsMorse 𝓘(ℝ, E) f) (c : ι → ℝ)

/-- Membership in a Latour cell only depends on `f`, `X` and `c`, read through the identification
of the index sets of the levels. -/
private theorem mem_morseLatourCell_congr {f' : M → ℝ} {X' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hX' : IsAdaptedPseudoGradient f' X') {c' : ι → ℝ} (hff : f' = f) (hXX : X' = X)
    (hcc : c' = c) {x : M} (h : c' ⁻¹' Iio (f' x) = c ⁻¹' Iio (f x))
    (yw : M × (c ⁻¹' Iio (f x) → M)) :
    (yw.1, yw.2 ∘ Set.equivOfEq h) ∈ hX'.morseLatourCell c' x ↔ yw ∈ hX.morseLatourCell c x := by
  subst hff hXX hcc
  exact Iff.rfl

/-- Membership in the unstable records only depends on `f`, `X` and `c`, read through the
identification of the index sets of the levels. -/
private theorem mem_morseUnstableRecords_congr {f' : M → ℝ}
    {X' : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX' : IsAdaptedPseudoGradient f' X') {c' : ι → ℝ}
    (hff : f' = f) (hXX : X' = X) (hcc : c' = c) {x : M} (h : c' ⁻¹' Iio (f' x) = c ⁻¹' Iio (f x))
    (yw : M × (c ⁻¹' Iio (f x) → M)) :
    (yw.1, yw.2 ∘ Set.equivOfEq h) ∈ hX'.morseUnstableRecords x ((c' ⁻¹' Iio (f' x)).domRestrict c')
      ↔ yw ∈ hX.morseUnstableRecords x ((c ⁻¹' Iio (f x)).domRestrict c) := by
  subst hff hXX hcc
  exact Iff.rfl

/-- The composite of a trajectory and a half-trajectory in a Latour cell only depends on `f`, `X`
and `c`, read through the identifications of the index sets of the levels. -/
private theorem coe_morseLatourCellComp_congr {f' : M → ℝ}
    {X' : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX' : IsAdaptedPseudoGradient f' X') {c' : ι → ℝ}
    (hff : f' = f) (hXX : X' = X) (hcc : c' = c)
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    (hc' : ∀ i (x : criticalPoints 𝓘(ℝ, E) f'), c' i ≠ f' x) {x y : criticalPoints 𝓘(ℝ, E) f}
    {x' y' : criticalPoints 𝓘(ℝ, E) f'} (hx : (x' : M) = x) (hy : (y' : M) = y)
    (hlev : c' ⁻¹' Ioo (f' y') (f' x') = c ⁻¹' Ioo (f y) (f x))
    (hlevx : c' ⁻¹' Iio (f' x') = c ⁻¹' Iio (f x)) (hlevy : c' ⁻¹' Iio (f' y') = c ⁻¹' Iio (f y))
    (a : hX.morseBrokenTrajectorySpace c x y) (a' : hX'.morseBrokenTrajectorySpace c' x' y')
    (ha : (a' : c' ⁻¹' Ioo (f' y') (f' x') → M) =
      (a : c ⁻¹' Ioo (f y) (f x) → M) ∘ Set.equivOfEq hlev)
    (d : hX.morseLatourCell c y) (d' : hX'.morseLatourCell c' y')
    (hd : (d' : M × (c' ⁻¹' Iio (f' y') → M)) =
      ((d : M × (c ⁻¹' Iio (f y) → M)).1,
        (d : M × (c ⁻¹' Iio (f y) → M)).2 ∘ Set.equivOfEq hlevy)) :
    (hX'.morseLatourCellComp hc' x' y' (a', d') : M × (c' ⁻¹' Iio (f' x') → M)) =
      ((hX.morseLatourCellComp hc x y (a, d) : M × (c ⁻¹' Iio (f x) → M)).1,
        (hX.morseLatourCellComp hc x y (a, d) : M × (c ⁻¹' Iio (f x) → M)).2 ∘
          Set.equivOfEq hlevx) := by
  subst hff hXX hcc
  obtain rfl : x' = x := Subtype.ext hx
  obtain rfl : y' = y := Subtype.ext hy
  obtain rfl : a' = a := Subtype.ext ha
  obtain rfl : d' = d := Subtype.ext hd
  rfl

/-- **The Latour cells of `-(-X)`.** For a Morse function `f`, the Latour cell of `x` for `X` on
the levels `c` is homeomorphic to the Latour cell of `x` for `-(-X)`, adapted to `-(-f)`, on the
levels `-(-c)`: the records are the same, indexed along the equality of the two sets of levels,
`(-(-c)) ⁻¹' Iio ((-(-f)) x) = c ⁻¹' Iio (f x)`. -/
def morseLatourCellNegNegHomeomorph (x : M) :
    hX.morseLatourCell c x ≃ₜ ((hX.neg hf).neg hf.neg).morseLatourCell (-(-c)) x where
  toFun yw := ⟨(yw.val.1, yw.val.2 ∘ Set.equivOfEq (by simp only [neg_neg])),
    (mem_morseLatourCell_congr hX c ((hX.neg hf).neg hf.neg) (neg_neg f) (neg_neg X) (neg_neg c)
      (by simp only [neg_neg]) yw.val).2 yw.property⟩
  invFun yw := ⟨(yw.val.1, yw.val.2 ∘ (Set.equivOfEq (by simp only [neg_neg])).symm),
    (mem_morseLatourCell_congr hX c ((hX.neg hf).neg hf.neg) (neg_neg f) (neg_neg X) (neg_neg c)
      (by simp only [neg_neg]) _).1 yw.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

variable {hX hf c}

/-- The homeomorphism `TauCeti.IsAdaptedPseudoGradient.morseLatourCellNegNegHomeomorph` does not
move the recorded points: it only reindexes them along the equality of the two sets of levels. -/
@[simp]
theorem coe_morseLatourCellNegNegHomeomorph_apply {x : M} (yw : hX.morseLatourCell c x) :
    (hX.morseLatourCellNegNegHomeomorph hf c x yw : M × ((-(-c)) ⁻¹' Iio ((-(-f)) x) → M)) =
      ((yw : M × (c ⁻¹' Iio (f x) → M)).1,
        (yw : M × (c ⁻¹' Iio (f x) → M)).2 ∘ Set.equivOfEq (by simp only [neg_neg])) :=
  (rfl)

/-- The inverse of `TauCeti.IsAdaptedPseudoGradient.morseLatourCellNegNegHomeomorph` does not move
the recorded points either. -/
@[simp]
theorem coe_morseLatourCellNegNegHomeomorph_symm_apply {x : M}
    (yw : ((hX.neg hf).neg hf.neg).morseLatourCell (-(-c)) x) :
    ((hX.morseLatourCellNegNegHomeomorph hf c x).symm yw : M × (c ⁻¹' Iio (f x) → M)) =
      ((yw : M × ((-(-c)) ⁻¹' Iio ((-(-f)) x) → M)).1,
        (yw : M × ((-(-c)) ⁻¹' Iio ((-(-f)) x) → M)).2 ∘
          (Set.equivOfEq (by simp only [neg_neg])).symm) :=
  (rfl)

/-- The homeomorphism `TauCeti.IsAdaptedPseudoGradient.morseLatourCellNegNegHomeomorph` keeps the
boundaries of the Latour cells. -/
theorem morseLatourCellNegNegHomeomorph_mem_morseLatourCellBoundary_iff {x : M}
    {yw : hX.morseLatourCell c x} :
    hX.morseLatourCellNegNegHomeomorph hf c x yw ∈
        ((hX.neg hf).neg hf.neg).morseLatourCellBoundary (-(-c)) x ↔
      yw ∈ hX.morseLatourCellBoundary c x := by
  rw [mem_morseLatourCellBoundary, mem_morseLatourCellBoundary, not_iff_not,
    coe_morseLatourCellNegNegHomeomorph_apply]
  exact mem_morseUnstableRecords_congr hX c ((hX.neg hf).neg hf.neg) (neg_neg f) (neg_neg X)
    (neg_neg c) _ _

/-- **Reading backwards twice is compatible with the composition maps of the Latour cells.** The
composite at `y` of a broken trajectory of `X` from `x` to `y` and of a broken half-trajectory
leaving `y`, read in the Latour cell of `-(-X)`, is the composite at `y` of the trajectory read
backwards twice and of the half-trajectory, in the Latour cell of `-(-X)`. -/
theorem morseLatourCellNegNegHomeomorph_morseLatourCellComp
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) (x y : criticalPoints 𝓘(ℝ, E) f)
    (w : hX.morseBrokenTrajectorySpace c x y × hX.morseLatourCell c y) :
    hX.morseLatourCellNegNegHomeomorph hf c x (hX.morseLatourCellComp hc x y w) =
      ((hX.neg hf).neg hf.neg).morseLatourCellComp
        (neg_apply_ne_of_forall_criticalPoints_ne (neg_apply_ne_of_forall_criticalPoints_ne hc))
        (Set.equivOfEq criticalPoints_neg.symm (Set.equivOfEq criticalPoints_neg.symm x))
        (Set.equivOfEq criticalPoints_neg.symm (Set.equivOfEq criticalPoints_neg.symm y))
        ((hX.neg hf).morseBrokenTrajectorySpaceNegHomeomorph hf.neg (-c) y x
          (hX.morseBrokenTrajectorySpaceNegHomeomorph hf c x y w.1),
          hX.morseLatourCellNegNegHomeomorph hf c y w.2) :=
  Subtype.ext <| (coe_morseLatourCellNegNegHomeomorph_apply _).trans
    (coe_morseLatourCellComp_congr hX c _ (neg_neg f) (neg_neg X) (neg_neg c) hc _
      (x' := Set.equivOfEq criticalPoints_neg.symm (Set.equivOfEq criticalPoints_neg.symm x))
      (y' := Set.equivOfEq criticalPoints_neg.symm (Set.equivOfEq criticalPoints_neg.symm y)) rfl
      rfl (by simp) (by simp) (by simp) w.1 _
      (coe_morseBrokenTrajectorySpaceNegHomeomorph_morseBrokenTrajectorySpaceNegHomeomorph hX hf
        w.1) w.2 _ (coe_morseLatourCellNegNegHomeomorph_apply w.2)).symm

/-- **The Moore path of a half-trajectory of `-(-X)`.** The Moore path of a point of the Latour
cell of `x` for `X`, read in the Latour cell of `x` for `-(-X)`, is its Moore path. -/
theorem morseLatourPath_morseLatourCellNegNegHomeomorph [Countable ι] {x : M}
    (h : hX.IsMorseSmale) (hc : ∀ i (q : criticalPoints 𝓘(ℝ, E) f), c i ≠ f q)
    (hdense : ∀ r : criticalPoints 𝓘(ℝ, E) f, Ioo (f r) (f x) ⊆ closure (range c))
    (h' : ((hX.neg hf).neg hf.neg).IsMorseSmale) (hf' : IsMorse 𝓘(ℝ, E) (-(-f)))
    (hc' : ∀ i (q : criticalPoints 𝓘(ℝ, E) (-(-f))), (-(-c)) i ≠ (-(-f)) q)
    (hdense' : ∀ r : criticalPoints 𝓘(ℝ, E) (-(-f)),
      Ioo ((-(-f)) r) ((-(-f)) x) ⊆ closure (range (-(-c))))
    (yw : hX.morseLatourCell c x) :
    ((hX.neg hf).neg hf.neg).morseLatourPath h' hf' hc' hdense'
        (hX.morseLatourCellNegNegHomeomorph hf c x yw) =
      hX.morseLatourPath h hf hc hdense yw := by
  -- After substituting `f`, `X` and `c` for `-(-f)`, `-(-X)` and `-(-c)`, the two sides agree up
  -- to the reindexing of the levels along an equality of a set with itself.
  suffices key : ∀ {f' : M → ℝ} {X' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
      (hX' : IsAdaptedPseudoGradient f' X') {c' : ι → ℝ} (_ : f' = f) (_ : X' = X)
      (_ : c' = c) (h' : hX'.IsMorseSmale) (hf' : IsMorse 𝓘(ℝ, E) f')
      (hc' : ∀ i (q : criticalPoints 𝓘(ℝ, E) f'), c' i ≠ f' q)
      (hdense' : ∀ r : criticalPoints 𝓘(ℝ, E) f', Ioo (f' r) (f' x) ⊆ closure (range c'))
      (hlev : c' ⁻¹' Iio (f' x) = c ⁻¹' Iio (f x)) (yw' : hX'.morseLatourCell c' x)
      (_ : (yw' : M × (c' ⁻¹' Iio (f' x) → M)) = ((yw : M × (c ⁻¹' Iio (f x) → M)).1,
        (yw : M × (c ⁻¹' Iio (f x) → M)).2 ∘ Set.equivOfEq hlev)),
      hX'.morseLatourPath h' hf' hc' hdense' yw' = hX.morseLatourPath h hf hc hdense yw from
    key _ (neg_neg f) (neg_neg X) (neg_neg c) h' hf' hc' hdense' _ _
      (coe_morseLatourCellNegNegHomeomorph_apply yw)
  intro f' X' hX' c' hff hXX hcc h' hf' hc' hdense' hlev yw' hyw
  subst hff hXX hcc
  obtain rfl : yw' = yw := Subtype.ext hyw
  rfl

end NegNeg

/-! ### Continuation configurations read backwards -/

section Continuation

variable {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (c₀ c₁ : ι → ℝ)

/-- **Continuation configurations read backwards.** For Morse functions `f₀` and `f₁` on `M`, a
continuation configuration along the identity of `M` from `p` to `r` for `(X₀, X₁)` on the levels
`(c₀, c₁)`, a broken half-trajectory of `X₀` leaving `p` and a broken half-trajectory of `-X₁`
leaving `r` with the same end, is, with its two half-trajectories exchanged, a continuation
configuration from `r` to `p` for `(-X₁, -X₀)` on the levels `(-c₁, -c₀)`: its second
half-trajectory is a half-trajectory of `-(-X₀)` on the levels `-(-c₀)`
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellNegNegHomeomorph`). -/
def morseContinuationSpaceNegHomeomorph (p r : M) :
    hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r ≃ₜ
      (hX₁.neg hf₁).morseContinuationSpace (.id M) (hX₀.neg hf₀) hf₀.neg (-c₁) (-c₀) r p :=
  ((Homeomorph.prodComm _ _).trans
    ((Homeomorph.refl _).prodCongr (hX₀.morseLatourCellNegNegHomeomorph hf₀ c₀ p))).subtype
    fun uv ↦ by
      simp only [mem_morseContinuationSpace, Homeomorph.trans_apply, Homeomorph.coe_prodComm,
        Homeomorph.coe_prodCongr, Prod.map_snd, Prod.map_fst, Prod.snd_swap, Prod.fst_swap,
        coe_morseLatourCellNegNegHomeomorph_apply, ContinuousMap.id_apply, Homeomorph.refl_apply,
        id_eq]
      exact eq_comm

variable {hX₀ hX₁ hf₀ hf₁ c₀ c₁}

/-- The first half-trajectory of a continuation configuration read backwards is its second
half-trajectory. -/
@[simp]
theorem morseContinuationSpaceNegHomeomorph_apply_fst {p r : M}
    (uv : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r) :
    (hX₀.morseContinuationSpaceNegHomeomorph hX₁ hf₀ hf₁ c₀ c₁ p r uv).val.1 = uv.val.2 :=
  (rfl)

/-- The second half-trajectory of a continuation configuration read backwards is its first
half-trajectory, read in the Latour cell of `-(-X₀)`. -/
@[simp]
theorem morseContinuationSpaceNegHomeomorph_apply_snd {p r : M}
    (uv : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r) :
    (hX₀.morseContinuationSpaceNegHomeomorph hX₁ hf₀ hf₁ c₀ c₁ p r uv).val.2 =
      hX₀.morseLatourCellNegNegHomeomorph hf₀ c₀ p uv.val.1 :=
  (rfl)

/-- The first half-trajectory of the inverse reading of a continuation configuration of
`(-X₁, -X₀)` is its second half-trajectory, read back in the Latour cell of `X₀`. -/
@[simp]
theorem morseContinuationSpaceNegHomeomorph_symm_apply_fst {p r : M}
    (uv : (hX₁.neg hf₁).morseContinuationSpace (.id M) (hX₀.neg hf₀) hf₀.neg (-c₁) (-c₀) r p) :
    ((hX₀.morseContinuationSpaceNegHomeomorph hX₁ hf₀ hf₁ c₀ c₁ p r).symm uv).val.1 =
      (hX₀.morseLatourCellNegNegHomeomorph hf₀ c₀ p).symm uv.val.2 :=
  (rfl)

/-- The second half-trajectory of the inverse reading of a continuation configuration of
`(-X₁, -X₀)` is its first half-trajectory. -/
@[simp]
theorem morseContinuationSpaceNegHomeomorph_symm_apply_snd {p r : M}
    (uv : (hX₁.neg hf₁).morseContinuationSpace (.id M) (hX₀.neg hf₀) hf₀.neg (-c₁) (-c₀) r p) :
    ((hX₀.morseContinuationSpaceNegHomeomorph hX₁ hf₀ hf₁ c₀ c₁ p r).symm uv).val.2 = uv.val.1 :=
  (rfl)

/-- **Reading backwards keeps the boundaries.** A continuation configuration of `(X₀, X₁)` is broken
exactly when its backward reading, a continuation configuration of `(-X₁, -X₀)`, is broken. -/
theorem morseContinuationSpaceNegHomeomorph_mem_morseContinuationSpaceBoundary_iff {p r : M}
    {uv : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r} :
    hX₀.morseContinuationSpaceNegHomeomorph hX₁ hf₀ hf₁ c₀ c₁ p r uv ∈
        (hX₁.neg hf₁).morseContinuationSpaceBoundary (.id M) (hX₀.neg hf₀) hf₀.neg (-c₁) (-c₀) r
          p ↔
      uv ∈ hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ p r := by
  rw [mem_morseContinuationSpaceBoundary, mem_morseContinuationSpaceBoundary,
    morseContinuationSpaceNegHomeomorph_apply_fst, morseContinuationSpaceNegHomeomorph_apply_snd,
    morseLatourCellNegNegHomeomorph_mem_morseLatourCellBoundary_iff, or_comm]

/-- **Reading backwards turns breaking at the source into breaking at the target.** A broken
trajectory of `X₀` from `x` to `y` followed by a continuation configuration of `(X₀, X₁)` from `y`
to `r`, read backwards, is the backward reading of the configuration, from `r` to `y`, followed by
the backward reading of the trajectory, a broken trajectory of `-X₀` from `y` to `x`. -/
theorem morseContinuationSpaceNegHomeomorph_morseContinuationSpaceSourceComp
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x) (x y : criticalPoints 𝓘(ℝ, E) f₀)
    (r : M) (w : hX₀.morseBrokenTrajectorySpace c₀ x y ×
      hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ y r) :
    hX₀.morseContinuationSpaceNegHomeomorph hX₁ hf₀ hf₁ c₀ c₁ x r
        (hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x y r w) =
      (hX₁.neg hf₁).morseContinuationSpaceTargetComp (.id M) (hX₀.neg hf₀) hf₀.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀) r
        (Set.equivOfEq criticalPoints_neg.symm y) (Set.equivOfEq criticalPoints_neg.symm x)
        (hX₀.morseContinuationSpaceNegHomeomorph hX₁ hf₀ hf₁ c₀ c₁ y r w.2,
          hX₀.morseBrokenTrajectorySpaceNegHomeomorph hf₀ c₀ x y w.1) := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [morseContinuationSpaceNegHomeomorph_apply_fst, coe_morseContinuationSpaceSourceComp_apply,
      coe_morseContinuationSpaceTargetComp_apply, morseContinuationSpaceNegHomeomorph_apply_fst]
  · rw [morseContinuationSpaceNegHomeomorph_apply_snd, coe_morseContinuationSpaceSourceComp_apply,
      coe_morseContinuationSpaceTargetComp_apply, morseContinuationSpaceNegHomeomorph_apply_snd,
      morseLatourCellNegNegHomeomorph_morseLatourCellComp]
    -- The two sides differ only in the critical points `x` and `y` of `f₀` being read as critical
    -- points of `-(-f₀)` through two `Set.equivOfEq criticalPoints_neg.symm` or through one; both
    -- readings leave the underlying points of `M` unchanged, so they agree definitionally.
    rfl

/-- **Reading backwards turns breaking at the target into breaking at the source.** A continuation
configuration of `(X₀, X₁)` from `p` to `y` followed by a broken trajectory of `X₁` from `y` to
`z`, read backwards, is the backward reading of the trajectory, a broken trajectory of `-X₁` from
`z` to `y`, followed by the backward reading of the configuration, from `y` to `p`. -/
theorem morseContinuationSpaceNegHomeomorph_morseContinuationSpaceTargetComp
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x) (p : M)
    (y z : criticalPoints 𝓘(ℝ, E) f₁)
    (w : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p y ×
      hX₁.morseBrokenTrajectorySpace c₁ y z) :
    hX₀.morseContinuationSpaceNegHomeomorph hX₁ hf₀ hf₁ c₀ c₁ p z
        (hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ p y z w) =
      (hX₁.neg hf₁).morseContinuationSpaceSourceComp (.id M) (hX₀.neg hf₀) hf₀.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (Set.equivOfEq criticalPoints_neg.symm z) (Set.equivOfEq criticalPoints_neg.symm y) p
        (hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ y z w.2,
          hX₀.morseContinuationSpaceNegHomeomorph hX₁ hf₀ hf₁ c₀ c₁ p y w.1) := by
  -- Both sides put the backward reading of the trajectory in front of the half-trajectory of
  -- `-X₁` of the configuration, and keep its half-trajectory of `X₀`.
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [morseContinuationSpaceNegHomeomorph_apply_fst, coe_morseContinuationSpaceTargetComp_apply,
      coe_morseContinuationSpaceSourceComp_apply, morseContinuationSpaceNegHomeomorph_apply_fst]
  · rw [morseContinuationSpaceNegHomeomorph_apply_snd, coe_morseContinuationSpaceTargetComp_apply,
      coe_morseContinuationSpaceSourceComp_apply, morseContinuationSpaceNegHomeomorph_apply_snd]

/-- **The Moore path of a continuation configuration read backwards is the reversed Moore path.**
For Morse–Smale pseudo-gradients and levels dense between the critical values and avoiding them,
the Moore path of the backward reading of a continuation configuration of `(X₀, X₁)` from `p` to
`r` is the reversal of its Moore path. -/
theorem morseContinuationPath_morseContinuationSpaceNegHomeomorph [Countable ι]
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)
    (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
    (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
    (hc₁' : ∀ i (x : criticalPoints 𝓘(ℝ, E) (-f₁)), (-c₁) i ≠ (-f₁) x)
    (hc₀' : ∀ i (x : criticalPoints 𝓘(ℝ, E) (-f₀)), (-c₀) i ≠ (-f₀) x)
    (hdense₁' : ∀ x y : criticalPoints 𝓘(ℝ, E) (-f₁),
      Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁)))
    (hdense₀' : ∀ x y : criticalPoints 𝓘(ℝ, E) (-f₀),
      Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀)))
    (p : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₁)
    (uv : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ p r) :
    (hX₁.neg hf₁).morseContinuationPath (.id M) (hX₀.neg hf₀) (h₁.neg hf₁) (h₀.neg hf₀) hf₁.neg
        hf₀.neg hc₁' hc₀' hdense₁' hdense₀' (Set.equivOfEq criticalPoints_neg.symm r)
        (Set.equivOfEq criticalPoints_neg.symm p)
        (hX₀.morseContinuationSpaceNegHomeomorph hX₁ hf₀ hf₁ c₀ c₁ p r uv) =
      (hX₀.morseContinuationPath (.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ p r
        uv).symm := by
  -- The configuration read backwards lies over the critical points `r` and `p` of `-f₁` and `-f₀`,
  -- which are those of `f₁` and `f₀`, so the definition is unfolded through `Eq.trans`.
  refine ((hX₁.neg hf₁).morseContinuationPath_apply (.id M) (hX₀.neg hf₀) (h₁.neg hf₁)
    (h₀.neg hf₀) hf₁.neg hf₀.neg hc₁' hc₀' hdense₁' hdense₀' _ _ _).trans ?_
  rw [morseContinuationPath_apply, MoorePath.symm_trans]
  congr 1
  · rw [MoorePath.map_id, MoorePath.symm_symm]
    -- The half-trajectory of `-(-X₁)` of the configuration read backwards is its half-trajectory of
    -- `X₁`, and the critical point `r` of `f₁`, read as a critical point of `-(-f₁)` through
    -- `Set.equivOfEq`, is the same point of `M`; `-(-X₁)` and `-(-f₁)` unfold to `X₁` and `f₁`.
    rfl
  · rw [MoorePath.map_id]
    exact congrArg MoorePath.symm
      (morseLatourPath_morseLatourCellNegNegHomeomorph h₀ hc₀ (hdense₀ p) _ _ _ _ uv.val.1)

end Continuation

end IsAdaptedPseudoGradient

end TauCeti
