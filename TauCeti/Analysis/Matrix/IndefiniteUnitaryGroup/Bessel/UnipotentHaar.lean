/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.FreeEntries
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
public import TauCeti.MeasureTheory.Group.Prod
public import TauCeti.MeasureTheory.Measure.Haar.Unimodular
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
public import TauCeti.Topology.Instances.Matrix

/-!
# The measure `μ⁰` on `U⁰` is a two-sided Haar measure with an orbit cutoff

Let `U⁰ = TauCeti.besselU0 ϱ (middleGram N)` be the group of complex isometries of the split form
of `diag(1_κ, -N)` that are block unitriangular for the levels and fix the frame, for `N ≠ 0`, and
let `μ⁰ = TauCeti.besselU0Volume ϱ κ N` be the pull-back of Lebesgue measure along the free entries
`c = (c₁, c₂, c₃)` (`Matrix.besselFreeEntries`).

In the free entries the product of `U⁰` is a skew translation
(`TauCeti.besselFreeEntries_mul`): `c(uv) = c(u) + c(v) + (0, q(c₁(u), c₁(v)))`, where the
correction `q(x, y)` (`TauCeti.besselFreeCoordsMulCorrection`) has the entries
`-Σ_i x_{ai} conj(y_{bi})` for `a < b` and `-Im Σ_i x_{ai} conj(y_{ai})` for `a < ϱ`; this is the
composition law `μ(uv) = μ(u) + μ(v) + ω(u)ᴴ ω(v)` of the coordinates `(ω, μ)` of `U⁰`, read in the
free entries. So left and right translations by an element of `U⁰` act on the free entries by maps
of the form `(x, y) ↦ (x + a, y + g(x))`, which preserve Lebesgue measure. Hence `μ⁰` is a left
and right invariant Haar measure on `U⁰`; it is σ-finite and, being two-sided invariant, invariant
under inversion.

`U⁰` is closed in the unitary group `G_N` of the split form (`TauCeti.isClosed_besselU0`, over any
topological ring whose points are closed), and `G_N` is a closed subset of the matrices. So the
action of `U⁰` on `G_N` by left multiplication is proper, and `G_N` is σ-compact: the action has an
orbit cutoff for `μ⁰`, a measurable weight `β ≥ 0` on `G_N` with `∫ β(u y) dμ⁰(u) = 1` for every
`y`. For `N = 1`, `G_N` is the real group `G₁`, and the cutoff computes integrals over `U⁰ \ G₁`.
The invariance properties and the cutoff are instances, for `N` with `[NeZero N]`.

## Main definitions

* `TauCeti.besselFreeCoordsMulCorrection x y`: the correction term of the product law of `U⁰` in
  the free entries.

## Main results

* `TauCeti.isClosed_besselU0`: `U⁰` is closed in the unitary group of the split form.
* `TauCeti.besselFreeEntries_mul`: the product law of `U⁰` in the free entries.
* `TauCeti.besselU0Volume_eq_map`: `μ⁰` is the image of Lebesgue measure under the inverse of the
  free entries.
* `TauCeti.isHaarMeasure_besselU0Volume`, `TauCeti.isMulRightInvariant_besselU0Volume`,
  `TauCeti.isInvInvariant_besselU0Volume`, `TauCeti.sigmaFinite_besselU0Volume`: `μ⁰` is a σ-finite
  left Haar measure that is right invariant and invariant under inversion.
* `TauCeti.hasOrbitCutoff_besselU0Volume`: the action of `U⁰` on `G_N` by left multiplication has
  an orbit cutoff for `μ⁰`.

## References

* The statements follow the Lean project grh-lean (https://github.com/lsernau/grh-lean,
  Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean`, declarations
  `New.RealPlace.IsUnimodularHaar`, `New.RealPlace.isUnimodularHaar_besselHaar₀`,
  `New.RealPlace.exists_measurePreserving_freeEntries` and
  `New.RealPlace.IsUnimodularHaar.of_freeEntries`. There right invariance comes from right
  translations acting on the free entries through a unitriangular linear map, and the other
  properties from the uniqueness of Haar measure and the invariance of Haar measures under
  conjugation by the Bessel subgroup; here both translations are skew translations of the free
  entries, read off from the composition law of the coordinates `(ω, μ)`, and inversion invariance
  follows from two-sided invariance. The orbit cutoff comes from the existence of cutoffs for
  proper actions (`MeasureTheory.hasOrbitCutoff_of_properSMul`), as there.
* H. Xue, *Bessel models for real unitary groups: the tempered case*, Duke Math. J. 172 (2023).
-/

public section

open Matrix MeasureTheory Measure

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ]

/-! ### `U⁰` is closed -/

variable {R : Type*} [CommRing R] [StarRing R] [TopologicalSpace R] [T1Space R] [DecidableEq κ] in
/-- **`U⁰` is closed** in the unitary group of the split form of `T`: it is cut out by prescribing
entries, those at `(i, j)` with `level j ≤ level i` and those in the columns of the frame. -/
instance isClosed_besselU0 (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) :
    IsClosed (besselU0 ϱ T : Set (unitaryGroupOf (splitGram ϱ T))) := by
  have heq : (besselU0 ϱ T : Set (unitaryGroupOf (splitGram ϱ T))) =
      (fun g : unitaryGroupOf (splitGram ϱ T) ↦
          ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)) ⁻¹'
        ({M | ∀ i j, splitLevel j ≤ splitLevel i → M i j = (1 : Matrix _ _ R) i j} ∩
          {M | ∀ i j, j ∈ Set.range besselFrame → M i j = (1 : Matrix _ _ R) i j}) := by
    ext g
    simp only [SetLike.mem_coe, mem_besselU0, mem_besselU_iff_forall_le, mem_frameFixingSubgroup,
      Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [heq]
  refine IsClosed.preimage unitaryGroupOf.continuous_val (IsClosed.inter ?_ ?_) <;>
    simp only [Set.ofPred_forall] <;>
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (continuous_id.matrix_elem i j)

/-! ### The product law in the free entries -/

/-- The **correction term of the product law of `U⁰` in the free entries**: for the free entries
`x = c₁(u)` and `y = c₁(v)` at the positions `(e_a, x_i)`, the entries `-Σ_i x_{ai} conj(y_{bi})`
for `a < b` and the real numbers `-Im Σ_i x_{ai} conj(y_{ai})`. These are the free entries of
`-ω(u)ᴴ ω(v)`. -/
def besselFreeCoordsMulCorrection (x y : Fin ϱ → κ → ℂ) :
    ({p : Fin ϱ × Fin ϱ // p.1 < p.2} → ℂ) × (Fin ϱ → ℝ) :=
  (fun p ↦ -∑ i, x p.val.1 i * star (y p.val.2 i), fun a ↦ -(∑ i, x a i * star (y a i)).im)

/-- The defining equation of `TauCeti.besselFreeCoordsMulCorrection`. -/
theorem besselFreeCoordsMulCorrection_def (x y : Fin ϱ → κ → ℂ) :
    besselFreeCoordsMulCorrection x y =
      (fun p ↦ -∑ i, x p.val.1 i * star (y p.val.2 i), fun a ↦ -(∑ i, x a i * star (y a i)).im) :=
  (rfl)

/-- The correction term depends continuously on the free entries. -/
@[fun_prop]
theorem _root_.Continuous.besselFreeCoordsMulCorrection {X : Type*} [TopologicalSpace X]
    {x y : X → Fin ϱ → κ → ℂ} (hx : Continuous x) (hy : Continuous y) :
    Continuous fun t ↦ besselFreeCoordsMulCorrection (x t) (y t) := by
  simp only [besselFreeCoordsMulCorrection_def]
  fun_prop

variable [DecidableEq κ]

/-- **The product law of `U⁰` in the free entries**, for the split form of `diag(1_κ, -N)` with
`N ≠ 0`: `c(uv) = c(u) + c(v) + (0, q(c₁(u), c₁(v)))`, with `q` the correction term
`TauCeti.besselFreeCoordsMulCorrection`. -/
theorem besselFreeEntries_mul {N : ℂ} (hN : N ≠ 0) (u v : besselU0 ϱ (middleGram (κ := κ) N)) :
    besselFreeEntries (((u * v : besselU0 ϱ (middleGram (κ := κ) N)) : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) =
      besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) +
        besselFreeEntries ((v : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) +
        (0, besselFreeCoordsMulCorrection
          (besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).1
          (besselFreeEntries ((v : GL (BesselIndex ϱ κ) ℂ) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).1) := by
  have hu := besselEichler_besselOmega_besselMu (mul_right_injective₀ hN) u.property
  have hv := besselEichler_besselOmega_besselMu (mul_right_injective₀ hN) v.property
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, ← hu, ← hv, besselEichler_mul]
  -- each free entry of the product is the sum of those of the factors, plus an entry of `ωᴴ ω'`
  refine Prod.ext (funext₂ fun a i ↦ ?_) (Prod.ext (funext fun p ↦ ?_) (funext fun a ↦ ?_)) <;>
    simp [besselFreeEntries_def, besselEichler_def, besselFreeCoordsMulCorrection_def,
      Matrix.mul_apply] <;> ring

/-! ### Invariance of `μ⁰` -/

omit [DecidableEq κ] in
/-- Lebesgue measure on the free coordinates is an additive Haar measure. Instance search does not
see through `volume = volume.prod volume` on products and on nested products of functions. -/
private theorem isAddHaarMeasure_volume_besselFreeCoords :
    (volume : Measure (BesselFreeCoords ϱ κ)).IsAddHaarMeasure :=
  have : (volume : Measure (Fin ϱ → κ → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : IsAddHaarMeasure
      (volume : Measure (({p : Fin ϱ × Fin ϱ // p.1 < p.2} → ℂ) × (Fin ϱ → ℝ))) :=
    Measure.prod.instIsAddHaarMeasure _ _
  Measure.prod.instIsAddHaarMeasure _ _

variable {N : ℂ} [NeZero N] [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) N))]
  [BorelSpace (besselU0 ϱ (middleGram (κ := κ) N))]

/-- The free entries, as a measurable equivalence, carry `μ⁰` to Lebesgue measure. -/
private theorem measurePreserving_besselU0FreeEntriesHomeomorph :
    MeasurePreserving
      (besselU0FreeEntriesHomeomorph (ϱ := ϱ) (κ := κ) (NeZero.ne N)).toMeasurableEquiv
      (besselU0Volume ϱ κ N) volume := by
  have hF : (fun u : besselU0 ϱ (middleGram (κ := κ) N) ↦ besselFreeEntries
      ((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)) =
      besselU0FreeEntriesHomeomorph (NeZero.ne N) :=
    funext fun u ↦ (besselU0FreeEntriesHomeomorph_apply _ u).symm
  exact hF ▸ measurePreserving_besselFreeEntries_besselU0Volume (NeZero.ne N)

variable (ϱ κ N) in
/-- **`μ⁰` is the image of Lebesgue measure under the inverse of the free entries.** -/
theorem besselU0Volume_eq_map :
    besselU0Volume ϱ κ N = volume.map (besselU0FreeEntriesHomeomorph (NeZero.ne N)).symm :=
  ((measurePreserving_besselU0FreeEntriesHomeomorph.symm _).map_eq).symm

/-- A self-map of `U⁰` that acts on the free entries by a skew translation
`(x, y) ↦ (x + a, y + g(x))`, with `g` continuous, preserves `μ⁰`: skew translations preserve
Lebesgue measure. -/
private theorem measurePreserving_besselU0Volume_of_skew (a : Fin ϱ → κ → ℂ)
    {g : (Fin ϱ → κ → ℂ) → ({p : Fin ϱ × Fin ϱ // p.1 < p.2} → ℂ) × (Fin ϱ → ℝ)}
    (hg : Continuous g)
    {f : besselU0 ϱ (middleGram (κ := κ) N) → besselU0 ϱ (middleGram (κ := κ) N)}
    (hf : ∀ u, besselFreeEntries ((f u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) =
      ((besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).1 + a,
        (besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).2 +
          g (besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).1)) :
    MeasurePreserving f (besselU0Volume ϱ κ N) (besselU0Volume ϱ κ N) := by
  have : IsAddRightInvariant
      (volume : Measure (({p : Fin ϱ × Fin ϱ // p.1 < p.2} → ℂ) × (Fin ϱ → ℝ))) := by
    rw [volume_eq_prod]; infer_instance
  have hS : MeasurePreserving (fun c : BesselFreeCoords ϱ κ ↦ (c.1 + a, c.2 + g c.1)) :=
    measurePreserving_skew_add_right volume volume a hg.measurable
  set e := (besselU0FreeEntriesHomeomorph (ϱ := ϱ) (κ := κ) (NeZero.ne N)).toMeasurableEquiv
  have he : MeasurePreserving e (besselU0Volume ϱ κ N) volume :=
    measurePreserving_besselU0FreeEntriesHomeomorph
  have hf' : f = e.symm ∘ (fun c ↦ (c.1 + a, c.2 + g c.1)) ∘ e :=
    funext fun u ↦ e.eq_symm_apply.2 (by simp [e, hf])
  rw [hf']
  exact (he.symm e).comp (hS.comp he)

/-- **`μ⁰` is a left Haar measure on `U⁰`.** Left translation by `u` acts on the free entries by
`(x, y) ↦ (x + c₁(u), y + c₂₃(u) + q(c₁(u), x))`. -/
instance isHaarMeasure_besselU0Volume : (besselU0Volume ϱ κ N).IsHaarMeasure := by
  have hm : (besselU0Volume ϱ κ N).IsMulLeftInvariant := ⟨fun u ↦ by
    obtain ⟨c, hc⟩ : ∃ c, besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) = c := ⟨_, rfl⟩
    refine (measurePreserving_besselU0Volume_of_skew c.1
      (g := fun x ↦ c.2 + besselFreeCoordsMulCorrection c.1 x) (by fun_prop) fun v ↦ ?_).map_eq
    rw [besselFreeEntries_mul (NeZero.ne N), hc]
    exact Prod.ext (by simp [add_comm]) (by simp only [Prod.snd_add]; abel)⟩
  rw [besselU0Volume_eq_map] at hm ⊢
  have := isAddHaarMeasure_volume_besselFreeCoords (ϱ := ϱ) (κ := κ)
  have := (besselU0FreeEntriesHomeomorph (ϱ := ϱ) (κ := κ) (NeZero.ne N)).symm.continuous
    |>.isOpenPosMeasure_map (μ := volume)
      (besselU0FreeEntriesHomeomorph (ϱ := ϱ) (κ := κ) (NeZero.ne N)).symm.surjective
  have := IsFiniteMeasureOnCompacts.map volume
    (besselU0FreeEntriesHomeomorph (ϱ := ϱ) (κ := κ) (NeZero.ne N)).symm
  exact {}

/-- **`μ⁰` is right invariant.** Right translation by `u` acts on the free entries by
`(x, y) ↦ (x + c₁(u), y + c₂₃(u) + q(x, c₁(u)))`. -/
instance isMulRightInvariant_besselU0Volume : (besselU0Volume ϱ κ N).IsMulRightInvariant :=
  ⟨fun u ↦ by
    obtain ⟨c, hc⟩ : ∃ c, besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) = c := ⟨_, rfl⟩
    refine (measurePreserving_besselU0Volume_of_skew c.1
      (g := fun x ↦ c.2 + besselFreeCoordsMulCorrection x c.1) (by fun_prop) fun v ↦ ?_).map_eq
    rw [besselFreeEntries_mul (NeZero.ne N), hc]
    exact Prod.ext (by simp) (by simp only [Prod.snd_add]; abel)⟩

/-- `μ⁰` is σ-finite. -/
instance sigmaFinite_besselU0Volume : SigmaFinite (besselU0Volume ϱ κ N) := by
  have := isAddHaarMeasure_volume_besselFreeCoords (ϱ := ϱ) (κ := κ)
  exact (measurePreserving_besselFreeEntries_besselU0Volume (NeZero.ne N)).sigmaFinite

/-- **`μ⁰` is invariant under inversion**, being left and right invariant. -/
instance isInvInvariant_besselU0Volume : (besselU0Volume ϱ κ N).IsInvInvariant := by
  have := (besselU0FreeEntriesHomeomorph (ϱ := ϱ) (κ := κ) (NeZero.ne N)).secondCountableTopology
  exact isInvInvariant_of_isMulRightInvariant _

/-! ### The orbit cutoff -/

/-- **The action of `U⁰` on the unitary group `G_N` of the split form by left multiplication has an
orbit cutoff for `μ⁰`**: a measurable weight `β ≥ 0` on `G_N` with `∫ β(u y) dμ⁰(u) = 1` for every
`y`. The action is proper, as `U⁰` is closed in `G_N`, and `G_N` is σ-compact, being closed in the
matrices. -/
instance hasOrbitCutoff_besselU0Volume
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))] :
    HasOrbitCutoff (besselU0Volume ϱ κ N)
      (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) := by
  have hG := unitaryGroupOf.isClosedEmbedding_val
    (isUnit_splitGram ϱ (isUnit_middleGram (κ := κ) (NeZero.ne N).isUnit))
  have := hG.isEmbedding.secondCountableTopology
  have := hG.sigmaCompactSpace
  -- found by instance search, but not within the search for the orbit cutoff
  have : MeasurableMul (besselU0 ϱ (middleGram (κ := κ) N)) := inferInstance
  infer_instance

end TauCeti
