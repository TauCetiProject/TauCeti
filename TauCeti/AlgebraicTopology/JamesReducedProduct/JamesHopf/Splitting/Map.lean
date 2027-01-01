/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.JamesReducedProduct.JamesHopf.Total
public import TauCeti.AlgebraicTopology.JamesReducedProduct.SuspensionAdjoint
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# The splitting map of the suspended James reduced product

Let `(X, x₀)` be a pointed space whose basepoint is the zero set of a continuous function
`X → ℝ≥0`, for instance a CW complex. The adjoint
(`TauCeti.JamesReducedProduct.suspensionAdjoint`) of the total James–Hopf map
`H : J X → J(⋁ᵣ J_(r+1) X / J_r X)` is a map

`Σ(J X) → Σ(⋁ᵣ J_(r+1) X / J_r X)`

(`TauCeti.JamesReducedProduct.suspensionSplittingMap`) that compares the suspension of `J X` with
the suspension of the wedge of the filtration quotients `J_(r+1) X / J_r X`. When `Xʳ⁺¹` is
compactly generated, `J_(r+1) X / J_r X` is the `(r + 1)`-fold smash power of `X`
(`TauCeti.JamesReducedProduct.filtrationQuotientHomeomorph`).

The two main properties of the map say that it is triangular for the word-length filtration, up to
based homotopy, with the suspended collapses `Σ(J_(r+1) X) → Σ(J_(r+1) X / J_r X)` on the diagonal.
For every `r`, its composite with the projection to the summand `Σ(J_(r+1) X / J_r X)`

* restricts on `Σ(J_(r+1) X)`, up to based homotopy, to the suspension of the collapse
  `J_(r+1) X → J_(r+1) X / J_r X`
  (`reducedSuspensionMap_proj_comp_suspensionSplittingMap_comp_subtypeVal_homotopicRel_π`);
* is null-homotopic on `Σ(J_r X)`
  (`reducedSuspensionMap_proj_comp_suspensionSplittingMap_comp_subtypeVal_homotopicRel_const`).

In particular the suspended collapse `Σ(J_(r+1) X) → Σ(J_(r+1) X / J_r X)` extends over `Σ(J X)` up
to homotopy, although the collapse itself in general does not extend over `J X`.

## Main definitions

* `TauCeti.JamesReducedProduct.suspensionSplittingMap`: the map
  `Σ(J X) → Σ(⋁ᵣ J_(r+1) X / J_r X)`.

## Main results

* `TauCeti.JamesReducedProduct.exists_filtrationWedge_eq_zero_iff`: if the basepoint of `X` is the
  zero set of a continuous function `X → ℝ≥0`, then so is the wedge point of
  `⋁ᵣ J_(r+1) X / J_r X`, so that `suspensionSplittingMap` exists.
* `TauCeti.JamesReducedProduct.isClosed_singleton_of_filtrationWedge_eq_zero_iff`: if the wedge
  point is the zero set of a continuous function, the basepoint of `X` is closed.
* `reducedSuspensionMap_proj_comp_suspensionSplittingMap_comp_subtypeVal_homotopicRel_π` and
  `reducedSuspensionMap_proj_comp_suspensionSplittingMap_comp_subtypeVal_homotopicRel_const`:
  the projections of the splitting map on the suspended stages.
* `TauCeti.JamesReducedProduct.reducedSuspensionMap_comp_suspensionSplittingMap_homotopicRel`:
  naturality of the splitting map, up to based homotopy.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.I.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VII.2.
-/

public section

noncomputable section

universe u

open Set Topology
open scoped unitInterval NNReal

namespace TauCeti

namespace JamesReducedProduct

open ReducedSuspension (basepoint)

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-! ### Lengths of meridians on the wedge of the filtration quotients -/

section Lengths

open PowerSeries PowerSeries.WithPiTopology

variable (u : C(X, ℝ≥0)) (hu : ∀ x, u x = 0 ↔ x = x₀)

/-- The generating series `∏ᵢ (1 + u(xᵢ) T)` of the elementary symmetric functions of the values of
`u` on the letters of a word, as a continuous monoid homomorphism. -/
private def esymmSeries : JamesReducedProduct X x₀ →ₜ* ℝ≥0⟦X⟧ :=
  lift ⟨fun x ↦ 1 + C (u x) * PowerSeries.X,
    continuous_const.add ((continuous_C.comp u.continuous).mul continuous_const)⟩
    (by simp [(hu x₀).2 rfl])

private theorem esymmSeries_letter_mul (x : X) (w : JamesReducedProduct X x₀) :
    esymmSeries u hu (letter x * w) = (1 + C (u x) * PowerSeries.X) * esymmSeries u hu w :=
  (map_mul _ _ _).trans (congrArg (· * _) (lift_letter _ _ x))

/-- The `r`-th elementary symmetric function of the values of `u` vanishes exactly on the words of
length less than `r`. -/
private theorem coeff_esymmSeries_eq_zero_iff (w : JamesReducedProduct X x₀) (r : ℕ) :
    coeff r (esymmSeries u hu w) = 0 ↔ length w < r := by
  induction w using induction_on generalizing r with
  | one => cases r <;> simp [coeff_one]
  | letter_mul x hx w ih =>
    have hux : u x ≠ 0 := mt (hu x).1 hx
    rw [length_mul, length_letter_of_ne hx]
    cases r with
    | zero => simpa [esymmSeries_letter_mul] using ih 0
    | succ r =>
      have h : coeff (r + 1) (esymmSeries u hu (letter x * w)) =
          coeff (r + 1) (esymmSeries u hu w) + u x * coeff r (esymmSeries u hu w) := by
        simp [esymmSeries_letter_mul, add_mul, mul_assoc, coeff_succ_X_mul]
      rw [h, add_eq_zero, mul_eq_zero, ih, ih]
      simp only [hux, false_or]
      omega

include hu in
/-- If the basepoint of `X` is the zero set of a continuous function `u : X → ℝ≥0`, then the wedge
point of `⋁ᵣ J_(r+1) X / J_r X` is the zero set of a continuous function: on a word of length
`r + 1` one can take the product of the values of `u` on its letters. -/
theorem exists_filtrationWedge_eq_zero_iff :
    ∃ v : C(FiltrationWedge X x₀, ℝ≥0), ∀ z, v z = 0 ↔ z = filtrationWedgeBase X x₀ := by
  let c (r : ℕ) : C(filtration X x₀ (r + 1), ℝ≥0) :=
    ⟨fun w ↦ coeff (r + 1) (esymmSeries u hu w), (continuous_coeff ℝ≥0 (r + 1)).comp
      ((esymmSeries u hu).continuous.comp continuous_subtypeVal)⟩
  have hc (r : ℕ) (w : filtration X x₀ (r + 1)) :
      c r w = 0 ↔ (w : JamesReducedProduct X x₀) ∈ filtration X x₀ r := by
    rw [mem_filtration_iff, ← Nat.lt_succ_iff]
    exact coeff_esymmSeries_eq_zero_iff u hu _ _
  have hπ (r : ℕ) := (filtrationPair X x₀ r).isQuotientMap_ordinaryPairQuotientπ
  have hfac (r : ℕ) : Function.FactorsThrough (c r) (filtrationPair X x₀ r).ordinaryPairQuotientπ :=
    fun w w' h ↦ by
      obtain rfl | ⟨hw, hw'⟩ := ((filtrationPair X x₀ r).ordinaryPairQuotientπ_eq_iff w w').1 h
      · rfl
      · rw [← TopPair.ordinaryPairQuotientπ_eq_basepoint_iff,
          filtrationPair_ordinaryPairQuotientπ_eq_basepoint_iff, ← hc] at hw hw'
        rw [hw, hw']
  let q (r : ℕ) : C((filtrationPair X x₀ r).ordinaryPairQuotient, ℝ≥0) :=
    (hπ r).lift (f := (filtrationPair X x₀ r).ordinaryPairQuotientπ.hom) (c r) (hfac r)
  have hq (r : ℕ) (z : (filtrationPair X x₀ r).ordinaryPairQuotient) :
      q r z = 0 ↔ z = (filtrationPair X x₀ r).ordinaryPairQuotientBasepoint := by
    obtain ⟨w, rfl⟩ := (hπ r).surjective z
    rw [filtrationPair_ordinaryPairQuotientπ_eq_basepoint_iff, ← hc]
    exact Eq.congr_left (DFunLike.congr_fun ((hπ r).lift_comp (c r) (hfac r)) w)
  refine ⟨WedgeSum.lift q 0 fun r ↦ (hq r _).2 rfl, fun z ↦ ?_⟩
  induction z using WedgeSum.ind with
  | base => simp
  | incl r z => rw [WedgeSum.lift_incl, hq, WedgeSum.incl_eq_base_iff]

end Lengths

/-! ### The splitting map -/

section Splitting

variable (u : C(FiltrationWedge X x₀, ℝ≥0)) (hu : ∀ z, u z = 0 ↔ z = filtrationWedgeBase X x₀)

include u hu in
/-- If the wedge point of `⋁ᵣ J_(r+1) X / J_r X` is the zero set of a continuous function to `ℝ≥0`,
the basepoint of `X` is closed. -/
theorem isClosed_singleton_of_filtrationWedge_eq_zero_iff : IsClosed ({x₀} : Set X) := by
  have hb : IsClosed {filtrationWedgeBase X x₀} := by
    convert isClosed_singleton.preimage u.continuous (t := {0})
    ext z
    exact (hu z).symm
  have h₀ := (TopPair.isClosed_singleton_ordinaryPairQuotientBasepoint_iff _).1
    (WedgeSum.isClosed_singleton_base_iff.1 hb 0)
  rw [TopPair.range_ofSubset_map] at h₀
  refine isClosed_of_closure_subset fun y hy ↦ by_contra fun hne ↦ ?_
  -- As `y` is in the closure of `x₀`, the map which is `y` at `0` and `x₀` elsewhere is continuous.
  classical
  let U : Set unitInterval := {0}ᶜ
  let g : unitInterval → X := U.piecewise (fun _ ↦ x₀) fun _ ↦ y
  have hg : Continuous g := isOpen_compl_singleton.continuous_piecewise_of_specializes
    continuous_const continuous_const fun _ ↦ specializes_iff_mem_closure.2 hy
  have hc : IsClosed {t | g t = x₀} := by
    convert h₀.preimage (f := fun t ↦ (⟨letter (g t), letter_mem_filtration_one _⟩ :
      filtration X x₀ 1)) ((continuous_letter hg).subtype_mk _) using 1
    ext t
    simp [letter_eq_one_iff]
  have hd : Dense {t | g t = x₀} :=
    (dense_compl_singleton 0).mono fun _ ht ↦ piecewise_eq_of_mem U _ _ ht
  have h0 : g 0 = x₀ := (hc.closure_eq ▸ hd 0 :)
  exact hne ((piecewise_eq_of_notMem U _ _ (by simp [U])).symm.trans h0)

/-- The **splitting map** `Σ(J X) → Σ(⋁ᵣ J_(r+1) X / J_r X)`, the adjoint of the total James–Hopf
map. The function `u` prescribes the lengths of the meridians; up to based homotopy the map does not
depend on it (`TauCeti.JamesReducedProduct.suspensionAdjoint_homotopicRel`). -/
def suspensionSplittingMap : C(ReducedSuspension (JamesReducedProduct X x₀) 1,
    ReducedSuspension (FiltrationWedge X x₀) (filtrationWedgeBase X x₀)) :=
  suspensionAdjoint u hu (totalJamesHopf x₀) totalJamesHopf_one

theorem suspensionSplittingMap_def :
    suspensionSplittingMap u hu = suspensionAdjoint u hu (totalJamesHopf x₀) totalJamesHopf_one :=
  (rfl)

@[simp]
theorem suspensionSplittingMap_basepoint :
    suspensionSplittingMap u hu (basepoint : ReducedSuspension (JamesReducedProduct X x₀) 1) =
      basepoint :=
  suspensionAdjoint_basepoint _ _ _ _

/-- On the stage `J_s X`, the splitting map followed by the projection to the `r`-th summand is
homotopic to the adjoint of the total James–Hopf map followed by that projection. -/
private theorem reducedSuspensionMap_proj_comp_suspensionSplittingMap_comp_subtypeVal_homotopicRel
    (r s : ℕ) :
    (((ReducedSuspension.map (filtrationWedgeProj X x₀ r) (WedgeSum.proj_base r)).comp
        (suspensionSplittingMap u hu)).comp
      (ReducedSuspension.map (x₀ := (⟨1, one_mem_filtration s⟩ : filtration X x₀ s))
        ⟨Subtype.val, continuous_subtypeVal⟩ rfl)).HomotopicRel
      (suspensionAdjoint (u.comp (filtrationWedgeIncl X x₀ r)) (fun z ↦ by simp [hu])
        ((map (filtrationWedgeProj X x₀ r) (WedgeSum.proj_base r)).toContinuousMap.comp
          ((totalJamesHopf x₀).comp ⟨Subtype.val, continuous_subtypeVal⟩)) (by simp))
      {basepoint} := by
  rw [ContinuousMap.comp_assoc, suspensionSplittingMap_def,
    suspensionAdjoint_comp_reducedSuspensionMap]
  exact reducedSuspensionMap_comp_suspensionAdjoint_homotopicRel _ _ _ _ _ _ _ _

/-- **The splitting map on the stages.** On `Σ(J_(r+1) X)`, the splitting map followed by the
projection to the summand `Σ(J_(r+1) X / J_r X)` is homotopic, relative to the basepoint, to the
suspension of the collapse `J_(r+1) X → J_(r+1) X / J_r X`. -/
theorem reducedSuspensionMap_proj_comp_suspensionSplittingMap_comp_subtypeVal_homotopicRel_π
    (r : ℕ) :
    (((ReducedSuspension.map (filtrationWedgeProj X x₀ r) (WedgeSum.proj_base r)).comp
        (suspensionSplittingMap u hu)).comp
      (ReducedSuspension.map
        (x₀ := (⟨1, one_mem_filtration (r + 1)⟩ : filtration X x₀ (r + 1)))
        ⟨Subtype.val, continuous_subtypeVal⟩ rfl)).HomotopicRel
      (ReducedSuspension.map (filtrationPair X x₀ r).ordinaryPairQuotientπ.hom
        (filtrationPair_ordinaryPairQuotientπ_eq_basepoint_iff.2 (one_mem_filtration r)))
      {basepoint} := by
  convert reducedSuspensionMap_proj_comp_suspensionSplittingMap_comp_subtypeVal_homotopicRel
    u hu r (r + 1) using 1
  exact (suspensionAdjoint_eq_reducedSuspensionMap _ _ _ _ _ map_proj_totalJamesHopf).symm

/-- On `Σ(J_r X)`, the splitting map followed by the projection to the summand
`Σ(J_(r+1) X / J_r X)` is null-homotopic relative to the basepoint. -/
theorem reducedSuspensionMap_proj_comp_suspensionSplittingMap_comp_subtypeVal_homotopicRel_const
    (r : ℕ) :
    (((ReducedSuspension.map (filtrationWedgeProj X x₀ r) (WedgeSum.proj_base r)).comp
        (suspensionSplittingMap u hu)).comp
      (ReducedSuspension.map (x₀ := (⟨1, one_mem_filtration r⟩ : filtration X x₀ r))
        ⟨Subtype.val, continuous_subtypeVal⟩ rfl)).HomotopicRel
      (.const _ basepoint) {basepoint} := by
  convert reducedSuspensionMap_proj_comp_suspensionSplittingMap_comp_subtypeVal_homotopicRel
    u hu r r using 1
  exact (suspensionAdjoint_eq_const _ _ _ fun w ↦ map_proj_totalJamesHopf_eq_one w.property).symm

/-- **Naturality of the splitting map**, up to based homotopy: for a based map `f : X → Y`, the
square formed by the splitting maps of `X` and `Y`, by `Σ(J f)`, and by the suspension of the map
induced by `f` on the wedges of the filtration quotients commutes up to homotopy relative to the
basepoint. -/
theorem reducedSuspensionMap_comp_suspensionSplittingMap_homotopicRel {Y : Type u}
    [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (u' : C(FiltrationWedge Y y₀, ℝ≥0))
    (hu' : ∀ z, u' z = 0 ↔ z = filtrationWedgeBase Y y₀) :
    ((ReducedSuspension.map (filtrationWedgeMap f hf) (filtrationWedgeMap_base f hf)).comp
        (suspensionSplittingMap u hu)).HomotopicRel
      ((suspensionSplittingMap u' hu').comp
        (ReducedSuspension.map (map f hf).toContinuousMap (map_one (map f hf)))) {basepoint} := by
  have hH : (totalJamesHopf y₀).comp (map f hf).toContinuousMap =
      (map (filtrationWedgeMap f hf) (filtrationWedgeMap_base f hf)).toContinuousMap.comp
        (totalJamesHopf x₀) := ContinuousMap.ext (totalJamesHopf_map f hf)
  rw [suspensionSplittingMap_def, suspensionSplittingMap_def,
    suspensionAdjoint_comp_reducedSuspensionMap]
  simpa only [hH] using reducedSuspensionMap_comp_suspensionAdjoint_homotopicRel u hu
    (totalJamesHopf x₀) totalJamesHopf_one (filtrationWedgeMap f hf) (filtrationWedgeMap_base f hf)
    u' hu'

end Splitting

end JamesReducedProduct

end TauCeti
