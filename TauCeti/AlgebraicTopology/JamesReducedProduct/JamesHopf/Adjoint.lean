/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.JamesReducedProduct.JamesHopf.Total
public import TauCeti.AlgebraicTopology.JamesReducedProduct.JamesMap
import Mathlib.RingTheory.PowerSeries.PiTopology
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Homotopy

/-!
# The adjoint of the total James–Hopf map

Let `(X, x₀)` be a pointed space whose basepoint is the zero set of a continuous function
`X → ℝ≥0`, for instance a CW complex. A based map `φ : A → J X` into the James reduced product gives
a based map `A → Ω(ΣX)` through the James map, hence by adjunction a based map `ΣA → ΣX`,
`[a, s] ↦ j(φ a)(s)` (`TauCeti.JamesReducedProduct.suspensionAdjoint`). The lengths of the meridians
used by the James map do not matter up to based homotopy.

Applied to the total James–Hopf map `H : J X → J(⋁ᵣ J_(r+1) X / J_r X)`, this construction gives the
map

`Σ(J X) → Σ(⋁ᵣ J_(r+1) X / J_r X)`

(`TauCeti.JamesReducedProduct.suspensionSplittingMap`) that compares the suspension of `J X` with
the suspension of the wedge of the smash powers `J_(r+1) X / J_r X ≅ X^{∧ (r + 1)}`. Its two main
properties say that it is triangular for the word-length filtration, with the identity on the
diagonal. For every `r`, its composite with the projection to the summand `Σ(J_(r+1) X / J_r X)`

* restricts on `Σ(J_(r+1) X)`, up to based homotopy, to the suspension of the collapse
  `J_(r+1) X → J_(r+1) X / J_r X`
  (`TauCeti.JamesReducedProduct.map_proj_comp_suspensionSplittingMap_homotopicRel`);
* is null-homotopic on `Σ(J_r X)`
  (`TauCeti.JamesReducedProduct.map_proj_comp_suspensionSplittingMap_homotopicRel_const`).

In particular the suspended collapse `Σ(J_(r+1) X) → Σ(J_(r+1) X / J_r X)` extends over `Σ(J X)` up
to homotopy, although the collapse itself in general does not extend over `J X`.

## Main definitions

* `TauCeti.JamesReducedProduct.suspensionAdjoint`: the map `ΣA → ΣX` adjoint to `A → J X`.
* `TauCeti.JamesReducedProduct.suspensionSplittingMap`: the map
  `Σ(J X) → Σ(⋁ᵣ J_(r+1) X / J_r X)`.

## Main results

* `TauCeti.JamesReducedProduct.map_comp_suspensionAdjoint_homotopicRel`: naturality of the adjoint
  in `X`, up to based homotopy and for arbitrary lengths of the meridians.
* `TauCeti.JamesReducedProduct.exists_filtrationWedge_eq_zero_iff`: if the basepoint of `X` is the
  zero set of a continuous function `X → ℝ≥0`, then so is the wedge point of
  `⋁ᵣ J_(r+1) X / J_r X`, so that `suspensionSplittingMap` exists.
* `TauCeti.JamesReducedProduct.map_proj_comp_suspensionSplittingMap_homotopicRel` and
  `TauCeti.JamesReducedProduct.map_proj_comp_suspensionSplittingMap_homotopicRel_const`.
* `TauCeti.JamesReducedProduct.map_comp_suspensionSplittingMap_homotopicRel`: naturality of
  the splitting map, up to based homotopy.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.I.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VII.2.
-/

public section

noncomputable section

universe u v w

open Set Topology
open scoped unitInterval NNReal

namespace TauCeti

namespace JamesReducedProduct

open ReducedSuspension (basepoint)

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-! ### Adjoints of maps into the James reduced product -/

section Adjoint

variable {A : Type v} [TopologicalSpace A] {a₀ : A} {B : Type w} [TopologicalSpace B] {b₀ : B}
  (u : C(X, ℝ≥0)) (hu : ∀ x, u x = 0 ↔ x = x₀)

/-- The map `ΣA → ΣX` **adjoint** to a based map `φ : A → J X`: the point `[a, s]` goes to the
value at `s` of the image of `φ a` under the James map `J X → Ωᴹ(ΣX)`, normalized to the unit
interval. The function `u` prescribes the lengths of the meridians in the James map. -/
def suspensionAdjoint (φ : C(A, JamesReducedProduct X x₀)) (hφ : φ a₀ = 1) :
    C(ReducedSuspension A a₀, ReducedSuspension X x₀) :=
  ReducedSuspension.ofLoop ⟨fun a ↦ (jamesMap u hu (φ a)).toPath, by fun_prop⟩ (by simp [hφ])

@[simp]
theorem suspensionAdjoint_mk (φ : C(A, JamesReducedProduct X x₀)) (hφ : φ a₀ = 1) (p : A × I) :
    suspensionAdjoint u hu φ hφ (.mk p) = (jamesMap u hu (φ p.1)).toPath p.2 :=
  ReducedSuspension.ofLoop_mk _ _ p

@[simp]
theorem suspensionAdjoint_basepoint (φ : C(A, JamesReducedProduct X x₀)) (hφ : φ a₀ = 1) :
    suspensionAdjoint u hu φ hφ basepoint = basepoint :=
  ReducedSuspension.ofLoop_basepoint _ _

/-- The adjoint is natural in the source. -/
theorem suspensionAdjoint_comp_map (φ : C(A, JamesReducedProduct X x₀)) (hφ : φ a₀ = 1)
    (f : C(B, A)) (hf : f b₀ = a₀) :
    (suspensionAdjoint u hu φ hφ).comp (ReducedSuspension.map f hf) =
      suspensionAdjoint u hu (φ.comp f) (by rw [ContinuousMap.comp_apply, hf, hφ]) :=
  ReducedSuspension.continuousMap_ext fun p ↦ by simp

/-- The adjoint of a family of one-letter words is the suspension of the family of letters. -/
theorem suspensionAdjoint_eq_map (φ : C(A, JamesReducedProduct X x₀)) (g : C(A, X))
    (hg : g a₀ = x₀) (h : ∀ a, φ a = letter (g a)) :
    suspensionAdjoint u hu φ (by rw [h, hg, letter_basepoint]) = ReducedSuspension.map g hg :=
  ReducedSuspension.continuousMap_ext fun p ↦ by
    rw [suspensionAdjoint_mk, h, toPath_jamesMap_letter, ReducedSuspension.meridian_apply,
      ReducedSuspension.map_mk]

/-- The adjoint of the constant map at the empty word is constant. -/
theorem suspensionAdjoint_eq_const (φ : C(A, JamesReducedProduct X x₀)) (h : ∀ a, φ a = 1) :
    suspensionAdjoint u hu φ (h a₀) = .const _ basepoint :=
  ReducedSuspension.continuousMap_ext fun p ↦ by simp [h]

variable {Y : Type u} [TopologicalSpace Y] {y₀ : Y}

/-- **Naturality of the adjoint in the target**, up to based homotopy: for a based map `g : X → Y`,
the composite of the adjoint of `φ : A → J X` with `Σg` is homotopic to the adjoint of `J g ∘ φ`,
whatever the lengths `u` and `u'` of the meridians. -/
theorem map_comp_suspensionAdjoint_homotopicRel (φ : C(A, JamesReducedProduct X x₀)) (hφ : φ a₀ = 1)
    (g : C(X, Y)) (hg : g x₀ = y₀) (u' : C(Y, ℝ≥0)) (hu' : ∀ y, u' y = 0 ↔ y = y₀) :
    ((ReducedSuspension.map g hg).comp (suspensionAdjoint u hu φ hφ)).HomotopicRel
      (suspensionAdjoint u' hu' ((map g hg).toContinuousMap.comp φ) (by simp [hφ]))
      {(basepoint : ReducedSuspension A a₀)} := by
  have h := (jamesMap_comp_map_homotopicWith u hu g hg u' hu').homotopicRel_one.symm.precomp φ
  replace h := h.mono (T := {a₀}) (singleton_subset_iff.2 hφ)
  have h' := (h.comp_continuousMap ⟨_, MooreLoopSpace.continuous_toPath⟩).reducedSuspension_ofLoop
    (by simp [hφ]) (by simp [hφ])
  convert h' using 1
  · exact ReducedSuspension.continuousMap_ext fun p ↦ by simp [MooreLoopSpace.toPath_apply]
  · exact ReducedSuspension.continuousMap_ext fun p ↦ by simp

/-- **The adjoint does not depend on the lengths of the meridians**, up to based homotopy. -/
theorem suspensionAdjoint_homotopicRel (φ : C(A, JamesReducedProduct X x₀)) (hφ : φ a₀ = 1)
    (u' : C(X, ℝ≥0)) (hu' : ∀ x, u' x = 0 ↔ x = x₀) :
    (suspensionAdjoint u hu φ hφ).HomotopicRel (suspensionAdjoint u' hu' φ hφ)
      {(basepoint : ReducedSuspension A a₀)} := by
  have h := map_comp_suspensionAdjoint_homotopicRel u hu φ hφ (.id X) (ContinuousMap.id_apply x₀)
    u' hu'
  have hφ' : (map (.id X) (ContinuousMap.id_apply x₀)).toContinuousMap.comp φ = φ :=
    ContinuousMap.ext fun a ↦ by simp
  have hid : ReducedSuspension.map (.id X) (ContinuousMap.id_apply x₀) =
      .id (ReducedSuspension X x₀) := ReducedSuspension.map_id
  simpa only [hφ', hid, ContinuousMap.id_comp] using h

end Adjoint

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
private theorem map_proj_comp_suspensionSplittingMap_comp_map_homotopicRel (r s : ℕ) :
    (((ReducedSuspension.map (filtrationWedgeProj X x₀ r) (WedgeSum.proj_base r)).comp
        (suspensionSplittingMap u hu)).comp
      (ReducedSuspension.map (x₀ := (⟨1, one_mem_filtration s⟩ : filtration X x₀ s))
        ⟨Subtype.val, continuous_subtypeVal⟩ rfl)).HomotopicRel
      (suspensionAdjoint (u.comp (filtrationWedgeIncl X x₀ r)) (fun z ↦ by simp [hu])
        ((map (filtrationWedgeProj X x₀ r) (WedgeSum.proj_base r)).toContinuousMap.comp
          ((totalJamesHopf x₀).comp ⟨Subtype.val, continuous_subtypeVal⟩)) (by simp))
      {basepoint} := by
  rw [ContinuousMap.comp_assoc, suspensionSplittingMap_def, suspensionAdjoint_comp_map]
  exact map_comp_suspensionAdjoint_homotopicRel _ _ _ _ _ _ _ _

/-- **The splitting map on the stages.** On `Σ(J_(r+1) X)`, the splitting map followed by the
projection to the summand `Σ(J_(r+1) X / J_r X)` is homotopic, relative to the basepoint, to the
suspension of the collapse `J_(r+1) X → J_(r+1) X / J_r X`. -/
theorem map_proj_comp_suspensionSplittingMap_homotopicRel (r : ℕ) :
    (((ReducedSuspension.map (filtrationWedgeProj X x₀ r) (WedgeSum.proj_base r)).comp
        (suspensionSplittingMap u hu)).comp
      (ReducedSuspension.map
        (x₀ := (⟨1, one_mem_filtration (r + 1)⟩ : filtration X x₀ (r + 1)))
        ⟨Subtype.val, continuous_subtypeVal⟩ rfl)).HomotopicRel
      (ReducedSuspension.map (filtrationPair X x₀ r).ordinaryPairQuotientπ.hom
        (filtrationPair_ordinaryPairQuotientπ_eq_basepoint_iff.2 (one_mem_filtration r)))
      {basepoint} := by
  convert map_proj_comp_suspensionSplittingMap_comp_map_homotopicRel u hu r (r + 1) using 1
  exact (suspensionAdjoint_eq_map _ _ _ _ _ map_proj_totalJamesHopf).symm

/-- On `Σ(J_r X)`, the splitting map followed by the projection to the summand
`Σ(J_(r+1) X / J_r X)` is null-homotopic relative to the basepoint. -/
theorem map_proj_comp_suspensionSplittingMap_homotopicRel_const (r : ℕ) :
    (((ReducedSuspension.map (filtrationWedgeProj X x₀ r) (WedgeSum.proj_base r)).comp
        (suspensionSplittingMap u hu)).comp
      (ReducedSuspension.map (x₀ := (⟨1, one_mem_filtration r⟩ : filtration X x₀ r))
        ⟨Subtype.val, continuous_subtypeVal⟩ rfl)).HomotopicRel
      (.const _ basepoint) {basepoint} := by
  convert map_proj_comp_suspensionSplittingMap_comp_map_homotopicRel u hu r r using 1
  exact (suspensionAdjoint_eq_const _ _ _ fun w ↦ map_proj_totalJamesHopf_eq_one w.property).symm

/-- **Naturality of the splitting map**, up to based homotopy: for a based map `f : X → Y`, the
square formed by the splitting maps of `X` and `Y`, by `Σ(J f)`, and by the suspension of the map
induced by `f` on the wedges of the filtration quotients commutes up to homotopy relative to the
basepoint. -/
theorem map_comp_suspensionSplittingMap_homotopicRel {Y : Type u} [TopologicalSpace Y] {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) (u' : C(FiltrationWedge Y y₀, ℝ≥0))
    (hu' : ∀ z, u' z = 0 ↔ z = filtrationWedgeBase Y y₀) :
    ((ReducedSuspension.map (filtrationWedgeMap f hf) (filtrationWedgeMap_base f hf)).comp
        (suspensionSplittingMap u hu)).HomotopicRel
      ((suspensionSplittingMap u' hu').comp
        (ReducedSuspension.map (map f hf).toContinuousMap (map_one (map f hf)))) {basepoint} := by
  have hH : (totalJamesHopf y₀).comp (map f hf).toContinuousMap =
      (map (filtrationWedgeMap f hf) (filtrationWedgeMap_base f hf)).toContinuousMap.comp
        (totalJamesHopf x₀) := ContinuousMap.ext (totalJamesHopf_map f hf)
  rw [suspensionSplittingMap_def, suspensionSplittingMap_def, suspensionAdjoint_comp_map]
  simpa only [hH] using map_comp_suspensionAdjoint_homotopicRel u hu (totalJamesHopf x₀)
    totalJamesHopf_one (filtrationWedgeMap f hf) (filtrationWedgeMap_base f hf) u' hu'

end Splitting

end JamesReducedProduct

end TauCeti
