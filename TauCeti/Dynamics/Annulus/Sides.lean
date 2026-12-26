/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Dynamics.Annulus.RotationalInvariantCurve
public import TauCeti.Topology.JordanCurve.Sides
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Jordan.Annulus
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Sides
import TauCeti.Analysis.Convex.Contractible
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.Topology.Order.OrderEmbedding

/-!
# The two sides of a rotational invariant curve

Let `C` be a rotational invariant curve (`TauCeti.IsRotationalInvariantCurve`) of a self-map of an
annulus `AddCircle ℓ × Y`, where `ℓ ≠ 0` and `Y` is an interval of `ℝ`, and suppose that `C` does
not meet the boundary of the annulus. Then the complement of `C` has exactly two connected
components: the *lower side* `TauCeti.lowerSide C`, which contains every point lying below the whole
curve, and the *upper side* `TauCeti.upperSide C`, which contains every point lying above it. Both
have frontier `C`. A homeomorphism of the annulus that maps `C` onto itself and preserves the lower
end maps each side onto itself. This is what turns an invariant curve of a twist map into a pair of
invariant regions, the input of Birkhoff's theorem.

The interval enters as a linear order `Y` with its order topology and an order embedding
`j : Y ↪o ℝ` with order-connected range, which covers `ℝ` itself (`RelEmbedding.refl`) and every
order-connected subtype of `ℝ` (`OrderEmbedding.subtype`), closed or open. That `C` does not meet
the boundary is the hypothesis that no point of `C` has minimal or maximal height; it is void when
`Y` has no least and no greatest element.

## Main definitions

* `TauCeti.lowerSide C`, `TauCeti.upperSide C`: the points of a product `X × Y` that are joined,
  in the complement of `C`, to a point lying below, respectively above, the whole of `C`.

## Main results

* `TauCeti.IsRotationalInvariantCurve.isSidePair_lowerSide_upperSide`: the lower and the upper side
  are a pair of sides of `C`, so they are open, disjoint, cover `Cᶜ` and have frontier `C`.
* `TauCeti.IsRotationalInvariantCurve.isConnected_lowerSide`,
  `TauCeti.IsRotationalInvariantCurve.isConnected_upperSide`,
  `TauCeti.IsRotationalInvariantCurve.natCard_connectedComponents_compl_eq_two`: both sides are
  connected, and the complement of `C` has exactly two connected components.
* `TauCeti.IsRotationalInvariantCurve.nonempty_homeomorph_lowerSide_addCircle_prod_Ico`: if the
  annulus has a lower boundary circle, the lower side is homeomorphic to the half-open annulus
  `S¹ × [0, 1)`.
* `TauCeti.IsRotationalInvariantCurve.image_lowerSide_eq`,
  `TauCeti.IsRotationalInvariantCurve.image_upperSide_eq`: a homeomorphism that preserves `C` and
  the lower end preserves both sides.
* `TauCeti.isRotationalInvariantCurve_horizontal`, `TauCeti.lowerSide_horizontal`,
  `TauCeti.upperSide_horizontal`: a horizontal circle `{y = c}` that a map sends onto itself is a
  rotational invariant curve, with lower side `{y < c}` and upper side `{c < y}`.

## Implementation notes

The annulus is embedded in the plane by `(x, y) ↦ exp (j y) · exp (2πix/ℓ)`. If `0` were outside
the image of `C`, that is, in the unbounded component of its complement, then `z` would have a
continuous logarithm on the image of `C`; its imaginary part lifts the first coordinate of the curve
to `ℝ`, and the curve would be null-homotopic. So `0` is inside. The lower side is the preimage of
the inside with `0` removed, the upper side the preimage of the outside.
-/

public section

open Set Topology Filter

namespace TauCeti

section Defs

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Preorder Y] {C : Set (X × Y)}
  {z w : X × Y}

/-- The **lower side** of a set `C ⊆ X × Y`: the points `z` whose connected component in the
complement of `C` contains a point lying below the whole of `C`. -/
def lowerSide (C : Set (X × Y)) : Set (X × Y) :=
  {z | ∃ w ∈ connectedComponentIn Cᶜ z, ∀ c ∈ C, w.2 < c.2}

/-- The **upper side** of a set `C ⊆ X × Y`: the points `z` whose connected component in the
complement of `C` contains a point lying above the whole of `C`. -/
def upperSide (C : Set (X × Y)) : Set (X × Y) :=
  {z | ∃ w ∈ connectedComponentIn Cᶜ z, ∀ c ∈ C, c.2 < w.2}

theorem mem_lowerSide_iff :
    z ∈ lowerSide C ↔ ∃ w ∈ connectedComponentIn Cᶜ z, ∀ c ∈ C, w.2 < c.2 :=
  Iff.rfl

theorem mem_upperSide_iff :
    z ∈ upperSide C ↔ ∃ w ∈ connectedComponentIn Cᶜ z, ∀ c ∈ C, c.2 < w.2 :=
  Iff.rfl

/-- The lower side of `C` lies in the complement of `C`. -/
theorem lowerSide_subset_compl : lowerSide C ⊆ Cᶜ := fun _ ⟨_, hw, _⟩ ↦
  connectedComponentIn_nonempty_iff.1 ⟨_, hw⟩

/-- The upper side of `C` lies in the complement of `C`. -/
theorem upperSide_subset_compl : upperSide C ⊆ Cᶜ := fun _ ⟨_, hw, _⟩ ↦
  connectedComponentIn_nonempty_iff.1 ⟨_, hw⟩

/-- A point lying below the whole of `C` is in the lower side of `C`. -/
theorem mem_lowerSide_of_forall_lt (h : ∀ c ∈ C, z.2 < c.2) : z ∈ lowerSide C :=
  ⟨z, mem_connectedComponentIn fun hz ↦ lt_irrefl _ (h z hz), h⟩

/-- A point lying above the whole of `C` is in the upper side of `C`. -/
theorem mem_upperSide_of_forall_lt (h : ∀ c ∈ C, c.2 < z.2) : z ∈ upperSide C :=
  ⟨z, mem_connectedComponentIn fun hz ↦ lt_irrefl _ (h z hz), h⟩

end Defs

section PolarMap

variable {ℓ : ℝ} {Y : Type*} [LinearOrder Y] {j : Y ↪o ℝ}

/-- The map `(x, y) ↦ exp (j y) · exp (2πix/ℓ)` of an annulus to the plane. -/
private noncomputable def polarMap (ℓ : ℝ) (j : Y ↪o ℝ) (p : AddCircle ℓ × Y) : ℂ :=
  Real.exp (j p.2) * (AddCircle.toCircle p.1 : ℂ)

private theorem norm_polarMap (p : AddCircle ℓ × Y) : ‖polarMap ℓ j p‖ = Real.exp (j p.2) := by
  simp [polarMap]

private theorem polarMap_ne_zero (p : AddCircle ℓ × Y) : polarMap ℓ j p ≠ 0 := by
  rw [← norm_pos_iff, norm_polarMap]
  exact Real.exp_pos _

/-- The retraction of the punctured plane to the closed annulus `a ≤ y ≤ b`: the angle, and the
logarithm of the modulus clamped to `[j a, j b]`. -/
private theorem exists_retraction [TopologicalSpace Y] [OrderTopology Y] (hℓ : ℓ ≠ 0)
    (hj : (range j).OrdConnected) {a b : Y} (hab : a ≤ b) :
    ∃ r : ℂ → AddCircle ℓ × Y, ContinuousOn r {0}ᶜ ∧
      (∀ z ≠ 0, j (r z).2 = max (j a) (min (Real.log ‖z‖) (j b))) ∧
      (∀ z ≠ 0, Real.log ‖z‖ = j (r z).2 → polarMap ℓ j (r z) = z) ∧
      ∀ p, j (r (polarMap ℓ j p)).2 = j p.2 → r (polarMap ℓ j p) = p := by
  have hemb : IsEmbedding j := j.isEmbedding_of_ordConnected hj
  let c : ℝ → range j := fun t ↦ ⟨max (j a) (min t (j b)),
    hj.out (mem_range_self a) (mem_range_self b)
      ⟨le_max_left _ _, max_le (j.monotone hab) (min_le_right _ _)⟩⟩
  have hc : Continuous c := by fun_prop
  have hangle : ∀ z : ℂ, z ≠ 0 → z / (‖z‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun z hz ↦ by
    simp [Submonoid.unitSphere, hz]
  classical
  let u : ℂ → Circle := fun z ↦ if hz : z ≠ 0 then ⟨z / (‖z‖ : ℂ), hangle z hz⟩ else 1
  have hu : ∀ z ≠ 0, (u z : ℂ) = z / (‖z‖ : ℂ) := fun z hz ↦ by simp [u, hz]
  have huc : ContinuousOn u {0}ᶜ := by
    have hval : IsInducing ((↑) : Circle → ℂ) := IsInducing.subtypeVal
    refine hval.continuousOn_iff.2 (ContinuousOn.congr (f := fun z : ℂ ↦ z / (‖z‖ : ℂ)) ?_ hu)
    exact continuousOn_id.div (by fun_prop) fun z hz ↦ by simpa using hz
  refine ⟨fun z ↦ ((AddCircle.homeomorphCircle hℓ).symm (u z),
    hemb.toHomeomorph.symm (c (Real.log ‖z‖))), ?_, ?_, ?_, ?_⟩
  · refine ((Homeomorph.continuous _).comp_continuousOn huc).prodMk
      ((hemb.toHomeomorph.symm.continuous.comp hc).comp_continuousOn ?_)
    exact continuous_norm.continuousOn.log fun z hz ↦ by simpa using hz
  · exact fun z _ ↦ congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply (c (Real.log ‖z‖)))
  · intro z hz h
    simp only [polarMap] at h ⊢
    rw [← h, Real.exp_log (norm_pos_iff.2 hz), ← AddCircle.homeomorphCircle_apply hℓ,
      Homeomorph.apply_symm_apply, hu z hz]
    exact mul_div_cancel₀ _ (by simpa using hz)
  · intro p h
    refine Prod.ext ?_ (j.injective h)
    simp only
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply hℓ]
    ext1
    rw [hu _ (polarMap_ne_zero p), norm_polarMap, polarMap]
    exact mul_div_cancel_left₀ _ (by simp)

private theorem isEmbedding_polarMap [TopologicalSpace Y] [OrderTopology Y] (hℓ : ℓ ≠ 0)
    (hj : (range j).OrdConnected) : IsEmbedding (polarMap ℓ j) := by
  have hemb : IsEmbedding j := j.isEmbedding_of_ordConnected hj
  have h1 : IsEmbedding (Prod.map (AddCircle.homeomorphCircle hℓ)
      (Real.expOrderIso.toHomeomorph ∘ j)) :=
    (Homeomorph.isEmbedding _).prodMap ((Homeomorph.isEmbedding _).comp hemb)
  have h2 := (IsEmbedding.subtypeVal.comp (homeomorphUnitSphereProd ℂ).symm.isEmbedding).comp
    (((Circle.homeomorphSphere.prodCongr (Homeomorph.refl _)).isEmbedding).comp h1)
  convert h2 using 1
  ext1 p
  simp [polarMap, AddCircle.homeomorphCircle_apply]

/-- The range of the polar map is a neighbourhood of the image of every interior point. -/
private theorem range_polarMap_mem_nhds [TopologicalSpace Y] [OrderTopology Y] (hℓ : ℓ ≠ 0)
    (hj : (range j).OrdConnected) {p : AddCircle ℓ × Y} {a b : Y} (ha : a < p.2) (hb : p.2 < b) :
    range (polarMap ℓ j) ∈ 𝓝 (polarMap ℓ j p) := by
  obtain ⟨r, -, hr2, hr, -⟩ := exists_retraction (ℓ := ℓ) hℓ hj (ha.trans hb).le
  have hopen : IsOpen {z : ℂ | Real.exp (j a) < ‖z‖ ∧ ‖z‖ < Real.exp (j b)} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  refine mem_of_superset (hopen.mem_nhds ?_) ?_
  · simpa [norm_polarMap] using And.intro ha hb
  · rintro z ⟨h1, h2⟩
    have hz : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans h1)
    refine ⟨r z, hr z hz ?_⟩
    rw [hr2 z hz, min_eq_left ((Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz)).2 h2).le,
      max_eq_right ((Real.lt_log_iff_exp_lt (norm_pos_iff.2 hz)).2 h1).le]

/-- The preimage under the polar map of a connected set `P` of the punctured plane is preconnected,
if it is the union of the part between the heights `a` and `b` and of a horizontal band `M` that
contains whichever of the heights `a`, `b` the set `P` crosses. -/
private theorem isPreconnected_preimage_polarMap [TopologicalSpace Y] [OrderTopology Y]
    (hℓ : ℓ ≠ 0) (hj : (range j).OrdConnected) {a b m : Y} (hab : a ≤ b) {P : Set ℂ} {M : Set Y}
    (hP : IsPreconnected P) (h0 : 0 ∉ P) (hM : M.OrdConnected)
    (hMP : ∀ p : AddCircle ℓ × Y, p.2 ∈ M → polarMap ℓ j p ∈ P)
    (ha : ∀ z ∈ P, Real.log ‖z‖ ≤ j a → a ∈ M) (hb : ∀ z ∈ P, j b ≤ Real.log ‖z‖ → b ∈ M)
    (hcov : ∀ p : AddCircle ℓ × Y, polarMap ℓ j p ∈ P → p.2 ∈ M ∨ p.2 ∈ Icc a b)
    (hmM : m ∈ M) (hm : m ∈ Icc a b) : IsPreconnected (polarMap ℓ j ⁻¹' P) := by
  obtain ⟨r, hrc, hr2, hr, hr'⟩ := exists_retraction (ℓ := ℓ) hℓ hj hab
  have hP0 : ∀ z ∈ P, z ≠ 0 := fun z hz h ↦ h0 (h ▸ hz)
  have hfix : ∀ p : AddCircle ℓ × Y, p.2 ∈ Icc a b → r (polarMap ℓ j p) = p := fun p hp ↦ by
    refine hr' p ?_
    rw [hr2 _ (polarMap_ne_zero p), norm_polarMap, Real.log_exp,
      min_eq_left (j.monotone hp.2), max_eq_right (j.monotone hp.1)]
  have heq : polarMap ℓ j ⁻¹' P = r '' P ∪ univ ×ˢ M := by
    ext p
    constructor
    · intro hp
      rcases hcov p hp with h | h
      · exact Or.inr ⟨mem_univ _, h⟩
      · exact Or.inl ⟨_, hp, hfix p h⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨-, hp⟩)
      · have h2 := hr2 z (hP0 z hz)
        rcases le_total (Real.log ‖z‖) (j a) with h | h
        · rw [min_eq_left (h.trans (j.monotone hab)), max_eq_left h] at h2
          exact hMP _ (j.injective h2 ▸ ha z hz h)
        rcases le_total (j b) (Real.log ‖z‖) with h' | h'
        · rw [min_eq_right h', max_eq_right (j.monotone hab)] at h2
          exact hMP _ (j.injective h2 ▸ hb z hz h')
        · rw [min_eq_left h', max_eq_right h] at h2
          rw [mem_preimage, hr z (hP0 z hz) h2.symm]
          exact hz
      · exact hMP p hp
  rw [heq]
  refine IsPreconnected.union (0, m) ?_ ⟨mem_univ _, hmM⟩ (hP.image r (hrc.mono hP0))
    (isPreconnected_univ.prod (j.isPreconnected_of_ordConnected hj hM))
  exact ⟨_, hMP (0, m) hmM, hfix (0, m) hm⟩

/-- The imaginary part of a logarithm of `exp t · u` is an angle of `u`. -/
private theorem eq_circleExp_im_of_exp_eq {w : ℂ} {p : AddCircle ℓ × Y}
    (h : Complex.exp w = polarMap ℓ j p) : AddCircle.toCircle p.1 = Circle.exp w.im := by
  have hre : Real.exp w.re = Real.exp (j p.2) := by
    rw [← Complex.norm_exp, h, norm_polarMap]
  have h1 : (Real.exp w.re : ℂ) * (Circle.exp w.im : ℂ) =
      (Real.exp w.re : ℂ) * (AddCircle.toCircle p.1 : ℂ) := by
    rw [Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im, h, polarMap,
      ← hre, Complex.ofReal_exp]
  exact Circle.ext (mul_left_cancel₀ (by simp) h1).symm

end PolarMap

variable {ℓ : ℝ} {Y : Type*} [LinearOrder Y] [TopologicalSpace Y] [OrderTopology Y] {j : Y ↪o ℝ}
  {f : AddCircle ℓ × Y → AddCircle ℓ × Y} {C : Set (AddCircle ℓ × Y)}

namespace IsRotationalInvariantCurve

/-- The centre of the plane is inside the image of a rotational invariant curve: otherwise a
continuous logarithm lifts the first coordinate of the curve to `ℝ`, and the curve is
null-homotopic. -/
private theorem zero_mem_filledHull (hC : IsRotationalInvariantCurve f C) (hℓ : ℓ ≠ 0)
    (hj : (range j).OrdConnected) : (0 : ℂ) ∈ filledHull (polarMap ℓ j '' C) := by
  have hemb := isEmbedding_polarMap (ℓ := ℓ) hℓ hj
  have hK := hC.isCompact.image hemb.continuous
  by_contra h0
  obtain ⟨h, hh, hexp⟩ := hasContinuousLogOn_iff.1
    ((hasContinuousLogOn_sub_iff_notMem_filledHull hK.isClosed hK.isBounded).2 h0)
  obtain ⟨e, he⟩ := hC.exists_not_nullhomotopic
  have hmem : ∀ u, polarMap ℓ j (jordanParam e u) ∈ polarMap ℓ j '' C := fun u ↦
    mem_image_of_mem _ ((range_jordanParam e).subset (mem_range_self u))
  -- the lift of the curve to the strip `ℝ × Y`
  let θ : C(Circle, ℝ × Y) :=
    ⟨fun u ↦ (ℓ / (2 * Real.pi) * (h (polarMap ℓ j (jordanParam e u))).im, (jordanParam e u).2),
      (continuous_const.mul (Complex.continuous_im.comp (hh.comp_continuous
        (hemb.continuous.comp (continuous_jordanParam e)) hmem))).prodMk
        (continuous_snd.comp (continuous_jordanParam e))⟩
  have hq : Continuous fun p : ℝ × Y ↦ ((p.1 : AddCircle ℓ), p.2) :=
    ((AddCircle.continuous_mk' ℓ).comp continuous_fst).prodMk continuous_snd
  let q : C(ℝ × Y, AddCircle ℓ × Y) := ⟨fun p ↦ ((p.1 : AddCircle ℓ), p.2), hq⟩
  have : Nonempty Y := ⟨(hC.nonempty.some).2⟩
  have hY : ContractibleSpace Y := j.contractibleSpace_of_ordConnected hj
  have hθ : θ.Nullhomotopic := by
    simpa using (id_nullhomotopic (ℝ × Y)).comp_left θ
  refine he ?_
  convert hθ.comp_right q using 1
  ext1 u
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, θ, q]
  refine Prod.ext (AddCircle.injective_toCircle hℓ ?_) rfl
  have h2 : 2 * Real.pi / ℓ * (ℓ / (2 * Real.pi) * (h (polarMap ℓ j (jordanParam e u))).im) =
      (h (polarMap ℓ j (jordanParam e u))).im := by
    field_simp
  rw [AddCircle.toCircle_apply_mk]
  exact (eq_circleExp_im_of_exp_eq ((hexp _ (hmem u)).trans (sub_zero _))).trans
    (congrArg Circle.exp h2.symm)

/-- The image of a rotational invariant curve in the plane is a Jordan curve. -/
private theorem isJordanCurve_image_polarMap (hC : IsRotationalInvariantCurve f C) (hℓ : ℓ ≠ 0)
    (hj : (range j).OrdConnected) : IsJordanCurve (polarMap ℓ j '' C) :=
  hC.isJordanCurve.image (isEmbedding_polarMap hℓ hj).continuous.continuousOn
    (isEmbedding_polarMap hℓ hj).injective.injOn

/-- A disc about `0` that does not meet the curve is inside it. -/
private theorem mem_inside (hC : IsRotationalInvariantCurve f C) (hℓ : ℓ ≠ 0)
    (hj : (range j).OrdConnected) {t : Y} (ht : ∀ c ∈ C, t < c.2) {z : ℂ}
    (hz : ‖z‖ ≤ Real.exp (j t)) :
    z ∈ filledHull (polarMap ℓ j '' C) \ polarMap ℓ j '' C := by
  have h0K : (0 : ℂ) ∉ polarMap ℓ j '' C := by
    rintro ⟨c, -, hc⟩
    exact polarMap_ne_zero c hc
  refine (hC.isJordanCurve_image_polarMap hℓ hj).isSidePair_filledHull.subset_left
    (convex_closedBall (0 : ℂ) (Real.exp (j t))).isPreconnected ?_
    ⟨0, by simp [(Real.exp_pos _).le], hC.zero_mem_filledHull hℓ hj, h0K⟩ (by simpa using hz)
  rw [Set.disjoint_right]
  rintro _ ⟨c, hc, rfl⟩ h
  simp only [mem_closedBall_zero_iff, norm_polarMap, Real.exp_le_exp, j.le_iff_le] at h
  exact (ht c hc).not_ge h

omit [OrderTopology Y] in
/-- The complement of a disc about `0` that contains the curve is outside it. -/
private theorem mem_outside (hC : IsRotationalInvariantCurve f C) {q : Y}
    (hq : ∀ c ∈ C, c.2 ≤ q) {z : ℂ} (hz : Real.exp (j q) < ‖z‖) :
    z ∈ (filledHull (polarMap ℓ j '' C))ᶜ := by
  intro hzK
  have hsub : polarMap ℓ j '' C ⊆ Metric.closedBall 0 (Real.exp (j q)) := by
    rintro _ ⟨c, hc, rfl⟩
    simpa [norm_polarMap] using hq c hc
  have := closedConvexHull_min hsub (convex_closedBall _ _) Metric.isClosed_closedBall
    (filledHull_subset_closedConvexHull (hC.nonempty.image _) hzK)
  exact hz.not_ge (by simpa using this)

/-- The preimage of the inside is preconnected. -/
private theorem isPreconnected_preimage_inside (hC : IsRotationalInvariantCurve f C) (hℓ : ℓ ≠ 0)
    (hj : (range j).OrdConnected) {a b q : Y} (haC : ∀ c ∈ C, a < c.2) (hq : ∀ c ∈ C, c.2 ≤ q)
    (hb : q < b) :
    IsPreconnected (polarMap ℓ j ⁻¹' (filledHull (polarMap ℓ j '' C) \ polarMap ℓ j '' C)) := by
  have hK := hC.isJordanCurve_image_polarMap (j := j) hℓ hj
  obtain ⟨c, hc⟩ := hC.nonempty
  have hab : a < b := ((haC c hc).trans_le (hq c hc)).trans hb
  set S := filledHull (polarMap ℓ j '' C) \ polarMap ℓ j '' C
  have hP := hK.isConnected_filledHull_sdiff.isPreconnected
    |>.sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank Complex.one_lt_rank_real_complex
      hK.isSidePair_filledHull.isOpen_left (s := {0})
      (isClosed_singleton.preimage continuous_subtypeVal)
      ((subsingleton_singleton.preimage Subtype.val_injective).isDiscrete)
  have heq : polarMap ℓ j ⁻¹' S = polarMap ℓ j ⁻¹' (S \ {0}) := by
    ext z
    simp [polarMap_ne_zero]
  rw [heq]
  refine isPreconnected_preimage_polarMap hℓ hj hab.le hP (by simp) (ordConnected_Iic (a := a))
    (fun z hz ↦ ⟨hC.mem_inside hℓ hj haC ?_, polarMap_ne_zero z⟩) (fun _ _ _ ↦ self_mem_Iic) ?_ ?_
    self_mem_Iic (left_mem_Icc.2 hab.le)
  · simpa [norm_polarMap] using hz
  · intro z hz hbz
    refine absurd hz.1.1 (hC.mem_outside hq (j := j) ?_)
    rw [← Real.lt_log_iff_exp_lt (norm_pos_iff.2 hz.2)]
    exact (j.lt_iff_lt.2 hb).trans_le hbz
  · intro z hz
    refine (le_total z.2 a).imp id fun hza ↦ ⟨hza, le_of_not_gt fun hzb ↦ ?_⟩
    exact hC.mem_outside hq (j := j) (by simpa [norm_polarMap] using hb.trans hzb) hz.1.1

/-- The preimage of the outside is preconnected. -/
private theorem isPreconnected_preimage_outside (hC : IsRotationalInvariantCurve f C)
    (hℓ : ℓ ≠ 0) (hj : (range j).OrdConnected) {a b q : Y} (haC : ∀ c ∈ C, a < c.2)
    (hq : ∀ c ∈ C, c.2 ≤ q) (hb : q < b) :
    IsPreconnected (polarMap ℓ j ⁻¹' (filledHull (polarMap ℓ j '' C))ᶜ) := by
  have hK := hC.isJordanCurve_image_polarMap (j := j) hℓ hj
  obtain ⟨c, hc⟩ := hC.nonempty
  have hab : a < b := ((haC c hc).trans_le (hq c hc)).trans hb
  have h0 : (0 : ℂ) ∉ (filledHull (polarMap ℓ j '' C))ᶜ := fun h ↦
    h (hC.zero_mem_filledHull hℓ hj)
  refine isPreconnected_preimage_polarMap hℓ hj hab.le (isConnected_compl_filledHull
    Complex.one_lt_rank_real_complex hK.isCompact.isBounded).isPreconnected h0
    (ordConnected_Ici (a := b)) (fun z hz ↦ hC.mem_outside hq ?_) ?_ (fun _ _ _ ↦ self_mem_Ici) ?_
    self_mem_Ici (right_mem_Icc.2 hab.le)
  · simpa [norm_polarMap] using hb.trans_le hz
  · intro z hz hza
    have hz0 : z ≠ 0 := fun h ↦ h0 (h ▸ hz)
    exact absurd (hC.mem_inside hℓ hj haC
      ((Real.log_le_iff_le_exp (norm_pos_iff.2 hz0)).1 hza)).1 hz
  · intro z hz
    refine (le_total b z.2).imp id fun hzb ↦ ⟨le_of_not_gt fun hza ↦ hz ?_, hzb⟩
    exact (hC.mem_inside hℓ hj haC (by simpa [norm_polarMap] using hza.le)).1

/-- A curve off the boundary has a height below it, a largest height, and a height above that. -/
private theorem exists_heights (hC : IsRotationalInvariantCurve f C)
    (hlow : ∀ z ∈ C, ¬ IsMin z.2) (hup : ∀ z ∈ C, ¬ IsMax z.2) :
    ∃ a b, ∃ q ∈ C, (∀ c ∈ C, a < c.2) ∧ (∀ c ∈ C, c.2 ≤ q.2) ∧ q.2 < b := by
  obtain ⟨p, hp, hpmin⟩ := hC.isCompact.exists_isMinOn hC.nonempty continuous_snd.continuousOn
  obtain ⟨q, hq, hqmax⟩ := hC.isCompact.exists_isMaxOn hC.nonempty continuous_snd.continuousOn
  obtain ⟨a, ha⟩ := not_isMin_iff.1 (hlow p hp)
  obtain ⟨b, hb⟩ := not_isMax_iff.1 (hup q hq)
  exact ⟨a, b, q, hq, fun c hc ↦ ha.trans_le (hpmin hc), fun c hc ↦ hqmax hc, hb⟩

/-- The preimages of the inside and of the outside under the polar map are connected sides of the
curve, and contain the points lying below, respectively above, the curve. -/
private theorem exists_sides (hC : IsRotationalInvariantCurve f C) (hℓ : ℓ ≠ 0)
    (hj : (range j).OrdConnected) (hlow : ∀ z ∈ C, ¬ IsMin z.2) (hup : ∀ z ∈ C, ¬ IsMax z.2) :
    ∃ L U : Set (AddCircle ℓ × Y),
      L = polarMap ℓ j ⁻¹' (filledHull (polarMap ℓ j '' C) \ polarMap ℓ j '' C) ∧
      IsSidePair C L U ∧ IsPreconnected L ∧ IsPreconnected U ∧
      (∀ z : AddCircle ℓ × Y, (∀ c ∈ C, z.2 < c.2) → z ∈ L) ∧
      (∀ z : AddCircle ℓ × Y, (∀ c ∈ C, c.2 < z.2) → z ∈ U) := by
  obtain ⟨a, b, q, hq, haC, hqC, hb⟩ := hC.exists_heights hlow hup
  refine ⟨_, _, rfl, (hC.isJordanCurve_image_polarMap hℓ hj).isSidePair_filledHull
    |>.preimage_of_isEmbedding (isEmbedding_polarMap hℓ hj) fun c hc ↦
      range_polarMap_mem_nhds hℓ hj (haC c hc) ((hqC c hc).trans_lt hb),
    hC.isPreconnected_preimage_inside hℓ hj haC hqC hb,
    hC.isPreconnected_preimage_outside hℓ hj haC hqC hb,
    fun z hz ↦ hC.mem_inside hℓ hj hz (norm_polarMap z).le, fun z hz ↦ hC.mem_outside hqC ?_⟩
  simpa [norm_polarMap] using hz q hq

/-- The lower and the upper side of a rotational invariant curve are the two sets of
`exists_sides`. -/
private theorem sides_aux (hC : IsRotationalInvariantCurve f C) (hℓ : ℓ ≠ 0)
    (hj : (range j).OrdConnected) (hlow : ∀ z ∈ C, ¬ IsMin z.2) (hup : ∀ z ∈ C, ¬ IsMax z.2) :
    lowerSide C = polarMap ℓ j ⁻¹' (filledHull (polarMap ℓ j '' C) \ polarMap ℓ j '' C) ∧
      IsSidePair C (lowerSide C) (upperSide C) ∧ IsConnected (lowerSide C) ∧
      IsConnected (upperSide C) := by
  obtain ⟨L, U, hLp, h, hL, hU, hLlow, hUup⟩ := hC.exists_sides hℓ hj hlow hup
  obtain ⟨a, b, q, -, ha, hqC, hqb⟩ := hC.exists_heights hlow hup
  have hb : ∀ c ∈ C, c.2 < b := fun c hc ↦ (hqC c hc).trans_lt hqb
  have haL : ((0 : AddCircle ℓ), a) ∈ L := hLlow _ ha
  have hbU : ((0 : AddCircle ℓ), b) ∈ U := hUup _ hb
  have h1 : lowerSide C = L := by
    ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ ⟨_, (h.connectedComponentIn_eq_left hL hz).symm ▸ haL, ha⟩⟩
    have hzC := lowerSide_subset_compl hz
    obtain ⟨w, hw, hwC⟩ := hz
    rw [← h.connectedComponentIn_eq_left hL (hLlow w hwC), ← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn hzC
  have h2 : upperSide C = U := by
    ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ ⟨_, (h.connectedComponentIn_eq_right hU hz).symm ▸ hbU, hb⟩⟩
    have hzC := upperSide_subset_compl hz
    obtain ⟨w, hw, hwC⟩ := hz
    rw [← h.connectedComponentIn_eq_right hU (hUup w hwC), ← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn hzC
  rw [h1, h2]
  exact ⟨hLp, h, ⟨⟨_, haL⟩, hL⟩, ⟨⟨_, hbU⟩, hU⟩⟩

/-- **A rotational invariant curve separates the annulus into a lower and an upper side.** If `C`
does not meet the boundary of the annulus, the lower and the upper side of `C` are disjoint open
sets covering the complement of `C`, each with the whole of `C` in its closure. In particular both
have frontier `C` (`TauCeti.IsSidePair.frontier_left`, `TauCeti.IsSidePair.frontier_right`). -/
theorem isSidePair_lowerSide_upperSide (hC : IsRotationalInvariantCurve f C) (hℓ : ℓ ≠ 0)
    (hj : (range j).OrdConnected) (hlow : ∀ z ∈ C, ¬ IsMin z.2) (hup : ∀ z ∈ C, ¬ IsMax z.2) :
    IsSidePair C (lowerSide C) (upperSide C) :=
  (hC.sides_aux hℓ hj hlow hup).2.1

/-- The lower side of a rotational invariant curve that does not meet the boundary of the annulus
is connected. -/
theorem isConnected_lowerSide (hC : IsRotationalInvariantCurve f C) (hℓ : ℓ ≠ 0)
    (hj : (range j).OrdConnected) (hlow : ∀ z ∈ C, ¬ IsMin z.2) (hup : ∀ z ∈ C, ¬ IsMax z.2) :
    IsConnected (lowerSide C) :=
  (hC.sides_aux hℓ hj hlow hup).2.2.1

/-- The upper side of a rotational invariant curve that does not meet the boundary of the annulus
is connected. -/
theorem isConnected_upperSide (hC : IsRotationalInvariantCurve f C) (hℓ : ℓ ≠ 0)
    (hj : (range j).OrdConnected) (hlow : ∀ z ∈ C, ¬ IsMin z.2) (hup : ∀ z ∈ C, ¬ IsMax z.2) :
    IsConnected (upperSide C) :=
  (hC.sides_aux hℓ hj hlow hup).2.2.2

/-- The image in the plane of the preimage of a bounded set `S` consists of the points of `S`
outside the disc removed by the lower boundary circle. -/
private theorem image_preimage_polarMap [OrderBot Y] (hℓ : ℓ ≠ 0) (hj : (range j).OrdConnected)
    {S : Set ℂ} {q : Y} (hq : ∀ z ∈ S, ‖z‖ ≤ Real.exp (j q)) :
    polarMap ℓ j '' (polarMap ℓ j ⁻¹' S) = S \ Metric.ball 0 (Real.exp (j ⊥)) := by
  obtain ⟨r, -, hr2, hr, -⟩ := exists_retraction (ℓ := ℓ) hℓ hj (bot_le (a := q))
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hp, by simp [norm_polarMap]⟩
  · rintro ⟨hw, hle⟩
    rw [mem_ball_zero_iff, not_lt] at hle
    have hw0 : 0 < ‖w‖ := (Real.exp_pos _).trans_le hle
    have h := hr w (norm_pos_iff.1 hw0) (by
      rw [hr2 w (norm_pos_iff.1 hw0), min_eq_left ((Real.log_le_iff_le_exp hw0).2 (hq w hw)),
        max_eq_right ((Real.le_log_iff_exp_le hw0).2 hle)])
    exact ⟨r w, by rwa [mem_preimage, h], h⟩

/-- **The lower side is a half-open annulus.** If the annulus has a lower boundary circle, the lower
side of a rotational invariant curve that does not meet the boundary of the annulus is homeomorphic
to `S¹ × [0, 1)`. -/
theorem nonempty_homeomorph_lowerSide_addCircle_prod_Ico [OrderBot Y]
    (hC : IsRotationalInvariantCurve f C) (hℓ : ℓ ≠ 0) (hj : (range j).OrdConnected)
    (hlow : ∀ z ∈ C, ¬ IsMin z.2) (hup : ∀ z ∈ C, ¬ IsMax z.2) :
    Nonempty (lowerSide C ≃ₜ AddCircle ℓ × Ico (0 : ℝ) 1) := by
  obtain ⟨-, -, q, -, -, hq, -⟩ := hC.exists_heights hlow hup
  have hbot : ∀ c ∈ C, ⊥ < c.2 := fun c hc ↦ bot_lt_iff_ne_bot.2 fun h ↦ hlow c hc (h ▸ isMin_bot)
  have himg := image_preimage_polarMap (ℓ := ℓ) hℓ hj
    (S := filledHull (polarMap ℓ j '' C) \ polarMap ℓ j '' C) (q := q.2) fun z hz ↦
      not_lt.1 fun h ↦ hC.mem_outside hq h hz.1
  rw [← (hC.sides_aux hℓ hj hlow hup).1] at himg
  have hr := Real.exp_pos (j ⊥)
  obtain ⟨Ψ, -⟩ := (hC.isJordanCurve_image_polarMap hℓ hj).exists_homeomorph_sphere_prod_Ico
    (isJordanCurve_sphere 0 hr) fun z hz ↦
      hC.mem_inside hℓ hj hbot (mem_sphere_zero_iff_norm.1 hz).le
  rw [filledHull_sphere _ hr.le, Metric.closedBall_sdiff_sphere] at Ψ
  exact ⟨((isEmbedding_polarMap hℓ hj).homeomorphImage _).trans <|
    (Homeomorph.setCongr himg).trans <| Ψ.symm.trans <|
      (Circle.homeomorphSphere.symm.trans (AddCircle.homeomorphCircle hℓ).symm).prodCongr
        (Homeomorph.refl _)⟩

/-- The complement of a rotational invariant curve that does not meet the boundary of the annulus
has exactly two connected components, by
`TauCeti.IsRotationalInvariantCurve.isSidePair_lowerSide_upperSide` its lower and its upper side. -/
theorem natCard_connectedComponents_compl_eq_two (hC : IsRotationalInvariantCurve f C)
    (hℓ : ℓ ≠ 0) (hj : (range j).OrdConnected) (hlow : ∀ z ∈ C, ¬ IsMin z.2)
    (hup : ∀ z ∈ C, ¬ IsMax z.2) : Nat.card (ConnectedComponents ↥Cᶜ) = 2 :=
  (hC.isSidePair_lowerSide_upperSide hℓ hj hlow hup).natCard_connectedComponents_compl_eq_two
    (hC.isConnected_lowerSide hℓ hj hlow hup) (hC.isConnected_upperSide hℓ hj hlow hup)

/-- **Invariance of the lower side.** A homeomorphism `H` of the annulus that maps a rotational
invariant curve `C` onto itself and preserves the lower end maps the lower side of `C` onto itself,
if `C` does not meet the boundary of the annulus.
Preserving the lower end means that the height of `H z` tends to the lower end as the height of `z`
does. If `Y` has a least element this says that `H` maps the lower boundary circle into itself; if
not, that `H z` is as low as desired once `z` is low enough, uniformly in the angle. -/
theorem image_lowerSide_eq {H : AddCircle ℓ × Y ≃ₜ AddCircle ℓ × Y}
    (hC : IsRotationalInvariantCurve H C) (hℓ : ℓ ≠ 0) (hj : (range j).OrdConnected)
    (hlow : ∀ z ∈ C, ¬ IsMin z.2) (hup : ∀ z ∈ C, ¬ IsMax z.2)
    (hH : Tendsto (fun z ↦ (H z).2) (comap Prod.snd atBot) atBot) :
    H '' lowerSide C = lowerSide C := by
  have h := hC.isSidePair_lowerSide_upperSide hℓ hj hlow hup
  have hL := (hC.isConnected_lowerSide hℓ hj hlow hup).isPreconnected
  obtain ⟨a, -, -, -, ha, -⟩ := hC.exists_heights hlow hup
  have hY : Nonempty Y := ⟨a⟩
  have : (comap (Prod.snd : AddCircle ℓ × Y → Y) atBot).NeBot :=
    atBot_neBot.comap_of_surj Prod.snd_surjective
  -- a point below the curve with image below the curve
  obtain ⟨z, hza, hHz⟩ := ((tendsto_comap.eventually (Iic_mem_atBot a)).and
    (hH.eventually (Iic_mem_atBot a))).exists
  have hz : z ∈ lowerSide C := mem_lowerSide_of_forall_lt fun c hc ↦ hza.trans_lt (ha c hc)
  have hz' : H z ∈ lowerSide C := mem_lowerSide_of_forall_lt fun c hc ↦ hHz.trans_lt (ha c hc)
  have hsymm : H.symm '' C = C := by
    conv_lhs => rw [← hC.image_eq]
    simp [image_image]
  refine Subset.antisymm ?_ ?_
  · refine h.subset_left (hL.image H H.continuous.continuousOn) ?_
      ⟨H z, mem_image_of_mem H hz, hz'⟩
    rw [← hC.image_eq]
    exact (disjoint_image_iff H.injective).2 (hC.image_eq.symm ▸ h.disjoint_left)
  · have hsub : H.symm '' lowerSide C ⊆ lowerSide C := by
      refine h.subset_left (hL.image H.symm H.symm.continuous.continuousOn) ?_
        ⟨z, ⟨H z, hz', H.symm_apply_apply z⟩, hz⟩
      have := (disjoint_image_iff H.symm.injective).2 h.disjoint_left
      rwa [hsymm] at this
    exact fun w hw ↦ ⟨H.symm w, hsub (mem_image_of_mem _ hw), H.apply_symm_apply w⟩

/-- **Invariance of the upper side.** A homeomorphism of the annulus that maps a rotational
invariant curve `C` onto itself and preserves the lower end maps the upper side of `C` onto
itself, if `C` does not meet the boundary of the annulus. -/
theorem image_upperSide_eq {H : AddCircle ℓ × Y ≃ₜ AddCircle ℓ × Y}
    (hC : IsRotationalInvariantCurve H C) (hℓ : ℓ ≠ 0) (hj : (range j).OrdConnected)
    (hlow : ∀ z ∈ C, ¬ IsMin z.2) (hup : ∀ z ∈ C, ¬ IsMax z.2)
    (hH : Tendsto (fun z ↦ (H z).2) (comap Prod.snd atBot) atBot) :
    H '' upperSide C = upperSide C := by
  have h := hC.isSidePair_lowerSide_upperSide hℓ hj hlow hup
  have heq : upperSide C = (lowerSide C ∪ C)ᶜ := by rw [← h.compl_right, compl_compl]
  rw [heq, image_compl_eq H.bijective, image_union, hC.image_eq,
    hC.image_lowerSide_eq hℓ hj hlow hup hH]

end IsRotationalInvariantCurve

section Horizontal

variable {c : Y}

/-- A horizontal circle that is mapped onto itself is a rotational invariant curve. -/
theorem isRotationalInvariantCurve_horizontal (hℓ : ℓ ≠ 0)
    (hf : f '' {z | z.2 = c} = {z | z.2 = c}) :
    IsRotationalInvariantCurve f {z : AddCircle ℓ × Y | z.2 = c} := by
  let e := (AddCircle.homeomorphCircle hℓ).symm
  refine .of_injective hf ⟨fun u ↦ (e u, c), by fun_prop⟩
    (fun u v h ↦ e.injective (congrArg Prod.fst h)) ?_ fun h ↦ ?_
  · ext z
    exact ⟨by rintro ⟨u, rfl⟩; rfl, fun hz ↦ ⟨e.symm z.1, Prod.ext (e.apply_symm_apply _) hz.symm⟩⟩
  · -- composing with the projection to the circle factor would make the circle contractible
    refine Circle.not_contractibleSpace ((contractible_iff_id_nullhomotopic _).2 ?_)
    convert h.comp_right (⟨fun z ↦ e.symm z.1, by fun_prop⟩ : C(AddCircle ℓ × Y, Circle)) using 1
    ext1 u
    exact (e.symm_apply_apply u).symm

/-- The lower side of the horizontal circle at height `c` is `{y < c}`. -/
theorem lowerSide_horizontal (hℓ : ℓ ≠ 0) (hj : (range j).OrdConnected) (hc : ¬ IsMin c)
    (hc' : ¬ IsMax c) : lowerSide {z : AddCircle ℓ × Y | z.2 = c} = {z | z.2 < c} := by
  have hC : IsRotationalInvariantCurve id {z : AddCircle ℓ × Y | z.2 = c} :=
    isRotationalInvariantCurve_horizontal hℓ (image_id _)
  have h := hC.isSidePair_lowerSide_upperSide hℓ hj (by rintro z rfl; exact hc)
    (by rintro z rfl; exact hc')
  ext z
  refine ⟨fun hz ↦ ?_, fun hz ↦ mem_lowerSide_of_forall_lt fun w hw ↦ hw.symm ▸ hz⟩
  rcases lt_trichotomy z.2 c with h1 | h1 | h1
  · exact h1
  · exact absurd h1 (Set.disjoint_left.1 h.disjoint_left hz)
  · exact absurd (mem_upperSide_of_forall_lt fun w hw ↦ hw.symm ▸ h1)
      (Set.disjoint_left.1 h.disjoint hz)

/-- The upper side of the horizontal circle at height `c` is `{c < y}`. -/
theorem upperSide_horizontal (hℓ : ℓ ≠ 0) (hj : (range j).OrdConnected) (hc : ¬ IsMin c)
    (hc' : ¬ IsMax c) : upperSide {z : AddCircle ℓ × Y | z.2 = c} = {z | c < z.2} := by
  have hC : IsRotationalInvariantCurve id {z : AddCircle ℓ × Y | z.2 = c} :=
    isRotationalInvariantCurve_horizontal hℓ (image_id _)
  have h := hC.isSidePair_lowerSide_upperSide hℓ hj (by rintro z rfl; exact hc)
    (by rintro z rfl; exact hc')
  have h1 := h.compl_left
  rw [lowerSide_horizontal hℓ hj hc hc'] at h1
  ext z
  refine ⟨fun hz ↦ lt_of_le_of_ne ?_ ?_,
    fun hz ↦ mem_upperSide_of_forall_lt fun w hw ↦ hw.symm ▸ hz⟩
  · exact not_lt.1 (h1.symm.subset (Or.inl hz))
  · exact fun hzc ↦ Set.disjoint_left.1 h.disjoint_right hz hzc.symm

end Horizontal

end TauCeti
