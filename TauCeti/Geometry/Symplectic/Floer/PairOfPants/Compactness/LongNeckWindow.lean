/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Closed

/-!
# Windows covering the pair of pants at a long-neck end

At a long-neck end of a family of Floer pairs of pants, such as the capped comparison family or
the continuation family as their necks stretch, the solutions are Floer pairs of pants of fixed
data on larger and larger truncations `S_T` of the pair of pants `S = ℂ ∖ {0, 1}`. Compactness off
finitely many bubbling points on the whole of `S` is proved on countably many open windows covering
`S`, each in some truncation, with an energy threshold that does not depend on the window: the core
of `S`, where the signed longitudinal coordinate on every end is below `4`, and on each end `q` the
images of the end windows `TauCeti.Floer.endWindow 2 b` under `y ↦ φ'_q(y + (m, 0))`, `m ∈ ℕ`. On
the translated end windows the solutions solve the cylindrical Floer equation of the end, whose
threshold of compactness on a fixed window does not depend on `m`.

## Main declarations

* `TauCeti.Floer.longNeckWindow`: the windows, indexed by `Option (Puncture × ℕ × Bool)`.
* `TauCeti.Floer.mem_longNeckWindow_none_iff`, `TauCeti.Floer.mem_longNeckWindow_some_iff`: the
  points of the core and of the end windows.
* `TauCeti.Floer.isOpen_longNeckWindow`: they are open.
* `TauCeti.Floer.iUnion_longNeckWindow`: they cover `S`.
* `TauCeti.Floer.exists_isCompact_longNeckWindow_subset`: each lies in a compact part of `S`.
* `TauCeti.Floer.longNeckWindow_none_subset`: the core lies in the truncation `S_4`.
* `TauCeti.SmoothTwoForm.exists_tendstoLocallyUniformlyOn_longNeckWindow_some_of_endWindow`:
  convergence, energy bounds and energy concentration of the end readings on an end window, read
  back on the corresponding window of `S`.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.Floer

/-- The windows covering the pair of pants `S` at a long-neck end: the core, the points of `S`
whose signed longitudinal coordinate on every end is below `4`, and on each end `q` the images of
the end windows `endWindow 2 b` under `y ↦ φ'_q(y + (m, 0))`, for `m ∈ ℕ`. -/
noncomputable def longNeckWindow : Option (Puncture × ℕ × Bool) → Set (ℝ × ℝ)
  | none => {z | z ∈ thricePuncturedSphereReal ∧ ∀ q, (positiveEndCoord q z).1 < 4}
  | some (q, m, b) => (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))) '' endWindow 2 b

/-- The core window: the points of `S` whose signed longitudinal coordinate on every end is
below `4`. -/
theorem longNeckWindow_none :
    longNeckWindow none = {z | z ∈ thricePuncturedSphereReal ∧ ∀ q, (positiveEndCoord q z).1 < 4} :=
  (rfl)

/-- The window `(q, m, b)`: the image of the end window `endWindow 2 b` under
`y ↦ φ'_q(y + (m, 0))`. -/
theorem longNeckWindow_some (q : Puncture) (m : ℕ) (b : Bool) :
    longNeckWindow (some (q, m, b)) =
      (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))) '' endWindow 2 b :=
  (rfl)

/-- A point lies in the core window when it lies in `S` with signed longitudinal coordinate
below `4` on every end. -/
@[simp]
theorem mem_longNeckWindow_none_iff {z : ℝ × ℝ} :
    z ∈ longNeckWindow none ↔
      z ∈ thricePuncturedSphereReal ∧ ∀ q, (positiveEndCoord q z).1 < 4 :=
  Iff.rfl

/-- A point lies in the window `(q, m, b)` when it is `φ'_q(y + (m, 0))` for some `y` in the end
window `endWindow 2 b`. -/
@[simp]
theorem mem_longNeckWindow_some_iff {q : Puncture} {m : ℕ} {b : Bool} {z : ℝ × ℝ} :
    z ∈ longNeckWindow (some (q, m, b)) ↔
      ∃ y ∈ endWindow 2 b, positiveEndChart q (y + ((m : ℝ), 0)) = z :=
  Iff.rfl

/-- The translated end windows lie beyond `2` in a band of angular width one. -/
theorem endWindow_two_add_mem_Ioi_prod_Ioo (m : ℕ) {b : Bool} {y : ℝ × ℝ}
    (hy : y ∈ endWindow 2 b) :
    y + ((m : ℝ), 0) ∈ Ioi (max 2 0) ×ˢ
      Ioo ((bif b then 1 / 2 else 0) - 1 / 2) ((bif b then 1 / 2 else 0) - 1 / 2 + 1) :=
  endWindow_add_mem_Ioi_prod_Ioo (max_le le_rfl zero_le_two) (Nat.cast_nonneg m) hy

/-- The windows at a long-neck end are open. -/
theorem isOpen_longNeckWindow (i : Option (Puncture × ℕ × Bool)) : IsOpen (longNeckWindow i) := by
  rcases i with _ | ⟨q, m, b⟩
  · rw [longNeckWindow_none]
    refine isOpen_iff_mem_nhds.2 fun z ⟨hzS, hz⟩ ↦ ?_
    exact (isOpen_thricePuncturedSphereReal.eventually_mem hzS).and
      (Filter.eventually_all.2 fun q ↦ (continuousAt_fst_positiveEndCoord q (Puncture.ne_endCenter
        (mem_thricePuncturedSphereReal_iff.1 hzS) q)).eventually_lt continuousAt_const (hz q))
  · rw [longNeckWindow_some]
    exact ((isOpenMap_positiveEndChart q).comp (Homeomorph.addRight ((m : ℝ), (0 : ℝ))).isOpenMap)
      _ (isOpen_endWindow 2 b)

/-- The windows at a long-neck end cover the pair of pants. -/
theorem iUnion_longNeckWindow : ⋃ i, longNeckWindow i = thricePuncturedSphereReal := by
  refine subset_antisymm (iUnion_subset fun i ↦ ?_) fun z hz ↦ ?_
  · rcases i with _ | ⟨q, m, b⟩
    · exact fun z hz ↦ (mem_longNeckWindow_none_iff.1 hz).1
    · rw [longNeckWindow_some]
      rintro _ ⟨y, hy, rfl⟩
      exact positiveEndChart_mem_thricePuncturedSphereReal
        ((zero_lt_two.trans_le (le_max_left _ _)).trans
          (endWindow_two_add_mem_Ioi_prod_Ioo m hy).1)
  by_cases hc : ∀ q, (positiveEndCoord q z).1 < 4
  · exact mem_iUnion.2 ⟨none, mem_longNeckWindow_none_iff.2 ⟨hz, hc⟩⟩
  push Not at hc
  obtain ⟨q, hq⟩ := hc
  obtain ⟨m, b, hm⟩ := exists_mem_image_positiveEndChart_add (T := 2)
    (Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q) (by norm_num [hq])
  exact mem_iUnion.2 ⟨some (q, m, b), by rwa [longNeckWindow_some]⟩

/-- The core window lies in the truncation `S_4`. -/
theorem longNeckWindow_none_subset :
    longNeckWindow none ⊆ Complex.equivRealProdCLM.symm ⁻¹' truncation 4 :=
  subset_preimage_truncation_of_isOpen (isOpen_longNeckWindow none) fun _ hz q ↦
    ((mem_longNeckWindow_none_iff.1 hz).2 q).le

/-- Each window at a long-neck end lies in a compact part of the pair of pants. -/
theorem exists_isCompact_longNeckWindow_subset (i : Option (Puncture × ℕ × Bool)) :
    ∃ D, IsCompact D ∧ D ⊆ thricePuncturedSphereReal ∧ longNeckWindow i ⊆ D := by
  rcases i with _ | ⟨q, m, b⟩
  · exact ⟨_, isCompact_preimage_truncation 4,
      preimage_truncation_subset_thricePuncturedSphereReal 4, longNeckWindow_none_subset⟩
  · set D' : Set (ℝ × ℝ) := Icc (2 + 1) (2 + 3) ×ˢ Icc ((bif b then (1 / 2 : ℝ) else 0) - 2 / 5)
      ((bif b then 1 / 2 else 0) + 2 / 5)
    refine ⟨(fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))) '' D',
      (isCompact_Icc.prod isCompact_Icc).image ((contDiff_positiveEndChart q 0).continuous.comp
        (continuous_id.add continuous_const)), ?_,
      (longNeckWindow_some q m b).trans_subset (image_mono (endWindow_subset_Icc_prod_Icc 2 b))⟩
    rintro _ ⟨y, hy, rfl⟩
    refine positiveEndChart_mem_thricePuncturedSphereReal ?_
    have h := (endWindow_closed_subset_Ioi_prod_Ioo (T' := 0) zero_le_two b hy).1
    simp only [mem_Ioi] at h
    simp only [Prod.fst_add]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer

variable {E X M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  {I : ModelWithCorners ℝ E X} [TopologicalSpace M] [ChartedSpace X M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

/-- **An end window read back on the pair of pants.** Let `H_q` be a period-one Hamiltonian on
the end `q`, let `uₖ` be differentiable on `S`, and let `g(y) = φ'_q(y + (m, 0))`, which maps the
end window `endWindow 2 b` onto the window `(q, m, b)` of `S`. Suppose that along `φ` the maps
`e ∘ uₖ ∘ g` converge locally uniformly on `endWindow 2 b \ Z`, the energy densities of the end
readings `uₖ ∘ g` for the cylindrical equation of `H_q` are bounded on every compact subset of
`endWindow 2 b \ Z`, and their energy `δ` concentrates in every disc about a point of `Z`. Then
along `φ` the maps `e ∘ uₖ` converge locally uniformly on the window off `g(Z)`, the energy
densities of the `uₖ` for the pair-of-pants perturbation of `H` are eventually bounded near every
point of the window off `g(Z)`, and every neighbourhood of a point of `g(Z)`, which lies in `S`,
eventually carries energy at least `δ` for these densities on `S`. -/
theorem exists_tendstoLocallyUniformlyOn_longNeckWindow_some_of_endWindow {α : Type*}
    [UniformSpace α] {H : Puncture → ℝ → M → ℝ} {q : Puncture} (hH : Periodic (H q) 1)
    (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t)) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u k) thricePuncturedSphereReal) (e : M → α)
    (m : ℕ) {b : Bool} {φ : ℕ → ℕ} {Z : Finset (ℝ × ℝ)} (hZ : ↑Z ⊆ endWindow 2 b) {v : ℝ × ℝ → α}
    (hv : TendstoLocallyUniformlyOn
      (fun n z ↦ (e ∘ u (φ n)) (positiveEndChart q (z + ((m : ℝ), 0)))) v atTop
      (endWindow 2 b \ ↑Z))
    (hbd : ∀ C, IsCompact C → C ⊆ endWindow 2 b \ ↑Z → ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity
      (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
      (fun z ↦ u (φ n) (positiveEndChart q (z + ((m : ℝ), 0)))) y ≤ A) {δ : ℝ}
    (hconc : ∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ endWindow 2 b,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun z ↦ u (φ n) (positiveEndChart q (z + ((m : ℝ), 0)))) y) :
    ∃ v' : ℝ × ℝ → α, TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) v' atTop
        (longNeckWindow (some (q, m, b)) \
          (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))) '' ↑Z) ∧
      (∀ y ∈ longNeckWindow (some (q, m, b)) \
          (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))) '' ↑Z, ∃ N ∈ 𝓝 y, ∃ A,
        ∀ᶠ n in atTop, ∀ x ∈ N, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) x ≤ A) ∧
      ∀ z ∈ (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))) '' ↑Z,
        z ∈ thricePuncturedSphereReal ∧ ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤
          (volume.restrict thricePuncturedSphereReal).withDensity (fun y ↦ ENNReal.ofReal
            (ω.floerEnergyDensity
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
              (u (φ n)) y)) N := by
  have hUq (k : ℕ) (ζ : ℝ × ℝ) (hζ : max 2 0 < ζ.1) :
      positiveEndChart q ζ ∈ (fun _ : ℕ ↦ thricePuncturedSphereReal) k :=
    positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right _ _).trans_lt hζ)
  have hKH (_ : ℕ) (w : ℂ) (x : M) (hw : 2 ≤ q.endSign * (q.endCoord w).re) :=
    pairOfPantsPerturbation_eq_smul_endAngularForm (H := H) hw x
  have hm (z : ℝ × ℝ) (hz : z ∈ endWindow 2 b) := endWindow_two_add_mem_Ioi_prod_Ioo m hz
  rw [longNeckWindow_some]
  obtain ⟨v', hv'⟩ := exists_tendstoLocallyUniformlyOn_image_positiveEndChart_add
    (isOpen_endWindow 2 b) hm hZ hv
  refine ⟨v', hv',
    exists_mem_nhds_forall_floerEnergyDensity_le_image_positiveEndChart_add
      (K := fun _ ↦ pairOfPantsPerturbation H) (T₀ := 2) hKH hH hHd
      (U := fun _ ↦ thricePuncturedSphereReal) (fun _ ↦ isOpen_thricePuncturedSphereReal) le_rfl
      hUq hu (isOpen_endWindow 2 b) hm hbd,
    fun z hz ↦ ⟨?_, eventually_ofReal_le_withDensity_image_positiveEndChart_add
      (K := fun _ ↦ pairOfPantsPerturbation H) (T₀ := 2) hKH hH hHd
      (U := fun _ ↦ thricePuncturedSphereReal) (fun _ ↦ isOpen_thricePuncturedSphereReal) le_rfl
      hUq hu (isOpen_endWindow 2 b) hm hconc z hz⟩⟩
  obtain ⟨y, hy, rfl⟩ := hz
  exact hUq 0 _ (hm y (hZ hy)).1

end TauCeti.SmoothTwoForm
