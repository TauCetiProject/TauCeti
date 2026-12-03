/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Corners.RangeChart
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Domains cut out by transverse inequalities are manifolds with corners

Let `M` be a boundaryless `C^m` manifold, `m ≥ 1`, modelled on a real space `E` of dimension `n`,
and let `f : ι → M → ℝ` be a finite family of functions that are `C^m` on an open set `U`.
Consider the domain

`X = {x | ∀ i, 0 ≤ f i x}`

cut out by the inequalities `f i ≥ 0`, and suppose that it lies in `U`. Call the constraints with
`f i x = 0` *active* at `x`. If at every point `x` of `X` the differentials of the active
constraints are linearly independent, then
`X` is a `C^m` manifold with corners, modelled on the quadrant `EuclideanQuadrant n`
(`TauCeti.isManifold_transverseCut`), and its inclusion into `M` is `C^m`
(`TauCeti.contMDiff_subtypeVal_transverseCut`). The functions need not be smooth outside `U`: the
cut of the space of cyclic tuples of points of a Riemannian manifold by bounds on the squared
consecutive distances, at generic bounds below the injectivity radius, is of this kind, although
the squared distance is not smooth at the cut locus.

At a point `x` of `X` the chart is built in three steps
(`TauCeti.exists_transverseCutChart`).

* The linearly independent differentials `D i` of the active constraints are among the coordinates
  of a linear isomorphism `A : E ≃ ℝⁿ`, placed injectively by some `σ`
  (`LinearIndependent.exists_linearEquiv_apply_eq`).
* In the preferred chart of `M` at `x`, the active constraints form a submersion to `ℝ^S`, which
  agrees near `x` with its derivative after a local diffeomorphism `Θ`
  (`ContDiffOn.exists_openPartialHomeomorph_eqOn_fderiv_comp`). So in the coordinates `A ∘ Θ`, the
  coordinate `σ i` is the constraint `f i` itself.
* The other coordinates are translated so that they are positive at `x`, and the chart is
  restricted to where they stay positive and the inactive constraints stay positive.

On the source of such a chart a point lies in `X` exactly when all its coordinates are nonnegative,
so the chart restricts to a chart of `X` with values in the quadrant
(`OpenPartialHomeomorph.rangeChart`). The coordinates of `x` that vanish in its preferred chart are
exactly those of the active constraints (`TauCeti.exists_transverseCutChartAt_apply`).

## Main declarations

* `TauCeti.exists_transverseCutChart`: the local chart adapted to the active constraints.
* `TauCeti.transverseCutChartAt` and `TauCeti.transverseCutChartedSpace`: the preferred charts
  and the atlas of `X`, modelled on `EuclideanQuadrant n`, with the coordinate law
  `TauCeti.exists_transverseCutChartAt_apply`.
* `TauCeti.isManifold_transverseCut`: `X` is a `C^m` manifold with corners.
* `TauCeti.contMDiff_subtypeVal_transverseCut`: its inclusion into `M` is `C^m`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 16, manifolds with corners, and Proposition 5.47 for one inequality.
* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, Eur. Math. Soc., 2015, Lemma 3.2.6.
-/

public section

open Function Module Set
open scoped ContDiff Manifold

namespace TauCeti

section NormalForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Type*} [Fintype S] {n : ℕ} {m : ℕ∞ω}

/-- **Normal form of transverse constraints in a vector space.** Let `F : E → ℝ^S` be `C^m`,
`m ≥ 1`, on an open set `s` containing `a`, with derivative at `a` given by linearly
independent forms `D i`. Then near `a` there are coordinates `Θ'` with values in `ℝⁿ`, `n = dim E`,
that are `C^m` with `C^m` inverse, in which the components of `F` are coordinates: `Θ' v (σ i)` is
`F v i` for an injective `σ`, and the other coordinates are `1` at `a`. -/
private theorem exists_normalForm {F : E → S → ℝ} {s : Set E} (hF : ContDiffOn ℝ m F s)
    (hs : IsOpen s) {a : E} (ha : a ∈ s) (hm : 1 ≤ m) {D : S → E →L[ℝ] ℝ}
    (hD : HasFDerivAt F (ContinuousLinearMap.pi D) a)
    (hli : LinearIndependent ℝ fun i ↦ (D i : Module.Dual ℝ E)) (hn : finrank ℝ E = n) :
    ∃ Θ' : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin n)), a ∈ Θ'.source ∧
      ContDiffOn ℝ m Θ' Θ'.source ∧ ContDiffOn ℝ m Θ'.symm Θ'.target ∧
      ∃ σ : S → Fin n, Injective σ ∧ (∀ v ∈ Θ'.source, ∀ i, Θ' v (σ i) = F v i) ∧
        ∀ j, j ∉ range σ → Θ' a j = 1 := by
  classical
  obtain ⟨σ, A, hσ, hA⟩ := hli.exists_linearEquiv_apply_eq hn
  -- The derivative of `F` is surjective, since the `D i` are coordinates of `A`.
  have hsurj : (fderiv ℝ F a).range = ⊤ := by
    rw [hD.fderiv, LinearMap.range_eq_top]
    intro y
    refine ⟨A.symm (Function.extend σ y 0), funext fun i ↦ ?_⟩
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply]
    rw [← ContinuousLinearMap.coe_coe (D i), ← hA, A.apply_symm_apply, hσ.extend_apply]
  obtain ⟨Θ, haΘ, -, hΘ, hΘsymm, hFΘ⟩ := hF.exists_openPartialHomeomorph_eqOn_fderiv_comp hs ha
    hm hsurj ((fderiv ℝ F a).ker_closedComplemented_of_finiteDimensional_range)
  -- Translate the coordinates outside the image of `σ` so that they are `1` at `a`.
  let c : Fin n → ℝ := fun j ↦ if j ∈ range σ then 0 else 1 - A (Θ a) j
  let Ψ : E ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (A.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight c)).trans
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph
  have hΨ (v : E) (j : Fin n) : Ψ v j = A v j + c j := rfl
  have hcσ (i : S) : c (σ i) = 0 := by simp [c]
  have hcj {j : Fin n} (hj : j ∉ range σ) : c j = 1 - A (Θ a) j :=
    ite_eq_right_of_eq_false _ _ (eq_false hj)
  have hΨc : ContDiff ℝ m Ψ :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp
      (A.toContinuousLinearEquiv.contDiff.add contDiff_const)
  have hΨsymm : ContDiff ℝ m Ψ.symm :=
    A.toContinuousLinearEquiv.symm.contDiff.comp
      (((EuclideanSpace.equiv (Fin n) ℝ).contDiff).sub contDiff_const)
  refine ⟨Θ.trans Ψ.toOpenPartialHomeomorph, by simpa using haΘ,
    by simpa using hΨc.comp_contDiffOn hΘ, ?_, σ, hσ, fun v hv i ↦ ?_, fun j hj ↦ ?_⟩
  · have h := hΘsymm.comp (s := Ψ.symm ⁻¹' Θ.target) hΨsymm.contDiffOn fun _ hv ↦ hv
    simpa [OpenPartialHomeomorph.trans_target] using h
  · have hvΘ : v ∈ Θ.source := by simpa using hv
    rw [OpenPartialHomeomorph.coe_trans, comp_apply, Homeomorph.toOpenPartialHomeomorph_apply,
      hΨ, hcσ, add_zero, hA, hFΘ hvΘ, comp_apply, hD.fderiv,
      ContinuousLinearMap.pi_apply, ContinuousLinearMap.coe_coe]
  · rw [OpenPartialHomeomorph.coe_trans, comp_apply, Homeomorph.toOpenPartialHomeomorph_apply,
      hΨ, hcj hj]
    ring

end NormalForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] {ι : Type*} [Finite ι] {f : ι → M → ℝ} {n : ℕ} {m : ℕ∞ω}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A chart `P` of `M` with values in `ℝⁿ`, `C^m` with `C^m` inverse, in which the active
constraints at `x` are the coordinates placed by `σ` and the other coordinates are positive at `x`,
restricts to a chart around `x` on which the other coordinates and the inactive constraints stay
positive. -/
private theorem exists_restr_transverseCutChart {U : Set M} (hU : IsOpen U)
    (hf : ∀ i, ContinuousOn (f i) U) {x : M} (hxU : x ∈ U) (hx : ∀ i, 0 ≤ f i x)
    {P : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hxP : x ∈ P.source) (hPc : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m P P.source)
    (hPs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I m P.symm P.target)
    {σ : {i // f i x = 0} → Fin n} (hσ : Injective σ)
    (hPσ : ∀ w ∈ P.source, ∀ i, P w (σ i) = f i w) (hP1 : ∀ j, j ∉ range σ → 0 < P x j) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source ∧
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m e e.source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I m e.symm e.target ∧
      e.source ⊆ U ∧ ∃ σ : {i // f i x = 0} → Fin n, Injective σ ∧ ∀ w ∈ e.source,
        (∀ i, e w (σ i) = f i w) ∧ (∀ j, j ∉ range σ → 0 < e w j) ∧
          ∀ i, f i x ≠ 0 → 0 < f i w := by
  let T : Set (EuclideanSpace ℝ (Fin n)) := ⋂ j ∈ (range σ)ᶜ, {z | 0 < z j}
  let V : Set M := ⋂ i ∈ {i | f i x ≠ 0}, U ∩ f i ⁻¹' Ioi 0
  have hT : IsOpen T := (toFinite _).isOpen_biInter fun j _ ↦
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ j)
  have hV : IsOpen V := (toFinite _).isOpen_biInter fun i _ ↦
    (hf i).isOpen_inter_preimage hU isOpen_Ioi
  have hW : IsOpen (((P.source ∩ P ⁻¹' T) ∩ U) ∩ V) :=
    ((P.isOpen_inter_preimage hT).inter hU).inter hV
  refine ⟨P.restrOpen _ hW, ?_, hPc.mono fun w hw ↦ hw.1, hPs.mono fun v hv ↦ hv.1,
    fun w hw ↦ hw.2.1.2, σ, hσ, fun w hw ↦ ⟨hPσ w hw.1, fun j hj ↦ ?_, fun i hi ↦ ?_⟩⟩
  · refine ⟨hxP, ⟨⟨hxP, ?_⟩, hxU⟩, ?_⟩
    · exact mem_iInter₂.2 fun j hj ↦ hP1 j hj
    · exact mem_iInter₂.2 fun i hi ↦ ⟨hxU, lt_of_le_of_ne (hx i) (Ne.symm hi)⟩
  · exact mem_iInter₂.1 hw.2.1.1.2 j hj
  · exact (mem_iInter₂.1 hw.2.2 i hi).2

/-- **Charts adapted to transverse inequalities.** Let `f` be a finite family of functions on a
boundaryless manifold `M` of dimension `n`, `C^m`, `m ≥ 1`, on an open set `U`, and let `x ∈ U` be a
point with `f i x ≥ 0` for every `i`, at which the differentials of the active constraints (those
with `f i x = 0`) are linearly independent. Then there is a chart `e` of `M` around `x` inside `U`
with values in `ℝⁿ`, `C^m` with `C^m` inverse, and an injective placement `σ` of the active
constraints among the coordinates, such that on the source of `e` the coordinate `σ i` is the
constraint `f i`, the other coordinates are positive, and so are the inactive constraints. -/
theorem exists_transverseCutChart [IsManifold I m M] (hm : 1 ≤ m) (hn : finrank ℝ E = n)
    {U : Set M} (hU : IsOpen U) (hf : ∀ i, ContMDiffOn I 𝓘(ℝ) m (f i) U) {x : M} (hxU : x ∈ U)
    (hx : ∀ i, 0 ≤ f i x)
    (hreg : LinearIndependent ℝ fun i : {i // f i x = 0} ↦ mvfderiv I (f i) x) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source ∧
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m e e.source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I m e.symm e.target ∧
      e.source ⊆ U ∧ ∃ σ : {i // f i x = 0} → Fin n, Injective σ ∧ ∀ w ∈ e.source,
        (∀ i, e w (σ i) = f i w) ∧ (∀ j, j ∉ range σ → 0 < e w j) ∧
          ∀ i, f i x ≠ 0 → 0 < f i w := by
  classical
  -- The preferred chart at `x`, read in `E`.
  set φ := (chartAt H x).extendTrans I (Homeomorph.refl E)
  have hφ : ⇑φ = extChartAt I x := OpenPartialHomeomorph.coe_extendTrans_refl _ _
  have hφsymm : ⇑φ.symm = (extChartAt I x).symm :=
    OpenPartialHomeomorph.coe_symm_extendTrans_refl _ _
  have hxφ : x ∈ φ.source := by simp [φ]
  have hφc : ContMDiffOn I 𝓘(ℝ, E) m φ φ.source :=
    OpenPartialHomeomorph.contMDiffOn_extendTrans _ (IsManifold.chart_mem_maximalAtlas x)
      contDiff_id
  have hφs : ContMDiffOn 𝓘(ℝ, E) I m φ.symm φ.target :=
    OpenPartialHomeomorph.contMDiffOn_extendTrans_symm _ (IsManifold.chart_mem_maximalAtlas x)
      contDiff_id
  -- The active constraints, read in the chart.
  have := Fintype.ofFinite ι
  let F : E → {i // f i x = 0} → ℝ := fun v i ↦ f i (φ.symm v)
  have hF : ContDiffOn ℝ m F (φ.target ∩ φ.symm ⁻¹' U) := contDiffOn_pi.2 fun i ↦
    contMDiffOn_iff_contDiffOn.1 ((hf i).comp (hφs.mono inter_subset_left) fun _ hv ↦ hv.2)
  have ha : φ x ∈ φ.target ∩ φ.symm ⁻¹' U := ⟨φ.map_source hxφ, by rwa [mem_preimage,
    φ.left_inv hxφ]⟩
  have hD : HasFDerivAt F (ContinuousLinearMap.pi fun i ↦ mvfderiv I (f i) x) (φ x) := by
    refine hasFDerivAt_pi.2 fun i ↦ ?_
    rw [mvfderiv_eq_fderiv_comp_extChartAt_symm, hφ, hφsymm]
    exact (((hf i).contMDiffAt (hU.mem_nhds hxU)).of_le hm |>.contDiffAt_comp_extChartAt_symm
      |>.differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨Θ, haΘ, hΘ, hΘsymm, σ, hσ, hΘF, hΘ1⟩ := exists_normalForm hF
    (φ.isOpen_inter_preimage_symm hU) ha hm hD (hreg.map' (ContinuousLinearMap.coeLM ℝ)
      (LinearMap.ker_eq_bot.2 ContinuousLinearMap.coe_injective)) hn
  -- The chart `Θ ∘ φ`, in which the active constraints are coordinates.
  refine exists_restr_transverseCutChart hU (fun i ↦ (hf i).continuousOn) hxU hx (P := φ.trans Θ)
    ⟨hxφ, haΘ⟩ ?_ ?_ hσ (fun w hw i ↦ ?_) fun j hj ↦ by simp [hΘ1 j hj]
  · exact (contMDiffOn_iff_contDiffOn.2 hΘ).comp (hφc.mono inter_subset_left) fun _ hw ↦ hw.2
  · exact hφs.comp (contMDiffOn_iff_contDiffOn.2 hΘsymm |>.mono inter_subset_left) fun _ hv ↦ hv.2
  · rw [OpenPartialHomeomorph.coe_trans, comp_apply, hΘF (φ w) hw.2]
    simp [F, φ.left_inv hw.1]

section Atlas

variable [IsManifold I m M] (hm : 1 ≤ m) (hn : finrank ℝ E = n) {U : Set M} (hU : IsOpen U)
  (hf : ∀ i, ContMDiffOn I 𝓘(ℝ) m (f i) U) (hXU : ∀ x, (∀ i, 0 ≤ f i x) → x ∈ U)
  (hreg : ∀ x, (∀ i, 0 ≤ f i x) →
    LinearIndependent ℝ fun i : {i // f i x = 0} ↦ mvfderiv I (f i) x)

/-- The chart of `M` around a point of the cut given by `TauCeti.exists_transverseCutChart`. -/
private noncomputable def ambientChart (x : {x | ∀ i, 0 ≤ f i x}) :
    OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) :=
  Classical.choose
    (exists_transverseCutChart hm hn hU hf (hXU x x.property) x.property (hreg x x.property))

private theorem ambientChart_spec (x : {x | ∀ i, 0 ≤ f i x}) :
    (x : M) ∈ (ambientChart hm hn hU hf hXU hreg x).source ∧
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m (ambientChart hm hn hU hf hXU hreg x)
        (ambientChart hm hn hU hf hXU hreg x).source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I m (ambientChart hm hn hU hf hXU hreg x).symm
        (ambientChart hm hn hU hf hXU hreg x).target ∧
      (ambientChart hm hn hU hf hXU hreg x).source ⊆ U ∧ ∃ σ : {i // f i x = 0} → Fin n,
        Injective σ ∧ ∀ w ∈ (ambientChart hm hn hU hf hXU hreg x).source,
        (∀ i, ambientChart hm hn hU hf hXU hreg x w (σ i) = f i w) ∧
          (∀ j, j ∉ range σ → 0 < ambientChart hm hn hU hf hXU hreg x w j) ∧
            ∀ i, f i x ≠ 0 → 0 < f i w :=
  Classical.choose_spec
    (exists_transverseCutChart hm hn hU hf (hXU x x.property) x.property (hreg x x.property))

/-- On the source of the ambient chart, a point lies in the cut exactly when all its coordinates
are nonnegative. -/
private theorem mem_iff_ambientChart_mem_range (x : {x | ∀ i, 0 ≤ f i x}) :
    ∀ w ∈ (ambientChart hm hn hU hf hXU hreg x).source,
      w ∈ {x | ∀ i, 0 ≤ f i x} ↔ ambientChart hm hn hU hf hXU hreg x w ∈ range (𝓡c n) := by
  obtain ⟨-, -, -, -, σ, -, hσ⟩ := ambientChart_spec hm hn hU hf hXU hreg x
  intro w hw
  obtain ⟨h₁, h₂, h₃⟩ := hσ w hw
  rw [range_modelWithCornersEuclideanQuadrant, mem_ofPred_eq, mem_ofPred_eq]
  refine ⟨fun hw' j ↦ ?_, fun hz i ↦ ?_⟩
  · by_cases hj : j ∈ range σ
    · obtain ⟨i, rfl⟩ := hj
      rw [h₁]
      exact hw' i
    · exact (h₂ j hj).le
  · by_cases hi : f i x = 0
    · rw [← h₁ ⟨i, hi⟩]
      exact hz _
    · exact (h₃ i hi).le

/-- The preferred chart at a point `x` of the domain `{x | ∀ i, 0 ≤ f i x}` cut out by transverse
inequalities, with values in the quadrant `EuclideanQuadrant n`: a chart of `M` adapted to the
constraints active at `x` (`TauCeti.exists_transverseCutChart`), restricted to the cut. -/
noncomputable def transverseCutChartAt (x : {x | ∀ i, 0 ≤ f i x}) :
    OpenPartialHomeomorph {x | ∀ i, 0 ≤ f i x} (EuclideanQuadrant n) :=
  (ambientChart hm hn hU hf hXU hreg x).rangeChart (𝓡c n)
    (mem_iff_ambientChart_mem_range hm hn hU hf hXU hreg x) x

/-- **The coordinates of the preferred chart.** In the preferred chart at `x`, the constraints
active at `x` are coordinates, placed injectively by some `σ`, and the other coordinates are
positive. In particular the coordinates of `x` itself that vanish are exactly those of the active
constraints. -/
theorem exists_transverseCutChartAt_apply (x : {x | ∀ i, 0 ≤ f i x}) :
    ∃ σ : {i // f i x = 0} → Fin n, Injective σ ∧
      ∀ w ∈ (transverseCutChartAt hm hn hU hf hXU hreg x).source,
        (∀ i, (transverseCutChartAt hm hn hU hf hXU hreg x w).val (σ i) = f i w) ∧
          ∀ j, j ∉ range σ → 0 < (transverseCutChartAt hm hn hU hf hXU hreg x w).val j := by
  obtain ⟨-, -, -, -, σ, hσi, hσ⟩ := ambientChart_spec hm hn hU hf hXU hreg x
  refine ⟨σ, hσi, fun w hw ↦ ?_⟩
  rw [transverseCutChartAt, OpenPartialHomeomorph.rangeChart_source] at hw
  have hval : (transverseCutChartAt hm hn hU hf hXU hreg x w).val =
      ambientChart hm hn hU hf hXU hreg x w := by
    simpa [transverseCutChartAt] using OpenPartialHomeomorph.rangeChart_apply (J := 𝓡c n)
      (mem_iff_ambientChart_mem_range hm hn hU hf hXU hreg x) x hw
  rw [hval]
  exact ⟨(hσ w hw).1, (hσ w hw).2.1⟩

/-- A point of the cut lies in the source of its preferred chart. -/
theorem mem_transverseCutChartAt_source (x : {x | ∀ i, 0 ≤ f i x}) :
    x ∈ (transverseCutChartAt hm hn hU hf hXU hreg x).source := by
  rw [transverseCutChartAt, OpenPartialHomeomorph.rangeChart_source]
  exact (ambientChart_spec hm hn hU hf hXU hreg x).1

/-- The atlas of the domain `{x | ∀ i, 0 ≤ f i x}` cut out by finitely many inequalities, `C^m`,
`m ≥ 1`, on an open set containing the domain, whose active differentials are linearly independent
at every point of the domain, modelled on the quadrant `EuclideanQuadrant n`, where `n = dim E`,
with preferred charts `TauCeti.transverseCutChartAt`. -/
@[irreducible]
noncomputable def transverseCutChartedSpace :
    ChartedSpace (EuclideanQuadrant n) {x | ∀ i, 0 ≤ f i x} where
  atlas := range (transverseCutChartAt hm hn hU hf hXU hreg)
  chartAt := transverseCutChartAt hm hn hU hf hXU hreg
  mem_chart_source := mem_transverseCutChartAt_source hm hn hU hf hXU hreg
  chart_mem_atlas := mem_range_self

/-- The installed preferred charts are `TauCeti.transverseCutChartAt`. -/
@[simp]
theorem transverseCutChartedSpace_chartAt (x : {x | ∀ i, 0 ≤ f i x}) :
    @chartAt (EuclideanQuadrant n) _ {x | ∀ i, 0 ≤ f i x} _
        (transverseCutChartedSpace hm hn hU hf hXU hreg) x =
      transverseCutChartAt hm hn hU hf hXU hreg x := by
  unfold transverseCutChartedSpace
  rfl

/-- The installed atlas consists exactly of the preferred charts. -/
@[simp]
theorem transverseCutChartedSpace_atlas :
    @atlas (EuclideanQuadrant n) _ {x | ∀ i, 0 ≤ f i x} _
        (transverseCutChartedSpace hm hn hU hf hXU hreg) =
      range (transverseCutChartAt hm hn hU hf hXU hreg) := by
  unfold transverseCutChartedSpace
  rfl

/-- Every chart of the atlas of the cut is the range restriction of an ambient chart that is `C^m`
with `C^m` inverse. -/
private theorem forall_mem_atlas_transverseCut :
    letI := transverseCutChartedSpace hm hn hU hf hXU hreg
    ∀ e ∈ atlas (EuclideanQuadrant n) {x | ∀ i, 0 ≤ f i x},
      ∃ (e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
        (he' : ∀ w ∈ e'.source, w ∈ {x | ∀ i, 0 ≤ f i x} ↔ e' w ∈ range (𝓡c n))
        (x : {x | ∀ i, 0 ≤ f i x}),
        ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m e' e'.source ∧
          ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I m e'.symm e'.target ∧
            e = e'.rangeChart (𝓡c n) he' x := by
  intro e he
  rw [transverseCutChartedSpace_atlas] at he
  obtain ⟨x, rfl⟩ := he
  have h := ambientChart_spec hm hn hU hf hXU hreg x
  exact ⟨_, mem_iff_ambientChart_mem_range hm hn hU hf hXU hreg x, x, h.2.1, h.2.2.1, rfl⟩

/-- **A domain cut out by transverse inequalities is a manifold with corners.** Let `f` be a finite
family of functions on a boundaryless `C^m` manifold modelled on a space of dimension `n`, `C^m`,
`m ≥ 1`, on an open set containing `{x | ∀ i, 0 ≤ f i x}`, whose active differentials are linearly
independent at every point of this domain. Then this domain is a `C^m` manifold with corners for its
preferred atlas `TauCeti.transverseCutChartedSpace`, modelled on the quadrant
`EuclideanQuadrant n`. -/
theorem isManifold_transverseCut :
    letI := transverseCutChartedSpace hm hn hU hf hXU hreg
    IsManifold (𝓡c n) m {x | ∀ i, 0 ≤ f i x} :=
  letI := transverseCutChartedSpace hm hn hU hf hXU hreg
  isManifold_of_forall_mem_atlas_rangeChart (I := I)
    (forall_mem_atlas_transverseCut hm hn hU hf hXU hreg)

/-- The inclusion into `M` of a domain cut out by transverse `C^m` inequalities is `C^m` for its
preferred atlas. -/
theorem contMDiff_subtypeVal_transverseCut :
    letI := transverseCutChartedSpace hm hn hU hf hXU hreg
    ContMDiff (𝓡c n) I m (Subtype.val : {x | ∀ i, 0 ≤ f i x} → M) :=
  letI := transverseCutChartedSpace hm hn hU hf hXU hreg
  contMDiff_subtypeVal_of_forall_mem_atlas_rangeChart
    (forall_mem_atlas_transverseCut hm hn hU hf hXU hreg)

end Atlas

end TauCeti
