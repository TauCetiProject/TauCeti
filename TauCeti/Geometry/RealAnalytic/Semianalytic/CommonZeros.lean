/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAnalytic.Semianalytic.Dimension
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Geometry.Manifold.AnalyticSubmanifold.Maps
import TauCeti.Geometry.RealAnalytic.Semianalytic.Decomposition

/-!
# Local finite determination of common analytic zeros

A family of real analytic maps on a common neighbourhood in a finite-dimensional space has
the same zero set there, after shrinking, as a finite subfamily. In particular the common
zero set is semianalytic at the centre. The neighbourhood works for all equations at once;
an implication between germs for each individual equation would not suffice.

We use `TauCeti.exists_isAnalyticSubmanifold_partition_subset_or_disjoint` and induction on
local analytic dimension. On each connected piece either all the equations hold or a single
equation cuts the dimension down: by the identity theorem its nonzero locus is dense, so the
zero locus lies in the lower-dimensional part of the closure of that nonzero locus.

An application is the incidence set of singular directions in S. Łojasiewicz,
*Triangulation of semi-analytic sets* (1964), §2, Lemma 3. The equations there are directional
derivatives of all orders, analytic on one common neighbourhood of the point and direction.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {ι : Type*}

section Coordinates

variable {n : ℕ} {x : Fin n → ℝ}

/-- On a preconnected analytic submanifold a nontrivial analytic equation cuts the local
analytic dimension down, even at a point in the closure outside the submanifold, provided
the submanifold and the zero set are semianalytic there. -/
theorem SemianalyticAt.analyticDimAt_inter_setOf_eq_zero_lt {C : Set (Fin n → ℝ)}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ} {f : (Fin n → ℝ) → F}
    (hC : SemianalyticAt C x) (hx : x ∈ closure C) (hc : IsPreconnected C)
    (hf : AnalyticOnSubmanifold d f C) (hzero : SemianalyticAt {y | f y = 0} x)
    (hne : ¬ EqOn f 0 C) : analyticDimAt (C ∩ {y | f y = 0}) x < analyticDimAt C x := by
  have hd : C ⊆ closure (C \ {y | f y = 0}) := by
    intro y hy
    have h : ¬ ∀ᶠ z in 𝓝[C] y, f z = 0 := fun he ↦ hne <|
      hf.eqOn_of_preconnected_of_eventuallyEq (analyticOnSubmanifold_iff_contDiffOn.mpr
        ⟨contDiffOn_const, hf.isAnalyticSubmanifold⟩) hc hy he
    rw [mem_closure_iff_frequently]
    exact (frequently_nhdsWithin_iff.mp (not_eventually.mp h)).mono fun _ hz ↦ hz.symm
  have hdrop := (hC.sdiff hzero).analyticDimAt_closure_diff_lt
    (closure_minimal hd isClosed_closure hx)
  refine lt_of_le_of_lt (analyticDimAt_mono ?_) (hdrop.trans_le (analyticDimAt_mono sdiff_subset))
  exact fun _ hy ↦ ⟨hd hy.1, fun h ↦ h.2 hy.2⟩

/-- Select equations on the successive traces of a semianalytic germ. -/
private theorem finite_equations_on_germ {f : ι → (Fin n → ℝ) → ℝ} {U S : Set (Fin n → ℝ)}
    (hU : U ∈ 𝓝 x) (hf : ∀ i, AnalyticOnNhd ℝ (f i) U) (hS : SemianalyticAt S x) :
    ∃ I : Set ι, I.Finite ∧ ∀ᶠ y in 𝓝 x, y ∈ S → (∀ i ∈ I, f i y = 0) → ∀ i, f i y = 0 := by
  induction S using (InvImage.wf (fun A ↦ analyticDimAt A x) wellFounded_lt).induction with
  | h S ih =>
    obtain ⟨V, 𝒞, hVo, hxV, hVU, -, hfin, -, hcov, hcl, hcell, -⟩ :=
      exists_isAnalyticSubmanifold_partition_subset_or_disjoint (fun _ : Unit ↦ hS) hU
    have step (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒞) :
        ∃ I : Set ι, I.Finite ∧ ∀ᶠ y in 𝓝 x, y ∈ C → y ∈ S →
          (∀ i ∈ I, f i y = 0) → ∀ i, f i y = 0 := by
      obtain ⟨hc, hsa, ⟨d, -, hd⟩, hCS⟩ := hcell C hC
      rcases hCS () with hsub | hdis
      · by_cases hall : ∀ i, EqOn (f i) 0 C
        · exact ⟨∅, finite_empty, Eventually.of_forall fun _ hy _ _ i ↦ hall i hy⟩
        obtain ⟨i, hi⟩ := not_forall.mp hall
        have hzero := (hf i x (mem_of_mem_nhds hU)).semianalyticAt_setOf_eq_zero
        have hCU : C ⊆ U := (hcov ▸ subset_sUnion_of_mem hC).trans hVU
        have hlt := (hsa.semianalyticAt x).analyticDimAt_inter_setOf_eq_zero_lt (hcl C hC)
          hc.isPreconnected (((hf i).mono hCU).analyticOnSubmanifold hd) hzero hi
        obtain ⟨I, hI, he⟩ := ih _ (hlt.trans_le (analyticDimAt_mono hsub))
          ((hsa.semianalyticAt x).inter hzero)
        refine ⟨insert i I, hI.insert i, he.mono fun y hy hyC _ h ↦ ?_⟩
        exact hy ⟨hyC, h i (mem_insert _ _)⟩ fun j hj ↦ h j (mem_insert_of_mem _ hj)
      · exact ⟨∅, finite_empty, Eventually.of_forall fun _ hy hs ↦
          (disjoint_left.mp hdis hy hs).elim⟩
    choose! I hI he using step
    refine ⟨⋃ C ∈ 𝒞, I C, hfin.biUnion hI, ?_⟩
    filter_upwards [hVo.mem_nhds hxV, hfin.eventually_all.mpr he] with y hy hey
    obtain ⟨C, hC, hyC⟩ := mem_sUnion.mp (hcov.symm ▸ hy)
    exact fun hs h ↦ hey C hC hyC hs fun i hi ↦ h i (mem_iUnion₂.mpr ⟨C, hC, hi⟩)

end Coordinates

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ι → E → F} {U : Set E} {x : E}

/-- Pass to real coordinates in the source and scalar equations in the target. -/
private theorem finite_dual_equations (hU : U ∈ 𝓝 x) (hf : ∀ i, AnalyticOnNhd ℝ (f i) U) :
    ∃ I : Set (ι × StrongDual ℝ F), I.Finite ∧
      ∀ᶠ y in 𝓝 x, (∀ i, f i y = 0) ↔ ∀ p ∈ I, p.2 (f p.1 y) = 0 := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let g := fun (p : ι × StrongDual ℝ F) ↦ p.2 ∘ f p.1 ∘ e.symm
  have hg (p) : AnalyticOnNhd ℝ (g p) (e.symm ⁻¹' U) := fun z hz ↦
    (p.2.analyticAt _).comp ((hf p.1 _ hz).comp (e.symm.analyticAt z))
  have hV : e.symm ⁻¹' U ∈ 𝓝 (e x) := e.symm.continuous.continuousAt.preimage_mem_nhds
    (by simpa using hU)
  obtain ⟨I, hI, he⟩ := finite_equations_on_germ hV hg semianalyticAt_univ
  refine ⟨I, hI, ?_⟩
  filter_upwards [(e.continuous.tendsto x).eventually he] with y hy
  simp only [g, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at hy
  exact ⟨fun h p _ ↦ by rw [h, map_zero], fun h i ↦
    SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun L ↦ hy (mem_univ _) h (i, L)⟩

/-- A family of analytic equations on a common neighbourhood in a finite-dimensional real
space is locally equivalent to a finite subsystem. The index type is arbitrary and the
normed target space need not be finite-dimensional. -/
theorem exists_finite_forall_eq_zero_iff_of_analyticOnNhd (hU : U ∈ 𝓝 x)
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) U) :
    ∃ I : Set ι, I.Finite ∧ ∀ᶠ y in 𝓝 x, (∀ i, f i y = 0) ↔ ∀ i ∈ I, f i y = 0 := by
  obtain ⟨I, hI, he⟩ := finite_dual_equations hU hf
  refine ⟨Prod.fst '' I, hI.image _, he.mono fun y hy ↦ ⟨fun h i _ ↦ h i, fun h ↦ ?_⟩⟩
  exact hy.mpr fun p hp ↦ by rw [h p.1 (mem_image_of_mem _ hp), map_zero]

/-- The common zero set of an arbitrary family of maps analytic on one neighbourhood is
semianalytic at its centre. -/
theorem semianalyticAt_setOf_forall_eq_zero (hU : U ∈ 𝓝 x) (hf : ∀ i, AnalyticOnNhd ℝ (f i) U) :
    SemianalyticAt {y | ∀ i, f i y = 0} x := by
  obtain ⟨I, hI, he⟩ := finite_dual_equations hU hf
  have h : SemianalyticAt (⋂ p ∈ I, {y | p.2 (f p.1 y) = 0}) x :=
    .biInter hI fun p _ ↦ ((p.2.analyticAt _).comp
      (hf p.1 x (mem_of_mem_nhds hU))).semianalyticAt_setOf_eq_zero
  apply h.congr
  filter_upwards [he] with y hy
  simp [hy]

end TauCeti
