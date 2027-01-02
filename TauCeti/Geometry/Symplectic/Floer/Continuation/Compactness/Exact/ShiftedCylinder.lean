/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Symplectic.Floer.Continuation.ShiftedCylinder.Family
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
import TauCeti.Geometry.Symplectic.Floer.Compactness.Exact
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.CompactOpen
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Compactness of the space of shifted continuation cylinders

Let `ω = dα` be a nondegenerate exact two-form on a manifold `M`, and let `(G, J)` be a homotopy of
Floer data that is constant for `s ≤ -r` and for `s ≥ r`. The space of shifted cylinders
(`TauCeti.SmoothTwoForm.shiftedCylinderSpace`, defined in
`TauCeti.Geometry.Symplectic.Floer.Continuation.ShiftedCylinder`) consists of the pairs `(σ, u)` of
a shift `σ ∈ [-∞, ∞]` and a solution `u`, with values in a set `Q ⊆ M`, of the Floer equation of the
data shifted by `σ`. Translation in `s` is a flow on it.

This file proves that, for compact `Q`, this space is compact. The data shifted by
`σₙ → ±∞` agree with those of the end on larger and larger windows, and exactness excludes bubbles.
Convergence in this space is convergence of the shifts together with pointwise convergence of the
maps, and it implies convergence in `C¹` on compact sets. In particular a cylinder tends to a rest
point of the flow exactly when its shift does and its loops converge pointwise.

## Main results

* `SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.compactSpace_shiftedCylinderSpace`: the space of
  shifted cylinders is compact.
* `isClosedEmbedding_fst_coe_snd_shiftedCylinderSpace`, in the namespace
  `SmoothTwoForm.IsNondegenerate.IsFloerHomotopy`: its topology is that of convergence of
  the shifts and pointwise convergence of the maps.
* `SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.tendstoLocallyUniformlyOn_fderiv_of_tendsto`:
  convergent shifted cylinders converge in `C¹` in the charts of `M`.
* `SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.mem_unstableSet_iff` and
  `SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.mem_stableSet_iff`: a cylinder tends to a rest
  point exactly when its shift does and its loops converge pointwise.
* `SmoothTwoForm.IsNondegenerate.IsFloerHomotopyFamily.exists_subseq_tendsto` and
  `SmoothTwoForm.IsNondegenerate.IsFloerHomotopyFamily.tendstoLocallyUniformlyOn_fderiv_of_tendsto`:
  the first and the third result for shifted cylinders of a family of homotopies, if their
  parameters converge.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps and compactness.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer, 2014,
  Chapter 11, on continuation maps.
-/

public section

open Filter Function Set Topology
open scoped Manifold NNReal

namespace TauCeti

namespace SmoothTwoForm

open Floer

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
  {G : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Q : Set M} {f : M → V} {r : ℝ≥0} {σ : EReal}

/-! ### Compactness for data that converge on bounded windows -/

/-- Convergence of the maps `u n` along `l` on `W` to a map `v` solving the Floer equation of
`(K, J)` there: locally uniformly after `f`, pointwise, and in `C¹` in the charts at points of
`Q`. -/
private structure ConvergesOn (ω : SmoothTwoForm I M) (K : ℝ × ℝ → M → ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M) (f : M → V)
    (u : ℕ → ℝ × ℝ → M) (l : Filter ℕ) (W : Set (ℝ × ℝ)) (v : ℝ × ℝ → M) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v W
  mapsTo : MapsTo v W Q
  tendstoLocallyUniformlyOn : TendstoLocallyUniformlyOn (fun n ↦ f ∘ u n) (f ∘ v) l W
  tendsto : ∀ z ∈ W, Tendsto (fun n ↦ u n z) l (𝓝 (v z))
  tendsto_fderiv : ∀ x ∈ Q, TendstoLocallyUniformlyOn
    (fun n ↦ fderiv ℝ (extChartAt I x ∘ u n)) (fderiv ℝ (extChartAt I x ∘ v)) l
      (W ∩ v ⁻¹' (extChartAt I x).source)
  isComplexLinearMap : ∀ z ∈ W, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
    (ω.perturbedMFDeriv (fun _ _ ↦ 0) K v z).toLinearMap

omit [NormedSpace ℝ V] in
/-- Convergence on an open set only depends on the values of the limit there. -/
private theorem ConvergesOn.congr {K : ℝ × ℝ → M → ℝ} {u : ℕ → ℝ × ℝ → M} {l : Filter ℕ}
    {W : Set (ℝ × ℝ)} {v v' : ℝ × ℝ → M} (h : ConvergesOn ω K J Q f u l W v) (hW : IsOpen W)
    (hv : EqOn v' v W) : ConvergesOn ω K J Q f u l W v' where
  contMDiffOn := h.contMDiffOn.congr hv
  mapsTo := h.mapsTo.congr hv.symm
  tendstoLocallyUniformlyOn := h.tendstoLocallyUniformlyOn.congr_right (hv.symm.comp_left (g := f))
  tendsto z hz := by
    rw [hv hz]
    exact h.tendsto z hz
  tendsto_fderiv x hx := by
    have hS : W ∩ v' ⁻¹' (extChartAt I x).source = W ∩ v ⁻¹' (extChartAt I x).source :=
      hv.inter_preimage_eq _
    rw [hS]
    refine (h.tendsto_fderiv x hx).congr_right fun z hz ↦ ?_
    exact ((hv.symm.comp_left (g := extChartAt I x)).eventuallyEq_of_mem
      (hW.mem_nhds hz.1)).fderiv_eq
  isComplexLinearMap z hz := by
    have hev : v' =ᶠ[𝓝 z] v := hv.eventuallyEq_of_mem (hW.mem_nhds hz)
    have h' := h.isComplexLinearMap z hz
    rw [isComplexLinearMap_perturbedMFDeriv_zero_left_iff] at h' ⊢
    rw [hev.mfderiv_eq, hv hz]
    exact h'

omit [NormedSpace ℝ V] in
/-- Limits on open sets that cover the plane glue. -/
private theorem ConvergesOn.exists_univ [T2Space M] {K : ℝ × ℝ → M → ℝ} {u : ℕ → ℝ × ℝ → M}
    {l : Filter ℕ} [l.NeBot] {W : ℕ → Set (ℝ × ℝ)} (hW : ∀ j, IsOpen (W j))
    (hWU : ⋃ j, W j = univ) {v : ℕ → ℝ × ℝ → M} (h : ∀ j, ConvergesOn ω K J Q f u l (W j) (v j)) :
    ∃ v', ConvergesOn ω K J Q f u l univ v' := by
  choose j hj using fun z ↦ mem_iUnion.1 (hWU ▸ mem_univ z)
  have h' (i : ℕ) : ConvergesOn ω K J Q f u l (W i) fun z ↦ v (j z) z :=
    (h i).congr (hW i) fun z hz ↦
      tendsto_nhds_unique ((h (j z)).tendsto z (hj z)) ((h i).tendsto z hz)
  refine ⟨fun z ↦ v (j z) z, ?_, fun z _ ↦ (h' _).mapsTo (hj z), ?_,
    fun z _ ↦ (h' _).tendsto z (hj z), fun x hx ↦ ?_, fun z _ ↦ (h' _).isComplexLinearMap z (hj z)⟩
  · exact fun z _ ↦ (((h' _).contMDiffOn z (hj z)).contMDiffAt
      ((hW _).mem_nhds (hj z))).contMDiffWithinAt
  · rw [← hWU]
    exact tendstoLocallyUniformlyOn_iUnion hW fun i ↦ (h' i).tendstoLocallyUniformlyOn
  · rw [← hWU, iUnion_inter]
    exact tendstoLocallyUniformlyOn_iUnion (fun i ↦ (h' i).contMDiffOn.continuousOn
      |>.isOpen_inter_preimage (hW i) (isOpen_extChartAt_source x)) fun i ↦
        (h' i).tendsto_fderiv x hx

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **Compactness for data that converge on bounded windows.** Let `p n → p₀` be parameters of a
family `(K, J)` of data. Let `u n` be smooth maps into the compact set `Q`, of period one in `t`,
which on every window `|s| < A` solve the Floer equation of the data at `p n` for `n` large. Then a
subsequence converges in `C¹` on compact sets to a smooth solution of the Floer equation of the
data at `p₀` on the whole cylinder. -/
private theorem IsNondegenerate.exists_subseq_convergesOn (hω : ω.IsNondegenerate)
    (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q) {K : P → ℝ × ℝ → M → ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hK : ContMDiff (𝓘(ℝ, P × (ℝ × ℝ)).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (uncurry K)))
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β (uncurry J))
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ p z x, (hω.symplecticFormAt x).Tames (J p z x))
    (hf : ContMDiff I 𝓘(ℝ, V) 1 f) (hf_inj : InjOn f Q) {p : ℕ → P} {p₀ : P}
    (hp : Tendsto p atTop (𝓝 p₀)) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n))
    (hper : ∀ n s t, u n (s, t + 1) = u n (s, t)) (huQ : ∀ n z, u n z ∈ Q)
    (hfl : ∀ A : ℝ, ∀ᶠ n in atTop, ∀ z : ℝ × ℝ, |z.1| < A →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p n) z (u n z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (K (p n)) (u n) z).toLinearMap) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M), StrictMono φ ∧ ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v ∧
      (∀ s t, v (s, t + 1) = v (s, t)) ∧
        ConvergesOn ω (K p₀) (J p₀) Q f (u ∘ φ) atTop univ v := by
  let W (j : ℕ) : Set (ℝ × ℝ) := {z | |z.1| < j}
  have hW (j : ℕ) : IsOpen (W j) := isOpen_lt (by fun_prop) continuous_const
  have hWU : ⋃ j, W j = univ := eq_univ_of_forall fun z ↦ mem_iUnion.2 (exists_nat_gt |z.1|)
  have hX (β : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := ⊤) (U := univ)
    (fun q _ x ↦ hK (q, x)) β
  have h0 (β : M) : ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt β
      (uncurry fun (_ : P) (_ : ℝ × ℝ) _ ↦ 0)) (univ ×ˢ (extChartAt I β).target) :=
    contDiffOn_hamiltonianVectorFieldInChartAt_zero ω β
  have hJp (q : P) (β : M) := Floer.contDiffOn_almostComplexInChartAt_of_uncurry (p := q)
    (S := univ ×ˢ (extChartAt I β).target) (hJ β) fun _ hz ↦ ⟨mem_univ _, hz.2⟩
  -- A subsequence converges on every window, and the limits glue.
  obtain ⟨φ, hφ, hφv⟩ := TauCeti.extraction_forall_of_antitone
    (P := fun j l ↦ ∃ v, ConvergesOn ω (K p₀) (J p₀) Q f u l (W j) v)
    (fun j l l' hl ⟨v, hv⟩ ↦ ⟨v, hv.contMDiffOn, hv.mapsTo,
      hv.tendstoLocallyUniformlyOn.mono' hl subset_rfl,
      fun z hz ↦ (hv.tendsto z hz).mono_left hl,
      fun x hx ↦ (hv.tendsto_fderiv x hx).mono' hl subset_rfl, hv.isComplexLinearMap⟩)
    fun j ψ hψ ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hψ.tendsto_atTop.eventually (hfl j))
      obtain ⟨θ, v, hθ, hv, hvQ, hconv, hlim, hd, hvfl, -⟩ :=
        hω.exists_tendstoLocallyUniformlyOn_comp_subseq_of_mextDeriv_eq_parametric hα hQ isOpen_univ
          (hW j) hp.isCompact_insert_range (subset_univ _) (Ksp := fun _ _ _ ↦ 0) (Ktp := K)
          (fun β ↦ (hJ β).of_le (by simp)) h0 (fun β ↦ (hX β).of_le (by simp))
          (fun q _ ↦ hJt q.1 q.2)
          (fun q _ z _ ↦ Floer.exists_smoothAlmostComplexStructure_apply_eq (hJp q) z) hf hf_inj
          (p := fun n ↦ p (ψ (n + N))) (fun n ↦ mem_insert_of_mem _ (mem_range_self _))
          (hp.comp (hψ.tendsto_atTop.comp (tendsto_add_atTop_nat N)))
          (u := fun n ↦ u (ψ (n + N))) (fun n ↦ (hu _).contMDiffOn) (fun n z _ ↦ huQ _ z)
          fun n z hz ↦ hN _ (Nat.le_add_left N n) z hz
      exact ⟨fun n ↦ θ n + N, fun m n hmn ↦ Nat.add_lt_add_right (hθ hmn) N,
        v, hv, hvQ, hconv, hlim, hd, hvfl⟩
  choose v hv using hφv
  obtain ⟨v', hv'⟩ := ConvergesOn.exists_univ hW hWU hv
  have hφt : Tendsto φ atTop (map φ atTop) := tendsto_map
  refine ⟨φ, v', hφ, ?_, fun s t ↦ ?_, hv'.contMDiffOn, hv'.mapsTo,
    hv'.tendstoLocallyUniformlyOn.comp_tendsto hφt, fun z hz ↦ (hv'.tendsto z hz).comp hφt,
    fun x hx ↦ (hv'.tendsto_fderiv x hx).comp_tendsto hφt, hv'.isComplexLinearMap⟩
  · rw [← contMDiffOn_univ]
    exact ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv isOpen_univ (hJp p₀)
      (fun β ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω β)
      (fun β ↦ contDiffOn_hamiltonianVectorFieldInChartAt_of_uncurry (hX β)
        fun _ hz ↦ ⟨mem_univ _, hz.2⟩) hv'.contMDiffOn hv'.isComplexLinearMap
  · refine tendsto_nhds_unique (hv'.tendsto (s, t + 1) (mem_univ _)) ?_
    simpa only [hper] using hv'.tendsto (s, t) (mem_univ _)

/-! ### Compactness for families -/

namespace IsNondegenerate.IsFloerHomotopyFamily

variable {hω : ω.IsNondegenerate} {G : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {p : ℕ → P} {p₀ : P}

/-- Convergence of pairs of a shift and a map, with convergence of the maps in `C¹` in the charts at
points of `Q`. -/
private def TendstoC1 (I : ModelWithCorners ℝ E H) (Q : Set M) (x : ℕ → EReal × C(ℝ × ℝ, M))
    (y : EReal × C(ℝ × ℝ, M)) : Prop :=
  Tendsto x atTop (𝓝 y) ∧ ∀ q ∈ Q, TendstoLocallyUniformlyOn
    (fun n ↦ fderiv ℝ (extChartAt I q ∘ (x n).2)) (fderiv ℝ (extChartAt I q ∘ y.2)) atTop
      (y.2 ⁻¹' (extChartAt I q).source)

/-- If the shifts of a sequence of cylinders converge to `σ`, and their data agree on larger and
larger windows with the data of the same parameters shifted by `σ`, then a subsequence converges in
`C¹`. -/
private theorem exists_subseq_of_eventually (h : hω.IsFloerHomotopyFamily r G J)
    (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q) (hp : Tendsto p atTop (𝓝 p₀))
    {x : ℕ → EReal × C(ℝ × ℝ, M)} (hxS : ∀ n, x n ∈ shiftedCylinderSpace ω r (G (p n)) (J (p n)) Q)
    (hσ : Tendsto (fun n ↦ (x n).1) atTop (𝓝 σ))
    (hx : ∀ A : ℝ, ∀ᶠ n in atTop, ∀ z : ℝ × ℝ, |z.1| < A →
      (fun q ↦ G q (shiftPoint r (x n).1 z)) = (fun q ↦ G q (shiftPoint r σ z)) ∧
        (fun q ↦ J q (shiftPoint r (x n).1 z)) = fun q ↦ J q (shiftPoint r σ z)) :
    ∃ (φ : ℕ → ℕ) (y : EReal × C(ℝ × ℝ, M)), StrictMono φ ∧
      y ∈ shiftedCylinderSpace ω r (G p₀) (J p₀) Q ∧ TendstoC1 I Q (x ∘ φ) y := by
  obtain ⟨n, f, hf, hf_inj, -⟩ :=
    hQ.exists_contMDiff_injOn_injective_mfderiv_euclidean (I := I)
  replace hf := hf.of_le (m := 1) (by simp)
  have hxS (n : ℕ) := mem_shiftedCylinderSpace.1 (hxS n)
  obtain ⟨φ, v, hφ, hv, hvper, hvc⟩ := hω.exists_subseq_convergesOn hα
    hQ (h.contMDiff_shiftPoint σ) (h.contDiffOn_shiftPoint σ) (fun q z ↦ h.tames q _) hf hf_inj hp
    (u := fun n ↦ (x n).2) (fun n ↦ (hxS n).contMDiff) (fun n ↦ (hxS n).apply_add_one)
    (fun n ↦ (hxS n).mem) fun A ↦ by
      filter_upwards [hx A] with n hn z hz
      have hfl := (hxS n).isComplexLinearMap z
      rw [isComplexLinearMap_perturbedMFDeriv_zero_left_iff, congrFun (hn z hz).1 (p n),
        congrFun (hn z hz).2 (p n)] at hfl
      exact isComplexLinearMap_perturbedMFDeriv_zero_left_iff.2 hfl
  refine ⟨φ, (σ, ⟨v, hv.continuous⟩), hφ, mem_shiftedCylinderSpace.2 ⟨hv, hvper,
    fun z ↦ hvc.mapsTo (mem_univ z), fun z ↦ hvc.isComplexLinearMap z (mem_univ z)⟩,
    (hσ.comp hφ.tendsto_atTop).prodMk_nhds ?_, fun q hq ↦ ?_⟩
  · -- The maps converge in the compact-open topology, since they do after `f`.
    let S : Set C(ℝ × ℝ, M) := {u | ∀ z, u z ∈ Q}
    have hS := ContinuousMap.isInducing_postcomp_of_injOn hQ (e := ⟨f, hf.continuous⟩) hf_inj
      (S := S) fun _ hu ↦ hu
    exact (continuous_subtypeVal.tendsto _).comp ((hS.tendsto_nhds_iff
      (f := fun n ↦ (⟨(x (φ n)).2, (hxS (φ n)).mem⟩ : S))
      (y := ⟨⟨v, hv.continuous⟩, fun z ↦ hvc.mapsTo (mem_univ z)⟩)).2
        (ContinuousMap.tendsto_of_tendstoLocallyUniformly
          (tendstoLocallyUniformlyOn_univ.1 hvc.tendstoLocallyUniformlyOn)))
  · have hd := hvc.tendsto_fderiv q hq
    rw [univ_inter] at hd
    exact hd

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- Convergence in `C¹` is preserved by translations along converging shifts. -/
private theorem TendstoC1.translationFlow {x : ℕ → EReal × C(ℝ × ℝ, M)} {y : EReal × C(ℝ × ℝ, M)}
    (hy : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 y.2) (h : TendstoC1 I Q x y) {o : ℕ → ℝ} {o₀ : ℝ}
    (ho : Tendsto o atTop (𝓝 o₀)) :
    TendstoC1 I Q
      (fun n ↦ EReal.translationFlow.prod (translationFlow ((1, 0) : ℝ × ℝ)) (o n) (x n))
      (EReal.translationFlow.prod (translationFlow ((1, 0) : ℝ × ℝ)) o₀ y) := by
  refine ⟨(((EReal.translationFlow.prod (TauCeti.translationFlow ((1, 0) : ℝ × ℝ))).continuous
    continuous_fst continuous_snd).tendsto (o₀, y)).comp (ho.prodMk_nhds h.1), fun q hq ↦ ?_⟩
  have hcoe (c : ℝ) (w : EReal × C(ℝ × ℝ, M)) : fderiv ℝ (extChartAt I q ∘
      (EReal.translationFlow.prod (TauCeti.translationFlow ((1, 0) : ℝ × ℝ)) c w).2) =
        fun z ↦ fderiv ℝ (extChartAt I q ∘ w.2) (z + (c, 0)) := by
    ext1 z
    rw [← fderiv_comp_add_right]
    congr 1
    ext1 z
    simp
  have hS := (isOpen_extChartAt_source (I := I) q).preimage y.2.continuous
  have hcont : ContinuousOn (fderiv ℝ (extChartAt I q ∘ y.2))
      (y.2 ⁻¹' (extChartAt I q).source) := by
    refine ContDiffOn.continuousOn_fderiv_of_isOpen (n := 1) ?_ hS le_rfl
    exact contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (n := 1)).comp
      hy.contMDiffOn fun z hz ↦ by simpa only [extChartAt_source] using hz)
  simp only [hcoe]
  refine (h.2 q hq).comp_of_tendsto hS hcont ((isOpen_extChartAt_source (I := I) q).preimage
    (EReal.translationFlow.prod (TauCeti.translationFlow ((1, 0) : ℝ × ℝ)) o₀ y).2.continuous)
    (g := fun n z ↦ z + (o n, 0)) (g₀ := fun z ↦ z + (o₀, 0)) (by fun_prop)
    (fun z hz ↦ by simpa using hz) fun z _ ↦ ?_
  exact tendsto_snd.add ((ho.comp tendsto_fst).prodMk_nhds tendsto_const_nhds)

/-- **Compactness of families of shifted cylinders, in `C¹`.** Let `x n` be shifted cylinders, with
values in the compact set `Q`, for the data of parameters `p n → p₀` of a family of homotopies. Then
a subsequence converges to a shifted cylinder for the data at `p₀`, and its maps converge in `C¹` on
compact sets, in the charts of `M` at the points of `Q`. -/
theorem exists_subseq_tendsto (h : hω.IsFloerHomotopyFamily r G J) (hα : mextDeriv α.val = ω.val)
    (hQ : IsCompact Q) (hp : Tendsto p atTop (𝓝 p₀)) {x : ℕ → EReal × C(ℝ × ℝ, M)}
    (hx : ∀ n, x n ∈ shiftedCylinderSpace ω r (G (p n)) (J (p n)) Q) :
    ∃ (φ : ℕ → ℕ) (y : EReal × C(ℝ × ℝ, M)), StrictMono φ ∧
      y ∈ shiftedCylinderSpace ω r (G p₀) (J p₀) Q ∧ Tendsto (x ∘ φ) atTop (𝓝 y) ∧
        ∀ q ∈ Q, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I q ∘ (x (φ n)).2))
          (fderiv ℝ (extChartAt I q ∘ y.2)) atTop (y.2 ⁻¹' (extChartAt I q).source) := by
  obtain ⟨σ, ψ, hψ, hσ⟩ := CompactSpace.tendsto_subseq fun n ↦ (x n).1
  by_cases hend : σ = ⊥ ∨ σ = ⊤
  · -- Near an infinite shift the data are those of the end on larger and larger windows.
    obtain ⟨φ, y, hφ, hyS, hy⟩ := h.exists_subseq_of_eventually hα hQ (hp.comp hψ.tendsto_atTop)
      (x := x ∘ ψ) (fun n ↦ hx (ψ n)) hσ fun A ↦
        ((eventually_apply_shiftPoint_eq (D := fun z q ↦ G q z)
          (fun s t ↦ funext fun q ↦ h.hamiltonian_clamp q s t) hσ hend A).and
        (eventually_apply_shiftPoint_eq (D := fun z q ↦ J q z)
          (fun s t ↦ funext fun q ↦ h.almostComplex_clamp q s t) hσ hend A)).mono
            fun n hn z hz ↦ ⟨hn.1 z hz, hn.2 z hz⟩
    exact ⟨ψ ∘ φ, y, hψ.comp hφ, hyS, hy⟩
  · -- Near a finite shift, translate back to solutions at the shift `0`.
    rw [not_or] at hend
    lift σ to ℝ using ⟨hend.2, hend.1⟩
    let o (n : ℕ) : ℝ := (x (ψ n)).1.toReal
    have ho : Tendsto o atTop (𝓝 σ) := (EReal.tendsto_toReal hend.2 hend.1).comp hσ
    let Φ := EReal.translationFlow.prod (translationFlow (X := M) ((1, 0) : ℝ × ℝ))
    let w (n : ℕ) := Φ (-o n) (x (ψ n))
    have hw : ∀ᶠ n in atTop, (w n).1 = (0 : ℝ) := by
      filter_upwards [hσ.eventually_ne hend.1, hσ.eventually_ne hend.2] with n h₁ h₂
      have hn : (o n : EReal) = (x (ψ n)).1 := EReal.coe_toReal h₂ h₁
      simp only [w, Φ, Flow.prod_apply, EReal.translationFlow_apply]
      rw [← hn, ← EReal.coe_add, add_neg_cancel]
    obtain ⟨φ, y, hφ, hyS, hy⟩ := h.exists_subseq_of_eventually hα hQ (hp.comp hψ.tendsto_atTop)
      (x := w) (fun n ↦ isInvariant_shiftedCylinderSpace (-o n) (hx (ψ n)))
      (tendsto_const_nhds.congr' (hw.mono fun _ hn ↦ hn.symm)) fun A ↦
        hw.mono fun n hn z _ ↦ by simp only [hn, and_self]
    have hlim := hy.translationFlow
      ((mem_shiftedCylinderSpace.1 hyS).contMDiff.of_le (by simp)) (ho.comp hφ.tendsto_atTop)
    have hback (n : ℕ) : Φ (o (φ n)) (w (φ n)) = x (ψ (φ n)) := by simp [w, Flow.map_apply_map_neg]
    simp only [comp_apply] at hlim
    refine ⟨ψ ∘ φ, Φ σ y, hψ.comp hφ, isInvariant_shiftedCylinderSpace σ hyS, ?_⟩
    simpa only [TendstoC1, Φ, comp_def, hback] using hlim

/-- **Convergent shifted cylinders of a family converge in `C¹`** on compact sets, in the charts of
`M` at points of `Q`, if their parameters converge. -/
theorem tendstoLocallyUniformlyOn_fderiv_of_tendsto (h : hω.IsFloerHomotopyFamily r G J)
    (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q) (hp : Tendsto p atTop (𝓝 p₀))
    {x : ℕ → EReal × C(ℝ × ℝ, M)} {y : EReal × C(ℝ × ℝ, M)}
    (hx : ∀ n, x n ∈ shiftedCylinderSpace ω r (G (p n)) (J (p n)) Q)
    (hxy : Tendsto x atTop (𝓝 y)) {q : M} (hq : q ∈ Q) :
    TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I q ∘ (x n).2))
      (fderiv ℝ (extChartAt I q ∘ y.2)) atTop (y.2 ⁻¹' (extChartAt I q).source) := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_subseq
    ((isOpen_extChartAt_source q).preimage y.2.continuous).isLocallyClosed fun ψ hψ ↦ ?_
  obtain ⟨φ, y', hφ, -, hy', hd⟩ := h.exists_subseq_tendsto hα hQ (hp.comp hψ.tendsto_atTop)
    (x := x ∘ ψ) fun n ↦ hx (ψ n)
  obtain rfl := tendsto_nhds_unique hy' ((hxy.comp hψ.tendsto_atTop).comp hφ.tendsto_atTop)
  exact ⟨φ, hφ, hd q hq⟩

end IsNondegenerate.IsFloerHomotopyFamily

/-! ### Compactness of the space of shifted cylinders -/

namespace IsNondegenerate.IsFloerHomotopy

variable {hω : ω.IsNondegenerate}

variable (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)

include hα hQ in
/-- **The space of shifted cylinders with values in a compact set `Q` is compact.** The data shifted
by `σₙ → ±∞` converge on bounded windows to those of the end, and no bubbles appear since the form
is exact. -/
theorem compactSpace_shiftedCylinderSpace (h : hω.IsFloerHomotopy r G J) :
    CompactSpace (shiftedCylinderSpace ω r G J Q) := by
  have := metrizableSpace_shiftedCylinderSpace (ω := ω) (r := r) (G := G) (J := J) hQ
  refine compactSpace_iff_seqCompactSpace.2 ⟨fun x _ ↦ ?_⟩
  -- A homotopy is a constant family.
  obtain ⟨φ, y, hφ, hyS, hy, -⟩ := (h.isFloerHomotopyFamily (P := Unit)).exists_subseq_tendsto hα
    hQ (p := fun _ ↦ ()) tendsto_const_nhds (x := fun n ↦ (x n).val) fun n ↦ (x n).property
  exact ⟨⟨y, hyS⟩, mem_univ _, φ, hφ, tendsto_subtype_rng.2 hy⟩

include hα hQ in
/-- **The topology of the space of shifted cylinders** with values in a compact set `Q` is that of
convergence of the shifts and pointwise convergence of the maps. -/
theorem isClosedEmbedding_fst_coe_snd_shiftedCylinderSpace (h : hω.IsFloerHomotopy r G J) :
    IsClosedEmbedding fun x : shiftedCylinderSpace ω r G J Q ↦ (x.val.1, ⇑x.val.2) := by
  have := h.compactSpace_shiftedCylinderSpace hα hQ
  refine Continuous.isClosedEmbedding ?_ fun x y hxy ↦ ?_
  · exact (continuous_fst.comp continuous_subtypeVal).prodMk
      (continuous_pi fun z ↦ (continuous_eval_const z).comp
        (continuous_snd.comp continuous_subtypeVal))
  · obtain ⟨hσ, hu⟩ := Prod.ext_iff.1 hxy
    exact shiftedCylinderSpace_ext hσ (congrFun hu)

include hα hQ in
/-- **Convergence in the space of shifted cylinders** is convergence of the shifts and pointwise
convergence of the maps. -/
theorem tendsto_shiftedCylinderSpace_iff (h : hω.IsFloerHomotopy r G J) {ι : Type*} {l : Filter ι}
    {x : ι → shiftedCylinderSpace ω r G J Q} {y : shiftedCylinderSpace ω r G J Q} :
    Tendsto x l (𝓝 y) ↔ Tendsto (fun i ↦ (x i).val.1) l (𝓝 y.val.1) ∧
      ∀ z, Tendsto (fun i ↦ (x i).val.2 z) l (𝓝 (y.val.2 z)) := by
  rw [(h.isClosedEmbedding_fst_coe_snd_shiftedCylinderSpace hα hQ).isInducing.tendsto_nhds_iff,
    nhds_prod_eq, tendsto_prod_iff', tendsto_pi_nhds]
  rfl

include hα hQ in
/-- **Convergent shifted cylinders converge in `C¹`** on compact sets, in the charts of `M` at
points of `Q`. -/
theorem tendstoLocallyUniformlyOn_fderiv_of_tendsto (h : hω.IsFloerHomotopy r G J)
    {x : ℕ → shiftedCylinderSpace ω r G J Q} {y : shiftedCylinderSpace ω r G J Q}
    (hx : Tendsto x atTop (𝓝 y)) {p : M} (hp : p ∈ Q) :
    TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I p ∘ (x n).val.2))
      (fderiv ℝ (extChartAt I p ∘ y.val.2)) atTop (y.val.2 ⁻¹' (extChartAt I p).source) :=
  (h.isFloerHomotopyFamily (P := Unit)).tendstoLocallyUniformlyOn_fderiv_of_tendsto hα hQ
    (p := fun _ ↦ ()) tendsto_const_nhds (fun n ↦ (x n).property) (tendsto_subtype_rng.1 hx) hp

/-! ### Convergence to a rest point -/

/-- The translates of `x` converge to a rest point along `atBot` or `atTop` exactly when their
shifts converge and the loops of `x` converge pointwise. -/
private theorem tendsto_shiftedCylinderFlow_iff (h : hω.IsFloerHomotopy r G J)
    (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q) {l : Filter ℝ}
    (hl : ∀ a, Tendsto (a + ·) l l) {x y : shiftedCylinderSpace ω r G J Q}
    (hy : ∀ c, shiftedCylinderFlow ω r G J Q c y = y) :
    Tendsto (fun c ↦ shiftedCylinderFlow ω r G J Q c x) l (𝓝 y) ↔
      Tendsto (fun c : ℝ ↦ x.val.1 + c) l (𝓝 y.val.1) ∧
        ∀ t, Tendsto (fun s ↦ x.val.2 (s, t)) l (𝓝 (y.val.2 (0, t))) := by
  rw [h.tendsto_shiftedCylinderSpace_iff hα hQ]
  simp only [fst_shiftedCylinderFlow, snd_shiftedCylinderFlow_apply]
  refine and_congr_right fun _ ↦ ⟨fun hx t ↦ by simpa using hx (0, t), fun hx z ↦ ?_⟩
  rw [show y.val.2 z = y.val.2 (0, z.2) from (forall_shiftedCylinderFlow_eq_iff.1 hy).2 z.1 z.2]
  exact ((hx z.2).comp (hl z.1)).congr fun c ↦ by simp [Prod.add_def]

/-- **Convergence to a rest point in backward time.** A shifted cylinder lies in the unstable set of
a rest point `y` exactly when its shift tends to that of `y` in backward time and its loops
`x(s, ·)` converge pointwise to the loop of `y` as `s → -∞`. -/
theorem mem_unstableSet_iff (h : hω.IsFloerHomotopy r G J) (hα : mextDeriv α.val = ω.val)
    (hQ : IsCompact Q) {x y : shiftedCylinderSpace ω r G J Q}
    (hy : ∀ c, shiftedCylinderFlow ω r G J Q c y = y) :
    x ∈ (shiftedCylinderFlow ω r G J Q).unstableSet y ↔
      Tendsto (fun c : ℝ ↦ x.val.1 + c) atBot (𝓝 y.val.1) ∧
        ∀ t, Tendsto (fun s ↦ x.val.2 (s, t)) atBot (𝓝 (y.val.2 (0, t))) :=
  Flow.mem_unstableSet.trans <| h.tendsto_shiftedCylinderFlow_iff hα hQ
    (fun a ↦ tendsto_atBot_add_const_left _ a tendsto_id) hy

/-- **Convergence to a rest point in forward time.** A shifted cylinder lies in the stable set of a
rest point `y` exactly when its shift tends to that of `y` in forward time and its loops `x(s, ·)`
converge pointwise to the loop of `y` as `s → ∞`. -/
theorem mem_stableSet_iff (h : hω.IsFloerHomotopy r G J) (hα : mextDeriv α.val = ω.val)
    (hQ : IsCompact Q) {x y : shiftedCylinderSpace ω r G J Q}
    (hy : ∀ c, shiftedCylinderFlow ω r G J Q c y = y) :
    x ∈ (shiftedCylinderFlow ω r G J Q).stableSet y ↔
      Tendsto (fun c : ℝ ↦ x.val.1 + c) atTop (𝓝 y.val.1) ∧
        ∀ t, Tendsto (fun s ↦ x.val.2 (s, t)) atTop (𝓝 (y.val.2 (0, t))) :=
  Flow.mem_stableSet.trans <| h.tendsto_shiftedCylinderFlow_iff hα hQ
    (fun a ↦ tendsto_atTop_add_const_left _ a tendsto_id) hy

end IsNondegenerate.IsFloerHomotopy

end SmoothTwoForm

end TauCeti
