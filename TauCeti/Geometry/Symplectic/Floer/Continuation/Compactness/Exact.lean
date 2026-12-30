/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Exact
public import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Dynamics.Flow.BrokenOrbit
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Dynamics.Flow.Translation
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Convergence
import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
import TauCeti.Geometry.Symplectic.Floer.Continuation.Homotopy
import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Exact
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.Stationary
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.CompactOpen
import TauCeti.Topology.Instances.EReal
import TauCeti.Topology.Instances.EReal.Clamp
import TauCeti.Topology.Instances.EReal.Flow
import TauCeti.Topology.Separation.Hausdorff
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Breaking of continuation cylinders in a compact subset of an exact symplectic manifold

Let `ω = dα` be a nondegenerate exact two-form on a manifold `M`, and let `G(s, t)` be a homotopy of
time-dependent Hamiltonians, equal to `H₀` for `s ≤ a` and to `H₁` for `s ≥ b`. Let `J(s, t)` be a
homotopy of the same kind, from `J₀` to `J₁`, of almost complex structures tamed by `ω`. A
*continuation cylinder* is a map `u : ℝ × ℝ → M` of period one in `t` with
`∂ₛu + J(s, t, u) (∂ₜu - X_{G(s, t)}(u)) = 0`. Counting them defines the continuation map from the
Floer complex of `H₀` to that of `H₁`.

This file proves that a sequence of continuation cylinders with values in a compact set `Q ⊆ M` and
with fixed asymptotic orbits has a subsequence converging in `C¹` on compact sets to a broken
trajectory, if the one-periodic orbits of `H₀` and of `H₁` in `Q` are isolated: a chain of Floer
cylinders of `(H₀, J₀)`, then one continuation cylinder, then a chain of Floer cylinders of
`(H₁, J₁)`. The compact set `Q` replaces compactness of `M`; in a Liouville completion the maximum
principle provides it. No bubbles appear, since the form is exact, and no bound on the energies
is assumed.

## Method

The Floer equation of the homotopy is not invariant under translations in `s`: the translate of a
solution by `c` solves the equation of the data `G(s + c, t)`, `J(s + c, t)`. So consider all pairs
`(σ, u)` of a shift `σ ∈ [-∞, ∞]` and a solution `u` in `Q` for the data shifted by `σ`, where the
data shifted by `∓∞` are those of the two ends. Translation is a flow on the space of these pairs.
This space is compact, because the data shifted by `σₙ → ±∞` agree with those of the end on larger
and larger windows, and exactness excludes bubbles. The rest points are the one-periodic orbits of
`H₀` at `-∞` and those of `H₁` at `+∞`.

The action may increase along this flow where `∂ₛG < 0`. But `∂ₛG` is bounded below on `Q`, so the
action minus a large multiple of a strictly increasing function of `σ` does not increase, and it is
constant only along rest points. The theorem on sequences of connecting orbits of a flow with such a
function (`Flow.exists_subseq_forall_tendsto_mem_unstableSet_inter_stableSet`) then gives a chain of
orbits from `-∞` to `+∞`. Exactly one of them lies at finite shifts, and it is the continuation
cylinder.

## Main results

* `SmoothTwoForm.IsNondegenerate`
  `.exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_ends_of_mextDeriv_eq`:
  convergence of continuation cylinders in `Q` to a broken trajectory, with the energy of each
  level.

The corresponding theorem for data independent of `s` is in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Exact.Breaking`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps and compactness up to breaking.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer, 2014,
  Chapter 11, on continuation maps.
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (continuation maps in the completion of a Liouville domain).
-/

public section

open Filter Function MeasureTheory Set Topology TopologicalSpace
open scoped Manifold NNReal

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
  {G : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Q : Set M} {f : M → V} {r : ℝ≥0} {σ : EReal}

/-! ### Data shifted by an extended real -/

/-- The point at which the data of a homotopy, constant for `s ≤ -r` and for `s ≥ r`, are read when
they are shifted by `σ ∈ [-∞, ∞]`: this is `(s + σ, t)` for real `σ`, and `(∓r, t)` for
`σ = ∓∞`. -/
private noncomputable def shiftPoint (r : ℝ≥0) (σ : EReal) : ℝ × ℝ → ℝ × ℝ :=
  EReal.rec (fun z ↦ (-r, z.2)) (fun c z ↦ z + (c, 0)) (fun z ↦ (r, z.2)) σ

private theorem shiftPoint_bot (z : ℝ × ℝ) : shiftPoint r ⊥ z = (-(r : ℝ), z.2) :=
  rfl

private theorem shiftPoint_coe (c : ℝ) (z : ℝ × ℝ) : shiftPoint r c z = z + (c, 0) :=
  rfl

private theorem shiftPoint_zero (z : ℝ × ℝ) : shiftPoint r 0 z = z := by
  rw [← EReal.coe_zero, shiftPoint_coe, Prod.mk_zero_zero, add_zero]

private theorem shiftPoint_top (z : ℝ × ℝ) : shiftPoint r ⊤ z = ((r : ℝ), z.2) :=
  rfl

private theorem contDiff_shiftPoint : ContDiff ℝ (⊤ : ℕ∞) (shiftPoint r σ) := by
  induction σ with
  | bot => exact contDiff_const.prodMk contDiff_snd
  | coe c => exact contDiff_id.add contDiff_const
  | top => exact contDiff_const.prodMk contDiff_snd

private theorem shiftPoint_add_coe (c : ℝ) (z : ℝ × ℝ) :
    shiftPoint r (σ + c) z = shiftPoint r σ (z + (c, 0)) := by
  induction σ with
  | bot => simp [shiftPoint_bot]
  | coe b =>
    rw [← EReal.coe_add, add_comm b, shiftPoint_coe, shiftPoint_coe, add_assoc,
      Prod.mk_add_mk c, add_zero]
  | top => simp [shiftPoint_top]

/-- Shifted data are read at a point depending continuously on the shift. -/
private theorem apply_shiftPoint {X : Type*} {D : ℝ × ℝ → X}
    (hD : ∀ s t : ℝ, D (EReal.clamp r s, t) = D (s, t)) (z : ℝ × ℝ) :
    D (shiftPoint r σ z) = D (EReal.clamp r (z.1 + σ), z.2) := by
  induction σ with
  | bot => simp [shiftPoint_bot]
  | coe c =>
    rw [← EReal.coe_add, hD, shiftPoint_coe]
    congr 1
    ext <;> simp
  | top => simp [shiftPoint_top]

/-- Data shifted by `σ i → ±∞` agree on every bounded window with the data at `±∞`, for `i`
large. -/
private theorem eventually_apply_shiftPoint_eq {X ι : Type*} {l : Filter ι} {D : ℝ × ℝ → X}
    (hD : ∀ s t : ℝ, D (EReal.clamp r s, t) = D (s, t)) {τ : ι → EReal} (hτ : Tendsto τ l (𝓝 σ))
    (hσ : σ = ⊥ ∨ σ = ⊤) (A : ℝ) :
    ∀ᶠ i in l, ∀ z : ℝ × ℝ, |z.1| < A → D (shiftPoint r (τ i) z) = D (shiftPoint r σ z) := by
  filter_upwards [EReal.eventually_forall_clamp_coe_add_eq hτ hσ r A] with i hi z hz
  rw [apply_shiftPoint hD, apply_shiftPoint hD, hi z.1 hz]
  rcases hσ with rfl | rfl <;> simp

/-! ### The space of shifted cylinders -/

/-- The smooth cylinders of period one in `t` with values in `Q` that solve the Floer equation of
the data `(G, J)` shifted by `σ`. -/
private structure IsCylinder (ω : SmoothTwoForm I M) (r : ℝ≥0) (G : ℝ × ℝ → M → ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M) (σ : EReal)
    (u : ℝ × ℝ → M) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u
  apply_add_one : ∀ s t, u (s, t + 1) = u (s, t)
  mem : ∀ z, u z ∈ Q
  isComplexLinearMap : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
    (J (shiftPoint r σ z) (u z))
    (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ G (shiftPoint r σ w)) u z).toLinearMap

/-- The pairs of a shift `σ ∈ [-∞, ∞]` and a cylinder solving the Floer equation of the data
shifted by `σ`. -/
private def cylinders (ω : SmoothTwoForm I M) (r : ℝ≥0) (G : ℝ × ℝ → M → ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M) :
    Set (EReal × C(ℝ × ℝ, M)) :=
  {x | IsCylinder ω r G J Q x.1 x.2}

/-- Translating a cylinder along `s` shifts its data. -/
private theorem isInvariant_cylinders :
    IsInvariant (EReal.translationFlow.prod (translationFlow ((1, 0) : ℝ × ℝ)))
      (cylinders ω r G J Q) := by
  rintro c ⟨σ, u⟩ ⟨hu, hper, huQ, hfl⟩
  have hcoe : ⇑(translationFlow ((1, 0) : ℝ × ℝ) c u) = fun z ↦ u (z + (c, 0)) := by
    ext z
    simp
  rw [cylinders, mem_ofPred_eq, Flow.prod_apply, EReal.translationFlow_apply, hcoe]
  refine ⟨hu.comp (contDiff_id.add contDiff_const).contMDiff, fun s t ↦ by simpa using hper _ t,
    fun z ↦ huQ _, fun z ↦ ?_⟩
  have h := hfl (z + (c, 0))
  simp only [shiftPoint_add_coe]
  rwa [← ω.perturbedMFDeriv_comp_add_right] at h

/-- The translation flow along `s` on the space of shifted cylinders. -/
private noncomputable def cylinderFlow (ω : SmoothTwoForm I M) (r : ℝ≥0) (G : ℝ × ℝ → M → ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M) :
    Flow ℝ (cylinders ω r G J Q) :=
  (EReal.translationFlow.prod (translationFlow ((1, 0) : ℝ × ℝ))).restrict isInvariant_cylinders

private theorem cylinderFlow_fst (c : ℝ) (x : cylinders ω r G J Q) :
    (cylinderFlow ω r G J Q c x).val.1 = x.val.1 + c := by
  simp [cylinderFlow]

private theorem cylinderFlow_apply (c : ℝ) (x : cylinders ω r G J Q) (z : ℝ × ℝ) :
    (cylinderFlow ω r G J Q c x).val.2 z = x.val.2 (z + (c, 0)) := by
  simp [cylinderFlow]

omit [NormedSpace ℝ V] in
/-- The topology of the space of shifted cylinders is that of convergence of the shifts and locally
uniform convergence of the maps after `f`. -/
private theorem isInducing_postcomp_cylinders (hQ : IsCompact Q) (hf : Continuous f)
    (hf_inj : InjOn f Q) :
    IsInducing fun x : cylinders ω r G J Q ↦ (x.val.1, (⟨f, hf⟩ : C(M, V)).comp x.val.2) := by
  let S : Set C(ℝ × ℝ, M) := {u | ∀ z, u z ∈ Q}
  let i (x : cylinders ω r G J Q) : EReal × S := (x.val.1, ⟨x.val.2, x.property.mem⟩)
  have hi : IsInducing i := by
    refine .of_comp (by fun_prop) (IsInducing.id.prodMap IsInducing.subtypeVal).continuous ?_
    exact IsInducing.subtypeVal
  exact (IsInducing.id.prodMap (ContinuousMap.isInducing_postcomp_of_injOn hQ (e := ⟨f, hf⟩) hf_inj
    (S := S) fun _ hu ↦ hu)).comp hi

/-- The loops of a cylinder converge along `l` when its translates do. -/
private theorem tendsto_of_tendsto_cylinderFlow {l : Filter ℝ} {x y : cylinders ω r G J Q}
    (h : Tendsto (fun c ↦ cylinderFlow ω r G J Q c x) l (𝓝 y)) (t : ℝ) :
    Tendsto x.val.2 (l ×ˢ 𝓝 t) (𝓝 (y.val.2 (0, t))) := by
  have h₁ : Tendsto (fun z : ℝ × ℝ ↦ ((cylinderFlow ω r G J Q z.1 x).val.2, ((0 : ℝ), z.2)))
      (l ×ˢ 𝓝 t) (𝓝 (y.val.2, (0, t))) :=
    ((((continuous_snd.comp continuous_subtypeVal).tendsto y).comp h).comp tendsto_fst).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_snd)
  exact ((continuous_eval.tendsto (y.val.2, ((0 : ℝ), t))).comp h₁).congr fun z ↦ by
    simp [cylinderFlow_apply]

/-- The rest points of the translation flow are the cylinders over `±∞` that do not depend on
`s`. -/
private theorem forall_cylinderFlow_eq_iff {x : cylinders ω r G J Q} :
    (∀ c, cylinderFlow ω r G J Q c x = x) ↔
      (x.val.1 = ⊥ ∨ x.val.1 = ⊤) ∧ ∀ s t, x.val.2 (s, t) = x.val.2 (0, t) := by
  rw [← EReal.forall_translationFlow_apply_eq_iff,
    ← ContinuousMap.forall_translationFlow_apply_eq_iff, ← forall_and]
  have hsnd (c : ℝ) : (cylinderFlow ω r G J Q c x).val.2 =
      translationFlow ((1, 0) : ℝ × ℝ) c x.val.2 := by
    ext z
    simp [cylinderFlow_apply]
  simp only [Subtype.ext_iff, Prod.ext_iff, cylinderFlow_fst, hsnd, EReal.translationFlow_apply]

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
    rw [hev.mfderiv_eq]
    have hz' := hv hz
    revert h'
    generalize mfderiv 𝓘(ℝ, ℝ × ℝ) I v z = D
    revert D
    rw [← hz']
    exact fun D hD ↦ hD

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

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

/-- **Compactness for data that converge on bounded windows.** Let `u n` be smooth maps into the
compact set `Q`, of period one in `t`, which on every window `|s| < A` solve the Floer equation of
the data `(K, J)` for `n` large. Then a subsequence converges in `C¹` on compact sets to a smooth
solution of the Floer equation of `(K, J)` on the whole cylinder. -/
private theorem exists_subseq_convergesOn (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hQ : IsCompact Q) {K : ℝ × ℝ → M → ℝ}
    (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry K))
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hf : ContMDiff I 𝓘(ℝ, V) 1 f) (hf_inj : InjOn f Q) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n))
    (hper : ∀ n s t, u n (s, t + 1) = u n (s, t)) (huQ : ∀ n z, u n z ∈ Q)
    (hfl : ∀ A : ℝ, ∀ᶠ n in atTop, ∀ z : ℝ × ℝ, |z.1| < A →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u n z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) K (u n) z).toLinearMap) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M), StrictMono φ ∧ ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v ∧
      (∀ s t, v (s, t + 1) = v (s, t)) ∧ ConvergesOn ω K J Q f (u ∘ φ) atTop univ v := by
  let W (j : ℕ) : Set (ℝ × ℝ) := {z | |z.1| < j}
  have hW (j : ℕ) : IsOpen (W j) := isOpen_lt (by fun_prop) continuous_const
  have hWU : ⋃ j, W j = univ := eq_univ_of_forall fun z ↦ mem_iUnion.2 (exists_nat_gt |z.1|)
  have hX (β : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := ⊤) (U := univ)
    (fun z _ x ↦ hK (z, x)) β
  -- A subsequence converges on every window, and the limits glue.
  obtain ⟨φ, hφ, hφv⟩ := TauCeti.extraction_forall_of_antitone
    (P := fun j l ↦ ∃ v, ConvergesOn ω K J Q f u l (W j) v)
    (fun j l l' hl ⟨v, hv⟩ ↦ ⟨v, hv.contMDiffOn, hv.mapsTo,
      hv.tendstoLocallyUniformlyOn.mono' hl subset_rfl,
      fun z hz ↦ (hv.tendsto z hz).mono_left hl,
      fun x hx ↦ (hv.tendsto_fderiv x hx).mono' hl subset_rfl, hv.isComplexLinearMap⟩)
    fun j ψ hψ ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hψ.tendsto_atTop.eventually (hfl j))
      have hsub (β : M) : W j ×ˢ (extChartAt I β).target ⊆ univ ×ˢ (extChartAt I β).target :=
        prod_mono (subset_univ _) subset_rfl
      obtain ⟨θ, v, hθ, hv, hvQ, hconv, hlim, hd, hvfl, -⟩ :=
        hω.exists_tendstoLocallyUniformlyOn_comp_subseq_of_mextDeriv_eq hα hQ (hW j)
          (Ks := fun _ _ ↦ 0) (Kt := K) (fun β ↦ ((hJ β).of_le (by simp)).mono (hsub β))
          (fun β ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω β)
          (fun β ↦ ((hX β).of_le (by simp)).mono (hsub β)) (fun z _ ↦ hJt z)
          (fun z _ ↦ Floer.exists_smoothAlmostComplexStructure_apply_eq hJ z) hf hf_inj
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
    exact ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv isOpen_univ hJ
      (fun β ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω β) hX hv'.contMDiffOn
      hv'.isComplexLinearMap
  · refine tendsto_nhds_unique (hv'.tendsto (s, t + 1) (mem_univ _)) ?_
    simpa only [hper] using hv'.tendsto (s, t) (mem_univ _)

/-- The standing hypotheses: an exact nondegenerate form, a compact set `Q`, and smooth data
`(G, J)` that are constant for `s ≤ -r` and for `s ≥ r`, with `J` tamed. -/
private structure IsHomotopyData (ω : SmoothTwoForm I M) (α : SmoothForm I M ℝ 1) (r : ℝ≥0)
    (G : ℝ × ℝ → M → ℝ) (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (Q : Set M) : Prop where
  isNondegenerate : ω.IsNondegenerate
  mextDeriv_eq : mextDeriv α.val = ω.val
  isCompact : IsCompact Q
  contMDiff : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry G)
  apply_clamp : ∀ s t : ℝ, G (EReal.clamp r s, t) = G (s, t)
  contDiffOn : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
    (univ ×ˢ (extChartAt I β).target)
  acs_clamp : ∀ s t : ℝ, J (EReal.clamp r s, t) = J (s, t)
  tames : ∀ z x, (isNondegenerate.symplecticFormAt x).Tames (J z x)

omit [I.Boundaryless] [T2Space M] in
private theorem IsHomotopyData.contMDiff_shiftPoint (h : IsHomotopyData ω α r G J Q)
    (σ : EReal) : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞)
      (uncurry fun z ↦ G (shiftPoint r σ z)) :=
  h.contMDiff.comp ((contDiff_shiftPoint.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

omit [I.Boundaryless] [T2Space M] in
private theorem IsHomotopyData.contDiffOn_shiftPoint (h : IsHomotopyData ω α r G J Q)
    (σ : EReal) (β : M) : ContDiffOn ℝ (⊤ : ℕ∞)
      (Floer.almostComplexInChartAt I β fun z ↦ J (shiftPoint r σ z))
      (univ ×ˢ (extChartAt I β).target) := by
  rw [funext (Floer.almostComplexInChartAt_comp (I := I) (α := β) (J := J) (shiftPoint r σ))]
  exact (h.contDiffOn β).comp
    ((contDiff_shiftPoint.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun _ hp ↦ ⟨mem_univ _, hp.2⟩

/-- Convergence in the space of shifted cylinders, and in `C¹` in the charts at points of `Q`. -/
private def TendstoC1 (x : ℕ → cylinders ω r G J Q) (y : cylinders ω r G J Q) : Prop :=
  Tendsto x atTop (𝓝 y) ∧ ∀ p ∈ Q, TendstoLocallyUniformlyOn
    (fun n ↦ fderiv ℝ (extChartAt I p ∘ (x n).val.2)) (fderiv ℝ (extChartAt I p ∘ y.val.2)) atTop
      (y.val.2 ⁻¹' (extChartAt I p).source)

/-- If the shifts of a sequence of cylinders converge to `σ`, and their data converge on bounded
windows to the data shifted by `σ`, then a subsequence converges in `C¹`. -/
private theorem IsHomotopyData.exists_subseq_of_eventually (h : IsHomotopyData ω α r G J Q)
    {x : ℕ → cylinders ω r G J Q} (hσ : Tendsto (fun n ↦ (x n).val.1) atTop (𝓝 σ))
    (hx : ∀ A : ℝ, ∀ᶠ n in atTop, ∀ z : ℝ × ℝ, |z.1| < A →
      G (shiftPoint r (x n).val.1 z) = G (shiftPoint r σ z) ∧
        J (shiftPoint r (x n).val.1 z) = J (shiftPoint r σ z)) :
    ∃ (φ : ℕ → ℕ) (y : cylinders ω r G J Q), StrictMono φ ∧ y.val.1 = σ ∧
      TendstoC1 (x ∘ φ) y := by
  obtain ⟨n, f, hf, hf_inj, -⟩ :=
    h.isCompact.exists_contMDiff_injOn_injective_mfderiv_euclidean (I := I)
  replace hf := hf.of_le (m := 1) (by simp)
  obtain ⟨φ, v, hφ, hv, hvper, hvc⟩ := exists_subseq_convergesOn h.isNondegenerate h.mextDeriv_eq
    h.isCompact (h.contMDiff_shiftPoint σ) (h.contDiffOn_shiftPoint σ) (fun z ↦ h.tames _) hf hf_inj
    (u := fun n ↦ (x n).val.2) (fun n ↦ (x n).property.contMDiff)
    (fun n ↦ (x n).property.apply_add_one) (fun n ↦ (x n).property.mem) fun A ↦ by
      filter_upwards [hx A] with n hn z hz
      have hfl := (x n).property.isComplexLinearMap z
      rw [isComplexLinearMap_perturbedMFDeriv_zero_left_iff, (hn z hz).1, (hn z hz).2] at hfl
      exact isComplexLinearMap_perturbedMFDeriv_zero_left_iff.2 hfl
  refine ⟨φ, ⟨(σ, ⟨v, hv.continuous⟩), hv, hvper, fun z ↦ hvc.mapsTo (mem_univ z),
    fun z ↦ hvc.isComplexLinearMap z (mem_univ z)⟩, hφ, rfl, ?_, fun p hp ↦ ?_⟩
  · rw [(isInducing_postcomp_cylinders h.isCompact hf.continuous hf_inj).tendsto_nhds_iff]
    exact (hσ.comp hφ.tendsto_atTop).prodMk_nhds (ContinuousMap.tendsto_of_tendstoLocallyUniformly
      (tendstoLocallyUniformlyOn_univ.1 hvc.tendstoLocallyUniformlyOn))
  · have hd := hvc.tendsto_fderiv p hp
    rw [univ_inter] at hd
    exact hd

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- Convergence in `C¹` is preserved by translations along converging shifts. -/
private theorem TendstoC1.cylinderFlow {x : ℕ → cylinders ω r G J Q} {y : cylinders ω r G J Q}
    (h : TendstoC1 x y) {o : ℕ → ℝ} {o₀ : ℝ} (ho : Tendsto o atTop (𝓝 o₀)) :
    TendstoC1 (fun n ↦ cylinderFlow ω r G J Q (o n) (x n)) (cylinderFlow ω r G J Q o₀ y) := by
  refine ⟨((IsNondegenerate.cylinderFlow ω r G J Q).cont'.tendsto (o₀, y)).comp
    (ho.prodMk_nhds h.1), fun p hp ↦ ?_⟩
  have hcoe (c : ℝ) (w : cylinders ω r G J Q) :
      fderiv ℝ (extChartAt I p ∘ (IsNondegenerate.cylinderFlow ω r G J Q c w).val.2) =
        fun z ↦ fderiv ℝ (extChartAt I p ∘ w.val.2) (z + (c, 0)) := by
    ext1 z
    rw [← fderiv_comp_add_right]
    congr 1
    ext1 z
    simp [cylinderFlow_apply]
  have hS := (isOpen_extChartAt_source (I := I) p).preimage y.val.2.continuous
  have hcont : ContinuousOn (fderiv ℝ (extChartAt I p ∘ y.val.2))
      (y.val.2 ⁻¹' (extChartAt I p).source) := by
    refine ContDiffOn.continuousOn_fderiv_of_isOpen (n := 1) ?_ hS le_rfl
    exact contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (n := 1)).comp
      (y.property.contMDiff.of_le (by simp)).contMDiffOn fun z hz ↦ by
        simpa only [extChartAt_source] using hz)
  simp only [hcoe]
  refine (h.2 p hp).comp_of_tendsto hS hcont ((isOpen_extChartAt_source (I := I) p).preimage
    (IsNondegenerate.cylinderFlow ω r G J Q o₀ y).val.2.continuous)
    (g := fun n z ↦ z + (o n, 0)) (g₀ := fun z ↦ z + (o₀, 0)) (by fun_prop)
    (fun z hz ↦ by simpa [cylinderFlow_apply] using hz) fun z _ ↦ ?_
  exact tendsto_snd.add ((ho.comp tendsto_fst).prodMk_nhds tendsto_const_nhds)

/-- **Compactness of the space of shifted cylinders, in `C¹`.** -/
private theorem IsHomotopyData.exists_subseq_tendstoC1 (h : IsHomotopyData ω α r G J Q)
    (x : ℕ → cylinders ω r G J Q) :
    ∃ (φ : ℕ → ℕ) (y : cylinders ω r G J Q), StrictMono φ ∧ TendstoC1 (x ∘ φ) y := by
  obtain ⟨σ, ψ, hψ, hσ⟩ := CompactSpace.tendsto_subseq fun n ↦ (x n).val.1
  by_cases hend : σ = ⊥ ∨ σ = ⊤
  · -- Near an infinite shift the data are those of the end on larger and larger windows.
    obtain ⟨φ, y, hφ, -, hy⟩ := h.exists_subseq_of_eventually (x := x ∘ ψ) hσ fun A ↦
      ((eventually_apply_shiftPoint_eq h.apply_clamp hσ hend A).and
        (eventually_apply_shiftPoint_eq h.acs_clamp hσ hend A)).mono
          fun n hn z hz ↦ ⟨hn.1 z hz, hn.2 z hz⟩
    exact ⟨ψ ∘ φ, y, hψ.comp hφ, hy⟩
  · -- Near a finite shift, translate back to solutions for one fixed datum.
    rw [not_or] at hend
    lift σ to ℝ using ⟨hend.2, hend.1⟩
    let o (n : ℕ) : ℝ := (x (ψ n)).val.1.toReal
    have ho : Tendsto o atTop (𝓝 σ) := (EReal.tendsto_toReal hend.2 hend.1).comp hσ
    let w (n : ℕ) := cylinderFlow ω r G J Q (-o n) (x (ψ n))
    have hw : ∀ᶠ n in atTop, (w n).val.1 = (0 : ℝ) := by
      filter_upwards [hσ.eventually_ne hend.1, hσ.eventually_ne hend.2] with n h₁ h₂
      have hn : (o n : EReal) = (x (ψ n)).val.1 := EReal.coe_toReal h₂ h₁
      rw [cylinderFlow_fst, ← hn, ← EReal.coe_add, add_neg_cancel]
    obtain ⟨φ, y, hφ, -, hy⟩ := h.exists_subseq_of_eventually (x := w)
      (tendsto_const_nhds.congr' (hw.mono fun _ hn ↦ hn.symm)) fun A ↦
        hw.mono fun n hn z _ ↦ by simp only [hn, and_self]
    refine ⟨ψ ∘ φ, cylinderFlow ω r G J Q σ y, hψ.comp hφ, ?_⟩
    convert hy.cylinderFlow (ho.comp hφ.tendsto_atTop) using 2 with n
    simp [w, Flow.map_apply_map_neg]

/-- **The space of shifted cylinders with values in `Q` is compact.** -/
private theorem IsHomotopyData.compactSpace_cylinders (h : IsHomotopyData ω α r G J Q) :
    CompactSpace (cylinders ω r G J Q) ∧ FirstCountableTopology (cylinders ω r G J Q) := by
  obtain ⟨n, f, hf, hf_inj, -⟩ :=
    h.isCompact.exists_contMDiff_injOn_injective_mfderiv_euclidean (I := I)
  have hind := isInducing_postcomp_cylinders (ω := ω) (r := r) (G := G) (J := J) h.isCompact
    hf.continuous hf_inj
  have := hind.pseudoMetrizableSpace
  refine ⟨compactSpace_iff_seqCompactSpace.2 ⟨fun x _ ↦ ?_⟩, hind.firstCountableTopology⟩
  obtain ⟨φ, y, hφ, hy, -⟩ := h.exists_subseq_tendstoC1 x
  exact ⟨y, mem_univ y, φ, hφ, hy⟩

/-- **Converging shifted cylinders converge in `C¹`.** -/
private theorem IsHomotopyData.tendstoC1 (h : IsHomotopyData ω α r G J Q)
    {x : ℕ → cylinders ω r G J Q} {y : cylinders ω r G J Q} (hx : Tendsto x atTop (𝓝 y)) :
    TendstoC1 x y := by
  refine ⟨hx, fun p hp ↦ tendstoLocallyUniformlyOn_of_forall_exists_subseq
    ((isOpen_extChartAt_source p).preimage y.val.2.continuous).isLocallyClosed fun ψ hψ ↦ ?_⟩
  obtain ⟨φ, y', hφ, hy'⟩ := h.exists_subseq_tendstoC1 (x ∘ ψ)
  obtain rfl := tendsto_nhds_unique hy'.1 ((hx.comp hψ.tendsto_atTop).comp hφ.tendsto_atTop)
  exact ⟨φ, hφ, hy'.2 p hp⟩

/-! ### The action, and a function that decreases along the translation flow -/

/-- The action `-∫_γ α - ∫₀¹ G_σ(0, t, γ(t)) dt` of the loop `γ = u(0, ·)` of a cylinder `u`, for
the Hamiltonian `G_σ` shifted by `σ`. -/
private noncomputable def action (α : SmoothForm I M ℝ 1) (r : ℝ≥0) (G : ℝ × ℝ → M → ℝ)
    (x : EReal × C(ℝ × ℝ, M)) : ℝ :=
  -pathIntegral α.val (fun t ↦ x.2 (0, t)) 0 1 -
    ∫ t in 0..1, G (shiftPoint r x.1 (0, t)) (x.2 (0, t))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The action of a translate is the action of the loop of the cylinder at the shifted height. -/
private theorem action_cylinderFlow (c : ℝ) (x : cylinders ω r G J Q) :
    action α r G (cylinderFlow ω r G J Q c x).val =
      -pathIntegral α.val (fun t ↦ x.val.2 (c, t)) 0 1 -
        ∫ t in 0..1, G (shiftPoint r x.val.1 (c, t)) (x.val.2 (c, t)) := by
  simp [action, cylinderFlow_apply, cylinderFlow_fst, shiftPoint_add_coe]

/-- **The action is continuous on the space of shifted cylinders**, since convergence there is
convergence in `C¹` on compact sets. -/
private theorem IsHomotopyData.continuous_action (h : IsHomotopyData ω α r G J Q) :
    Continuous fun x : cylinders ω r G J Q ↦ action α r G x.val := by
  have := h.compactSpace_cylinders.2
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  refine .sub ?_ ?_
  · refine continuous_iff_seqContinuous.2 fun x y hxy ↦ ?_
    have hC1 (w : cylinders ω r G J Q) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w.val.2 :=
      w.property.contMDiff.of_le (by simp)
    have hvel (t : ℝ) := tendsto_tangentBundle_curveVelocity_of_tendsto
      (u := fun n ↦ (x n).val.2) (s₀ := 0) (t₀ := t)
      (fun n ↦ (hC1 (x n)).mdifferentiable one_ne_zero) (hC1 y)
      (((continuous_snd.comp continuous_subtypeVal).tendsto y).comp hxy)
      ((h.tendstoC1 hxy).2 _ (y.property.mem (0, t)))
    have hloop (w : cylinders ω r G J Q) : ContMDiff 𝓘(ℝ, ℝ) I 1 fun t ↦ w.val.2 (0, t) :=
      (hC1 w).comp (contDiff_const.prodMk contDiff_id).contMDiff
    simpa [comp_def] using tendsto_neg_pathIntegral_sub_integral (H := fun _ _ ↦ 0)
      (u := fun z : ℕ × ℝ ↦ (x z.1).val.2 (0, z.2)) (α.isSmoothForm.of_le (by simp))
      continuous_const (.of_forall fun n ↦ hloop (x n))
      fun t _ ↦ (hvel t).mono_left (prod_mono_right _ nhdsWithin_le_nhds)
  · refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    simp only [apply_shiftPoint h.apply_clamp, EReal.coe_zero, zero_add]
    have h₁ : Continuous fun p : cylinders ω r G J Q × ℝ ↦
        (((EReal.clamp r p.1.val.1, p.2), p.1.val.2 (0, p.2)) : (ℝ × ℝ) × M) := by
      fun_prop
    exact h.contMDiff.continuous.comp h₁

/-- The sigmoid function on `[-∞, ∞]`, with the values `0` and `1` at `∓∞`. -/
private noncomputable def sigmoidExt : EReal → ℝ := EReal.rec 0 Real.sigmoid 1

private theorem continuous_sigmoidExt : Continuous sigmoidExt :=
  EReal.continuous_rec continuous_sigmoid Real.tendsto_sigmoid_atBot
    Real.tendsto_sigmoid_atTop

/-- The Hamiltonian `G` shifted by `σ`, plus `m` times the sigmoid function of `s + σ`. -/
private noncomputable def tilted (r : ℝ≥0) (G : ℝ × ℝ → M → ℝ) (m : ℝ) (σ : EReal) (z : ℝ × ℝ)
    (p : M) : ℝ :=
  G (shiftPoint r σ z) p + m * sigmoidExt (z.1 + σ)

private theorem contDiff_sigmoidExt_add (σ : EReal) :
    ContDiff ℝ (⊤ : ℕ∞) fun z : ℝ × ℝ ↦ sigmoidExt (z.1 + σ) := by
  induction σ with
  | bot => simpa using contDiff_const
  | coe c =>
    exact (contDiff_sigmoid.of_le (by simp)).comp (contDiff_fst.add contDiff_const)
  | top => simpa using contDiff_const

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [TopologicalSpace H] [NormedAddCommGroup E]
  [NormedSpace ℝ E] in
/-- If the Hamiltonian `G + m sigmoid(s)` is nondecreasing in `s` at the points of `Q`, so are all
its shifts. -/
private theorem fderiv_tilted_nonneg {m : ℝ}
    (hm : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ∀ p ∈ Q,
      0 ≤ fderiv ℝ (fun w ↦ G w p + m * Real.sigmoid w.1) z stdComplexLineReal)
    (σ : EReal) {z : ℝ × ℝ} (hz : z.2 ∈ Icc (0 : ℝ) 1) {p : M} (hp : p ∈ Q) :
    0 ≤ fderiv ℝ (fun w ↦ tilted r G m σ w p) z stdComplexLineReal := by
  induction σ with
  | bot =>
    simp only [tilted, shiftPoint_bot, EReal.add_bot]
    exact (fderiv_cylindrical_apply_stdComplexLineReal
      (fun t p ↦ G (-(r : ℝ), t) p + m * sigmoidExt ⊥) z p).ge
  | coe c =>
    have h := hm (z + (c, 0)) (by simpa using hz) p hp
    rw [← fderiv_comp_add_right] at h
    exact h
  | top =>
    simp only [tilted, shiftPoint_top, EReal.coe_add_top]
    exact (fderiv_cylindrical_apply_stdComplexLineReal
      (fun t p ↦ G ((r : ℝ), t) p + m * sigmoidExt ⊤) z p).ge

omit [I.Boundaryless] [T2Space M] in
/-- For large `m` the Hamiltonian `G + m sigmoid(s)` is nondecreasing in `s` at the points of
`Q`. -/
private theorem IsHomotopyData.exists_forall_fderiv_nonneg (h : IsHomotopyData ω α r G J Q) :
    ∃ m₀ : ℝ, ∀ m ≥ m₀, ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ∀ p ∈ Q,
      0 ≤ fderiv ℝ (fun w ↦ G w p + m * Real.sigmoid w.1) z stdComplexLineReal := by
  have hG1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G) := h.contMDiff.of_le (by simp)
  have hd (z : ℝ × ℝ) (p : M) : DifferentiableAt ℝ (fun w ↦ G w p) z :=
    ((contMDiff_iff_contDiff.1 (hG1.comp (contMDiff_id.prodMk contMDiff_const))).differentiable
      one_ne_zero) z
  have hs (z : ℝ × ℝ) : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.sigmoid w.1)
      ((Real.sigmoid z.1 * (1 - Real.sigmoid z.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (Real.hasDerivAt_sigmoid z.1).comp_hasFDerivAt z hasFDerivAt_fst
  have hsum (m : ℝ) (z : ℝ × ℝ) (p : M) :
      fderiv ℝ (fun w ↦ G w p + m * Real.sigmoid w.1) z stdComplexLineReal =
        fderiv ℝ (fun w ↦ G w p) z stdComplexLineReal +
          m * (Real.sigmoid z.1 * (1 - Real.sigmoid z.1)) := by
    rw [((hd z p).hasFDerivAt.fun_add ((hs z).const_mul m)).fderiv]
    simp [stdComplexLineReal_eq]
  have hpos (s : ℝ) : 0 < Real.sigmoid s * (1 - Real.sigmoid s) :=
    mul_pos (Real.sigmoid_pos s) (sub_pos.2 (Real.sigmoid_lt_one s))
  -- On the compact set where `∂ₛG` may be nonzero, `-∂ₛG / sigmoid'` is bounded above.
  have hcont : Continuous fun q : (ℝ × ℝ) × M ↦
      -fderiv ℝ (fun w ↦ G w q.2) q.1 stdComplexLineReal /
        (Real.sigmoid q.1.1 * (1 - Real.sigmoid q.1.1)) := by
    refine .div ?_ ?_ fun q ↦ (hpos q.1.1).ne'
    · have hG' := continuousOn_fderiv_of_contMDiffOn (g := G) isOpen_univ isOpen_univ
        hG1.contMDiffOn
      rw [univ_prod_univ, continuousOn_univ] at hG'
      exact (hG'.clm_apply continuous_const).neg
    · have := continuous_sigmoid.comp (continuous_fst.comp continuous_fst :
        Continuous fun q : (ℝ × ℝ) × M ↦ q.1.1)
      exact this.mul (continuous_const.sub this)
  obtain ⟨m₀, hm₀⟩ := (((isCompact_Icc (a := -(r : ℝ)) (b := r)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).prod h.isCompact).bddAbove_image hcont.continuousOn
  refine ⟨max m₀ 0, fun m hm z hz p hp ↦ ?_⟩
  rw [hsum]
  by_cases hzr : z.1 ∈ Icc (-(r : ℝ)) r
  · have hb := (hm₀ (mem_image_of_mem _ (mk_mem_prod (mk_mem_prod hzr hz) hp))).trans
      ((le_max_left _ _).trans hm)
    rw [div_le_iff₀ (hpos z.1)] at hb
    linarith
  · rw [Floer.fderiv_apply_stdComplexLineReal_eq_zero_of_notMem_Icc (a := -(r : ℝ)) (b := r)
      (H₀ := fun t ↦ G (-(r : ℝ), t)) (H₁ := fun t ↦ G ((r : ℝ), t)) (fun s hs t ↦ ?_)
      (fun s hs t ↦ ?_) p hzr, zero_add]
    · exact mul_nonneg ((le_max_right _ _).trans hm) (hpos _).le
    · rw [← h.apply_clamp s, EReal.clamp_coe, projIcc_of_le_left _ hs]
    · rw [← h.apply_clamp s, EReal.clamp_coe, projIcc_of_right_le _ hs]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The loops `u(c, ·)` of a cylinder have continuous Hamiltonian terms. -/
private theorem continuous_apply_shiftPoint
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry G))
    (x : cylinders ω r G J Q) (c : ℝ) :
    Continuous fun t ↦ G (shiftPoint r x.val.1 (c, t)) (x.val.2 (c, t)) :=
  hG.continuous.comp (((contDiff_shiftPoint (r := r) (σ := x.val.1)).continuous.comp
    (by fun_prop : Continuous fun t : ℝ ↦ (c, t))).prodMk (by fun_prop))

omit [I.Boundaryless] [T2Space M] in
/-- **The action, tilted by a multiple of the sigmoid function of the shift, does not increase along
a cylinder**, if the multiple is large. -/
private theorem IsHomotopyData.antitone_action_sub (h : IsHomotopyData ω α r G J Q) {m : ℝ}
    (hm : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ∀ p ∈ Q,
      0 ≤ fderiv ℝ (fun w ↦ G w p + m * Real.sigmoid w.1) z stdComplexLineReal)
    (x : cylinders ω r G J Q) :
    Antitone fun c ↦ action α r G (cylinderFlow ω r G J Q c x).val -
      m * sigmoidExt (cylinderFlow ω r G J Q c x).val.1 := by
  intro a b hab
  have hsmooth : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞)
      (uncurry (tilted r G m x.val.1)) :=
    (h.contMDiff_shiftPoint _).add
      ((contDiff_const.mul (contDiff_sigmoidExt_add x.val.1)).contMDiff.comp contMDiff_fst)
  have hle := h.isNondegenerate.neg_pathIntegral_sub_integral_le_sub_integral_Icc_of_mextDeriv_eq
    h.mextDeriv_eq (hsmooth.of_le (by simp)) (x.property.contMDiff.of_le (by simp))
    (fun z ↦ x.property.apply_add_one z.1 z.2) hab
    (fun z ↦ J (shiftPoint r x.val.1 z) (x.val.2 z)) (fun z _ ↦ h.tames _ _) fun z _ ↦ by
      have hfl := isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1
        (x.property.isComplexLinearMap z)
      rwa [← ω.hamiltonianVectorField_add_const _ (m * sigmoidExt (z.1 + x.val.1))] at hfl
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1) ↦
      fderiv_tilted_nonneg (r := r) hm x.val.1 hz.2 (x.property.mem z)
  have hint (c : ℝ) : ∫ t in 0..1, tilted r G m x.val.1 (c, t) (x.val.2 (c, t)) =
      (∫ t in 0..1, G (shiftPoint r x.val.1 (c, t)) (x.val.2 (c, t))) +
        m * sigmoidExt (x.val.1 + c) := by
    simp only [tilted, add_comm x.val.1]
    rw [intervalIntegral.integral_add
      ((continuous_apply_shiftPoint h.contMDiff x c).intervalIntegrable _ _) (by simp)]
    simp
  simp only [action_cylinderFlow, cylinderFlow_fst]
  rw [hint, hint] at hle
  linarith

/-! ### The cylinders over the ends -/

/-- The data at `±∞` do not depend on `s`. -/
private theorem shiftPoint_eq_of_end (hσ : σ = ⊥ ∨ σ = ⊤) (z : ℝ × ℝ) :
    shiftPoint r σ z = shiftPoint r σ (0, z.2) := by
  rcases hσ with rfl | rfl <;> rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- Over `±∞` the cylinders solve the Floer equation of a datum that does not depend on `s`. -/
private theorem IsCylinder.isComplexLinearMap_of_end {u : ℝ × ℝ → M}
    (hu : IsCylinder ω r G J Q σ u) (hσ : σ = ⊥ ∨ σ = ⊤) (z : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (shiftPoint r σ (0, z.2)) (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ G (shiftPoint r σ (0, w.2))) u z).toLinearMap := by
  rcases hσ with rfl | rfl <;> exact hu.isComplexLinearMap z

omit [I.Boundaryless] [T2Space M] in
/-- **The energy of a Floer cylinder over an end** is the difference of the limits of its
action. -/
private theorem IsHomotopyData.lintegral_of_end (h : IsHomotopyData ω α r G J Q)
    (x : cylinders ω r G J Q) (hx : x.val.1 = ⊥ ∨ x.val.1 = ⊤) {A₀ A₁ : ℝ}
    (h₀ : Tendsto (fun c ↦ action α r G (cylinderFlow ω r G J Q c x).val) atBot (𝓝 A₀))
    (h₁ : Tendsto (fun c ↦ action α r G (cylinderFlow ω r G J Q c x).val) atTop (𝓝 A₁)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ G (shiftPoint r x.val.1 (0, w.2))) x.val.2 z) = ENNReal.ofReal (A₀ - A₁) := by
  simp only [action_cylinderFlow, shiftPoint_eq_of_end hx (_, _)] at h₀ h₁
  refine h.isNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_of_mextDeriv_eq
    h.mextDeriv_eq (H := fun t ↦ G (shiftPoint r x.val.1 (0, t))) ?_
    (x.property.contMDiff.of_le (by simp)) (fun z ↦ x.property.apply_add_one z.1 z.2)
    (fun z ↦ J (shiftPoint r x.val.1 (0, z.2)) (x.val.2 z)) (fun z _ ↦ h.tames _ _)
    (fun z _ ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1
      (x.property.isComplexLinearMap_of_end hx z)) h₀ h₁
  exact ((h.contMDiff_shiftPoint x.val.1).of_le (by simp)).comp
    (((contDiff_const.prodMk contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

omit [I.Boundaryless] [T2Space M] in
/-- **The tilted action is constant only along rest points**: over the ends since a Floer cylinder
of zero energy is stationary, and elsewhere since the tilt is strictly monotone. -/
private theorem IsHomotopyData.cylinderFlow_eq_of_forall_eq (h : IsHomotopyData ω α r G J Q) {m : ℝ}
    (hm : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ∀ p ∈ Q,
      0 ≤ fderiv ℝ (fun w ↦ G w p + m * Real.sigmoid w.1) z stdComplexLineReal)
    (x : cylinders ω r G J Q)
    (hx : ∀ c, action α r G (cylinderFlow ω r G J Q c x).val -
        (m + 1) * sigmoidExt (cylinderFlow ω r G J Q c x).val.1 =
      action α r G x.val - (m + 1) * sigmoidExt x.val.1) (c : ℝ) :
    cylinderFlow ω r G J Q c x = x := by
  by_cases hend : x.val.1 = ⊥ ∨ x.val.1 = ⊤
  · have hfix (c : ℝ) : x.val.1 + c = x.val.1 := by
      rcases hend with h' | h' <;> simp [h']
    have hact (c : ℝ) : action α r G (cylinderFlow ω r G J Q c x).val = action α r G x.val := by
      simpa only [cylinderFlow_fst, hfix, sub_left_inj] using hx c
    have hE := h.lintegral_of_end x hend (A₀ := action α r G x.val) (A₁ := action α r G x.val)
      (by simp only [hact, tendsto_const_nhds]) (by simp only [hact, tendsto_const_nhds])
    rw [sub_self, ENNReal.ofReal_zero] at hE
    refine forall_cylinderFlow_eq_iff.2 ⟨hend, ?_⟩ c
    refine h.isNondegenerate.forall_apply_eq_of_lintegral_floerEnergyDensity_eq_zero
      (H := fun t ↦ G (shiftPoint r x.val.1 (0, t))) ?_
      (x.property.contMDiff.of_le (by simp)) x.property.apply_add_one
      (fun z ↦ J (shiftPoint r x.val.1 (0, z.2)) (x.val.2 z)) (fun z _ ↦ h.tames _ _)
      (fun z _ ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1
        (x.property.isComplexLinearMap_of_end hend z)) hE
    exact ((h.contMDiff_shiftPoint x.val.1).of_le (by simp)).comp
      (((contDiff_const.prodMk contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  · rw [not_or] at hend
    obtain ⟨s, hs⟩ : ∃ s : ℝ, (s : EReal) = x.val.1 := ⟨_, EReal.coe_toReal hend.2 hend.1⟩
    have hle := h.antitone_action_sub hm x zero_le_one
    have h₀ := hx 0
    have h₁ := hx 1
    simp only [cylinderFlow_fst, ← hs, ← EReal.coe_add] at hle h₀ h₁
    have hlt : sigmoidExt ((s + 0 : ℝ) : EReal) < sigmoidExt ((s + 1 : ℝ) : EReal) :=
      Real.sigmoid_strictMono (by simp)
    linarith

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The loop of a rest point of the translation flow is a one-periodic orbit of the Hamiltonian of
its end. -/
private theorem mem_periodicSolutions_of_cylinderFlow_eq {x : cylinders ω r G J Q}
    (hx : ∀ c, cylinderFlow ω r G J Q c x = x) :
    (fun t ↦ x.val.2 (0, t)) ∈
      periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G (shiftPoint r x.val.1 (0, t)))) 1 :=
  have hx' := forall_cylinderFlow_eq_iff.1 hx
  mem_periodicSolutions_of_forall_apply_eq (H := fun t ↦ G (shiftPoint r x.val.1 (0, t)))
    (J := fun t ↦ J (shiftPoint r x.val.1 (0, t)))
    (x.property.contMDiff.mdifferentiable (by simp)) x.property.apply_add_one
    (x.property.isComplexLinearMap_of_end hx'.1) hx'.2

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The rest points are finite in number** when the one-periodic orbits in `Q` of the
Hamiltonians of the ends are isolated. -/
private theorem finite_setOf_cylinderFlow_eq [CompactSpace (cylinders ω r G J Q)]
    (hiso : ∀ σ : EReal, σ = ⊥ ∨ σ = ⊤ → ∀ y ∈
      periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G (shiftPoint r σ (0, t)))) 1,
      (∀ t, y t ∈ Q) → ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G (shiftPoint r σ (0, t)))) 1,
        (∀ t, y' t ∈ Q) → y' 0 = p → y' = y) :
    {x : cylinders ω r G J Q | ∀ c, cylinderFlow ω r G J Q c x = x}.Finite := by
  have hclosed : IsClosed {x : cylinders ω r G J Q | ∀ c, cylinderFlow ω r G J Q c x = x} :=
    TauCeti.isClosed_forall_eq (fun c ↦ (cylinderFlow ω r G J Q).continuous_toFun c)
      fun _ ↦ continuous_id
  -- Near a rest point `x`, every rest point lies over the same end and has the same orbit.
  have hloc (x : cylinders ω r G J Q) (hx : ∀ c, cylinderFlow ω r G J Q c x = x) :
      {y | (∀ c, cylinderFlow ω r G J Q c y = y) → y = x} ∈ 𝓝 x := by
    have hx' := forall_cylinderFlow_eq_iff.1 hx
    have hend : ∀ᶠ y : cylinders ω r G J Q in 𝓝 x,
        (y.val.1 = ⊥ ∨ y.val.1 = ⊤) → y.val.1 = x.val.1 := by
      have hc := (continuous_fst.comp continuous_subtypeVal).tendsto x
      rcases hx'.1 with h | h
      · filter_upwards [hc.eventually_ne (by simp [h] : _ ≠ (⊤ : EReal))] with y hy hy'
        exact (hy'.resolve_right hy).trans h.symm
      · filter_upwards [hc.eventually_ne (by simp [h] : _ ≠ (⊥ : EReal))] with y hy hy'
        exact (hy'.resolve_left hy).trans h.symm
    have hev := (((continuous_eval_const ((0 : ℝ), (0 : ℝ))).comp
      (continuous_snd.comp continuous_subtypeVal)).tendsto x).eventually
        (hiso _ hx'.1 _ (mem_periodicSolutions_of_cylinderFlow_eq hx) fun t ↦ x.property.mem _)
    filter_upwards [hend, hev] with y hye hy hyfix
    have hy' := forall_cylinderFlow_eq_iff.1 hyfix
    have horb := mem_periodicSolutions_of_cylinderFlow_eq hyfix
    rw [hye hy'.1] at horb
    refine Subtype.ext (Prod.ext (hye hy'.1) (ContinuousMap.ext fun ⟨s, t⟩ ↦ ?_))
    rw [hy'.2, hx'.2]
    exact congrFun (hy _ horb (fun t ↦ y.property.mem _) rfl) t
  exact hclosed.isCompact.finite (.of_nhdsWithin fun x hx ↦
    le_pure_iff.2 (eventually_nhdsWithin_iff.2 (hloc x hx)))

/-! ### Broken orbits of the translation flow -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The rest points between which a cylinder runs lie over the same end as the cylinder, except for
the cylinders at a finite shift, which run from `-∞` to `+∞`. -/
private theorem fst_of_mem_unstableSet_inter_stableSet {x y y' : cylinders ω r G J Q}
    (hx : x ∈ (cylinderFlow ω r G J Q).unstableSet y ∩ (cylinderFlow ω r G J Q).stableSet y') :
    (x.val.1 = ⊥ ∧ y.val.1 = ⊥ ∧ y'.val.1 = ⊥) ∨
      ((∃ s : ℝ, x.val.1 = s) ∧ y.val.1 = ⊥ ∧ y'.val.1 = ⊤) ∨
        (x.val.1 = ⊤ ∧ y.val.1 = ⊤ ∧ y'.val.1 = ⊤) := by
  have hfst (z : cylinders ω r G J Q) := (continuous_fst.comp continuous_subtypeVal).tendsto z
  have h₀ := (hfst y).comp (Flow.mem_unstableSet.1 hx.1)
  have h₁ := (hfst y').comp (Flow.mem_stableSet.1 hx.2)
  simp only [comp_def, cylinderFlow_fst] at h₀ h₁
  generalize x.val.1 = σ at h₀ h₁ ⊢
  induction σ with
  | bot =>
    simp only [EReal.bot_add, tendsto_const_nhds_iff] at h₀ h₁
    exact .inl ⟨rfl, h₀.symm, h₁.symm⟩
  | coe s =>
    simp only [← EReal.coe_add] at h₀ h₁
    exact .inr (.inl ⟨⟨s, rfl⟩, tendsto_nhds_unique h₀
      (EReal.tendsto_coe_atBot.comp (tendsto_atBot_add_const_left _ s tendsto_id)),
      tendsto_nhds_unique h₁
        (EReal.tendsto_coe_atTop.comp (tendsto_atTop_add_const_left _ s tendsto_id))⟩)
  | top =>
    simp only [EReal.top_add_coe, tendsto_const_nhds_iff] at h₀ h₁
    exact .inr (.inr ⟨rfl, h₀.symm, h₁.symm⟩)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- **Exactly one level of a broken orbit lies at a finite shift.** Along a chain of rest points
from `-∞` to `+∞`, joined by cylinders `g j`, there is one level `j₀` at a finite shift; the levels
before it lie over `-∞` and those after it over `+∞`. -/
private theorem exists_level {ℓ : ℕ} {g : Fin (ℓ + 1) → cylinders ω r G J Q}
    {y : Fin (ℓ + 2) → cylinders ω r G J Q} (hy₀ : (y 0).val.1 = ⊥)
    (hy₁ : (y (Fin.last (ℓ + 1))).val.1 = ⊤)
    (hg : ∀ j, g j ∈ (cylinderFlow ω r G J Q).unstableSet (y j.castSucc) ∩
      (cylinderFlow ω r G J Q).stableSet (y j.succ)) :
    ∃ j₀ : Fin (ℓ + 1), (∃ s : ℝ, (g j₀).val.1 = s) ∧
      (∀ i ≤ j₀.castSucc, (y i).val.1 = ⊥) ∧ (∀ i > j₀.castSucc, (y i).val.1 = ⊤) ∧
      (∀ j < j₀, (g j).val.1 = ⊥) ∧ ∀ j > j₀, (g j).val.1 = ⊤ := by
  have hcases (j : Fin (ℓ + 1)) := fst_of_mem_unstableSet_inter_stableSet (hg j)
  obtain ⟨j₀, hj₀⟩ : ∃ j, ∃ s : ℝ, (g j).val.1 = s := by
    by_contra! hne
    have hbot (i : Fin (ℓ + 2)) : (y i).val.1 = ⊥ := by
      induction i using Fin.induction with
      | zero => exact hy₀
      | succ j ih =>
        rcases hcases j with h | ⟨⟨s, hs⟩, -⟩ | h
        · exact h.2.2
        · exact absurd hs (hne j s)
        · exact absurd (ih.symm.trans h.2.1) bot_ne_top
    exact bot_ne_top ((hbot _).symm.trans hy₁)
  have hmono : Monotone fun i ↦ (y i).val.1 := Fin.monotone_iff_le_succ.2 fun j ↦ by
    rcases hcases j with h | h | h <;> simp [h.2.1, h.2.2]
  have hj₀' : (y j₀.castSucc).val.1 = ⊥ ∧ (y j₀.succ).val.1 = ⊤ := by
    obtain ⟨s, hs⟩ := hj₀
    rcases hcases j₀ with h | h | h
    · exact absurd (hs.symm.trans h.1) (EReal.coe_ne_bot s)
    · exact h.2
    · exact absurd (hs.symm.trans h.1) (EReal.coe_ne_top s)
  have hle (i) (hi : i ≤ j₀.castSucc) : (y i).val.1 = ⊥ := le_bot_iff.1 (hj₀'.1 ▸ hmono hi)
  have hgt (i) (hi : i > j₀.castSucc) : (y i).val.1 = ⊤ :=
    top_le_iff.1 (hj₀'.2 ▸ hmono (Fin.castSucc_lt_iff_succ_le.1 hi))
  refine ⟨j₀, hj₀, hle, hgt, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have h' := hle j.succ (Fin.succ_le_castSucc_iff.2 hj)
    rcases hcases j with h | h | h
    · exact h.1
    all_goals exact absurd (h'.symm.trans h.2.2) bot_ne_top
  · have h' := hgt j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hj)
    rcases hcases j with h | h | h
    · exact absurd (h.2.1.symm.trans h') bot_ne_top
    · exact absurd (h.2.1.symm.trans h') bot_ne_top
    · exact h.1

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **A cylinder at shift `0` runs between two rest points**: the stationary cylinders at `∓∞` over
the limits of its loops. Here `f` is any continuous function that decreases along the translation
flow, and strictly so off the rest points, which are finite in number. -/
private theorem exists_mem_unstableSet_inter_stableSet [CompactSpace (cylinders ω r G J Q)]
    {f : cylinders ω r G J Q → ℝ} (hf : Continuous f)
    (hanti : ∀ x, Antitone fun c ↦ f (cylinderFlow ω r G J Q c x))
    (hrest : ∀ x, (∀ c, f (cylinderFlow ω r G J Q c x) = f x) → ∀ c, cylinderFlow ω r G J Q c x = x)
    (hfin : {x : cylinders ω r G J Q | ∀ c, cylinderFlow ω r G J Q c x = x}.Finite)
    {x : cylinders ω r G J Q} (hx : x.val.1 = 0) {x₀ x₁ : ℝ → M}
    (hx₀ : ∀ t, Tendsto (fun s ↦ x.val.2 (s, t)) atBot (𝓝 (x₀ t)))
    (hx₁ : ∀ t, Tendsto (fun s ↦ x.val.2 (s, t)) atTop (𝓝 (x₁ t))) :
    ∃ p q : cylinders ω r G J Q,
      (p.val.1 = ⊥ ∧ ∀ z, p.val.2 z = x₀ z.2) ∧ (q.val.1 = ⊤ ∧ ∀ z, q.val.2 z = x₁ z.2) ∧
        x ∈ (cylinderFlow ω r G J Q).unstableSet p ∩ (cylinderFlow ω r G J Q).stableSet q := by
  obtain ⟨p, hp, hup⟩ := Flow.exists_tendsto_atBot_of_finite hf (hanti x) hrest hfin
  obtain ⟨q, hq, huq⟩ := Flow.exists_tendsto_atTop_of_finite hf (hanti x) hrest hfin
  have hmem : x ∈ (cylinderFlow ω r G J Q).unstableSet p ∩ (cylinderFlow ω r G J Q).stableSet q :=
    ⟨Flow.mem_unstableSet.2 hup, Flow.mem_stableSet.2 huq⟩
  have hfst : p.val.1 = ⊥ ∧ q.val.1 = ⊤ := by
    rcases fst_of_mem_unstableSet_inter_stableSet hmem with h | h | h
    · simp [hx] at h
    · exact h.2
    · simp [hx] at h
  refine ⟨p, q, ⟨hfst.1, fun z ↦ ?_⟩, ⟨hfst.2, fun z ↦ ?_⟩, hmem⟩
  · exact ((forall_cylinderFlow_eq_iff.1 hp).2 z.1 z.2).trans (tendsto_nhds_unique
      ((tendsto_of_tendsto_cylinderFlow hup z.2).comp (tendsto_id.prodMk tendsto_const_nhds))
      (hx₀ z.2))
  · exact ((forall_cylinderFlow_eq_iff.1 hq).2 z.1 z.2).trans (tendsto_nhds_unique
      ((tendsto_of_tendsto_cylinderFlow huq z.2).comp (tendsto_id.prodMk tendsto_const_nhds))
      (hx₁ z.2))

/-- **Convergence of cylinders at shift `0` to a broken orbit of the translation flow**, with the
level at a finite shift normalised to shift `0`. -/
private theorem IsHomotopyData.exists_subseq_brokenOrbit (h : IsHomotopyData ω α r G J Q)
    (hiso : ∀ σ : EReal, σ = ⊥ ∨ σ = ⊤ → ∀ y ∈
      periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G (shiftPoint r σ (0, t)))) 1,
      (∀ t, y t ∈ Q) → ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G (shiftPoint r σ (0, t)))) 1,
        (∀ t, y' t ∈ Q) → y' 0 = p → y' = y)
    {v : ℕ → cylinders ω r G J Q} (hv : ∀ k, (v k).val.1 = 0) {x₀ x₁ : ℝ → M}
    (hx₀ : ∀ k t, Tendsto (fun s ↦ (v k).val.2 (s, t)) atBot (𝓝 (x₀ t)))
    (hx₁ : ∀ k t, Tendsto (fun s ↦ (v k).val.2 (s, t)) atTop (𝓝 (x₁ t))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ℓ : ℕ, ∃ j₀ : Fin (ℓ + 1), ∃ τ : Fin (ℓ + 1) → ℕ → ℝ,
      ∃ g : Fin (ℓ + 1) → cylinders ω r G J Q, ∃ y : Fin (ℓ + 2) → cylinders ω r G J Q,
      ((∀ t, (y 0).val.2 (0, t) = x₀ t) ∧ ∀ t, (y (Fin.last (ℓ + 1))).val.2 (0, t) = x₁ t) ∧
      (∀ i c, cylinderFlow ω r G J Q c (y i) = y i) ∧
      ((∀ i ≤ j₀.castSucc, (y i).val.1 = ⊥) ∧ ∀ i > j₀.castSucc, (y i).val.1 = ⊤) ∧
      ((∀ j < j₀, (g j).val.1 = ⊥) ∧ (g j₀).val.1 = 0 ∧ ∀ j > j₀, (g j).val.1 = ⊤) ∧
      (∀ j, Tendsto (fun n ↦ cylinderFlow ω r G J Q (τ j n) (v (φ n))) atTop (𝓝 (g j))) ∧
      (∀ n, τ j₀ n = 0) ∧
      (∀ j : Fin ℓ, Tendsto (fun n ↦ τ j.succ n - τ j.castSucc n) atTop atTop) ∧
      (∀ j, g j ∈ (cylinderFlow ω r G J Q).unstableSet (y j.castSucc) ∩
        (cylinderFlow ω r G J Q).stableSet (y j.succ)) ∧
      ∀ j ≠ j₀, action α r G (y j.succ).val < action α r G (y j.castSucc).val := by
  obtain ⟨hcompact, hfirst⟩ := h.compactSpace_cylinders
  obtain ⟨m, hm⟩ := h.exists_forall_fderiv_nonneg
  have hcont : Continuous fun x : cylinders ω r G J Q ↦
      action α r G x.val - (m + 1) * sigmoidExt x.val.1 :=
    h.continuous_action.sub (continuous_const.mul
      (continuous_sigmoidExt.comp (continuous_fst.comp continuous_subtypeVal)))
  have hanti := h.antitone_action_sub (hm (m + 1) (by linarith))
  have hrest := h.cylinderFlow_eq_of_forall_eq (hm m le_rfl)
  have hfin := finite_setOf_cylinderFlow_eq (J := J) hiso
  choose p q hp hq hpq using fun k ↦
    exists_mem_unstableSet_inter_stableSet hcont hanti hrest hfin (hv k) (hx₀ k) (hx₁ k)
  have hp' (k : ℕ) : p k = p 0 := Subtype.ext (Prod.ext ((hp k).1.trans (hp 0).1.symm)
    (ContinuousMap.ext fun z ↦ ((hp k).2 z).trans ((hp 0).2 z).symm))
  have hq' (k : ℕ) : q k = q 0 := Subtype.ext (Prod.ext ((hq k).1.trans (hq 0).1.symm)
    (ContinuousMap.ext fun z ↦ ((hq k).2 z).trans ((hq 0).2 z).symm))
  obtain ⟨φ, hφ, ℓ, τ, g, y, hy0, hyl, hy, hconv, hdiv, hg, hlt⟩ :=
    Flow.exists_subseq_forall_tendsto_mem_unstableSet_inter_stableSet hcont hanti hrest hfin
      (x := v) (fun h' ↦ bot_ne_top
        ((hp 0).1.symm.trans ((congrArg (fun x ↦ x.val.1) h').trans (hq 0).1)))
      fun k ↦ hp' k ▸ hq' k ▸ hpq k
  obtain ⟨j₀, ⟨s, hs⟩, hle, hgt, hgle, hggt⟩ := exists_level (hy0 ▸ (hp 0).1) (hyl ▸ (hq 0).1) hg
  -- The shifts of the level `j₀` converge to `s`; subtract them from all shifts.
  have hτ : Tendsto (τ j₀) atTop (𝓝 s) := by
    have h' := ((continuous_fst.comp continuous_subtypeVal).tendsto (g j₀)).comp (hconv j₀)
    simpa only [comp_def, cylinderFlow_fst, hv, zero_add, hs, EReal.tendsto_coe] using h'
  refine ⟨φ, hφ, ℓ, j₀, fun j n ↦ τ j n - τ j₀ n, fun j ↦ cylinderFlow ω r G J Q (-s) (g j), y,
    ⟨fun t ↦ by rw [hy0, (hp 0).2], fun t ↦ by rw [hyl, (hq 0).2]⟩, fun i c ↦ hy i c, ⟨hle, hgt⟩,
    ⟨fun j hj ↦ ?_, ?_, fun j hj ↦ ?_⟩, fun j ↦ ?_, fun n ↦ sub_self _, fun j ↦ ?_, fun j ↦
      ⟨Flow.isInvariant_unstableSet _ _ _ (hg j).1, Flow.isInvariant_stableSet _ _ _ (hg j).2⟩,
    fun j hj ↦ ?_⟩
  · simp [cylinderFlow_fst, hgle j hj]
  · rw [cylinderFlow_fst, hs, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
  · simp [cylinderFlow_fst, hggt j hj]
  · refine (((cylinderFlow ω r G J Q).cont'.tendsto (-s, g j)).comp
      (hτ.neg.prodMk_nhds (hconv j))).congr fun n ↦ ?_
    change cylinderFlow ω r G J Q (-τ j₀ n) (cylinderFlow ω r G J Q (τ j n) (v (φ n))) = _
    rw [← Flow.map_add, neg_add_eq_sub]
  · simpa only [sub_sub_sub_cancel_right] using hdiv j
  · have h' := (hlt j).1.trans (hlt j).2
    have hfst : (y j.succ).val.1 = (y j.castSucc).val.1 := by
      rcases hj.lt_or_gt with hj | hj
      · rw [hle _ (Fin.succ_le_castSucc_iff.2 hj),
          hle _ (Fin.castSucc_le_castSucc_iff.2 hj.le)]
      · rw [hgt _ (Fin.castSucc_lt_castSucc_iff.2 hj),
          hgt _ ((Fin.castSucc_lt_castSucc_iff.2 hj).trans j.castSucc_lt_succ)]
    rw [hfst] at h'
    linarith

omit [I.Boundaryless] [T2Space M] in
/-- **The energy of a cylinder at shift `0`** is the difference of the limits of its action, minus
the integral of `∂ₛG` along it. -/
private theorem IsHomotopyData.lintegral_of_fst_eq_zero (h : IsHomotopyData ω α r G J Q)
    {H₀ H₁ : ℝ → M → ℝ} {a b : ℝ} (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t)
    (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t)
    (x : cylinders ω r G J Q) (hx : x.val.1 = 0) {A₀ A₁ : ℝ}
    (h₀ : Tendsto (fun c ↦ action α r G (cylinderFlow ω r G J Q c x).val) atBot (𝓝 A₀))
    (h₁ : Tendsto (fun c ↦ action α r G (cylinderFlow ω r G J Q c x).val) atTop (𝓝 A₁)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) G x.val.2 z) =
      ENNReal.ofReal (A₀ - A₁ -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (x.val.2 z)) z stdComplexLineReal) := by
  have hpt (z : ℝ × ℝ) : shiftPoint r x.val.1 z = z := by rw [hx, shiftPoint_zero]
  simp only [action_cylinderFlow, hpt] at h₀ h₁
  have hG := h.contMDiff.of_le (m := 1) (by simp)
  rw [← Floer.setIntegral_univ_prod_fderiv_eq_setIntegral_Icc_prod hG₀ hG₁ x.val.2]
  exact h.isNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_sub_integral_of_mextDeriv_eq
    h.mextDeriv_eq hG (x.property.contMDiff.of_le (by simp))
    (fun z ↦ x.property.apply_add_one z.1 z.2) (fun z ↦ J z (x.val.2 z)) (fun z _ ↦ h.tames _ _)
    (fun z _ ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (by
      simpa only [hpt] using x.property.isComplexLinearMap z))
    (Floer.integrableOn_univ_prod_fderiv hG (x.property.contMDiff.of_le (by simp)) hG₀ hG₁) h₀ h₁

omit [I.Boundaryless] [T2Space M] in
/-- **The levels over an end** are Floer cylinders of the data of that end, and their energy is the
drop of the action. -/
private theorem IsHomotopyData.level_of_end (h : IsHomotopyData ω α r G J Q)
    (hcont : Continuous fun x : cylinders ω r G J Q ↦ action α r G x.val)
    {x y y' : cylinders ω r G J Q} (hσ : σ = ⊥ ∨ σ = ⊤) (hx : x.val.1 = σ) (hy : y.val.1 = σ)
    (hy' : y'.val.1 = σ)
    (hxy : x ∈ (cylinderFlow ω r G J Q).unstableSet y ∩ (cylinderFlow ω r G J Q).stableSet y')
    (hlt : action α r G y'.val < action α r G y.val) {K : ℝ → M → ℝ}
    {J' : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hK : ∀ t, G (shiftPoint r σ (0, t)) = K t) (hJ' : ∀ t, J (shiftPoint r σ (0, t)) = J' t) :
    (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' z.2 (x.val.2 z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ K w.2) x.val.2 z).toLinearMap) ∧
      -pathIntegral α.val (fun t ↦ y'.val.2 (0, t)) 0 1 - ∫ t in 0..1, K t (y'.val.2 (0, t)) <
        -pathIntegral α.val (fun t ↦ y.val.2 (0, t)) 0 1 - ∫ t in 0..1, K t (y.val.2 (0, t)) ∧
      ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ K w.2) x.val.2 z) =
        ENNReal.ofReal
          ((-pathIntegral α.val (fun t ↦ y.val.2 (0, t)) 0 1 - ∫ t in 0..1, K t (y.val.2 (0, t))) -
            (-pathIntegral α.val (fun t ↦ y'.val.2 (0, t)) 0 1 -
              ∫ t in 0..1, K t (y'.val.2 (0, t)))) := by
  have hE := h.lintegral_of_end x (hx ▸ hσ)
    ((hcont.tendsto _).comp (Flow.mem_unstableSet.1 hxy.1))
    ((hcont.tendsto _).comp (Flow.mem_stableSet.1 hxy.2))
  have hfl := x.property.isComplexLinearMap_of_end (hx ▸ hσ)
  simp only [action, hx, hy, hy', hK, hJ'] at hE hfl hlt
  exact ⟨hfl, hlt, hE⟩

/-- Data that are constant for `s ≤ a` and for `s ≥ b` are constant for `s ≤ -r` and for `s ≥ r`
as soon as `-r ≤ a` and `b ≤ r`. -/
private theorem apply_clamp_of_ends {X : Type*} {D : ℝ × ℝ → X} {D₀ D₁ : ℝ → X} {a b : ℝ}
    (hD₀ : ∀ s ≤ a, ∀ t, D (s, t) = D₀ t) (hD₁ : ∀ s ≥ b, ∀ t, D (s, t) = D₁ t)
    (ha : -r ≤ a) (hb : b ≤ r) (s t : ℝ) : D (EReal.clamp r s, t) = D (s, t) := by
  rw [EReal.clamp_coe]
  exact congrFun (IccExtend_eq_self (neg_le_self r.coe_nonneg) (fun s ↦ D (s, t))
    (fun s hs ↦ (hD₀ s (hs.le.trans ha) t).trans (hD₀ _ ha t).symm)
    fun s hs ↦ (hD₁ s (hb.trans hs.le) t).trans (hD₁ _ hb t).symm) s

omit [I.Boundaryless] [T2Space M] in
/-- A homotopy between data `(H₀, J₀)` and `(H₁, J₁)` satisfies the standing hypotheses for some
`r`, with the data of the ends at the shifts `∓∞`. -/
private theorem exists_isHomotopyData (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hQ : IsCompact Q) (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry G))
    {H₀ H₁ : ℝ → M → ℝ} {a b : ℝ} (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t)
    (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t)
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
      (univ ×ˢ (extChartAt I β).target))
    {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ₀ : ∀ s ≤ a, ∀ t, J (s, t) = J₀ t) (hJ₁ : ∀ s ≥ b, ∀ t, J (s, t) = J₁ t)
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) :
    ∃ r : ℝ≥0, IsHomotopyData ω α r G J Q ∧
      ((∀ t, G (shiftPoint r ⊥ (0, t)) = H₀ t) ∧ ∀ t, J (shiftPoint r ⊥ (0, t)) = J₀ t) ∧
      (∀ t, G (shiftPoint r ⊤ (0, t)) = H₁ t) ∧ ∀ t, J (shiftPoint r ⊤ (0, t)) = J₁ t := by
  -- Choose a symmetric interval `[-r, r]` containing `[a, b]`.
  let r : ℝ≥0 := ⟨max |a| |b|, (abs_nonneg a).trans (le_max_left _ _)⟩
  have ha : -(r : ℝ) ≤ a := neg_le.2 ((neg_le_abs a).trans (le_max_left |a| |b|))
  have hb : b ≤ r := (le_abs_self b).trans (le_max_right |a| |b|)
  exact ⟨r, ⟨hω, hα, hQ, hG, apply_clamp_of_ends hG₀ hG₁ ha hb, hJ,
    apply_clamp_of_ends hJ₀ hJ₁ ha hb, hJt⟩, ⟨hG₀ _ ha, hJ₀ _ ha⟩, hG₁ _ hb, hJ₁ _ hb⟩

omit [T2Space M] in
/-- The solutions of the Floer equation of `(G, J)` with values in `Q` are the cylinders at shift
`0`, by elliptic regularity. -/
private theorem IsHomotopyData.isCylinder_zero (h : IsHomotopyData ω α r G J Q) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (huQ : ∀ z, u z ∈ Q)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) G u z).toLinearMap) : IsCylinder ω r G J Q 0 u := by
  refine ⟨?_, hper, huQ, fun z ↦ by simpa only [shiftPoint_zero] using hfl z⟩
  rw [← contMDiffOn_univ]
  exact ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv isOpen_univ h.contDiffOn
    (fun β ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω β)
    (fun β ↦ h.isNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt (n := ⊤)
      (fun z _ x ↦ h.contMDiff (z, x)) β) hu.contMDiffOn fun z _ ↦ hfl z

/-- Convergence of translates in the space of shifted cylinders, as convergence of maps. -/
private theorem IsHomotopyData.tendsto_translates (h : IsHomotopyData ω α r G J Q) {F : Type*}
    [UniformSpace F] {e : M → F} (he : Continuous e) {x : ℕ → cylinders ω r G J Q} {o : ℕ → ℝ}
    {y : cylinders ω r G J Q}
    (hy : Tendsto (fun n ↦ cylinderFlow ω r G J Q (o n) (x n)) atTop (𝓝 y)) :
    TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ (x n).val.2 (z + (o n, 0))) (e ∘ y.val.2) atTop ∧
      (∀ z, Tendsto (fun n ↦ (x n).val.2 (z + (o n, 0))) atTop (𝓝 (y.val.2 z))) ∧
      ∀ p ∈ Q, TendstoLocallyUniformlyOn
        (fun n ↦ fderiv ℝ (extChartAt I p ∘ fun z ↦ (x n).val.2 (z + (o n, 0))))
        (fderiv ℝ (extChartAt I p ∘ y.val.2)) atTop (y.val.2 ⁻¹' (extChartAt I p).source) := by
  have hcoe (n : ℕ) : ⇑(cylinderFlow ω r G J Q (o n) (x n)).val.2 =
      fun z ↦ (x n).val.2 (z + (o n, 0)) := funext fun z ↦ cylinderFlow_apply (o n) (x n) z
  refine ⟨?_, fun z ↦ ?_, fun p hp ↦ by simpa only [hcoe] using (h.tendstoC1 hy).2 p hp⟩
  · have h' := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1
      ((((ContinuousMap.continuous_postcomp ⟨e, he⟩).comp
        (continuous_snd.comp continuous_subtypeVal)).tendsto _).comp hy)
    simpa only [comp_def, ContinuousMap.coe_comp, ContinuousMap.coe_mk, hcoe] using h'
  · have h' := (((continuous_eval_const z).comp
      (continuous_snd.comp continuous_subtypeVal)).tendsto y).comp hy
    simpa only [comp_def, hcoe] using h'

/-- **Continuation cylinders in a compact subset of an exact manifold converge to broken
trajectories.** Let `ω = dα` be a nondegenerate exact two-form on `M` and let `Q ⊆ M` be compact.
Let `G(s, t)` be a smooth homotopy of time-dependent Hamiltonians, equal to `H₀` for `s ≤ a` and to
`H₁` for `s ≥ b`, and let `J(s, t)` be a smooth family of almost complex structures tamed by `ω`,
equal to `J₀` for `s ≤ a` and to `J₁` for `s ≥ b`. Let the one-periodic orbits of `H₀` in `Q` be
isolated at `t = 0` among those in `Q`, as they are when they are nondegenerate
(`forall_mem_periodicSolutions_hamiltonianVectorField_eventually_eq`), and similarly for `H₁`. Let
`e : M → F` be a continuous map into a uniform space.

Let `u_k : ℝ × ℝ → M` be `C¹` solutions of the Floer equation
`∂ₛu + J(s, t, u) (∂ₜu - X_{G(s, t)}(u)) = 0`, of period one in `t`, with values in `Q`, whose loops
converge pointwise to `x₀` as `s → -∞` and to `x₁` as `s → ∞`. Then there are a subsequence `φ`, a
number `ℓ`, a distinguished level `j₀ ≤ ℓ`, shifts `τ 0, …, τ ℓ`, maps `g 0, …, g ℓ` and loops
`x₀ = y 0, y 1, …, y (ℓ + 1) = x₁` in `Q`, such that:

* `y 0, …, y j₀` are one-periodic orbits of `H₀`, and `y (j₀ + 1), …, y (ℓ + 1)` of `H₁`;
* the translates `(s, t) ↦ u_{φ n} (s + τ j n, t)` converge to `g j`, locally uniformly after `e`,
  pointwise in `M` and in `C¹` in the charts at points of `Q`; the shift `τ j₀` is `0`, and
  `τ (j + 1) n - τ j n → ∞`;
* each `g j` is smooth, of period one in `t` and with values in `Q`, and its loops converge to `y j`
  as `s → -∞` and to `y (j + 1)` as `s → ∞`;
* for `j < j₀` the map `g j` is a Floer cylinder of `(H₀, J₀)`, along which the action
  `A_{H₀}(x) = -∫_x α - ∫₀¹ H₀(t, x(t)) dt` drops strictly, by the energy of `g j`; similarly for
  `j > j₀` and `(H₁, J₁)`;
* the map `g j₀` solves the Floer equation of `(G, J)`, so it is a continuation cylinder, and its
  energy is `A_{H₀}(y j₀) - A_{H₁}(y (j₀ + 1)) - ∫ ∂ₛG`, for the integral over `[a, b] × [0, 1]`
  along `g j₀`.

The loops `x₀` and `x₁` may agree, and no bound on the energies of the `u_k` is assumed. -/
theorem exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_ends_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry G)) {H₀ H₁ : ℝ → M → ℝ}
    {a b : ℝ} (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t) (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t)
    (hiso₀ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
      (∀ t, x t ∈ Q) → ∀ᶠ p in 𝓝 (x 0),
        ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
          (∀ t, x' t ∈ Q) → x' 0 = p → x' = x)
    (hiso₁ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      (∀ t, x t ∈ Q) → ∀ᶠ p in 𝓝 (x 0),
        ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
          (∀ t, x' t ∈ Q) → x' 0 = p → x' = x)
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
      (univ ×ˢ (extChartAt I β).target))
    {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ₀ : ∀ s ≤ a, ∀ t, J (s, t) = J₀ t) (hJ₁ : ∀ s ≥ b, ∀ t, J (s, t) = J₁ t)
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {F : Type*} [UniformSpace F]
    {e : M → F} (he : Continuous e) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t)) (huQ : ∀ k z, u k z ∈ Q)
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) G (u k) z).toLinearMap) {x₀ x₁ : ℝ → M}
    (hx₀ : ∀ k t, Tendsto (fun s ↦ u k (s, t)) atBot (𝓝 (x₀ t)))
    (hx₁ : ∀ k t, Tendsto (fun s ↦ u k (s, t)) atTop (𝓝 (x₁ t))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ℓ : ℕ, ∃ j₀ : Fin (ℓ + 1), ∃ τ : Fin (ℓ + 1) → ℕ → ℝ,
      ∃ g : Fin (ℓ + 1) → ℝ × ℝ → M, ∃ y : Fin (ℓ + 2) → ℝ → M,
      y 0 = x₀ ∧ y (Fin.last (ℓ + 1)) = x₁ ∧ (∀ i t, y i t ∈ Q) ∧
      (∀ i ≤ j₀.castSucc, y i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1) ∧
      (∀ i > j₀.castSucc, y i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1) ∧
      (∀ j, TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (τ j n, 0))) (e ∘ g j)
          atTop ∧
        (∀ z, Tendsto (fun n ↦ u (φ n) (z + (τ j n, 0))) atTop (𝓝 (g j z))) ∧
        ∀ x ∈ Q, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I x ∘ fun z ↦ u (φ n) (z + (τ j n, 0))))
          (fderiv ℝ (extChartAt I x ∘ g j)) atTop (g j ⁻¹' (extChartAt I x).source)) ∧
      (∀ n, τ j₀ n = 0) ∧
      (∀ j : Fin ℓ, Tendsto (fun n ↦ τ j.succ n - τ j.castSucc n) atTop atTop) ∧
      (∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (g j) ∧ (∀ s t, g j (s, t + 1) = g j (s, t)) ∧
        ∀ z, g j z ∈ Q) ∧
      (∀ j t, Tendsto (g j) (atBot ×ˢ 𝓝 t) (𝓝 (y j.castSucc t)) ∧
        Tendsto (g j) (atTop ×ˢ 𝓝 t) (𝓝 (y j.succ t))) ∧
      (∀ j < j₀, (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀ z.2 (g j z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H₀ w.2) (g j) z).toLinearMap) ∧
        -pathIntegral α.val (y j.succ) 0 1 - ∫ t in 0..1, H₀ t (y j.succ t) <
          -pathIntegral α.val (y j.castSucc) 0 1 - ∫ t in 0..1, H₀ t (y j.castSucc t) ∧
        ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₀ w.2) (g j) z) =
          ENNReal.ofReal
            ((-pathIntegral α.val (y j.castSucc) 0 1 - ∫ t in 0..1, H₀ t (y j.castSucc t)) -
              (-pathIntegral α.val (y j.succ) 0 1 - ∫ t in 0..1, H₀ t (y j.succ t)))) ∧
      ((∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (g j₀ z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) G (g j₀) z).toLinearMap) ∧
        ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) G (g j₀) z) =
          ENNReal.ofReal
            ((-pathIntegral α.val (y j₀.castSucc) 0 1 - ∫ t in 0..1, H₀ t (y j₀.castSucc t)) -
              (-pathIntegral α.val (y j₀.succ) 0 1 - ∫ t in 0..1, H₁ t (y j₀.succ t)) -
              ∫ z in Icc a b ×ˢ Icc 0 1,
                fderiv ℝ (fun w ↦ G w (g j₀ z)) z stdComplexLineReal)) ∧
      ∀ j > j₀, (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₁ z.2 (g j z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (g j) z).toLinearMap) ∧
        -pathIntegral α.val (y j.succ) 0 1 - ∫ t in 0..1, H₁ t (y j.succ t) <
          -pathIntegral α.val (y j.castSucc) 0 1 - ∫ t in 0..1, H₁ t (y j.castSucc t) ∧
        ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (g j) z) =
          ENNReal.ofReal
            ((-pathIntegral α.val (y j.castSucc) 0 1 - ∫ t in 0..1, H₁ t (y j.castSucc t)) -
              (-pathIntegral α.val (y j.succ) 0 1 - ∫ t in 0..1, H₁ t (y j.succ t))) := by
  obtain ⟨r, h, ⟨hGb, hJb⟩, hGt, hJt'⟩ :=
    exists_isHomotopyData hω hα hQ hG hG₀ hG₁ hJ hJ₀ hJ₁ hJt
  let v (k : ℕ) : cylinders ω r G J Q :=
    ⟨(0, ⟨u k, (hu k).continuous⟩), h.isCylinder_zero (hu k) (hper k) (huQ k) (hfl k)⟩
  obtain ⟨φ, hφ, ℓ, j₀, τ, g, y, ⟨hy0, hyl⟩, hy, ⟨hle, hgt⟩, ⟨hgle, hg0, hggt⟩, hconv, hτ, hdiv,
    hg, hlt⟩ := h.exists_subseq_brokenOrbit (by
      rintro σ (rfl | rfl)
      · simpa only [hGb] using hiso₀
      · simpa only [hGt] using hiso₁) (v := v) (fun _ ↦ rfl) hx₀ hx₁
  refine ⟨φ, hφ, ℓ, j₀, τ, fun j ↦ (g j).val.2, fun i t ↦ (y i).val.2 (0, t), funext hy0,
    funext hyl, fun i t ↦ (y i).property.mem _, fun i hi ↦ ?_, fun i hi ↦ ?_,
    fun j ↦ h.tendsto_translates he (hconv j), hτ, hdiv,
    fun j ↦ ⟨(g j).property.contMDiff, (g j).property.apply_add_one, (g j).property.mem⟩,
    fun j t ↦ ⟨tendsto_of_tendsto_cylinderFlow (Flow.mem_unstableSet.1 (hg j).1) t,
      tendsto_of_tendsto_cylinderFlow (Flow.mem_stableSet.1 (hg j).2) t⟩,
    fun j hj ↦ h.level_of_end h.continuous_action (.inl rfl) (hgle j hj)
      (hle _ (Fin.castSucc_le_castSucc_iff.2 hj.le)) (hle _ (Fin.succ_le_castSucc_iff.2 hj))
      (hg j) (hlt j hj.ne) hGb hJb, ⟨?_, ?_⟩,
    fun j hj ↦ h.level_of_end h.continuous_action (.inr rfl) (hggt j hj)
      (hgt _ (Fin.castSucc_lt_castSucc_iff.2 hj))
      (hgt _ ((Fin.castSucc_lt_castSucc_iff.2 hj).trans j.castSucc_lt_succ))
      (hg j) (hlt j hj.ne') hGt hJt'⟩
  · simpa only [hle i hi, hGb] using mem_periodicSolutions_of_cylinderFlow_eq (hy i)
  · simpa only [hgt i hi, hGt] using mem_periodicSolutions_of_cylinderFlow_eq (hy i)
  · simpa only [hg0, shiftPoint_zero] using (g j₀).property.isComplexLinearMap
  · have hE := h.lintegral_of_fst_eq_zero hG₀ hG₁ (g j₀) hg0
      ((h.continuous_action.tendsto _).comp (Flow.mem_unstableSet.1 (hg j₀).1))
      ((h.continuous_action.tendsto _).comp (Flow.mem_stableSet.1 (hg j₀).2))
    simpa only [action, hle _ le_rfl, hgt _ j₀.castSucc_lt_succ, hGb, hGt] using hE

end TauCeti.SmoothTwoForm.IsNondegenerate
