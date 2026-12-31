/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Translation
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Exact
public import TauCeti.Topology.Instances.EReal.Clamp
public import TauCeti.Topology.Instances.EReal.Flow
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.CompactOpen
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The space of shifted continuation cylinders

Let `ω = dα` be a nondegenerate exact two-form on a manifold `M`. Let `G(s, t)` be a homotopy of
time-dependent Hamiltonians and `J(s, t)` a homotopy of almost complex structures tamed by `ω`,
both constant in `s` for `s ≤ -r` and for `s ≥ r`. The Floer equation of this homotopy, for maps
`u : ℝ × ℝ → M` of period one in `t`, is `∂ₛu + J(s, t, u) (∂ₜu - X_{G(s, t)}(u)) = 0`.

This equation is not invariant under translations in `s`: the translate of a solution by `c` solves
the equation of the data `G(s + c, t)`, `J(s + c, t)`. So consider all pairs `(σ, u)` of a shift
`σ ∈ [-∞, ∞]` and a solution `u` for the data shifted by `σ`, where the data shifted by `-∞` and by
`∞` are those of the two ends. Translation is a flow on the space of these pairs. Over `σ = -∞` and
`σ = ∞` the pairs are the Floer cylinders of the two ends, and at the shift `0` they are the
solutions for `(G, J)` itself. No limits are prescribed as `s → ±∞`: the continuation cylinders
between two given orbits (`TauCeti.SmoothTwoForm.IsContinuationCylinder`) are the solutions at the
shift `0` with these limits, see
`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Exact.ConnectingOrbit`.

This file proves that the pairs whose cylinder takes its values in a compact set `Q ⊆ M` form a
compact metrizable space. The data shifted by `σₙ → ±∞` agree with those of the end on larger and
larger windows, and exactness excludes bubbles. Convergence in this space is convergence of the
shifts together with pointwise convergence of the maps, and it implies convergence in `C¹` on
compact sets.

## Main definitions

* `Floer.shiftPoint r σ`: the point at which the data are read when they are shifted by `σ`.
* `SmoothTwoForm.IsNondegenerate.IsFloerHomotopy`: smooth data `(G, J)`, with `J` tamed, that are
  constant for `s ≤ -r` and for `s ≥ r`.
* `SmoothTwoForm.IsShiftedFloerCylinder`: the smooth solutions, of period one in `t` and with values
  in `Q`, for the data shifted by `σ`.
* `SmoothTwoForm.shiftedCylinderSpace`: the space of pairs `(σ, u)`.
* `SmoothTwoForm.shiftedCylinderFlow`: the translation flow on this space.

## Main results

* `SmoothTwoForm.IsNondegenerate.exists_isFloerHomotopy`: a homotopy that is constant for `s ≤ a`
  and for `s ≥ b` satisfies `IsFloerHomotopy` for some `r`.
* `SmoothTwoForm.forall_shiftedCylinderFlow_eq_iff`: the rest points of the flow are the cylinders
  over `±∞` that do not depend on `s`.
* `SmoothTwoForm.tendsto_shiftedCylinderFlow_iff_forall_tendsto_prod`: the translates of a cylinder
  converge to a rest point exactly when its shifts and its loops do, for any set `Q`.
* `SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.isShiftedFloerCylinder_of_contMDiff_one`: `C¹`
  solutions for the shifted data are smooth.
* `SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.compactSpace_shiftedCylinderSpace`: the space of
  shifted cylinders is compact.
* `isClosedEmbedding_fst_coe_snd_shiftedCylinderSpace`, in the namespace
  `SmoothTwoForm.IsNondegenerate.IsFloerHomotopy`: its topology is that of convergence of
  the shifts and pointwise convergence of the maps.
* `SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.tendstoLocallyUniformlyOn_fderiv_of_tendsto`:
  convergent shifted cylinders converge in `C¹` in the charts of `M`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps and compactness.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer, 2014,
  Chapter 11, on continuation maps.
-/

public section

open Filter Function Set Topology TopologicalSpace
open scoped Manifold NNReal

namespace TauCeti

namespace Floer

variable {r : ℝ≥0} {σ : EReal}

/-! ### Data shifted by an extended real -/

/-- The point at which the data of a homotopy, constant for `s ≤ -r` and for `s ≥ r`, are read when
they are shifted by `σ ∈ [-∞, ∞]`: this is `(s + σ, t)` for real `σ`, and `(∓r, t)` for
`σ = ∓∞`. -/
noncomputable def shiftPoint (r : ℝ≥0) (σ : EReal) : ℝ × ℝ → ℝ × ℝ :=
  EReal.rec (fun z ↦ (-r, z.2)) (fun c z ↦ z + (c, 0)) (fun z ↦ (r, z.2)) σ

@[simp]
theorem shiftPoint_bot (z : ℝ × ℝ) : shiftPoint r ⊥ z = (-(r : ℝ), z.2) :=
  (rfl)

@[simp]
theorem shiftPoint_coe (c : ℝ) (z : ℝ × ℝ) : shiftPoint r c z = z + (c, 0) :=
  (rfl)

@[simp]
theorem shiftPoint_zero (z : ℝ × ℝ) : shiftPoint r 0 z = z := by
  rw [← EReal.coe_zero, shiftPoint_coe, Prod.mk_zero_zero, add_zero]

@[simp]
theorem shiftPoint_top (z : ℝ × ℝ) : shiftPoint r ⊤ z = ((r : ℝ), z.2) :=
  (rfl)

/-- Shifting by `σ ∈ [-∞, ∞]` is smooth in `(s, t)`. -/
theorem contDiff_shiftPoint : ContDiff ℝ (⊤ : ℕ∞) (shiftPoint r σ) := by
  induction σ with
  | bot => simpa only [funext shiftPoint_bot] using contDiff_const.prodMk contDiff_snd
  | coe c => simpa only [funext (shiftPoint_coe c)] using contDiff_fun_id.add contDiff_const
  | top => simpa only [funext shiftPoint_top] using contDiff_const.prodMk contDiff_snd

/-- Shifting by `σ + c` is translating by `c` and then shifting by `σ`. -/
theorem shiftPoint_add_coe (c : ℝ) (z : ℝ × ℝ) :
    shiftPoint r (σ + c) z = shiftPoint r σ (z + (c, 0)) := by
  induction σ with
  | bot => simp [shiftPoint_bot]
  | coe b =>
    rw [← EReal.coe_add, add_comm b, shiftPoint_coe, shiftPoint_coe, add_assoc,
      Prod.mk_add_mk c, add_zero]
  | top => simp [shiftPoint_top]

/-- Data that are constant for `s ≤ -r` and for `s ≥ r`, shifted by `σ`, are the data at
`(s + σ, t)`, with `s + σ` truncated to `[-r, r]`. This point depends continuously on `σ`. -/
theorem apply_shiftPoint_eq_apply_clamp {X : Type*} {D : ℝ × ℝ → X}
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
theorem eventually_apply_shiftPoint_eq {X ι : Type*} {l : Filter ι} {D : ℝ × ℝ → X}
    (hD : ∀ s t : ℝ, D (EReal.clamp r s, t) = D (s, t)) {τ : ι → EReal} (hτ : Tendsto τ l (𝓝 σ))
    (hσ : σ = ⊥ ∨ σ = ⊤) (A : ℝ) :
    ∀ᶠ i in l, ∀ z : ℝ × ℝ, |z.1| < A → D (shiftPoint r (τ i) z) = D (shiftPoint r σ z) := by
  filter_upwards [EReal.eventually_forall_clamp_coe_add_eq hτ hσ r A] with i hi z hz
  rw [apply_shiftPoint_eq_apply_clamp hD, apply_shiftPoint_eq_apply_clamp hD, hi z.1 hz]
  rcases hσ with rfl | rfl <;> simp

/-- The data at `±∞` do not depend on `s`. -/
theorem shiftPoint_eq_of_eq_bot_or_eq_top (hσ : σ = ⊥ ∨ σ = ⊤) (z : ℝ × ℝ) :
    shiftPoint r σ z = shiftPoint r σ (0, z.2) := by
  rcases hσ with rfl | rfl <;> simp only [shiftPoint_bot, shiftPoint_top]

/-- Data that are constant for `s ≤ a` and for `s ≥ b` are constant for `s ≤ -r` and for `s ≥ r`
as soon as `-r ≤ a` and `b ≤ r`. -/
theorem apply_clamp_eq_of_forall_le_of_forall_ge {X : Type*} {D : ℝ × ℝ → X} {D₀ D₁ : ℝ → X}
    {a b : ℝ} (hD₀ : ∀ s ≤ a, ∀ t, D (s, t) = D₀ t) (hD₁ : ∀ s ≥ b, ∀ t, D (s, t) = D₁ t)
    (ha : -r ≤ a) (hb : b ≤ r) (s t : ℝ) : D (EReal.clamp r s, t) = D (s, t) := by
  rw [EReal.clamp_coe]
  have h := congrFun (IccExtend_eq_self (neg_le_self r.coe_nonneg) (fun s ↦ D (s, t))
    (fun s hs ↦ (hD₀ s (hs.le.trans ha) t).trans (hD₀ _ ha t).symm)
    fun s hs ↦ (hD₁ s (hb.trans hs.le) t).trans (hD₁ _ hb t).symm) s
  rwa [IccExtend_apply] at h

end Floer

namespace SmoothTwoForm

open Floer

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
  {G : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Q : Set M} {f : M → V} {r : ℝ≥0} {σ : EReal}

/-! ### The space of shifted cylinders -/

/-- **Shifted Floer cylinders.** The smooth maps `u : ℝ × ℝ → M` of period one in `t`, with values
in `Q`, that solve the Floer equation of the data `(G, J)` shifted by `σ ∈ [-∞, ∞]`. -/
structure IsShiftedFloerCylinder (ω : SmoothTwoForm I M) (r : ℝ≥0) (G : ℝ × ℝ → M → ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M) (σ : EReal)
    (u : ℝ × ℝ → M) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u
  /-- The map has period one in `t`. -/
  apply_add_one : ∀ s t, u (s, t + 1) = u (s, t)
  /-- The map takes its values in `Q`. -/
  mem : ∀ z, u z ∈ Q
  /-- The map solves the Floer equation of the shifted data. -/
  isComplexLinearMap : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
    (J (shiftPoint r σ z) (u z))
    (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ G (shiftPoint r σ w)) u z).toLinearMap

/-- Over `±∞` the shifted cylinders solve the Floer equation of a datum that does not depend on
`s`. -/
theorem IsShiftedFloerCylinder.isComplexLinearMap_of_eq_bot_or_eq_top {u : ℝ × ℝ → M}
    (hu : IsShiftedFloerCylinder ω r G J Q σ u) (hσ : σ = ⊥ ∨ σ = ⊤) (z : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (shiftPoint r σ (0, z.2)) (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ G (shiftPoint r σ (0, w.2))) u z).toLinearMap := by
  simpa only [shiftPoint_eq_of_eq_bot_or_eq_top hσ (_, _)] using hu.isComplexLinearMap z

/-- The **space of shifted cylinders** with values in `Q`: the pairs of a shift `σ ∈ [-∞, ∞]` and a
cylinder solving the Floer equation of the data shifted by `σ`, as a subset of `[-∞, ∞]` times the
space of continuous maps with the compact-open topology. -/
def shiftedCylinderSpace (ω : SmoothTwoForm I M) (r : ℝ≥0) (G : ℝ × ℝ → M → ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M) :
    Set (EReal × C(ℝ × ℝ, M)) :=
  {x | IsShiftedFloerCylinder ω r G J Q x.1 x.2}

@[simp]
theorem mem_shiftedCylinderSpace {x : EReal × C(ℝ × ℝ, M)} :
    x ∈ shiftedCylinderSpace ω r G J Q ↔ IsShiftedFloerCylinder ω r G J Q x.1 x.2 :=
  Iff.rfl

/-- The second component of a point of the space of shifted cylinders is a cylinder for the data
shifted by the first. -/
theorem isShiftedFloerCylinder_val (x : shiftedCylinderSpace ω r G J Q) :
    IsShiftedFloerCylinder ω r G J Q x.val.1 x.val.2 :=
  x.property

/-- Two points of the space of shifted cylinders are equal if their shifts and their maps agree. -/
theorem shiftedCylinderSpace_ext {x y : shiftedCylinderSpace ω r G J Q} (hσ : x.val.1 = y.val.1)
    (hu : ∀ z, x.val.2 z = y.val.2 z) : x = y :=
  Subtype.ext (Prod.ext hσ (ContinuousMap.ext hu))

/-- Translating a cylinder along `s` shifts its data. -/
theorem isInvariant_shiftedCylinderSpace :
    IsInvariant (EReal.translationFlow.prod (translationFlow ((1, 0) : ℝ × ℝ)))
      (shiftedCylinderSpace ω r G J Q) := by
  rintro c ⟨σ, u⟩ ⟨hu, hper, huQ, hfl⟩
  have hcoe : ⇑(translationFlow ((1, 0) : ℝ × ℝ) c u) = fun z ↦ u (z + (c, 0)) := by
    ext z
    simp
  rw [mem_shiftedCylinderSpace, Flow.prod_apply, EReal.translationFlow_apply, hcoe]
  refine ⟨hu.comp (contDiff_id.add contDiff_const).contMDiff, fun s t ↦ by simpa using hper _ t,
    fun z ↦ huQ _, fun z ↦ ?_⟩
  have h := hfl (z + (c, 0))
  simp only [shiftPoint_add_coe]
  rwa [← ω.perturbedMFDeriv_comp_add_right] at h

/-- The translation flow along `s` on the space of shifted cylinders. -/
noncomputable def shiftedCylinderFlow (ω : SmoothTwoForm I M) (r : ℝ≥0) (G : ℝ × ℝ → M → ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M) :
    Flow ℝ (shiftedCylinderSpace ω r G J Q) :=
  (EReal.translationFlow.prod (translationFlow ((1, 0) : ℝ × ℝ))).restrict
    isInvariant_shiftedCylinderSpace

/-- Translating by `c` adds `c` to the shift. -/
@[simp]
theorem fst_shiftedCylinderFlow (c : ℝ) (x : shiftedCylinderSpace ω r G J Q) :
    (shiftedCylinderFlow ω r G J Q c x).val.1 = x.val.1 + c := by
  simp [shiftedCylinderFlow]

/-- Translating by `c` replaces the cylinder `u` by `u(· + c, ·)`. -/
@[simp]
theorem snd_shiftedCylinderFlow_apply (c : ℝ) (x : shiftedCylinderSpace ω r G J Q) (z : ℝ × ℝ) :
    (shiftedCylinderFlow ω r G J Q c x).val.2 z = x.val.2 (z + (c, 0)) := by
  simp [shiftedCylinderFlow]

/-- The translation flow acts on the cylinders by the translation flow of `C(ℝ × ℝ, M)`. -/
theorem snd_shiftedCylinderFlow (c : ℝ) (x : shiftedCylinderSpace ω r G J Q) :
    (shiftedCylinderFlow ω r G J Q c x).val.2 = translationFlow ((1, 0) : ℝ × ℝ) c x.val.2 := by
  rw [shiftedCylinderFlow, Flow.coe_restrict_apply, Flow.prod_apply]

omit [NormedSpace ℝ V] in
/-- The topology of the space of shifted cylinders is that of convergence of the shifts and locally
uniform convergence of the maps after `f`. -/
private theorem isInducing_postcomp_shiftedCylinderSpace (hQ : IsCompact Q) (hf : Continuous f)
    (hf_inj : InjOn f Q) :
    IsInducing fun x : shiftedCylinderSpace ω r G J Q ↦
      (x.val.1, (⟨f, hf⟩ : C(M, V)).comp x.val.2) := by
  let S : Set C(ℝ × ℝ, M) := {u | ∀ z, u z ∈ Q}
  let i (x : shiftedCylinderSpace ω r G J Q) : EReal × S := (x.val.1, ⟨x.val.2, x.property.mem⟩)
  have hi : IsInducing i := by
    refine .of_comp (by fun_prop) (IsInducing.id.prodMap IsInducing.subtypeVal).continuous ?_
    exact IsInducing.subtypeVal
  exact (IsInducing.id.prodMap (ContinuousMap.isInducing_postcomp_of_injOn hQ (e := ⟨f, hf⟩) hf_inj
    (S := S) fun _ hu ↦ hu)).comp hi

/-- The loops `x(s, ·)` of a shifted cylinder `x` converge to the loop `y(0, ·)`, locally uniformly,
as `s` tends to `±∞`, if the translates of `x` converge to `y`. The filter `l` may be any other
filter, too. -/
theorem tendsto_of_tendsto_shiftedCylinderFlow {l : Filter ℝ} {x y : shiftedCylinderSpace ω r G J Q}
    (h : Tendsto (fun c ↦ shiftedCylinderFlow ω r G J Q c x) l (𝓝 y)) (t : ℝ) :
    Tendsto x.val.2 (l ×ˢ 𝓝 t) (𝓝 (y.val.2 (0, t))) :=
  ContinuousMap.tendsto_of_tendsto_translationFlow (by
    simpa only [comp_def, snd_shiftedCylinderFlow] using
      ((continuous_snd.comp continuous_subtypeVal).tendsto y).comp h) t

/-- The rest points of the translation flow are the cylinders over `±∞` that do not depend on
`s`. -/
theorem forall_shiftedCylinderFlow_eq_iff {x : shiftedCylinderSpace ω r G J Q} :
    (∀ c, shiftedCylinderFlow ω r G J Q c x = x) ↔
      (x.val.1 = ⊥ ∨ x.val.1 = ⊤) ∧ ∀ s t, x.val.2 (s, t) = x.val.2 (0, t) := by
  rw [← EReal.forall_translationFlow_apply_eq_iff,
    ← ContinuousMap.forall_translationFlow_apply_eq_iff, ← forall_and]
  simp only [Subtype.ext_iff, Prod.ext_iff, fst_shiftedCylinderFlow, snd_shiftedCylinderFlow,
    EReal.translationFlow_apply]

/-- **Convergence of the translates to a rest point.** Let `l` be a filter such as `atBot` or
`atTop`, which is preserved by bounded translations. The translates of `x` converge along `l` to a
rest point `y` exactly when the shifts of `x` converge to that of `y` and the loops `x(s, ·)`
converge to the loop of `y`, locally uniformly. -/
theorem tendsto_shiftedCylinderFlow_iff_forall_tendsto_prod {l : Filter ℝ}
    (hl : ∀ s, Tendsto (fun p : ℝ × ℝ ↦ p.1 + p.2) (l ×ˢ 𝓝 s) l)
    {x y : shiftedCylinderSpace ω r G J Q} (hy : ∀ c, shiftedCylinderFlow ω r G J Q c y = y) :
    Tendsto (fun c ↦ shiftedCylinderFlow ω r G J Q c x) l (𝓝 y) ↔
      Tendsto (fun c : ℝ ↦ x.val.1 + c) l (𝓝 y.val.1) ∧
        ∀ t, Tendsto x.val.2 (l ×ˢ 𝓝 t) (𝓝 (y.val.2 (0, t))) := by
  rw [← ContinuousMap.tendsto_translationFlow_iff hl (forall_shiftedCylinderFlow_eq_iff.1 hy).2,
    tendsto_subtype_rng, Prod.tendsto_iff]
  simp only [fst_shiftedCylinderFlow, snd_shiftedCylinderFlow]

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

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

/-- **Compactness for data that converge on bounded windows.** Let `u n` be smooth maps into the
compact set `Q`, of period one in `t`, which on every window `|s| < A` solve the Floer equation of
the data `(K, J)` for `n` large. Then a subsequence converges in `C¹` on compact sets to a smooth
solution of the Floer equation of `(K, J)` on the whole cylinder. -/
private theorem IsNondegenerate.exists_subseq_convergesOn (hω : ω.IsNondegenerate)
    (hα : mextDeriv α.val = ω.val)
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

/-! ### Compactness of the space of shifted cylinders -/

omit [I.Boundaryless] [T2Space M] in
/-- **Floer data of a homotopy**: a smooth homotopy `G(s, t)` of time-dependent Hamiltonians and a
smooth homotopy `J(s, t)` of almost complex structures tamed by `ω`, both constant in `s` for
`s ≤ -r` and for `s ≥ r`. The last condition says that they agree with their values at `(s', t)`,
where `s'` is the truncation of `s` to `[-r, r]`. Data that are constant for `s ≤ a` and for
`s ≥ b` satisfy it for large `r` (`TauCeti.Floer.apply_clamp_eq_of_forall_le_of_forall_ge`). -/
structure IsNondegenerate.IsFloerHomotopy (hω : ω.IsNondegenerate) (r : ℝ≥0) (G : ℝ × ℝ → M → ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) : Prop where
  /-- The Hamiltonians are smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry G)
  /-- The Hamiltonians are constant in `s` for `s ≤ -r` and for `s ≥ r`. -/
  hamiltonian_clamp : ∀ s t : ℝ, G (EReal.clamp r s, t) = G (s, t)
  /-- The almost complex structures are smooth in the charts of `M`. -/
  contDiffOn : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
    (univ ×ˢ (extChartAt I β).target)
  /-- The almost complex structures are constant in `s` for `s ≤ -r` and for `s ≥ r`. -/
  almostComplex_clamp : ∀ s t : ℝ, J (EReal.clamp r s, t) = J (s, t)
  /-- The almost complex structures are tamed by `ω`. -/
  tames : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)

omit [I.Boundaryless] [T2Space M] in
/-- **A homotopy between data `(H₀, J₀)` and `(H₁, J₁)`** satisfies the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.IsFloerHomotopy` for some `r`, and the data shifted by `∓∞`
are those of the ends. -/
theorem IsNondegenerate.exists_isFloerHomotopy (hω : ω.IsNondegenerate)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry G))
    {H₀ H₁ : ℝ → M → ℝ} {a b : ℝ} (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t)
    (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t)
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
      (univ ×ˢ (extChartAt I β).target))
    {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ₀ : ∀ s ≤ a, ∀ t, J (s, t) = J₀ t) (hJ₁ : ∀ s ≥ b, ∀ t, J (s, t) = J₁ t)
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) :
    ∃ r : ℝ≥0, hω.IsFloerHomotopy r G J ∧
      ((∀ t, G (shiftPoint r ⊥ (0, t)) = H₀ t) ∧ ∀ t, J (shiftPoint r ⊥ (0, t)) = J₀ t) ∧
      (∀ t, G (shiftPoint r ⊤ (0, t)) = H₁ t) ∧ ∀ t, J (shiftPoint r ⊤ (0, t)) = J₁ t := by
  -- Choose a symmetric interval `[-r, r]` containing `[a, b]`.
  let r : ℝ≥0 := ⟨max |a| |b|, (abs_nonneg a).trans (le_max_left _ _)⟩
  have ha : -(r : ℝ) ≤ a := neg_le.2 ((neg_le_abs a).trans (le_max_left |a| |b|))
  have hb : b ≤ r := (le_abs_self b).trans (le_max_right |a| |b|)
  refine ⟨r, ⟨hG, apply_clamp_eq_of_forall_le_of_forall_ge hG₀ hG₁ ha hb, hJ,
    apply_clamp_eq_of_forall_le_of_forall_ge hJ₀ hJ₁ ha hb, hJt⟩, ?_⟩
  simp only [shiftPoint_bot, shiftPoint_top]
  exact ⟨⟨hG₀ _ ha, hJ₀ _ ha⟩, hG₁ _ hb, hJ₁ _ hb⟩

namespace IsNondegenerate.IsFloerHomotopy

variable {hω : ω.IsNondegenerate}

omit [I.Boundaryless] [T2Space M] in
/-- The Hamiltonians shifted by `σ` are smooth. -/
theorem contMDiff_shiftPoint (h : hω.IsFloerHomotopy r G J) (σ : EReal) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞)
      (uncurry fun z ↦ G (shiftPoint r σ z)) :=
  h.contMDiff.comp ((contDiff_shiftPoint.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

omit [I.Boundaryless] [T2Space M] in
/-- The Hamiltonians shifted by `σ`, at the height `s = 0`, are smooth. For `σ = ±∞` they are the
Hamiltonians of the ends. -/
theorem contMDiff_shiftPoint_zero_prodMk (h : hω.IsFloerHomotopy r G J) (σ : EReal) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry fun t ↦ G (shiftPoint r σ (0, t))) :=
  (h.contMDiff_shiftPoint σ).comp
    (((contDiff_const.prodMk contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

omit [I.Boundaryless] [T2Space M] in
/-- The almost complex structures shifted by `σ` are smooth in the charts of `M`. -/
theorem contDiffOn_shiftPoint (h : hω.IsFloerHomotopy r G J) (σ : EReal) (β : M) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (Floer.almostComplexInChartAt I β fun z ↦ J (shiftPoint r σ z))
      (univ ×ˢ (extChartAt I β).target) := by
  rw [funext (Floer.almostComplexInChartAt_comp (I := I) (α := β) (J := J) (shiftPoint r σ))]
  exact (h.contDiffOn β).comp
    ((contDiff_shiftPoint.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun _ hp ↦ ⟨mem_univ _, hp.2⟩

/-- Convergence in the space of shifted cylinders, and in `C¹` in the charts at points of `Q`. -/
private def TendstoC1 (x : ℕ → shiftedCylinderSpace ω r G J Q)
    (y : shiftedCylinderSpace ω r G J Q) : Prop :=
  Tendsto x atTop (𝓝 y) ∧ ∀ p ∈ Q, TendstoLocallyUniformlyOn
    (fun n ↦ fderiv ℝ (extChartAt I p ∘ (x n).val.2)) (fderiv ℝ (extChartAt I p ∘ y.val.2)) atTop
      (y.val.2 ⁻¹' (extChartAt I p).source)

variable (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)

include hα hQ in
/-- If the shifts of a sequence of cylinders converge to `σ`, and their data converge on bounded
windows to the data shifted by `σ`, then a subsequence converges in `C¹`. -/
private theorem exists_subseq_of_eventually (h : hω.IsFloerHomotopy r G J)
    {x : ℕ → shiftedCylinderSpace ω r G J Q} (hσ : Tendsto (fun n ↦ (x n).val.1) atTop (𝓝 σ))
    (hx : ∀ A : ℝ, ∀ᶠ n in atTop, ∀ z : ℝ × ℝ, |z.1| < A →
      G (shiftPoint r (x n).val.1 z) = G (shiftPoint r σ z) ∧
        J (shiftPoint r (x n).val.1 z) = J (shiftPoint r σ z)) :
    ∃ (φ : ℕ → ℕ) (y : shiftedCylinderSpace ω r G J Q), StrictMono φ ∧ y.val.1 = σ ∧
      TendstoC1 (x ∘ φ) y := by
  obtain ⟨n, f, hf, hf_inj, -⟩ :=
    hQ.exists_contMDiff_injOn_injective_mfderiv_euclidean (I := I)
  replace hf := hf.of_le (m := 1) (by simp)
  obtain ⟨φ, v, hφ, hv, hvper, hvc⟩ := hω.exists_subseq_convergesOn hα
    hQ (h.contMDiff_shiftPoint σ) (h.contDiffOn_shiftPoint σ) (fun z ↦ h.tames _) hf hf_inj
    (u := fun n ↦ (x n).val.2) (fun n ↦ (x n).property.contMDiff)
    (fun n ↦ (x n).property.apply_add_one) (fun n ↦ (x n).property.mem) fun A ↦ by
      filter_upwards [hx A] with n hn z hz
      have hfl := (x n).property.isComplexLinearMap z
      rw [isComplexLinearMap_perturbedMFDeriv_zero_left_iff, (hn z hz).1, (hn z hz).2] at hfl
      exact isComplexLinearMap_perturbedMFDeriv_zero_left_iff.2 hfl
  refine ⟨φ, ⟨(σ, ⟨v, hv.continuous⟩), hv, hvper, fun z ↦ hvc.mapsTo (mem_univ z),
    fun z ↦ hvc.isComplexLinearMap z (mem_univ z)⟩, hφ, rfl, ?_, fun p hp ↦ ?_⟩
  · rw [(isInducing_postcomp_shiftedCylinderSpace hQ hf.continuous hf_inj).tendsto_nhds_iff]
    exact (hσ.comp hφ.tendsto_atTop).prodMk_nhds (ContinuousMap.tendsto_of_tendstoLocallyUniformly
      (tendstoLocallyUniformlyOn_univ.1 hvc.tendstoLocallyUniformlyOn))
  · have hd := hvc.tendsto_fderiv p hp
    rw [univ_inter] at hd
    exact hd

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- Convergence in `C¹` is preserved by translations along converging shifts. -/
private theorem TendstoC1.shiftedCylinderFlow {x : ℕ → shiftedCylinderSpace ω r G J Q}
    {y : shiftedCylinderSpace ω r G J Q}
    (h : TendstoC1 x y) {o : ℕ → ℝ} {o₀ : ℝ} (ho : Tendsto o atTop (𝓝 o₀)) :
    TendstoC1 (fun n ↦ shiftedCylinderFlow ω r G J Q (o n) (x n))
      (shiftedCylinderFlow ω r G J Q o₀ y) := by
  refine ⟨(((SmoothTwoForm.shiftedCylinderFlow ω r G J Q).continuous continuous_fst
    continuous_snd).tendsto (o₀, y)).comp (ho.prodMk_nhds h.1), fun p hp ↦ ?_⟩
  have hcoe (c : ℝ) (w : shiftedCylinderSpace ω r G J Q) :
      fderiv ℝ (extChartAt I p ∘ (SmoothTwoForm.shiftedCylinderFlow ω r G J Q c w).val.2) =
        fun z ↦ fderiv ℝ (extChartAt I p ∘ w.val.2) (z + (c, 0)) := by
    ext1 z
    rw [← fderiv_comp_add_right]
    congr 1
    ext1 z
    simp [snd_shiftedCylinderFlow_apply]
  have hS := (isOpen_extChartAt_source (I := I) p).preimage y.val.2.continuous
  have hcont : ContinuousOn (fderiv ℝ (extChartAt I p ∘ y.val.2))
      (y.val.2 ⁻¹' (extChartAt I p).source) := by
    refine ContDiffOn.continuousOn_fderiv_of_isOpen (n := 1) ?_ hS le_rfl
    exact contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (n := 1)).comp
      (y.property.contMDiff.of_le (by simp)).contMDiffOn fun z hz ↦ by
        simpa only [extChartAt_source] using hz)
  simp only [hcoe]
  refine (h.2 p hp).comp_of_tendsto hS hcont ((isOpen_extChartAt_source (I := I) p).preimage
    (SmoothTwoForm.shiftedCylinderFlow ω r G J Q o₀ y).val.2.continuous)
    (g := fun n z ↦ z + (o n, 0)) (g₀ := fun z ↦ z + (o₀, 0)) (by fun_prop)
    (fun z hz ↦ by simpa [snd_shiftedCylinderFlow_apply] using hz) fun z _ ↦ ?_
  exact tendsto_snd.add ((ho.comp tendsto_fst).prodMk_nhds tendsto_const_nhds)

include hα hQ in
/-- **Compactness of the space of shifted cylinders, in `C¹`.** -/
private theorem exists_subseq_tendstoC1 (h : hω.IsFloerHomotopy r G J)
    (x : ℕ → shiftedCylinderSpace ω r G J Q) :
    ∃ (φ : ℕ → ℕ) (y : shiftedCylinderSpace ω r G J Q), StrictMono φ ∧ TendstoC1 (x ∘ φ) y := by
  obtain ⟨σ, ψ, hψ, hσ⟩ := CompactSpace.tendsto_subseq fun n ↦ (x n).val.1
  by_cases hend : σ = ⊥ ∨ σ = ⊤
  · -- Near an infinite shift the data are those of the end on larger and larger windows.
    obtain ⟨φ, y, hφ, -, hy⟩ := h.exists_subseq_of_eventually hα hQ (x := x ∘ ψ) hσ fun A ↦
      ((eventually_apply_shiftPoint_eq h.hamiltonian_clamp hσ hend A).and
        (eventually_apply_shiftPoint_eq h.almostComplex_clamp hσ hend A)).mono
          fun n hn z hz ↦ ⟨hn.1 z hz, hn.2 z hz⟩
    exact ⟨ψ ∘ φ, y, hψ.comp hφ, hy⟩
  · -- Near a finite shift, translate back to solutions for one fixed datum.
    rw [not_or] at hend
    lift σ to ℝ using ⟨hend.2, hend.1⟩
    let o (n : ℕ) : ℝ := (x (ψ n)).val.1.toReal
    have ho : Tendsto o atTop (𝓝 σ) := (EReal.tendsto_toReal hend.2 hend.1).comp hσ
    let w (n : ℕ) := shiftedCylinderFlow ω r G J Q (-o n) (x (ψ n))
    have hw : ∀ᶠ n in atTop, (w n).val.1 = (0 : ℝ) := by
      filter_upwards [hσ.eventually_ne hend.1, hσ.eventually_ne hend.2] with n h₁ h₂
      have hn : (o n : EReal) = (x (ψ n)).val.1 := EReal.coe_toReal h₂ h₁
      rw [fst_shiftedCylinderFlow, ← hn, ← EReal.coe_add, add_neg_cancel]
    obtain ⟨φ, y, hφ, -, hy⟩ := h.exists_subseq_of_eventually hα hQ (x := w)
      (tendsto_const_nhds.congr' (hw.mono fun _ hn ↦ hn.symm)) fun A ↦
        hw.mono fun n hn z _ ↦ by simp only [hn, and_self]
    refine ⟨ψ ∘ φ, shiftedCylinderFlow ω r G J Q σ y, hψ.comp hφ, ?_⟩
    convert hy.shiftedCylinderFlow (ho.comp hφ.tendsto_atTop) using 2 with n
    simp [w, Flow.map_apply_map_neg]

omit [I.Boundaryless] in
include hQ in
/-- **The space of shifted cylinders with values in a compact set `Q` is metrizable**, since it
embeds into `[-∞, ∞]` times a space of continuous maps to a Euclidean space. -/
theorem _root_.TauCeti.SmoothTwoForm.metrizableSpace_shiftedCylinderSpace :
    MetrizableSpace (shiftedCylinderSpace ω r G J Q) := by
  obtain ⟨n, f, hf, hf_inj, -⟩ := hQ.exists_contMDiff_injOn_injective_mfderiv_euclidean (I := I)
  exact (isInducing_postcomp_shiftedCylinderSpace hQ hf.continuous hf_inj).isEmbedding
    |>.metrizableSpace

include hα hQ in
/-- **The space of shifted cylinders with values in a compact set `Q` is compact.** The data shifted
by `σₙ → ±∞` converge on bounded windows to those of the end, and no bubbles appear since the form
is exact. -/
theorem compactSpace_shiftedCylinderSpace (h : hω.IsFloerHomotopy r G J) :
    CompactSpace (shiftedCylinderSpace ω r G J Q) := by
  have := metrizableSpace_shiftedCylinderSpace (ω := ω) (r := r) (G := G) (J := J) hQ
  refine compactSpace_iff_seqCompactSpace.2 ⟨fun x _ ↦ ?_⟩
  obtain ⟨φ, y, hφ, hy, -⟩ := h.exists_subseq_tendstoC1 hα hQ x
  exact ⟨y, mem_univ y, φ, hφ, hy⟩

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
      (fderiv ℝ (extChartAt I p ∘ y.val.2)) atTop (y.val.2 ⁻¹' (extChartAt I p).source) := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_subseq
    ((isOpen_extChartAt_source p).preimage y.val.2.continuous).isLocallyClosed fun ψ hψ ↦ ?_
  obtain ⟨φ, y', hφ, hy'⟩ := h.exists_subseq_tendstoC1 hα hQ (x ∘ ψ)
  obtain rfl := tendsto_nhds_unique hy'.1 ((hx.comp hψ.tendsto_atTop).comp hφ.tendsto_atTop)
  exact ⟨φ, hφ, hy'.2 p hp⟩

omit [T2Space M] in
/-- **`C¹` solutions of the Floer equation of the data shifted by `σ` are smooth.** A `C¹` solution
of period one in `t` and with values in `Q` is a shifted cylinder at shift `σ`, by elliptic
regularity. -/
theorem isShiftedFloerCylinder_of_contMDiff_one (h : hω.IsFloerHomotopy r G J) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (huQ : ∀ z, u z ∈ Q)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (shiftPoint r σ z) (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ G (shiftPoint r σ w)) u z).toLinearMap) :
    IsShiftedFloerCylinder ω r G J Q σ u := by
  refine ⟨?_, hper, huQ, hfl⟩
  rw [← contMDiffOn_univ]
  exact ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv isOpen_univ (h.contDiffOn_shiftPoint σ)
    (fun β ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω β)
    (fun β ↦ hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := ⊤)
      (fun z _ x ↦ h.contMDiff_shiftPoint σ (z, x)) β) hu.contMDiffOn fun z _ ↦ hfl z

omit [T2Space M] in
/-- A `C¹` solution of the Floer equation of `(G, J)`, of period one in `t` and with values in `Q`,
is a shifted cylinder at shift `0`; in particular it is smooth. -/
theorem isShiftedFloerCylinder_zero (h : hω.IsFloerHomotopy r G J) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (huQ : ∀ z, u z ∈ Q)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) G u z).toLinearMap) :
    IsShiftedFloerCylinder ω r G J Q 0 u :=
  h.isShiftedFloerCylinder_of_contMDiff_one hu hper huQ (by simpa only [shiftPoint_zero] using hfl)

end IsNondegenerate.IsFloerHomotopy

end SmoothTwoForm

end TauCeti
