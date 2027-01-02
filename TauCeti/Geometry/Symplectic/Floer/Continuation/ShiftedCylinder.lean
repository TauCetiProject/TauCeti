/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Translation
public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Topology.Instances.EReal.Clamp
public import TauCeti.Topology.Instances.EReal.Flow
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Topology.CompactOpen

/-!
# The space of shifted continuation cylinders

Let `ω` be a nondegenerate two-form on a manifold `M`. Let `G(s, t)` be a homotopy of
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
`TauCeti.Geometry.Symplectic.Floer.Continuation.ShiftedCylinder.ConnectingOrbit`.

This file defines the space and its flow, and describes the rest points and the convergence of
translates to them. Exactness of `ω` is not needed here, and compactness of the set `Q` of values
only to test the topology of the space after a map that is injective on `Q`, and for its
metrizability. For an exact form and a compact set `Q` the space is compact, see
`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Exact.ShiftedCylinder`.

## Main definitions

* `Floer.shiftPoint r σ`: the point at which the data are read when they are shifted by `σ`.
* `SmoothTwoForm.IsNondegenerate.IsFloerHomotopy`: smooth data `(G, J)`, with `J` tamed, that are
  constant for `s ≤ -r` and for `s ≥ r`.
* `SmoothTwoForm.IsShiftedFloerCylinder`: the smooth solutions, of period one in `t` and with values
  in `Q`, for the data shifted by `σ`.
* `SmoothTwoForm.shiftedCylinderSpace`: the space of pairs `(σ, u)`.
* `SmoothTwoForm.shiftedCylinderFlow`: the translation flow on this space.

## Main results

* `SmoothTwoForm.isInducing_postcomp_shiftedCylinderSpace`: if `Q` is compact, the topology of the
  space can be tested after a continuous map that is injective on `Q`.
* `SmoothTwoForm.metrizableSpace_shiftedCylinderSpace`: if `Q` is compact, the space is metrizable.
* `SmoothTwoForm.IsNondegenerate.exists_isFloerHomotopy`: a homotopy that is constant for `s ≤ a`
  and for `s ≥ b` satisfies `IsFloerHomotopy` for some `r`.
* `SmoothTwoForm.forall_shiftedCylinderFlow_eq_iff`: the rest points of the flow are the cylinders
  over `±∞` that do not depend on `s`.
* `SmoothTwoForm.tendsto_shiftedCylinderFlow_iff_forall_tendsto_prod`: the translates of a cylinder
  converge to a rest point exactly when its shifts and its loops do.
* `SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.isShiftedFloerCylinder_of_contMDiff_one`: `C¹`
  solutions for the shifted data are smooth.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer, 2014,
  Chapter 11, on continuation maps.
-/

public section

open Filter Function Set Topology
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
@[simp]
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

end Floer

namespace SmoothTwoForm

open Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {G : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Q : Set M} {r : ℝ≥0}
  {σ : EReal}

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

/-- A shifted cylinder at shift `0` solves the Floer equation
`∂ₛu + J(s, t, u) (∂ₜu - X_{G(s, t)}(u)) = 0` of the data `(G, J)` themselves. -/
theorem IsShiftedFloerCylinder.floer_eq_of_zero {u : ℝ × ℝ → M}
    (hu : IsShiftedFloerCylinder ω r G J Q 0 u) (z : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0 := by
  simpa only [shiftPoint_zero] using
    isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hu.isComplexLinearMap z)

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

/-- If `Q` is compact and `f` is continuous and injective on `Q`, the topology of the space of
shifted cylinders with values in `Q` is that of convergence of the shifts and convergence, in the
compact-open topology, of the maps after `f`. -/
theorem isInducing_postcomp_shiftedCylinderSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : M → X} (hQ : IsCompact Q) (hf : Continuous f) (hf_inj : InjOn f Q) :
    IsInducing fun x : shiftedCylinderSpace ω r G J Q ↦
      (x.val.1, (⟨f, hf⟩ : C(M, X)).comp x.val.2) := by
  let S : Set C(ℝ × ℝ, M) := {u | ∀ z, u z ∈ Q}
  let i (x : shiftedCylinderSpace ω r G J Q) : EReal × S :=
    (x.val.1, ⟨x.val.2, (isShiftedFloerCylinder_val x).mem⟩)
  have hi : IsInducing i := by
    refine .of_comp (by fun_prop) (IsInducing.id.prodMap IsInducing.subtypeVal).continuous ?_
    exact IsInducing.subtypeVal
  exact (IsInducing.id.prodMap (ContinuousMap.isInducing_postcomp_of_injOn hQ (e := ⟨f, hf⟩) hf_inj
    (S := S) fun _ hu ↦ hu)).comp hi

/-- **The space of shifted cylinders with values in a compact set `Q` is metrizable**, since it
embeds into `[-∞, ∞]` times a space of continuous maps to a Euclidean space. -/
theorem metrizableSpace_shiftedCylinderSpace [FiniteDimensional ℝ E] [T2Space M]
    (hQ : IsCompact Q) : TopologicalSpace.MetrizableSpace (shiftedCylinderSpace ω r G J Q) := by
  obtain ⟨n, f, hf, hf_inj, -⟩ := hQ.exists_contMDiff_injOn_injective_mfderiv_euclidean (I := I)
  exact (isInducing_postcomp_shiftedCylinderSpace hQ hf.continuous hf_inj).isEmbedding
    |>.metrizableSpace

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

/-- Translating a cylinder at the finite shift `a` by `-a` moves it to the shift `0`. -/
theorem fst_shiftedCylinderFlow_neg {x : shiftedCylinderSpace ω r G J Q} {a : ℝ}
    (hx : x.val.1 = a) : (shiftedCylinderFlow ω r G J Q (-a) x).val.1 = 0 := by
  rw [fst_shiftedCylinderFlow, hx, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]

/-- Translating by `c` replaces the cylinder `u` by `u(· + c, ·)`. -/
@[simp]
theorem snd_shiftedCylinderFlow_apply (c : ℝ) (x : shiftedCylinderSpace ω r G J Q) (z : ℝ × ℝ) :
    (shiftedCylinderFlow ω r G J Q c x).val.2 z = x.val.2 (z + (c, 0)) := by
  simp [shiftedCylinderFlow]

/-- The translation flow acts on the cylinders by the translation flow of `C(ℝ × ℝ, M)`. -/
theorem snd_shiftedCylinderFlow (c : ℝ) (x : shiftedCylinderSpace ω r G J Q) :
    (shiftedCylinderFlow ω r G J Q c x).val.2 = translationFlow ((1, 0) : ℝ × ℝ) c x.val.2 := by
  rw [shiftedCylinderFlow, Flow.coe_restrict_apply, Flow.prod_apply]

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

/-! ### Floer data of a homotopy -/

variable [FiniteDimensional ℝ E]

/-- **Floer data of a homotopy**: a smooth homotopy `G(s, t)` of time-dependent Hamiltonians and a
smooth homotopy `J(s, t)` of almost complex structures tamed by `ω`, both constant in `s` for
`s ≤ -r` and for `s ≥ r`. The last condition says that they agree with their values at `(s', t)`,
where `s'` is the truncation of `s` to `[-r, r]`. Data that are constant for `s ≤ a` and for
`s ≥ b` satisfy it for large `r` (`EReal.apply_clamp_coe_eq_of_forall_le_of_forall_ge`). -/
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
  refine ⟨r, ⟨hG, EReal.apply_clamp_coe_eq_of_forall_le_of_forall_ge hG₀ hG₁ ha hb, hJ,
    EReal.apply_clamp_coe_eq_of_forall_le_of_forall_ge hJ₀ hJ₁ ha hb, hJt⟩, ?_⟩
  simp only [shiftPoint_bot, shiftPoint_top]
  exact ⟨⟨hG₀ _ ha, hJ₀ _ ha⟩, hG₁ _ hb, hJ₁ _ hb⟩

namespace IsNondegenerate.IsFloerHomotopy

variable {hω : ω.IsNondegenerate}

/-- For `s ≤ -r` the Hamiltonians are those at `s = -r`. -/
theorem hamiltonian_eq_of_le_neg (h : hω.IsFloerHomotopy r G J) {s : ℝ} (hs : s ≤ -r) (t : ℝ) :
    G (s, t) = G (-(r : ℝ), t) := by
  rw [← h.hamiltonian_clamp, EReal.clamp_of_le_neg (EReal.coe_le_coe hs)]

/-- For `s ≥ r` the Hamiltonians are those at `s = r`. -/
theorem hamiltonian_eq_of_ge (h : hω.IsFloerHomotopy r G J) {s : ℝ} (hs : s ≥ r) (t : ℝ) :
    G (s, t) = G ((r : ℝ), t) := by
  rw [← h.hamiltonian_clamp, EReal.clamp_of_coe_le (EReal.coe_le_coe hs)]

/-- The Hamiltonians shifted by `σ` are smooth. -/
theorem contMDiff_shiftPoint (h : hω.IsFloerHomotopy r G J) (σ : EReal) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞)
      (uncurry fun z ↦ G (shiftPoint r σ z)) :=
  h.contMDiff.comp ((contDiff_shiftPoint.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The Hamiltonians shifted by `σ`, at the height `s = 0`, are smooth. For `σ = ±∞` they are the
Hamiltonians of the ends. -/
theorem contMDiff_shiftPoint_zero_prodMk (h : hω.IsFloerHomotopy r G J) (σ : EReal) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry fun t ↦ G (shiftPoint r σ (0, t))) :=
  (h.contMDiff_shiftPoint σ).comp
    (((contDiff_const.prodMk contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The almost complex structures shifted by `σ` are smooth in the charts of `M`. -/
theorem contDiffOn_shiftPoint (h : hω.IsFloerHomotopy r G J) (σ : EReal) (β : M) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (Floer.almostComplexInChartAt I β fun z ↦ J (shiftPoint r σ z))
      (univ ×ˢ (extChartAt I β).target) := by
  rw [funext (Floer.almostComplexInChartAt_comp (I := I) (α := β) (J := J) (shiftPoint r σ))]
  exact (h.contDiffOn β).comp
    ((contDiff_shiftPoint.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun _ hp ↦ ⟨mem_univ _, hp.2⟩

variable [I.Boundaryless]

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
