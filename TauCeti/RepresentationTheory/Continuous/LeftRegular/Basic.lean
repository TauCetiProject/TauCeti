/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.RepresentationTheory.Continuous.LpKoopman
public import TauCeti.MeasureTheory.Function.Lp.CountBasis
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Measure

/-!
# The left regular representation on vector-valued `Lᵖ`

Let `μ` be a left-invariant measure on a group `G`, and `E` a normed space. The group `G` acts on
`Lᵖ(G, E)` by left translation, `(λ g f) x = f (g⁻¹ * x)`; the inverse makes this a
representation rather than an antirepresentation. Each translation is an isometry, so the action
is unitary on `L²(G, E)` for an inner product space `E`. For a topological group, `1 ≤ p < ∞`, and
a locally finite measure that is inner regular with respect to compact sets on sets of finite
measure, for instance the Haar measure `MeasureTheory.Measure.haar` of a locally compact group,
the action is *strongly* continuous: each orbit `g ↦ λ g f` is continuous. Operator-norm
continuity is neither claimed nor true in general.

No σ-finiteness, second countability, or compactness of `G` is assumed. The left regular
representation on `L²(G, H)` is the group part of the regular covariant representation of a
C⋆-dynamical system. For a compact group with normalized Haar measure and scalar coefficients,
`TauCeti.leftRegularLp` is the same action.

## Main definitions

* `MeasureTheory.Measure.leftRegular`: the left regular representation of `G` on `Lp E p μ`.

## Main statements

* `MeasureTheory.Measure.leftRegular_apply` and `MeasureTheory.Measure.coeFn_leftRegular`:
  `λ g` is `Lp.compMeasurePreserving (g⁻¹ * ·)`, represented by `x ↦ f (g⁻¹ * x)`.
* `MeasureTheory.Measure.leftRegular_toLp`: on a compact group, `λ g` sends the class of a
  continuous function `f` to the class of `x ↦ f (g⁻¹ * x)`.
* `MeasureTheory.Measure.isUnitary_leftRegular` and `MeasureTheory.Measure.star_leftRegular`: the
  action on `L²(G, E)` is unitary and `star (λ g) = λ g⁻¹`.
* `MeasureTheory.Measure.continuous_leftRegular_apply`: the action is strongly continuous.
* `MeasureTheory.Measure.leftRegular_indicatorConstLp_singleton` and
  `MeasureTheory.Measure.leftRegular_countHilbertBasis`: left translation by `g` sends the
  singleton indicator (and point-mass basis vector) at `h` to that at `g * h`.
* `MeasureTheory.Measure.mem_invariants_restrict_leftRegular_iff`: for a homomorphism `φ : H →* G`
  from a monoid, an element `f` of `Lᵖ(G, E)` is fixed by left translation by every `φ h` if and
  only if, for every `h`, `f (φ h * x) = f x` for almost every `x`.
* `MeasureTheory.Measure.toLp_mem_invariants_restrict_leftRegular`: on a compact group, if `f` is
  continuous and `f (φ h * x) = f x` for every `h` and `x`, then the class of `f` is fixed by left
  translation by every `φ h`.
* `MeasureTheory.Measure.invariants_count_leftRegular`,
  `MeasureTheory.Measure.invariants_restrict_count_leftRegular`: for an infinite group (or the
  restriction along an injective homomorphism from an infinite group), counting-measure `Lᵖ`,
  `1 ≤ p < ∞`, has no nonzero invariant vector.

For the counting-measure obstruction, see Bekka–de la Harpe–Valette,
*Kazhdan's Property (T)*, Appendix G.5.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

section LeftInvariant

variable {G 𝕜 E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] [NormedRing 𝕜]
  [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  (μ : Measure G) [μ.IsMulLeftInvariant] (p : ℝ≥0∞) [Fact (1 ≤ p)]

variable (𝕜 E) in
/-- **The left regular representation** of `G` on `Lᵖ(G, E)` for a left-invariant measure `μ`:
the element `g` acts by `f ↦ (x ↦ f (g⁻¹ * x))`. It is the `Lᵖ` pullback representation
`TauCeti.lpKoopman` of the action of `G` on itself by left multiplication. -/
noncomputable def leftRegular : ContRepresentation 𝕜 G (Lp E p μ) :=
  TauCeti.lpKoopman 𝕜 E p μ (measurePreserving_mul_left μ)

/-- The left regular representation is the `Lᵖ` pullback representation of left multiplication. -/
theorem leftRegular_eq_lpKoopman :
    μ.leftRegular 𝕜 E p = TauCeti.lpKoopman 𝕜 E p μ (measurePreserving_mul_left μ) :=
  (rfl)

/-- Left translation on `Lᵖ(G, E)`, unfolded to the underlying `Lp.compMeasurePreserving`. -/
theorem leftRegular_apply (g : G) (f : Lp E p μ) :
    μ.leftRegular 𝕜 E p g f =
      Lp.compMeasurePreserving (g⁻¹ * ·) (measurePreserving_mul_left μ g⁻¹) f :=
  TauCeti.lpKoopman_apply g f

/-- Left translation on `Lᵖ(G, E)` is represented by left translation of functions. -/
theorem coeFn_leftRegular (g : G) (f : Lp E p μ) :
    μ.leftRegular 𝕜 E p g f =ᵐ[μ] fun x => f (g⁻¹ * x) :=
  TauCeti.coeFn_lpKoopman g f

/-- Left translation preserves the `Lᵖ` norm. -/
@[simp]
theorem norm_leftRegular_apply (g : G) (f : Lp E p μ) : ‖μ.leftRegular 𝕜 E p g f‖ = ‖f‖ :=
  TauCeti.norm_lpKoopman_apply g f

/-- **The left regular representation on `L²(G, E)` is unitary**, because left translation
preserves the left-invariant measure. -/
theorem isUnitary_leftRegular {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] : (μ.leftRegular 𝕜 E 2).IsUnitary :=
  TauCeti.isUnitary_lpKoopman

/-- On a Hilbert space `E`, the operator `star` of left translation by `g` is left translation by
`g⁻¹`. -/
@[simp]
theorem star_leftRegular {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (g : G) :
    star (μ.leftRegular 𝕜 E 2 g) = μ.leftRegular 𝕜 E 2 g⁻¹ :=
  TauCeti.star_lpKoopman g

/-- **The left regular representation is strongly continuous** for `p < ∞` and a locally finite
measure that is inner regular with respect to compact sets on sets of finite measure: every orbit
map `g ↦ λ g f` is continuous. -/
theorem continuous_leftRegular_apply [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] (hp : p ≠ ∞) (f : Lp E p μ) :
    Continuous fun g : G => μ.leftRegular 𝕜 E p g f :=
  TauCeti.continuous_lpKoopman_apply hp f

/-- On a compact group, left translation by `g` sends the class of a continuous function `f` to the
class of `x ↦ f (g⁻¹ * x)`. -/
@[simp]
theorem leftRegular_toLp [TopologicalSpace G] [ContinuousMul G] [BorelSpace G] [CompactSpace G]
    [SecondCountableTopologyEither G E] [IsFiniteMeasure μ] (f : C(G, E)) (g : G) :
    μ.leftRegular 𝕜 E p g (ContinuousMap.toLp p μ 𝕜 f) =
      ContinuousMap.toLp p μ 𝕜 (f.comp (.mulLeft g⁻¹)) :=
  TauCeti.lpKoopman_toLp f g

/-- Left translation by `g` on `Lᵖ(G, E)` sends the singleton indicator at `h` to that at
`g * h`. -/
@[simp]
theorem leftRegular_indicatorConstLp_singleton (g h : G)
    (hs : MeasurableSet ({h} : Set G)) (hμ : μ {h} ≠ ∞) (c : E) :
    μ.leftRegular 𝕜 E p g (indicatorConstLp p hs hμ c) =
      indicatorConstLp (s := ({g * h} : Set G)) p
        (by simpa using hs.preimage (measurable_const_mul g⁻¹))
        (by simpa using
          ((measurePreserving_mul_left μ g⁻¹).measure_preimage hs.nullMeasurableSet).trans_ne hμ)
        c := by
  rw [leftRegular_apply, Lp.indicatorConstLp_compMeasurePreserving]
  congr! 1
  simp

section Invariants

/-- An element of `Lᵖ(G, E)` is invariant under the restriction of the left regular representation
along `φ : H →* G`, for a monoid `H`, if and only if it is almost everywhere invariant under left
multiplication by each `φ h`. -/
theorem mem_invariants_restrict_leftRegular_iff {H : Type*} [Monoid H] (φ : H →* G) {f : Lp E p μ} :
    f ∈ ((μ.leftRegular 𝕜 E p).restrict φ).invariants ↔
      ∀ h : H, (fun x ↦ f (φ h * x)) =ᵐ[μ] f := by
  rw [leftRegular_eq_lpKoopman]
  exact TauCeti.mem_invariants_restrict_lpKoopman_iff φ

/-- On a compact group, the class in `Lᵖ(G, E)` of a continuous function that is invariant under
left multiplication by each `φ h`, for a homomorphism `φ : H →* G` from a monoid, is fixed by left
translation by each `φ h`. -/
theorem toLp_mem_invariants_restrict_leftRegular [TopologicalSpace G] [BorelSpace G]
    [CompactSpace G] [SecondCountableTopologyEither G E] [IsFiniteMeasure μ] {H : Type*} [Monoid H]
    (φ : H →* G) (f : C(G, E)) (hf : ∀ (h : H) (x : G), f (φ h * x) = f x) :
    ContinuousMap.toLp p μ 𝕜 f ∈ ((μ.leftRegular 𝕜 E p).restrict φ).invariants := by
  rw [leftRegular_eq_lpKoopman]
  exact TauCeti.toLp_mem_invariants_restrict_lpKoopman φ f hf

/-- Restricting the counting-measure regular representation on `Lᵖ` (`1 ≤ p < ∞`) along an
injective homomorphism from an infinite group leaves only the zero invariant vector. -/
theorem invariants_restrict_count_leftRegular {H : Type*} [Group H] [Infinite H] {φ : H →* G}
    (hφ : Function.Injective φ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ∞) :
    (((count : Measure G).leftRegular 𝕜 E p).restrict φ).invariants = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  have hf_ae : AEStronglyMeasurable f count := Lp.aestronglyMeasurable f
  let g : G → E := hf_ae.mk f
  have hg_eq : ∀ y : G, f y = g y := ae_count_iff.mp hf_ae.ae_eq_mk
  have hzero (x : G) : f x = 0 := by
    let ι : ℕ ↪ H := Infinite.natEmbedding H
    -- Use the strongly measurable representative `g` so `S` is measurable without singleton
    -- measurability on `G`.
    let S : Set G := (fun y : G => ‖g y - f x‖₊) ⁻¹' {0}
    have hS_meas : MeasurableSet S :=
      (hf_ae.stronglyMeasurable_mk.sub stronglyMeasurable_const).nnNorm.measurable
        (measurableSet_singleton 0)
    have horb_sub : Set.range (fun n : ℕ => φ (ι n) * x) ⊆ S := by
      rintro _ ⟨n, rfl⟩
      have hleft := ae_count_iff.mp (coeFn_leftRegular (𝕜 := 𝕜) count p (φ (ι n)) f) (φ (ι n) * x)
      have hfix : (count : Measure G).leftRegular 𝕜 E p (φ (ι n)) f = f := hf (ι n)
      rw [hfix] at hleft
      have hy : f (φ (ι n) * x) = f x := by simpa using hleft
      simp [S, ← hg_eq, hy]
    have hS_inf : S.Infinite :=
      (Set.infinite_range_of_injective fun m n hmn =>
        ι.injective (hφ (mul_right_cancel hmn))).mono horb_sub
    have hconst : ∀ y ∈ S, f y = f x := fun y hy => by
      have : g y - f x = 0 := by simpa [S] using hy
      rw [hg_eq y, sub_eq_zero.mp this]
    have hae : (f : G → E) =ᵐ[count.restrict S] fun _ => f x :=
      (ae_restrict_iff' hS_meas).mpr (ae_of_all _ hconst)
    have hc : MemLp (fun _ : G => f x) p (count.restrict S) :=
      (memLp_congr_ae hae).mp ((Lp.memLp f).restrict S)
    simpa [memLp_const_iff hp', Measure.restrict_apply_univ, count_apply_infinite hS_inf]
      using hc
  exact Lp.ext (.of_forall fun x => by simp [hzero x])

/-- For counting measure on an infinite group, the vector-valued regular representation on
`Lᵖ`, `1 ≤ p < ∞`, has only the zero invariant vector. -/
@[simp]
theorem invariants_count_leftRegular [Infinite G] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ∞) :
    ((count : Measure G).leftRegular 𝕜 E p).invariants = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  exact eq_bot_iff.mp (invariants_restrict_count_leftRegular (G := G) (𝕜 := 𝕜) (E := E)
    (φ := MonoidHom.id G) Function.injective_id hp') fun g => by simpa using hf g

end Invariants

end LeftInvariant

/-- Left translation by `g` on counting-measure `L²(G)` sends the `h`-th point-mass basis vector to
the `(g * h)`-th. -/
@[simp]
theorem leftRegular_countHilbertBasis {G 𝕜 : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [MeasurableSingletonClass G] [RCLike 𝕜] (g h : G) :
    (count : Measure G).leftRegular 𝕜 𝕜 2 g (L2.countHilbertBasis 𝕜 G h) =
      L2.countHilbertBasis 𝕜 G (g * h) := by
  simp [L2.countHilbertBasis_apply]

end MeasureTheory.Measure
