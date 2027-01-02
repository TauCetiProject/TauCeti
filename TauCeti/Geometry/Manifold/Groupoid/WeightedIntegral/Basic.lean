/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.LocalDiffeomorph
public import TauCeti.Topology.CategoryTheory.Cutoff
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Weighted integration of invariant top forms on étale groupoids

Let `C` be a groupoid whose objects and total arrows `Quiver.Total C` are Hausdorff manifolds, with
source and target local diffeomorphisms, as for a proper étale presentation of an orbifold. Let `o`
be an orientation of the objects preserved by the arrows: some orientation of the total arrows is
carried to `o` by both the source and the target. An invariant top form `ω` on the objects, one
with `s^*ω = t^*ω` on the total arrows, is a top form on the orbifold. Its **weighted integral**
(`TauCeti.Quiver.weightedIntegral`) is

`∫ c • ω`

for a continuous cutoff function `c` (`TauCeti.Quiver.IsCutoff`): a nonnegative function whose
values at the targets of the arrows with each source `x` sum to one. Every arrow is counted, the
isotropy arrows acting trivially near their source included, so a point with isotropy group `Γ_x`
is weighted by `1 / |Γ_x|`: for the action groupoid of a finite group `K` on a point, the only
cutoff function is the constant `1 / |K|`. These are the weights of the chart integrals
`|G|⁻¹ ∫_U ω` over orbifold charts `U / G`, which count the full chart group, ineffective kernel
included (`TauCeti.inv_natCard_mul_integralTopForm_eq_of_isBlock` compares them for nested
charts).

Both facts about the weighted integral proved here come from one comparison
(`TauCeti.Quiver.integralTopForm_smul_eq_mul_of_isCutoff`). Let `φ` be a continuous function on
the objects such that `φ • ω` has compact support, and suppose that at every point `y` where `ω`
does not vanish, the values of `φ` at the targets of the arrows with source `y` sum to the same
number `N`. Then `∫ φ • ω = N ∫ c • ω` for every continuous cutoff function `c`. Indeed the weight
`a ↦ φ (s a) * c (t a)` on the total arrows integrates `s^*ω = t^*ω` to both sides. Its sums over
the arrows with source `x` are `φ x`, since the values of `c` there sum to one, and its sums over
the arrows with target `y` are `N c y`, since inverting arrows exchanges the two kinds of sums
(`Quiver.Total.finsum_mem_preimage_right_singleton_eq_finsum_mem_preimage_left_singleton`).
Integration along the source and along the target, both orientation-preserving local
diffeomorphisms, pushes such weights forward to their fibre sums
(`IsLocalDiffeomorph.integralTopForm_fun_smul_mpullback`).

* Taking for `φ` a second cutoff function, with `N = 1`, shows that the weighted integral does not
  depend on the cutoff function (`TauCeti.Quiver.integralTopForm_smul_eq_of_isCutoff`), provided
  `ω` is continuous and its support is *coarse-compact*: contained in the orbit of a compact set of
  objects. Then `c • ω` has compact support (`TauCeti.Quiver.IsCutoff.isCompact_tsupport_smul`).
  Continuous cutoff functions exist for proper étale groupoids with σ-compact objects
  (`TauCeti.Quiver.exists_isCutoff_contMDiff`).
* **The chart formula.** Let `f : U → C` be an orientation-preserving open embedding of an
  orbifold chart, on which a finite group `G` acts, together with a fully faithful functor
  `G ⋉ U ⥤ C` that is `f` on objects, so that the groupoid restricted to the range of `f` is the
  action groupoid of `G`. For an invariant form supported in the orbit of `f '' K`, `K ⊆ U`
  compact, the weighted integral is the chart integral
  `|G|⁻¹ ∫_U f^*ω` (`TauCeti.Quiver.weightedIntegral_eq_inv_natCard_mul_integralTopForm_mpullback`).
  Here `φ` is a bump function supported in the range of `f` and equal to `1` on the translates of
  `f '' K`, and `N = |G|`: the arrows from a point of the chart back into the chart are labelled by
  the elements of `G`
  (`CategoryTheory.ActionCategory.finsum_mem_preimage_left_singleton_eq_finsum_of_fullyFaithful`),
  each element counted, including those acting trivially on `U`. So `|G| ∫ c • ω = ∫ φ • ω`, and
  `∫ φ • ω = ∫_U f^*ω` by change of variables along `f`. The linear-ball charts of
  `TauCeti.exists_linear_ball_isotropy_chart` supply such an embedding and functor, with `G` the
  full isotropy group of a point.

The weighted integral commutes with constant multiples (`TauCeti.Quiver.weightedIntegral_smul`)
and is additive on continuous forms with coarse-compact support
(`TauCeti.Quiver.weightedIntegral_add`, `TauCeti.Quiver.weightedIntegral_sub`).

## Main definitions

* `TauCeti.Quiver.weightedIntegral o ω`: the integral of `c • ω` for a chosen continuous cutoff
  function `c`.

## Main results

* `TauCeti.Quiver.integralTopForm_smul_eq_mul_of_isCutoff`: if the values of `φ` at the targets of
  the arrows out of each point of the support of `ω` sum to `N`, then `∫ φ • ω = N ∫ c • ω`.
* `TauCeti.Quiver.integralTopForm_smul_eq_of_isCutoff`: the integral of `c • ω` does not depend on
  the continuous cutoff function `c`.
* `TauCeti.Quiver.weightedIntegral_eq_of_forall_isCutoff`: if the integrals of `c • ω` agree for
  all continuous cutoff functions `c`, the weighted integral is their common value.
* `TauCeti.Quiver.exists_isCutoff_forall_weightedIntegral_eq`: if there is a continuous cutoff
  function, then one such function computes the weighted integrals of all top forms.
* `TauCeti.Quiver.weightedIntegral_eq`: the weighted integral is the integral of `c • ω` for every
  continuous cutoff function `c`.
* `TauCeti.Quiver.integralTopForm_smul_eq_inv_natCard_mul_integralTopForm_mpullback`,
  `TauCeti.Quiver.weightedIntegral_eq_inv_natCard_mul_integralTopForm_mpullback`: the chart
  formula `∫ c • ω = |G|⁻¹ ∫_U f^*ω` for an orbifold chart `U / G`.

## References

* A. Weinstein, *The volume of a differentiable stack*, Lett. Math. Phys. 90 (2009), 353–371
  (integration on proper étale groupoids with cutoff functions).
* M. Crainic and J. N. Mestre, *Measures on differentiable stacks*, J. Noncommut. Geom. 13 (2019),
  1235–1294 (cutoff functions and the independence of the integral from them).
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Section 2.1 (integration on orbifolds).
-/

public section

noncomputable section

open Set Function CategoryTheory Topology
open scoped Manifold Pointwise

namespace TauCeti.Quiver

variable {E E' H H' C : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [CategoryTheory.Groupoid C] [TopologicalSpace C] [ChartedSpace H C] [IsManifold I 1 C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J 1 (Quiver.Total C)] {k : ℕ}

open Classical in
/-- The weighted integral of a top form `ω` on the objects of a groupoid with an orientation `o`:
the integral of `c • ω` for a continuous cutoff function `c` chosen once and for all, and `0` when
there is none. For an invariant continuous form with coarse-compact support on a groupoid whose
arrows preserve `o`, it does not depend on the choice (`TauCeti.Quiver.weightedIntegral_eq`). -/
def weightedIntegral (o : Manifold.Orientation I C (Fin k)) (ω : RoughForm I C ℝ k) : ℝ :=
  if h : ∃ c : C → ℝ, IsCutoff c ∧ Continuous c then
    integralTopForm o (fun x ↦ h.choose x • ω x)
  else 0

omit [IsManifold I 1 C] in
/-- The weighted integral is `0` when the groupoid has no continuous cutoff function. -/
theorem weightedIntegral_of_not_exists (h : ¬∃ c : C → ℝ, IsCutoff c ∧ Continuous c)
    (o : Manifold.Orientation I C (Fin k)) (ω : RoughForm I C ℝ k) :
    weightedIntegral o ω = 0 := by
  rw [weightedIntegral, dite_eq_right h]

omit [IsManifold I 1 C] in
/-- If the integral of `c • ω` takes the same value `r` for every continuous cutoff function `c`,
and there is one, then the weighted integral of `ω` is `r`. -/
theorem weightedIntegral_eq_of_forall_isCutoff (o : Manifold.Orientation I C (Fin k))
    {ω : RoughForm I C ℝ k} {r : ℝ} (hcut : ∃ c : C → ℝ, IsCutoff c ∧ Continuous c)
    (h : ∀ c : C → ℝ, IsCutoff c → Continuous c → integralTopForm o (fun x ↦ c x • ω x) = r) :
    weightedIntegral o ω = r := by
  rw [weightedIntegral, dite_eq_left hcut]
  exact h _ hcut.choose_spec.1 hcut.choose_spec.2

omit [IsManifold I 1 C] in
/-- If the groupoid has a continuous cutoff function, then one continuous cutoff function `c`
computes the weighted integrals of all top forms, for all orientations, as the integrals of
`c • ω`. Nothing is assumed of the orientations or the forms. That every continuous cutoff function
computes the weighted integral of `ω` needs more: it holds when the source and target are local
diffeomorphisms of Hausdorff manifolds, the arrows preserve `o`, and `ω` is continuous and invariant
with coarse-compact support (`TauCeti.Quiver.weightedIntegral_eq`). -/
theorem exists_isCutoff_forall_weightedIntegral_eq
    (hcut : ∃ c : C → ℝ, IsCutoff c ∧ Continuous c) :
    ∃ c : C → ℝ, IsCutoff c ∧ Continuous c ∧
      ∀ (o : Manifold.Orientation I C (Fin k)) (ω : RoughForm I C ℝ k),
        weightedIntegral o ω = integralTopForm o (fun x ↦ c x • ω x) :=
  ⟨hcut.choose, hcut.choose_spec.1, hcut.choose_spec.2, fun o ω ↦ by
    rw [weightedIntegral, dite_eq_left hcut]⟩

variable [T2Space C] [T2Space (Quiver.Total C)] {n : WithTop ℕ∞}

/-- **Comparison with a cutoff integral.** Let `C` be a groupoid whose source and target are `C^n`
local diffeomorphisms, `n ≠ 0`, of Hausdorff manifolds, and let `o` be an orientation of the objects
such that the source and target are orientation-preserving from an orientation `oT` of the total
arrows. Let `ω` be a continuous invariant top form on the objects, `s^*ω = t^*ω`, and let `φ` be a
continuous function such that `φ • ω` has compact support. If at every point `y` where `ω` does not
vanish the values of `φ` at the targets of the arrows with source `y` sum to `N`, then
`∫ φ • ω = N ∫ c • ω` for every continuous cutoff function `c`. -/
theorem integralTopForm_smul_eq_mul_of_isCutoff
    (hs : IsLocalDiffeomorph J I n (Quiver.Total.left : Quiver.Total C → C))
    (ht : IsLocalDiffeomorph J I n (Quiver.Total.right : Quiver.Total C → C)) (hn : n ≠ 0)
    {o : Manifold.Orientation I C (Fin k)} {oT : Manifold.Orientation J (Quiver.Total C) (Fin k)}
    (hos : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oT o Quiver.Total.left a)
    (hot : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oT o Quiver.Total.right a)
    {ω : RoughForm I C ℝ k} (hω : IsSmoothForm I 0 ω)
    (hωinv : mpullback J I Quiver.Total.left ω = mpullback J I Quiver.Total.right ω)
    {φ : C → ℝ} (hφ : Continuous φ)
    (hφω : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) fun x ↦ φ x • ω x)) {N : ℝ}
    (hN : ∀ y, ω y ≠ 0 → ∑ᶠ b ∈ Quiver.Total.left ⁻¹' {y}, φ b.right = N)
    {c : C → ℝ} (hc : IsCutoff c) (hcc : Continuous c) :
    integralTopForm o (fun x ↦ φ x • ω x) = N * integralTopForm o (fun x ↦ c x • ω x) := by
  -- The weight `a ↦ φ (s a) * c (t a)` on the total arrows.
  set w : Quiver.Total C → ℝ := fun a ↦ φ a.left * c a.right
  have hw : Continuous w :=
    (hφ.comp hs.contMDiff.continuous).mul (hcc.comp ht.contMDiff.continuous)
  -- `w • s^*ω` vanishes off the arrows with source in the support of `φ • ω` and target in the
  -- support of `c`, a compact set.
  have hwc : IsCompact (_root_.tsupport (α := E' [⋀^Fin k]→L[ℝ] ℝ)
      fun a ↦ w a • mpullback J I Quiver.Total.left ω a) := by
    have hK := hc.isCompact_preimage_inter hφω
    refine hK.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun a ha ↦ ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩) hK.isClosed)
    · have ha' := mem_support.1 ha
      refine mem_support.2 (smul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_smul ha'))
        fun h ↦ ha' ?_)
      rw [mpullback_apply_eq_zero h]
      exact smul_zero (w a)
    · exact mem_support.2 (right_ne_zero_of_mul (left_ne_zero_of_smul (mem_support.1 ha)))
  -- Integrating along the source, the fibre sums of `w` are the values of `φ`.
  have hleft : integralTopForm oT (fun a ↦ w a • mpullback J I Quiver.Total.left ω a) =
      integralTopForm o (fun x ↦ φ x • ω x) := by
    rw [hs.integralTopForm_fun_smul_mpullback hn hos hw hω hwc]
    refine congrArg _ (funext fun x ↦ congrArg (· • ω x) ?_)
    rw [finsum_mem_congr (g := fun a ↦ φ x * c a.right) rfl fun a (ha : a.left = x) ↦ by
      simp only [w, ha], ← mul_finsum_mem, hc.finsum_eq_one, mul_one]
  -- Integrating along the target, the fibre sums of `w` are `N` times the values of `c` wherever
  -- `ω` does not vanish.
  have hright : integralTopForm oT (fun a ↦ w a • mpullback J I Quiver.Total.right ω a) =
      N * integralTopForm o (fun x ↦ c x • ω x) := by
    rw [ht.integralTopForm_fun_smul_mpullback hn hot hw hω (hωinv ▸ hwc), ← integralTopForm_smul]
    refine congrArg _ (funext fun y ↦ ?_)
    by_cases hy : ω y = 0
    · simp [hy]
    rw [finsum_mem_congr (g := fun a ↦ c y * φ a.left) rfl fun a (ha : a.right = y) ↦ by
      simp only [w, ha, mul_comm], ← mul_finsum_mem,
      Quiver.Total.finsum_mem_preimage_right_singleton_eq_finsum_mem_preimage_left_singleton,
      hN y hy, Pi.smul_apply, smul_smul, mul_comm]
  rw [← hleft, ← hright, hωinv]

/-- **The weighted integral does not depend on the cutoff function.** Let `C` be a groupoid whose
source and target are `C^n` local diffeomorphisms, `n ≠ 0`, of Hausdorff manifolds, and let `o` be
an orientation of the objects such that the source and target are orientation-preserving from an
orientation `oT` of the total arrows. Let `ω` be a continuous top form on the objects, invariant,
`s^*ω = t^*ω`, and with support in the orbit of a compact set `K`. Then `∫ c • ω = ∫ c' • ω` for
any two continuous cutoff functions `c` and `c'`. -/
theorem integralTopForm_smul_eq_of_isCutoff
    (hs : IsLocalDiffeomorph J I n (Quiver.Total.left : Quiver.Total C → C))
    (ht : IsLocalDiffeomorph J I n (Quiver.Total.right : Quiver.Total C → C)) (hn : n ≠ 0)
    {o : Manifold.Orientation I C (Fin k)} {oT : Manifold.Orientation J (Quiver.Total C) (Fin k)}
    (hos : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oT o Quiver.Total.left a)
    (hot : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oT o Quiver.Total.right a)
    {ω : RoughForm I C ℝ k} (hω : IsSmoothForm I 0 ω)
    (hωinv : mpullback J I Quiver.Total.left ω = mpullback J I Quiver.Total.right ω)
    {K : Set C} (hK : IsCompact K)
    (hωK : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ω ⊆
      Quiver.Total.right '' (Quiver.Total.left ⁻¹' K))
    {c c' : C → ℝ} (hc : IsCutoff c) (hcc : Continuous c) (hc' : IsCutoff c')
    (hcc' : Continuous c') :
    integralTopForm o (fun x ↦ c x • ω x) = integralTopForm o (fun x ↦ c' x • ω x) := by
  rw [integralTopForm_smul_eq_mul_of_isCutoff hs ht hn hos hot hω hωinv hcc
    (hc.isCompact_tsupport_smul ht.contMDiff.continuous hK hωK) (fun y _ ↦ hc.finsum_eq_one y) hc'
    hcc', one_mul]

/-- **Characterization of the weighted integral.** Under the hypotheses of
`TauCeti.Quiver.integralTopForm_smul_eq_of_isCutoff`, the weighted integral of `ω` is the integral
of `c • ω` for every continuous cutoff function `c`. -/
theorem weightedIntegral_eq
    (hs : IsLocalDiffeomorph J I n (Quiver.Total.left : Quiver.Total C → C))
    (ht : IsLocalDiffeomorph J I n (Quiver.Total.right : Quiver.Total C → C)) (hn : n ≠ 0)
    {o : Manifold.Orientation I C (Fin k)} {oT : Manifold.Orientation J (Quiver.Total C) (Fin k)}
    (hos : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oT o Quiver.Total.left a)
    (hot : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oT o Quiver.Total.right a)
    {ω : RoughForm I C ℝ k} (hω : IsSmoothForm I 0 ω)
    (hωinv : mpullback J I Quiver.Total.left ω = mpullback J I Quiver.Total.right ω)
    {K : Set C} (hK : IsCompact K)
    (hωK : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ω ⊆
      Quiver.Total.right '' (Quiver.Total.left ⁻¹' K))
    {c : C → ℝ} (hc : IsCutoff c) (hcc : Continuous c) :
    weightedIntegral o ω = integralTopForm o (fun x ↦ c x • ω x) :=
  weightedIntegral_eq_of_forall_isCutoff o ⟨c, hc, hcc⟩ fun _ hc' hcc' ↦
    integralTopForm_smul_eq_of_isCutoff hs ht hn hos hot hω hωinv hK hωK hc' hcc' hc hcc

omit [FiniteDimensional ℝ E'] [IsManifold I 1 C] [T2Space C] [T2Space (Quiver.Total C)] in
/-- The weighted integral commutes with multiplication by a constant. -/
theorem weightedIntegral_smul (o : Manifold.Orientation I C (Fin k)) (r : ℝ)
    (ω : RoughForm I C ℝ k) : weightedIntegral o (r • ω) = r * weightedIntegral o ω := by
  rw [weightedIntegral, weightedIntegral]
  split_ifs with h
  · rw [← integralTopForm_smul]
    exact congrArg _ (funext fun x ↦ smul_comm (h.choose x) r (ω x))
  · rw [mul_zero]

omit [FiniteDimensional ℝ E'] [IsManifold I 1 C] [T2Space C] [T2Space (Quiver.Total C)] in
/-- The weighted integral of the zero form is zero. -/
@[simp]
theorem weightedIntegral_zero (o : Manifold.Orientation I C (Fin k)) :
    weightedIntegral o (0 : RoughForm I C ℝ k) = 0 := by
  simpa using weightedIntegral_smul o 0 (0 : RoughForm I C ℝ k)

omit [FiniteDimensional ℝ E'] [IsManifold I 1 C] [T2Space C] [T2Space (Quiver.Total C)] in
/-- The weighted integral commutes with negation. -/
theorem weightedIntegral_neg (o : Manifold.Orientation I C (Fin k)) (ω : RoughForm I C ℝ k) :
    weightedIntegral o (-ω) = -weightedIntegral o ω := by
  rw [← neg_one_smul ℝ ω, weightedIntegral_smul, neg_one_mul]

omit [T2Space C] [T2Space (Quiver.Total C)] in
/-- The weighted integral is additive on continuous top forms with coarse-compact support, for a
groupoid whose target map is continuous. -/
theorem weightedIntegral_add (ht : Continuous (Quiver.Total.right : Quiver.Total C → C))
    (o : Manifold.Orientation I C (Fin k)) {ω η : RoughForm I C ℝ k} (hω : IsSmoothForm I 0 ω)
    (hη : IsSmoothForm I 0 η) {K L : Set C} (hK : IsCompact K) (hL : IsCompact L)
    (hωK : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ω ⊆
      Quiver.Total.right '' (Quiver.Total.left ⁻¹' K))
    (hηL : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) η ⊆
      Quiver.Total.right '' (Quiver.Total.left ⁻¹' L)) :
    weightedIntegral o (ω + η) = weightedIntegral o ω + weightedIntegral o η := by
  rw [weightedIntegral, weightedIntegral, weightedIntegral]
  split_ifs with h
  · obtain ⟨hc, hcc⟩ := h.choose_spec
    let b := Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
    have hcont : ContMDiff I 𝓘(ℝ, ℝ) 0 h.choose := contMDiff_zero_iff.2 hcc
    rw [← integralTopForm_add_of_integrable o
      ((hω.fun_smul hcont).integrableTopForm (hc.isCompact_tsupport_smul ht hK hωK) b)
      ((hη.fun_smul hcont).integrableTopForm (hc.isCompact_tsupport_smul ht hL hηL) b)]
    exact congrArg _ (funext fun x ↦ smul_add _ _ _)
  · rw [add_zero]

omit [T2Space C] [T2Space (Quiver.Total C)] in
/-- The weighted integral is subtractive on continuous top forms with coarse-compact support, for
a groupoid whose target map is continuous. -/
theorem weightedIntegral_sub (ht : Continuous (Quiver.Total.right : Quiver.Total C → C))
    (o : Manifold.Orientation I C (Fin k)) {ω η : RoughForm I C ℝ k} (hω : IsSmoothForm I 0 ω)
    (hη : IsSmoothForm I 0 η) {K L : Set C} (hK : IsCompact K) (hL : IsCompact L)
    (hωK : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ω ⊆
      Quiver.Total.right '' (Quiver.Total.left ⁻¹' K))
    (hηL : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) η ⊆
      Quiver.Total.right '' (Quiver.Total.left ⁻¹' L)) :
    weightedIntegral o (ω - η) = weightedIntegral o ω - weightedIntegral o η := by
  have hηL' : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (-η) ⊆
      Quiver.Total.right '' (Quiver.Total.left ⁻¹' L) := by
    exact (tsupport_neg (α := E [⋀^Fin k]→L[ℝ] ℝ) η).trans_subset hηL
  rw [sub_eq_add_neg, weightedIntegral_add ht o hω hη.neg hK hL hωK hηL', weightedIntegral_neg,
    ← sub_eq_add_neg]

section Chart

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM 1 M] {G : Type*} [Group G] [Finite G] [MulAction G M] [ContinuousConstSMul G M]

/-- **The chart formula for cutoff integrals.** Let `C` be a groupoid whose source and target are
`C^n` local diffeomorphisms, `n ≠ 0`, of Hausdorff manifolds, preserving an orientation `o` of the
objects. Let `f : M → C` be an orientation-preserving open embedding of a manifold on which a finite
group `G` acts continuously, with a fully faithful functor `F : G ⋉ M ⥤ C` that is `f` on objects:
an orbifold chart `M / G`, whose arrows are all those of `C` between points of the range of `f`,
ineffective isotropy included. If `ω` is a continuous invariant top form on the objects supported
in the orbit of `f '' K` for a compact `K ⊆ M`, then `∫ c • ω = |G|⁻¹ ∫_M f^*ω` for every continuous
cutoff function `c`. -/
theorem integralTopForm_smul_eq_inv_natCard_mul_integralTopForm_mpullback
    (hs : IsLocalDiffeomorph J I n (Quiver.Total.left : Quiver.Total C → C))
    (ht : IsLocalDiffeomorph J I n (Quiver.Total.right : Quiver.Total C → C)) (hn : n ≠ 0)
    {o : Manifold.Orientation I C (Fin k)} {oT : Manifold.Orientation J (Quiver.Total C) (Fin k)}
    (hos : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oT o Quiver.Total.left a)
    (hot : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oT o Quiver.Total.right a)
    {ω : RoughForm I C ℝ k} (hω : IsSmoothForm I 0 ω)
    (hωinv : mpullback J I Quiver.Total.left ω = mpullback J I Quiver.Total.right ω)
    {f : M → C} (hf : IsOpenEmbedding f) {oM : Manifold.Orientation IM M (Fin k)}
    (hfo : ∀ m, Manifold.Orientation.IsOrientationPreservingAt oM o f m)
    (F : ActionCategory G M ⥤ C) [F.Full] [F.Faithful] (hF : ∀ a, F.obj a = f a.back)
    {K : Set M} (hK : IsCompact K)
    (hωK : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ω ⊆
      Quiver.Total.right '' (Quiver.Total.left ⁻¹' (f '' K)))
    {c : C → ℝ} (hc : IsCutoff c) (hcc : Continuous c) :
    integralTopForm o (fun x ↦ c x • ω x) =
      (Nat.card G : ℝ)⁻¹ * integralTopForm oM (mpullback IM I f ω) := by
  have : LocallyCompactSpace C := Manifold.locallyCompact_of_finiteDimensional I
  have hFf (m : M) : F.obj (ActionCategory.objEquiv G M m) = f m :=
    (hF _).trans (congrArg f (ActionCategory.coe_back m))
  -- The translates of `K`, a compact set containing every point of `M` where `f^*ω` is nonzero.
  set L : Set M := ⋃ g : G, g • K
  have hL : IsCompact (f '' L) := (isCompact_iUnion fun g ↦ hK.smul g).image hf.continuous
  have hmemL (m : M) (hm : ω (f m) ≠ 0) : m ∈ L := by
    obtain ⟨a, ⟨x, hx, ha⟩, hma⟩ := hωK (subset_tsupport _ hm)
    obtain ⟨l, r, u⟩ := a
    obtain rfl : l = F.obj (ActionCategory.objEquiv G M x) := ha.symm.trans (hFf x).symm
    obtain rfl : r = F.obj (ActionCategory.objEquiv G M m) := hma.trans (hFf m).symm
    obtain ⟨g, rfl⟩ := ((ActionCategory.orbitRel_iff_isIsomorphic_obj_of_full F).2
      ⟨(asIso u).symm⟩ : MulAction.orbitRel G M m x)
    exact mem_iUnion.2 ⟨g, smul_mem_smul_set hx⟩
  -- A continuous bump `φ` with compact support in the range of `f`, equal to `1` on `f '' L`.
  obtain ⟨φ, hφ1, hφc, hφf, -⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hL hf.isOpen_range (image_subset_range f L)
  -- `φ • ω` and `ω` have the same pullback along `f`.
  have hpull : mpullback IM I f (fun x ↦ φ x • ω x) = mpullback IM I f ω := by
    funext m
    refine mpullback_apply_congr ?_
    by_cases hm : ω (f m) = 0
    · simp [hm]
    · simp [hφ1 (mem_image_of_mem f (hmemL m hm))]
  -- The arrows out of a point where `ω` is nonzero with target in the range of `f` are labelled
  -- by `G`, and their targets lie in `f '' L`.
  have hinj : Injective F.obj := fun p q h ↦
    ActionCategory.back_injective (hf.injective ((hF p).symm.trans (h.trans (hF q))))
  have hφ0 (y : C) (hy : y ∉ range F.obj) : φ y = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h ↦ hy ?_
    obtain ⟨m, rfl⟩ := hφf h
    exact ⟨ActionCategory.objEquiv G M m, hFf m⟩
  have hN (y : C) (hy : ω y ≠ 0) :
      ∑ᶠ b ∈ Quiver.Total.left ⁻¹' {y}, φ b.right = Nat.card G := by
    obtain ⟨a, ⟨x, hx, ha⟩, rfl⟩ := hωK (subset_tsupport _ hy)
    rw [← Quiver.Total.finsum_mem_preimage_left_singleton_eq_of_iso φ (asIso a.hom), ← ha,
      ← hFf x,
      ActionCategory.finsum_mem_preimage_left_singleton_eq_finsum_of_fullyFaithful F hinj hφ0]
    have h1 (g : G) : φ (F.obj (ActionCategory.objEquiv G M (g • x))) = 1 := by
      rw [hFf]
      exact hφ1 (mem_image_of_mem f (mem_iUnion.2 ⟨g, smul_mem_smul_set hx⟩))
    rw [finsum_congr h1, TauCeti.finsum_const, nsmul_eq_mul, mul_one]
  have hφω : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) fun x ↦ φ x • ω x) :=
    hφc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _)
  have key := integralTopForm_smul_eq_mul_of_isCutoff hs ht hn hos hot hω
    hωinv φ.continuous hφω hN hc hcc
  rw [← hf.integralTopForm_mpullback_of_isOrientationPreservingAt hfo
    (φ := fun x ↦ φ x • ω x) ((tsupport_smul_subset_left _ _).trans hφf), hpull] at key
  have hG : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [key, ← mul_assoc, inv_mul_cancel₀ hG, one_mul]

/-- **The chart formula for the weighted integral.** Under the hypotheses of
`TauCeti.Quiver.integralTopForm_smul_eq_inv_natCard_mul_integralTopForm_mpullback`, if the groupoid
has a continuous cutoff function, the weighted integral of `ω` is the chart integral
`|G|⁻¹ ∫_M f^*ω`, which weights the chart by the order of its full group `G`. Continuous cutoff
functions exist for proper groupoids with σ-compact objects
(`TauCeti.Quiver.exists_isCutoff_contMDiff`). -/
theorem weightedIntegral_eq_inv_natCard_mul_integralTopForm_mpullback
    (hs : IsLocalDiffeomorph J I n (Quiver.Total.left : Quiver.Total C → C))
    (ht : IsLocalDiffeomorph J I n (Quiver.Total.right : Quiver.Total C → C)) (hn : n ≠ 0)
    {o : Manifold.Orientation I C (Fin k)} {oT : Manifold.Orientation J (Quiver.Total C) (Fin k)}
    (hos : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oT o Quiver.Total.left a)
    (hot : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oT o Quiver.Total.right a)
    {ω : RoughForm I C ℝ k} (hω : IsSmoothForm I 0 ω)
    (hωinv : mpullback J I Quiver.Total.left ω = mpullback J I Quiver.Total.right ω)
    {f : M → C} (hf : IsOpenEmbedding f) {oM : Manifold.Orientation IM M (Fin k)}
    (hfo : ∀ m, Manifold.Orientation.IsOrientationPreservingAt oM o f m)
    (F : ActionCategory G M ⥤ C) [F.Full] [F.Faithful] (hF : ∀ a, F.obj a = f a.back)
    {K : Set M} (hK : IsCompact K)
    (hωK : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ω ⊆
      Quiver.Total.right '' (Quiver.Total.left ⁻¹' (f '' K)))
    (hcut : ∃ c : C → ℝ, IsCutoff c ∧ Continuous c) :
    weightedIntegral o ω = (Nat.card G : ℝ)⁻¹ * integralTopForm oM (mpullback IM I f ω) := by
  obtain ⟨c, hc, hcc⟩ := hcut
  rw [weightedIntegral_eq hs ht hn hos hot hω hωinv (hK.image hf.continuous) hωK hc hcc]
  exact integralTopForm_smul_eq_inv_natCard_mul_integralTopForm_mpullback hs ht hn hos hot hω hωinv
    hf hfo F hF hK hωK hc hcc

end Chart

end TauCeti.Quiver
