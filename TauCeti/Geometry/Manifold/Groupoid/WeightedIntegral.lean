/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.LocalDiffeomorph
public import TauCeti.Topology.CategoryTheory.Cutoff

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
charts); the comparison of the weighted integral with chart integrals is not made in this file.

The weighted integral does not depend on the cutoff function
(`TauCeti.Quiver.integralTopForm_smul_eq_of_isCutoff`), provided `ω` is continuous and its support
is *coarse-compact*: contained in the orbit of a compact set of objects. For two cutoff functions
`c` and `c'`, the weight `a ↦ c (s a) * c' (t a)` on the total arrows integrates `s^*ω = t^*ω` to
both integrals. Its sums over the arrows with source `x` are `c x`, since the values of `c'` there
sum to one, and its sums over the arrows with target `y` are `c' y`, since inverting arrows
exchanges the two kinds of sums
(`Quiver.Total.finsum_mem_preimage_right_singleton_eq_finsum_mem_preimage_left_singleton`).
Integration along the source and along the target, both orientation-preserving local
diffeomorphisms, pushes such weights forward to their fibre sums
(`IsLocalDiffeomorph.integralTopForm_fun_smul_mpullback`), which gives
`∫ c • ω = ∫_{arrows} (c ∘ s) (c' ∘ t) s^*ω = ∫ c' • ω`. Here `c • ω` has compact support
(`TauCeti.Quiver.IsCutoff.isCompact_tsupport_smul`). Continuous cutoff functions exist for proper
étale groupoids with σ-compact objects (`TauCeti.Quiver.exists_isCutoff_contMDiff`).

The weighted integral commutes with constant multiples (`TauCeti.Quiver.weightedIntegral_smul`)
and is additive on continuous forms with coarse-compact support
(`TauCeti.Quiver.weightedIntegral_add`, `TauCeti.Quiver.weightedIntegral_sub`).

## Main definitions

* `TauCeti.Quiver.weightedIntegral o ω`: the integral of `c • ω` for a chosen continuous cutoff
  function `c`.

## Main results

* `TauCeti.Quiver.integralTopForm_smul_eq_of_isCutoff`: the integral of `c • ω` does not depend on
  the continuous cutoff function `c`.
* `TauCeti.Quiver.weightedIntegral_eq`: the weighted integral is the integral of `c • ω` for every
  continuous cutoff function `c`.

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

open Set Function
open scoped Manifold Topology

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

variable [T2Space C] [T2Space (Quiver.Total C)] {n : WithTop ℕ∞}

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
  -- The weight `a ↦ c (s a) * c' (t a)` on the total arrows.
  set w : Quiver.Total C → ℝ := fun a ↦ c a.left * c' a.right
  have hw : Continuous w :=
    (hcc.comp hs.contMDiff.continuous).mul (hcc'.comp ht.contMDiff.continuous)
  -- `w • s^*ω` vanishes off the arrows with source in the support of `c • ω` and target in the
  -- support of `c'`, a compact set.
  have hcK := hc.isCompact_tsupport_smul ht.contMDiff.continuous hK hωK
  have hwc : IsCompact (_root_.tsupport (α := E' [⋀^Fin k]→L[ℝ] ℝ)
      fun a ↦ w a • mpullback J I Quiver.Total.left ω a) := by
    have hcK' := hc'.isCompact_preimage_inter hcK
    refine hcK'.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun a ha ↦ ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩) hcK'.isClosed)
    · have ha' := mem_support.1 ha
      refine mem_support.2 (smul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_smul ha'))
        fun h ↦ ha' ?_)
      rw [mpullback_apply_eq_zero h]
      exact smul_zero (w a)
    · exact mem_support.2 (right_ne_zero_of_mul (left_ne_zero_of_smul (mem_support.1 ha)))
  -- Integrating along the source, the fibre sums of `w` are the values of `c`.
  have hleft : integralTopForm oT (fun a ↦ w a • mpullback J I Quiver.Total.left ω a) =
      integralTopForm o (fun x ↦ c x • ω x) := by
    rw [hs.integralTopForm_fun_smul_mpullback hn hos hw hω hwc]
    refine congrArg _ (funext fun x ↦ congrArg (· • ω x) ?_)
    rw [finsum_mem_congr (g := fun a ↦ c x * c' a.right) rfl fun a (ha : a.left = x) ↦ by
      simp only [w, ha], ← mul_finsum_mem, hc'.finsum_eq_one, mul_one]
  -- Integrating along the target, the fibre sums of `w` are the values of `c'`.
  have hright : integralTopForm oT (fun a ↦ w a • mpullback J I Quiver.Total.right ω a) =
      integralTopForm o (fun x ↦ c' x • ω x) := by
    rw [ht.integralTopForm_fun_smul_mpullback hn hot hw hω (hωinv ▸ hwc)]
    refine congrArg _ (funext fun y ↦ congrArg (· • ω y) ?_)
    rw [finsum_mem_congr (g := fun a ↦ c' y * c a.left) rfl fun a (ha : a.right = y) ↦ by
      simp only [w, ha, mul_comm], ← mul_finsum_mem,
      Quiver.Total.finsum_mem_preimage_right_singleton_eq_finsum_mem_preimage_left_singleton,
      hc.finsum_eq_one, mul_one]
  rw [← hleft, ← hright, hωinv]

open Classical in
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
    weightedIntegral o ω = integralTopForm o (fun x ↦ c x • ω x) := by
  rw [weightedIntegral]
  split_ifs with h
  · exact integralTopForm_smul_eq_of_isCutoff hs ht hn hos hot hω hωinv hK hωK h.choose_spec.1
      h.choose_spec.2 hc hcc
  · exact absurd ⟨c, hc, hcc⟩ h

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

end TauCeti.Quiver
