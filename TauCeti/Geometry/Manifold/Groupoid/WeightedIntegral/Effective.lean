/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Effective
public import TauCeti.Geometry.Manifold.Groupoid.WeightedIntegral.Basic
public import TauCeti.Topology.CategoryTheory.Groupoid.Effective.Cutoff

/-!
# Weighted integrals over the effective quotient

Let `C` be a proper étale groupoid presenting an orbifold, with ineffective kernels `K_x`
(`TauCeti.ineffectiveKernel`), the arrows inducing the identity germ at their source, and let
`C_eff` be its effective quotient (`TauCeti.EffectiveQuotient C`). Both groupoids have the same
objects and the same coarse space, but each isotropy group of `C_eff` is the isotropy group of `C`
divided by the ineffective kernel. The weighted integral (`TauCeti.Quiver.weightedIntegral`)
counts every arrow, so it weights a point by the inverse order of its full isotropy group: the two
groupoids give different integrals. This file compares them.

A top form `ω` on the objects of `C` is also a top form on the objects of `C_eff`, read through
the identification `(EffectiveQuotient.objEquiv C).symm` of the objects. When the order
`|K_x|` of the ineffective kernel is locally constant in `x`, as it is for a proper étale groupoid
over a boundaryless model (`TauCeti.isLocallyConstant_card_ineffectiveKernel`),

`∫_(C_eff) ω = ∫_C |K| ω`

(`TauCeti.Quiver.weightedIntegral_mpullback_objEquiv_symm`). So where the ineffective kernel has
order `m` throughout the support of `ω`, for instance on a connected orbifold,
`∫_(C_eff) ω = m ∫_C ω` (`TauCeti.Quiver.weightedIntegral_mpullback_objEquiv_symm_eq_natCast_mul`):
in each orbifold chart `U / G` the chart group `G` is replaced by its quotient by a kernel of order
`m`, which multiplies the chart integral `|G|⁻¹ ∫_U ω` by `m`.

The comparison holds for every continuous cutoff function `d` of `C_eff`, with no further
hypothesis on the arrows of `C_eff`
(`TauCeti.Quiver.integralTopForm_smul_mpullback_objEquiv_symm_eq_weightedIntegral`): the
function `x ↦ d(x) / |K_x|` is a cutoff function of `C`
(`TauCeti.Quiver.IsCutoff.of_effectiveQuotient`), and
`d • ω = (d / |K|) • (|K| ω)`. Conversely `C_eff` has a continuous cutoff function as soon as `C`
does (`TauCeti.Quiver.IsCutoff.effectiveQuotient`), so when neither has one both weighted
integrals vanish.

## Main results

* `TauCeti.Quiver.integralTopForm_smul_mpullback_objEquiv_symm_eq_weightedIntegral`: for every
  continuous cutoff function `d` of `C_eff`, `∫ d • ω = ∫_C |K| ω`.
* `TauCeti.Quiver.weightedIntegral_mpullback_objEquiv_symm`: `∫_(C_eff) ω = ∫_C |K| ω`.
* `TauCeti.Quiver.weightedIntegral_mpullback_objEquiv_symm_eq_natCast_mul`: where the ineffective
  kernel has order `m` on the support of `ω`, `∫_(C_eff) ω = m ∫_C ω`.

## References

* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Chapter 1 (ineffective orbifolds and their
  effective reductions) and Section 2.1 (integration on orbifolds).
* A. Weinstein, *The volume of a differentiable stack*, Lett. Math. Phys. 90 (2009), 353–371
  (integration on proper étale groupoids with cutoff functions).
-/

public section

open Set Function CategoryTheory Topology
open scoped Manifold

namespace TauCeti.Quiver

variable {E E' H H' C : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [Groupoid C] [TopologicalSpace C] [ChartedSpace H C] [IsManifold I 1 C] [T2Space C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J 1 (Quiver.Total C)] [T2Space (Quiver.Total C)] [IsTopologicalGroupoid C]
  {n : WithTop ℕ∞} {k : ℕ}

/-- **Cutoff integrals over the effective quotient.** Let `C` be a groupoid whose source and target
are `C^n` local diffeomorphisms, `n ≠ 0`, of Hausdorff manifolds, with proper source-target map and
preserving an orientation `o` of the objects, and suppose that the order `|K_x|` of the ineffective
kernel is locally constant in `x`. Let `ω` be a continuous invariant top form with coarse-compact
support, and read it on the objects of the effective quotient, with an orientation `oE` for which
the identification of the objects preserves orientation. Then for every continuous cutoff function
`d` of the effective quotient, `∫ d • ω = ∫_C |K| ω`. -/
theorem integralTopForm_smul_mpullback_objEquiv_symm_eq_weightedIntegral
    (hs : IsLocalDiffeomorph J I n (Quiver.Total.left : Quiver.Total C → C))
    (ht : IsLocalDiffeomorph J I n (Quiver.Total.right : Quiver.Total C → C)) (hn : n ≠ 0)
    (hp : IsProperMap fun a : Quiver.Total C ↦ (a.left, a.right))
    {o : Manifold.Orientation I C (Fin k)} {oT : Manifold.Orientation J (Quiver.Total C) (Fin k)}
    (hos : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oT o Quiver.Total.left a)
    (hot : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oT o Quiver.Total.right a)
    {ω : RoughForm I C ℝ k} (hω : IsSmoothForm I 0 ω)
    (hωinv : mpullback J I Quiver.Total.left ω = mpullback J I Quiver.Total.right ω)
    {K : Set C} (hK : IsCompact K)
    (hωK : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ω ⊆
      Quiver.Total.right '' (Quiver.Total.left ⁻¹' K))
    (hκ : IsLocallyConstant fun x ↦ Nat.card (ineffectiveKernel hs.isLocalHomeomorph x))
    {oE : Manifold.Orientation I (EffectiveQuotient C) (Fin k)}
    (hoE : ∀ y, Manifold.Orientation.IsOrientationPreservingAt oE o
      (EffectiveQuotient.objEquiv C).symm y)
    {d : EffectiveQuotient C → ℝ} (hd : IsCutoff d) (hdc : Continuous d) :
    integralTopForm oE (fun y ↦ d y • mpullback I I (EffectiveQuotient.objEquiv C).symm ω y) =
      weightedIntegral o fun x ↦
        (Nat.card (ineffectiveKernel hs.isLocalHomeomorph x) : ℝ) • ω x := by
  have hκ0 (x : C) : (Nat.card (ineffectiveKernel hs.isLocalHomeomorph x) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (natCard_ineffectiveKernel_pos hs.isLocalHomeomorph hp x).ne'
  have hκc : Continuous fun x ↦ (Nat.card (ineffectiveKernel hs.isLocalHomeomorph x) : ℝ) :=
    (hκ.comp ((↑) : ℕ → ℝ)).continuous
  -- Read on the objects of `C`, the integrand is `d • ω`.
  have hpull : (fun y ↦ d y • mpullback I I (EffectiveQuotient.objEquiv C).symm ω y) =
      mpullback I I (EffectiveQuotient.objEquiv C).symm
        (fun x ↦ d ((toEffectiveQuotient C).obj x) • ω x) := by
    rw [mpullback_fun_smul]
    simp only [toEffectiveQuotient_obj_objEquiv_symm]
  have hf : IsOpenEmbedding (EffectiveQuotient.objEquiv C).symm :=
    EffectiveQuotient.coe_objHomeomorph_symm (C := C) ▸
      (EffectiveQuotient.objHomeomorph C).symm.isOpenEmbedding
  rw [hpull, hf.integralTopForm_mpullback_of_isOrientationPreservingAt hoE
    (by rw [(EffectiveQuotient.objEquiv C).symm.surjective.range_eq]; exact subset_univ _)]
  -- The form `|K| ω` is continuous, invariant and has coarse-compact support, and
  -- `x ↦ d(x) / |K_x|` is a continuous cutoff function of `C`.
  have hκinv : mpullback J I Quiver.Total.left
        (fun x ↦ (Nat.card (ineffectiveKernel hs.isLocalHomeomorph x) : ℝ) • ω x) =
      mpullback J I Quiver.Total.right
        (fun x ↦ (Nat.card (ineffectiveKernel hs.isLocalHomeomorph x) : ℝ) • ω x) := by
    rw [mpullback_fun_smul, mpullback_fun_smul, hωinv]
    funext a
    rw [card_ineffectiveKernel_eq_of_iso hs.isLocalHomeomorph (asIso a.hom)]
  rw [weightedIntegral_eq hs ht hn hos hot (hω.fun_smul_of_continuous hκc) hκinv hK
    ((tsupport_smul_subset_right (α := E [⋀^Fin k]→L[ℝ] ℝ) _ ω).trans hωK)
    (hd.of_effectiveQuotient hs.isLocalHomeomorph hp)
    ((hdc.comp isHomeomorph_toEffectiveQuotient_obj.continuous).div hκc hκ0)]
  refine congrArg _ (funext fun x ↦ ?_)
  rw [smul_smul, div_mul_cancel₀ _ (hκ0 x)]

/-- **The weighted integral over the effective quotient.** Let `C` be a groupoid whose source and
target are `C^n` local diffeomorphisms, `n ≠ 0`, of Hausdorff manifolds, with proper source-target
map and preserving an orientation `o` of the objects, and suppose that the order `|K_x|` of the
ineffective kernel is locally constant in `x`. Let `ω` be a continuous invariant top form with
coarse-compact support, and read it on the objects of the effective quotient, with an orientation
`oE` for which the identification of the objects preserves orientation. Then
`∫_(C_eff) ω = ∫_C |K| ω`: the effective quotient weights every point by the inverse order of its
isotropy group divided by the ineffective kernel. -/
theorem weightedIntegral_mpullback_objEquiv_symm
    (hs : IsLocalDiffeomorph J I n (Quiver.Total.left : Quiver.Total C → C))
    (ht : IsLocalDiffeomorph J I n (Quiver.Total.right : Quiver.Total C → C)) (hn : n ≠ 0)
    (hp : IsProperMap fun a : Quiver.Total C ↦ (a.left, a.right))
    {o : Manifold.Orientation I C (Fin k)} {oT : Manifold.Orientation J (Quiver.Total C) (Fin k)}
    (hos : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oT o Quiver.Total.left a)
    (hot : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oT o Quiver.Total.right a)
    {ω : RoughForm I C ℝ k} (hω : IsSmoothForm I 0 ω)
    (hωinv : mpullback J I Quiver.Total.left ω = mpullback J I Quiver.Total.right ω)
    {K : Set C} (hK : IsCompact K)
    (hωK : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ω ⊆
      Quiver.Total.right '' (Quiver.Total.left ⁻¹' K))
    (hκ : IsLocallyConstant fun x ↦ Nat.card (ineffectiveKernel hs.isLocalHomeomorph x))
    {oE : Manifold.Orientation I (EffectiveQuotient C) (Fin k)}
    (hoE : ∀ y, Manifold.Orientation.IsOrientationPreservingAt oE o
      (EffectiveQuotient.objEquiv C).symm y) :
    weightedIntegral oE (mpullback I I (EffectiveQuotient.objEquiv C).symm ω) =
      weightedIntegral o fun x ↦
        (Nat.card (ineffectiveKernel hs.isLocalHomeomorph x) : ℝ) • ω x := by
  have hκc : Continuous fun x ↦ (Nat.card (ineffectiveKernel hs.isLocalHomeomorph x) : ℝ) :=
    (hκ.comp ((↑) : ℕ → ℝ)).continuous
  by_cases hcut : ∃ c : C → ℝ, IsCutoff c ∧ Continuous c
  · -- The effective quotient has the continuous cutoff function `x ↦ |K_x| c(x)`.
    obtain ⟨c, hc, hcc⟩ := hcut
    have hec : Continuous (EffectiveQuotient.objEquiv C).symm :=
      EffectiveQuotient.coe_objHomeomorph_symm (C := C) ▸
        (EffectiveQuotient.objHomeomorph C).symm.continuous
    exact weightedIntegral_eq_of_forall_isCutoff oE
      ⟨_, hc.effectiveQuotient hs.isLocalHomeomorph, (hκc.mul hcc).comp hec⟩ fun d hd hdc ↦
        integralTopForm_smul_mpullback_objEquiv_symm_eq_weightedIntegral hs ht hn hp hos hot hω
          hωinv hK hωK hκ hoE hd hdc
  · -- Otherwise neither groupoid has a continuous cutoff function, and both integrals vanish.
    rw [weightedIntegral_of_not_exists hcut, weightedIntegral_of_not_exists]
    rintro ⟨d, hd, hdc⟩
    have hκ0 (x : C) : (Nat.card (ineffectiveKernel hs.isLocalHomeomorph x) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (natCard_ineffectiveKernel_pos hs.isLocalHomeomorph hp x).ne'
    exact hcut ⟨_, hd.of_effectiveQuotient hs.isLocalHomeomorph hp,
      (hdc.comp isHomeomorph_toEffectiveQuotient_obj.continuous).div hκc hκ0⟩

/-- **The effective integral is `m` times the full integral.** Under the hypotheses of
`TauCeti.Quiver.weightedIntegral_mpullback_objEquiv_symm`, if the ineffective kernel has order `m`
at every point where `ω` does not vanish, for instance on a connected orbifold, then
`∫_(C_eff) ω = m ∫_C ω`. -/
theorem weightedIntegral_mpullback_objEquiv_symm_eq_natCast_mul
    (hs : IsLocalDiffeomorph J I n (Quiver.Total.left : Quiver.Total C → C))
    (ht : IsLocalDiffeomorph J I n (Quiver.Total.right : Quiver.Total C → C)) (hn : n ≠ 0)
    (hp : IsProperMap fun a : Quiver.Total C ↦ (a.left, a.right))
    {o : Manifold.Orientation I C (Fin k)} {oT : Manifold.Orientation J (Quiver.Total C) (Fin k)}
    (hos : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oT o Quiver.Total.left a)
    (hot : ∀ a, Manifold.Orientation.IsOrientationPreservingAt oT o Quiver.Total.right a)
    {ω : RoughForm I C ℝ k} (hω : IsSmoothForm I 0 ω)
    (hωinv : mpullback J I Quiver.Total.left ω = mpullback J I Quiver.Total.right ω)
    {K : Set C} (hK : IsCompact K)
    (hωK : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ω ⊆
      Quiver.Total.right '' (Quiver.Total.left ⁻¹' K))
    (hκ : IsLocallyConstant fun x ↦ Nat.card (ineffectiveKernel hs.isLocalHomeomorph x))
    {m : ℕ} (hm : ∀ x, ω x ≠ 0 → Nat.card (ineffectiveKernel hs.isLocalHomeomorph x) = m)
    {oE : Manifold.Orientation I (EffectiveQuotient C) (Fin k)}
    (hoE : ∀ y, Manifold.Orientation.IsOrientationPreservingAt oE o
      (EffectiveQuotient.objEquiv C).symm y) :
    weightedIntegral oE (mpullback I I (EffectiveQuotient.objEquiv C).symm ω) =
      m * weightedIntegral o ω := by
  rw [weightedIntegral_mpullback_objEquiv_symm hs ht hn hp hos hot hω hωinv hK hωK hκ hoE,
    ← weightedIntegral_smul]
  refine congrArg _ (funext fun x ↦ ?_)
  by_cases hx : ω x = 0
  · simp [hx]
  · rw [hm x hx, Pi.smul_apply]

end TauCeti.Quiver
