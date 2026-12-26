/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AdjointLift.Basic
public import TauCeti.Algebra.Lie.InnerAutomorphism
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Current.Perfect
import TauCeti.Algebra.Lie.InvariantForm.Basic
import TauCeti.Algebra.Lie.Perfect
import TauCeti.LinearAlgebra.End.Exp
import TauCeti.RingTheory.Nilpotent.Exp.Basic

/-!
# The affine action of unipotent loops

Let `G` be an affine group over a commutative ring `R` with finite projective cotangent space and
Lie algebra `𝔤`, and let `Φ` be an invariant symmetric form on `𝔤`. The loops `g ∈ G(R⸨t⸩)`
preserving `Φ` act on the residue central extension `ĝ = 𝔤⸨t⸩ ⊕ R K`
(`TauCeti.CurrentAlgebra.MaurerCartanAction.lift`, for the Maurer–Cartan action
`TauCeti.CurrentAlgebra.loopMaurerCartanAction`). This file shows that unipotent loops act by inner
automorphisms.

Call a loop `g` unipotent when it acts on the currents by the exponential of `ad x`, for a current
`x` with `ad x` nilpotent; the points of a root subgroup are examples. The currents are assumed to
carry a `ℚ`-action, so that the exponential is defined. Since `IsNilpotent.exp` is invertible only
at nilpotent elements, the equation `Ad g = exp (ad x)` already implies that `ad x` is nilpotent
(`TauCeti.CurrentAlgebra.isNilpotent_ad_of_loopAdjoint_eq_exp_ad`). Invariance of `Φ` implies that
such a `g` preserves `Φ`
(`TauCeti.CurrentAlgebra.mem_adjointFormStabilizer_of_loopAdjoint_eq_exp_ad`). Suppose that `𝔤` is
perfect. Then the affine action of `g` on `ĝ` is the exponential of `ad (x, 0)`
(`TauCeti.CurrentAlgebra.lift_loopMaurerCartanAction_eq_expAd`): both lift `Ad g` and fix `K`, and
such a lift is unique. Thus no computation of the logarithmic derivative of `g` is needed.

## Main results

* `TauCeti.CurrentAlgebra.loopAdjoint_eq_exp_ad`: a loop acting on Laurent-valued tangent vectors
  by an exponential acts on currents by the corresponding exponential.
* `TauCeti.CurrentAlgebra.mem_adjointFormStabilizer_of_loopAdjoint_eq_exp_ad`: a unipotent loop
  preserves every invariant form.
* `TauCeti.CurrentAlgebra.lift_loopMaurerCartanAction_eq_expAd`: the affine action of a
  unipotent loop is inner.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, for the action of the loop group on the affine Kac–Moody algebra.
-/

public section

noncomputable section

open scoped LaurentSeries
open LieAlgebra TauCeti.LieAlgebra WithConv

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- `R`-algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)
local notation "C" => currentAlgebra R 𝔤
local notation "e" => Derivation.tangentScalarExtensionEquiv (R := R) (A := H) (B := R⸨X⸩)

/-- If a loop acts on currents by the exponential of `ad x`, then `ad x` is nilpotent: the action is
invertible, and `IsNilpotent.exp` is invertible only at nilpotent elements. -/
theorem isNilpotent_ad_of_loopAdjoint_eq_exp_ad [Module ℚ (currentAlgebra R 𝔤)]
    {g : WithConv (H →ₐ[R] R⸨X⸩)} {x : C}
    (hg : ∀ u, loopAdjoint R H g u = IsNilpotent.exp (ad R⸨X⸩ C x) u) :
    IsNilpotent (ad R⸨X⸩ C x) := by
  rw [← IsNilpotent.isUnit_exp_iff, Module.End.isUnit_iff, ← funext hg]
  exact (loopAdjoint R H g).bijective

/-- If the adjoint action of a loop `g` on Laurent-valued tangent vectors is the exponential of
`ad (e x)`, for the tangent vector `e x` corresponding to a current `x`, then its adjoint action on
currents is the exponential of `ad x`. -/
theorem loopAdjoint_eq_exp_ad [Module ℚ (currentAlgebra R 𝔤)]
    [Module ℚ (Derivation R H (Bialgebra.CounitAlgebra R H R⸨X⸩))]
    {g : WithConv (H →ₐ[R] R⸨X⸩)} {x : C}
    (hg : ∀ d, Derivation.adDerivation R⸨X⸩
      ((Bialgebra.CounitAlgebra.pointsMulEquiv R H R⸨X⸩).symm g) d =
        IsNilpotent.exp (ad R⸨X⸩ _ (e x)) d) (u : C) :
    loopAdjoint R H g u = IsNilpotent.exp (ad R⸨X⸩ C x) u := by
  let e' := Derivation.tangentScalarExtensionLieEquiv (R := R) (H := H) (B := R⸨X⸩)
  have he (u : C) : e' u = e u := Derivation.tangentScalarExtensionLieEquiv_apply u
  -- The exponential is conjugate to the action of `g` on currents, so it is invertible.
  have hx' : IsNilpotent (ad R⸨X⸩ _ (e x)) := by
    rw [← IsNilpotent.isUnit_exp_iff, Module.End.isUnit_iff, ← funext hg,
      ← (e).bijective.of_comp_iff]
    simp only [Function.comp_def, ← tangentScalarExtensionEquiv_loopAdjoint]
    exact (e).bijective.comp (loopAdjoint R H g).bijective
  have hx : IsNilpotent (ad R⸨X⸩ C x) := by
    rwa [← he, LieEquiv.isNilpotent_ad_apply_iff] at hx'
  apply (e).injective
  rw [tangentScalarExtensionEquiv_loopAdjoint, hg]
  exact (Module.End.map_exp _ hx hx' e (fun v ↦ by
    simp only [ad_apply, Derivation.tangentScalarExtensionEquiv_bracket]) u).symm

variable [Module ℚ (currentAlgebra R (Module.Dual R (Bialgebra.CotangentSpace R H)))]
  {Φ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))}
  (hΦ : Φ.lieInvariant (Module.Dual R (Bialgebra.CotangentSpace R H)))

include hΦ in
/-- **Unipotent loops preserve every invariant form.** A loop acting on currents by the exponential
of `ad x`, for a current `x`, preserves the Laurent-bilinear extension of every invariant form on
the Lie algebra. -/
theorem mem_adjointFormStabilizer_of_loopAdjoint_eq_exp_ad {g : WithConv (H →ₐ[R] R⸨X⸩)} {x : C}
    (hg : ∀ u, loopAdjoint R H g u = IsNilpotent.exp (ad R⸨X⸩ C x) u) :
    g ∈ Derivation.adjointFormStabilizer R⸨X⸩ Φ := by
  rw [mem_adjointFormStabilizer_iff_loopAdjoint]
  intro u v
  have hx := isNilpotent_ad_of_loopAdjoint_eq_exp_ad hg
  rw [hg, hg]
  rw [ad_eq_toEnd] at hx ⊢
  exact (hΦ.baseChange R⸨X⸩).apply_nilpotentExp_toEnd_apply_nilpotentExp_toEnd hx u v

variable (hΦs : Φ.IsSymm)

local notation "EΦ" => LieAlgebra.ofTwoCocycle (twoCocycleOfBilinear R 𝔤 Φ hΦ hΦs)

/-- **The affine action of a unipotent loop is inner.** Suppose that the Lie algebra of the group is
perfect and that the loop `g` acts on currents by the exponential of `ad x` for an ad-nilpotent
current `x`. Then the affine action of `g` on the residue central extension is the exponential of
the adjoint action of `(x, 0)`. In particular the central correction by the logarithmic derivative
of `g` is the one produced by the brackets of the extension. -/
theorem lift_loopMaurerCartanAction_eq_expAd
    [LieAlgebra ℚ (LieAlgebra.ofTwoCocycle (twoCocycleOfBilinear R
      (Module.Dual R (Bialgebra.CotangentSpace R H)) Φ hΦ hΦs))]
    (hperfect : derivedSeries R 𝔤 1 = ⊤) {g : Derivation.adjointFormStabilizer R⸨X⸩ Φ} {x : C}
    (hx : IsNilpotent (ad R C x))
    (hg : ∀ u, loopAdjoint R H g u = IsNilpotent.exp (ad R C x) u) :
    (loopMaurerCartanAction R H Φ).lift hΦ hΦs g = expAd (ofProd _ (x, 0))
      ((ofTwoCocycle.isNilpotent_ad_ofProd_iff _).2 hx).exists_pow_apply_eq_zero := by
  have hnil := (ofTwoCocycle.isNilpotent_ad_ofProd_iff
    (twoCocycleOfBilinear R 𝔤 Φ hΦ hΦs) (m := 0)).2 hx
  have hproj : (ofTwoCocycle.proj _).comp ((loopMaurerCartanAction R H Φ).lift hΦ hΦs g).toLieHom =
      (ofTwoCocycle.proj _).comp (expAd _ hnil.exists_pow_apply_eq_zero).toLieHom := by
    refine LieHom.ext fun v ↦ ?_
    rw [LieHom.comp_apply, LieHom.comp_apply, LieEquiv.coe_toLieHom, LieEquiv.coe_toLieHom,
      MaurerCartanAction.proj_lift, loopMaurerCartanAction_toMonoidHom_apply, hg,
      expAd_apply _ hnil]
    refine (Module.End.map_exp _ hnil hx _ (fun w ↦ ?_) v).symm
    rw [ad_apply, ad_apply, LieHom.map_lie, ofTwoCocycle.proj_apply _ (ofProd _ _),
      Equiv.symm_apply_apply]
  refine LieEquiv.ext fun v ↦ ?_
  obtain ⟨⟨u, z⟩, rfl⟩ := (ofProd _).surjective v
  -- The two lifts agree on the currents, which lie in the derived ideal, and both fix `K`.
  have hu := LieHom.apply_eq_of_comp_eq_of_ker_le_center_of_mem_derivedSeries _ _ _
    (ofTwoCocycle.ker_proj_le_center _) hproj
    (ofProd_current_mem_derivedSeries R 𝔤 Φ hΦ hΦs hperfect u)
  rw [LieEquiv.coe_toLieHom, LieEquiv.coe_toLieHom] at hu
  rw [ofTwoCocycle.ofProd_eq_add_smul_centralElement, map_add, map_add, map_smul, map_smul, hu,
    MaurerCartanAction.lift_centralElement, expAd_apply_of_lie_eq_zero _
      ((LieModule.mem_maxTrivSubmodule R _ _ _).1 (ofTwoCocycle.centralElement_mem_center _) _)]

end TauCeti.CurrentAlgebra
