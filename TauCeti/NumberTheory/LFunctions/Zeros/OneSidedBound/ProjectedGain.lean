/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
public import TauCeti.RepresentationTheory.Subrepresentation.ProjectedTranslate
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.RepresentationTheory.GroupAlgebra.IdempotentCoefficients
import TauCeti.RepresentationTheory.GroupAlgebra.Ultrametric

/-!
# Prime-adic bounds for projected Poincaré translates

A seesaw identity identifies an unprojected lift with a scalar multiple of a composite lift.
Dividing by the seesaw scalar and applying the group-order-scaled central projection preserves
any prime-adic coordinate bound valid on the orbit of the composite value. In particular a
net-gain bound is preserved before applying the rational prime-gain normalization. This
transfer does not shrink the submodule on which the composite estimates hold.

The normalization is that of `New.Data.normalizedPoincare` and
`New.Data.normalizedPoincare_mem_integralVectors` in
[lsernau/grh-lean, `New/Reduction/ShortAndEnough.lean` at `72fead1`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean
-/

public section

namespace TauCeti.PrimePadicIso

open Representation Representation.IntertwiningMap

/-- Cancel the seesaw scalar and apply the order-scaled central idempotent. Every projected
translate satisfies the same prime-adic coordinate bound as the orbit of the composite lift. -/
theorem norm_normalizedProjectedTranslate_le_of_seesaw (ι : PrimePadicIso)
    {G U V W : Type*} [Group G] [AddCommMonoid U] [Module ℂ U]
    [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    {ρ : Representation ℂ G V} {τ : Representation ℂ G W} (L : ρ.IntertwiningMap τ)
    {e : MonoidAlgebra ℂ G} (hc : e ∈ Submonoid.center (MonoidAlgebra ℂ G))
    (he : IsIdempotentElem e) (P : U →ₗ[ℂ] V) (x : U) (c : ℂˣ) (z : W)
    (hsee : L (P x) = (c : ℂ) • z) (coord : W →ₗ[ℂ] ℂ) {B : ℝ}
    (hB : ∀ g, ‖ι.iso (coord (τ g z))‖ ≤ B) (s : G) :
    ‖ι.iso (coord (L (((centralAlgebraMul ρ hc).normalizedProjectedTranslate P
      ((Nat.card G : ℂ) * (c : ℂ)⁻¹) s x) : V)))‖ ≤ B := by
  let v : V := ρ s ((c : ℂ)⁻¹ • P x)
  let a : MonoidAlgebra ℂ G := (Nat.card G : ℂ) • e
  let f := ι.iso.toRingHom.toSemilinearMap.comp (coord.comp L.toLinearMap)
  have hf (y : V) : f y = ι.iso (coord (L y)) := by
    dsimp only [f]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, RingHom.coe_toSemilinearMap,
      IntertwiningMap.toLinearMap_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  have hc' : e ∈ Subring.center (MonoidAlgebra ℂ G) :=
    Subring.mem_center_iff.mpr (Submonoid.mem_center_iff.mp hc)
  have hau : ∀ g ∈ a.coeff.support, ‖ι.iso.toRingHom (a.coeff g)‖ ≤ 1 := by
    intro g _
    simpa only [a, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      RingHom.toIntAlgHom_apply] using
      IsUltrametricDist.norm_le_one_of_isIntegral (fun _ _ _ ↦ norm_pow _ _)
        ((he.isIntegral_card_mul_coeff hc' g).map ι.iso.toRingHom.toIntAlgHom)
  have horbit (g : G) : ‖f (ρ g v)‖ ≤ B := by
    rw [hf]
    simpa only [v, IntertwiningMap.isIntertwining, map_smul, hsee,
      inv_smul_smul₀ c.ne_zero, ← mul_apply_eq_comp, ← map_mul] using hB (g * s)
  have h := ρ.norm_map_asAlgebraHom_apply_le_of_isUltrametricDist a v f hau horbit
  rw [hf] at h
  rw [IntertwiningMap.coe_normalizedProjectedTranslate_apply, centralAlgebraMul_apply, mul_smul]
  simpa only [a, v, map_smul, LinearMap.smul_apply, smul_comm ((c : ℂ)⁻¹) (Nat.card G : ℂ)]
    using h

end TauCeti.PrimePadicIso
