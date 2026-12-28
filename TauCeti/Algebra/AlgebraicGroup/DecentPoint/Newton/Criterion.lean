/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DecentPoint.Newton.Morphism
import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.DecentPoint.Newton.Slopes
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.SlopeSpace.Centralizer
import TauCeti.Algebra.DirectSum.Internal

/-!
# A criterion for a point to be decent

Let `L` be an extension of a field `E` with an automorphism `σ`, let `π ∈ Lˣ` be fixed by `σ`, let
`G` be an affine group over `E` with coordinate ring `H`, and let `b ∈ G(L)` have a Newton morphism
`ν_b` (`TauCeti.SlopeProtorus.newtonHom`). If `b` is decent of period `r` with cocharacter `l`, then
`l = r ν_b` (`TauCeti.IsDecentPoint.character_one_comp_eq`) and `b σ(b) ⋯ σ^(r-1)(b) = l(π)`. This
file proves the converse. The condition in the definition of a decent point that `σ ^ r` fixes the
cocharacter is a consequence of the other two: `l(π)` acts on the functions of slope `q` as the
scalar `π ^ (r q)`, so it lies in the `σ`-centralizer of `b`, and it follows that `σ ^ r` fixes `b`.

The criterion is then used to recognize the decent points among the `σ`-conjugates of `b`. Let
`r > 0` be such that `r ν_b` is a cocharacter, and let the functions `x` on `G_L` with
`(b σ) ^ r x = π ^ a • x` for some `a` generate the coordinate ring. If `σ ^ r` fixes the values of
`g ∈ G(L)` at such generators, then `g b σ(g)⁻¹` is decent of period `r`.

## Main results

* `TauCeti.isDecentPoint_iff_character_one_comp_eq_and_twistedNorm_eq`: `b` is decent of period
  `r > 0` with cocharacter `l` if and only if `l = r ν_b` and `b σ(b) ⋯ σ^(r-1)(b) = l(π)`. This
  uses no inverses in `G`, so it is stated for a bialgebra `H`, that is, for an affine monoid.
* `TauCeti.isDecentPoint_mul_mul_mapValue_inv_of_forall_iterate_eq`: the criterion for
  `g b σ(g)⁻¹` to be decent.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.3.
* M. Rapoport, T. Zink, *Period Spaces for p-divisible Groups*, Annals of Mathematics Studies 141
  (1996), Definition 1.8.
-/

public section

open TensorProduct WithConv TauCeti.SlopeProtorus TauCeti.Cocharacter

namespace TauCeti

variable {E L H : Type*} [Field E] [Field L] [Algebra E L] {σ : L ≃ₐ[E] L} {π : Lˣ} {r : ℕ}

section Bialgebra

variable [Semiring H] [Bialgebra E H] {b : WithConv (H →ₐ[E] L)}
  {l : L ⊗[E] H →ₐc[L] LaurentPolynomial L}

attribute [local instance] Comodule.baseChange in
/-- **A criterion for a point to be decent.** Let `r > 0`. A point `b` is decent of period `r` with
cocharacter `l` if and only if `r ν_b` is the composite of the character `D → 𝔾ₘ` of slope `1` with
`l`, and `b σ(b) ⋯ σ^(r-1)(b) = l(π)`. It is then automatic that `σ ^ r` fixes `l`. -/
theorem isDecentPoint_iff_character_one_comp_eq_and_twistedNorm_eq
    (hσπ : (σ : L →ₐ[E] L) π = π) (hr : 0 < r) (h : DirectSum.IsInternal
      ((Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L) b).slopeSpace (π : L))) :
    IsDecentPoint σ π b r l ↔
      (character L 1).comp l = (scale L r).comp (newtonHom π.ne_zero hσπ h) ∧
        AlgHom.baseChangePointsMulEquiv ((AlgHom.mapValue (σ : L →ₐ[E] L)).twistedNorm r b) =
          pointsHom L l π := by
  refine ⟨fun hb ↦ ⟨hb.character_one_comp_eq hσπ h, hb.twistedNorm_eq⟩,
    fun ⟨hl, hN⟩ ↦ ⟨hr, ?_, hN⟩⟩
  let τ := AlgHom.mapValue (H := H) (σ : L →ₐ[E] L)
  -- `l(π)` acts on functions of slope `q` as `π ^ (r q)`, so it is in the `σ`-centralizer of `b`.
  have hcomm : b * τ (τ.twistedNorm r b) = τ.twistedNorm r b * b := by
    have h1 := Comodule.mul_mapValue_eq_mul_of_endOfPoint_slopeSpace (b := b) (s := id)
      (σ := (σ : L →ₐ[E] L)) (τ := (σ : L →ₐ[E] L))
      (c := fun q ↦ ((π ^ ⌊q * r⌋ : Lˣ) : L)) (p := τ.twistedNorm r b) (.id E L) rfl hσπ
      h.submodule_iSup_eq_top (fun q x hx ↦ ?_) fun q ↦ by
        rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hσπ]
    · rwa [AlgHom.mapValue_id] at h1
    · rw [AlgHom.toLinearMap_id, LinearMap.rTensor_id, LinearMap.id_apply]
      exact Comodule.endOfPoint_eq_zpow_smul_of_mem_cocharacterWeightSpace hN
        (slopeSpace_le_cocharacterWeightSpace_floor H π.ne_zero hσπ h hl q hx)
  -- So `σ ^ r` fixes `b`, and hence `l(π)`.
  have hfix : τ^[r] (τ.twistedNorm r b) = τ.twistedNorm r b := by
    rw [MonoidHom.iterate_twistedNorm]
    congr 1
    rw [← MonoidHom.twistedNorm_succ, MonoidHom.twistedNorm_succ'] at hcomm
    -- The norm of `b` is a unit, because it is the value of `l` at the unit `π`.
    have hunit : IsUnit (τ.twistedNorm r b) :=
      (MulEquiv.isUnit_map (AlgHom.baseChangePointsMulEquiv (k := E) (A := H) (K := L) (R := L))).1
        (hN ▸ (Group.isUnit π).map (pointsHom L l))
    exact hunit.mul_left_cancel hcomm
  have hu : Units.map ((σ ^ r : L ≃ₐ[E] L) : L →ₐ[E] L).toMonoidHom π = π :=
    Units.ext (by simpa using Function.iterate_fixed hσπ r)
  have h1 := BialgHom.mapValue_baseChangePointsMulEquiv_symm_pointsHom
    (φ := ((σ ^ r : L ≃ₐ[E] L) : L →ₐ[E] L)) (σ ^ r) l (fun _ ↦ rfl) π
  rw [hu, ← hN, MulEquiv.symm_apply_apply, ← AlgEquiv.iterate_mapValue, hfix,
    MulEquiv.eq_symm_apply, hN] at h1
  -- A cocharacter is determined by its value at `π`, because `π` has infinite order.
  have : Nontrivial (L ⊗[E] H) := (Bialgebra.counitAlgHom L _).toRingHom.domain_nontrivial
  exact BialgHom.eq_of_pointsHom_eq (A := L) Function.injective_id
    (LinearMap.not_isOfFinOrder_of_iSupIndep_slopeSpace h.submodule_iSupIndep
      (Comodule.isRightComoduleAlgebra_regular.semilinearEndOfPoint_one _ b) one_ne_zero) h1.symm

end Bialgebra

section HopfAlgebra

variable [CommSemiring H] [HopfAlgebra E H] {b : WithConv (H →ₐ[E] L)}
  {l : L ⊗[E] H →ₐc[L] LaurentPolynomial L}

attribute [local instance] Comodule.baseChange in
/-- If `σ ^ r` fixes the values of `g` at generators of the coordinate ring that `(b σ) ^ r`
multiplies by powers of `π`, then `σ ^ r (g) = g l(π)⁻¹ (b σ(b) ⋯ σ^(r-1)(b))`, for `l = r ν_b`. -/
private theorem iterate_mapValue_eq_of_forall_iterate_eq (hσπ : (σ : L →ₐ[E] L) π = π)
    (hr : 0 < r) (h : DirectSum.IsInternal
      ((Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L) b).slopeSpace (π : L)))
    (hl : (character L 1).comp l = (scale L r).comp (newtonHom π.ne_zero hσπ h))
    {g : WithConv (H →ₐ[E] L)} {S : Set (L ⊗[E] H)} (hS : Algebra.adjoin L S = ⊤)
    (hSb : ∀ x ∈ S, ∃ a : ℤ,
      (Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L) b)^[r] x = (π : L) ^ a • x)
    (hSg : ∀ x ∈ S, σ^[r] ((AlgHom.baseChangePointsMulEquiv g).ofConv x) =
      (AlgHom.baseChangePointsMulEquiv g).ofConv x) :
    (AlgHom.mapValue (σ : L →ₐ[E] L))^[r] g =
      g * (AlgHom.baseChangePointsMulEquiv.symm (pointsHom L l π))⁻¹ *
        (AlgHom.mapValue (σ : L →ₐ[E] L)).twistedNorm r b := by
  let τ := AlgHom.mapValue (H := H) (σ : L →ₐ[E] L)
  let p := (AlgHom.baseChangePointsMulEquiv (k := E)).symm (pointsHom L l π)
  have hp : AlgHom.baseChangePointsMulEquiv p = pointsHom L l π := MulEquiv.apply_symm_apply ..
  apply (AlgHom.baseChangePointsMulEquiv (K := L)).injective
  -- It suffices to compare the values at `σ ^ r x`, for the generators `x`.
  refine (SemilinearAut.standard H (σ ^ r)).toPointsAut.symm.injective <|
    ofConv_injective <| AlgHom.ext_of_adjoin_eq_top hS fun x hx ↦ ?_
  rw [SemilinearAut.symm_toPointsAut_apply, SemilinearAut.symm_toPointsAut_apply,
    SemilinearAut.standard_apply]
  congr 1
  obtain ⟨a, ha⟩ := hSb x hx
  have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hw := slopeSpace_le_cocharacterWeightSpace_floor H π.ne_zero hσπ h hl (a / r)
    (LinearMap.mem_slopeSpace_of_iterate_eq hr (mul_div_cancel₀ _ hr').symm ha)
  rw [div_mul_cancel₀ _ hr', Int.floor_intCast] at hw
  have hp' : AlgHom.baseChangePointsMulEquiv p⁻¹ = pointsHom L l π⁻¹ := by
    rw [map_inv, hp, map_inv]
  have hΦ : Comodule.endOfPoint H (τ.twistedNorm r b).ofConv ((σ ^ r) • x) = (π : L) ^ a • x := by
    rw [← ha, ← Comodule.iterate_endOfPoint_smul, Comodule.coe_semilinearEndOfPoint]
    simp only [LinearMap.coe_comp, Function.comp_def, ScalarAut.semilinearMap_apply]
  have hx' : Comodule.endOfPoint H p⁻¹.ofConv ((π : L) ^ a • x) = x := by
    rw [map_smul, Comodule.endOfPoint_eq_zpow_smul_of_mem_cocharacterWeightSpace hp' hw,
      smul_smul, inv_zpow, ← Units.val_zpow_eq_zpow_val, Units.mul_inv, one_smul]
  rw [AlgEquiv.iterate_mapValue, AlgEquiv.baseChangePointsMulEquiv_mapValue_smul, AlgEquiv.coe_pow,
    hSg x hx, map_mul, ← WithConv.ofConv_endOfPoint_regular, hΦ, map_mul,
    ← WithConv.ofConv_endOfPoint_regular, hx']

attribute [local instance] Comodule.baseChange in
/-- **Decent `σ`-conjugates.** Let `r > 0` be such that `r ν_b` is a cocharacter `l`, let the
functions in `S` generate the coordinate ring of `G_L`, and suppose that `(b σ) ^ r` multiplies each
of them by a power of `π`. If `σ ^ r` fixes the values of `g ∈ G(L)` at the functions in `S`, then
`g b σ(g)⁻¹` is decent of period `r` with cocharacter `g l g⁻¹`. -/
theorem isDecentPoint_mul_mul_mapValue_inv_of_forall_iterate_eq (hσπ : (σ : L →ₐ[E] L) π = π)
    (hr : 0 < r) (h : DirectSum.IsInternal
      ((Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L) b).slopeSpace (π : L)))
    (hl : (character L 1).comp l = (scale L r).comp (newtonHom π.ne_zero hσπ h))
    {g : WithConv (H →ₐ[E] L)} {S : Set (L ⊗[E] H)} (hS : Algebra.adjoin L S = ⊤)
    (hSb : ∀ x ∈ S, ∃ a : ℤ,
      (Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L) b)^[r] x = (π : L) ^ a • x)
    (hSg : ∀ x ∈ S, σ^[r] ((AlgHom.baseChangePointsMulEquiv g).ofConv x) =
      (AlgHom.baseChangePointsMulEquiv g).ofConv x) :
    IsDecentPoint σ π (g * b * (AlgHom.mapValue (σ : L →ₐ[E] L) g)⁻¹) r
      (l.conjCocharacter (AlgHom.baseChangePointsMulEquiv g)) := by
  -- The action of `g` intertwines `b σ` and `g b σ(g)⁻¹ σ`.
  have hsemi : Function.Semiconj (Comodule.pointsAction H g)
      (Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L) b) (Comodule.semilinearEndOfPoint H
        (σ : L →ₐ[E] L) (g * b * (AlgHom.mapValue (σ : L →ₐ[E] L) g)⁻¹)) := fun x ↦ by
    simpa only [← Comodule.pointsAction_toLinearMap, LinearEquiv.coe_toLinearMap] using
      Comodule.endOfPoint_semilinearEndOfPoint _ g b x
  have h' := h.map_linearEquiv (Comodule.pointsAction H g)
  simp only [LinearEquiv.map_slopeSpace_of_semiconj _ hsemi] at h'
  refine (isDecentPoint_iff_character_one_comp_eq_and_twistedNorm_eq hσπ hr h').2 ⟨?_, ?_⟩
  · rw [newtonHom_mul_mul_mapValue_inv π.ne_zero hσπ h, BialgHom.conjCocharacter_def,
      ← BialgHom.comp_assoc, hl, BialgHom.comp_assoc]
  let τ := AlgHom.mapValue (H := H) (σ : L →ₐ[E] L)
  let p := (AlgHom.baseChangePointsMulEquiv (k := E)).symm (pointsHom L l π)
  have hp : AlgHom.baseChangePointsMulEquiv p = pointsHom L l π := MulEquiv.apply_symm_apply ..
  have hg : τ^[r] g = g * p⁻¹ * τ.twistedNorm r b :=
    iterate_mapValue_eq_of_forall_iterate_eq hσπ hr h hl hS hSb hSg
  -- The norm of `g b σ(g)⁻¹` is `g N σ ^ r(g)⁻¹`, for the norm `N` of `b`.
  have hN : τ.twistedNorm r (g * b * (τ g)⁻¹) = g * p * g⁻¹ := by
    rw [MonoidHom.twistedNorm_mul_mul_inv_apply, hg]
    group
  rw [hN, map_mul, map_mul, map_inv, hp, BialgHom.pointsHom_conjCocharacter, Algebra.ofId_self,
    AlgHom.mapValue_id, MonoidHom.id_apply]

end HopfAlgebra

end TauCeti
