/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Hom.Action
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.SlopeSpace.Existence
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Basic
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.ScalarMap
public import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.RingTheory.Isocrystal.SlopeSpace.LocalField

/-!
# The Newton morphism over the completed maximal unramified extension

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, and `σ` the arithmetic Frobenius of `Breve E`. For every affine group `G` over `E`, not
necessarily of finite type, this file defines the Newton morphism `ν_b : D → G_{Breve E}` of a point
`b ∈ G(Breve E)`, and shows that it induces the slope decomposition of the isocrystal attached to
`b` and any representation of `G`. This holds in both characteristics.

The general construction of `TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Basic` needs the
slope decomposition of the regular representation, which is infinite-dimensional. It is given by
`TauCeti.MaxUnramifiedCompletion.isInternal_slopeSpace_semilinearEndOfPoint`.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.newtonHom b`: the Newton morphism of `b ∈ G(Breve E)`. It
  does not depend on the uniformizer used to construct it
  (`TauCeti.MaxUnramifiedCompletion.newtonHom_eq_of_irreducible`).

## Main results

* `TauCeti.MaxUnramifiedCompletion.weightSpace_newtonHom`: for every representation `V`, the weight
  spaces of `Breve E ⊗[E] V` for `ν_b` are its slope spaces. For the slope `0`,
  `WithConv.weightSpace_newtonHom_one` allows any parameter `π`.
* `newtonHom_eq_unitBialgHom_comp_counitBialgHom_iff_slopeSpace_eq_top` in the namespace
  `TauCeti.MaxUnramifiedCompletion`: `ν_b` is trivial exactly when the slope space of slope `0` of
  the regular representation is everything.
* `TauCeti.MaxUnramifiedCompletion.eq_newtonHom`: `ν_b` is the only homomorphism for which
  the functions of slope `q` on `G_{Breve E}` have weight `q`, for every `q`.
* `TauCeti.MaxUnramifiedCompletion.newtonHom_apply_of_mem`: `ν_b` sends a function `x` of slope `q`
  to `ε(x) [q]`.
* `TauCeti.MaxUnramifiedCompletion.newtonHom_mapDomain_apply`,
  `TauCeti.MaxUnramifiedCompletion.newtonHom_comp_map`: `ν_b` is functorial in `G`.
* `TauCeti.MaxUnramifiedCompletion.newtonHom_one_tmul_of_isGroupLikeElem`: if `χ(b)` has the
  valuation of `π ^ m`, for a character `χ` of `G`, then `χ ∘ ν_b` is the character of slope `m`.
  `WithConv.newtonHom_one_tmul_groupLike`: this slope is the normalized valuation of `χ(b)`.
* `TauCeti.MaxUnramifiedCompletion.exists_monoidAlgebraBaseChange_eq_newtonHom_iff`: `ν_b` is
  defined over `E` exactly when `ν_{σ(b)} = ν_b`.
* `TauCeti.MaxUnramifiedCompletion.mapScalars_frobenius_newtonHom`: `σ(ν_b) = ν_{σ(b)}`.
* `TauCeti.MaxUnramifiedCompletion.newtonHom_mul_mul_mapValue_inv`: `ν_{g b σ(g)⁻¹} = g ν_b g⁻¹`.
  `TauCeti.MaxUnramifiedCompletion.newtonHom_mul_mul_mapValue_inv_eq_smul` states it with the action
  of `G(Breve E)` by conjugation.
* `WithConv.newtonHom_pow`: `ν_{b ^ n} = n ν_b` if `G` is commutative.
* `newtonHom_mapValue_frobenius_eq_comp_pointConjugationBialgEquiv_inv` in the namespace
  `TauCeti.MaxUnramifiedCompletion`: `ν_{σ(b)} = b⁻¹ ν_b b`.
  `TauCeti.MaxUnramifiedCompletion.newtonHom_mapValue_frobenius_eq_smul` states it with the action
  of `G(Breve E)` by conjugation.
* `newtonHom_comp_pointConjugationBialgEquiv_of_mul_mul_mapValue_inv_eq` in the namespace
  `TauCeti.MaxUnramifiedCompletion`: an element `g` with `g b σ(g)⁻¹ = b` centralizes `ν_b`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.
-/

public section

open Multiplicative ValuativeRel WithConv
open scoped TensorProduct

namespace TauCeti

namespace MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {H : Type*}

section Hopf

variable [Semiring H] [HopfAlgebra E H]

/-- **The Newton morphism** `ν_b : D → G_{Breve E}` of a point `b ∈ G(Breve E)`, as a morphism from
the coordinate ring of `G_{Breve E}` to that of the slope protorus `D`. It is constructed with a
chosen uniformizer of `E`, on which it does not depend (`newtonHom_eq_of_irreducible`), and it is
characterized by `weightSpace_newtonHom` and `eq_newtonHom`. -/
noncomputable def newtonHom (b : WithConv (H →ₐ[E] Breve E)) :
    Breve E ⊗[E] H →ₐc[Breve E] SlopeProtorus.CoordinateRing (Breve E) :=
  haveI hπ := (IsDiscreteValuationRing.exists_irreducible 𝒪[E]).choose_spec
  SlopeProtorus.newtonHom hπ.algebraMap_breve_ne_zero (AlgHomClass.commutes _ _)
    (isInternal_slopeSpace_semilinearEndOfPoint hπ H b)

variable (b : WithConv (H →ₐ[E] Breve E)) {π : 𝒪[E]}

/-- **The Newton morphism does not depend on the uniformizer**: every uniformizer `π` of `E` gives
the same `ν_b`. -/
theorem newtonHom_eq_of_irreducible (hπ : Irreducible π) :
    newtonHom b = SlopeProtorus.newtonHom hπ.algebraMap_breve_ne_zero (AlgHomClass.commutes _ _)
      (isInternal_slopeSpace_semilinearEndOfPoint hπ H b) :=
  SlopeProtorus.eq_newtonHom _ _ _ fun q ↦
    (slopeSpace_eq_of_irreducible hπ
      (IsDiscreteValuationRing.exists_irreducible 𝒪[E]).choose_spec q).le.trans
      (SlopeProtorus.slopeSpace_le_weightSpace_newtonHom H _ _ _ q)

/-- The Newton morphism sends a function `x` of slope `q` to `ε(x) [q]`, where `ε` is the counit. -/
theorem newtonHom_apply_of_mem (hπ : Irreducible π) {q : ℚ} {x : Breve E ⊗[E] H}
    (hx : x ∈ (Comodule.semilinearEndOfPoint H (frobenius E : Breve E →ₐ[E] Breve E) b).slopeSpace
      (algebraMap E (Breve E) π) q) :
    newtonHom b x = MonoidAlgebra.single (ofAdd q) (Coalgebra.counit (R := Breve E) x) := by
  rw [newtonHom_eq_of_irreducible b hπ]
  exact SlopeProtorus.newtonHom_apply_of_mem _ _ _ hx

attribute [local instance] Comodule.baseChange

/-- **The Newton morphism induces the slope decomposition of every representation**: for every
representation `V` of `G` and every `q ∈ ℚ`, the `q`-weight space of `Breve E ⊗[E] V` for `ν_b` is
the slope space of slope `q` of `b ∘ (σ ⊗ id)`. -/
theorem weightSpace_newtonHom (hπ : Irreducible π) (V : Type*) [AddCommMonoid V] [Module E V]
    [Comodule E H V] (q : ℚ) :
    DiagonalizableGroup.weightSpace (Breve E ⊗[E] V) (newtonHom b).toCoalgHom (ofAdd q) =
      (Comodule.semilinearEndOfPoint V (frobenius E : Breve E →ₐ[E] Breve E) b).slopeSpace
        (algebraMap E (Breve E) π) q := by
  rw [newtonHom_eq_of_irreducible b hπ]
  exact SlopeProtorus.weightSpace_newtonHom V _ _ _ q

/-- The `1`-weight space of `Breve E ⊗[E] V` for `ν_b` is the slope space of slope `0`. The latter
does not depend on the parameter `π` (`LinearMap.slopeSpace_zero`), so `π` need not be a
uniformizer. -/
theorem _root_.WithConv.weightSpace_newtonHom_one (V : Type*) [AddCommMonoid V] [Module E V]
    [Comodule E H V] (π : Breve E) :
    DiagonalizableGroup.weightSpace (Breve E ⊗[E] V) (newtonHom b).toCoalgHom 1 =
      (Comodule.semilinearEndOfPoint V (frobenius E : Breve E →ₐ[E] Breve E) b).slopeSpace π 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  rw [← ofAdd_zero, weightSpace_newtonHom b hϖ, LinearMap.slopeSpace_zero,
    LinearMap.slopeSpace_zero]

variable {b} in
/-- **`ν_b` is trivial exactly when the slope space of slope `0` of the regular representation is
everything.** This slope space does not depend on the parameter `π`, which is arbitrary. -/
theorem newtonHom_eq_unitBialgHom_comp_counitBialgHom_iff_slopeSpace_eq_top (π : Breve E) :
    newtonHom b =
        (Bialgebra.unitBialgHom (Breve E) (SlopeProtorus.CoordinateRing (Breve E))).comp
          (Bialgebra.counitBialgHom (Breve E) (Breve E ⊗[E] H)) ↔
      (Comodule.semilinearEndOfPoint H (frobenius E : Breve E →ₐ[E] Breve E) b).slopeSpace π 0 =
        ⊤ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  rw [newtonHom_eq_of_irreducible b hϖ, LinearMap.slopeSpace_zero _ π,
    ← LinearMap.slopeSpace_zero _ (algebraMap E (Breve E) ϖ)]
  exact SlopeProtorus.newtonHom_eq_unitBialgHom_comp_counitBialgHom_iff_slopeSpace_eq_top _ _ _

/-- **Uniqueness of the Newton morphism**: `ν_b` is the only homomorphism `ν : D → G_{Breve E}` such
that the functions of slope `q` on `G_{Breve E}` have weight `q` for `ν`. -/
theorem eq_newtonHom (hπ : Irreducible π)
    {ν : Breve E ⊗[E] H →ₐc[Breve E] SlopeProtorus.CoordinateRing (Breve E)}
    (hν : ∀ q, (Comodule.semilinearEndOfPoint H (frobenius E : Breve E →ₐ[E] Breve E) b).slopeSpace
      (algebraMap E (Breve E) π) q ≤
        DiagonalizableGroup.weightSpace (Breve E ⊗[E] H) ν.toCoalgHom (ofAdd q)) :
    ν = newtonHom b := by
  rw [newtonHom_eq_of_irreducible b hπ]
  exact SlopeProtorus.eq_newtonHom _ _ _ hν

/-- **Functoriality of the Newton morphism**, on elements: for a morphism `f` of coordinate rings,
that is, a homomorphism of affine groups in the opposite direction, the Newton morphism of the image
`b ∘ f` of `b` is the composite of the Newton morphism of `b` with the scalar extension of `f`. -/
theorem newtonHom_mapDomain_apply {H' : Type*} [Semiring H'] [HopfAlgebra E H'] (f : H' →ₐc[E] H)
    (x : Breve E ⊗[E] H') :
    newtonHom (BialgHom.mapDomain (A := Breve E) f b) x =
      newtonHom b (f.toLinearMap.baseChange (Breve E) x) :=
  SlopeProtorus.newtonHom_mapDomain_apply _ _ _ f _ x

/-- **Functoriality of the Newton morphism**, as an equality of morphisms of bialgebras. -/
theorem newtonHom_comp_map {H' : Type*} [Semiring H'] [HopfAlgebra E H'] (f : H' →ₐc[E] H) :
    (newtonHom b).comp (Bialgebra.TensorProduct.map (BialgHom.id (Breve E) (Breve E)) f) =
      newtonHom (BialgHom.mapDomain (A := Breve E) f b) :=
  SlopeProtorus.newtonHom_comp_map _ _ _ f _

/-- **Frobenius equivariance of the Newton morphism**: `ν_{σ(b)} = σ(ν_b)`, that is, `ν_{σ(b)}` is
obtained from `ν_b` by applying `σ` to the coefficients. -/
theorem newtonHom_mapValue_frobenius_rTensor (x : Breve E ⊗[E] H) :
    newtonHom (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) b)
        ((frobenius E : Breve E →ₐ[E] Breve E).toLinearMap.rTensor H x) =
      MonoidAlgebra.mapRingHom _ (frobenius E : Breve E →+* Breve E) (newtonHom b x) :=
  SlopeProtorus.newtonHom_mapValue_rTensor _ _ _ _ rfl (AlgHomClass.commutes _ _) _ _ _ x

/-- The Newton morphism of `σ(b)` is the Frobenius conjugate of the Newton morphism of `b`. -/
theorem mapScalars_frobenius_newtonHom :
    BialgHom.mapScalars (frobenius E : Breve E →ₐ[E] Breve E) (newtonHom b) =
      newtonHom (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) b) := by
  refine BialgHom.mapScalars_eq_iff.2 fun h ↦ ?_
  have hb := newtonHom_mapValue_frobenius_rTensor b (1 ⊗ₜ h)
  rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at hb
  ext x
  simpa using congrArg (·.coeff x) hb

/-- **Descent of the Newton morphism**: `ν_b` is the base change of a homomorphism `ν : D → G` over
`E` exactly when `ν_{σ(b)} = ν_b`. Such a `ν` is unique by
`BialgHom.monoidAlgebraBaseChange_injective`. -/
theorem exists_monoidAlgebraBaseChange_eq_newtonHom_iff :
    (∃ ν : H →ₐc[E] SlopeProtorus.CoordinateRing E,
      ν.monoidAlgebraBaseChange (Breve E) = newtonHom b) ↔
      newtonHom (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) b) = newtonHom b :=
  SlopeProtorus.exists_monoidAlgebraBaseChange_eq_newtonHom_iff _ _ _
    (fun _ ha ↦ (frobenius_eq_self_iff (E := E)).1 ha) _

variable (H) in
/-- The Newton morphism of the unit point is the trivial homomorphism. -/
@[simp]
theorem newtonHom_one : newtonHom (1 : WithConv (H →ₐ[E] Breve E)) =
    (Bialgebra.unitBialgHom (Breve E) (SlopeProtorus.CoordinateRing (Breve E))).comp
      (Bialgebra.counitBialgHom (Breve E) (Breve E ⊗[E] H)) :=
  SlopeProtorus.newtonHom_one _ _ _

/-- **The Newton morphism on characters**: if the value at `b` of a character `x` of `G` has the
valuation of `π ^ m`, then the composite of `x` with `ν_b` is the character of `D` of slope `m`. -/
theorem newtonHom_one_tmul_of_isGroupLikeElem (hπ : Irreducible π) {x : H}
    (hx : IsGroupLikeElem E x) {m : ℤ}
    (hm : valuation (Breve E) (b.ofConv x) = valuation (Breve E) (algebraMap E (Breve E) π) ^ m) :
    newtonHom b (1 ⊗ₜ x) = MonoidAlgebra.single (ofAdd (m : ℚ)) 1 := by
  rw [newtonHom_eq_of_irreducible b hπ]
  -- By Lang's theorem, `σ(u) = π ^ m x(b)⁻¹ u` for some `u ≠ 0`.
  have hx₀ : b.ofConv x ≠ 0 := (hx.isUnit.map b.ofConv).ne_zero
  obtain ⟨u, hu, hσu⟩ := exists_frobenius_eq_mul (c := algebraMap E (Breve E) π ^ m / b.ofConv x)
    (by rw [map_div₀, map_zpow₀, ← hm, div_self ((map_ne_zero _).2 hx₀)])
  refine SlopeProtorus.newtonHom_one_tmul_of_isGroupLikeElem _ _ _ hx hu ?_
  rw [AlgEquiv.toAlgHom_apply, hσu]
  field_simp

/-- **The Newton morphism on characters**, with the slope: the composite of a character `χ` of `G`
with `ν_b` is the character of `D` whose slope is the normalized valuation of `χ(b)`. -/
@[simp]
theorem _root_.WithConv.newtonHom_one_tmul_groupLike (b : WithConv (H →ₐ[E] Breve E))
    (χ : GroupLike E H) :
    newtonHom b (1 ⊗ₜ χ.val) = MonoidAlgebra.single (ofAdd (((valuation
      (Breve E)).normalizedValuation (χ.characterValue (Breve E) b)).toAdd : ℚ)) 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  refine newtonHom_one_tmul_of_isGroupLikeElem b hπ χ.isGroupLikeElem_val ?_
  rw [← hπ.isUniformizer_algebraMap_breve.intAddVal_eq_coe_iff,
    Valuation.toAdd_normalizedValuation_apply, GroupLike.val_characterValue]
  exact Valuation.intAddVal_of_map_ne_zero _ ((map_ne_zero _).2 (χ.ofConv_apply_ne_zero b))

end Hopf

section Conjugation

variable [CommSemiring H] [HopfAlgebra E H] (b : WithConv (H →ₐ[E] Breve E))

/-- **The Newton morphism of a `σ`-conjugate**: `ν_{g b σ(g)⁻¹} = g ν_b g⁻¹`. So the conjugacy class
of `ν_b` depends only on the class of `b` in Kottwitz's set `B(G)`. -/
theorem newtonHom_mul_mul_mapValue_inv (g : WithConv (H →ₐ[E] Breve E)) :
    newtonHom (g * b * (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) g)⁻¹) =
      (newtonHom b).comp (HopfAlgebra.pointConjugationBialgEquiv
        (AlgHom.baseChangePointsMulEquiv (K := Breve E) g)).toBialgHom :=
  SlopeProtorus.newtonHom_mul_mul_mapValue_inv _ _ _ g _

/-- The Newton morphism of the `σ`-conjugate `g b σ(g)⁻¹` is the conjugate by `g` of the Newton
morphism of `b`. -/
theorem newtonHom_mul_mul_mapValue_inv_eq_smul (g : WithConv (H →ₐ[E] Breve E)) :
    newtonHom (g * b * (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) g)⁻¹) =
      GaloisPoints.equiv E H (Breve E) g • newtonHom b := by
  rw [newtonHom_mul_mul_mapValue_inv, GaloisPoints.smul_bialgHom_def,
    GaloisPoints.baseChangeEquiv_apply, MulEquiv.symm_apply_apply]

/-- **The `σ`-centralizer of `b` centralizes the Newton morphism**: if `g b σ(g)⁻¹ = b`, then
`g ν_b g⁻¹ = ν_b`. -/
theorem newtonHom_comp_pointConjugationBialgEquiv_of_mul_mul_mapValue_inv_eq
    {g : WithConv (H →ₐ[E] Breve E)}
    (hg : g * b * (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) g)⁻¹ = b) :
    (newtonHom b).comp (HopfAlgebra.pointConjugationBialgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := Breve E) g)).toBialgHom = newtonHom b := by
  rw [← newtonHom_mul_mul_mapValue_inv, hg]

/-- **The Newton morphism of the Frobenius twist**: `ν_{σ(b)} = b⁻¹ ν_b b`, since `σ(b)` is the
`σ`-conjugate of `b` by `b⁻¹`. -/
theorem newtonHom_mapValue_frobenius_eq_comp_pointConjugationBialgEquiv_inv :
    newtonHom (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) b) =
      (newtonHom b).comp (HopfAlgebra.pointConjugationBialgEquiv
        (AlgHom.baseChangePointsMulEquiv (K := Breve E) b⁻¹)).toBialgHom :=
  SlopeProtorus.newtonHom_mapValue_eq_comp_pointConjugationBialgEquiv_inv _ _ _ _

/-- The Newton morphism of the Frobenius twist `σ(b)` is the conjugate by `b⁻¹` of the Newton
morphism of `b`. -/
theorem newtonHom_mapValue_frobenius_eq_smul :
    newtonHom (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) b) =
      GaloisPoints.equiv E H (Breve E) b⁻¹ • newtonHom b := by
  rw [newtonHom_mapValue_frobenius_eq_comp_pointConjugationBialgEquiv_inv,
    GaloisPoints.smul_bialgHom_def, GaloisPoints.baseChangeEquiv_apply, MulEquiv.symm_apply_apply]

end Conjugation

/-- **The Newton morphism of a power**, for a commutative group: `ν_{b ^ n} = n ν_b`. -/
@[simp]
theorem _root_.WithConv.newtonHom_pow [CommSemiring H] [HopfAlgebra E H] [Coalgebra.IsCocomm E H]
    (b : WithConv (H →ₐ[E] Breve E)) (n : ℕ) :
    newtonHom (b ^ n) = (SlopeProtorus.scale (Breve E) n).comp (newtonHom b) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  rw [newtonHom_eq_of_irreducible _ hπ, newtonHom_eq_of_irreducible _ hπ]
  exact SlopeProtorus.newtonHom_pow _ _ _ n _

end MaxUnramifiedCompletion

end TauCeti
