/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ExtendedPureInnerTwist.KottwitzSet
public import TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Cohomology
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.GaloisCohomology

import TauCeti.Algebra.AlgebraicGroup.DecentPoint.Newton.Morphism
import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Inflation

/-!
# Pure inner twists as extended pure inner twists

Let `G` be an affine group over a nonarchimedean local field `E`, and let `σ` be the arithmetic
Frobenius of the maximal unramified extension `E^{ur}`. A pure inner twist `(G', ψ, z)` of `G` split
by `E^{ur}` gives the extended pure inner twist `(G', ψ, z(σ))`. The point `b = z(σ)` is basic:
since `z` is continuous, `z(σ ^ n) = b σ(b) ⋯ σ^(n-1)(b)` is `1` for some `n > 0`, so the Newton
morphism of `b` is trivial.

On isomorphism classes this is the map `H¹(Gal(E^{ur}/E), G(E^{ur})) → B(G)`. This map is injective
if the Galois action on `G(E^{ur})` is continuous, for instance if `G` is of finite type. So no
isomorphism classes of pure inner twists are identified.

## Main definitions

* `TauCeti.PureInnerTwist.toExtendedPureInnerTwist`: the functor `(G', ψ, z) ↦ (G', ψ, z(σ))`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.KottwitzSet.isBasic_mk_of_twistedNorm_eq_one`: points with
  trivial norm are basic.
* `TauCeti.PureInnerTwist.newtonHom_brevePoint_toExtendedPureInnerTwist`: the Newton morphism of
  `z(σ)` is trivial.
* `TauCeti.PureInnerTwist.kottwitzClass_toExtendedPureInnerTwist`: the class in `B(G)` is the image
  of the class in `H¹`.
* `TauCeti.PureInnerTwist.nonempty_iso_toExtendedPureInnerTwist_iff`: two pure inner twists are
  isomorphic exactly when the extended pure inner twists are.

## References

* T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018), §2.
* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §1.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

open TauCeti.CommHopfAlgCat GaloisPoints MaxUnramifiedCompletion

section Points

/- These identities are stated over arbitrary rings. Over `Breve E` itself, unification does not
identify the several paths to the ring structure. -/

private theorem extendScalars_eq_mul_mul_inv {k K L : Type u} [CommRing k] [CommRing K]
    [CommRing L] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    {H : _root_.CommHopfAlgCat.{u} k} {σ : K ≃ₐ[k] K} {τ : L ≃ₐ[k] L}
    (h : ∀ x, τ (algebraMap K L x) = algebraMap K L (σ x)) {a b g : GaloisPoints k H K}
    (hb : b = g * a * (σ • g)⁻¹) :
    extendScalars k K L H b = extendScalars k K L H g * extendScalars k K L H a *
      (τ • extendScalars k K L H g)⁻¹ := by
  rw [hb, map_mul, map_mul, map_inv, smul_extendScalars L h]

private theorem twistedNorm_eq_extendScalars_apply_pow {k K L : Type u} [Field k] [Field K]
    [CommRing L] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    {H : _root_.CommHopfAlgCat.{u} k} {σ : K ≃ₐ[k] K} {τ : L ≃ₐ[k] L}
    (h : ∀ x, τ (algebraMap K L x) = algebraMap K L (σ x))
    (z : NonabelianH1.Cocycle (K ≃ₐ[k] K) (GaloisPoints k H K)) (n : ℕ) :
    (AlgHom.mapValue (τ : L →ₐ[k] L)).twistedNorm n
        ((equiv k H L).symm (extendScalars k K L H (z σ))) =
      (equiv k H L).symm (extendScalars k K L H (z (σ ^ n))) :=
  (z.apply_pow_eq_twistedNorm
    (i := (equiv k H L).symm.toMonoidHom.comp (extendScalars k K L H)) (fun g ↦ by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← smul_extendScalars L h]
      exact equiv_symm_smul τ _) n).symm

end Points

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- **Points with trivial norm are basic.** If `b σ(b) ⋯ σ^(r-1)(b) = 1` for some `r ≠ 0`, then the
class of `b` in `B(G)` is basic. -/
theorem MaxUnramifiedCompletion.KottwitzSet.isBasic_mk_of_twistedNorm_eq_one {H : Type*}
    [CommRing H] [HopfAlgebra E H] {b : WithConv (H →ₐ[E] Breve E)} {r : ℕ} (hr : r ≠ 0)
    (hb : (AlgHom.mapValue
      (MaxUnramifiedCompletion.frobenius E : Breve E →ₐ[E] Breve E)).twistedNorm r b = 1) :
    KottwitzSet.IsBasic (.mk _ b : KottwitzSet E H) := by
  rw [KottwitzSet.isBasic_mk_iff, newtonHom_eq_newtonHom_one_of_twistedNorm_eq_one hr hb,
    ← KottwitzSet.isBasic_mk_iff]
  exact KottwitzSet.isBasic_mk_one E H

namespace PureInnerTwist

variable {H : _root_.CommHopfAlgCat.{u} E}

/-- The value of a cocycle at the Frobenius has trivial norm. -/
private theorem exists_twistedNorm_eq_one
    (z : NonabelianH1.Cocycle Gal(Unramified E/E) (GaloisPoints E H (Unramified E))) :
    ∃ r ≠ 0, (AlgHom.mapValue
      (MaxUnramifiedCompletion.frobenius E : Breve E →ₐ[E] Breve E)).twistedNorm r
        ((equiv E H (Breve E)).symm
          (extendScalars E (Unramified E) (Breve E) H (z (unramifiedFrobenius E)))) = 1 := by
  obtain ⟨n, hn, hz⟩ := NonabelianH1.Cocycle.exists_forall_apply_pow_eq_one (fun _ : Unit ↦ z)
    (unramifiedFrobenius E)
  refine ⟨n, hn, ?_⟩
  rw [twistedNorm_eq_extendScalars_apply_pow (fun x ↦ frobenius_coe x), hz (), map_one, map_one]

variable (H) in
/-- **Pure inner twists as extended pure inner twists.** The functor from pure inner twists of `G`
split by `E^{ur}` to extended pure inner twists sends `(G', ψ, z)` to `(G', ψ, z(σ))`, for the
arithmetic Frobenius `σ`, and an isomorphism `(f, g)` to `(f, g)`. -/
-- Exposed because the types of the other components depend on the component `form`.
@[expose] noncomputable def toExtendedPureInnerTwist :
    PureInnerTwist H (Unramified E) ⥤ ExtendedPureInnerTwist H where
  obj P :=
    { form := P.form
      iso := P.iso
      point := P.cocycle (unramifiedFrobenius E)
      isBasic := by
        obtain ⟨r, hr, h⟩ := exists_twistedNorm_eq_one P.cocycle
        exact KottwitzSet.isBasic_mk_of_twistedNorm_eq_one hr h
      scalarConj_iso := P.scalarConj_iso _ }
  map {P Q} a :=
    { iso := Hom.iso a
      point := extendScalars E (Unramified E) (Breve E) H (Hom.point a)
      baseChangeMap_comp := by
        rw [ExtendedPureInnerTwist.breveIso_def, ExtendedPureInnerTwist.breveIso_def]
        have h := congrArg (CommHopfAlgCat.extendScalars (Breve E)) (Hom.baseChangeMap_comp a)
        rwa [extendScalars_comp, extendScalars_comp, extendScalars_baseChangeMap,
          extendScalars_conjIso_hom, ← extendScalarsIso_hom, ← extendScalarsIso_hom] at h
      brevePoint_eq := by
        rw [ExtendedPureInnerTwist.brevePoint_def, ExtendedPureInnerTwist.brevePoint_def]
        exact extendScalars_eq_mul_mul_inv (fun x ↦ frobenius_coe x) (Hom.cocycle_eq a _) }
  map_id P := ExtendedPureInnerTwist.hom_ext (map_one _)
  map_comp a b := ExtendedPureInnerTwist.hom_ext (map_mul _ _ _)

variable (P Q : PureInnerTwist H (Unramified E))

/-- The group underlying the extended pure inner twist of `(G', ψ, z)` is `G'`. -/
@[simp]
theorem toExtendedPureInnerTwist_obj_form :
    ((toExtendedPureInnerTwist H).obj P).form = P.form :=
  (rfl)

/-- The point of `G(Breve E)` of the extended pure inner twist of `(G', ψ, z)` is the image of
`z(σ)`. -/
@[simp]
theorem brevePoint_toExtendedPureInnerTwist :
    ((toExtendedPureInnerTwist H).obj P).brevePoint =
      extendScalars E (Unramified E) (Breve E) H (P.cocycle (unramifiedFrobenius E)) := by
  rw [ExtendedPureInnerTwist.brevePoint_def]
  rfl

variable {P Q} in
/-- The point of the image of an isomorphism `(f, g)` of pure inner twists is the image of `g` in
`G(Breve E)`. -/
@[simp]
theorem point_toExtendedPureInnerTwist_map (a : P ⟶ Q) :
    ExtendedPureInnerTwist.Hom.point ((toExtendedPureInnerTwist H).map a) =
      extendScalars E (Unramified E) (Breve E) H (Hom.point a) :=
  (rfl)

variable {P Q} in
/-- The isomorphism over `E` of the image of an isomorphism `(f, g)` of pure inner twists is `f`. -/
@[simp]
theorem iso_toExtendedPureInnerTwist_map (a : P ⟶ Q) :
    ExtendedPureInnerTwist.Hom.iso ((toExtendedPureInnerTwist H).map a) = Hom.iso a :=
  (rfl)

/-- **The Newton morphism of a pure inner twist is trivial**: for a pure inner twist `(G', ψ, z)`,
the point `z(σ)` has the same Newton morphism as the unit point. -/
theorem newtonHom_brevePoint_toExtendedPureInnerTwist :
    newtonHom ((equiv E H (Breve E)).symm ((toExtendedPureInnerTwist H).obj P).brevePoint) =
      newtonHom (1 : WithConv (H →ₐ[E] Breve E)) := by
  rw [brevePoint_toExtendedPureInnerTwist]
  obtain ⟨r, hr, h⟩ := exists_twistedNorm_eq_one P.cocycle
  exact newtonHom_eq_newtonHom_one_of_twistedNorm_eq_one hr h

/-- **The class in `B(G)` of a pure inner twist** is the image of its cohomology class under
`H¹(Gal(E^{ur}/E), G(E^{ur})) → B(G)`. -/
@[simp]
theorem kottwitzClass_toExtendedPureInnerTwist :
    ((toExtendedPureInnerTwist H).obj P).kottwitzClass =
      nonabelianH1ToKottwitzSet E H P.cohomologyClass := by
  rw [cohomologyClass_def, nonabelianH1ToKottwitzSet_mk, ExtendedPureInnerTwist.kottwitzClass_def,
    brevePoint_toExtendedPureInnerTwist, equiv_symm_extendScalars]

variable {P Q} in
/-- **Two pure inner twists are isomorphic exactly when they are isomorphic as extended pure inner
twists**, if the Galois action on `G(E^{ur})` is continuous, for instance if `G` is of finite
type. -/
theorem nonempty_iso_toExtendedPureInnerTwist_iff
    [ContinuousSMul Gal(Unramified E/E) (GaloisPoints E H (Unramified E))] :
    Nonempty ((toExtendedPureInnerTwist H).obj P ≅ (toExtendedPureInnerTwist H).obj Q) ↔
      Nonempty (P ≅ Q) := by
  rw [ExtendedPureInnerTwist.nonempty_iso_iff, kottwitzClass_toExtendedPureInnerTwist,
    kottwitzClass_toExtendedPureInnerTwist, (nonabelianH1ToKottwitzSet_injective E H).eq_iff,
    nonempty_iso_iff]

end PureInnerTwist

end TauCeti
