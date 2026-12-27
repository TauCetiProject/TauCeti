/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FundamentalGroup
public import TauCeti.AlgebraicGeometry.Frobenius.GroupScheme
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
public import TauCeti.FieldTheory.Finite.Galois.ZHat
public import TauCeti.RepresentationTheory.OfMulAction.Trace
import TauCeti.AlgebraicGeometry.Frobenius.FieldPoints

/-!
# The étale fundamental group of a finite field

For a finite field `k` and a separably closed algebraic extension `Ω` of `k`, for instance an
algebraic closure, the étale fundamental group of `Spec k` at the geometric point
`Spec Ω ⟶ Spec k` is the profinite integers: it is `Gal(Ω/k)` as a topological group
(`CategoryTheory.PreGaloisCategory.toAutContinuousMulEquiv`), and `Gal(Ω/k) ≃ₜ* ℤ̂` with the
arithmetic Frobenius going to the canonical generator (`TauCeti.FiniteField.galoisGroupEquivZHat`).

The **geometric Frobenius** `TauCeti.FiniteEtaleScheme.geometricFrobenius k Ω` is the inverse of the
arithmetic Frobenius `x ↦ x ^ #k`. It does not depend on `Ω` or on an étale path: the inverse of the
geometric Frobenius acts on every geometric fibre of a finite étale `k`-scheme `Y` through the
`#k`-power Frobenius endomorphism of `Y` over `k`, which is natural in `Y`, so conjugation by any
étale path fixes it (`TauCeti.FiniteEtaleScheme.conjAut_geometricFrobenius`). For a finite
extension `k'/k`, the geometric Frobenius of `k'` maps to the `[k' : k]`-th power of that of `k`
(`TauCeti.FiniteEtaleScheme.mapAutFiber_geometricFrobenius`).

## Main definitions

* `TauCeti.FiniteEtaleScheme.geometricFrobenius k Ω`: the geometric Frobenius in `π₁(Spec k)`.
* `TauCeti.FiniteEtaleScheme.etaleFundamentalGroupFiniteFieldEquivZHat`: the étale fundamental
  group of `Spec k` at `Spec Ω` is `ℤ̂`, with the automorphism given by the arithmetic Frobenius
  going to `zHat.gen`
  (`etaleFundamentalGroupFiniteFieldEquivZHat_toAut_frobenius`), so the geometric Frobenius goes to
  `zHat.gen⁻¹` (`etaleFundamentalGroupFiniteFieldEquivZHat_geometricFrobenius`). It agrees
  with `FiniteField.galoisGroupEquivZHat` through `toAut`
  (`etaleFundamentalGroupFiniteFieldEquivZHat_toAut`), and its inverse is
  the lift of Frobenius (`etaleFundamentalGroupFiniteFieldEquivZHat_symm_apply`).

* `TauCeti.FiniteEtaleScheme.trace_inv_frobenius_pow_eq_card_fixedPoints`: the trace of geometric
  Frobenius to the power `r` on the permutation module of the geometric points of a finite étale
  `k`-scheme equals the fixed-point count. For positive `r`, these are the points defined over
  the degree-`r` extension of `k`. This is the degree-zero finite étale case of the
  Grothendieck–Lefschetz trace formula.

## Main results

* `TauCeti.FiniteEtaleScheme.geometricFrobenius_inv_hom_app_eq_map_qPowerFrobeniusOver`: on
  every geometric fibre of a finite étale `k`-scheme, the inverse of the geometric Frobenius is
  induced by the `#k`-power Frobenius of the scheme.
* `TauCeti.FiniteEtaleScheme.conjAut_geometricFrobenius`: étale paths between geometric points of
  `Spec k` carry geometric Frobenius to geometric Frobenius.
* `TauCeti.FiniteEtaleScheme.mapAutFiber_geometricFrobenius`: restriction along a finite extension
  `k'/k` sends geometric Frobenius to its `[k' : k]`-th power.

## References

* The Stacks Project, Section 58.6 (tag 0BND) for fundamental groups, and Definition 64.3.10
  (tag 03SW) for the geometric Frobenius.
* P. Deligne, *Cohomologie étale (SGA 4½)*, Rapport, §1.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry PreGaloisCategory

universe u

namespace TauCeti.FiniteEtaleScheme

section GeometricFrobenius

variable (k Ω : Type u) [Field k] [Finite k] [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
  [IsSepClosed Ω]

/-- **The geometric Frobenius of a finite field.** For a finite field `k` and a separably closed
algebraic extension `Ω`, the element of `π₁(Spec k, Spec Ω ⟶ Spec k)` given by the inverse of the
arithmetic Frobenius `x ↦ x ^ #k` of `Ω` over `k`, through
`CategoryTheory.PreGaloisCategory.toAut`. -/
def geometricFrobenius : EtaleFundamentalGroup (Spec.algebraMap k Ω) :=
  letI := Fintype.ofFinite k
  toAut _ Gal(Ω/k) (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω)⁻¹

/-- The geometric Frobenius is the image of the inverse of the arithmetic Frobenius, for any
`Fintype` structure on `k`. -/
theorem geometricFrobenius_eq_toAut [Fintype k] :
    geometricFrobenius k Ω =
      toAut _ Gal(Ω/k) (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω)⁻¹ := by
  rw [geometricFrobenius, Subsingleton.elim (Fintype.ofFinite k) ‹Fintype k›]

/-- The inverse of the geometric Frobenius, the arithmetic Frobenius, acts on the lifts of the
geometric point `Spec Ω ⟶ Spec k` to a finite étale `k`-scheme by precomposition with the spectrum
of the `#k`-power map of `Ω`. -/
theorem fiberCompInclIso_hom_app_geometricFrobenius_inv_left [Fintype k]
    (Y : FiniteEtaleScheme (Spec (.of k))) (y : (fiber (Spec.algebraMap k Ω)).obj Y) :
    ((fiberCompInclIso _).hom.app Y ((geometricFrobenius k Ω)⁻¹.asIso.hom.app Y y)).left =
      Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω : Ω →+* Ω)) ≫
        ((fiberCompInclIso _).hom.app Y y).left := by
  rw [geometricFrobenius_eq_toAut, map_inv, inv_inv, toAut_hom_app_apply]
  exact fiberCompInclIso_hom_app_smul_left k Ω Y _ y

/-- **The inverse geometric Frobenius is the `#k`-power Frobenius.** On the geometric fibre of a
finite étale `k`-scheme `Y`, the inverse of the geometric Frobenius is induced by the `#k`-power
Frobenius endomorphism of `Y` over `k`, where `#k = p ^ n`. -/
theorem geometricFrobenius_inv_hom_app_eq_map_qPowerFrobeniusOver {p : ℕ} [Fact p.Prime]
    [CharP k p] (n : ℕ) (hcard : Nat.card k = p ^ n)
    (Y : FiniteEtaleScheme (Spec (.of k))) :
    (geometricFrobenius k Ω)⁻¹.asIso.hom.app Y =
      (fiber (Spec.algebraMap k Ω)).map ⟨Scheme.qPowerFrobeniusOver k n hcard Y.obj⟩ := by
  let _ := Fintype.ofFinite k
  ext y
  refine (ConcreteCategory.bijective_of_isIso ((fiberCompInclIso _).hom.app Y)).1
    (Over.OverMorphism.ext ?_)
  rw [fiberCompInclIso_hom_app_geometricFrobenius_inv_left, fiberCompInclIso_hom_app_map]
  have key (t : Over.mk (Spec.algebraMap k Ω) ⟶ Y.obj) :
      Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω : Ω →+* Ω)) ≫
          t.left =
        t.left ≫ (Scheme.qPowerFrobeniusOver k n hcard Y.obj).left := by
    rw [← Over.comp_left, Scheme.comp_qPowerFrobeniusOver, Over.comp_left]
    refine congrArg (· ≫ _) ?_
    simpa only [pow_one] using (Scheme.qPowerFrobeniusOver_pow_left_eq_SpecMap k n hcard Ω 1).symm
  exact key _

variable {k Ω} in
/-- **The geometric Frobenius does not depend on the geometric point.** Conjugation by any étale
path between two geometric points of `Spec k` given by separably closed algebraic extensions sends
the geometric Frobenius to the geometric Frobenius. -/
@[simp]
theorem conjAut_geometricFrobenius {Ω' : Type u} [Field Ω'] [Algebra k Ω']
    [Algebra.IsAlgebraic k Ω'] [IsSepClosed Ω']
    (γ : EtalePath (Spec.algebraMap k Ω) (Spec.algebraMap k Ω')) :
    γ.conjAut (geometricFrobenius k Ω) = geometricFrobenius k Ω' := by
  rw [← inv_inj, ← map_inv]
  ext1
  ext Y : 3
  let _ := Fintype.ofFinite k
  obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' k
  have := Fact.mk hp
  rw [← Nat.card_eq_fintype_card] at hcard
  have h := geometricFrobenius_inv_hom_app_eq_map_qPowerFrobeniusOver k Ω n hcard Y
  have h' := geometricFrobenius_inv_hom_app_eq_map_qPowerFrobeniusOver k Ω' n hcard Y
  simp only [Iso.conjAut_apply, Iso.trans_hom, NatTrans.comp_app] at h h' ⊢
  rw [h', h, Iso.symm_hom, γ.hom.naturality, Iso.inv_hom_id_app_assoc]

/-- **Restriction of the geometric Frobenius to a subfield.** For a finite extension `k'/k` of
finite fields inside `Ω`, the homomorphism `π₁(Spec k') → π₁(Spec k)` sends the geometric
Frobenius of `k'` to the `[k' : k]`-th power of the geometric Frobenius of `k`. -/
theorem mapAutFiber_geometricFrobenius (k' : Type u) [Field k'] [Finite k'] [Algebra k k']
    [Algebra k' Ω] [Algebra.IsAlgebraic k' Ω] [IsScalarTower k k' Ω] :
    mapAutFiber (Spec.algebraMap k k') (Spec.algebraMap_comp_algebraMap k k' Ω)
        (geometricFrobenius k' Ω) =
      geometricFrobenius k Ω ^ Module.finrank k k' := by
  let _ := Fintype.ofFinite k
  let _ := Fintype.ofFinite k'
  rw [geometricFrobenius_eq_toAut, geometricFrobenius_eq_toAut, ← toAutContinuousMulEquiv_apply,
    ← toAutContinuousMulEquiv_apply]
  refine (mapAutFiber_toAutContinuousMulEquiv k Ω k' _ _).trans ?_
  rw [← map_pow, inv_pow]
  refine congrArg _ (inv_injective ?_)
  rw [inv_inv, ← AlgEquiv.restrictScalarsHom_apply, ← map_inv, inv_inv,
    AlgEquiv.restrictScalarsHom_apply]
  ext a
  rw [AlgEquiv.coe_restrictScalars, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, AlgEquiv.coe_pow,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, Module.card_eq_pow_finrank (K := k)]

end GeometricFrobenius

variable (k Ω : Type u) [Field k] [Fintype k] [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
  [IsSepClosed Ω]

/-- **The étale fundamental group of a finite field is `ℤ̂`.** For a finite field `k` and a
separably closed algebraic extension `Ω`, the étale fundamental group of `Spec k` at the geometric
point `Spec Ω ⟶ Spec k` is isomorphic to `ℤ̂` as a topological group. -/
def etaleFundamentalGroupFiniteFieldEquivZHat :
    EtaleFundamentalGroup (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) ≃ₜ* zHat.{u} :=
  (toAutContinuousMulEquiv (fiber (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
    Gal(Ω/k)).symm.trans (FiniteField.galoisGroupEquivZHat k Ω)

/-- On the automorphism of the geometric fibre functor given by `σ ∈ Gal(Ω/k)`, the equivalence
is `FiniteField.galoisGroupEquivZHat`. -/
@[simp]
theorem etaleFundamentalGroupFiniteFieldEquivZHat_toAut
    (σ : Gal(Ω/k)) :
    etaleFundamentalGroupFiniteFieldEquivZHat k Ω (toAut _ Gal(Ω/k) σ) =
      FiniteField.galoisGroupEquivZHat k Ω σ := by
  rw [← toAutContinuousMulEquiv_apply]
  simp [etaleFundamentalGroupFiniteFieldEquivZHat, -toAutContinuousMulEquiv_apply]

/-- The inverse equivalence sends `x : ℤ̂` to the automorphism of the geometric fibre functor given
by `zHat.lift` of the arithmetic Frobenius of `Ω`, evaluated at `x`. -/
@[simp]
theorem etaleFundamentalGroupFiniteFieldEquivZHat_symm_apply (x : zHat.{u}) :
    (etaleFundamentalGroupFiniteFieldEquivZHat k Ω).symm x =
      toAut _ Gal(Ω/k)
        (zHat.lift (_root_.FiniteField.frobeniusAlgEquivOfAlgebraic k Ω) x) := by
  rw [ContinuousMulEquiv.symm_apply_eq,
    etaleFundamentalGroupFiniteFieldEquivZHat_toAut,
    ← FiniteField.galoisGroupEquivZHat_symm_apply, ContinuousMulEquiv.apply_symm_apply]

/-- The automorphism of the geometric fibre functor given by the arithmetic Frobenius of `Ω`
corresponds to the canonical generator of `ℤ̂`. -/
theorem etaleFundamentalGroupFiniteFieldEquivZHat_toAut_frobenius :
    etaleFundamentalGroupFiniteFieldEquivZHat k Ω
      (toAut _ Gal(Ω/k)
        (_root_.FiniteField.frobeniusAlgEquivOfAlgebraic k Ω)) = zHat.gen := by
  rw [etaleFundamentalGroupFiniteFieldEquivZHat_toAut,
    FiniteField.galoisGroupEquivZHat_apply_frobenius]

/-- The geometric Frobenius corresponds to the inverse of the canonical generator of `ℤ̂`. -/
@[simp]
theorem etaleFundamentalGroupFiniteFieldEquivZHat_geometricFrobenius :
    etaleFundamentalGroupFiniteFieldEquivZHat k Ω (geometricFrobenius k Ω) = zHat.gen⁻¹ := by
  rw [geometricFrobenius_eq_toAut, map_inv, map_inv,
    etaleFundamentalGroupFiniteFieldEquivZHat_toAut_frobenius]

variable {k Ω}

/-- For a finite étale scheme over a finite field, the trace of a power of geometric Frobenius on
its permutation module of geometric points equals its fixed-point count in the coefficient
semiring. Geometric Frobenius is the inverse of `FiniteField.frobeniusAlgEquivOfAlgebraic`. -/
theorem trace_inv_frobenius_pow_eq_card_fixedPoints (X : FiniteEtaleScheme (Spec (.of k)))
    (R : Type*) [CommSemiring R] (r : ℕ) :
    LinearMap.trace R _
      (Representation.ofMulAction R Gal(Ω/k) ((fiber (Spec.algebraMap k Ω)).obj X)
        (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω ^ r)⁻¹) =
      (Nat.card {x : (fiber (Spec.algebraMap k Ω)).obj X //
        (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω ^ r)⁻¹ • x = x} : R) :=
  Representation.trace_ofMulAction R _

end TauCeti.FiniteEtaleScheme
