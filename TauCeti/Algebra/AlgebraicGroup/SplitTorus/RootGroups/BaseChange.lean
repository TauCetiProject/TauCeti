/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.CoordinateBaseChange
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Iso
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange.Range

/-!
# Base change of root groups

Let `T` be a split maximal torus of an affine group `G` of finite type over a commutative ring `R`,
let `P` be a root datum on its character lattice, and suppose that the cotangent space of `G` at the
identity is projective. For every commutative `R`-algebra `S`, a system of root groups
`x_i : 𝔾ₐ → G` for `T` and `P` gives a system of root groups of `G_S` for the base-changed torus and
the same root datum `P`: the base changes of the `x_i`. No flatness is needed, so root groups
constructed over `ℤ` can be used over every commutative ring, in particular over the finite
fields.

On points with values in an `S`-algebra `A` the root groups of `G_S` are those of `G`, and the
root vector of `G_S` for a root is the scalar extension of the root vector of `G`.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups.baseChange`: the base change of a system of root groups.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.baseChange_rootPoints`: its root groups on points.
* `TauCeti.SplitMaximalTorus.RootGroups.coe_baseChange_rootSpaceEquiv_apply`: its trivializations of
  the root spaces.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Théorème 1.1 and
  Définition 1.13.
-/

public section

open CategoryTheory TauCeti.AdditiveGroup WithConv
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P) (S : Type u) [CommRing S] [Algebra R S]

/-- **Base change of a system of root groups** along any map `R → S`: the root groups of `G_S` are
the base changes of those of `G`, for the base-changed torus and the same root datum. -/
noncomputable def baseChange : (T.baseChange S).RootGroups P where
  rootHom i := CommHopfAlgCat.baseChangeMap (K := S) (D.rootHom i) ≫
    (coordinateHopfAlgebraBaseChangeIso R S).hom
  rootHom_surjective i := CommHopfAlgCat.comp_iso_hom_surjective
    (CommHopfAlgCat.baseChangeMap_surjective _ (D.rootHom_surjective i)) _
  hasConjugationWeight i := by
    rw [hom_baseChange_coordinateMap]
    exact (D.hasConjugationWeight i).baseChange S
  range_sup_iSup_range_eq_top := by
    rw [hom_baseChange_coordinateMap, BialgHom.monoidAlgebraBaseChange_def]
    refine (congrArg₂ (· ⊔ ·) (BialgHom.range_dualCotangentMap_bialgEquiv_comp _ _)
      (iSup_congr fun i ↦ ?_)).trans
        (Derivation.range_dualCotangentMap_baseChange_sup_iSup_eq_top S
          D.range_sup_iSup_range_eq_top)
    -- `coordinateHopfAlgebraBaseChangeIso` is the bundled form of `gaScalarTensorBialgEquiv`.
    exact BialgHom.range_dualCotangentMap_bialgEquiv_comp _
      (gaScalarTensorBialgEquiv (k := R) (K := S))
  mapDomain_mul_opposite i A _ _ a b c hc := by
    let _ : Algebra R A := Algebra.compHom A (algebraMap R S)
    have : IsScalarTower R S A := .of_algebraMap_eq fun _ ↦ rfl
    have h := congrArg (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H))
      (D.mapDomain_mul_opposite i A a b c hc)
    simp only [map_mul, baseChangePointsMulEquiv_corootPoints,
      ← BialgHom.mapDomain_gaPointsMulEquiv_symm_baseChange] at h
    exact h

/-- The root groups of the base change are the base changes of the root groups, read in the standard
coordinates of `𝔾ₐ` over the new ring. -/
@[simp]
theorem baseChange_rootHom (i : ι) :
    (D.baseChange S).rootHom i = CommHopfAlgCat.baseChangeMap (K := S) (D.rootHom i) ≫
      (coordinateHopfAlgebraBaseChangeIso R S).hom :=
  (rfl)

/-- On `1 ⊗ h` the root group of the base change is the root group of `G` at `h`, with coefficients
extended to `S`. -/
theorem baseChange_rootHom_hom_one_tmul (i : ι) (h : H) :
    ((D.baseChange S).rootHom i).hom (1 ⊗ₜ h) =
      gaScalarTensorBialgEquiv (k := R) (K := S) (1 ⊗ₜ (D.rootHom i).hom h) := by
  simp

/-- **The root groups of the base change on points.** For an `S`-algebra `A`, the root group of
`G_S` sends `a : A` to the point `x_i(a)` of `G`, under the identification of the `A`-points of `G`
and of `G_S`. -/
theorem baseChange_rootPoints {A : Type*} [CommRing A] [Algebra R A] [Algebra S A]
    [IsScalarTower R S A] (i : ι) (a : Multiplicative A) :
    (D.baseChange S).rootPoints i a =
      AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (D.rootPoints i a) := by
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
  rw [rootPoints_ofAdd, rootPoints_ofAdd]
  exact BialgHom.mapDomain_gaPointsMulEquiv_symm_baseChange (D.rootHom i).hom a

/-- **The root vectors of the base change.** The trivialization of the root space of `α_i` for `G_S`
sends `c` to the scalar extension `c ⊗ X_i` of the root vector `X_i` of `G`. -/
theorem coe_baseChange_rootSpaceEquiv_apply
    [Module.Projective S (Bialgebra.CotangentSpace S (S ⊗[R] H))] (i : ι) (c : S) :
    ((D.baseChange S).rootSpaceEquiv i c :
        Module.Dual S (Bialgebra.CotangentSpace S (S ⊗[R] H))) =
      Derivation.cotangentDualBaseChangeEquiv R S H
        (c ⊗ₜ (D.rootSpaceEquiv i 1 : Module.Dual R (Bialgebra.CotangentSpace R H))) := by
  refine Bialgebra.dual_ext_cotangentMap_one_tmul fun h ↦ ?_
  rw [Derivation.cotangentDualBaseChangeEquiv_tmul_apply_cotangentMap,
    rootSpaceEquiv_apply_cotangentMap, rootSpaceEquiv_apply_cotangentMap,
    baseChange_rootHom_hom_one_tmul, coeff_gaScalarTensorBialgEquiv_tmul, one_mul, smul_eq_mul,
    smul_eq_mul, mul_one, mul_comm]

end TauCeti.SplitMaximalTorus.RootGroups
