/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Carrier
public import TauCeti.Algebra.Lie.UniversalEnveloping.Module
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.HighestWeight

/-!
# The differentiated rational Weyl modules are the irreducible `𝔤𝔩ₙ`-modules

A rational representation `ρ` of `GL n ℂ` differentiates to a representation
`dρ = TauCeti.IsRationalRep.differential` of the matrix Lie algebra `𝔤𝔩ₙ(ℂ)`. On the Lie algebra
side the irreducible finite-dimensional module of a dominant weight `μ` is named:
`TauCeti.glIrreducible n μ`. This file identifies the two sides.

* An irreducible rational representation with a highest weight vector of dominant weight `λ`
  differentiates to `glIrreducible n λ`
  (`TauCeti.IsRationalRep.nonempty_lieModuleEquiv_glIrreducible`). Hence the rational Weyl module
  `V_λ = TauCeti.rationalWeylRep ℂ n λ` of every dominant weight `λ` differentiates to
  `glIrreducible n λ`
  (`TauCeti.nonempty_lieModuleEquiv_rationalWeylRep_glIrreducible`), and the Weyl module
  `𝕊^μ(ℂⁿ)` of a Young diagram `μ` with at most `n` rows differentiates to `glIrreducible n μ`
  (`TauCeti.nonempty_lieModuleEquiv_weylRepOfShape_glIrreducible`).
* Since the differential of a tensor product is the tensor product of the differentials
  (`TauCeti.IsRationalRep.differential_tprod`, `TauCeti.IsRationalRep.tprodLieModuleEquiv`), the
  tensor product `V_λ ⊗ V_μ` differentiates to `glIrreducible n λ ⊗ glIrreducible n μ`
  (`TauCeti.nonempty_lieModuleEquiv_tprod_rationalWeylRep_glIrreducible`). Decompositions of
  tensor products of rational Weyl modules therefore transfer to the named `𝔤𝔩ₙ`-irreducibles.
* Since `V_λ` is irreducible over `𝔤𝔩ₙ`, a central element of `U(𝔤𝔩ₙ)` acts on it by a scalar, which
  can be read off any nonzero eigenvector
  (`TauCeti.lift_differential_rationalWeylRep_apply_of_mem_center`), for instance a highest weight
  vector (`TauCeti.lift_differential_rationalWeylRep_apply_of_isGlHighestWeightVector`).

Only dominant weights with integer entries arise here. The other dominant weights of `𝔤𝔩ₙ`,
which differ from these by a non-integral shift along the central direction, are not considered.

## Implementation notes

The carrier of `V_λ` is a submodule, whose additive monoid structure is the submodule's own. The
differential `TauCeti.IsRationalRep.differential` is stated for representations on additive
groups, and its endomorphisms form a ring only over an additive group. The statements below
therefore first name the additive group structure of the carrier (`letI ... := inferInstance`),
so that the carrier, its endomorphisms and its tensor products elaborate with additive structures
built from it.

## Main results

* `TauCeti.nonempty_lieModuleEquiv_rationalWeylRep_glIrreducible`: the rational Weyl module of a
  dominant weight `λ` differentiates to `glIrreducible n λ`.
* `TauCeti.nonempty_lieModuleEquiv_weylRepOfShape_glIrreducible`: the Weyl module of a Young
  diagram `μ` with at most `n` rows differentiates to `glIrreducible n μ`.
* `TauCeti.nonempty_lieModuleEquiv_tprod_rationalWeylRep_glIrreducible`: the tensor product of
  two rational Weyl modules differentiates to the tensor product of the named irreducibles.
* `TauCeti.lift_differential_rationalWeylRep_apply_of_mem_center`: a central element of `U(𝔤𝔩ₙ)`
  with a nonzero eigenvector in `V_λ` acts on all of `V_λ` by the eigenvalue.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), Lectures 8 and 15.
* J. C. Jantzen, *Representations of Algebraic Groups*, Part I, Chapter 7.
-/

public section

open TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {n : ℕ}

/-- **The rational Weyl module of a dominant weight `λ` differentiates to `glIrreducible n λ`**:
`V_λ`, with the action of `𝔤𝔩ₙ(ℂ)` through the differential of `TauCeti.rationalWeylRep ℂ n λ`, is
isomorphic to the named irreducible `𝔤𝔩ₙ`-module of highest weight `λ`. -/
theorem nonempty_lieModuleEquiv_rationalWeylRep_glIrreducible (l : DominantWeight n) :
    letI : AddCommGroup (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule := inferInstance
    letI := LieRingModule.compLieHom (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule
      (isRationalRep_rationalWeylRep n l).differential
    Nonempty ((weylModuleOfShape ℂ n l.detShiftShape).toSubmodule ≃ₗ⁅ℂ,Matrix (Fin n) (Fin n) ℂ⁆
      glIrreducible n fun i ↦ (l.val i : ℂ)) := by
  obtain ⟨v, hvl, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (weightSpace_rationalWeylRep_self_ne_bot ℂ l)
  exact (isRationalRep_rationalWeylRep n l).nonempty_lieModuleEquiv_glIrreducible hv0 hvl
    fun _ _ hij ↦ rationalWeylRep_apply_transvectionUnit_eq_self l hij hvl

/-- **The Weyl module of a Young diagram `μ` with at most `n` rows differentiates to
`glIrreducible n μ`**: `𝕊^μ(ℂⁿ)`, with the action of `𝔤𝔩ₙ(ℂ)` through the differential of
`TauCeti.weylRepOfShape ℂ n μ`, is isomorphic to the named irreducible `𝔤𝔩ₙ`-module whose highest
weight is the row-length vector `(μ₀, …, μₙ₋₁)` of `μ`. -/
theorem nonempty_lieModuleEquiv_weylRepOfShape_glIrreducible {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) :
    letI : AddCommGroup (weylModuleOfShape ℂ n μ).toSubmodule := inferInstance
    letI := LieRingModule.compLieHom (weylModuleOfShape ℂ n μ).toSubmodule
      (isPolynomialRep_weylRepOfShape n μ).isRationalRep.differential
    Nonempty ((weylModuleOfShape ℂ n μ).toSubmodule ≃ₗ⁅ℂ,Matrix (Fin n) (Fin n) ℂ⁆
      glIrreducible n fun i ↦ (μ.rowLen i : ℂ)) := by
  have := (isIrreducible_weylRepOfShape_iff (k := ℂ) μ).mpr hμ
  obtain ⟨v, hvμ, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (weightSpace_weylRepOfShape_weightOfShape_ne_bot (k := ℂ) hμ)
  have h := (isPolynomialRep_weylRepOfShape n μ).isRationalRep.nonempty_lieModuleEquiv_glIrreducible
    hv0 hvμ fun _ _ hij ↦ weylRepOfShape_apply_transvectionUnit_eq_self μ hij hvμ
  have hμ' : (fun i : Fin n ↦ ((weightOfShape n μ).val i : ℂ)) =
      fun i : Fin n ↦ (μ.rowLen i : ℂ) :=
    funext fun i ↦ by rw [weightOfShape_apply, Int.cast_natCast]
  rwa [hμ'] at h

/-- **The tensor product of two rational Weyl modules differentiates to the tensor product of the
named irreducibles**: `V_λ ⊗ V_μ`, with the action of `𝔤𝔩ₙ(ℂ)` through the differential of the
tensor product representation, is isomorphic to `glIrreducible n λ ⊗ glIrreducible n μ` with its
tensor product `𝔤𝔩ₙ`-module structure. -/
theorem nonempty_lieModuleEquiv_tprod_rationalWeylRep_glIrreducible (l m : DominantWeight n) :
    letI : AddCommGroup (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule := inferInstance
    letI : AddCommGroup (weylModuleOfShape ℂ n m.detShiftShape).toSubmodule := inferInstance
    letI := LieRingModule.compLieHom
      ((weylModuleOfShape ℂ n l.detShiftShape).toSubmodule ⊗[ℂ]
        (weylModuleOfShape ℂ n m.detShiftShape).toSubmodule)
      ((isRationalRep_rationalWeylRep n l).tprod (isRationalRep_rationalWeylRep n m)).differential
    Nonempty ((weylModuleOfShape ℂ n l.detShiftShape).toSubmodule ⊗[ℂ]
        (weylModuleOfShape ℂ n m.detShiftShape).toSubmodule ≃ₗ⁅ℂ,Matrix (Fin n) (Fin n) ℂ⁆
      (glIrreducible n fun i ↦ (l.val i : ℂ)) ⊗[ℂ] glIrreducible n fun i ↦ (m.val i : ℂ)) := by
  obtain ⟨e₁⟩ := nonempty_lieModuleEquiv_rationalWeylRep_glIrreducible l
  obtain ⟨e₂⟩ := nonempty_lieModuleEquiv_rationalWeylRep_glIrreducible m
  exact ⟨(isRationalRep_rationalWeylRep n l).tprodLieModuleEquiv
    (isRationalRep_rationalWeylRep n m) e₁ e₂⟩

/-! ### The action of central elements of the enveloping algebra -/

/-- The enveloping-algebra action on `V_λ`, as a `𝔤𝔩ₙ`-module through the differential, is the lift
of the differential. -/
private theorem representation_rationalWeylRep_eq_lift (l : DominantWeight n) :
    letI : AddCommGroup (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule := inferInstance
    letI := LieRingModule.compLieHom (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule
      (isRationalRep_rationalWeylRep n l).differential
    letI := LieModule.compLieHom (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule
      (isRationalRep_rationalWeylRep n l).differential
    UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin n) (Fin n) ℂ)
        (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule =
      UniversalEnvelopingAlgebra.lift ℂ (isRationalRep_rationalWeylRep n l).differential := by
  let _ : AddCommGroup (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule := inferInstance
  refine (UniversalEnvelopingAlgebra.lift_unique ℂ _ _).mp <| funext fun X ↦
    LinearMap.ext fun x ↦ ?_
  rw [Function.comp_apply, UniversalEnvelopingAlgebra.representation_ι_apply,
    LieRingModule.compLieHom_apply, Module.End.lie_apply]

/-- **Central elements act on a rational Weyl module by scalars.** If a central element `z` of
`U(𝔤𝔩ₙ)` acts by the scalar `c` on one nonzero vector of the rational Weyl module `V_λ`, through the
differential of its action, then it acts by `c` on all of `V_λ`. -/
theorem lift_differential_rationalWeylRep_apply_of_mem_center (l : DominantWeight n)
    {z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)} (hz : z ∈ Subalgebra.center ℂ _)
    {c : ℂ} {w : (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule} (hw0 : w ≠ 0)
    (hw : UniversalEnvelopingAlgebra.lift ℂ (isRationalRep_rationalWeylRep n l).differential z w =
      c • w)
    (v : (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule) :
    UniversalEnvelopingAlgebra.lift ℂ (isRationalRep_rationalWeylRep n l).differential z v =
      c • v := by
  let V := (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule
  let _ : AddCommGroup V := inferInstance
  have hρ := isRationalRep_rationalWeylRep n l
  let _ := LieRingModule.compLieHom V hρ.differential
  let _ := LieModule.compLieHom V hρ.differential
  have _ := hρ.isIrreducible_differential
  rw [← representation_rationalWeylRep_eq_lift] at hw ⊢
  refine UniversalEnvelopingAlgebra.representation_eq_smul_of_mem_center_of_lieSpan_eq_top
    ℂ (Matrix (Fin n) (Fin n) ℂ) V hz ?_ (lieSpan_singleton_eq_top_of_ne_zero hw0) v
  simpa only [Set.mem_singleton_iff, forall_eq] using hw

/-- If a central element `z` of `U(𝔤𝔩ₙ)` acts by the scalar `c` on the highest weight vectors of
weight `λ` of the rational Weyl module `V_λ`, a `𝔤𝔩ₙ`-module through the differential of its action,
then it acts by `c` on all of `V_λ`. -/
theorem lift_differential_rationalWeylRep_apply_of_isGlHighestWeightVector (l : DominantWeight n)
    {z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)} (hz : z ∈ Subalgebra.center ℂ _)
    {c : ℂ}
    (hc : letI : AddCommGroup (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule := inferInstance
      letI := LieRingModule.compLieHom (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule
        (isRationalRep_rationalWeylRep n l).differential
      letI := LieModule.compLieHom (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule
        (isRationalRep_rationalWeylRep n l).differential
      ∀ w : (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule,
        IsGlHighestWeightVector (fun i ↦ (l.val i : ℂ)) w →
          UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin n) (Fin n) ℂ)
            (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule z w = c • w)
    (v : (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule) :
    UniversalEnvelopingAlgebra.lift ℂ (isRationalRep_rationalWeylRep n l).differential z v =
      c • v := by
  obtain ⟨w, hwl, hw0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (weightSpace_rationalWeylRep_self_ne_bot ℂ l)
  have hw := hc w <| (isRationalRep_rationalWeylRep n l).isGlHighestWeightVector_differential hw0
    hwl fun _ _ hij ↦ rationalWeylRep_apply_transvectionUnit_eq_self l hij hwl
  rw [representation_rationalWeylRep_eq_lift] at hw
  exact lift_differential_rationalWeylRep_apply_of_mem_center l hz hw0 hw v

end TauCeti
