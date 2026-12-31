/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.CocharacterClass
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.InnerTwist
public import TauCeti.LinearAlgebra.RootSystem.HodgeInvariants

/-!
# The Hodge invariants of a conjugacy class of cocharacters

Let `G` be a reductive group over a field `k` with an absolute root datum `D`, and let `C` be a
conjugacy class of cocharacters of `G` over the algebraic closure. This file defines the two
**Hodge invariants** of `C` for a group `Γ` with a homomorphism `f` to the absolute Galois group of
`k`, for instance the Galois group itself or an inertia subgroup:

* the integral invariant `C^♯ = D.hodgeSharp f C`, the class of `C` in the coinvariants `π₁(G)_Γ` of
  the algebraic fundamental group, torsion included;
* the rational invariant `C^◇ = D.hodgeDiamond f C`, for compact `Γ` and continuous `f`: the average
  over `Γ` of the dominant cocharacter in `C`. It lies in `ℚ ⊗ X_*(T)`.

The group acts on `X_*(T)` through its action on the based root datum, which preserves dominance. If
`G` is not quasi-split, then this is not the action on the cocharacters of the torus `T`.

The rational invariant is dominant and fixed by `Γ`, and its image in `ℚ ⊗ π₁(G)` is the average of
the integral invariant. The integral invariant is therefore torsion exactly when this image is zero,
but it is not determined by the rational one.

Let `ψ : G ≃ G'` be an inner twist. The canonical isomorphisms for `G` and `G'` carry the Hodge
invariants of `C` to those of the image of `C` under `ψ`. For `G' = G` and `ψ` the identity, this
says that the Hodge invariants do not depend on the choice of the torus and the base.

## Main definitions

* `TauCeti.AbsoluteRootData.hodgeSharp`: the integral Hodge invariant of a conjugacy class.
* `TauCeti.AbsoluteRootData.hodgeDiamond`: the rational Hodge invariant of a conjugacy class.

## Main results

* `TauCeti.AbsoluteRootData.hodgeSharp_cocharacterClass` and
  `TauCeti.AbsoluteRootData.hodgeDiamond_cocharacterClass`: for the class of a cocharacter `y` of
  the torus, the integral invariant is the class of `y` in `π₁(G)_Γ`, and the rational one is
  `RootPairing.Base.hodgeDiamond` of `y`.
* `TauCeti.AbsoluteRootData.hodgeSharp_smul` and `TauCeti.AbsoluteRootData.hodgeDiamond_smul`: the
  invariants of the conjugates of `C` under `Γ` agree.
* `TauCeti.AbsoluteRootData.hodgeDiamond_eq_finsum`: the rational invariant is the average of the
  dominant elements of the conjugates of `C` under `Γ`.
* `TauCeti.AbsoluteRootData.hodgeDiamond_mem_invariants` and
  `TauCeti.AbsoluteRootData.hodgeDiamond_mem_dominantChamber`: the rational invariant is fixed by
  `Γ` and dominant.
* `TauCeti.AbsoluteRootData.hodgeDiamond_of_forall_smul_eq`: if `Γ` fixes `C`, for instance if the
  torus splits, then the rational invariant is the dominant element of `C`.
* `TauCeti.AbsoluteRootData.baseChange_mkQ_hodgeDiamond` and
  `TauCeti.AbsoluteRootData.isOfFinAddOrder_hodgeSharp_iff`: the relation between the invariants.
* `TauCeti.AbsoluteRootData.compMap_hodgeSharp_comp` and
  `TauCeti.AbsoluteRootData.smoothAverage_hodgeDiamond_comp_subtype`: the behaviour under
  restriction of `Γ`.
* `TauCeti.AbsoluteRootData.hodgeSharp_map` and `TauCeti.AbsoluteRootData.hodgeDiamond_map`: the
  behaviour under inner twists.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, Duke Math. J.
  171 (2022), §1.1.5.
* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998),
  §1, for the algebraic fundamental group and its Galois action.
-/

public section

open CategoryTheory Representation RootPairing TauCeti.GaloisPoints
open scoped TensorProduct

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {H H' : FiniteTypeCommHopfAlgCat.{u, u} k}
  {ι X Y ι' X' Y' Γ : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  (D : AbsoluteRootData H ι X Y) (D' : AbsoluteRootData H' ι' X' Y')
  {e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H'.obj ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj}

/-! ### The integral invariant -/

section Sharp

variable [Monoid Γ] (f : Γ →* Field.absoluteGaloisGroup k)

/-- **The integral Hodge invariant** `C^♯` of a conjugacy class `C` of cocharacters of `G` over the
algebraic closure: its class in the coinvariants `π₁(G)_Γ` of the algebraic fundamental group, for a
homomorphism `f` from `Γ` to the absolute Galois group. Torsion is retained. -/
noncomputable def hodgeSharp
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    Coinvariants (D.fundamentalGroupRepresentation.comp f) :=
  Coinvariants.mk _ (D.cocharacterClassToFundamentalGroup C)

/-- The integral Hodge invariant is the image in the coinvariants of the class in `π₁(G)`. -/
theorem hodgeSharp_def
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    D.hodgeSharp f C = Coinvariants.mk _ (D.cocharacterClassToFundamentalGroup C) :=
  (rfl)

/-- The integral Hodge invariant of the class of a cocharacter `y` of the torus is the class of `y`
in `π₁(G)_Γ`. -/
@[simp]
theorem hodgeSharp_cocharacterClass (y : Y) :
    D.hodgeSharp f (D.cocharacterClass y) = Coinvariants.mk _ (Submodule.Quotient.mk y) := by
  rw [hodgeSharp, cocharacterClassToFundamentalGroup_cocharacterClass]

/-- Every element of `π₁(G)_Γ` is the integral Hodge invariant of a conjugacy class of
cocharacters. -/
theorem hodgeSharp_surjective : Function.Surjective (D.hodgeSharp f) :=
  (Coinvariants.mk_surjective _).comp D.cocharacterClassToFundamentalGroup_surjective

/-- **The integral Hodge invariant is unchanged under the Galois action of `Γ`.** -/
@[simp]
theorem hodgeSharp_smul (γ : Γ)
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    D.hodgeSharp f (f γ • C) = D.hodgeSharp f C := by
  rw [hodgeSharp, cocharacterClassToFundamentalGroup_smul]
  exact Coinvariants.mk_self_apply (D.fundamentalGroupRepresentation.comp f) γ _

/-- **Restricting the group**: the projection `π₁(G)_Γ' → π₁(G)_Γ` for a homomorphism `Γ' → Γ` sends
the integral Hodge invariant for `Γ'` to the one for `Γ`. -/
@[simp]
theorem compMap_hodgeSharp_comp {Γ' : Type*} [Monoid Γ'] (φ : Γ' →* Γ)
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    Coinvariants.compMap (D.fundamentalGroupRepresentation.comp f) φ
        (MonoidHom.comp_assoc φ f _).symm (D.hodgeSharp (f.comp φ) C) = D.hodgeSharp f C := by
  rw [hodgeSharp, Coinvariants.compMap_mk, hodgeSharp]

/-- **An inner twist preserves the integral Hodge invariant.** For `G' = G` and the identity, this
says that it does not depend on the choice of the torus and the base. -/
theorem hodgeSharp_map (h : IsInnerTwist e)
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    D'.hodgeSharp f (CocharacterClass.map e.hom C) =
      D.fundamentalGroupCoinvariantsEquiv D' f h (D.hodgeSharp f C) := by
  rw [hodgeSharp, hodgeSharp, D.cocharacterClassToFundamentalGroup_map D' e C,
    fundamentalGroupCoinvariantsEquiv_mk]

end Sharp

/-! ### The rational invariant -/

section Diamond

variable [Group Γ] [TopologicalSpace Γ] (f : Γ →ₜ* Field.absoluteGaloisGroup k)

/-- The action of `Γ` on the cocharacter lattice through the based root datum carries the dominant
element of a conjugacy class to that of the conjugate class. -/
theorem dualGaloisRepresentation_galoisAction_comp_dominantCocharacter (γ : Γ)
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    D.rootDatum.dualGaloisRepresentation (D.galoisAction.comp f.toMonoidHom) γ
      (D.dominantCocharacter C) = D.dominantCocharacter (f γ • C) := by
  rw [dualGaloisRepresentation_comp, MonoidHom.comp_apply, dualGaloisRepresentation_apply,
    ← dominantCocharacter_smul, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass]

/-- The representation of `Γ` on the cocharacter lattice given by the based root datum is smooth. -/
instance isSmooth_dualGaloisRepresentation_galoisAction_comp :
    IsSmooth (D.rootDatum.dualGaloisRepresentation (D.galoisAction.comp f.toMonoidHom)) := by
  have := isSmooth_dualGaloisRepresentation_of_isOpen_ker D.rootDatum D.galoisAction
    D.isOpen_ker_galoisAction
  rw [dualGaloisRepresentation_comp]
  exact IsSmooth.comp f.continuous_toFun

/-- The representation of `Γ` on the algebraic fundamental group is smooth. -/
instance isSmooth_fundamentalGroupRepresentation_comp :
    IsSmooth (D.fundamentalGroupRepresentation.comp f.toMonoidHom) := by
  have := isSmooth_dualGaloisRepresentation_of_isOpen_ker D.rootDatum D.galoisAction
    D.isOpen_ker_galoisAction
  rw [fundamentalGroupRepresentation_eq_galoisAction]
  exact IsSmooth.comp f.continuous_toFun

variable [SeparatelyContinuousMul Γ] [CompactSpace Γ]

/-- **The rational Hodge invariant** `C^◇` of a conjugacy class `C` of cocharacters of `G` over the
algebraic closure: the average in `ℚ ⊗ X_*(T)` of the orbit of the dominant cocharacter in `C`, for
the action on the based root datum of a compact group `Γ` with a continuous homomorphism `f` to the
absolute Galois group. -/
noncomputable def hodgeDiamond
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    ℚ ⊗[ℤ] Y :=
  have := D.finite_index
  D.base.hodgeDiamond (D.galoisAction.comp f.toMonoidHom) (D.dominantCocharacter C)

/-- The rational Hodge invariant of a conjugacy class is that of its dominant element. The instance
argument is `TauCeti.AbsoluteRootData.finite_index`. -/
theorem hodgeDiamond_def [Finite ι]
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    D.hodgeDiamond f C =
      D.base.hodgeDiamond (D.galoisAction.comp f.toMonoidHom) (D.dominantCocharacter C) :=
  (rfl)

/-- The rational Hodge invariant of the class of a cocharacter `y` of the torus is that of `y`. The
instance argument is `TauCeti.AbsoluteRootData.finite_index`. -/
@[simp]
theorem hodgeDiamond_cocharacterClass [Finite ι] (y : Y) :
    D.hodgeDiamond f (D.cocharacterClass y) =
      D.base.hodgeDiamond (D.galoisAction.comp f.toMonoidHom) y := by
  rw [hodgeDiamond_def, dominantCocharacter_cocharacterClass,
    Base.hodgeDiamond_dominantRepresentative]

/-- The rational Hodge invariant is the average over `Γ` of the dominant element. -/
theorem hodgeDiamond_eq_smoothAverage
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    D.hodgeDiamond f C =
      ((D.rootDatum.dualGaloisRepresentation (D.galoisAction.comp f.toMonoidHom)).baseChange
        ℚ).smoothAverage (hasUnitProOrder_of_algebra ℚ) (1 ⊗ₜ D.dominantCocharacter C) := by
  have := D.finite_index
  rw [hodgeDiamond_def, Base.hodgeDiamond_of_mem_dominantChamber _ _
    (D.dominantCocharacter_mem_dominantChamber C)]

/-- **The rational Hodge invariant is the average of the dominant cocharacters in the conjugates of
`C` under `Γ`.** There are finitely many of them. -/
theorem hodgeDiamond_eq_finsum
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    D.hodgeDiamond f C =
      (Nat.card (Set.range fun γ ↦ D.dominantCocharacter (f γ • C)) : ℚ)⁻¹ •
        ∑ᶠ y ∈ Set.range fun γ ↦ D.dominantCocharacter (f γ • C), (1 : ℚ) ⊗ₜ[ℤ] y := by
  have := D.finite_index
  rw [hodgeDiamond_def, Base.hodgeDiamond_eq_finsum_orbit,
    dominantRepresentative_eq_self_iff.mpr (D.dominantCocharacter_mem_dominantChamber C)]
  simp only [dualGaloisRepresentation_galoisAction_comp_dominantCocharacter]

/-- **The rational Hodge invariant is unchanged under the Galois action of `Γ`.** -/
@[simp]
theorem hodgeDiamond_smul (γ : Γ)
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    D.hodgeDiamond f (f γ • C) = D.hodgeDiamond f C := by
  have := D.finite_index
  rw [hodgeDiamond_def, ← dualGaloisRepresentation_galoisAction_comp_dominantCocharacter,
    D.base.hodgeDiamond_dualGaloisRepresentation (σ := γ) (D.galoisAction_mem_basedAut (f γ)),
    hodgeDiamond_def]

/-- **The rational Hodge invariant is fixed by `Γ`.** -/
theorem hodgeDiamond_mem_invariants
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    D.hodgeDiamond f C ∈ ((D.rootDatum.dualGaloisRepresentation
      (D.galoisAction.comp f.toMonoidHom)).baseChange ℚ).invariants :=
  have := D.finite_index
  D.base.hodgeDiamond_mem_invariants _ _

/-- **The rational Hodge invariant is dominant.** The instance arguments, which are needed to extend
the root datum to `ℚ`, are `TauCeti.AbsoluteRootData.module_free` and
`TauCeti.AbsoluteRootData.module_finite`. -/
theorem hodgeDiamond_mem_dominantChamber [Module.Free ℤ X] [Module.Finite ℤ X]
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    D.hodgeDiamond f C ∈
      dominantChamber (D.rootDatum.flip.baseChange ℚ) (D.base.flip.baseChange ℚ) :=
  have := D.finite_index
  D.base.hodgeDiamond_mem_dominantChamber (fun γ ↦ D.galoisAction_mem_basedAut (f γ)) _

variable {f} in
/-- **If `Γ` fixes the conjugacy class, then the rational Hodge invariant is its dominant
element.** -/
theorem hodgeDiamond_of_forall_smul_eq
    {C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)}
    (hC : ∀ γ, f γ • C = C) : D.hodgeDiamond f C = 1 ⊗ₜ D.dominantCocharacter C := by
  rw [hodgeDiamond_eq_smoothAverage]
  refine smoothAverage_apply_of_mem_invariants _ _ <| (mem_invariants _ _).mpr fun γ ↦ ?_
  rw [Representation.baseChange_apply, LinearMap.baseChange_tmul,
    dualGaloisRepresentation_galoisAction_comp_dominantCocharacter, hC]

/-- If the torus splits over the base field, then the rational Hodge invariant of a conjugacy class
is its dominant element. -/
theorem hodgeDiamond_of_split
    (h : splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H D.torus))
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    D.hodgeDiamond f C = 1 ⊗ₜ D.dominantCocharacter C :=
  D.hodgeDiamond_of_forall_smul_eq fun γ ↦ D.dominantCocharacter_injective <| by
    rw [dominantCocharacter_smul, D.galoisAction_eq_one_of_split h, dualGaloisAction_one,
      one_apply, one_smul]

/-- **Compatibility of the two invariants**: the image of `C^◇` in `ℚ ⊗ π₁(G)` is the average of
`C^♯`. -/
@[simp]
theorem baseChange_mkQ_hodgeDiamond
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    (D.rootDatum.corootSpan ℤ).mkQ.baseChange ℚ (D.hodgeDiamond f C) =
      coinvariantsAverage (D.fundamentalGroupRepresentation.comp f.toMonoidHom)
        (hasUnitProOrder_of_algebra ℚ) (D.hodgeSharp f.toMonoidHom C) := by
  have := D.finite_index
  have h : D.rootDatum.fundamentalGroupRepresentation (D.galoisAction.comp f.toMonoidHom) =
      D.fundamentalGroupRepresentation.comp f.toMonoidHom := by
    rw [fundamentalGroupRepresentation_eq_galoisAction,
      RootPairing.fundamentalGroupRepresentation_comp]
  rw [hodgeDiamond_def, Base.baseChange_mkQ_hodgeDiamond, hodgeSharp_apply, hodgeSharp_def,
    cocharacterClassToFundamentalGroup_def, coinvariantsAverage_mk, coinvariantsAverage_mk]
  simp only [h]

/-- **The integral Hodge invariant is torsion exactly when the image of the rational one in
`ℚ ⊗ π₁(G)` is zero.** -/
theorem isOfFinAddOrder_hodgeSharp_iff
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    IsOfFinAddOrder (D.hodgeSharp f.toMonoidHom C) ↔
      (D.rootDatum.corootSpan ℤ).mkQ.baseChange ℚ (D.hodgeDiamond f C) = 0 := by
  rw [baseChange_mkQ_hodgeDiamond, coinvariantsAverage_eq_zero_iff]

/-- **Restricting the group**: averaging the rational Hodge invariant for a compact subgroup `Γ'`
over `Γ` gives the one for `Γ`. -/
theorem smoothAverage_hodgeDiamond_comp_subtype (Γ' : Subgroup Γ) [CompactSpace Γ']
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    ((D.rootDatum.dualGaloisRepresentation (D.galoisAction.comp f.toMonoidHom)).baseChange
        ℚ).smoothAverage (hasUnitProOrder_of_algebra ℚ)
        (D.hodgeDiamond (f.comp ⟨Γ'.subtype, continuous_subtypeVal⟩) C) =
      D.hodgeDiamond f C :=
  have := D.finite_index
  D.base.smoothAverage_hodgeDiamond_comp_subtype _ Γ' _

/-- **An inner twist preserves the rational Hodge invariant.** For `G' = G` and the identity, this
says that it does not depend on the choice of the torus and the base. -/
theorem hodgeDiamond_map (h : IsInnerTwist e)
    (C : CocharacterClass (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)) :
    D'.hodgeDiamond f (CocharacterClass.map e.hom C) =
      (D.comparison D' e).coweightEquiv.symm.toLinearMap.baseChange ℚ (D.hodgeDiamond f C) := by
  have := D.finite_index
  have := D'.finite_index
  rw [hodgeDiamond_def, hodgeDiamond_def, D.dominantCocharacter_map D' e C,
    ← Base.hodgeDiamond_map (ν := D'.galoisAction.comp f.toMonoidHom) D.base (D.comparison D' e)
      fun γ ↦ DFunLike.congr_fun (D.autCongr_comparison_comp_galoisAction D' h) (f γ),
    map_base_comparison]

end Diamond

end TauCeti.AbsoluteRootData
