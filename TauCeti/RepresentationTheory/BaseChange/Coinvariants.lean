/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Rep.CoefficientChange
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Coinvariants commute with scalar extension

Let `ρ` be a representation of a monoid `G` on a module `V` over a commutative ring `R`, and let `A`
be a commutative `R`-algebra. Then `A ⊗_R V_G ≃ (A ⊗_R V)_G`, by `a ⊗ [v] ↦ [a ⊗ v]`. No flatness
of `A` is needed, in contrast to the comparison for invariants
(`Representation.invariantsBaseChangeMap`): the tensor product is right exact, and the relations
`g w - w` of `A ⊗_R V` are generated over `A` by the relations `1 ⊗ (g v - v)`.

For a normal subgroup `S` of a group `G`, the comparison for the `S`-coinvariants is equivariant for
`G ⧸ S`, and it is a natural isomorphism between the two composites of the functors
`Rep.quotientToCoinvariantsFunctor` and `Rep.extendScalars`.

## Main definitions

* `Representation.coinvariantsBaseChangeEquiv`: the equivalence `A ⊗_R V_G ≃ (A ⊗_R V)_G`.
* `Representation.quotientToCoinvariantsBaseChangeEquiv`: the equivalence
  `A ⊗_R V_S ≃ (A ⊗_R V)_S` of representations of `G ⧸ S`.
* `Rep.quotientToCoinvariantsExtendScalarsIso`: the same equivalence as an isomorphism of functors.

## Main results

* `Representation.coinvariantsKer_baseChange`: the coinvariant kernel of `A ⊗_R V` is the base
  change of the coinvariant kernel of `V`.
* `Representation.coinvariantsMap_baseChange_comp_coinvariantsBaseChangeEquiv`: naturality in `V`.
* `Rep.quotientToCoinvariantsFunctor_map_hom_mk`: the functor of coinvariants sends `f` to
  `[v] ↦ [f v]`.
-/

public section

open TensorProduct

namespace Representation

noncomputable section

section Monoid

variable {R G V W : Type*} (A : Type*) [CommRing R] [CommRing A] [Algebra R A] [Monoid G]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- **The coinvariant kernel commutes with scalar extension**: the relations `g w - w` of `A ⊗_R V`
are generated over `A` by the relations `1 ⊗ (g v - v)`. -/
theorem coinvariantsKer_baseChange (ρ : Representation R G V) :
    Coinvariants.ker (ρ.baseChange A) = (Coinvariants.ker ρ).baseChange A := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨⟨g, x⟩, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul a v =>
      simpa [tmul_sub] using
        Submodule.tmul_mem_baseChange_of_mem a (Coinvariants.sub_mem_ker (ρ := ρ) g v)
    | add x y hx hy => simpa [add_sub_add_comm] using add_mem hx hy
  · rw [Coinvariants.ker, Submodule.baseChange_span, Submodule.span_le]
    rintro _ ⟨_, ⟨⟨g, v⟩, rfl⟩, rfl⟩
    exact Coinvariants.mem_ker_of_eq g (1 ⊗ₜ v) _ (by simp [tmul_sub])

/-- **Coinvariants commute with scalar extension**: `A ⊗_R V_G ≃ (A ⊗_R V)_G`, by
`a ⊗ [v] ↦ [a ⊗ v]`, for every commutative `R`-algebra `A`. -/
def coinvariantsBaseChangeEquiv (ρ : Representation R G V) :
    A ⊗[R] ρ.Coinvariants ≃ₗ[A] (ρ.baseChange A).Coinvariants :=
  (AlgebraTensorModule.tensorQuotientEquiv A R A (Coinvariants.ker ρ)).trans
    (Submodule.quotEquivOfEq _ _ (coinvariantsKer_baseChange A ρ).symm)

/-- The comparison sends `a ⊗ [v]` to `[a ⊗ v]`. -/
@[simp]
theorem coinvariantsBaseChangeEquiv_tmul_mk (ρ : Representation R G V) (a : A) (v : V) :
    coinvariantsBaseChangeEquiv A ρ (a ⊗ₜ[R] Coinvariants.mk ρ v) =
      Coinvariants.mk (ρ.baseChange A) (a ⊗ₜ[R] v) :=
  (rfl)

/-- The inverse of the comparison sends `[a ⊗ v]` to `a ⊗ [v]`. -/
@[simp]
theorem coinvariantsBaseChangeEquiv_symm_mk_tmul (ρ : Representation R G V) (a : A) (v : V) :
    (coinvariantsBaseChangeEquiv A ρ).symm (Coinvariants.mk (ρ.baseChange A) (a ⊗ₜ[R] v)) =
      a ⊗ₜ[R] Coinvariants.mk ρ v := by
  rw [LinearEquiv.symm_apply_eq, coinvariantsBaseChangeEquiv_tmul_mk]

/-- **Naturality of the comparison** `A ⊗_R V_G ≃ (A ⊗_R V)_G` in the representation. -/
theorem coinvariantsMap_baseChange_comp_coinvariantsBaseChangeEquiv {ρ : Representation R G V}
    {σ : Representation R G W} (f : ρ.IntertwiningMap σ) :
    Coinvariants.map _ _ (f.baseChange A) ∘ₗ (coinvariantsBaseChangeEquiv A ρ).toLinearMap =
      (coinvariantsBaseChangeEquiv A σ).toLinearMap ∘ₗ (Coinvariants.map ρ σ f).baseChange A := by
  refine LinearMap.ext fun y ↦ ?_
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add, map_add, hy, hz]
  | tmul a x => induction x using Coinvariants.induction_on with | h v => simp

end Monoid

section Quotient

variable {R G V : Type*} (A : Type*) [CommRing R] [CommRing A] [Algebra R A] [Group G]
  [AddCommGroup V] [Module R V] (ρ : Representation R G V) (S : Subgroup G) [S.Normal]

/-- The linear equivalence underlying `Representation.quotientToCoinvariantsBaseChangeEquiv`. -/
private def quotientToCoinvariantsBaseChangeLinearEquiv :
    A ⊗[R] Coinvariants (ρ.comp S.subtype) ≃ₗ[A]
      Coinvariants ((ρ.baseChange A).comp S.subtype) :=
  (AlgebraTensorModule.tensorQuotientEquiv A R A (Coinvariants.ker (ρ.comp S.subtype))).trans
    (Submodule.quotEquivOfEq _ _ <| (coinvariantsKer_baseChange A (ρ.comp S.subtype)).symm.trans
      (congrArg Coinvariants.ker (baseChange_comp ρ S.subtype)))

omit [S.Normal] in
private theorem quotientToCoinvariantsBaseChangeLinearEquiv_tmul_mk (a : A) (v : V) :
    quotientToCoinvariantsBaseChangeLinearEquiv A ρ S
        (a ⊗ₜ[R] Coinvariants.mk (ρ.comp S.subtype) v) =
      Coinvariants.mk ((ρ.baseChange A).comp S.subtype) (a ⊗ₜ[R] v) :=
  rfl

/-- **Coinvariants of a normal subgroup commute with scalar extension**, as representations of the
quotient group: `A ⊗_R V_S ≃ (A ⊗_R V)_S`, by `a ⊗ [v] ↦ [a ⊗ v]`, is equivariant for `G ⧸ S`. -/
def quotientToCoinvariantsBaseChangeEquiv :
    ((ρ.quotientToCoinvariants S).baseChange A).Equiv
      ((ρ.baseChange A).quotientToCoinvariants S) :=
  .mk (quotientToCoinvariantsBaseChangeLinearEquiv A ρ S) fun g ↦ by
    induction g using QuotientGroup.induction_on with | H g => ?_
    refine LinearMap.ext fun y ↦ ?_
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [map_add, map_add, hy, hz]
    | tmul a x =>
      induction x using Coinvariants.induction_on with | h v => ?_
      simp [quotientToCoinvariantsBaseChangeLinearEquiv_tmul_mk]

/-- The comparison for a normal subgroup sends `a ⊗ [v]` to `[a ⊗ v]`. -/
@[simp]
theorem quotientToCoinvariantsBaseChangeEquiv_tmul_mk (a : A) (v : V) :
    quotientToCoinvariantsBaseChangeEquiv A ρ S (a ⊗ₜ[R] Coinvariants.mk (ρ.comp S.subtype) v) =
      Coinvariants.mk ((ρ.baseChange A).comp S.subtype) (a ⊗ₜ[R] v) :=
  quotientToCoinvariantsBaseChangeLinearEquiv_tmul_mk A ρ S a v

/-- The inverse of the comparison for a normal subgroup sends `[a ⊗ v]` to `a ⊗ [v]`. -/
@[simp]
theorem quotientToCoinvariantsBaseChangeEquiv_symm_mk_tmul (a : A) (v : V) :
    (quotientToCoinvariantsBaseChangeEquiv A ρ S).symm
        (Coinvariants.mk ((ρ.baseChange A).comp S.subtype) (a ⊗ₜ[R] v)) =
      a ⊗ₜ[R] Coinvariants.mk (ρ.comp S.subtype) v := by
  rw [← quotientToCoinvariantsBaseChangeEquiv_tmul_mk, Equiv.symm_apply_apply]

end Quotient

end

end Representation

namespace Rep

open CategoryTheory Representation

universe u v w

variable {A : Type u} [CommRing A] (B : Type v) [CommRing B] [Algebra A B] {G : Type*} [Group G]
  (S : Subgroup G) [S.Normal]

/-- On the class of `v`, the functor of coinvariants applies the underlying map of `f` to `v`. -/
theorem quotientToCoinvariantsFunctor_map_hom_mk {V W : Rep A G} (f : V ⟶ W) (v : V) :
    ((quotientToCoinvariantsFunctor A S).map f).hom (Coinvariants.mk (V.ρ.comp S.subtype) v) =
      Coinvariants.mk (W.ρ.comp S.subtype) (f.hom v) :=
  -- By definition, the functor applies `Coinvariants.map` to the restriction of `f` to `S`.
  (DFunLike.congr_fun (hom_ofHom _) _).trans (Coinvariants.map_mk (resMap S.subtype f).hom v)

/-- **The functor of coinvariants commutes with scalar extension.** For a normal subgroup `S` of `G`
and a commutative `A`-algebra `B`, the isomorphisms `B ⊗_A V_S ≅ (B ⊗_A V)_S` of representations of
`G ⧸ S` are natural in the representation `V` of `G`. -/
noncomputable def quotientToCoinvariantsExtendScalarsIso :
    quotientToCoinvariantsFunctor A S ⋙ extendScalars B ≅
      extendScalars.{w, u, v} B ⋙ quotientToCoinvariantsFunctor B S :=
  NatIso.ofComponents (fun V ↦ mkIso (quotientToCoinvariantsBaseChangeEquiv B V.ρ S))
    fun {V W} f ↦ extendScalars_hom_ext B fun b x ↦ by
      induction x using Coinvariants.induction_on with | h v => ?_
      -- Both sides are the class of `b ⊗ f v`.
      have h : quotientToCoinvariantsBaseChangeEquiv B W.ρ S
            (b ⊗ₜ[A] ((quotientToCoinvariantsFunctor A S).map f).hom
              (Coinvariants.mk (V.ρ.comp S.subtype) v)) =
          ((quotientToCoinvariantsFunctor B S).map ((extendScalars B).map f)).hom
            (Coinvariants.mk ((V.ρ.baseChange B).comp S.subtype) (b ⊗ₜ[A] v)) := by
        rw [quotientToCoinvariantsFunctor_map_hom_mk, quotientToCoinvariantsBaseChangeEquiv_tmul_mk]
        exact ((quotientToCoinvariantsFunctor_map_hom_mk S ((extendScalars B).map f) _).trans
          (congrArg _ (extendScalars_map_hom_tmul f b v))).symm
      exact (congrArg (quotientToCoinvariantsBaseChangeEquiv B W.ρ S)
        (extendScalars_map_hom_tmul ((quotientToCoinvariantsFunctor A S).map f) b _)).trans <|
          h.trans (congrArg ((quotientToCoinvariantsFunctor B S).map ((extendScalars B).map f)).hom
            (quotientToCoinvariantsBaseChangeEquiv_tmul_mk B V.ρ S b v)).symm

/-- The component of the comparison at `V` sends `b ⊗ [v]` to `[b ⊗ v]`. -/
theorem quotientToCoinvariantsExtendScalarsIso_hom_app_hom_tmul_mk (V : Rep.{max v w} A G) (b : B)
    (v : V) :
    ((quotientToCoinvariantsExtendScalarsIso B S).hom.app V).hom
        (b ⊗ₜ[A] Coinvariants.mk (V.ρ.comp S.subtype) v) =
      Coinvariants.mk ((V.ρ.baseChange B).comp S.subtype) (b ⊗ₜ[A] v) :=
  quotientToCoinvariantsBaseChangeEquiv_tmul_mk B V.ρ S b v

/-- The inverse of the component of the comparison at `V` sends `[b ⊗ v]` to `b ⊗ [v]`. -/
theorem quotientToCoinvariantsExtendScalarsIso_inv_app_hom_mk_tmul (V : Rep.{max v w} A G) (b : B)
    (v : V) :
    ((quotientToCoinvariantsExtendScalarsIso B S).inv.app V).hom
        (Coinvariants.mk ((V.ρ.baseChange B).comp S.subtype) (b ⊗ₜ[A] v)) =
      b ⊗ₜ[A] Coinvariants.mk (V.ρ.comp S.subtype) v :=
  quotientToCoinvariantsBaseChangeEquiv_symm_mk_tmul B V.ρ S b v

end Rep
