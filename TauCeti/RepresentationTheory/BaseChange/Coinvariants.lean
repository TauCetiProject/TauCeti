/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Dual
public import TauCeti.RepresentationTheory.Rep.CoefficientChange
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Support.BaseChange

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
* `Representation.coinvariantsMap_baseChange_comp_coinvariantsBaseChangeEquiv` and
  `Representation.coinvariantsMap_baseChange_comp_quotientToCoinvariantsBaseChangeEquiv`:
  naturality in `V` of the two comparisons.
* `Representation.exists_algebraMap_ne_zero_smul_mem_coinvariantsKer`: if the dual of `K ⊗_R V` has
  no invariants, for a field `K` over `R`, then the coinvariants of `V` are annihilated by an
  element of `R` that is not zero in `K`.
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
  have h := (coinvariantsKer_baseChange A ρ).symm
  -- `Coinvariants` is by definition the quotient by `Coinvariants.ker`, with `mk` as quotient map.
  (congrArg (Submodule.quotEquivOfEq _ _ h)
    (AlgebraTensorModule.tensorQuotientEquiv_apply_tmul A R A (Coinvariants.ker ρ) a v)).trans
      (Submodule.quotEquivOfEq_mk _ _ h (a ⊗ₜ[R] v))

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

section Field

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V] [Module.Finite R V]
  {K : Type*} [Field K] [Algebra R K]

/-- **Vanishing of the coinvariants near a point.** Let `ρ` be a representation on a finite module
`V` over `R`, and let `K` be a field over `R`. If the dual of `K ⊗ V` has no nonzero invariant
vector, then there is an element `r` of `R` with nonzero image in `K` that annihilates the
coinvariants of `V`. -/
theorem exists_algebraMap_ne_zero_smul_mem_coinvariantsKer (ρ : Representation R G V)
    (h : (ρ.baseChange K).dual.invariants = ⊥) :
    ∃ r : R, algebraMap R K r ≠ 0 ∧ ∀ v, r • v ∈ Coinvariants.ker ρ := by
  have _ : Module.Finite R ρ.Coinvariants :=
    .of_surjective (Coinvariants.mk ρ) (Coinvariants.mk_surjective ρ)
  rw [← dualAnnihilator_coinvariantsKer, Submodule.dualAnnihilator_eq_bot_iff,
    ← Submodule.Quotient.subsingleton_iff] at h
  have := (coinvariantsBaseChangeEquiv K ρ).toEquiv.subsingleton_congr.2 h
  have htop := TauCeti.Module.annihilator_map_eq_top_iff_subsingleton_tensorProduct.2 this
  by_contra! hr
  refine bot_ne_top (α := Ideal K) (top_le_iff.1 (htop.ge.trans (Ideal.map_le_iff_le_comap.2 ?_)))
  intro r hrQ
  rw [Ideal.mem_comap, Ideal.mem_bot]
  by_contra hr0
  obtain ⟨v, hv⟩ := hr r hr0
  exact hv <| (Coinvariants.mk_eq_zero ρ).1 <| by
    rw [map_smul, Module.mem_annihilator.1 hrQ]

end Field

section Quotient

variable {R G V : Type*} (A : Type*) [CommRing R] [CommRing A] [Algebra R A] [Group G]
  [AddCommGroup V] [Module R V] (ρ : Representation R G V) (S : Subgroup G) [S.Normal]

/-- The linear equivalence underlying `quotientToCoinvariantsBaseChangeEquiv`. Its second factor
only rewrites the kernel, so it keeps representatives. -/
private def quotientToCoinvariantsBaseChangeLinearEquiv :
    A ⊗[R] Coinvariants (ρ.comp S.subtype) ≃ₗ[A]
      Coinvariants ((ρ.baseChange A).comp S.subtype) :=
  (coinvariantsBaseChangeEquiv A (ρ.comp S.subtype)).trans
    (Submodule.quotEquivOfEq _ _ (congrArg Coinvariants.ker (baseChange_comp ρ S.subtype)))

omit [S.Normal] in
/-- The underlying linear equivalence sends `a ⊗ [v]` to `[a ⊗ v]`. -/
private theorem quotientToCoinvariantsBaseChangeLinearEquiv_tmul_mk (a : A) (v : V) :
    quotientToCoinvariantsBaseChangeLinearEquiv A ρ S
        (a ⊗ₜ[R] Coinvariants.mk (ρ.comp S.subtype) v) =
      Coinvariants.mk ((ρ.baseChange A).comp S.subtype) (a ⊗ₜ[R] v) :=
  have h := congrArg Coinvariants.ker (baseChange_comp (A := A) ρ S.subtype)
  -- `Coinvariants` is by definition the quotient by `Coinvariants.ker`, with `mk` as quotient map.
  (congrArg (Submodule.quotEquivOfEq _ _ h)
    (coinvariantsBaseChangeEquiv_tmul_mk A (ρ.comp S.subtype) a v)).trans
      (Submodule.quotEquivOfEq_mk _ _ h (a ⊗ₜ[R] v))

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
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, baseChange_apply,
        LinearMap.baseChange_tmul, ofQuotient_coe_apply, toCoinvariants_mk,
        quotientToCoinvariantsBaseChangeLinearEquiv_tmul_mk]

/-- The comparison for a normal subgroup sends `a ⊗ [v]` to `[a ⊗ v]`. -/
@[simp]
theorem quotientToCoinvariantsBaseChangeEquiv_tmul_mk (a : A) (v : V) :
    quotientToCoinvariantsBaseChangeEquiv A ρ S (a ⊗ₜ[R] Coinvariants.mk (ρ.comp S.subtype) v) =
      Coinvariants.mk ((ρ.baseChange A).comp S.subtype) (a ⊗ₜ[R] v) := by
  rw [quotientToCoinvariantsBaseChangeEquiv, Equiv.mk_apply,
    quotientToCoinvariantsBaseChangeLinearEquiv_tmul_mk]

/-- The inverse of the comparison for a normal subgroup sends `[a ⊗ v]` to `a ⊗ [v]`. -/
@[simp]
theorem quotientToCoinvariantsBaseChangeEquiv_symm_mk_tmul (a : A) (v : V) :
    (quotientToCoinvariantsBaseChangeEquiv A ρ S).symm
        (Coinvariants.mk ((ρ.baseChange A).comp S.subtype) (a ⊗ₜ[R] v)) =
      a ⊗ₜ[R] Coinvariants.mk (ρ.comp S.subtype) v := by
  rw [← quotientToCoinvariantsBaseChangeEquiv_tmul_mk, Equiv.symm_apply_apply]

variable {ρ} in
/-- **Naturality of the comparison** `A ⊗_R V_S ≃ (A ⊗_R V)_S` in the representation. -/
theorem coinvariantsMap_baseChange_comp_quotientToCoinvariantsBaseChangeEquiv {W : Type*}
    [AddCommGroup W] [Module R W] {σ : Representation R G W} (f : ρ.IntertwiningMap σ) :
    Coinvariants.map ((ρ.baseChange A).comp S.subtype) ((σ.baseChange A).comp S.subtype)
          ⟨(f.baseChange A).toLinearMap, fun s ↦ (f.baseChange A).isIntertwining' s⟩ ∘ₗ
        (quotientToCoinvariantsBaseChangeEquiv A ρ S).toLinearMap =
      (quotientToCoinvariantsBaseChangeEquiv A σ S).toLinearMap ∘ₗ
        (Coinvariants.map (ρ.comp S.subtype) (σ.comp S.subtype)
          ⟨f.toLinearMap, fun s ↦ f.isIntertwining' s⟩).baseChange A := by
  refine LinearMap.ext fun y ↦ ?_
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add, map_add, hy, hz]
  | tmul a x =>
    induction x using Coinvariants.induction_on with | h v => ?_
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, Coinvariants.map_mk,
      Equiv.coe_toLinearMap, quotientToCoinvariantsBaseChangeEquiv_tmul_mk]
    -- The restrictions of `f` and `A ⊗ f` to `S` have the same underlying maps.
    exact congrArg (Coinvariants.mk _) (IntertwiningMap.baseChange_tmul f A a v)

end Quotient

end

end Representation

namespace Rep

open CategoryTheory Representation

universe u v w

variable {A : Type u} [CommRing A] (B : Type v) [CommRing B] [Algebra A B] {G : Type*} [Group G]
  (S : Subgroup G) [S.Normal]

/-- **The functor of coinvariants commutes with scalar extension.** For a normal subgroup `S` of `G`
and a commutative `A`-algebra `B`, the isomorphisms `B ⊗_A V_S ≅ (B ⊗_A V)_S` of representations of
`G ⧸ S` are natural in the representation `V` of `G`. -/
noncomputable def quotientToCoinvariantsExtendScalarsIso :
    quotientToCoinvariantsFunctor A S ⋙ extendScalars B ≅
      extendScalars.{w, u, v} B ⋙ quotientToCoinvariantsFunctor B S :=
  NatIso.ofComponents (fun V ↦ mkIso (quotientToCoinvariantsBaseChangeEquiv B V.ρ S))
    fun {V W} f ↦ extendScalars_hom_ext B fun b x ↦ by
      -- `mkIso` and the functor of coinvariants have the maps of the lemma as underlying maps.
      exact (congrArg (quotientToCoinvariantsBaseChangeEquiv B W.ρ S)
        (extendScalars_map_hom_tmul ((quotientToCoinvariantsFunctor A S).map f) b x)).trans
          (LinearMap.congr_fun
            (coinvariantsMap_baseChange_comp_quotientToCoinvariantsBaseChangeEquiv B S f.hom)
            (b ⊗ₜ[A] x)).symm

-- The two evaluation lemmas below are not `@[simp]`, like
-- `Rep.extendRestrictScalarsAdj_counit_app_hom_tmul`: `simp` first rewrites the functor objects in
-- the types of their left-hand sides.

/-- The component of the comparison at `V` sends `b ⊗ [v]` to `[b ⊗ v]`. -/
theorem quotientToCoinvariantsExtendScalarsIso_hom_app_hom_tmul_mk (V : Rep.{max v w} A G) (b : B)
    (v : V) :
    ((quotientToCoinvariantsExtendScalarsIso B S).hom.app V).hom
        (b ⊗ₜ[A] Coinvariants.mk (V.ρ.comp S.subtype) v) =
      Coinvariants.mk ((V.ρ.baseChange B).comp S.subtype) (b ⊗ₜ[A] v) :=
  -- The component at `V` is `mkIso` of the equivalence, so the two have the same underlying map.
  quotientToCoinvariantsBaseChangeEquiv_tmul_mk B V.ρ S b v

/-- The inverse of the component of the comparison at `V` sends `[b ⊗ v]` to `b ⊗ [v]`. -/
theorem quotientToCoinvariantsExtendScalarsIso_inv_app_hom_mk_tmul (V : Rep.{max v w} A G) (b : B)
    (v : V) :
    ((quotientToCoinvariantsExtendScalarsIso B S).inv.app V).hom
        (Coinvariants.mk ((V.ρ.baseChange B).comp S.subtype) (b ⊗ₜ[A] v)) =
      b ⊗ₜ[A] Coinvariants.mk (V.ρ.comp S.subtype) v :=
  -- The component at `V` is `mkIso` of the equivalence, so the inverses have the same map.
  quotientToCoinvariantsBaseChangeEquiv_symm_mk_tmul B V.ρ S b v

end Rep
