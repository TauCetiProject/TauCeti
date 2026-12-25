/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AdjointLift.Positive
public import TauCeti.Algebra.Lie.Current.CompletedModules.Equivariant
public import TauCeti.CategoryTheory.Monoidal.Action.Congruence

/-!
# The congruence quotients are equivariant for positive loops

Let `G` be an affine group over a commutative ring `R` with coordinate Hopf algebra `H` and finite
projective cotangent space, let `𝔤` be its Lie algebra, let `Φ` be an invariant symmetric form on
`𝔤`, and let `U = U(ĝ) / (ι K - a)` be the enveloping algebra at the central value `a` of the
residue central extension `ĝ = 𝔤⸨t⸩ ⊕ R K`. The loops `g ∈ G(R⸨t⸩)` preserving `Φ` act on `U`
(`TauCeti.CurrentAlgebra.MaurerCartanAction.envelopingAut` for the Maurer–Cartan action
`TauCeti.CurrentAlgebra.loopMaurerCartanAction`), continuously for the left ideals `I_N` generated
by the currents of order at least `N`. So they act on the category of smooth `U`-modules by
twisting, `M ↦ T_g M`, where `x ∈ U` acts on `T_g M` as `g⁻¹ · x` acts on `M`
(`TauCeti.CurrentAlgebra.loopSmoothModulesMonoidalLeftAction`).

A general loop does not preserve `I_N`, but a positive loop `g ∈ G(R⟦t⟧)` preserving `Φ` does.
Conjugation by `g` therefore induces isomorphisms `T_g Q_N ≅ Q_N` for `Q_N = U / I_N`, sending the
class of `x` to the class of `g · x`. They are strictly compatible with products, so `Q_N` is an
equivariant object of the action of the positive loops preserving `Φ`
(`TauCeti.CurrentAlgebra.positiveLoopOrderQuotientEquivariantObject`), and so is every direct sum
of the `Q_N` (`TauCeti.CurrentAlgebra.positiveLoopDirectSumOrderQuotientEquivariantObject`).

Two consequences concern the congruence subgroups `K_n = ker (G(R⟦t⟧) → G(R⟦t⟧ / tⁿ))`.

* The object underlying an equivariant object of the positive loops preserving `Φ` is fixed up to
  isomorphism by the twist by each of these loops, in the action of all loops preserving `Φ`
  (`TauCeti.CurrentAlgebra.nonempty_loop_twist_iso_of_positiveLoop`). In particular it is congruence
  invariant (`TauCeti.CurrentAlgebra.congruenceInvariant_loopCongruenceSubgroup`).
* Each vector of `Q_N`, or of a direct sum of the `Q_N`, is fixed by the isomorphisms of all
  `g ∈ K_n` preserving `Φ`, for some `n` depending on the vector
  (`exists_forall_positiveLoopOrderQuotientEquivariantObject_iso_hom_twistElem_eq`,
  `exists_forall_positiveLoopDirectSumOrderQuotientEquivariantObject_iso_hom_twistElem_eq`).

## Main definitions

* `TauCeti.CurrentAlgebra.loopSmoothModulesMonoidalLeftAction`,
  `TauCeti.CurrentAlgebra.positiveLoopSmoothModulesMonoidalLeftAction`: the twisting actions of the
  loops and of the positive loops preserving `Φ` on smooth `U`-modules.
* `TauCeti.CurrentAlgebra.positiveLoopOrderQuotientEquivariantObject`,
  `TauCeti.CurrentAlgebra.positiveLoopDirectSumOrderQuotientEquivariantObject`: the equivariant
  objects `Q_N` and `⨁ i, Q_(N i)`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.4–1.3.6, for the twisting action of the loop group on smooth modules and the congruence
  subgroups.
* E. Frenkel and D. Gaitsgory,
  [*Local geometric Langlands correspondence and affine Kac–Moody
  algebras*](https://arxiv.org/abs/math/0508382), §20.2, for weakly equivariant objects.
-/

public section

noncomputable section

open scoped LaurentSeries PowerSeries DirectSum
open CategoryTheory MonoidalCategory MonoidalLeftAction PowerSeries
  TauCeti.UniversalEnvelopingAlgebra TauCeti.HopfAlgebra
open LieAlgebra.ofTwoCocycle (centralElement)

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- `R`-algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

universe t v

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {Φ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))}
  (hΦ : Φ.lieInvariant (Module.Dual R (Bialgebra.CotangentSpace R H))) (hΦs : Φ.IsSymm) (a : R)

/-- The enveloping algebra `U` at the central value `a`. -/
local notation "UK" => CentralQuotient R (centralElement
  (twoCocycleOfBilinear R (Module.Dual R (Bialgebra.CotangentSpace R H)) Φ hΦ hΦs)) a

/-- The loops preserving `Φ` acting on `U` by ring automorphisms. -/
local notation "αL" =>
  MonoidHom.comp (MulSemiringAction.toRingEquiv (UK ≃ₐ[R] UK) UK)
    (MaurerCartanAction.envelopingAut (loopMaurerCartanAction R H Φ) hΦ hΦs a)

/-- The positive loops preserving `Φ` acting on `U` by ring automorphisms. -/
local notation "αP" => MonoidHom.comp αL (positiveLoopHom R H Φ)

/-! ### The twisting actions -/

/-- The inverse of the action of a loop on `U` pulls each left ideal `I_N` back to a superset of
some `I_M`, so twisting by a loop preserves smooth `U`-modules. -/
theorem exists_orderLeftIdeal_le_comap_loopEnvelopingAut_symm
    (g : Derivation.adjointFormStabilizer R⸨X⸩ Φ) (N : ℤ) : ∃ M, orderLeftIdeal Φ hΦ hΦs a M ≤
      Ideal.comap ((loopMaurerCartanAction R H Φ).envelopingAut hΦ hΦs a g).symm
        (orderLeftIdeal Φ hΦ hΦs a N) := by
  rw [← AlgEquiv.aut_inv, ← map_inv]
  exact (loopMaurerCartanAction R H Φ).exists_forall_envelopingAut_mem_orderLeftIdeal hΦ hΦs a g⁻¹ N

/-- **The loops preserving `Φ` act on smooth modules**: such a loop `g` twists a smooth `U`-module
by restricting its scalars along the action of `g⁻¹` on `U`
(`TauCeti.CurrentAlgebra.MaurerCartanAction.envelopingAut`). -/
-- Exposed so that the action is definitionally the restriction of the twisting action on all
-- `U`-modules, as the statements about twisted modules require.
@[expose, instance_reducible]
def loopSmoothModulesMonoidalLeftAction :
    MonoidalLeftAction (Discrete (Derivation.adjointFormStabilizer R⸨X⸩ Φ))
      (smoothModules.{v} (orderLeftIdeal Φ hΦ hΦs a)).FullSubcategory :=
  (αL).smoothModulesMonoidalLeftAction (orderLeftIdeal Φ hΦ hΦs a)
    (exists_orderLeftIdeal_le_comap_loopEnvelopingAut_symm hΦ hΦs a)

/-- A loop `g` twists a smooth `U`-module by restricting its scalars along the action of `g⁻¹` on
`U`. -/
lemma loopSmoothModulesMonoidalLeftAction_actionObj_obj
    (g : Discrete (Derivation.adjointFormStabilizer R⸨X⸩ Φ))
    (M : (smoothModules.{v} (orderLeftIdeal Φ hΦ hΦs a)).FullSubcategory) :
    letI := loopSmoothModulesMonoidalLeftAction hΦ hΦs a
    (g ⊙ₗ M).obj = (ModuleCat.restrictScalars
      (((loopMaurerCartanAction R H Φ).envelopingAut hΦ hΦs a g.as).symm : UK →+* UK)).obj M.obj :=
  (rfl)

/-- A loop `g` twists a morphism of smooth `U`-modules by restricting its scalars along the action
of `g⁻¹` on `U`. -/
lemma loopSmoothModulesMonoidalLeftAction_actionHomRight_hom
    (g : Discrete (Derivation.adjointFormStabilizer R⸨X⸩ Φ))
    {M N : (smoothModules.{v} (orderLeftIdeal Φ hΦ hΦs a)).FullSubcategory} (f : M ⟶ N) :
    letI := loopSmoothModulesMonoidalLeftAction hΦ hΦs a
    (g ⊴ₗ f).hom = (ModuleCat.restrictScalars
      (((loopMaurerCartanAction R H Φ).envelopingAut hΦ hΦs a g.as).symm : UK →+* UK)).map f.hom :=
  (rfl)

/-- **The positive loops preserving `Φ` act on smooth modules**, by restricting the twisting action
of the loops preserving `Φ` along `TauCeti.CurrentAlgebra.positiveLoopHom`. -/
-- Exposed so that the action is definitionally the restriction of the twisting action on all
-- `U`-modules, as the statements about twisted modules require.
@[expose, instance_reducible]
def positiveLoopSmoothModulesMonoidalLeftAction :
    MonoidalLeftAction (Discrete (positiveLoopFormStabilizer R H Φ))
      (smoothModules.{v} (orderLeftIdeal Φ hΦ hΦs a)).FullSubcategory :=
  (αP).smoothModulesMonoidalLeftAction (orderLeftIdeal Φ hΦ hΦs a)
    fun g ↦ exists_orderLeftIdeal_le_comap_loopEnvelopingAut_symm hΦ hΦs a (positiveLoopHom R H Φ g)

/-- A positive loop `g` twists a smooth `U`-module as the loop it defines does, by restricting its
scalars along the action of `g⁻¹` on `U`. -/
lemma positiveLoopSmoothModulesMonoidalLeftAction_actionObj_obj
    (g : Discrete (positiveLoopFormStabilizer R H Φ))
    (M : (smoothModules.{v} (orderLeftIdeal Φ hΦ hΦs a)).FullSubcategory) :
    letI := positiveLoopSmoothModulesMonoidalLeftAction hΦ hΦs a
    (g ⊙ₗ M).obj = (ModuleCat.restrictScalars
      (((loopMaurerCartanAction R H Φ).envelopingAut hΦ hΦs a
        (positiveLoopHom R H Φ g.as)).symm : UK →+* UK)).obj M.obj :=
  (rfl)

/-- A positive loop `g` twists a morphism of smooth `U`-modules by restricting its scalars along the
action of `g⁻¹` on `U`. -/
lemma positiveLoopSmoothModulesMonoidalLeftAction_actionHomRight_hom
    (g : Discrete (positiveLoopFormStabilizer R H Φ))
    {M N : (smoothModules.{v} (orderLeftIdeal Φ hΦ hΦs a)).FullSubcategory} (f : M ⟶ N) :
    letI := positiveLoopSmoothModulesMonoidalLeftAction hΦ hΦs a
    (g ⊴ₗ f).hom = (ModuleCat.restrictScalars
      (((loopMaurerCartanAction R H Φ).envelopingAut hΦ hΦs a
        (positiveLoopHom R H Φ g.as)).symm : UK →+* UK)).map f.hom :=
  (rfl)

/-! ### The equivariant objects -/

/-- **The congruence quotients are equivariant for the positive loops preserving `Φ`**:
`Q_N = U / I_N` is an equivariant object of the twisting action of these loops on smooth
`U`-modules, for every integer `N`. -/
-- Exposed so that the underlying module is definitionally `U / I_N`.
@[expose]
def positiveLoopOrderQuotientEquivariantObject (N : ℤ) :
    letI := positiveLoopSmoothModulesMonoidalLeftAction hΦ hΦs a
    EquivariantObject (positiveLoopFormStabilizer R H Φ)
      (smoothModules (orderLeftIdeal Φ hΦ hΦs a)).FullSubcategory :=
  orderQuotientEquivariantObject αP
    (fun g ↦ exists_orderLeftIdeal_le_comap_loopEnvelopingAut_symm hΦ hΦs a
      (positiveLoopHom R H Φ g)) N
    fun g _ hx ↦ loopEnvelopingAut_positiveLoopHom_mem_orderLeftIdeal g hx

@[simp]
theorem positiveLoopOrderQuotientEquivariantObject_obj_obj (N : ℤ) :
    letI := positiveLoopSmoothModulesMonoidalLeftAction hΦ hΦs a
    (positiveLoopOrderQuotientEquivariantObject hΦ hΦs a N).obj.obj =
      ModuleCat.of _ (_ ⧸ orderLeftIdeal Φ hΦ hΦs a N) :=
  (rfl)

/-- The isomorphism from the twist of `U / I_N` by a positive loop `g` to `U / I_N` sends the class
of `x` to the class of `g · x`. -/
theorem positiveLoopOrderQuotientEquivariantObject_iso_hom_twistElem_mk (N : ℤ)
    (g : Discrete (positiveLoopFormStabilizer R H Φ)) (x : UK) :
    letI := positiveLoopSmoothModulesMonoidalLeftAction hΦ hΦs a
    ((positiveLoopOrderQuotientEquivariantObject hΦ hΦs a N).iso g).hom.hom
        ((αP).twistElem g (X := ModuleCat.of _ (_ ⧸ orderLeftIdeal Φ hΦ hΦs a N))
          (Submodule.Quotient.mk x)) =
      (Submodule.Quotient.mk
          ((loopMaurerCartanAction R H Φ).envelopingAut hΦ hΦs a (positiveLoopHom R H Φ g.as) x) :
        _ ⧸ orderLeftIdeal Φ hΦ hΦs a N) :=
  orderQuotientEquivariantObject_iso_hom_twistElem_mk αP
    (fun g ↦ exists_orderLeftIdeal_le_comap_loopEnvelopingAut_symm hΦ hΦs a
      (positiveLoopHom R H Φ g)) N
    (fun g _ hx ↦ loopEnvelopingAut_positiveLoopHom_mem_orderLeftIdeal g hx) g x

/-- **Direct sums of congruence quotients are equivariant for the positive loops preserving `Φ`**,
with the isomorphisms of `TauCeti.CurrentAlgebra.positiveLoopOrderQuotientEquivariantObject` on the
summands. -/
-- Exposed so that the underlying module is definitionally the direct sum.
@[expose]
def positiveLoopDirectSumOrderQuotientEquivariantObject {κ : Type t} (N : κ → ℤ) :
    letI := positiveLoopSmoothModulesMonoidalLeftAction hΦ hΦs a
    EquivariantObject (positiveLoopFormStabilizer R H Φ)
      (smoothModules (orderLeftIdeal Φ hΦ hΦs a)).FullSubcategory :=
  directSumOrderQuotientEquivariantObject αP
    (fun g ↦ exists_orderLeftIdeal_le_comap_loopEnvelopingAut_symm hΦ hΦs a
      (positiveLoopHom R H Φ g)) N
    fun _ g _ hx ↦ loopEnvelopingAut_positiveLoopHom_mem_orderLeftIdeal g hx

@[simp]
theorem positiveLoopDirectSumOrderQuotientEquivariantObject_obj_obj {κ : Type t} (N : κ → ℤ) :
    letI := positiveLoopSmoothModulesMonoidalLeftAction hΦ hΦs a
    (positiveLoopDirectSumOrderQuotientEquivariantObject hΦ hΦs a N).obj.obj =
      ModuleCat.of _ (⨁ i, _ ⧸ orderLeftIdeal Φ hΦ hΦs a (N i)) :=
  (rfl)

/-- On the summand `U / I_(N i)` the isomorphism from the twist by a positive loop `g` sends the
class of `x` to the class of `g · x`. -/
theorem positiveLoopDirectSumOrderQuotientEquivariantObject_iso_hom_twistElem_lof {κ : Type t}
    [DecidableEq κ] (N : κ → ℤ) (g : Discrete (positiveLoopFormStabilizer R H Φ)) (i : κ)
    (x : UK) :
    letI := positiveLoopSmoothModulesMonoidalLeftAction hΦ hΦs a
    ((positiveLoopDirectSumOrderQuotientEquivariantObject hΦ hΦs a N).iso g).hom.hom
        ((αP).twistElem g (X := ModuleCat.of _ (⨁ i, _ ⧸ orderLeftIdeal Φ hΦ hΦs a (N i)))
          (DirectSum.lof UK κ (fun i ↦ _ ⧸ orderLeftIdeal Φ hΦ hΦs a (N i)) i
            (Submodule.Quotient.mk x))) =
      (DirectSum.lof UK κ (fun i ↦ _ ⧸ orderLeftIdeal Φ hΦ hΦs a (N i)) i
        (Submodule.Quotient.mk ((loopMaurerCartanAction R H Φ).envelopingAut hΦ hΦs a
          (positiveLoopHom R H Φ g.as) x)) :
          ⨁ i, _ ⧸ orderLeftIdeal Φ hΦ hΦs a (N i)) :=
  directSumOrderQuotientEquivariantObject_iso_hom_twistElem_lof αP
    (fun g ↦ exists_orderLeftIdeal_le_comap_loopEnvelopingAut_symm hΦ hΦs a
      (positiveLoopHom R H Φ g)) N
    (fun _ g _ hx ↦ loopEnvelopingAut_positiveLoopHom_mem_orderLeftIdeal g hx) g i x

/-! ### Congruence subgroups -/

/-- **Equivariance for the positive loops preserving `Φ` gives invariance under all of them**: in
the twisting action of all loops preserving `Φ`, the smooth module underlying an equivariant object
of the positive loops preserving `Φ` is isomorphic to its twist by each of these positive loops. -/
theorem nonempty_loop_twist_iso_of_positiveLoop :
    letI := positiveLoopSmoothModulesMonoidalLeftAction.{v} hΦ hΦs a
    ∀ (X : EquivariantObject (positiveLoopFormStabilizer R H Φ)
        (smoothModules.{v} (orderLeftIdeal Φ hΦ hΦs a)).FullSubcategory)
      (g : positiveLoopFormStabilizer R H Φ),
      letI := loopSmoothModulesMonoidalLeftAction.{v} hΦ hΦs a
      Nonempty (Discrete.mk (positiveLoopHom R H Φ g) ⊙ₗ X.obj ≅ X.obj) :=
  let := positiveLoopSmoothModulesMonoidalLeftAction.{v} hΦ hΦs a
  -- The twist by `g` and the twist by the loop it defines are the same module.
  fun X g ↦ ⟨X.iso ⟨g⟩⟩

/-- **Equivariance for the positive loops preserving `Φ` gives congruence invariance.** The smooth
module underlying an equivariant object of the positive loops preserving `Φ` is fixed up to
isomorphism by the twists by the loops preserving `Φ` from a congruence subgroup of `G(R⟦t⟧)`. -/
theorem congruenceInvariant_loopCongruenceSubgroup :
    letI := positiveLoopSmoothModulesMonoidalLeftAction.{v} hΦ hΦs a
    ∀ X : EquivariantObject (positiveLoopFormStabilizer R H Φ)
        (smoothModules.{v} (orderLeftIdeal Φ hΦ hΦs a)).FullSubcategory,
      letI := loopSmoothModulesMonoidalLeftAction.{v} hΦ hΦs a
      congruenceInvariant (loopCongruenceSubgroup R H Φ) X.obj := by
  intro X
  let := loopSmoothModulesMonoidalLeftAction.{v} hΦ hΦs a
  refine (congruenceInvariant_iff _ _).2 ⟨1, one_pos, fun g hg ↦ ?_⟩
  obtain ⟨h, -, rfl⟩ := mem_loopCongruenceSubgroup_iff.1 hg
  exact nonempty_loop_twist_iso_of_positiveLoop hΦ hΦs a X h

/-- **Each vector of `U / I_N` is fixed by a congruence subgroup**: for some `n` the isomorphisms
from the twists by all `g ∈ K_n` preserving `Φ` fix the vector. -/
theorem exists_forall_positiveLoopOrderQuotientEquivariantObject_iso_hom_twistElem_eq (N : ℤ)
    (q : UK ⧸ orderLeftIdeal Φ hΦ hΦs a N) :
    letI := positiveLoopSmoothModulesMonoidalLeftAction hΦ hΦs a
    ∃ n : ℕ, ∀ g : positiveLoopFormStabilizer R H Φ,
      (g : WithConv (H →ₐ[R] R⟦X⟧)) ∈ congruenceSubgroup R H (Ideal.span {(X : R⟦X⟧) ^ n}) →
        ((positiveLoopOrderQuotientEquivariantObject hΦ hΦs a N).iso ⟨g⟩).hom.hom
          ((αP).twistElem ⟨g⟩ (X := ModuleCat.of _ (_ ⧸ orderLeftIdeal Φ hΦ hΦs a N)) q) = q := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨n, hn⟩ := exists_forall_loopEnvelopingAut_sub_mem_orderLeftIdeal hΦ hΦs a x N
  refine ⟨n, fun g hg ↦ ?_⟩
  exact (positiveLoopOrderQuotientEquivariantObject_iso_hom_twistElem_mk hΦ hΦs a N ⟨g⟩ x).trans
    ((Submodule.Quotient.eq _).2 (hn g hg))

/-- **Each vector of a direct sum of the `U / I_(N i)` is fixed by a congruence subgroup**: for some
`n` the isomorphisms from the twists by all `g ∈ K_n` preserving `Φ` fix the vector. -/
theorem exists_forall_positiveLoopDirectSumOrderQuotientEquivariantObject_iso_hom_twistElem_eq
    {κ : Type t} (N : κ → ℤ) (q : ⨁ i, UK ⧸ orderLeftIdeal Φ hΦ hΦs a (N i)) :
    letI := positiveLoopSmoothModulesMonoidalLeftAction hΦ hΦs a
    ∃ n : ℕ, ∀ g : positiveLoopFormStabilizer R H Φ,
      (g : WithConv (H →ₐ[R] R⟦X⟧)) ∈ congruenceSubgroup R H (Ideal.span {(X : R⟦X⟧) ^ n}) →
        ((positiveLoopDirectSumOrderQuotientEquivariantObject hΦ hΦs a N).iso ⟨g⟩).hom.hom
          ((αP).twistElem ⟨g⟩
            (X := ModuleCat.of _ (⨁ i, _ ⧸ orderLeftIdeal Φ hΦ hΦs a (N i))) q) = q := by
  classical
  -- The module underlying the equivariant object is the direct sum only after unfolding the object
  -- (`positiveLoopDirectSumOrderQuotientEquivariantObject_obj_obj`). The isomorphism is applied to
  -- twisted elements of the direct sum, so `rw` cannot use `map_zero` and `map_add` below, and
  -- `exact` applies them across this identification.
  induction q using DirectSum.induction_on with
  | zero =>
    refine ⟨0, fun g _ ↦ ?_⟩
    rw [MonoidHom.twistElem_zero]
    exact map_zero _
  | of i q =>
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨n, hn⟩ := exists_forall_loopEnvelopingAut_sub_mem_orderLeftIdeal hΦ hΦs a x (N i)
    refine ⟨n, fun g hg ↦ ?_⟩
    rw [← DirectSum.lof_eq_of UK,
      positiveLoopDirectSumOrderQuotientEquivariantObject_iso_hom_twistElem_lof,
      (Submodule.Quotient.eq _).2 (hn g hg)]
  | add q q' hq hq' =>
    obtain ⟨m, hm⟩ := hq
    obtain ⟨n, hn⟩ := hq'
    refine ⟨max m n, fun g hg ↦ ?_⟩
    rw [MonoidHom.twistElem_add]
    exact (map_add _ _ _).trans (congrArg₂ (· + ·)
      (hm g (congruenceSubgroup_span_X_pow_antitone R H R (le_max_left m n) hg))
      (hn g (congruenceSubgroup_span_X_pow_antitone R H R (le_max_right m n) hg)))

end TauCeti.CurrentAlgebra
