/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Dual
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.Basic
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Split
import TauCeti.Algebra.Coalgebra.Hom
import TauCeti.CategoryTheory.ObjectProperty.ColimitsOfShape
import TauCeti.LinearAlgebra.TensorProduct.Finiteness

/-!
# Classes with enough free comodules, and left resolutions

Let `C` be a coalgebra over a commutative ring `R`, for example the coordinate ring of an affine
group scheme `G`. If `C` is a finite projective module, then every finitely generated `C`-comodule
is a quotient of a free comodule `C^* ⊗ R^n`. In general, let `D → C` be a finite projective
subcoalgebra which is a retract of `C` as a module. A finite free `D`-comodule `D^* ⊗ R^n` is a
`C`-comodule by corestriction. We say that a class `𝒲` of finitely generated `C`-comodules *contains
enough free comodules* if every finitely generated submodule of `C` lies in such a `D` for which all
the comodules `D^* ⊗ R^n` belong to `𝒲`.

This property has two uses.

* It gives resolutions. A comodule `V` which is finite projective over `R` is a comodule over some
  `D` in the definition, and resolving it by finite free `D`-comodules gives a left resolution by
  objects of `𝒲`. All matrix coefficients of all terms lie in the finitely generated submodule `D`
  of `C`. If `C` maps to `R[X]`, then only finitely many weights in `X` occur in the resolution. The
  resolution may be unbounded.
* It is stable under the operations on groups. An external tensor product of free comodules is free
  over the tensor product of the coalgebras, and an extension of scalars of a free comodule is free.
  So the property passes to products of groups and to every base change. Resolutions of all
  `C`-comodules do not by themselves give resolutions after a base change to `A`, since not every
  comodule over `A ⊗ C` comes from `C`.

## Main definitions

* `CategoryTheory.ObjectProperty.ContainsEnoughFreeComodules`: the class `𝒲` contains enough free
  comodules.
* `CategoryTheory.ObjectProperty.ContainsFreeComodulesOver`: the class `𝒲` contains the finite free
  comodules over the split finite subcoalgebra `S` of `C`. This is the condition on one subcoalgebra
  in the definition of `ContainsEnoughFreeComodules`.

## Main results

* `CategoryTheory.ObjectProperty.containsEnoughFreeComodules_iff_exists_containsFreeComodulesOver`:
  a class contains enough free comodules if and only if it contains the free comodules over
  arbitrarily large subcoalgebras.
* `CategoryTheory.ObjectProperty.ContainsEnoughFreeComodules.exists_isLeftResolution`: resolutions
  by objects of `𝒲` with matrix coefficients in one finitely generated submodule.
* `CategoryTheory.ObjectProperty.ContainsEnoughFreeComodules.externalTensor`,
  `CategoryTheory.ObjectProperty.ContainsEnoughFreeComodules.baseChange`: stability under external
  tensor products and extension of scalars.
* `CategoryTheory.ObjectProperty.ContainsEnoughFreeComodules.of_exists_surjective`: a criterion for
  classes which are closed under retracts. The version for one subcoalgebra is
  `CategoryTheory.ObjectProperty.ContainsFreeComodulesOver.of_exists_surjective`.
* `CategoryTheory.ObjectProperty.ContainsEnoughFreeComodules.of_dualCorestrict`: a criterion for
  classes of comodules over a Hopf algebra which are closed under finite sums, by the duals of
  finite subcoalgebras.
* `CategoryTheory.ObjectProperty.containsEnoughFreeComodules_isProjective_iff`: the class of all
  comodules on finite projective modules contains enough free comodules if and only if `C` has split
  finite subcoalgebras.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), Section IX.2 and the proof of
  Proposition IX.5.1, for resolutions of representations of powers of a group by exterior products.
* `TauCeti.Algebra.Coalgebra.Comodule.Free.ExternalResolution`, for the case of two coalgebras with
  split finite subcoalgebras. The proofs of `ContainsEnoughFreeComodules.externalTensor` and
  `ContainsEnoughFreeComodules.exists_isLeftResolution` generalize those of
  `TauCeti.ComoduleCat.isExternalTensorWithCoefficientsIn_corestrict_free` and
  `TauCeti.ComoduleCat.exists_isExternalTensorResolution_map` in that file.
* M. E. Sweedler, *Hopf Algebras*, Chapter 2.
-/

public section

open TauCeti TauCeti.FGComoduleCat
open scoped TensorProduct

namespace CategoryTheory.ObjectProperty

universe u v x

section CommSemiring

variable {R : Type u} [CommSemiring R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The class `𝒲` of finitely generated `C`-comodules contains enough free comodules: every finitely
generated submodule of `C` lies in the image of a coalgebra map `i : D → C` which has a linear
retraction, where `D` is finite and projective over `R`, such that `𝒲` contains the corestrictions
along `i` of the free `D`-comodules on `R^n` for all `n`. -/
def ContainsEnoughFreeComodules (𝒲 : ObjectProperty (FGComoduleCat.{u, v, max u v} R C)) : Prop :=
  ∀ N : Submodule R C, N.FG →
    ∃ (D : Type v) (_ : AddCommMonoid D) (_ : Module R D) (_ : Coalgebra R D)
      (_ : Module.Finite R D) (_ : Module.Projective R D) (i : D →ₗc[R] C) (r : C →ₗ[R] D),
      Function.LeftInverse r i ∧ N ≤ LinearMap.range i.toLinearMap ∧
        ∀ n : ℕ, 𝒲 ((corestrict i).obj (free R D (Fin n → R)))

variable {𝒲 𝒲' : ObjectProperty (FGComoduleCat.{u, v, max u v} R C)}

/-- Unfolding `ContainsEnoughFreeComodules`. -/
theorem containsEnoughFreeComodules_iff : 𝒲.ContainsEnoughFreeComodules ↔
    ∀ N : Submodule R C, N.FG →
      ∃ (D : Type v) (_ : AddCommMonoid D) (_ : Module R D) (_ : Coalgebra R D)
        (_ : Module.Finite R D) (_ : Module.Projective R D) (i : D →ₗc[R] C) (r : C →ₗ[R] D),
        Function.LeftInverse r i ∧ N ≤ LinearMap.range i.toLinearMap ∧
          ∀ n : ℕ, 𝒲 ((corestrict i).obj (free R D (Fin n → R))) :=
  .rfl

/-- The class `𝒲` of finitely generated `C`-comodules contains the free comodules over the submodule
`S` of `C`: there is a coalgebra map `i : D → C` with image `S` which has a linear retraction, where
`D` is finite and projective over `R`, such that `𝒲` contains the corestrictions along `i` of the
free `D`-comodules on `R^n` for all `n`. So `S` is a split finite subcoalgebra of `C`. -/
def ContainsFreeComodulesOver (𝒲 : ObjectProperty (FGComoduleCat.{u, v, max u v} R C))
    (S : Submodule R C) : Prop :=
  ∃ (D : Type v) (_ : AddCommMonoid D) (_ : Module R D) (_ : Coalgebra R D)
    (_ : Module.Finite R D) (_ : Module.Projective R D) (i : D →ₗc[R] C) (r : C →ₗ[R] D),
    Function.LeftInverse r i ∧ LinearMap.range i.toLinearMap = S ∧
      ∀ n : ℕ, 𝒲 ((corestrict i).obj (free R D (Fin n → R)))

/-- Unfolding `ContainsFreeComodulesOver`. -/
theorem containsFreeComodulesOver_iff {S : Submodule R C} : 𝒲.ContainsFreeComodulesOver S ↔
    ∃ (D : Type v) (_ : AddCommMonoid D) (_ : Module R D) (_ : Coalgebra R D)
      (_ : Module.Finite R D) (_ : Module.Projective R D) (i : D →ₗc[R] C) (r : C →ₗ[R] D),
      Function.LeftInverse r i ∧ LinearMap.range i.toLinearMap = S ∧
        ∀ n : ℕ, 𝒲 ((corestrict i).obj (free R D (Fin n → R))) :=
  .rfl

/-- A class of comodules contains enough free comodules if and only if it contains the free
comodules over arbitrarily large submodules of `C`. -/
theorem containsEnoughFreeComodules_iff_exists_containsFreeComodulesOver :
    𝒲.ContainsEnoughFreeComodules ↔
      ∀ N : Submodule R C, N.FG → ∃ S, N ≤ S ∧ 𝒲.ContainsFreeComodulesOver S := by
  refine forall₂_congr fun N _ ↦ ⟨?_, ?_⟩
  · rintro ⟨D, _, _, _, hD, hD', i, r, hr, hi, h⟩
    exact ⟨_, hi, D, _, _, _, hD, hD', i, r, hr, rfl, h⟩
  · rintro ⟨_, hN, D, _, _, _, hD, hD', i, r, hr, rfl, h⟩
    exact ⟨D, _, _, _, hD, hD', i, r, hr, hN, h⟩

/-- A larger class contains the free comodules over `S` if a smaller one does. -/
theorem ContainsFreeComodulesOver.mono {S : Submodule R C} (h : 𝒲.ContainsFreeComodulesOver S)
    (h𝒲 : 𝒲 ≤ 𝒲') : 𝒲'.ContainsFreeComodulesOver S := by
  obtain ⟨D, _, _, _, hD, hD', i, r, hr, hi, h⟩ := h
  exact ⟨D, _, _, _, hD, hD', i, r, hr, hi, fun n ↦ h𝒲 _ (h n)⟩

/-- A class which contains the free comodules over a submodule has a member. -/
theorem ContainsFreeComodulesOver.nonempty {S : Submodule R C}
    (h : 𝒲.ContainsFreeComodulesOver S) : 𝒲.Nonempty := by
  obtain ⟨D, _, _, _, _, _, i, -, -, -, hD⟩ := h
  exact ObjectProperty.nonempty_of_prop (hD 0)

/-- If `C` itself is finite and projective, then `𝒲` contains the free comodules over `C` if it
contains the finite free `C`-comodules. -/
theorem ContainsFreeComodulesOver.top [Module.Finite R C] [Module.Projective R C]
    (h : ∀ n : ℕ, 𝒲 (free R C (Fin n → R))) : 𝒲.ContainsFreeComodulesOver ⊤ :=
  ⟨C, _, _, _, ‹_›, ‹_›, .id R C, .id, fun _ ↦ rfl, LinearMap.range_id,
    fun n ↦ by rw [corestrict_id_obj]; exact h n⟩

/-- If `C` itself is finite and projective, then it suffices that `𝒲` contains the finite free
`C`-comodules. -/
theorem ContainsEnoughFreeComodules.of_finite_of_projective [Module.Finite R C]
    [Module.Projective R C] (h : ∀ n : ℕ, 𝒲 (free R C (Fin n → R))) :
    𝒲.ContainsEnoughFreeComodules :=
  containsEnoughFreeComodules_iff_exists_containsFreeComodulesOver.mpr fun _ _ ↦
    ⟨⊤, le_top, .top h⟩

/-- **A criterion for the free comodules over one subcoalgebra.** Let `i : D → C` be a coalgebra map
with a linear retraction, where `D` is finite and projective. If `𝒲` is closed under retracts, then
it contains the free comodules over the image of `i` if the finite free `D`-comodules are quotients
of objects `W` of `𝒲` which are comodules over `D`, that is, whose coaction takes values in
`W ⊗ i(D)`. The surjections split, since free comodules are projective. -/
theorem ContainsFreeComodulesOver.of_exists_surjective [𝒲.IsStableUnderRetracts] {D : Type v}
    [AddCommMonoid D] [Module R D] [Coalgebra R D] [Module.Finite R D] [Module.Projective R D]
    (i : D →ₗc[R] C) {r : C →ₗ[R] D} (hr : Function.LeftInverse r i)
    (h : ∀ n : ℕ, ∃ W : FGComoduleCat.{u, v, max u v} R C, 𝒲 W ∧
      (∀ w : W, Comodule.coact (R := R) (C := C) w ∈
        LinearMap.range (i.toLinearMap.lTensor W)) ∧
      ∃ p : W ⟶ (corestrict i).obj (free R D (Fin n → R)), Function.Surjective p) :
    𝒲.ContainsFreeComodulesOver (LinearMap.range i.toLinearMap) := by
  refine ⟨D, _, _, _, ‹_›, ‹_›, i, r, hr, rfl, fun n ↦ ?_⟩
  obtain ⟨W, hW, hWi, p, hp⟩ := h n
  -- The comodule `W` comes from a comodule `W'` over `D`, and `p` is a morphism over `D`.
  obtain ⟨W', ⟨e⟩⟩ := i.exists_corestrict_iso_of_leftInverse hr W hWi
  have := CoalgHom.full_corestrict_of_leftInverse.{u, v, v, max u v} i hr
  obtain ⟨q, hq⟩ := (corestrict i).map_surjective (e.hom ≫ p)
  have he : Function.Surjective e.hom := (ConcreteCategory.bijective_of_isIso e.hom).2
  have hq' : Function.Surjective ((corestrict i).map q) := by
    rw [hq, ConcreteCategory.coe_comp]
    exact hp.comp he
  -- By definition `(corestrict i).map q` is the same map of sets as `q` (`corestrict_map_apply`).
  obtain ⟨t⟩ := nonempty_retract_free_of_surjective q hq'
  exact 𝒲.prop_of_retract ((t.map (corestrict i)).trans (.ofIso e)) hW

/-- **A criterion for enough free comodules.** If `𝒲` is closed under retracts, then it suffices
that the finite free `D`-comodules are quotients of objects `W` of `𝒲` which are comodules over `D`,
that is, whose coaction takes values in `W ⊗ i(D)`. -/
theorem ContainsEnoughFreeComodules.of_exists_surjective [𝒲.IsStableUnderRetracts]
    (h : ∀ N : Submodule R C, N.FG →
      ∃ (D : Type v) (_ : AddCommMonoid D) (_ : Module R D) (_ : Coalgebra R D)
        (_ : Module.Finite R D) (_ : Module.Projective R D) (i : D →ₗc[R] C) (r : C →ₗ[R] D),
        Function.LeftInverse r i ∧ N ≤ LinearMap.range i.toLinearMap ∧
          ∀ n : ℕ, ∃ W : FGComoduleCat.{u, v, max u v} R C, 𝒲 W ∧
            (∀ w : W, Comodule.coact (R := R) (C := C) w ∈
              LinearMap.range (i.toLinearMap.lTensor W)) ∧
            ∃ p : W ⟶ (corestrict i).obj (free R D (Fin n → R)), Function.Surjective p) :
    𝒲.ContainsEnoughFreeComodules :=
  containsEnoughFreeComodules_iff_exists_containsFreeComodulesOver.mpr fun N hN ↦ by
    obtain ⟨D, _, _, _, _, _, i, r, hr, hi, hW⟩ := h N hN
    exact ⟨_, hi, .of_exists_surjective i hr hW⟩

/-- A larger class contains enough free comodules if a smaller one does. -/
theorem ContainsEnoughFreeComodules.mono (h : 𝒲.ContainsEnoughFreeComodules) (h𝒲 : 𝒲 ≤ 𝒲') :
    𝒲'.ContainsEnoughFreeComodules := fun N hN ↦ by
  obtain ⟨D, _, _, _, _, _, i, r, hr, hi, hD⟩ := h N hN
  exact ⟨D, _, _, _, ‹_›, ‹_›, i, r, hr, hi, fun n ↦ h𝒲 _ (hD n)⟩

/-- If `𝒲` contains enough free comodules, then so do the objects of `𝒲` on finite projective
modules, since the free comodules in the definition are projective over `R`. -/
theorem ContainsEnoughFreeComodules.inf_isProjective (h : 𝒲.ContainsEnoughFreeComodules) :
    (𝒲 ⊓ FGComoduleCat.isProjective R C).ContainsEnoughFreeComodules := fun N hN ↦ by
  obtain ⟨D, _, _, _, _, _, i, r, hr, hi, hD⟩ := h N hN
  exact ⟨D, _, _, _, ‹_›, ‹_›, i, r, hr, hi, fun n ↦
    ⟨hD n, (i.isProjective_corestrict_obj_iff _).mpr (isProjective_free R D (Fin n → R))⟩⟩

/-- A class which contains enough free comodules has a member. -/
theorem ContainsEnoughFreeComodules.nonempty (h : 𝒲.ContainsEnoughFreeComodules) : 𝒲.Nonempty := by
  obtain ⟨S, -, hS⟩ :=
    containsEnoughFreeComodules_iff_exists_containsFreeComodulesOver.mp h ⊥ Submodule.fg_bot
  exact hS.nonempty

/-- If some class of comodules contains enough free comodules, then `C` has split finite
subcoalgebras. -/
theorem ContainsEnoughFreeComodules.hasSplitFiniteSubcoalgebras
    (h : 𝒲.ContainsEnoughFreeComodules) :
    HasSplitFiniteSubcoalgebras R C where
  exists_split_of_fg N hN := by
    obtain ⟨D, _, _, _, hD, hD', i, r, hr, hi, -⟩ := h N hN
    exact ⟨D, _, _, _, i, r, hD, hD', hr, hi⟩

/-- The class of all comodules on finite projective modules contains enough free comodules if and
only if `C` has split finite subcoalgebras. -/
theorem containsEnoughFreeComodules_isProjective_iff :
    (FGComoduleCat.isProjective.{u, v, max u v} R C).ContainsEnoughFreeComodules ↔
      HasSplitFiniteSubcoalgebras R C := by
  refine ⟨fun h ↦ h.hasSplitFiniteSubcoalgebras, fun h N hN ↦ ?_⟩
  obtain ⟨D, _, _, _, i, r, hD, hD', hr, hi⟩ := h.exists_split_of_fg N hN
  exact ⟨D, _, _, _, hD, hD', i, r, hr, hi, fun n ↦
    (i.isProjective_corestrict_obj_iff _).mpr (isProjective_free R D (Fin n → R))⟩

end CommSemiring

section HopfAlgebra

open Limits

/-- **A criterion for Hopf algebras.** Let `H` be a Hopf algebra with bijective antipode, for
example the coordinate ring of an affine group scheme `G`, and let `𝒲` be a class of `H`-comodules
which is closed under finite sums. Suppose that every finitely generated submodule of `H` lies in
the image of a coalgebra map `i : E → H` with a linear retraction, where `E` is finite and
projective over `R`, such that `𝒲` contains the dual of the `H`-comodule `E`. For a group scheme `G`
this is the dual of a representation of `G` on functions by right translation. Then `𝒲` contains
enough free comodules. -/
theorem ContainsEnoughFreeComodules.of_dualCorestrict {R : Type u} [CommRing R] {H : Type v}
    [Semiring H] [HopfAlgebra R H] (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H))
    {𝒲 : ObjectProperty (FGComoduleCat.{u, v, max u v} R H)} [𝒲.IsClosedUnderFiniteProducts]
    (h : ∀ N : Submodule R H, N.FG →
      ∃ (E : Type v) (_ : AddCommMonoid E) (_ : Module R E) (_ : Coalgebra R E)
        (_ : Module.Finite R E) (_ : Module.Projective R E) (i : E →ₗc[R] H) (r : H →ₗ[R] E),
        Function.LeftInverse r i ∧ N ≤ LinearMap.range i.toLinearMap ∧ 𝒲 i.dualCorestrict) :
    𝒲.ContainsEnoughFreeComodules := fun N hN ↦ by
  let S := LinearEquiv.ofBijective _ hS
  -- If the image of `E` contains `S⁻¹(N)`, then the image of `Coop E` under `S ∘ i` contains `N`.
  obtain ⟨E, _, _, _, _, _, i, r, hr, hi, hE⟩ := h _ (hN.map S.symm.toLinearMap)
  have := 𝒲.isClosedUnderIsomorphisms_of_isClosedUnderLimitsOfShape (Discrete PUnit.{1})
  refine ⟨Coop E, _, _, _, inferInstance, inferInstance, i.antipodeComp,
    (Coop.linearEquiv R E).symm.toLinearMap ∘ₗ r ∘ₗ S.symm.toLinearMap, fun x ↦ ?_,
      fun x hx ↦ ?_, fun n ↦ ?_⟩
  · have hx : S.symm (HopfAlgebra.antipode R (i x.val)) = i x.val := S.symm_apply_apply _
    simp [hx, hr x.val]
  · obtain ⟨e, he⟩ := hi ⟨x, hx, rfl⟩
    exact ⟨Coop.mk e, (i.antipodeComp_apply _).trans (S.symm_apply_eq.mp he.symm).symm⟩
  · have e : (corestrict i.antipodeComp).obj (free R (Coop E) (Fin n → R)) ≅
        ⨁ fun _ : Fin n ↦ i.dualCorestrict :=
      (corestrict _).mapIso (freePiIso R (Coop E) fun _ : Fin n ↦ R) ≪≫
        (corestrict _).mapBiproduct _ ≪≫ biproduct.mapIso fun _ ↦ i.corestrictFreeOneIso
    exact 𝒲.prop_of_iso e.symm <| 𝒲.prop_of_isLimit_fan (biproduct.isLimit _) fun _ ↦ hE

end HopfAlgebra

section TensorProduct

variable {R : Type u} [CommSemiring R] {B C : Type v} [AddCommMonoid B] [Module R B] [Coalgebra R B]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  {𝒲₁ : ObjectProperty (FGComoduleCat.{u, v, max u v} R B)}
  {𝒲₂ : ObjectProperty (FGComoduleCat.{u, v, max u v} R C)}

/-- **External tensor products over subcoalgebras.** If `𝒲₁` and `𝒲₂` contain the free comodules
over `S₁` and `S₂`, then every class of `B ⊗[R] C`-comodules which is closed under isomorphisms and
contains the external tensor products of the objects of `𝒲₁` with the objects of `𝒲₂` contains the
free comodules over the image of `S₁ ⊗ S₂`. -/
theorem ContainsFreeComodulesOver.externalTensor {S₁ : Submodule R B} {S₂ : Submodule R C}
    (h₁ : 𝒲₁.ContainsFreeComodulesOver S₁) (h₂ : 𝒲₂.ContainsFreeComodulesOver S₂)
    {𝒲 : ObjectProperty (FGComoduleCat.{u, v, max u v} R (B ⊗[R] C))}
    [𝒲.IsClosedUnderIsomorphisms]
    (h : ∀ M N, 𝒲₁ M → 𝒲₂ N → 𝒲 (FGComoduleCat.externalTensor R B C M N)) :
    𝒲.ContainsFreeComodulesOver (LinearMap.range (TensorProduct.mapIncl S₁ S₂)) := by
  obtain ⟨D, _, _, _, _, _, i, r, hr, hi, hD⟩ := h₁
  obtain ⟨E, _, _, _, _, _, j, s, hs, hj, hE⟩ := h₂
  -- `(D^* ⊗ R^n) ⊠ (E^* ⊗ R)` is `(D ⊗ E)^* ⊗ R^n`.
  let e (n : ℕ) : (Fin n → R) ⊗[R] (Fin 1 → R) ≃ₗ[R] (Fin n → R) :=
    (LinearEquiv.funUnique (Fin 1) R R).lTensor _ ≪≫ₗ TensorProduct.rid R _
  refine ⟨D ⊗[R] E, _, _, _, inferInstance, inferInstance, Coalgebra.TensorProduct.map i j,
    TensorProduct.AlgebraTensorModule.map r s, Coalgebra.TensorProduct.leftInverse_map hr hs,
    ?_, fun n ↦ 𝒲.prop_of_iso
      ((i.corestrictExternalTensorIso j _ _).symm ≪≫
        (corestrict _).mapIso (externalTensorFreeIso R D E _ _ ≪≫ freeIsoOfLinearEquiv R _ (e n)))
      (h _ _ (hD n) (hE 1))⟩
  rw [CoalgHom.toLinearMap_eq_ofClass, Coalgebra.TensorProduct.map_toLinearMap,
    TensorProduct.AlgebraTensorModule.map_eq, TensorProduct.mapIncl]
  exact le_antisymm
    (TensorProduct.range_map_mono (by rw [S₁.range_subtype]; exact hi.le)
      (by rw [S₂.range_subtype]; exact hj.le))
    (TensorProduct.range_map_mono (by rw [S₁.range_subtype]; exact hi.ge)
      (by rw [S₂.range_subtype]; exact hj.ge))

/-- **External tensor products.** If `𝒲₁` and `𝒲₂` contain enough free comodules, then so does every
class of `B ⊗[R] C`-comodules which is closed under isomorphisms and contains the external tensor
products of the objects of `𝒲₁` with the objects of `𝒲₂`. -/
theorem ContainsEnoughFreeComodules.externalTensor (h₁ : 𝒲₁.ContainsEnoughFreeComodules)
    (h₂ : 𝒲₂.ContainsEnoughFreeComodules)
    {𝒲 : ObjectProperty (FGComoduleCat.{u, v, max u v} R (B ⊗[R] C))}
    [𝒲.IsClosedUnderIsomorphisms]
    (h : ∀ M N, 𝒲₁ M → 𝒲₂ N → 𝒲 (FGComoduleCat.externalTensor R B C M N)) :
    𝒲.ContainsEnoughFreeComodules := by
  rw [containsEnoughFreeComodules_iff_exists_containsFreeComodulesOver] at h₁ h₂ ⊢
  intro N hN
  obtain ⟨M₁, M₂, hM₁, hM₂, hM⟩ := hN.exists_fg_forall_le_range_map
  obtain ⟨S₁, hS₁, h₁⟩ := h₁ M₁ hM₁
  obtain ⟨S₂, hS₂, h₂⟩ := h₂ M₂ hM₂
  exact ⟨_, hM _ _ (hS₁.trans_eq S₁.range_subtype.symm) (hS₂.trans_eq S₂.range_subtype.symm),
    h₁.externalTensor h₂ h⟩

end TensorProduct

section BaseChange

variable {R : Type u} [CommSemiring R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
  {𝒲 : ObjectProperty (FGComoduleCat.{u, v, max u v} R C)}

/-- **Extension of scalars.** If `𝒲` contains enough free comodules, then so does every class of
`A ⊗[R] C`-comodules which is closed under isomorphisms and contains the extensions of scalars of
the objects of `𝒲`. -/
theorem ContainsEnoughFreeComodules.baseChange (h : 𝒲.ContainsEnoughFreeComodules)
    {A : Type (max u x)} [CommSemiring A] [Algebra R A]
    {𝒲' : ObjectProperty (FGComoduleCat.{max u x, max u v x, max u v x} A (A ⊗[R] C))}
    [𝒲'.IsClosedUnderIsomorphisms]
    (h' : ∀ M, 𝒲 M → 𝒲' ((FGComoduleCat.baseChange.{u, v, max u v, max u x} R C A).obj M)) :
    𝒲'.ContainsEnoughFreeComodules := fun N hN ↦ by
  obtain ⟨M, hM, hNM⟩ := hN.exists_fg_forall_le_range_baseChange
  obtain ⟨D, _, _, _, _, _, i, r, hr, hi, hD⟩ := h M hM
  refine ⟨A ⊗[R] D, _, _, _, inferInstance, inferInstance, Coalgebra.TensorProduct.map (.id A A) i,
    TensorProduct.AlgebraTensorModule.map .id r,
    Coalgebra.TensorProduct.leftInverse_map (fun _ ↦ rfl) hr, ?_,
    fun n ↦ 𝒲'.prop_of_iso ?_ (h' _ (hD n))⟩
  · rw [CoalgHom.toLinearMap_eq_ofClass, Coalgebra.TensorProduct.map_toLinearMap]
    exact hNM _ hi
  exact (corestrictCompBaseChangeIso A i).app _ ≪≫
    (corestrict (Coalgebra.TensorProduct.map (.id A A) i)).mapIso
      (baseChangeFreeIso R D (Fin n → R) A ≪≫
        freeIsoOfLinearEquiv A (A ⊗[R] D) (TensorProduct.piScalarRight R A A (Fin n)))

end BaseChange

section Resolution

variable {R : Type u} [CommRing R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
  {𝒲 : ObjectProperty (FGComoduleCat.{u, v, max u v} R C)}

/-- **Resolutions with bounded matrix coefficients.** If `𝒲` contains enough free comodules, then
every comodule `V` on a finite projective module has a left resolution by objects of `𝒲` on finite
projective modules, such that the matrix coefficients of all terms lie in one finitely generated
submodule `E` of `C`. By `DiagonalizableGroup.exists_finset_forall_weightSpace_eq_bot`, only
finitely many weights then occur in the resolution, for every coalgebra map from `C` to a monoid
algebra. -/
theorem ContainsEnoughFreeComodules.exists_isLeftResolution (h : 𝒲.ContainsEnoughFreeComodules)
    (V : FGComoduleCat.{u, v, max u v} R C) (hV : FGComoduleCat.isProjective R C V) :
    ∃ (K : ChainComplex (FGComoduleCat.{u, v, max u v} R C) ℕ) (ε : K.X 0 ⟶ V),
      IsLeftResolution ε ∧ (∀ n, 𝒲 (K.X n) ∧ FGComoduleCat.isProjective R C (K.X n)) ∧
        ∃ E : Submodule R C, E.FG ∧ ∀ (n : ℕ) (φ : Module.Dual R (K.X n)) (x : K.X n),
          Comodule.matrixCoefficient (C := C) φ x ∈ E := by
  obtain ⟨N, hN, hVN⟩ :=
    (Comodule.coact (R := R) (C := C) (M := V)).exists_fg_forall_mem_range_lTensor
  obtain ⟨D, _, _, _, _, _, i, r, hr, hi, hD⟩ := h N hN
  -- The comodule `V` comes from a comodule `W` over `D`.
  obtain ⟨W, ⟨e⟩⟩ := i.exists_corestrict_iso_of_leftInverse hr V fun v ↦
    TensorProduct.range_map_mono le_rfl (N.range_subtype.trans_le hi) (hVN v)
  obtain ⟨K, ε, hε, hK⟩ := i.exists_isLeftResolution_corestrict
    (𝒲 := 𝒲.inverseImage (corestrict i)) (fun X _ ↦ by
      obtain ⟨n, p, hp⟩ := exists_free_surjective X
      exact ⟨_, ⟨isProjective_free R D _, hD n⟩, p, hp⟩) e hV
  -- The `n`-th term of the corestricted complex is the corestriction of `K.X n`.
  refine ⟨_, ε, hε, fun n ↦ ⟨(hK n).2, (i.isProjective_corestrict_obj_iff _).mpr (hK n).1⟩,
    LinearMap.range i.toLinearMap, ?_, fun n φ x ↦ ?_⟩
  · exact Module.Finite.iff_fg.mp inferInstance
  · exact i.matrixCoefficient_corestrict_mem_range (K.X n) φ x

end Resolution

end CategoryTheory.ObjectProperty
