/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.Morphisms.RamificationIdx.Basic
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Flat
import TauCeti.RingTheory.Localization.AtPrime.BaseChange
import TauCeti.RingTheory.Localization.AtPrime.Basic
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Flat

/-!
# Local rings of a base change along a field extension

Let `K'/K` be a field extension, algebraic or not, `X` a scheme over `K` and `X' = X ×_K Spec K'`
its base change, given by a cartesian square along `Spec K' ⟶ Spec K` with projection
`π : X' ⟶ X`. Let `x'` be a point of `X'` over `x = π x'`, and suppose that `κ(x)` is algebraic
over `K` and `K' ⊗[K] κ(x)` is reduced, as happens when `κ(x)` is a separable algebraic extension
of `K`, for instance at a closed point of a curve with separable residue field. Then the maximal
ideal of `𝒪_{X, x}` generates that of `𝒪_{X', x'}`
(`CategoryTheory.IsPullback.map_maximalIdeal_stalkMap_eq_of_field`). Since `π` is flat, this
gives the local comparisons at `x'`:

* if `𝒪_{X, x}` is regular and `𝒪_{X', x'}` is Noetherian, then `𝒪_{X', x'}` is regular
  (`CategoryTheory.IsPullback.isRegularLocalRing_stalk_of_field`);
* if `𝒪_{X, x}` is a discrete valuation ring and `𝒪_{X', x'}` is Noetherian, then `𝒪_{X', x'}`
  is a discrete valuation ring in which a uniformizer at `x` stays a uniformizer
  (`CategoryTheory.IsPullback.exists_isDiscreteValuationRing_stalk_of_field`);
* if `𝒪_{X, x}` and `𝒪_{X', x'}` are both discrete valuation rings, orders of vanishing are
  preserved: `ord_{x'}(π^* f) = ord_x(f)` (`CategoryTheory.IsPullback.addVal_stalkMap_of_field`);
* `π` has ramification index one at `x'`, with no condition on the local rings
  (`CategoryTheory.IsPullback.ramificationIdxAt_eq_one_of_field`).

For a morphism `f : X ⟶ Y` over `K` and a morphism `f' : X' ⟶ Y'` of base changes lying over it,
the residue hypotheses at `x` imply those at `f x`. Thus maximal-ideal generation at `x'` and
at `f' x'` shows that `f'` has the same ramification index at `x'` as `f` at `x`, with no
flatness assumption on `f'`
(`CategoryTheory.IsPullback.ramificationIdxAt_eq_of_field`). The residue comparison, that
`κ(x')` is a quotient of `κ(x) ⊗[K] K'` when `κ(x)` is algebraic over `K`, is
`AlgebraicGeometry.Scheme.Pullback.ofPointTensor_surjective` in
`TauCeti.AlgebraicGeometry.Pullback.Carrier`.

The reducedness hypothesis cannot be dropped in general. Over an imperfect `K` of characteristic
`ℓ`, with `a ∈ K` not an `ℓ`-th power, the closed point `t ^ ℓ = a` of the affine line has local
ring a discrete valuation ring with uniformizer `t ^ ℓ - a`, but over `K' = K(a ^ (1 / ℓ))`, where
`K' ⊗[K] κ(x) = K'[t] ⧸ (t - a ^ (1 / ℓ)) ^ ℓ` is not reduced, that function becomes
`(t - a ^ (1 / ℓ)) ^ ℓ`, of order `ℓ` at the unique point above.

The proof works on an affine open `U` around `x`: affine base change identifies `Γ(X', π⁻¹ U)` with
`Γ(X, U) ⊗[K] K'`, and the ring-theoretic statement is
`Ideal.map_maximalIdeal_localRingHom_eq_of_isPushout`. It is moved from the affine charts to the
local rings by `AlgebraicGeometry.Scheme.Hom.map_maximalIdeal_stalkMap_eq_of_appLE`, which holds
for any morphism of schemes.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry IsLocalRing
open scoped TensorProduct

universe u

namespace CategoryTheory.IsPullback

variable {K K' : Type u} [Field K] [Field K'] [Algebra K K']
  {X X' : Scheme.{u}} [X.Over (Spec (.of K))] [X'.Over (Spec (.of K'))] {π : X' ⟶ X}
  (hX : IsPullback π (X' ↘ Spec (.of K')) (X ↘ Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K K'))))

include hX in
/-- **Maximal-ideal generation after extending the constants.** Let `X' = X ×_K Spec K'` be
the base change of a scheme over `K` along a field extension, algebraic or not, with projection
`π`. At a point `x'` whose image `x = π x'` has residue field algebraic over `K` with
`K' ⊗[K] κ(x)` reduced, for instance separable over `K`, the maximal ideal of `𝒪_{X, x}`
generates the maximal ideal of `𝒪_{X', x'}`. -/
theorem map_maximalIdeal_stalkMap_eq_of_field (x' : X')
    [Algebra.IsAlgebraic K (X.residueField (π x'))]
    [IsReduced (K' ⊗[K] X.residueField (π x'))] :
    (maximalIdeal (X.presheaf.stalk (π x'))).map (π.stalkMap x').hom =
      maximalIdeal (X'.presheaf.stalk x') := by
  -- an affine open `U` around `π x'`, and its preimage, an affine open around `x'`
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (π x'))
  have : IsAffineHom π := MorphismProperty.of_isPullback hX.flip inferInstance
  have hV : IsAffineOpen (π ⁻¹ᵁ U) := hU.preimage π
  have hx' : x' ∈ π ⁻¹ᵁ U := hxU
  -- affine base change: `Γ(X', π⁻¹ U) = Γ(X, U) ⊗[K] K'`
  let : Algebra K Γ(X, U) := X.algebraOfOver K U
  let : Algebra K' Γ(X', π ⁻¹ᵁ U) := X'.algebraOfOver K' (π ⁻¹ᵁ U)
  let : Algebra Γ(X, U) Γ(X', π ⁻¹ᵁ U) := (π.app U).hom.toAlgebra
  let : Algebra K Γ(X', π ⁻¹ᵁ U) :=
    ((π.app U).hom.comp (algebraMap K Γ(X, U))).toAlgebra
  have : IsScalarTower K Γ(X, U) Γ(X', π ⁻¹ᵁ U) :=
    .of_algebraMap_eq' (RingHom.algebraMap_toAlgebra _)
  have : IsScalarTower K K' Γ(X', π ⁻¹ᵁ U) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app π U hX.toCommSq
  have : Algebra.IsPushout K Γ(X, U) K' Γ(X', π ⁻¹ᵁ U) :=
    (Scheme.algebraIsPushout_baseRingToStructurePresheaf_of_isAffineOpen hX hU).symm
  -- the primes of `π x'` and `x'` in these charts
  let p : Ideal Γ(X, U) := (hU.primeIdealOf ⟨π x', hxU⟩).asIdeal
  let q : Ideal Γ(X', π ⁻¹ᵁ U) := (hV.primeIdealOf ⟨x', hx'⟩).asIdeal
  have hqp : p = q.comap (algebraMap Γ(X, U) Γ(X', π ⁻¹ᵁ U)) := by
    simpa only [Scheme.Hom.appLE_eq_app, RingHom.algebraMap_toAlgebra,
      PrimeSpectrum.comap_asIdeal] using
      congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU (π ⁻¹ᵁ U) hV le_rfl hx').asIdeal).symm
  -- `Γ(X, U) ⧸ p` embeds in `κ(π x')` as a `K`-algebra
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨π x', hxU⟩
  have := X.isScalarTower_base_section_stalk K (⟨π x', hxU⟩ : U)
  have := hU.isLocalization_stalk ⟨π x', hxU⟩
  have hres : ∀ b ∈ p, ((residue (X.presheaf.stalk (π x'))).comp
      (algebraMap Γ(X, U) (X.presheaf.stalk (π x')))) b = 0 := fun b hb ↦
    (residue_eq_zero_iff _).mpr
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk (π x')) p b).mpr hb)
  let f : (Γ(X, U) ⧸ p) →ₐ[K] X.residueField (π x') :=
    Ideal.Quotient.liftₐ p ((IsScalarTower.toAlgHom K (X.presheaf.stalk (π x'))
      (X.residueField (π x'))).comp (IsScalarTower.toAlgHom K Γ(X, U) _)) hres
  have hf : Function.Injective f :=
    IsLocalization.AtPrime.quotient_lift_residue_injective p hres
  have : Algebra.IsAlgebraic K (Γ(X, U) ⧸ p) := .of_injective f hf
  have : IsReduced (K' ⊗[K] (Γ(X, U) ⧸ p)) :=
    isReduced_of_injective (Algebra.TensorProduct.map (AlgHom.id K K') f)
      (Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hf)
  apply π.map_maximalIdeal_stalkMap_eq_of_appLE hU hV le_rfl hx'
  simpa only [Scheme.Hom.appLE_eq_app, RingHom.algebraMap_toAlgebra] using
    (Ideal.map_maximalIdeal_localRingHom_eq_of_isPushout (K := K) K' p q hqp)

include hX in
/-- **Regularity ascends along an extension of the constants at a separable point.** If
`𝒪_{X, x}` is a regular local ring at `x = π x'`, where `κ(x)` is algebraic over `K` with
`K' ⊗[K] κ(x)` reduced, and `𝒪_{X', x'}` is Noetherian, then `𝒪_{X', x'}` is a regular local
ring. -/
theorem isRegularLocalRing_stalk_of_field (x' : X')
    [Algebra.IsAlgebraic K (X.residueField (π x'))]
    [IsReduced (K' ⊗[K] X.residueField (π x'))]
    [IsRegularLocalRing (X.presheaf.stalk (π x'))] [IsNoetherianRing (X'.presheaf.stalk x')] :
    IsRegularLocalRing (X'.presheaf.stalk x') := by
  have : Flat π := MorphismProperty.of_isPullback hX.flip inferInstance
  let := (π.stalkMap x').hom.toAlgebra
  have : Module.Flat (X.presheaf.stalk (π x')) (X'.presheaf.stalk x') := Flat.stalkMap π x'
  exact TauCeti.IsRegularLocalRing.of_flat_of_map_maximalIdeal_eq
    (map_maximalIdeal_stalkMap_eq_of_field hX x')

include hX in
/-- **Discrete valuation rings ascend along an extension of the constants at a separable point.** If
`𝒪_{X, x}` is a discrete valuation ring at `x = π x'`, where `κ(x)` is algebraic over `K` with
`K' ⊗[K] κ(x)` reduced, and `𝒪_{X', x'}` is Noetherian, then `𝒪_{X', x'}` is a discrete
valuation ring in which every uniformizer at `x` remains a uniformizer. -/
theorem exists_isDiscreteValuationRing_stalk_of_field (x' : X')
    [Algebra.IsAlgebraic K (X.residueField (π x'))]
    [IsReduced (K' ⊗[K] X.residueField (π x'))]
    [IsDomain (X.presheaf.stalk (π x'))] [IsDiscreteValuationRing (X.presheaf.stalk (π x'))]
    [IsNoetherianRing (X'.presheaf.stalk x')] :
    ∃ (_ : IsDomain (X'.presheaf.stalk x')) (_ : IsDiscreteValuationRing (X'.presheaf.stalk x')),
      ∀ ϖ : X.presheaf.stalk (π x'), Irreducible ϖ → Irreducible ((π.stalkMap x').hom ϖ) := by
  have : Flat π := MorphismProperty.of_isPullback hX.flip inferInstance
  let := (π.stalkMap x').hom.toAlgebra
  have : Module.Flat (X.presheaf.stalk (π x')) (X'.presheaf.stalk x') := Flat.stalkMap π x'
  have h := map_maximalIdeal_stalkMap_eq_of_field hX x'
  have : IsRegularLocalRing (X'.presheaf.stalk x') :=
    TauCeti.IsRegularLocalRing.of_flat_of_map_maximalIdeal_eq h
  have : IsDiscreteValuationRing (X'.presheaf.stalk x') :=
    TauCeti.IsDiscreteValuationRing.of_flat_of_map_maximalIdeal_eq h
  exact ⟨inferInstance, inferInstance,
    fun _ hϖ ↦
      TauCeti.IsDiscreteValuationRing.irreducible_algebraMap_of_map_maximalIdeal_eq h hϖ⟩

include hX in
/-- **Orders of vanishing are unchanged by extending the constants at a separable point.** If the
local rings at `x = π x'` and at `x'` are discrete valuation rings, where `κ(x)` is algebraic over
`K` with `K' ⊗[K] κ(x)` reduced, then the order at `x'` of the pullback of a germ at `x` is its
order at `x`. -/
theorem addVal_stalkMap_of_field (x' : X')
    [Algebra.IsAlgebraic K (X.residueField (π x'))]
    [IsReduced (K' ⊗[K] X.residueField (π x'))]
    [IsDomain (X.presheaf.stalk (π x'))] [IsDiscreteValuationRing (X.presheaf.stalk (π x'))]
    [IsDomain (X'.presheaf.stalk x')] [IsDiscreteValuationRing (X'.presheaf.stalk x')]
    (g : X.presheaf.stalk (π x')) :
    IsDiscreteValuationRing.addVal (X'.presheaf.stalk x') ((π.stalkMap x').hom g) =
      IsDiscreteValuationRing.addVal (X.presheaf.stalk (π x')) g := by
  let := (π.stalkMap x').hom.toAlgebra
  exact TauCeti.IsDiscreteValuationRing.addVal_algebraMap_of_map_maximalIdeal_eq
    (map_maximalIdeal_stalkMap_eq_of_field hX x') g

include hX in
/-- **Ramification index one after extending the constants.** If `κ(x)` is algebraic over `K` at
`x = π x'`, with `K' ⊗[K] κ(x)` reduced, then `π` has ramification index one at `x'`: the maximal
ideal of `𝒪_{X, x}` generates that of `𝒪_{X', x'}`, so the length of the fibre ring
`𝒪_{X', x'} ⧸ 𝔪_x 𝒪_{X', x'}` is one. -/
theorem ramificationIdxAt_eq_one_of_field (x' : X')
    [Algebra.IsAlgebraic K (X.residueField (π x'))]
    [IsReduced (K' ⊗[K] X.residueField (π x'))] :
    π.ramificationIdxAt x' = 1 :=
  π.ramificationIdxAt_eq_one_of_map_maximalIdeal_eq x'
    (hX.map_maximalIdeal_stalkMap_eq_of_field x')

include hX in
/-- **Ramification indices are unchanged by extending the constants at separable points.** Let
`f : X ⟶ Y` be a morphism over `K` and `f' : X' ⟶ Y'` a morphism between their base changes
to `K'` lying over it. At a point `x'` of `X'`, suppose that `κ(x)` is algebraic over `K` with
`K' ⊗[K] κ(x)` reduced, where `x = π x'`. Then `f'` has the same ramification index at `x'`
as `f` at `x`. -/
theorem ramificationIdxAt_eq_of_field {Y Y' : Scheme.{u}} [Y.Over (Spec (.of K))]
    [Y'.Over (Spec (.of K'))] {πY : Y' ⟶ Y}
    (hY : IsPullback πY (Y' ↘ Spec (.of K')) (Y ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K K'))))
    {f : X ⟶ Y} [f.IsOver (Spec (.of K))] {f' : X' ⟶ Y'} (hf : f' ≫ πY = π ≫ f) (x' : X')
    [Algebra.IsAlgebraic K (X.residueField (π x'))]
    [IsReduced (K' ⊗[K] X.residueField (π x'))] :
    f'.ramificationIdxAt x' = f.ramificationIdxAt (π x') := by
  let g : Y.residueField (f (π x')) →ₐ[K] X.residueField (π x') :=
    { (f.residueFieldMap (π x')).hom with
      commutes' := f.residueFieldMap_algebraMap K (π x') }
  have : Algebra.IsAlgebraic K (Y.residueField (f (π x'))) := .of_injective g g.injective
  have : IsReduced (K' ⊗[K] Y.residueField (f (π x'))) :=
    isReduced_of_injective (Algebra.TensorProduct.map (AlgHom.id K K') g)
      (Module.Flat.lTensor_preserves_injective_linearMap g.toLinearMap g.injective)
  have hy : πY (f' x') = f (π x') := by
    simpa only [Scheme.Hom.comp_apply] using congrArg (fun g : X' ⟶ Y ↦ g x') hf
  have : Algebra.IsAlgebraic K (Y.residueField (πY (f' x'))) := hy.symm ▸ inferInstance
  have : IsReduced (K' ⊗[K] Y.residueField (πY (f' x'))) := hy.symm ▸ inferInstance
  have : Flat π := MorphismProperty.of_isPullback hX.flip inferInstance
  have h := f'.ramificationIdxAt_comp_of_map_maximalIdeal_eq πY x'
    (hY.map_maximalIdeal_stalkMap_eq_of_field (f' x'))
  rw [hf, π.ramificationIdxAt_comp f x', hX.ramificationIdxAt_eq_one_of_field x', one_mul] at h
  exact h.symm

end CategoryTheory.IsPullback
