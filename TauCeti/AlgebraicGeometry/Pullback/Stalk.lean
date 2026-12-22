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
import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange
import TauCeti.RingTheory.DiscreteValuationRing.Flat
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Basic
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
(`TauCeti.AlgebraicGeometry.map_maximalIdeal_stalkMap_eq_of_isPullback`). Since `π` is flat, this
gives the local comparisons at `x'`:

* if `𝒪_{X, x}` is regular and `𝒪_{X', x'}` is Noetherian, then `𝒪_{X', x'}` is regular
  (`TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_isPullback`);
* if `𝒪_{X, x}` is a discrete valuation ring and `𝒪_{X', x'}` is Noetherian, then `𝒪_{X', x'}`
  is a discrete valuation ring in which a uniformizer at `x` stays a uniformizer
  (`TauCeti.AlgebraicGeometry.exists_isDiscreteValuationRing_stalk_of_isPullback`);
* orders of vanishing are preserved: `ord_{x'}(π^* f) = ord_x(f)`
  (`TauCeti.AlgebraicGeometry.addVal_stalkMap_of_isPullback`), so `π` has ramification index one
  at `x'` (`TauCeti.AlgebraicGeometry.ramificationIdxAt_eq_one_of_isPullback`).

For a morphism `f : X ⟶ Y` and a morphism `f' : X' ⟶ Y'` of base changes lying over it, flat
at `x'`, the multiplicativity of ramification indices then shows that `f'` has the same
ramification index at `x'` as `f` at `x`
(`TauCeti.AlgebraicGeometry.ramificationIdxAt_eq_of_isPullback`). The residue comparison, that
`κ(x')` is a quotient of `κ(x) ⊗[K] K'` when `κ(x)` is algebraic over `K`, is
`AlgebraicGeometry.Scheme.Pullback.ofPointTensor_surjective` in
`TauCeti.AlgebraicGeometry.Pullback.Carrier`.

The separability hypothesis cannot be dropped. Over an imperfect `K` of characteristic `ℓ`, with
`a ∈ K` not an `ℓ`-th power, the closed point `t ^ ℓ = a` of the affine line has local ring a
discrete valuation ring with uniformizer `t ^ ℓ - a`, but over `K' = K(a ^ (1 / ℓ))` that function
becomes `(t - a ^ (1 / ℓ)) ^ ℓ`, of order `ℓ` at the unique point above.

The proof works on an affine open `U` around `x`: flat base change identifies `Γ(X', π⁻¹ U)` with
`Γ(X, U) ⊗[K] K'`, and the ring-theoretic statement is
`Ideal.map_maximalIdeal_localRingHom_eq_of_isPushout`. It is moved from the affine charts to the
local rings by `TauCeti.AlgebraicGeometry.map_maximalIdeal_stalkMap_eq_of_appLE`, which holds for
any morphism of schemes.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry IsLocalRing
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry

/-- The image of the maximal ideal of `𝒪_{Y, f x}` under the stalk map of a morphism `f` generates
the maximal ideal of `𝒪_{X, x}` as soon as the image of the source maximal ideal generates the
target maximal ideal for the localized map of sections over affine opens `V ∋ x` and `U ∋ f x`
with `V ≤ f⁻¹ U`, at the primes of `x` and `f x`. -/
theorem map_maximalIdeal_stalkMap_eq_of_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) {x : X}
    (hx : x ∈ V)
    (h : (maximalIdeal (Localization.AtPrime (hU.primeIdealOf ⟨f x, hVU hx⟩).asIdeal)).map
        (Localization.localRingHom _ (hV.primeIdealOf ⟨x, hx⟩).asIdeal (f.appLE U V hVU).hom
          congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hx).asIdeal).symm) =
      maximalIdeal (Localization.AtPrime (hV.primeIdealOf ⟨x, hx⟩).asIdeal)) :
    (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom =
      maximalIdeal (X.presheaf.stalk x) := by
  let e := IsAffineOpen.arrowStalkMapIso f U hU V hV hVU hx
  let eL : Y.presheaf.stalk (f x) ≃+*
      Localization.AtPrime (hU.primeIdealOf ⟨f x, hVU hx⟩).asIdeal :=
    (Arrow.leftFunc.mapIso e).commRingCatIsoToRingEquiv
  let eR : X.presheaf.stalk x ≃+* Localization.AtPrime (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    (Arrow.rightFunc.mapIso e).commRingCatIsoToRingEquiv
  refine RingHom.map_maximalIdeal_eq_of_comm _ _ eL eR ?_ h
  have hw := CommRingCat.hom_ext_iff.mp e.hom.w
  simp only [Arrow.mk_hom, CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hw
  exact hw.symm

variable {K K' : Type u} [Field K] [Field K'] [Algebra K K']
  {X X' : Scheme.{u}} [X.Over (Spec (.of K))] [X'.Over (Spec (.of K'))] {π : X' ⟶ X}
  (hX : IsPullback π (X' ↘ Spec (.of K')) (X ↘ Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K K'))))

include hX in
/-- The projection of a base change along a field extension is flat. -/
theorem flat_of_isPullback : Flat π :=
  MorphismProperty.of_isPullback hX.flip inferInstance

include hX in
/-- **Maximal-ideal generation after extending the constants.** Let `X' = X ×_K Spec K'` be
the base change of a scheme over `K` along a field extension, algebraic or not, with projection
`π`. At a point `x'` whose image `x = π x'` has residue field algebraic over `K` with
`K' ⊗[K] κ(x)` reduced, for instance separable over `K`, the maximal ideal of `𝒪_{X, x}`
generates the maximal ideal of `𝒪_{X', x'}`. -/
theorem map_maximalIdeal_stalkMap_eq_of_isPullback (x' : X')
    [Algebra.IsAlgebraic K (X.residueField (π x'))]
    [IsReduced (K' ⊗[K] X.residueField (π x'))] :
    (maximalIdeal (X.presheaf.stalk (π x'))).map (π.stalkMap x').hom =
      maximalIdeal (X'.presheaf.stalk x') := by
  -- an affine open `U` around `π x'`, and its preimage, an affine open around `x'`
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (π x')) isOpen_univ
  replace hU : IsAffineOpen U := hU
  have : IsAffineHom π := MorphismProperty.of_isPullback hX.flip inferInstance
  have hV : IsAffineOpen (π ⁻¹ᵁ U) := hU.preimage π
  have hx' : x' ∈ π ⁻¹ᵁ U := hxU
  -- flat base change: `Γ(X', π⁻¹ U) = Γ(X, U) ⊗[K] K'`
  let : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  let : Algebra K' Γ(X', π ⁻¹ᵁ U) :=
    ((X'.baseRingToStructurePresheaf K').app (op (π ⁻¹ᵁ U))).hom.toAlgebra
  let : Algebra Γ(X, U) Γ(X', π ⁻¹ᵁ U) := (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  let : Algebra K Γ(X', π ⁻¹ᵁ U) := ((algebraMap K' _).comp (algebraMap K K')).toAlgebra
  have : IsScalarTower K K' Γ(X', π ⁻¹ᵁ U) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K Γ(X, U) Γ(X', π ⁻¹ᵁ U) := .of_algebraMap_eq fun r ↦
    (Scheme.baseRingToStructurePresheaf_app_comp_appLE_apply hX.w (W := U) le_rfl r).symm
  have : Algebra.IsPushout K Γ(X, U) K' Γ(X', π ⁻¹ᵁ U) :=
    CommRingCat.isPushout_iff_isPushout.mp
      (isPushout_baseRingToStructurePresheaf_app_of_flat hX hU.isCompact hU.isQuasiSeparated rfl)
  -- the primes of `π x'` and `x'` in these charts
  let p : Ideal Γ(X, U) := (hU.primeIdealOf ⟨π x', hxU⟩).asIdeal
  let q : Ideal Γ(X', π ⁻¹ᵁ U) := (hV.primeIdealOf ⟨x', hx'⟩).asIdeal
  have hqp : p = q.comap (algebraMap Γ(X, U) Γ(X', π ⁻¹ᵁ U)) :=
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
  exact map_maximalIdeal_stalkMap_eq_of_appLE π hU hV le_rfl hx'
    (Ideal.map_maximalIdeal_localRingHom_eq_of_isPushout (K := K) K' p q hqp)

include hX in
/-- **Regularity ascends along a separable extension of the constants.** If `𝒪_{X, x}` is a
regular local ring at `x = π x'`, where `κ(x)` is algebraic over `K` with `K' ⊗[K] κ(x)` reduced,
and `𝒪_{X', x'}` is Noetherian, then `𝒪_{X', x'}` is a regular local ring. -/
theorem isRegularLocalRing_stalk_of_isPullback (x' : X')
    [Algebra.IsAlgebraic K (X.residueField (π x'))]
    [IsReduced (K' ⊗[K] X.residueField (π x'))]
    [IsRegularLocalRing (X.presheaf.stalk (π x'))] [IsNoetherianRing (X'.presheaf.stalk x')] :
    IsRegularLocalRing (X'.presheaf.stalk x') := by
  have := flat_of_isPullback hX
  let := (π.stalkMap x').hom.toAlgebra
  have : Module.Flat (X.presheaf.stalk (π x')) (X'.presheaf.stalk x') := Flat.stalkMap π x'
  exact IsRegularLocalRing.of_flat_of_map_maximalIdeal_eq
    (map_maximalIdeal_stalkMap_eq_of_isPullback hX x')

include hX in
/-- **Discrete valuation rings ascend along a separable extension of the constants.** If
`𝒪_{X, x}` is a discrete valuation ring at `x = π x'`, where `κ(x)` is algebraic over `K` with
`K' ⊗[K] κ(x)` reduced, and `𝒪_{X', x'}` is Noetherian, then `𝒪_{X', x'}` is a discrete
valuation ring in which every uniformizer at `x` remains a uniformizer. -/
theorem exists_isDiscreteValuationRing_stalk_of_isPullback (x' : X')
    [Algebra.IsAlgebraic K (X.residueField (π x'))]
    [IsReduced (K' ⊗[K] X.residueField (π x'))]
    [IsDomain (X.presheaf.stalk (π x'))] [IsDiscreteValuationRing (X.presheaf.stalk (π x'))]
    [IsNoetherianRing (X'.presheaf.stalk x')] :
    ∃ (_ : IsDomain (X'.presheaf.stalk x')) (_ : IsDiscreteValuationRing (X'.presheaf.stalk x')),
      ∀ ϖ : X.presheaf.stalk (π x'), Irreducible ϖ → Irreducible ((π.stalkMap x').hom ϖ) := by
  have := flat_of_isPullback hX
  let := (π.stalkMap x').hom.toAlgebra
  have : Module.Flat (X.presheaf.stalk (π x')) (X'.presheaf.stalk x') := Flat.stalkMap π x'
  have h := map_maximalIdeal_stalkMap_eq_of_isPullback hX x'
  have : IsRegularLocalRing (X'.presheaf.stalk x') :=
    IsRegularLocalRing.of_flat_of_map_maximalIdeal_eq h
  have : IsDiscreteValuationRing (X'.presheaf.stalk x') :=
    IsDiscreteValuationRing.of_flat_of_map_maximalIdeal_eq h
  exact ⟨inferInstance, inferInstance,
    fun _ hϖ ↦ IsDiscreteValuationRing.irreducible_algebraMap_of_map_maximalIdeal_eq h hϖ⟩

include hX in
/-- **Orders of vanishing are unchanged by a separable extension of the constants.** If the local
rings at `x = π x'` and at `x'` are discrete valuation rings, where `κ(x)` is algebraic over `K`
with `K' ⊗[K] κ(x)` reduced, then the order at `x'` of the pullback of a germ at `x` is its order
at `x`. -/
theorem addVal_stalkMap_of_isPullback (x' : X')
    [Algebra.IsAlgebraic K (X.residueField (π x'))]
    [IsReduced (K' ⊗[K] X.residueField (π x'))]
    [IsDomain (X.presheaf.stalk (π x'))] [IsDiscreteValuationRing (X.presheaf.stalk (π x'))]
    [IsDomain (X'.presheaf.stalk x')] [IsDiscreteValuationRing (X'.presheaf.stalk x')]
    (g : X.presheaf.stalk (π x')) :
    IsDiscreteValuationRing.addVal (X'.presheaf.stalk x') ((π.stalkMap x').hom g) =
      IsDiscreteValuationRing.addVal (X.presheaf.stalk (π x')) g := by
  let := (π.stalkMap x').hom.toAlgebra
  exact IsDiscreteValuationRing.addVal_algebraMap_of_map_maximalIdeal_eq
    (map_maximalIdeal_stalkMap_eq_of_isPullback hX x') g

include hX in
/-- **Ramification index one after extending the constants.** If the local ring at `x = π x'` is
a discrete valuation ring, where `κ(x)` is algebraic over `K` with `K' ⊗[K] κ(x)` reduced, and
`𝒪_{X', x'}` is Noetherian, then `π` has ramification index one at `x'`. -/
theorem ramificationIdxAt_eq_one_of_isPullback (x' : X')
    [Algebra.IsAlgebraic K (X.residueField (π x'))]
    [IsReduced (K' ⊗[K] X.residueField (π x'))]
    [IsDomain (X.presheaf.stalk (π x'))] [IsDiscreteValuationRing (X.presheaf.stalk (π x'))]
    [IsNoetherianRing (X'.presheaf.stalk x')] :
    π.ramificationIdxAt x' = 1 := by
  obtain ⟨_, _, -⟩ := exists_isDiscreteValuationRing_stalk_of_isPullback hX x'
  exact π.ramificationIdxAt_eq_of_map_maximalIdeal_eq_pow x' <| by
    rw [pow_one, map_maximalIdeal_stalkMap_eq_of_isPullback hX x']

include hX in
/-- **Ramification indices are unchanged by a separable extension of the constants.** Let
`f : X ⟶ Y` be a morphism between schemes over `K` and `f' : X' ⟶ Y'` a morphism between their base
changes to `K'` lying over it. At a point `x'` of `X'` where `f'` is flat, suppose that the local
rings at `x = π x'` and at `y = π_Y (f' x')` are discrete valuation rings, that `κ(x)` and `κ(y)`
are algebraic over `K` with `K' ⊗[K] κ(x)` and `K' ⊗[K] κ(y)` reduced, and that the local rings
at `x'` and `f' x'` are Noetherian. Then `f'` has the same ramification index at `x'` as `f`
at `x`. -/
theorem ramificationIdxAt_eq_of_isPullback {Y Y' : Scheme.{u}} [Y.Over (Spec (.of K))]
    [Y'.Over (Spec (.of K'))] {πY : Y' ⟶ Y}
    (hY : IsPullback πY (Y' ↘ Spec (.of K')) (Y ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K K'))))
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : f' ≫ πY = π ≫ f) (x' : X')
    (hflat : (f'.stalkMap x').hom.Flat)
    [Algebra.IsAlgebraic K (X.residueField (π x'))]
    [IsReduced (K' ⊗[K] X.residueField (π x'))]
    [IsDomain (X.presheaf.stalk (π x'))] [IsDiscreteValuationRing (X.presheaf.stalk (π x'))]
    [IsNoetherianRing (X'.presheaf.stalk x')]
    [Algebra.IsAlgebraic K (Y.residueField (πY (f' x')))]
    [IsReduced (K' ⊗[K] Y.residueField (πY (f' x')))]
    [IsDomain (Y.presheaf.stalk (πY (f' x')))]
    [IsDiscreteValuationRing (Y.presheaf.stalk (πY (f' x')))]
    [IsNoetherianRing (Y'.presheaf.stalk (f' x'))] :
    f'.ramificationIdxAt x' = f.ramificationIdxAt (π x') := by
  have := flat_of_isPullback hX
  have h := f'.ramificationIdxAt_comp_of_flat_stalkMap πY x' hflat
  rw [hf, π.ramificationIdxAt_comp f x', ramificationIdxAt_eq_one_of_isPullback hX x',
    ramificationIdxAt_eq_one_of_isPullback hY (f' x'), one_mul, mul_one] at h
  exact h.symm

end TauCeti.AlgebraicGeometry
