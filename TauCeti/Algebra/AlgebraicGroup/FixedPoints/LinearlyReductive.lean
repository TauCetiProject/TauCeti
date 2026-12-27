/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FixedPoints.Smooth
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.CanonicalMap
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Injective
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Cointegral
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Splitting
import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Reductivity of fixed points with an affine quotient

`isLinearlyReductive_fixedPoints_of_faithfullyFlat` gives linear reductivity of the
fixed subgroup of a family of endomorphisms of a linearly reductive affine group of
finite type over a field. The coordinate algebra must be faithfully flat over the
fixed subgroup's coinvariants, with injective canonical map.

`reductive_identityComponent_fixedPoints_of_faithfullyFlat` gives reductivity of the
identity component under the same quotient hypotheses for a smooth group over an
algebraically closed field and a finite group action of invertible order.

## References

* G. Prasad and J.-K. Yu, *On finite group actions on reductive groups and buildings*,
  Invent. Math. 147 (2002), Theorem 2.1.
* E. Cline, B. Parshall and L. Scott, *Induced modules and affine quotients*,
  Math. Ann. 230 (1977), Proposition 2.1 and Theorem 4.3.
-/

public section

open CategoryTheory TauCeti.Comodule TauCeti.ComoduleCat
open scoped TensorProduct

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u w

variable {k : Type u} [Field k]

/-- For a linearly reductive finite-type affine group over a field, the fixed subgroup
of a family of endomorphisms is linearly reductive if the coordinate algebra is faithfully
flat over the coinvariants of the fixed subgroup and the canonical map is injective. -/
theorem isLinearlyReductive_fixedPoints_of_faithfullyFlat
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {ι : Type w} (f : ι → (H ⟶ H))
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    (hflat : (fixedPointsHopfIdeal f).coinvariants.val.toRingHom.FaithfullyFlat)
    (hcan : Function.Injective (fixedPointsHopfIdeal f).canonicalMap) :
    Coalgebra.IsLinearlyReductive.{u, u, u} k (fixedPoints f) := by
  let I := fixedPointsHopfIdeal f
  let Q := H ⧸ I.toIdeal
  let π := (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal).toCoalgHom
  let : Comodule k H k := Comodule.trivial
  let V := ComoduleCat.of k H k
  let : CategoryTheory.Injective V := injective_of_isLinearlyReductive hH V
  let : (corestrict.{u, u, u, u} π).PreservesInjectiveObjects :=
    I.preservesInjectiveObjects_corestrict hflat hcan
  let : Comodule k Q k := Comodule.Corestrict π
  have hV : CategoryTheory.Injective (ComoduleCat.of k Q k) := by
    simpa only [corestrict_obj] using
      (inferInstance : CategoryTheory.Injective ((corestrict π).obj V))
  have htriv (x : k) : coact (R := k) (C := Q) x = x ⊗ₜ[k] (1 : Q) := by
    simp [π]
  let i := ComoduleCat.ofHom (R := k) (C := Q) (Comodule.Hom.ofFixed
    (fixedSubcomodule_eq_top_iff.mpr htriv) (Algebra.linearMap k Q)
    (fun x ↦ by simp [mem_fixedSubcomodule, instSelf_coact, Algebra.linearMap_apply]))
  have hi (x : k) : i x = algebraMap k Q x := by
    unfold i
    rw [ComoduleCat.ofHom_apply]
    exact Comodule.Hom.ofFixed_apply _ _ _ x
  let : Mono i := ConcreteCategory.mono_of_injective i (by
    intro x y hxy
    rw [hi, hi] at hxy
    simpa only [Bialgebra.counit_algebraMap] using
      congrArg (CoalgebraStruct.counit (R := k) (A := Q)) hxy)
  obtain ⟨r, hr⟩ := CategoryTheory.Injective.factors (𝟙 (ComoduleCat.of k Q k)) i
  have hr1 : r 1 = 1 := by
    have he := congrArg (fun g ↦ g 1) hr
    rw [ComoduleCat.comp_apply, ComoduleCat.id_apply, hi, map_one] at he
    exact he
  have hright : r.toLinearMap.IsRightInvariantIntegral := by
    apply LinearMap.isRightInvariantIntegral_iff.mpr
    intro x
    have eq := r.map_coact_apply x
    rw [instSelf_coact, htriv] at eq
    simpa [LinearMap.rTensor] using congrArg (TensorProduct.lid k Q) eq
  exact Coalgebra.isLinearlyReductive_iff_exists_isLeftCointegral_apply_one_eq_one.mpr
    ⟨r.toLinearMap, LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mp
      (hright.isLeftInvariantIntegral hr1), hr1⟩

/-- For a smooth linearly reductive finite-type affine group over an algebraically closed
field, a finite group action of invertible order has reductive fixed identity component
if the coordinate algebra is faithfully flat over the fixed subgroup's coinvariants and
the canonical map is injective. -/
theorem reductive_identityComponent_fixedPoints_of_faithfullyFlat
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} [IsAlgClosed k]
    (hH : smoothCommHopfAlgProperty k H.obj) (hL : linearlyReductiveCommHopfAlgProperty k H.obj)
    {Θ : Type w} [Group Θ] [_root_.Finite Θ] (ρ : Θ →* Aut H) (hΘ : IsUnit (Nat.card Θ : k))
    (hflat :
      (fixedPointsHopfIdeal fun θ ↦ (ρ θ).asIso.hom).coinvariants.val.toRingHom.FaithfullyFlat)
    (hcan : Function.Injective (fixedPointsHopfIdeal fun θ ↦ (ρ θ).asIso.hom).canonicalMap) :
    reductiveCommHopfAlgProperty k (identityComponent (fixedPoints fun θ ↦ (ρ θ).asIso.hom)) := by
  let := isReduced_of_smoothCommHopfAlgProperty (smoothCommHopfAlgProperty_fixedPoints H hH ρ hΘ)
  have hfix :=
    (isLinearlyReductive_fixedPoints_of_faithfullyFlat _
      ((linearlyReductiveCommHopfAlgProperty_iff _ _).mp hL) hflat hcan)
  exact ((linearlyReductiveCommHopfAlgProperty_iff _ _).mpr hfix).reductive_identityComponent

end TauCeti.FiniteTypeCommHopfAlgCat
