/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.RankOneHom
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.ChangeOfDatum
import TauCeti.Algebra.Algebra.Tower
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Extend

/-!
# The essential image of change of root datum

Let `φ : D → D'` be a morphism of Cartan data, with transpose `φ^* : X' → X` on weights, and let `k`
be a field with a parameter `q ∈ kˣ`. This file determines the essential image of the change of root
datum functor `Rep_q(D') ⥤ Rep_q(D)`: it consists of the modules all of whose weights lie in the
image of `φ^*`. This holds for every `φ`. If `φ^*` is injective, the functor is fully faithful, so
it is an equivalence from `Rep_q(D')` to the full subcategory of these modules
(`CategoryTheory.Functor.toEssImage`). If `φ^*` is bijective, it is an equivalence of categories.

For example, the central isogeny `SL₂ → PGL₂` identifies the type-1 modules for `PGL₂` with those
for `SL₂` that have only even weights.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.essImage_changeOfDatum_iff`: the essential
  image.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.isEquivalence_changeOfDatum`: the functor is
  an equivalence if `φ^*` is bijective.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.essImage_changeOfDatum_rankOneIsogeny_iff`:
  the example of `SL₂` and `PGL₂`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §2.2, §23.1 and §31.1.
-/

public section

open CategoryTheory LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat

universe u v w w'

variable {ι : Type v} {X Y : Type w} {X' Y' : Type w'} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup X'] [AddCommGroup Y'] [DecidableEq ι] [DecidableEq X] [DecidableEq X']
  {D : CartanDatum ι X Y} {D' : CartanDatum ι X' Y'} {k : Type u} [Field k] [Algebra ℤ[T;T⁻¹] k]

/-- A type-1 module for `D` all of whose weights lie in the image of `φ^*` is isomorphic to the
restriction of a type-1 module for `D'`. -/
private theorem mem_essImage_changeOfDatum (φ : CartanDatum.Hom D D') {M : TypeOneModuleCat D k}
    (h : ∀ x, M.grading.piece x ≠ ⊥ → x ∈ Set.range φ.weightMap) :
    (changeOfDatum k φ).essImage M := by
  obtain ⟨ρ, G, hρ, hG⟩ := (isWeightGrading_iff_satisfiesWeightLaws.mpr
    M.satisfiesWeightLaws_grading).exists_algHom_specializedFormMap φ h
  let : Module (IntegralFormBaseChange D' k) M.obj := Module.compHom M.obj ρ.toRingHom
  -- This is the definition of `Module.compHom`.
  have hsmul (u : IntegralFormBaseChange D' k) (m : M.obj) : u • m = ρ u m := rfl
  have := ρ.isScalarTower_compHom (M := M.obj)
  have hG' : IsWeightGrading D' G := ⟨fun μ m hm =>
    integralFormWeightIdeal_le_ker_toSpanSingleton_iff.mp fun u hu => by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, hsmul, hG μ m hm u hu]⟩
  -- The underlying module of `FiniteHopfModuleCat.of` is `M.obj` by definition.
  let e₀ : M.obj ≃ₗ[IntegralFormBaseChange D' k]
      FiniteHopfModuleCat.of (k := k) (H := IntegralFormBaseChange D' k) M.obj :=
    LinearEquiv.refl _ _
  let N : TypeOneModuleCat D' k := ⟨FiniteHopfModuleCat.of M.obj,
    (isWeightGrading_iff_satisfiesWeightLaws.mp hG').isTypeOne.of_linearEquiv e₀⟩
  let e : ((changeOfDatum k φ).obj N).obj ≃ₗ[IntegralFormBaseChange D k] M.obj :=
    { changeOfDatumEquiv k φ N with
      map_smul' := fun x m => (changeOfDatumEquiv_smul k φ N x m).trans (hρ x _) }
  exact ⟨N, ⟨(FiniteHopfModuleCat.isTypeOne D k).isoMk e.toFiniteHopfModuleCatIso⟩⟩

/-- **The essential image of change of root datum** along a morphism `φ : D → D'` of Cartan data
consists of the type-1 modules for `D` all of whose weights lie in the image of `φ^*`. -/
theorem essImage_changeOfDatum_iff (φ : CartanDatum.Hom D D') {M : TypeOneModuleCat D k} :
    (changeOfDatum k φ).essImage M ↔
      ∀ x, M.grading.piece x ≠ ⊥ → x ∈ Set.range φ.weightMap := by
  refine ⟨?_, mem_essImage_changeOfDatum φ⟩
  rintro ⟨N, ⟨e⟩⟩ x hx
  obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).mp hx
  -- The image of `m` in the restriction of `N` is a nonzero vector of weight `x`.
  let g := FiniteHopfModuleCat.isoToLinearEquiv
    ((FiniteHopfModuleCat.isTypeOne D k).ι.mapIso e.symm)
  have hg := M.satisfiesWeightLaws_grading.map_mem_piece
    ((changeOfDatum k φ).obj N).satisfiesWeightLaws_grading g.toLinearMap hm
  rw [mem_grading_changeOfDatum] at hg
  by_contra hr
  have hbot : coarsenGrading N.grading.piece φ.weightMap x ≤ ⊥ :=
    coarsenGrading_le_iff.mpr fun μ hμ => (hr ⟨μ, hμ⟩).elim
  have h0 := (Submodule.mem_bot k).mp (hbot hg)
  exact hm0 (g.map_eq_zero_iff.mp ((changeOfDatumEquiv k φ N).map_eq_zero_iff.mp h0))

/-- If `φ^*` is bijective, then change of root datum is an equivalence of categories. -/
theorem isEquivalence_changeOfDatum {φ : CartanDatum.Hom D D'}
    (hφ : Function.Bijective φ.weightMap) : (changeOfDatum k φ).IsEquivalence where
  full := full_changeOfDatum k hφ.injective
  essSurj := ⟨fun _ => (essImage_changeOfDatum_iff φ).mpr fun x _ => hφ.surjective x⟩

/-- **The type-1 modules for `PGL₂` are those for `SL₂` with even weights**: the essential image of
change of root datum along the central isogeny `SL₂ → PGL₂` consists of the modules whose weights
are even, that is, twice an element of the weight lattice of `SL₂`. -/
theorem essImage_changeOfDatum_rankOneIsogeny_iff [DecidableEq (Module.Dual ℤ ℤ)]
    {M : TypeOneModuleCat CartanDatum.rankOneSimplyConnected k} :
    (changeOfDatum k CartanDatum.rankOneIsogeny).essImage M ↔
      ∀ x, M.grading.piece x ≠ ⊥ → Even x := by
  have h : CartanDatum.rankOneIsogeny.weightMap = 2 • LinearMap.id :=
    (CartanDatum.rankOneIsogeny.eq_weightMap fun x y => by simp [two_mul]).symm
  rw [essImage_changeOfDatum_iff, h]
  refine forall₂_congr fun x _ => ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, two_nsmul y⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, two_nsmul y⟩

end TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat
