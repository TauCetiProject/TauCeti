/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.Chow.FirstChernClass
public import TauCeti.AlgebraicGeometry.Chow.FlatPullback
public import TauCeti.AlgebraicGeometry.Chow.ProperPushforward
import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal.Degree
import TauCeti.AlgebraicGeometry.Birational.KrullDimension
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Birationality
import TauCeti.AlgebraicGeometry.CartierDivisor.ProjectionFormula
import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.FlatPullback
import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.Normal
import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.ProperPushforward
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.AlgebraicGeometry.Normalization.Regular

/-!
# The first Chern class of a line bundle on Chow groups

Let `X` be a scheme locally of finite type over a field and `L` a line bundle on `X`. The operation
`Chow.cyclesC1` on cycles kills the cycles rationally equivalent to zero, so it induces
`c₁(L) ∩ - : CH_{k+1}(X) →+ CH_k(X)`. No smoothness, normality or properness of `X` is assumed.

A cycle rationally equivalent to zero is a locally finite sum of pushforwards of divisors of
rational functions on integral closed subschemes `W`. The divisor of a rational function on `W` is
the pushforward of the divisor of its pullback to the normalization of `W`, which is finite and
birational over `W` because `W` is of finite type over a field. On the normal scheme `c₁` kills
divisors of rational functions (`Chow.cyclesC1_div_eq_zero_of_isNormalScheme`), and the projection
formula carries this to `X`. The sums may be infinite, so the argument is made for cycles, with a
chosen family of Cartier divisors representing the restrictions of `L`, and not in the Chow group.

For the fundamental cycle of an integral scheme, the two orders of intersection by line
bundles agree. The normalization pushes its fundamental cycle to that of the original scheme,
so the projection formula reduces the comparison to the normal case. This is the fundamental
cycle case of the GromovWitten contributors' `firstChernClassOfField_comm` in
`GromovWitten/AlgebraicGeometry/IntersectionTheory/FirstChernClassGeneral.lean` (Apache 2.0,
revision `f27f369076556f42df6f09bb02cdd802fc0bfa2f`).

## Main declarations

* `Chow.cyclesC1_eq_zero_of_mem_ratEquiv`: `c₁(L) ∩ α = 0` if `α` is rationally equivalent to zero;
* `Chow.c1`: the operation `c₁(L) ∩ - : CH_{k+1}(X) →+ CH_k(X)`, additive in `L` (`Chow.c1_mul`,
  `Chow.c1Hom`);
* `Chow.properPushforward_c1`: the projection formula `f_* (c₁(f^* L) ∩ α) = c₁(L) ∩ f_* α`;
* `Chow.flatPullback_c1`: `f^* (c₁(L) ∩ α) = c₁(f^* L) ∩ f^* α` for flat `f` of pure relative
  dimension;
* `Chow.c1_toLineBundleClass_single`: `c₁(𝒪(D)) ∩ [V] = [D|_V]` for a Cartier divisor `D` whose
  restriction to `V` is defined, and `Chow.c1_toLineBundleClass_single_genericPoint`: the case
  `c₁(𝒪(D)) ∩ [X] = [D]`.

* `Chow.c1_comm_single_genericPoint`: two first Chern classes commute on the fundamental cycle
  of an integral scheme.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., §§2.3–2.5, Theorem 2.4 and Proposition 2.5.
* [The Stacks Project, Section 42.25](https://stacks.math.columbia.edu/tag/02SN) and
  [Tag 02TG](https://stacks.math.columbia.edu/tag/02TG).
-/

public section

open AlgebraicGeometry Order Topology TopologicalSpace CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.Chow

section Normalization

variable (κ : Type u) [Field κ] {W : Scheme.{u}} [IsIntegral W] [W.Over (Spec (.of κ))]
  [LocallyOfFiniteType (W ↘ Spec (.of κ))] [IsLocallyNoetherian W]

include κ in
/-- An integral scheme `W` locally of finite type over a field has a proper morphism from a normal
integral scheme of the same dimension, its normalization, along which every divisor of a rational
function on `W` is the pushforward of a divisor of a rational function. -/
private lemma exists_isNormalScheme_map_div_eq :
    ∃ (N : Scheme.{u}) (ν : N ⟶ W) (_ : IsIntegral N) (_ : IsLocallyNoetherian N)
      (_ : IsProper ν), IsNormalScheme N ∧
      (∀ m : ℤ, genericPoint W ∈ pointsOfDimension W m → genericPoint N ∈ pointsOfDimension N m) ∧
      ∀ r : W.functionFieldˣ, ∃ s : N.functionFieldˣ,
        AlgebraicCycle.map ν height height (AlgebraicCycle.div s) = AlgebraicCycle.div r := by
  let ν := (W.fromSpecStalk (genericPoint W)).fromNormalization
  have : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (W ↘ Spec (.of κ))
  have hN := LocallyOfFiniteType.isLocallyNoetherian ν
  -- The normalization is birational over `W`, so it has the same dimension.
  have hdim := (IsModification.birational ν).topologicalKrullDim_eq_of_locallyOfFiniteType
    (ν ≫ W ↘ Spec (.of κ)) (W ↘ Spec (.of κ))
  refine ⟨_, ν, inferInstance, hN, inferInstance,
    isNormalScheme_normalization_of_field (K := W.functionField) _,
    fun _ ↦ genericPoint_mem_pointsOfDimension_of_topologicalKrullDim_eq hdim,
    fun r ↦ ⟨_, IsModification.map_height_div_functionFieldMap ν κ r⟩⟩

end Normalization

variable {X : Scheme.{u}} [IsLocallyNoetherian X] (κ : Type u) [Field κ]
  [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]

/-- **The first Chern class respects rational equivalence** (Fulton, *Intersection Theory*,
Proposition 2.5 (a)). On a scheme locally of finite type over a field, `c₁(L) ∩ α` vanishes for
every cycle `α` rationally equivalent to zero. -/
theorem cyclesC1_eq_zero_of_mem_ratEquiv {k : ℤ} (a : LineBundleClass X)
    {α : cyclesOfDimension X (k + 1)} (hα : α ∈ RatEquiv X (k + 1)) : cyclesC1 κ k a α = 0 := by
  classical
  obtain ⟨F, hF⟩ := mem_ratEquiv_iff.mp hα
  choose E hE using fun w : X ↦ Scheme.CartierDivisor.toLineBundleClass_surjective
    (LineBundleClass.pullback (vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subschemeι a)
  rw [cyclesC1_eq_cycleClass κ fun w _ ↦ hE w, cycleClass_eq_zero_iff]
  -- Replace each member `W_j` of the rational equivalence by its normalization `N_j`.
  let _ (j : F.ι) : (F.W j).Over (Spec (.of κ)) := ⟨F.i j ≫ X ↘ Spec (.of κ)⟩
  have (j : F.ι) : LocallyOfFiniteType (F.W j ↘ Spec (.of κ)) :=
    inferInstanceAs (LocallyOfFiniteType (F.i j ≫ X ↘ Spec (.of κ)))
  choose N ν _ _ _ hnorm hdim hdiv using fun j ↦ exists_isNormalScheme_map_div_eq κ (W := F.W j)
  choose s hs using fun j ↦ hdiv j (F.r j)
  let f (j : F.ι) : N j ⟶ X := ν j ≫ F.i j
  let _ (j : F.ι) : (N j).Over (Spec (.of κ)) := ⟨f j ≫ X ↘ Spec (.of κ)⟩
  have (j : F.ι) : LocallyOfFiniteType (N j ↘ Spec (.of κ)) :=
    inferInstanceAs (LocallyOfFiniteType (f j ≫ X ↘ Spec (.of κ)))
  have hN (j : F.ι) := hdim j _ (F.genericPoint_mem j)
  let β (j : F.ι) : cyclesOfDimension (N j) (k + 1) := ⟨AlgebraicCycle.div (s j), by
    rw [← Scheme.CartierDivisor.toAlgebraicCycle_principalCartierDivisor]
    exact Scheme.CartierDivisor.toAlgebraicCycle_mem_cyclesOfDimension κ _ (hN j)⟩
  -- On `N_j`, the intersection of `div (s j)` with the pulled-back divisors is rationally
  -- equivalent to zero, and its pushforward to `X` is the `j`-th summand of the intersection.
  refine mem_ratEquiv_of_forall_eq_finsum_map κ f (F.locallyFinite.subset fun j ↦
      Scheme.Hom.range_comp_subset_range (ν j) (F.i j))
    (fun j ↦ cyclesCartierIntersection κ k (pullbackCartierFamily (f j) E) (β j)) (fun j ↦ ?_)
    fun y ↦ ?_
  · rw [← cycleClass_eq_zero_iff, ← cyclesC1_eq_cycleClass κ fun v _ ↦
      toLineBundleClass_pullbackCartierFamily (f j) E (hE (f j v))]
    exact cyclesC1_div_eq_zero_of_isNormalScheme κ (hN j) _ (s j) rfl
  · rw [coe_cyclesCartierIntersection, ← hF, F.cycle_eq_locallyFiniteSum,
      cartierIntersection_locallyFiniteSum, Function.locallyFinsupp.locallyFiniteSum_apply]
    refine finsum_congr fun j ↦ ?_
    have : (F.i j).IsOver (Spec (.of κ)) := ⟨rfl⟩
    have : (ν j).IsOver (Spec (.of κ)) := ⟨(Category.assoc _ _ _).symm⟩
    rw [coe_cyclesCartierIntersection,
      map_height_cartierIntersection_pullbackCartierFamily (f j) E κ, F.component_def, ← hs,
      AlgebraicCycle.map_height_comp κ (ν j) (F.i j)]

/-- **The first Chern class of a line bundle** on Chow groups: the operation
`c₁(L) ∩ - : CH_{k+1}(X) →+ CH_k(X)` for a line bundle class on a scheme locally of finite type over
a field. It sends the class of an integral closed subscheme `V` to the class of the cycle of any
Cartier divisor on `V` whose line bundle is `L|_V` (Fulton, *Intersection Theory*, §2.5;
[Stacks, Section 42.25](https://stacks.math.columbia.edu/tag/02SN)). -/
noncomputable def c1 (k : ℤ) (a : LineBundleClass X) : ChowGroup X (k + 1) →+ ChowGroup X k :=
  ChowGroup.lift (cyclesC1 κ k a) fun _ hα ↦ cyclesC1_eq_zero_of_mem_ratEquiv κ a hα

/-- On the class of a cycle, `c₁(L) ∩ -` is the operation `Chow.cyclesC1` on cycles. -/
@[simp]
theorem c1_cycleClass {k : ℤ} (a : LineBundleClass X) (α : cyclesOfDimension X (k + 1)) :
    c1 κ k a (cycleClass α) = cyclesC1 κ k a α :=
  ChowGroup.lift_cycleClass _ _ α

/-- `c₁(L) ∩ -` commutes with the identification `Chow.ChowGroup.congr` of Chow groups in equal
dimensions. Read from right to left, it moves the identification produced by `Chow.flatPullback_c1`
past an inner `c₁(M) ∩ -`, as needed to iterate that formula. -/
@[simp]
theorem c1_congr {k k' : ℤ} (h : k + 1 = k' + 1) (a : LineBundleClass X)
    (α : ChowGroup X (k + 1)) :
    c1 κ k' a (ChowGroup.congr h α) = ChowGroup.congr (add_right_cancel h) (c1 κ k a α) := by
  obtain rfl : k = k' := add_right_cancel h
  simp

/-- `c₁(L ⊗ M) ∩ - = c₁(L) ∩ - + c₁(M) ∩ -`. -/
@[simp]
theorem c1_mul (k : ℤ) (a b : LineBundleClass X) : c1 κ k (a * b) = c1 κ k a + c1 κ k b := by
  ext α
  simp

/-- The first Chern class on Chow groups as an additive map from the Picard group. -/
noncomputable def c1Hom (k : ℤ) :
    Additive (LineBundleClass X) →+ ChowGroup X (k + 1) →+ ChowGroup X k :=
  AddMonoidHom.mk' (fun a ↦ c1 κ k a.toMul) fun a b ↦ c1_mul κ k a.toMul b.toMul

/-- The bundled first Chern class sends the class of `L` to `c₁(L) ∩ -`. -/
@[simp]
theorem c1Hom_apply (k : ℤ) (a : Additive (LineBundleClass X)) : c1Hom κ k a = c1 κ k a.toMul :=
  (rfl)

/-- `c₁(𝒪_X) ∩ - = 0`. -/
@[simp]
theorem c1_one (k : ℤ) : c1 κ k (1 : LineBundleClass X) = 0 := by
  simpa only [c1Hom_apply, toMul_zero] using map_zero (c1Hom (X := X) κ k)

/-- `c₁(L⁻¹) ∩ - = -(c₁(L) ∩ -)`. -/
@[simp]
theorem c1_inv (k : ℤ) (a : LineBundleClass X) : c1 κ k a⁻¹ = -c1 κ k a := by
  simpa only [c1Hom_apply, toMul_neg, toMul_ofMul] using map_neg (c1Hom κ k) (Additive.ofMul a)

/-- **The projection formula for the first Chern class** (Fulton, *Intersection Theory*,
Proposition 2.5 (c)), on Chow groups: `f_* (c₁(f^* L) ∩ α) = c₁(L) ∩ f_* α` for a proper morphism
`f : X ⟶ Y` of schemes locally of finite type over a field. -/
theorem properPushforward_c1 {Y : Scheme.{u}} [IsLocallyNoetherian Y] [Y.Over (Spec (.of κ))]
    [LocallyOfFiniteType (Y ↘ Spec (.of κ))] (f : X ⟶ Y) [f.IsOver (Spec (.of κ))] [IsProper f]
    {k : ℤ} (a : LineBundleClass Y) (α : ChowGroup X (k + 1)) :
    ChowGroup.properPushforward κ f (c1 κ k (LineBundleClass.pullback f a) α) =
      c1 κ k a (ChowGroup.properPushforward κ f α) := by
  obtain ⟨α, rfl⟩ := cycleClass_surjective α
  rw [c1_cycleClass, properPushforward_cyclesC1, ChowGroup.properPushforward_cycleClass,
    c1_cycleClass]

/-- **Flat pullback of the first Chern class** (Fulton, *Intersection Theory*, Proposition 2.5 (d)),
on Chow groups: `f^* (c₁(L) ∩ α) = c₁(f^* L) ∩ f^* α` in `CH_{k+n}(X)`, for a flat morphism
`f : X ⟶ Y` of pure relative dimension `n` between schemes locally of finite type over a field. The
identification `ChowGroup.congr` matches the dimension `(k + 1) + n` of `f^* α` with `(k + n) + 1`.
-/
theorem flatPullback_c1 {Y : Scheme.{u}} [IsLocallyNoetherian Y] [Y.Over (Spec (.of κ))]
    [LocallyOfFiniteType (Y ↘ Spec (.of κ))] (f : X ⟶ Y) [Flat f] [f.IsOver (Spec (.of κ))]
    (n : ℕ) [PureRelativeDimension n f] {k : ℤ} (a : LineBundleClass Y) (α : ChowGroup Y (k + 1)) :
    ChowGroup.flatPullback κ f n (c1 κ k a α) =
      c1 κ (k + n) (LineBundleClass.pullback f a)
        (ChowGroup.congr (add_right_comm k 1 n) (ChowGroup.flatPullback κ f n α)) := by
  obtain ⟨α, rfl⟩ := cycleClass_surjective α
  rw [c1_cycleClass, flatPullback_cyclesC1, ChowGroup.flatPullback_cycleClass,
    ChowGroup.congr_cycleClass_eq, c1_cycleClass]
  exact congrArg _ (Subtype.ext (coe_cyclesPullback f n α).symm)

section CartierDivisor

/-- **The first Chern class of the line bundle of a Cartier divisor.** Let `D` be a Cartier divisor
on an integral scheme `X` and `v` a point of dimension `k + 1`, with closure `V`, such that `D` is
trivial at `v`. Then `c₁(𝒪(D)) ∩ [V]` is the class of the cycle of the restriction of `D` to `V`.
-/
theorem c1_toLineBundleClass_single [IsIntegral X] [DecidableEq X] {k : ℤ} {v : X}
    (hv : v ∈ pointsOfDimension X (k + 1)) (D : Scheme.CartierDivisor X)
    (hD : D.IsLocalEquationAt ((vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
      (genericPoint _)) 1) :
    c1 κ k D.toLineBundleClass
        (cycleClass ⟨Function.locallyFinsuppWithin.single v 1, single_mem_cyclesOfDimension hv 1⟩) =
      ChowGroup.pushforward (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
        (cycleClass ⟨(D.pullback _ hD).toAlgebraicCycle, (D.pullback _
          hD).toAlgebraicCycle_mem_cyclesOfDimension_of_mem_pointsOfDimension κ hv⟩) := by
  rw [c1_cycleClass, cyclesC1_single κ hv (Scheme.CartierDivisor.toLineBundleClass_pullback hD),
    one_smul]

/-- On an integral scheme `X` of dimension `k + 1`, `c₁(𝒪(D)) ∩ [X] = [D]` for every Cartier
divisor `D`. -/
theorem c1_toLineBundleClass_single_genericPoint [IsIntegral X] [DecidableEq X] {k : ℤ}
    (hX : genericPoint X ∈ pointsOfDimension X (k + 1)) (D : Scheme.CartierDivisor X) :
    c1 κ k D.toLineBundleClass (cycleClass
        ⟨Function.locallyFinsuppWithin.single (genericPoint X) 1,
          single_mem_cyclesOfDimension hX 1⟩) =
      cycleClass ⟨D.toAlgebraicCycle, D.toAlgebraicCycle_mem_cyclesOfDimension κ hX⟩ := by
  let i := (vanishingIdeal ⟨closure {genericPoint X}, isClosed_closure⟩).subschemeι
  have : IsDominant i := isDominant_iff_genericPoint_eq.mpr
    (subschemeι_genericPoint_vanishingIdeal_closure_singleton _)
  have hD := Scheme.CartierDivisor.isLocalEquationAt_one_of_isDominant i D
  rw [c1_toLineBundleClass_single κ hX D hD, ChowGroup.pushforward_cycleClass]
  refine congrArg cycleClass (Subtype.ext ?_)
  rw [coe_cyclesPushforward]
  -- The closure of the generic point is `X`, and `i` has degree one.
  refine (Scheme.CartierDivisor.map_height_toAlgebraicCycle_pullback κ i D hD).trans ?_
  rw [Scheme.Hom.topologicalDegree_toRationalMap,
    Scheme.Hom.finrank_fieldRange_functionFieldMap_eq_residueDegree,
    Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks, one_nsmul]

/-- Two first Chern classes commute on the fundamental class of an integral scheme.
The finite normalization has degree one, and the projection formula transports the normal
Cartier divisor calculation to the original scheme. -/
theorem c1_comm_single_genericPoint [IsIntegral X] [DecidableEq X] {k : ℤ}
    (hX : genericPoint X ∈ pointsOfDimension X (k + 1 + 1)) (a b : LineBundleClass X) :
    let α := cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint X) 1,
      single_mem_cyclesOfDimension hX 1⟩
    c1 κ k a (c1 κ (k + 1) b α) = c1 κ k b (c1 κ (k + 1) a α) := by
  classical
  let ν := (X.fromSpecStalk (genericPoint X)).fromNormalization
  have : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (X ↘ Spec (.of κ))
  have := LocallyOfFiniteType.isLocallyNoetherian ν
  let N := (X.fromSpecStalk (genericPoint X)).normalization
  let _ : N.Over (Spec (.of κ)) := ⟨ν ≫ X ↘ Spec (.of κ)⟩
  have : LocallyOfFiniteType (N ↘ Spec (.of κ)) :=
    inferInstanceAs (LocallyOfFiniteType (ν ≫ X ↘ Spec (.of κ)))
  have : ν.IsOver (Spec (.of κ)) := ⟨rfl⟩
  have : IsNormalScheme N := isNormalScheme_normalization_of_field (K := X.functionField) _
  have hdim := (IsModification.birational ν).topologicalKrullDim_eq_of_locallyOfFiniteType
    (ν ≫ X ↘ Spec (.of κ)) (X ↘ Spec (.of κ))
  have hN := genericPoint_mem_pointsOfDimension_of_topologicalKrullDim_eq hdim hX
  let β := cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint N) 1,
    single_mem_cyclesOfDimension hN 1⟩
  intro α
  have hpush : ChowGroup.properPushforward κ ν β = α := by
    rw [ChowGroup.properPushforward_cycleClass]
    refine congrArg cycleClass (Subtype.ext ?_)
    rw [coe_cyclesMap, AlgebraicCycle.map_height_single κ, ν.genericPoint_eq_of_isDominant,
      ← Scheme.Hom.finrank_fieldRange_functionFieldMap_eq_residueDegree,
      ← Scheme.Hom.topologicalDegree_toRationalMap, IsModification.topologicalDegree_toRationalMap,
      Nat.cast_one, mul_one]
  rw [← hpush, ← properPushforward_c1, ← properPushforward_c1,
    ← properPushforward_c1, ← properPushforward_c1]
  obtain ⟨D, hD⟩ :=
    Scheme.CartierDivisor.toLineBundleClass_surjective (LineBundleClass.pullback ν a)
  obtain ⟨E, hE⟩ :=
    Scheme.CartierDivisor.toLineBundleClass_surjective (LineBundleClass.pullback ν b)
  rw [← hD, ← hE, c1_toLineBundleClass_single_genericPoint κ hN,
    c1_toLineBundleClass_single_genericPoint κ hN, c1_cycleClass, c1_cycleClass,
    cyclesC1_toLineBundleClass_comm_of_isNormalScheme κ hN]

end CartierDivisor

end TauCeti.AlgebraicGeometry.Chow
