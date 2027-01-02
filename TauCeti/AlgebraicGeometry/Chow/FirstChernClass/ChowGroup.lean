/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.Chow.FirstChernClass
public import TauCeti.AlgebraicGeometry.Chow.FlatPullback
public import TauCeti.AlgebraicGeometry.Chow.FundamentalClass
public import TauCeti.AlgebraicGeometry.Chow.ProperPushforward
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Fundamental
import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal.Degree
import TauCeti.AlgebraicGeometry.Birational.KrullDimension
import TauCeti.AlgebraicGeometry.CartierDivisor.ProjectionFormula
import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.FlatPullback
import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.Normal
import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.ProperPushforward
import TauCeti.AlgebraicGeometry.Chow.TopDimension
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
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
Commutativity `c₁(L) ∩ (c₁(M) ∩ α) = c₁(M) ∩ (c₁(L) ∩ α)` is proved in the same way: the class of
each integral closed subscheme `V` is the pushforward of the fundamental cycle of the normalization
of `V`, where commutativity is `Chow.cyclesC1_toLineBundleClass_comm_of_isNormalScheme`.

## Main declarations

* `Chow.cyclesC1_eq_zero_of_mem_ratEquiv`: `c₁(L) ∩ α = 0` if `α` is rationally equivalent to zero;
* `Chow.c1`: the operation `c₁(L) ∩ - : CH_{k+1}(X) →+ CH_k(X)`, additive in `L` (`Chow.c1_mul`,
  `Chow.c1Hom`);
* `Chow.properPushforward_c1`: the projection formula `f_* (c₁(f^* L) ∩ α) = c₁(L) ∩ f_* α`;
* `Chow.flatPullback_c1`: `f^* (c₁(L) ∩ α) = c₁(f^* L) ∩ f^* α` for flat `f` of pure relative
  dimension;
* `Chow.c1_toLineBundleClass_single`: `c₁(𝒪(D)) ∩ [V] = [D|_V]` for a Cartier divisor `D` whose
  restriction to `V` is defined, and `Chow.c1_toLineBundleClass_fundamentalClass`: the case
  `c₁(𝒪(D)) ∩ [X] = [D]`;
* `Chow.c1_comm`: `c₁(L) ∩ (c₁(M) ∩ α) = c₁(M) ∩ (c₁(L) ∩ α)`, and
  `Chow.cyclesC1_toLineBundleClass_comm`: `c₁(𝒪(D)) ∩ [E] = c₁(𝒪(E)) ∩ [D]` for Cartier divisors on
  an integral scheme.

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
integral scheme of the same dimension, its normalization, along which the fundamental cycle and
every divisor of a rational function on `W` are pushforwards of the fundamental cycle and of a
divisor of a rational function. -/
private lemma exists_isNormalScheme_map_eq :
    ∃ (N : Scheme.{u}) (ν : N ⟶ W) (_ : IsIntegral N) (_ : IsLocallyNoetherian N)
      (_ : IsProper ν), IsNormalScheme N ∧
      (∀ m : ℤ, genericPoint W ∈ pointsOfDimension W m → genericPoint N ∈ pointsOfDimension N m) ∧
      (∀ [DecidableEq N] [DecidableEq W], AlgebraicCycle.map ν height height
          (Function.locallyFinsuppWithin.single (genericPoint N) (1 : ℤ)) =
        Function.locallyFinsuppWithin.single (genericPoint W) 1) ∧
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
    IsModification.map_height_single_genericPoint ν κ 1,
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
  choose N ν _ _ _ hnorm hdim _ hdiv using fun j ↦ exists_isNormalScheme_map_eq κ (W := F.W j)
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

/-- **Cartier intersection vanishes on a support with trivial normal line.** If a Chow class
is pushed forward from a closed subscheme on which a line bundle is trivial, its first-Chern
intersection with that line bundle is zero. This is the supported intersection step used for a
special fibre with trivial normal line. -/
theorem cartierIntersection_supported_zero {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    [Z.Over (Spec (.of κ))] [LocallyOfFiniteType (Z ↘ Spec (.of κ))]
    (i : Z ⟶ X) [i.IsOver (Spec (.of κ))] [IsClosedImmersion i]
    (L : LineBundleClass X) (hL : LineBundleClass.pullback i L = 1)
    {k : ℤ} (α : ChowGroup Z (k + 1)) :
    c1 κ k L (ChowGroup.pushforward i α) = 0 := by
  rw [← ChowGroup.properPushforward_eq_pushforward κ i,
    ← properPushforward_c1 κ i L α, hL, c1_one]
  simp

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
theorem c1_toLineBundleClass_fundamentalClass [IsIntegral X] {k : ℤ}
    (hX : genericPoint X ∈ pointsOfDimension X (k + 1)) (D : Scheme.CartierDivisor X) :
    c1 κ k D.toLineBundleClass (fundamentalClass hX) =
      cycleClass ⟨D.toAlgebraicCycle, D.toAlgebraicCycle_mem_cyclesOfDimension κ hX⟩ := by
  classical
  let i := (vanishingIdeal ⟨closure {genericPoint X}, isClosed_closure⟩).subschemeι
  have : IsDominant i := isDominant_iff_genericPoint_eq.mpr
    (subschemeι_genericPoint_vanishingIdeal_closure_singleton _)
  have hD := Scheme.CartierDivisor.isLocalEquationAt_one_of_isDominant i D
  rw [fundamentalClass_def, c1_toLineBundleClass_single κ hX D hD, ChowGroup.pushforward_cycleClass]
  refine congrArg cycleClass (Subtype.ext ?_)
  rw [coe_cyclesPushforward]
  -- The closure of the generic point is `X`, and `i` has degree one.
  refine (Scheme.CartierDivisor.map_height_toAlgebraicCycle_pullback κ i D hD).trans ?_
  rw [Scheme.Hom.topologicalDegree_toRationalMap,
    Scheme.Hom.finrank_fieldRange_functionFieldMap_eq_residueDegree,
    Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks, one_nsmul]

end CartierDivisor

section Commutativity

variable (D E : ∀ v : X,
  Scheme.CartierDivisor (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme)

omit κ [Field κ] [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))] in
/-- An iterated intersection with families of Cartier divisors of the point cycle `[v]` is
supported in the closure of `v`. -/
private lemma support_cartierIntersection_cartierIntersection_single_subset [DecidableEq X]
    (v : X) :
    (cartierIntersection D (cartierIntersection E
      (Function.locallyFinsuppWithin.single v 1))).support ⊆ closure {v} := by
  refine support_cartierIntersection_subset_of_stableUnderSpecialization _
    isClosed_closure.stableUnderSpecialization
    (support_cartierIntersection_subset_of_stableUnderSpecialization _
      isClosed_closure.stableUnderSpecialization ?_)
  rw [Function.locallyFinsuppWithin.support, Function.locallyFinsuppWithin.coe_single]
  exact Pi.support_single_subset.trans subset_closure

omit κ [Field κ] [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))] in
/-- An iterated intersection `D ∩ (E ∩ α)` has, at each point, the coefficient
`Σ_v α(v) (D ∩ (E ∩ [v]))`. -/
private lemma cartierIntersection_cartierIntersection_apply [DecidableEq X]
    (α : AlgebraicCycle X ℤ) (y : X) :
    cartierIntersection D (cartierIntersection E α) y = ∑ᶠ v, α v •
      cartierIntersection D (cartierIntersection E
        (Function.locallyFinsuppWithin.single v 1)) y := by
  rw [cartierIntersection_eq_locallyFiniteSum E, cartierIntersection_locallyFiniteSum,
    Function.locallyFinsupp.locallyFiniteSum_apply]
  refine finsum_congr fun v ↦ ?_
  rw [cartierIntersection_single, one_smul, map_zsmul,
    Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply]

omit κ [Field κ] [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))] in
/-- The commutator `D ∩ (E ∩ α) - E ∩ (D ∩ α)` of two iterated intersections has, at each point,
the coefficient `Σ_v α(v) (D ∩ (E ∩ [v]) - E ∩ (D ∩ [v]))`, summed over the support of `α`. -/
private lemma cartierIntersection_commutator_apply [DecidableEq X] (α : AlgebraicCycle X ℤ)
    (y : X) :
    cartierIntersection D (cartierIntersection E α) y -
        cartierIntersection E (cartierIntersection D α) y =
      ∑ᶠ v : α.support, α v •
        (cartierIntersection D (cartierIntersection E
            (Function.locallyFinsuppWithin.single (v : X) 1)) y -
          cartierIntersection E (cartierIntersection D
            (Function.locallyFinsuppWithin.single (v : X) 1)) y) := by
  classical
  have hfin (D E : ∀ v : X,
      Scheme.CartierDivisor (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme) :
      (Function.support fun v ↦ α v • cartierIntersection D (cartierIntersection E
        (Function.locallyFinsuppWithin.single v 1)) y).Finite :=
    Function.locallyFinsupp.finite_support_apply _
      (Function.locallyFinsupp.locallyFinite_support_zsmul _
        (support_cartierIntersection_cartierIntersection_single_subset D E) α) y
  rw [cartierIntersection_cartierIntersection_apply D E,
    cartierIntersection_cartierIntersection_apply E D,
    ← finsum_sub_distrib (hfin D E) (hfin E D)]
  refine Eq.trans (finsum_congr fun v ↦ ?_)
    (finsum_set_coe_eq_finsum_mem α.support (f := fun v ↦ α v •
        (cartierIntersection D (cartierIntersection E
            (Function.locallyFinsuppWithin.single v 1)) y -
          cartierIntersection E (cartierIntersection D
            (Function.locallyFinsuppWithin.single v 1)) y))).symm
  rw [finsum_eq_if, ← smul_sub]
  split_ifs with hv
  · rfl
  · rw [Function.notMem_support.mp hv, zero_smul]

/-- Commutativity of `c₁` on the fundamental cycle of a normal integral scheme. -/
private lemma c1_c1_fundamentalClass [IsIntegral X] [IsNormalScheme X] {k : ℤ}
    (hX : genericPoint X ∈ pointsOfDimension X (k + 1 + 1)) (a b : LineBundleClass X) :
    c1 κ k a (c1 κ (k + 1) b (fundamentalClass hX)) =
      c1 κ k b (c1 κ (k + 1) a (fundamentalClass hX)) := by
  obtain ⟨D, rfl⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective a
  obtain ⟨E, rfl⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective b
  rw [c1_toLineBundleClass_fundamentalClass κ hX, c1_toLineBundleClass_fundamentalClass κ hX,
    c1_cycleClass, c1_cycleClass, cyclesC1_toLineBundleClass_comm_of_isNormalScheme κ hX]

include κ in
/-- The point cycle `[v]` of a scheme locally of finite type over a field is the pushforward of the
fundamental cycle of a normal integral scheme, the normalization of the closure of `v`. -/
private lemma exists_isNormalScheme_map_eq_single [DecidableEq X] (v : X) :
    ∃ (N : Scheme.{u}) (f : N ⟶ X) (_ : IsIntegral N) (_ : IsLocallyNoetherian N)
      (_ : DecidableEq N) (_ : IsProper f), IsNormalScheme N ∧ Set.range f ⊆ closure {v} ∧
      (∀ m : ℤ, v ∈ pointsOfDimension X m → genericPoint N ∈ pointsOfDimension N m) ∧
      AlgebraicCycle.map f height height
          (Function.locallyFinsuppWithin.single (genericPoint N) (1 : ℤ)) =
        Function.locallyFinsuppWithin.single v 1 := by
  classical
  let i := (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
  refine i.induced_over (Spec (.of κ)) fun {_ _ _} ↦ ?_
  obtain ⟨N, ν, _, _, _, hN, hdim, hν, -⟩ := exists_isNormalScheme_map_eq κ
    (W := (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme)
  refine ν.induced_over (Spec (.of κ)) fun {_ _ _} ↦ ?_
  refine ⟨N, ν ≫ i, inferInstance, inferInstance, Classical.decEq _, inferInstance, hN, ?_,
    fun m hm ↦ hdim m (genericPoint_subscheme_vanishingIdeal_closure_mem_pointsOfDimension hm), ?_⟩
  · refine (Scheme.Hom.range_comp_subset_range ν i).trans ?_
    rw [range_subschemeι, coe_support_vanishingIdeal, Closeds.coe_mk]
  · rw [AlgebraicCycle.map_height_comp κ ν i, hν,
      AlgebraicCycle.map_height_single_genericPoint_vanishingIdeal_closure_singleton]

variable {D E} in
/-- On the class of a cycle, `c₁(L) ∩ (c₁(M) ∩ -)` is computed by families of Cartier divisors
representing the restrictions of `L` and `M`. -/
private lemma c1_c1_cycleClass {k : ℤ} {a b : LineBundleClass X}
    (hD : ∀ v, (D v).toLineBundleClass =
      LineBundleClass.pullback (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι a)
    (hE : ∀ v, (E v).toLineBundleClass =
      LineBundleClass.pullback (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι b)
    (α : cyclesOfDimension X (k + 1 + 1)) :
    c1 κ k a (c1 κ (k + 1) b (cycleClass α)) =
      cycleClass (cyclesCartierIntersection κ k D (cyclesCartierIntersection κ (k + 1) E α)) := by
  rw [c1_cycleClass, cyclesC1_eq_cycleClass κ fun v _ ↦ hE v, c1_cycleClass,
    cyclesC1_eq_cycleClass κ fun v _ ↦ hD v]

/-- **Commutativity of first Chern classes** (Fulton, *Intersection Theory*, Proposition 2.5 (b)):
on a scheme locally of finite type over a field, `c₁(L) ∩ (c₁(M) ∩ α) = c₁(M) ∩ (c₁(L) ∩ α)` for all
line bundles `L` and `M` and every class `α`. -/
theorem c1_comm {k : ℤ} (a b : LineBundleClass X) (α : ChowGroup X (k + 1 + 1)) :
    c1 κ k a (c1 κ (k + 1) b α) = c1 κ k b (c1 κ (k + 1) a α) := by
  classical
  obtain ⟨α, rfl⟩ := cycleClass_surjective α
  choose D hD using fun w : X ↦ Scheme.CartierDivisor.toLineBundleClass_surjective
    (LineBundleClass.pullback (vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subschemeι a)
  choose E hE using fun w : X ↦ Scheme.CartierDivisor.toLineBundleClass_surjective
    (LineBundleClass.pullback (vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subschemeι b)
  rw [c1_c1_cycleClass κ hD hE, c1_c1_cycleClass κ hE hD, cycleClass_eq_cycleClass_iff]
  -- Write each point cycle `[v]` of the support of `α` as the pushforward of the fundamental cycle
  -- of the normalization `N_v` of its closure, where commutativity holds.
  choose N f hint hnoeth hdec hprop hnorm hrange hdim hf using
    fun v : X ↦ exists_isNormalScheme_map_eq_single κ v
  let _ (v : X) : (N v).Over (Spec (.of κ)) := ⟨f v ≫ X ↘ Spec (.of κ)⟩
  have (v : X) : LocallyOfFiniteType (N v ↘ Spec (.of κ)) :=
    inferInstanceAs (LocallyOfFiniteType (f v ≫ X ↘ Spec (.of κ)))
  have hN (v : (α : AlgebraicCycle X ℤ).support) :
      genericPoint (N v) ∈ pointsOfDimension (N v) (k + 1 + 1) :=
    hdim v _ (mem_cyclesOfDimension_iff.mp α.property v.property)
  let η (v : (α : AlgebraicCycle X ℤ).support) : cyclesOfDimension (N v) (k + 1 + 1) :=
    ⟨Function.locallyFinsuppWithin.single (genericPoint (N v)) 1,
      single_mem_cyclesOfDimension (hN v) 1⟩
  let D' (v : X) := pullbackCartierFamily (f v) D
  let E' (v : X) := pullbackCartierFamily (f v) E
  -- On `N_v` the commutator of the pulled-back intersections is rationally equivalent to zero, and
  -- its pushforward to `X` is the `v`-th summand of the commutator on `X`.
  refine mem_ratEquiv_of_forall_eq_finsum_map κ
    (fun v : (α : AlgebraicCycle X ℤ).support ↦ f v)
    (((α : AlgebraicCycle X ℤ).locallyFiniteSupport.locallyFinite_support).closure.subset
      fun v ↦ hrange v)
    (fun v ↦ (α : AlgebraicCycle X ℤ) v •
      (cyclesCartierIntersection κ k (D' v) (cyclesCartierIntersection κ (k + 1) (E' v) (η v)) -
        cyclesCartierIntersection κ k (E' v) (cyclesCartierIntersection κ (k + 1) (D' v) (η v))))
    (fun v ↦ ?_) fun y ↦ ?_
  · refine zsmul_mem (cycleClass_eq_cycleClass_iff.mp ?_) _
    rw [← c1_c1_cycleClass κ
        (fun w ↦ toLineBundleClass_pullbackCartierFamily (f v) D (hD (f v w)))
        (fun w ↦ toLineBundleClass_pullbackCartierFamily (f v) E (hE (f v w))),
      ← c1_c1_cycleClass κ
        (fun w ↦ toLineBundleClass_pullbackCartierFamily (f v) E (hE (f v w)))
        (fun w ↦ toLineBundleClass_pullbackCartierFamily (f v) D (hD (f v w)))]
    simpa only [fundamentalClass_def] using c1_c1_fundamentalClass κ (hN v) _ _
  · have hmap (v : X) (F) := map_height_cartierIntersection_pullbackCartierFamily (f v) F κ
    simp only [AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, coe_cyclesCartierIntersection,
      AlgebraicCycle.map_zsmul, AlgebraicCycle.map_sub, D', E', η, hmap, hf,
      Function.locallyFinsuppWithin.coe_sub, Function.locallyFinsuppWithin.coe_zsmul,
      Pi.sub_apply, Pi.smul_apply]
    exact cartierIntersection_commutator_apply D E _ y

/-- **Commutativity of the intersection of two Cartier divisors** (Fulton, *Intersection Theory*,
Theorem 2.4): `c₁(𝒪(D)) ∩ [E] = c₁(𝒪(E)) ∩ [D]` for Cartier divisors `D` and `E` on an integral
scheme of dimension `k + 2`, locally of finite type over a field. -/
theorem cyclesC1_toLineBundleClass_comm [IsIntegral X] {k : ℤ}
    (hX : genericPoint X ∈ pointsOfDimension X (k + 1 + 1)) (D E : Scheme.CartierDivisor X) :
    cyclesC1 κ k D.toLineBundleClass
        ⟨E.toAlgebraicCycle, E.toAlgebraicCycle_mem_cyclesOfDimension κ hX⟩ =
      cyclesC1 κ k E.toLineBundleClass
        ⟨D.toAlgebraicCycle, D.toAlgebraicCycle_mem_cyclesOfDimension κ hX⟩ := by
  classical
  rw [← c1_cycleClass, ← c1_cycleClass, ← c1_toLineBundleClass_fundamentalClass κ hX E,
    ← c1_toLineBundleClass_fundamentalClass κ hX D, c1_comm]

end Commutativity

end TauCeti.AlgebraicGeometry.Chow
