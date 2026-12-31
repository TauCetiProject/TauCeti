/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.AlgebraicCycle
public import TauCeti.AlgebraicGeometry.CartierDivisor.ClassGroup
public import TauCeti.AlgebraicGeometry.Chow.ClosedImmersion
public import TauCeti.AlgebraicGeometry.IdealSheaf.Noetherian
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.Topology.LocallyFinsupp.Indicator
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.Chow.TopDimension

/-!
# The first Chern class of a line bundle on cycles

Let `X` be a scheme locally of finite type over a field and `L` a line bundle on `X`. For an
integral closed subscheme `V` of dimension `k + 1`, the restriction `L|_V` is the line bundle of a
Cartier divisor `D` on `V`, and `c₁(L) ∩ [V]` is the class in `CH_k(X)` of the cycle `[D]`. Two such
divisors differ by the divisor of a rational function on `V`, so the class does not depend on `D`.

Cycles are locally finite sums `Σ_v α(v) [closure {v}]`, which may be infinite, while infinite sums
do not make sense in the Chow group. So the operation is defined by choosing a Cartier divisor `D_v`
on the reduced closure of each point `v` and forming the locally finite sum `Σ_v α(v) [D_v]` of
cycles. Another choice changes this by `Σ_v α(v) div(r_v)`, which is one rational equivalence.

## Main declarations

* `Chow.cartierIntersection`: for a family `D` of Cartier divisors on the closures of the points of
  `X`, the additive map `α ↦ Σ_v α(v) [D_v]` on cycles;
* `Chow.cartierIntersection_mem_ratEquiv`: its value is rationally equivalent to zero if every `D_v`
  is principal;
* `Chow.cartierIntersection_locallyFiniteSum`: it commutes with locally finite sums of cycles;
* `Chow.support_cartierIntersection_subset_of_stableUnderSpecialization`: it preserves being
  supported in a set stable under specialization, such as a closed set;
* `Chow.RatEquivFamily.ofSupport`: the family of rational functions `r_v ^ α(v)` on the closures of
  the points `v` of a cycle `α`, whose cycle is `Σ_v α(v) div(r_v)`;
* `Chow.cyclesC1`: the operation `c₁(L) ∩ - : Z_{k+1}(X) →+ CH_k(X)`, additive in `L`;
* `Chow.cyclesC1_eq_cycleClass`: it is computed by any family of Cartier divisors representing the
  restrictions of `L`;
* `Chow.cyclesC1_single`: `c₁(L) ∩ n[closure {v}] = n [D]` for any Cartier divisor `D` on
  the closure of `v` representing the restriction of `L`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., §2.5.
* [The Stacks Project, Section 42.25](https://stacks.math.columbia.edu/tag/02SN).
-/

public section

open AlgebraicGeometry Order Topology TopologicalSpace CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry

namespace Scheme.CartierDivisor

open Chow

variable {X : Scheme.{u}} [IsLocallyNoetherian X]
  (κ : Type u) [Field κ] [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]

include κ in
/-- Over a field, the cycle of a Cartier divisor on an integral scheme of dimension `k + 1` is a
`k`-cycle. -/
theorem toAlgebraicCycle_mem_cyclesOfDimension [IsIntegral X] (D : CartierDivisor X) {k : ℤ}
    (hX : genericPoint X ∈ pointsOfDimension X (k + 1)) :
    D.toAlgebraicCycle ∈ cyclesOfDimension X k :=
  mem_cyclesOfDimension_of_isWeilDivisor κ hX D.isWeilDivisor_toAlgebraicCycle

include κ in
/-- Over a field, the cycle of a Cartier divisor on the closure of a point of dimension `k + 1` is a
`k`-cycle. -/
theorem toAlgebraicCycle_mem_cyclesOfDimension_of_mem_pointsOfDimension {v : X}
    (D : CartierDivisor (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme)
    {k : ℤ} (hv : v ∈ pointsOfDimension X (k + 1)) :
    D.toAlgebraicCycle ∈
      cyclesOfDimension (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme k := by
  let i := (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
  let : (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme.Over (Spec (.of κ)) :=
    ⟨i ≫ X ↘ Spec (.of κ)⟩
  have : LocallyOfFiniteType
      ((vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme ↘ Spec (.of κ)) :=
    inferInstanceAs (LocallyOfFiniteType (i ≫ X ↘ Spec (.of κ)))
  exact D.toAlgebraicCycle_mem_cyclesOfDimension κ
    (genericPoint_subscheme_vanishingIdeal_closure_mem_pointsOfDimension hv)

end Scheme.CartierDivisor

namespace Chow

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

section CartierIntersection

variable (D E : ∀ v : X,
  Scheme.CartierDivisor (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme)

/-- The intersection of cycles with a family `D` of Cartier divisors on the reduced closures of the
points of `X`: the additive map sending `α = Σ_v α(v) [closure {v}]` to the locally finite sum
`Σ_v α(v) [D_v]`. -/
noncomputable def cartierIntersection : AlgebraicCycle X ℤ →+ AlgebraicCycle X ℤ :=
  Function.locallyFinsupp.linearCombination
    (fun v ↦ AlgebraicCycle.map (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
      height height (D v).toAlgebraicCycle)
    fun _ ↦ AlgebraicCycle.support_map_subschemeι_vanishingIdeal_subset _ _ _ _

/-- The coefficients of `Σ_v α(v) [D_v]`. -/
theorem cartierIntersection_apply (α : AlgebraicCycle X ℤ) (x : X) :
    cartierIntersection D α x = ∑ᶠ v, α v •
      AlgebraicCycle.map (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
        height height (D v).toAlgebraicCycle x :=
  Function.locallyFinsupp.linearCombination_apply _ _ α x

/-- The intersection of `α` with the family `D` is the locally finite sum `Σ_v α(v) [D_v]`. -/
theorem cartierIntersection_eq_locallyFiniteSum (α : AlgebraicCycle X ℤ) :
    cartierIntersection D α = Function.locallyFinsupp.locallyFiniteSum
      (fun v ↦ α v • AlgebraicCycle.map (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
        height height (D v).toAlgebraicCycle)
      (Function.locallyFinsupp.locallyFinite_support_zsmul _
        (fun _ ↦ AlgebraicCycle.support_map_subschemeι_vanishingIdeal_subset _ _ _ _) α) := by
  ext x
  rw [cartierIntersection_apply, Function.locallyFinsupp.locallyFiniteSum_apply]
  simp

/-- On a multiple `n [closure {v}]` of a single subscheme, the intersection is `n [D_v]`. -/
@[simp]
theorem cartierIntersection_single [DecidableEq X] (v : X) (n : ℤ) :
    cartierIntersection D (Function.locallyFinsuppWithin.single v n) =
      n • AlgebraicCycle.map (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
        height height (D v).toAlgebraicCycle :=
  Function.locallyFinsupp.linearCombination_single _ _ v n

/-- The intersection of a cycle supported in a set stable under specialization (for instance a
closed set) is supported in that set. -/
theorem support_cartierIntersection_subset_of_stableUnderSpecialization {α : AlgebraicCycle X ℤ}
    {Z : Set X} (hZ : StableUnderSpecialization Z) (hα : α.support ⊆ Z) :
    (cartierIntersection D α).support ⊆ Z :=
  Function.locallyFinsupp.support_linearCombination_subset_of_stableUnderSpecialization _ _ hZ hα

/-- The intersection with a family of Cartier divisors is additive in the family. -/
@[simp]
theorem cartierIntersection_add :
    cartierIntersection (D + E) = cartierIntersection D + cartierIntersection E := by
  rw [cartierIntersection, cartierIntersection, cartierIntersection,
    ← Function.locallyFinsupp.linearCombination_add _ _
      (fun _ ↦ AlgebraicCycle.support_map_subschemeι_vanishingIdeal_subset _ _ _ _)
      fun _ ↦ AlgebraicCycle.support_map_subschemeι_vanishingIdeal_subset _ _ _ _]
  congr 1
  exact funext fun v ↦ by rw [Pi.add_apply, map_add, AlgebraicCycle.map_add]

/-- The intersections of a family of Cartier divisors with a locally finite family of cycles form a
locally finite family. -/
lemma locallyFinite_support_cartierIntersection {ι : Type*} {α : ι → AlgebraicCycle X ℤ}
    (hα : LocallyFinite fun i ↦ (α i).support) :
    LocallyFinite fun i ↦ (cartierIntersection D (α i)).support :=
  Function.locallyFinsupp.locallyFinite_support_linearCombination _ _ hα

/-- The intersection with a family of Cartier divisors commutes with locally finite sums of
cycles. -/
lemma cartierIntersection_locallyFiniteSum {ι : Type*} (α : ι → AlgebraicCycle X ℤ)
    (hα : LocallyFinite fun i ↦ (α i).support) :
    cartierIntersection D (Function.locallyFinsupp.locallyFiniteSum α hα) =
      Function.locallyFinsupp.locallyFiniteSum (fun i ↦ cartierIntersection D (α i))
        (locallyFinite_support_cartierIntersection D hα) :=
  Function.locallyFinsupp.linearCombination_locallyFiniteSum _ _ α hα

/-- The intersection with a family of Cartier divisors, bundled as an additive map in the
family. -/
noncomputable def cartierIntersectionHom :
    (∀ v : X, Scheme.CartierDivisor (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme) →+
      AlgebraicCycle X ℤ →+ AlgebraicCycle X ℤ :=
  AddMonoidHom.mk' cartierIntersection cartierIntersection_add

/-- The bundled intersection sends a family `D` to `cartierIntersection D`. -/
@[simp]
theorem cartierIntersectionHom_apply : cartierIntersectionHom D = cartierIntersection D :=
  (rfl)

/-- The intersection with the zero family of Cartier divisors is zero. -/
@[simp]
theorem cartierIntersection_zero :
    cartierIntersection (0 : ∀ v : X,
      Scheme.CartierDivisor (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme) = 0 := by
  rw [← cartierIntersectionHom_apply, map_zero]

/-- The intersection with the negative of a family of Cartier divisors is the negative of the
intersection. -/
@[simp]
theorem cartierIntersection_neg : cartierIntersection (-D) = -cartierIntersection D := by
  simp only [← cartierIntersectionHom_apply, map_neg]

/-- The intersection with a difference of families of Cartier divisors is the difference of the
intersections. -/
@[simp]
theorem cartierIntersection_sub :
    cartierIntersection (D - E) = cartierIntersection D - cartierIntersection E := by
  simp only [← cartierIntersectionHom_apply, map_sub]

variable {D E} in
/-- The intersection of `α` with a family of Cartier divisors depends only on the divisors on the
closures of the points of the support of `α`. -/
theorem cartierIntersection_congr {α : AlgebraicCycle X ℤ} (h : ∀ v ∈ α.support, D v = E v) :
    cartierIntersection D α = cartierIntersection E α := by
  ext x
  rw [cartierIntersection_apply, cartierIntersection_apply]
  refine finsum_congr fun v ↦ ?_
  by_cases hv : α v = 0
  · rw [hv, zero_smul, zero_smul]
  · rw [h v hv]

/-- The coefficient of `Σ_v α(v) [D_v]` at `x` only depends on the coefficients of `α` at the points
specializing to `x`. -/
theorem cartierIntersection_indicator_specializes_apply (α : AlgebraicCycle X ℤ) (x : X) :
    cartierIntersection D (Function.locallyFinsupp.indicator α {v | v ⤳ x}) x =
      cartierIntersection D α x := by
  classical
  rw [cartierIntersection_apply, cartierIntersection_apply]
  refine finsum_congr fun v ↦ ?_
  by_cases hv : v ⤳ x
  · rw [Function.locallyFinsupp.indicator_apply, Set.indicator_of_mem (by exact hv)]
  · rw [AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ fun hx ↦
      hv ((mem_range_subschemeι_vanishingIdeal_closure_singleton_iff v x).mp hx), smul_zero,
      smul_zero]

/-- A `(k + 1)`-cycle `α` and a nonzero rational function `r v` on the closure of each point `v`
give a rational equivalence: the closures of the points `v` of the support of `α`, with the rational
functions `(r v) ^ α(v)`. Its cycle is `Σ_v α(v) div (r v)` (`RatEquivFamily.cycle_ofSupport`). It
is exposed because its index type is the support of `α`. -/
@[expose] noncomputable def RatEquivFamily.ofSupport {k : ℤ} (α : cyclesOfDimension X (k + 1))
    (r : ∀ v : X, (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme.functionFieldˣ) :
    RatEquivFamily X k where
  ι := (α : AlgebraicCycle X ℤ).support
  W v := (vanishingIdeal ⟨closure {v.val}, isClosed_closure⟩).subscheme
  i v := (vanishingIdeal ⟨closure {v.val}, isClosed_closure⟩).subschemeι
  genericPoint_mem v := by
    exact genericPoint_subscheme_vanishingIdeal_closure_mem_pointsOfDimension
      (mem_cyclesOfDimension_iff.mp α.property v.property)
  r v := r v ^ (α : AlgebraicCycle X ℤ) v
  locallyFinite := by
    have h := ((α : AlgebraicCycle X ℤ).locallyFiniteSupport.locallyFinite_support).closure
    simp only [range_subschemeι, coe_support_vanishingIdeal, Closeds.coe_mk]
    exact h

/-- The summand of `RatEquivFamily.ofSupport α r` at a point `v` of the support of `α` is
`α(v) div (r v)`. -/
lemma RatEquivFamily.component_ofSupport_apply {k : ℤ} (α : cyclesOfDimension X (k + 1))
    (r : ∀ v : X, (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme.functionFieldˣ)
    (v : (α : AlgebraicCycle X ℤ).support) (x : X) :
    (RatEquivFamily.ofSupport α r).component v x = (α : AlgebraicCycle X ℤ) v •
      AlgebraicCycle.map (vanishingIdeal ⟨closure {v.val}, isClosed_closure⟩).subschemeι
        height height (AlgebraicCycle.div (r v)) x := by
  by_cases hx : x ∈ Set.range (vanishingIdeal ⟨closure {v.val}, isClosed_closure⟩).subschemeι
  · obtain ⟨y, rfl⟩ := hx
    refine ((RatEquivFamily.ofSupport α r).component_apply v y).trans ?_
    rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion, AlgebraicCycle.div_apply,
      smul_eq_mul, ← Scheme.ord_zpow, ← Units.val_zpow_eq_zpow_val]
    -- The rational function of the family at `v` is `r v ^ α v`, by definition.
    rfl
  · rw [AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hx, smul_zero]
    exact (RatEquivFamily.ofSupport α r).component_apply_eq_zero_of_notMem_range v hx

/-- If the Cartier divisor `D v` is the principal divisor of `r v` for each point `v` of the support
of `α`, the cycle of `RatEquivFamily.ofSupport α r` is the intersection `Σ_v α(v) [D_v]`. -/
theorem RatEquivFamily.cycle_ofSupport {k : ℤ} (α : cyclesOfDimension X (k + 1))
    {r : ∀ v : X, (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme.functionFieldˣ}
    (hr : ∀ v ∈ (α : AlgebraicCycle X ℤ).support, Scheme.principalCartierDivisor _ (r v) = D v) :
    (RatEquivFamily.ofSupport α r).cycle = cartierIntersection D α := by
  classical
  ext x
  rw [RatEquivFamily.cycle_apply, cartierIntersection_apply]
  refine (finsum_congr fun v ↦ RatEquivFamily.component_ofSupport_apply α r v x).trans ?_
  refine (finsum_set_coe_eq_finsum_mem (α : AlgebraicCycle X ℤ).support (f := fun v ↦
    (α : AlgebraicCycle X ℤ) v •
      AlgebraicCycle.map (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
        height height (AlgebraicCycle.div (r v)) x)).trans ?_
  refine finsum_congr fun v ↦ ?_
  by_cases hv : v ∈ (α : AlgebraicCycle X ℤ).support
  · rw [finsum_eq_if, ite_eq_left hv, ← hr v hv,
      Scheme.CartierDivisor.toAlgebraicCycle_principalCartierDivisor]
  · rw [finsum_eq_if, ite_eq_right hv, Function.notMem_support.mp hv, zero_smul]

/-- **Principal divisors give rational equivalences.** For a `(k + 1)`-cycle `α` and a family of
principal Cartier divisors on the closures of the points of its support, the cycle
`Σ_v α(v) [D_v]` is rationally equivalent to zero. -/
theorem cartierIntersection_mem_ratEquiv {k : ℤ} (α : cyclesOfDimension X (k + 1))
    (hD : ∀ v ∈ (α : AlgebraicCycle X ℤ).support,
      D v ∈ Scheme.CartierDivisor.principalSubgroup _)
    {β : cyclesOfDimension X k} (hβ : (β : AlgebraicCycle X ℤ) = cartierIntersection D α) :
    β ∈ RatEquiv X k := by
  choose! r hr using fun v hv ↦ Scheme.CartierDivisor.mem_principalSubgroup.mp (hD v hv)
  exact mem_ratEquiv_iff.mpr ⟨.ofSupport α r, by rw [RatEquivFamily.cycle_ofSupport D α hr, hβ]⟩

end CartierIntersection

section Field

variable (κ : Type u) [Field κ] [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]

include κ in
/-- Over a field, the intersection of a `(k + 1)`-cycle with a family of Cartier divisors is a
`k`-cycle. -/
theorem cartierIntersection_mem_cyclesOfDimension {k : ℤ}
    (D : ∀ v : X, Scheme.CartierDivisor (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme)
    {α : AlgebraicCycle X ℤ} (hα : α ∈ cyclesOfDimension X (k + 1)) :
    cartierIntersection D α ∈ cyclesOfDimension X k :=
  mem_cyclesOfDimension_iff.mpr <|
    (Function.locallyFinsupp.support_linearCombination_subset _ _ α).trans <|
      Set.iUnion₂_subset fun v hv ↦ by
        have h := (cyclesPushforward (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
          ⟨_, (D v).toAlgebraicCycle_mem_cyclesOfDimension_of_mem_pointsOfDimension κ
            (mem_cyclesOfDimension_iff.mp hα hv)⟩).property
        rw [coe_cyclesPushforward] at h
        exact mem_cyclesOfDimension_iff.mp h

/-- Over a field, the intersection `Z_{k+1}(X) →+ Z_k(X)` with a family of Cartier divisors on the
closures of the points of `X`. -/
noncomputable def cyclesCartierIntersection (k : ℤ)
    (D : ∀ v : X,
      Scheme.CartierDivisor (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme) :
    cyclesOfDimension X (k + 1) →+ cyclesOfDimension X k :=
  ((cartierIntersection D).comp (cyclesOfDimension X (k + 1)).subtype).codRestrict _
    fun α ↦ cartierIntersection_mem_cyclesOfDimension κ D α.property

/-- The underlying cycle of the intersection of a `(k + 1)`-cycle with a family of Cartier
divisors. -/
@[simp]
theorem coe_cyclesCartierIntersection (k : ℤ)
    (D : ∀ v : X, Scheme.CartierDivisor (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme)
    (α : cyclesOfDimension X (k + 1)) :
    (cyclesCartierIntersection κ k D α : AlgebraicCycle X ℤ) = cartierIntersection D α :=
  (rfl)

/-- Two families of Cartier divisors with the same line bundles on the closures of the points of the
support of a cycle have rationally equivalent intersections with the cycle. -/
theorem cycleClass_cyclesCartierIntersection_congr {k : ℤ}
    {D E : ∀ v : X,
      Scheme.CartierDivisor (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme}
    {α : cyclesOfDimension X (k + 1)} (h : ∀ v ∈ (α : AlgebraicCycle X ℤ).support,
      (D v).toLineBundleClass = (E v).toLineBundleClass) :
    cycleClass (cyclesCartierIntersection κ k D α) =
      cycleClass (cyclesCartierIntersection κ k E α) := by
  refine cycleClass_eq_cycleClass_iff.mpr
    (cartierIntersection_mem_ratEquiv (D - E) α (fun v hv ↦ ?_) ?_)
  · exact Scheme.CartierDivisor.mem_principalSubgroup.mpr
      (Scheme.CartierDivisor.toLineBundleClass_eq_iff.mp (h v hv))
  · rw [AddSubgroup.coe_sub, coe_cyclesCartierIntersection, coe_cyclesCartierIntersection,
      cartierIntersection_sub, sub_apply]

/-- **The first Chern class on cycles**: the operation `c₁(L) ∩ - : Z_{k+1}(X) →+ CH_k(X)` of a line
bundle class on a scheme locally of finite type over a field. It sends `[closure {v}]` to the class
of the cycle of any Cartier divisor on the closure of `v` whose line bundle is the restriction of
`L`, and is extended to locally finite sums (Fulton, *Intersection Theory*, §2.5;
[Stacks, Section 42.25](https://stacks.math.columbia.edu/tag/02SN)). -/
noncomputable def cyclesC1 (k : ℤ) (a : LineBundleClass X) :
    cyclesOfDimension X (k + 1) →+ ChowGroup X k :=
  cycleClass.comp <| cyclesCartierIntersection κ k fun v ↦
    (Scheme.CartierDivisor.toLineBundleClass_surjective (LineBundleClass.pullback
      (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι a)).choose

/-- **Independence of the Cartier divisors.** `c₁(L) ∩ α` is the class of `Σ_v α(v) [D_v]` for any
Cartier divisors `D_v` representing the restrictions of `L` to the closures of the points of the
support of `α` (Fulton, *Intersection Theory*, §2.5;
[Stacks, Section 42.25](https://stacks.math.columbia.edu/tag/02SN)). -/
theorem cyclesC1_eq_cycleClass {k : ℤ} {a : LineBundleClass X} {α : cyclesOfDimension X (k + 1)}
    {D : ∀ v : X,
      Scheme.CartierDivisor (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme}
    (hD : ∀ v ∈ (α : AlgebraicCycle X ℤ).support, (D v).toLineBundleClass =
      LineBundleClass.pullback (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι a) :
    cyclesC1 κ k a α = cycleClass (cyclesCartierIntersection κ k D α) :=
  cycleClass_cyclesCartierIntersection_congr κ fun v hv ↦
    (Scheme.CartierDivisor.toLineBundleClass_surjective _).choose_spec.trans (hD v hv).symm

/-- `c₁(L) ∩ n[closure {v}] = n [D]` for any Cartier divisor `D` on the closure of `v` whose line
bundle is the restriction of `L`. -/
theorem cyclesC1_single [DecidableEq X] {k : ℤ} {a : LineBundleClass X} {v : X}
    (hv : v ∈ pointsOfDimension X (k + 1))
    {D : Scheme.CartierDivisor (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme}
    (hD : D.toLineBundleClass =
      LineBundleClass.pullback (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι a)
    (n : ℤ) :
    cyclesC1 κ k a
        ⟨Function.locallyFinsuppWithin.single v n, single_mem_cyclesOfDimension hv n⟩ =
      n • ChowGroup.pushforward (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
        (cycleClass ⟨D.toAlgebraicCycle,
          D.toAlgebraicCycle_mem_cyclesOfDimension_of_mem_pointsOfDimension κ hv⟩) := by
  have hsupp (w : X)
      (hw : w ∈ (Function.locallyFinsuppWithin.single v n : AlgebraicCycle X ℤ).support) :
      w = v := by
    by_contra h
    exact hw (by simp [Function.locallyFinsuppWithin.single_apply, h])
  -- Extend `D` by zero to a family.
  rw [cyclesC1_eq_cycleClass κ (D := Function.update 0 v D) (fun w hw ↦ by
      obtain rfl := hsupp w hw
      rwa [Function.update_self]),
    ChowGroup.pushforward_cycleClass, ← map_zsmul]
  congr 1
  ext x
  simp [coe_cyclesPushforward]

/-- `c₁(L ⊗ M) ∩ - = c₁(L) ∩ - + c₁(M) ∩ -`. -/
@[simp]
theorem cyclesC1_mul (k : ℤ) (a b : LineBundleClass X) :
    cyclesC1 κ k (a * b) = cyclesC1 κ k a + cyclesC1 κ k b := by
  ext α
  choose D hD using fun v : X ↦ Scheme.CartierDivisor.toLineBundleClass_surjective
    (LineBundleClass.pullback (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι a)
  choose E hE using fun v : X ↦ Scheme.CartierDivisor.toLineBundleClass_surjective
    (LineBundleClass.pullback (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι b)
  rw [add_apply, cyclesC1_eq_cycleClass κ fun v _ ↦ hD v,
    cyclesC1_eq_cycleClass κ fun v _ ↦ hE v, cyclesC1_eq_cycleClass κ (D := D + E) fun v _ ↦ by
      rw [Pi.add_apply, Scheme.CartierDivisor.toLineBundleClass_add, hD, hE,
        LineBundleClass.pullback_mul],
    ← map_add]
  congr 1
  ext x
  simp

/-- The first Chern class on cycles as an additive map from the Picard group. -/
noncomputable def cyclesC1Hom (k : ℤ) :
    Additive (LineBundleClass X) →+ cyclesOfDimension X (k + 1) →+ ChowGroup X k :=
  AddMonoidHom.mk' (fun a ↦ cyclesC1 κ k a.toMul) fun a b ↦ cyclesC1_mul κ k a.toMul b.toMul

/-- The bundled first Chern class sends the class of `L` to `c₁(L) ∩ -`. -/
@[simp]
theorem cyclesC1Hom_apply (k : ℤ) (a : Additive (LineBundleClass X)) :
    cyclesC1Hom κ k a = cyclesC1 κ k a.toMul :=
  (rfl)

/-- `c₁(𝒪_X) ∩ - = 0`. -/
@[simp]
theorem cyclesC1_one (k : ℤ) : cyclesC1 κ k (1 : LineBundleClass X) = 0 := by
  simpa only [cyclesC1Hom_apply, toMul_zero] using map_zero (cyclesC1Hom (X := X) κ k)

/-- `c₁(L⁻¹) ∩ - = -(c₁(L) ∩ -)`. -/
@[simp]
theorem cyclesC1_inv (k : ℤ) (a : LineBundleClass X) : cyclesC1 κ k a⁻¹ = -cyclesC1 κ k a := by
  simpa only [cyclesC1Hom_apply, toMul_neg, toMul_ofMul] using
    map_neg (cyclesC1Hom κ k) (Additive.ofMul a)

end Field

end Chow

end TauCeti.AlgebraicGeometry
