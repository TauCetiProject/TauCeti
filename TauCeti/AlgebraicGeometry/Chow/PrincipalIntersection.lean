/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.FirstChernClass
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Scheme.Stalk.MinimalPrimes
import TauCeti.RingTheory.Length.MinimalPrimes
import TauCeti.RingTheory.OrderOfVanishing

/-!
# Intersecting cycles with a function

A global function `f` on a locally Noetherian scheme `X` cuts every integral closed subscheme `V` on
which it does not vanish in the principal divisor `div (f|_V)`. Extending by linearity gives an
operation `α ↦ f · α` on cycles. It refines the action of the first Chern class of the trivial line
bundle: that class is zero, but `f · α` is a well-defined cycle supported on the zero locus of `f`.
When this zero locus is a closed subscheme `i : D ⟶ X` cut out by a non-zero-divisor, `f · α` is the
pushforward of the Gysin pullback `i^* α`. So `f · α` gives pullbacks to principal divisors on the
level of cycles, for cycles meeting the divisor properly.

If `f` vanishes on `V` we put `f · [V] = 0`. With this convention `f · α` is additive in `α`, but
the formula `(f g) · α = f · α + g · α` needs `f` and `g` to be nonzero on the components of `α`
(`Chow.principalIntersection_mul`). On an integral scheme and for `f ≠ 0`, this is the intersection
with the `P`-divisor of zeros of `f` (`TauCeti.AlgebraicGeometry.PDivisor.intersection`). Here `X`
may be reducible or nonreduced and `f` may vanish on components, so that `f` can be pulled back
along every closed immersion.

The main theorem is that `f · (g · α) = g · (f · α)`, as cycles, when `f`, `g` and `α` meet
properly. On an integral scheme and at a point `z` of codimension two, this says
`Σ_y ord_y(f) · ord_{𝒪_z/𝔭_y}(g) = Σ_y ord_y(g) · ord_{𝒪_z/𝔭_y}(f)`,
the sums running over the points `y` of codimension one specializing to `z`. This is an identity of
lengths over the two-dimensional local ring `𝒪_z`
(`TauCeti.finsum_ord_localization_mul_ord_quotient_comm`).

## Main declarations

* `Chow.principalIntersection`: the additive map `α ↦ f · α` on cycles;
* `Chow.principalIntersection_single_apply`: the coefficients of `f · [W]` are the orders of
  vanishing of `f|_W`;
* `Chow.map_principalIntersection`: the projection formula `i_* (i^* f · α) = f · i_* α` for a
  closed immersion `i`;
* `Chow.principalIntersection_mem_cyclesOfDimension`: over a field, `f · α` has dimension one less
  than `α`;
* `Chow.principalIntersection_comm`: `f · (g · α) = g · (f · α)` when `f`, `g` and `α` meet
  properly.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., §2.3, Theorem 2.4 and
  Appendix A.2. Fulton works up to rational equivalence; equality of cycles is Case 1 of the proof
  of Theorem 2.4.
-/

public section

open AlgebraicGeometry Order Topology TopologicalSpace CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

open Classical in
/-- The divisor on the closure of `v` of the restriction of a global function `f`, or zero if this
restriction vanishes. -/
private noncomputable def restrictDivisor (f : Γ(X, ⊤)) (v : X) :
    Scheme.CartierDivisor (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme :=
  if h : Scheme.germToFunctionField _ ⊤
      ((vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι.appTop f) = 0 then 0
  else Scheme.principalCartierDivisor _ (Units.mk0 _ h)

omit [IsLocallyNoetherian X] in
/-- The restriction of `f` to the closure of `v` is zero exactly when `f` vanishes at `v`. -/
private lemma germToFunctionField_appTop_eq_zero_iff {f : Γ(X, ⊤)} {v : X} :
    Scheme.germToFunctionField _ ⊤
      ((vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι.appTop f) = 0 ↔
        v ∉ X.basicOpen f := by
  let W := (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme
  let i : W ⟶ X := (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
  have h : genericPoint W ∈ W.basicOpen (i.appTop f) ↔ i (genericPoint W) ∈ X.basicOpen f := by
    rw [← Scheme.preimage_basicOpen_top]
    rfl
  rw [subschemeι_genericPoint_vanishingIdeal_closure_singleton, W.mem_basicOpen_top] at h
  exact (isUnit_iff_ne_zero.symm.trans h).not_right

/-- The coefficients of `restrictDivisor f v` are orders of vanishing, also when `f` vanishes on the
closure of `v`, since `Scheme.ord 0 = 0`. -/
private lemma toAlgebraicCycle_restrictDivisor (f : Γ(X, ⊤)) (v : X)
    (w : (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme) :
    (restrictDivisor f v).toAlgebraicCycle w = Scheme.ord (Scheme.germToFunctionField _ ⊤
      ((vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι.appTop f)) w := by
  rw [restrictDivisor]
  split_ifs with h
  · simp [h]
  · rw [Scheme.CartierDivisor.toAlgebraicCycle_principalCartierDivisor, AlgebraicCycle.div_apply,
      Units.val_mk0]

/-- The intersection `f · α` of a cycle `α = Σ_v α(v) [closure {v}]` with a global function `f`: the
locally finite sum `Σ_v α(v) div (f|_{closure {v}})`, where the terms for which `f` vanishes on the
closure of `v` are omitted. -/
noncomputable def principalIntersection (f : Γ(X, ⊤)) : AlgebraicCycle X ℤ →+ AlgebraicCycle X ℤ :=
  cartierIntersection (restrictDivisor f)

/-- The coefficients of `f · α` in terms of those of the intersections with single points. -/
theorem principalIntersection_apply [DecidableEq X] (f : Γ(X, ⊤)) (α : AlgebraicCycle X ℤ) (x : X) :
    principalIntersection f α x =
      ∑ᶠ v, α v * principalIntersection f (Function.locallyFinsuppWithin.single v 1) x := by
  rw [principalIntersection, cartierIntersection_apply]
  simp

/-- For an integral closed subscheme `j : W ⟶ X`, the coefficient of `f · [W]` at a point of `W` is
the order of vanishing there of the restriction of `f` to `W`. -/
theorem principalIntersection_single_apply [DecidableEq X] (f : Γ(X, ⊤)) {W : Scheme.{u}}
    [IsIntegral W] [IsLocallyNoetherian W] (j : W ⟶ X) [IsClosedImmersion j] (w : W) :
    principalIntersection f (Function.locallyFinsuppWithin.single (j (genericPoint W)) 1) (j w) =
      W.ord (W.germToFunctionField ⊤ (j.appTop f)) w := by
  have hr : Set.range j = (⟨closure {j (genericPoint W)}, isClosed_closure⟩ : Closeds X) := by
    have h := (genericPoint_spec W).image j.continuous
    rw [Set.image_univ, j.isClosedEmbedding.isClosed_range.closure_eq] at h
    exact h.symm
  let e := IsClosedImmersion.lift (vanishingIdeal
      ⟨closure {j (genericPoint W)}, isClosed_closure⟩).subschemeι j
    (by simpa using vanishingIdeal_le_ker_of_range_subset j hr.le)
  have he : e ≫ (vanishingIdeal ⟨closure {j (genericPoint W)}, isClosed_closure⟩).subschemeι = j :=
    IsClosedImmersion.lift_fac _ _ _
  have : IsIso e := j.isIso_lift_subschemeι_vanishingIdeal hr
  have hw : j w = (vanishingIdeal ⟨closure {j (genericPoint W)}, isClosed_closure⟩).subschemeι
      (e w) := by rw [← Scheme.Hom.comp_apply, he]
  rw [principalIntersection, cartierIntersection_single, one_smul, hw,
    AlgebraicCycle.map_height_apply_of_isClosedImmersion, toAlgebraicCycle_restrictDivisor,
    ← e.ord_functionFieldMap_of_isIso_stalkMap, ← CommRingCat.comp_apply,
    e.germToFunctionField_functionFieldMap ⊤]
  have h := congr($(congrArg Scheme.Hom.appTop he).hom f)
  rw [Scheme.Hom.comp_appTop] at h
  rw [← h]
  rfl

/-- The intersection of `f` with the closure of `v` is supported on that closure. -/
theorem principalIntersection_single_apply_of_not_specializes [DecidableEq X] (f : Γ(X, ⊤))
    {v x : X} (h : ¬ v ⤳ x) :
    principalIntersection f (Function.locallyFinsuppWithin.single v 1) x = 0 := by
  rw [principalIntersection, cartierIntersection_single, one_smul]
  exact AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _
    ((mem_range_subschemeι_vanishingIdeal_closure_singleton_iff v x).not.mpr h)

/-- On an integral scheme, `f · [X]` is the divisor of `f`. -/
@[simp]
theorem principalIntersection_single_genericPoint_apply [DecidableEq X] [IsIntegral X]
    (f : Γ(X, ⊤)) (x : X) :
    principalIntersection f (Function.locallyFinsuppWithin.single (genericPoint X) 1) x =
      X.ord (X.germToFunctionField ⊤ f) x := by
  simpa using principalIntersection_single_apply f (𝟙 X) x

/-- The coefficient of `f · [closure {v}]` at a point of the reduced closure of `v` is the order of
vanishing there of the restriction of `f`. -/
theorem principalIntersection_single_subschemeι_apply [DecidableEq X] (f : Γ(X, ⊤)) {v : X}
    (w : (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme) :
    principalIntersection f (Function.locallyFinsuppWithin.single v 1)
        ((vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι w) =
      Scheme.ord (Scheme.germToFunctionField _ ⊤
        ((vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι.appTop f)) w := by
  simpa only [subschemeι_genericPoint_vanishingIdeal_closure_singleton] using
    principalIntersection_single_apply f
      (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι w

/-- A function has order zero at the points where it does not vanish. -/
private lemma ord_germToFunctionField_eq_zero_of_mem_basicOpen [IsIntegral X] {f : Γ(X, ⊤)} {x : X}
    (hx : x ∈ X.basicOpen f) : X.ord (X.germToFunctionField ⊤ f) x = 0 := by
  by_cases hc : coheight x = 1
  · rw [← X.algebraMap_germ_eq_germToFunctionField (x := x) trivial,
      Scheme.ord_algebraMap_stalk hc,
      Ring.ord_of_isUnit ((X.mem_basicOpen_top f x).mp hx)]
    rfl
  · exact Scheme.ord_eq_zero_of_coheight_neq_one hc _

/-- A point at which `f · [closure {v}]` has a nonzero coefficient is a zero of `f` of codimension
one in the closure of `v`. -/
private lemma exists_of_principalIntersection_single_apply_ne_zero [DecidableEq X] {f : Γ(X, ⊤)}
    {v x : X} (h : principalIntersection f (Function.locallyFinsuppWithin.single v 1) x ≠ 0) :
    v ⤳ x ∧ x ∉ X.basicOpen f ∧
      ∃ w : (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme,
        (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι w = x ∧ coheight w = 1 := by
  have hvx : v ⤳ x :=
    not_not.mp fun hvx ↦ h (principalIntersection_single_apply_of_not_specializes f hvx)
  obtain ⟨w, rfl⟩ := (mem_range_subschemeι_vanishingIdeal_closure_singleton_iff v x).mpr hvx
  rw [principalIntersection_single_subschemeι_apply] at h
  refine ⟨hvx, fun hw ↦ h (ord_germToFunctionField_eq_zero_of_mem_basicOpen ?_), w, rfl,
    not_not.mp fun hc ↦ h (Scheme.ord_eq_zero_of_coheight_neq_one hc _)⟩
  rw [← Scheme.preimage_basicOpen_top]
  exact hw

private lemma exists_of_mem_support_principalIntersection [DecidableEq X] {f : Γ(X, ⊤)}
    {α : AlgebraicCycle X ℤ} {x : X} (hx : x ∈ (principalIntersection f α).support) :
    ∃ v ∈ α.support,
      principalIntersection f (Function.locallyFinsuppWithin.single v 1) x ≠ 0 := by
  rw [Function.mem_support, principalIntersection_apply] at hx
  obtain ⟨v, hv⟩ := exists_ne_zero_of_finsum_ne_zero hx
  exact ⟨v, left_ne_zero_of_mul hv, right_ne_zero_of_mul hv⟩

/-- The intersection `f · α` is supported on the zero locus of `f`. -/
theorem support_principalIntersection_subset (f : Γ(X, ⊤)) (α : AlgebraicCycle X ℤ) :
    (principalIntersection f α).support ⊆ (X.basicOpen f : Set X)ᶜ := fun x hx ↦ by
  classical
  obtain ⟨v, -, h⟩ := exists_of_mem_support_principalIntersection hx
  exact (exists_of_principalIntersection_single_apply_ne_zero h).2.1

/-- If `f` vanishes on the closures of all points of `α`, then `f · α = 0`, by convention. -/
theorem principalIntersection_eq_zero {f : Γ(X, ⊤)} {α : AlgebraicCycle X ℤ}
    (h : ∀ v ∈ α.support, v ∉ X.basicOpen f) : principalIntersection f α = 0 := by
  have hD (v : X) (hv : v ∈ α.support) :
      restrictDivisor f v = (0 : ∀ v : X, Scheme.CartierDivisor
        (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme) v :=
    dite_eq_left (germToFunctionField_appTop_eq_zero_iff.mpr (h v hv))
  rw [principalIntersection, cartierIntersection_congr hD, cartierIntersection_zero, zero_apply]

/-- `(f g) · α = f · α + g · α` if neither `f` nor `g` vanishes at a point of `α`. -/
theorem principalIntersection_mul {f g : Γ(X, ⊤)} {α : AlgebraicCycle X ℤ}
    (hf : ∀ v ∈ α.support, v ∈ X.basicOpen f) (hg : ∀ v ∈ α.support, v ∈ X.basicOpen g) :
    principalIntersection (f * g) α = principalIntersection f α + principalIntersection g α := by
  have hD (v : X) (hv : v ∈ α.support) :
      restrictDivisor (f * g) v = (restrictDivisor f + restrictDivisor g) v := by
    have hne {s : Γ(X, ⊤)} (hs : v ∈ X.basicOpen s) :=
      mt germToFunctionField_appTop_eq_zero_iff.mp (not_not.mpr hs)
    have hfg : v ∈ X.basicOpen (f * g) := by
      rw [Scheme.basicOpen_mul]
      exact ⟨hf v hv, hg v hv⟩
    rw [Pi.add_apply, restrictDivisor, restrictDivisor, restrictDivisor, dite_eq_right (hne hfg),
      dite_eq_right (hne (hf v hv)), dite_eq_right (hne (hg v hv)),
      ← Scheme.principalCartierDivisor_mul]
    congr 1
    exact Units.ext (by simp only [Units.val_mk0, Units.val_mul, map_mul])
  rw [principalIntersection, cartierIntersection_congr hD, cartierIntersection_add,
    add_apply, principalIntersection, principalIntersection]

/-- The intersection with the zero function is zero. -/
@[simp]
theorem principalIntersection_zero : principalIntersection (0 : Γ(X, ⊤)) = 0 := by
  ext1 α
  exact principalIntersection_eq_zero fun v _ ↦ by simp

/-- The projection formula `map_principalIntersection` for a single point. -/
private lemma principalIntersection_single_apply_map [DecidableEq X] {Y : Scheme.{u}}
    [DecidableEq Y] [IsLocallyNoetherian Y] (i : Y ⟶ X) [IsClosedImmersion i] (f : Γ(X, ⊤))
    (v y : Y) :
    principalIntersection f (Function.locallyFinsuppWithin.single (i v) 1) (i y) =
      principalIntersection (i.appTop f) (Function.locallyFinsuppWithin.single v 1) y := by
  by_cases hvy : v ⤳ y
  · obtain ⟨w, rfl⟩ := (mem_range_subschemeι_vanishingIdeal_closure_singleton_iff v y).mpr hvy
    have h := principalIntersection_single_apply f
      ((vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι ≫ i) w
    simp only [Scheme.Hom.comp_apply, subschemeι_genericPoint_vanishingIdeal_closure_singleton]
      at h
    rw [h, principalIntersection_single_subschemeι_apply, Scheme.Hom.comp_appTop]
    rfl
  · rw [principalIntersection_single_apply_of_not_specializes _ hvy,
      principalIntersection_single_apply_of_not_specializes _
        (i.isClosedEmbedding.isInducing.specializes_iff.not.mpr hvy)]

/-- **Projection formula for a closed immersion.** For a closed immersion `i : Y ⟶ X` and a function
`f` on `X`, `i_* (i^* f · α) = f · i_* α`. -/
theorem map_principalIntersection {Y : Scheme.{u}} [IsLocallyNoetherian Y] (i : Y ⟶ X)
    [IsClosedImmersion i] (f : Γ(X, ⊤)) (α : AlgebraicCycle Y ℤ) :
    AlgebraicCycle.map i height height (principalIntersection (i.appTop f) α) =
      principalIntersection f (AlgebraicCycle.map i height height α) := by
  classical
  ext x
  have hα {v : X} (hv : v ∉ Set.range i) : AlgebraicCycle.map i height height α v = 0 :=
    AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hv
  rw [principalIntersection_apply]
  by_cases hx : x ∈ Set.range i
  · obtain ⟨y, rfl⟩ := hx
    rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion, principalIntersection_apply,
      ← finsum_comp_eq_of_injective i.isClosedEmbedding.injective _
        fun v hv ↦ by rw [hα hv, zero_mul]]
    exact finsum_congr fun v ↦ by
      rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion,
        principalIntersection_single_apply_map]
  · rw [AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hx, eq_comm]
    refine finsum_eq_zero_of_forall_eq_zero fun v ↦ ?_
    by_cases hv : v ∈ Set.range i
    · rw [principalIntersection_single_apply_of_not_specializes _ fun h ↦
        hx (h.mem_closed i.isClosedEmbedding.isClosed_range hv), mul_zero]
    · rw [hα hv, zero_mul]

section Field

variable (κ : Type u) [Field κ] [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]

include κ in
/-- Over a field, intersecting with a function lowers the dimension of a cycle by one. -/
theorem principalIntersection_mem_cyclesOfDimension (f : Γ(X, ⊤)) {k : ℤ} {α : AlgebraicCycle X ℤ}
    (hα : α ∈ cyclesOfDimension X (k + 1)) : principalIntersection f α ∈ cyclesOfDimension X k :=
  cartierIntersection_mem_cyclesOfDimension κ _ hα

include κ in
/-- Over a field, every point of `f · α` is a zero of `f` of codimension one in the closure of a
point of `α`. -/
theorem exists_height_add_one_eq_of_mem_support_principalIntersection {f : Γ(X, ⊤)}
    {α : AlgebraicCycle X ℤ} {x : X} (hx : x ∈ (principalIntersection f α).support) :
    ∃ v ∈ α.support, v ⤳ x ∧ x ∉ X.basicOpen f ∧ height x + 1 = height v := by
  classical
  obtain ⟨v, hv, h⟩ := exists_of_mem_support_principalIntersection hx
  obtain ⟨hvx, hxf, w, rfl, hw⟩ := exists_of_principalIntersection_single_apply_ne_zero h
  refine ⟨v, hv, hvx, hxf, ?_⟩
  have h := coheight_add_height_subschemeι_vanishingIdeal_closure_singleton κ v w
  rw [hw] at h
  rw [add_comm]
  exact_mod_cast h

end Field

/-- The coefficient of `f · [closure {v}]` at a point `x` of codimension one in the closure of `v`,
computed in the quotient of the local ring of `X` at `x` by the prime of `v`. -/
private lemma principalIntersection_single_apply_eq_toNat_ord [DecidableEq X] (f : Γ(X, ⊤))
    {v x : X} (h : v ⤳ x) {w : (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme}
    (hwx : (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι w = x)
    (hw : coheight w = 1) :
    principalIntersection f (Function.locallyFinsuppWithin.single v 1) x =
      (Ring.ord (X.presheaf.stalk x ⧸ (IsLocalRing.maximalIdeal (X.presheaf.stalk v)).comap
        (X.presheaf.stalkSpecializes h).hom)
          (Ideal.Quotient.mk _ (X.presheaf.germ ⊤ x trivial f))).toNat := by
  subst hwx
  let i := (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
  have hgerm : (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme.presheaf.germ ⊤ w
      trivial (i.appTop f) =
      i.stalkMap w (X.presheaf.germ ⊤ (i w) trivial f) :=
    (Scheme.Hom.germ_stalkMap_apply i ⊤ w trivial f).symm
  have hI := stalkIdeal_vanishingIdeal_closure_singleton_of_specializes h
  rw [principalIntersection_single_subschemeι_apply,
    ← Scheme.algebraMap_germ_eq_germToFunctionField _ (x := w) trivial,
    Scheme.ord_algebraMap_stalk hw]
  congr 2
  exact (congrArg _ hgerm).trans <|
    (congrArg _ (stalkQuotientStalkIdealEquiv_mk _ w _).symm).trans <|
    (TauCeti.Ring.ord_ringEquiv (stalkQuotientStalkIdealEquiv _ w) _).trans <| by
      rw [← TauCeti.Ring.ord_ringEquiv (Ideal.quotEquivOfEq hI), Ideal.quotEquivOfEq_mk]

section Comm

variable (κ : Type u) [Field κ] [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]

omit [IsLocallyNoetherian X] in
include κ in
/-- On an irreducible scheme over a field, a point `z` of codimension two has codimension one in the
closure of every point `y ⤳ z` of codimension one, by the dimension formula. -/
private lemma exists_subschemeι_eq_and_coheight_eq_one [IrreducibleSpace X] {y z : X}
    (hz : coheight z = 2) (hy : coheight y = 1) (hyz : y ⤳ z) :
    ∃ w, (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).subschemeι w = z ∧ coheight w = 1 := by
  obtain ⟨w, hw⟩ := (mem_range_subschemeι_vanishingIdeal_closure_singleton_iff y z).mpr hyz
  refine ⟨w, hw, ?_⟩
  have h1 := coheight_add_height_subschemeι_vanishingIdeal_closure_singleton κ y w
  have h2 := (coheight_add_height_eq_topologicalKrullDim κ y).trans
    (coheight_add_height_eq_topologicalKrullDim κ z).symm
  rw [hw, height_eq_toNat_trdeg_residueField κ z, height_eq_toNat_trdeg_residueField κ y] at h1
  rw [hy, hz, height_eq_toNat_trdeg_residueField κ z, height_eq_toNat_trdeg_residueField κ y] at h2
  generalize (Algebra.trdeg κ (X.residueField z)).toNat = a at h1 h2
  generalize (Algebra.trdeg κ (X.residueField y)).toNat = b at h1 h2
  have h1' : coheight w + a = (b : ℕ∞) := by exact_mod_cast h1
  have h2' : 1 + b = 2 + a := by exact_mod_cast h2
  have hne : coheight w ≠ ⊤ := fun h ↦ by simp [h] at h1'
  lift coheight w to ℕ using hne with c
  have : c + a = b := by exact_mod_cast h1'
  have : c = 1 := by omega
  exact_mod_cast this

include κ in
/-- The contribution to `g · (f · [X])` at a point `z` of codimension two of the point `y` of
codimension one given by a prime `q` of height one of `𝒪_{X,z}`. -/
private lemma ord_mul_principalIntersection_single_fromSpecStalk [DecidableEq X] [IsIntegral X]
    (f g : Γ(X, ⊤)) {z : X} (hz : coheight z = 2) (q : PrimeSpectrum (X.presheaf.stalk z))
    (hq : q.asIdeal.height = 1) :
    X.ord (X.germToFunctionField ⊤ f) (X.fromSpecStalk z q) * principalIntersection g
        (Function.locallyFinsuppWithin.single (X.fromSpecStalk z q) 1) z =
      ((Ring.ord (Localization.AtPrime q.asIdeal)
          (algebraMap _ _ (X.presheaf.germ ⊤ z trivial f))).toNat *
        (Ring.ord (X.presheaf.stalk z ⧸ q.asIdeal)
          (Ideal.Quotient.mk _ (X.presheaf.germ ⊤ z trivial g))).toNat : ℕ) := by
  have h : X.fromSpecStalk z q ⤳ z := Scheme.range_fromSpecStalk.subset ⟨q, rfl⟩
  have hy : coheight (X.fromSpecStalk z q) = 1 := (Scheme.coheight_fromSpecStalk q).trans hq
  obtain ⟨w, hwz, hw⟩ := exists_subschemeι_eq_and_coheight_eq_one κ hz hy h
  have hq' := Scheme.comap_stalkSpecializes_maximalIdeal_fromSpecStalk q h
  -- The local ring of `X` at the point given by `q` is the localization at `q`.
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk (X.fromSpecStalk z q)) q.asIdeal := by
    have := Scheme.isLocalization_stalkSpecializes h
    simp only [hq'] at this
    exact this
  let e := IsLocalization.algEquiv q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal)
    (X.presheaf.stalk (X.fromSpecStalk z q))
  rw [principalIntersection_single_apply_eq_toNat_ord g h hwz hw,
    ← X.algebraMap_germ_eq_germToFunctionField (x := z) trivial,
    Scheme.ord_algebraMap_stalk_of_specializes hy h,
    ← TauCeti.Ring.ord_ringEquiv (Ideal.quotEquivOfEq hq'), Ideal.quotEquivOfEq_mk, Nat.cast_mul]
  congr 3
  rw [← TauCeti.Ring.ord_ringEquiv e.toRingEquiv]
  exact congrArg _ (e.commutes _).symm

include κ in
/-- On an integral scheme over a field, the coefficient of `g · (f · [X])` at a point `z` of
codimension two is the sum `Σ_q ord_q(f) · ord_{𝒪_z/q}(g)` over the primes `q` of height one of the
local ring `𝒪_z`, which are the points of codimension one specializing to `z`. -/
private lemma principalIntersection_principalIntersection_single_apply [DecidableEq X]
    [IsIntegral X] (f g : Γ(X, ⊤)) {z : X} (hz : coheight z = 2) :
    principalIntersection g (principalIntersection f
        (Function.locallyFinsuppWithin.single (genericPoint X) 1)) z =
      (∑ᶠ (q : PrimeSpectrum (X.presheaf.stalk z)) (_ : q.asIdeal.height = 1),
        (Ring.ord (Localization.AtPrime q.asIdeal)
          (algebraMap _ _ (X.presheaf.germ ⊤ z trivial f))).toNat *
        (Ring.ord (X.presheaf.stalk z ⧸ q.asIdeal)
          (Ideal.Quotient.mk _ (X.presheaf.germ ⊤ z trivial g))).toNat : ℕ) := by
  let F (y : X) : ℤ := X.ord (X.germToFunctionField ⊤ f) y *
    principalIntersection g (Function.locallyFinsuppWithin.single y 1) z
  rw [principalIntersection_apply, ← Nat.coe_castAddMonoidHom,
    (Nat.castAddMonoidHom ℤ).map_finsum_of_injective Nat.cast_injective]
  simp only [principalIntersection_single_genericPoint_apply,
    (Nat.castAddMonoidHom ℤ).map_finsum_of_injective Nat.cast_injective, Nat.coe_castAddMonoidHom]
  refine Eq.trans ?_ (finsum_mem_eq_of_bijOn (g := F) _ (Scheme.bijOn_fromSpecStalk z 1) fun q hq ↦
    (ord_mul_principalIntersection_single_fromSpecStalk κ f g hz q hq).symm).symm
  rw [← finsum_mem_univ]
  refine finsum_mem_inter_support_eq' F _ _ fun y hy ↦ iff_of_true trivial ⟨?_, ?_⟩
  · exact not_not.mp fun h ↦ left_ne_zero_of_mul hy (Scheme.ord_eq_zero_of_coheight_neq_one h _)
  · exact not_not.mp fun h ↦
      right_ne_zero_of_mul hy (principalIntersection_single_apply_of_not_specializes _ h)

include κ in
/-- On an integral scheme over a field, `g · (f · [X])` is supported in codimension two. -/
private lemma principalIntersection_principalIntersection_single_eq_zero [DecidableEq X]
    [IsIntegral X] (f g : Γ(X, ⊤)) {z : X} (hz : coheight z ≠ 2) :
    principalIntersection g (principalIntersection f
      (Function.locallyFinsuppWithin.single (genericPoint X) 1)) z = 0 := by
  by_contra h
  obtain ⟨y, hy, -, -, hzy⟩ := exists_height_add_one_eq_of_mem_support_principalIntersection κ h
  obtain ⟨x, hx, -, -, hyx⟩ := exists_height_add_one_eq_of_mem_support_principalIntersection κ hy
  obtain rfl : x = genericPoint X := by
    by_contra hne
    exact hx (by simp [Function.locallyFinsuppWithin.single_apply, hne])
  have h1 := coheight_add_height_eq_topologicalKrullDim κ z
  rw [← (genericPoint_spec X).height_eq_topologicalKrullDim, ← hyx, ← hzy,
    height_eq_toNat_trdeg_residueField κ z] at h1
  refine hz ?_
  generalize (Algebra.trdeg κ (X.residueField z)).toNat = a at h1
  have h2 : coheight z + a = (a : ℕ∞) + 1 + 1 := by exact_mod_cast h1
  have hne : coheight z ≠ ⊤ := fun h ↦ by
    rw [h, top_add] at h2
    exact ENat.top_ne_natCast (a + 1 + 1) (by exact_mod_cast h2)
  lift coheight z to ℕ using hne with c
  have : c + a = a + 1 + 1 := by exact_mod_cast h2
  have : c = 2 := by omega
  exact_mod_cast this

include κ in
/-- Commutativity for the fundamental cycle of an integral scheme. -/
private lemma principalIntersection_comm_genericPoint [DecidableEq X] [IsIntegral X]
    {f g : Γ(X, ⊤)} (h : ∀ y : X, coheight y = 1 → y ∉ X.basicOpen f → y ∈ X.basicOpen g) :
    principalIntersection g (principalIntersection f
        (Function.locallyFinsuppWithin.single (genericPoint X) 1)) =
      principalIntersection f (principalIntersection g
        (Function.locallyFinsuppWithin.single (genericPoint X) 1)) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  ext z
  by_cases hz : coheight z = 2
  swap
  · rw [principalIntersection_principalIntersection_single_eq_zero κ f g hz,
      principalIntersection_principalIntersection_single_eq_zero κ g f hz]
  rw [principalIntersection_principalIntersection_single_apply κ f g hz,
    principalIntersection_principalIntersection_single_apply κ g f hz]
  have : Ring.KrullDimLE 2 (X.presheaf.stalk z) := krullDimLE_of_coheight_le hz.le
  have hne {s : Γ(X, ⊤)} (hs : s ≠ 0) :
      X.presheaf.germ ⊤ z trivial s ∈ nonZeroDivisors (X.presheaf.stalk z) :=
    mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff _ (germ_injective_of_isIntegral X z trivial)).mpr hs)
  refine congrArg _ (finsum_toNat_ord_localization_mul_toNat_ord_quotient_comm (hne hf) (hne hg)
    fun q hq hq1 hfq hgq ↦ ?_)
  -- A prime of height one containing both germs is a common zero of codimension one.
  obtain ⟨y, hy, hyz, rfl⟩ :=
    Scheme.exists_specializes_and_comap_stalkSpecializes_maximalIdeal_eq q
  have hmem (s : Γ(X, ⊤)) : X.presheaf.germ ⊤ z trivial s ∈
      (IsLocalRing.maximalIdeal (X.presheaf.stalk y)).comap
        (X.presheaf.stalkSpecializes hyz).hom ↔ y ∉ X.basicOpen s := by
    rw [X.mem_basicOpen_top s y, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact not_congr (iff_of_eq (congrArg IsUnit
      (TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _)))
  exact (hmem g).mp hgq (h y (hy.trans hq1) ((hmem f).mp hfq))

include κ in
/-- Commutativity for the closure of a point, by reduction to the integral scheme
`closure {v}`. -/
private lemma principalIntersection_comm_single [DecidableEq X] {f g : Γ(X, ⊤)} {v : X}
    (h : ∀ x, v ⤳ x → x ∉ X.basicOpen f → x ∉ X.basicOpen g → height x + 1 ≠ height v) :
    principalIntersection f (principalIntersection g
        (Function.locallyFinsuppWithin.single v 1)) =
      principalIntersection g (principalIntersection f
        (Function.locallyFinsuppWithin.single v 1)) := by
  classical
  let i := (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
  let : (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme.Over (Spec (.of κ)) :=
    ⟨i ≫ X ↘ Spec (.of κ)⟩
  have : LocallyOfFiniteType
      ((vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme ↘ Spec (.of κ)) :=
    inferInstanceAs (LocallyOfFiniteType (i ≫ X ↘ Spec (.of κ)))
  have hs : (Function.locallyFinsuppWithin.single v 1 : AlgebraicCycle X ℤ) =
      AlgebraicCycle.map i height height
        (Function.locallyFinsuppWithin.single (genericPoint _) 1) := by
    rw [AlgebraicCycle.map_height_single_of_isClosedImmersion,
      subschemeι_genericPoint_vanishingIdeal_closure_singleton]
  rw [hs, ← map_principalIntersection, ← map_principalIntersection, ← map_principalIntersection,
    ← map_principalIntersection]
  refine congrArg _ (principalIntersection_comm_genericPoint κ fun y hy hyg ↦ ?_)
  by_contra hyf
  rw [← Scheme.preimage_basicOpen_top] at hyf hyg
  have hd := coheight_add_height_subschemeι_vanishingIdeal_closure_singleton κ v y
  rw [hy, add_comm] at hd
  exact h (i y) ((mem_range_subschemeι_vanishingIdeal_closure_singleton_iff v _).mp ⟨y, rfl⟩) hyf
    hyg (by exact_mod_cast hd)

include κ in
/-- **Commutativity of intersections with functions.** Let `X` be locally of finite type over a
field and `α` a cycle on `X` such that `f` and `g` have no common zero of codimension one in the
closure of a point of `α`. Then `f · (g · α) = g · (f · α)`. This is an identity of cycles, not only
of cycle classes. Without the hypothesis on common zeros it fails: on the plane, for `f = x` and
`g = x y`, one side is the origin and the other is zero. -/
theorem principalIntersection_comm (f g : Γ(X, ⊤)) {α : AlgebraicCycle X ℤ}
    (h : ∀ v ∈ α.support, ∀ x, v ⤳ x → x ∉ X.basicOpen f → x ∉ X.basicOpen g →
      height x + 1 ≠ height v) :
    principalIntersection f (principalIntersection g α) =
      principalIntersection g (principalIntersection f α) := by
  classical
  ext z
  -- Only the part `β` of `α` formed by the finitely many points specializing to `z` matters.
  have hfin : (α.support ∩ {v | v ⤳ z}).Finite := by
    obtain ⟨t, ht, hfin⟩ := α.supportLocallyFiniteWithinDomain' z (Set.mem_univ z)
    exact hfin.subset fun v ⟨hv, hvz⟩ ↦ ⟨mem_of_mem_nhds (hvz ht), hv⟩
  let β : AlgebraicCycle X ℤ :=
    ∑ v ∈ hfin.toFinset, α v • Function.locallyFinsuppWithin.single v 1
  have hβ : principalIntersection f (principalIntersection g β) =
      principalIntersection g (principalIntersection f β) := by
    simp only [β, map_sum, map_zsmul]
    exact Finset.sum_congr rfl fun v hv ↦ by
      rw [principalIntersection_comm_single κ (h v (hfin.mem_toFinset.mp hv).1)]
  have hαβ (s t : Γ(X, ⊤)) :
      principalIntersection s (principalIntersection t α) z =
        principalIntersection s (principalIntersection t β) z := by
    rw [← sub_eq_zero, ← Pi.sub_apply, ← Function.locallyFinsuppWithin.coe_sub, ← map_sub,
      ← map_sub]
    by_contra hst
    obtain ⟨y, hy, hyz, -⟩ := exists_height_add_one_eq_of_mem_support_principalIntersection κ hst
    obtain ⟨v, hv, hvy, -⟩ := exists_height_add_one_eq_of_mem_support_principalIntersection κ hy
    refine hv ?_
    have hvz : v ⤳ z := hvy.trans hyz
    simp only [β, Function.locallyFinsuppWithin.coe_sub, Function.locallyFinsuppWithin.coe_sum,
      Function.locallyFinsuppWithin.coe_zsmul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      Function.locallyFinsuppWithin.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, hfin.mem_toFinset]
    by_cases hv0 : α v = 0 <;> simp [hv0, hvz]
  rw [hαβ, hαβ, hβ]

end Comm

end TauCeti.AlgebraicGeometry.Chow
