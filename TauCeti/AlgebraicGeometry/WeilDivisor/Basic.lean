/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Topology.Separation.Basic
import TauCeti.Data.Finsupp.Weight

/-!
# Weil divisors as finite integer combinations of points

This file provides the purely combinatorial part of the theory: Weil divisors are finite formal
integer sums of points. The scheme-theoretic predicates which decide which points are
codimension-one points, the principal-divisor map, and the comparison with Cartier divisors are not
part of this file.

The API here records the free-abelian-group operations: point divisors, effectivity, pushforward of
formal sums along a map of point sets, and both the unweighted degree and the weighted degree used
for curves over a field. It also packages the degree-zero subgroups of `WeilDivisor X`, which are
the codomains of the degree-corrected representatives and of the restricted pushforwards. When the
points form a `T1` space, a divisor vanishes on a punctured neighbourhood of every point, since its
support is finite.

## Main definitions

* `WeilDivisor X`: finite formal integer sums of points of `X`, with `coeff` and `ofPoint`.
* Effective divisors are those with `0 ≤ D` in the coefficientwise order (`nonneg_iff`); they
  form the submonoid `AddSubmonoid.nonneg (WeilDivisor X)`.
* `pushforward`, `pullback`: change of the point set along a map, respectively an injective map.
  `coeff_pushforward_of_injective` gives the coefficient at each image point for an injective map,
  and `mem_support_pushforward_of_injective` the support.  Both operations are monotone
  (`pushforward_mono`, `pullback_mono`), and pushforward along an injective map also reflects the
  order (`pushforward_le_pushforward_iff_of_injective`).
  `pushforward_pullback_of_support_subset` recovers divisors supported in the range of the map.
* `degree`, `weightedDegree`, `degreeZeroSubgroup`, `weightedDegreeZeroSubgroup`: the degrees and
  their kernels. `weightedDegree_eq_finsum_mem_of_bijOn` computes the weighted degree as a sum over
  a set that a map sends bijectively onto the points, such as a fundamental domain of a group
  action on a cover of the point set.
* `pointDifference`, `weightedPointBaseDifference`: the divisors `[x] - [y]` and
  `[x] - w x • [x₀]`. The first has degree zero; the second has weighted degree zero when
  `w x₀ = 1`.
* `weightedAbelJacobiDegreeZeroDivisor`: the degree-corrected representative of a divisor, as an
  additive map to `weightedDegreeZeroSubgroup w` (not to `WeilDivisor X`), for a base point with
  `w x₀ = 1`.
* `pushforwardDegreeZero`, `pushforwardWeightedDegreeZero`: pushforward restricted to the
  degree-zero subgroups.

For a curve over `k`, the intended weighted degree has weight
`x ↦ [κ(x) : k]`; this file only supplies the formal finite-sum operation against an arbitrary
integer-valued weight.
-/

public section

namespace TauCeti

namespace AlgebraicGeometry

/-- A Weil divisor on a type of points `X` is a finite formal integer sum of points of `X`. -/
abbrev WeilDivisor (X : Type*) : Type _ :=
  X →₀ ℤ

namespace WeilDivisor

variable {X Y Z : Type*}

noncomputable section

/-- The coefficient of a point in a Weil divisor. -/
@[expose] def coeff (D : WeilDivisor X) (x : X) : ℤ :=
  D x

/-- The coefficient of `x` is the underlying finitely supported function evaluated at `x`.
Use this equation to transfer evaluation lemmas from `Finsupp`. -/
lemma coeff_eq_apply (D : WeilDivisor X) (x : X) : D.coeff x = D x :=
  (rfl)

@[simp]
lemma coeff_zero (x : X) : coeff (0 : WeilDivisor X) x = 0 :=
  rfl

@[simp]
lemma coeff_add (D E : WeilDivisor X) (x : X) :
    coeff (D + E) x = coeff D x + coeff E x :=
  rfl

@[simp]
lemma coeff_neg (D : WeilDivisor X) (x : X) : coeff (-D) x = -coeff D x :=
  rfl

@[simp]
lemma coeff_sub (D E : WeilDivisor X) (x : X) :
    coeff (D - E) x = coeff D x - coeff E x :=
  rfl

@[simp]
lemma coeff_nsmul (n : ℕ) (D : WeilDivisor X) (x : X) :
    coeff (n • D) x = n * coeff D x := by
  simp [coeff]

/-- The coefficient of an integer multiple of a Weil divisor is the corresponding multiple of
the coefficient. -/
@[simp]
lemma coeff_zsmul (n : ℤ) (D : WeilDivisor X) (x : X) :
    coeff (n • D) x = n * coeff D x :=
  rfl

@[ext]
lemma ext {D E : WeilDivisor X} (h : ∀ x, coeff D x = coeff E x) : D = E :=
  Finsupp.ext h

/-- A point lies in the support of a Weil divisor exactly when its coefficient is nonzero. This
is the `coeff`-level restatement of `Finsupp.mem_support_iff`. -/
@[grind =]
lemma mem_support_iff {D : WeilDivisor X} {x : X} : x ∈ D.support ↔ coeff D x ≠ 0 :=
  Finsupp.mem_support_iff

open scoped Topology in
/-- A Weil divisor on a `T1` space vanishes on a punctured neighbourhood of every point, since
its support is finite. -/
lemma eventually_eq_zero_nhdsNE [TopologicalSpace X] [T1Space X] (D : WeilDivisor X) (x : X) :
    ∀ᶠ y in 𝓝[≠] x, D y = 0 :=
  (D.support.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite x)).mono
    fun _ hy ↦ Finsupp.notMem_support_iff.1 hy

/-- The prime/point divisor supported at a single point with coefficient `1`. -/
noncomputable def ofPoint (x : X) : WeilDivisor X :=
  Finsupp.single x 1

/-- The Abel sum of the point divisor `ofPoint x` is `x`. -/
@[simp]
lemma linearCombination_ofPoint [AddCommGroup X] (x : X) :
    Finsupp.linearCombination ℤ (id : X → X) (ofPoint x) = x := by
  rw [ofPoint, Finsupp.linearCombination_single, id_eq, one_zsmul]

@[simp]
lemma coeff_ofPoint_self (x : X) : coeff (ofPoint x) x = 1 :=
  Finsupp.single_eq_same

@[simp]
lemma coeff_ofPoint_of_ne {x y : X} (h : y ≠ x) : coeff (ofPoint x) y = 0 :=
  Finsupp.single_eq_of_ne h

@[simp]
lemma support_ofPoint (x : X) : (ofPoint x).support = {x} :=
  Finsupp.support_single x one_ne_zero

/-- Distinct points have distinct point divisors. -/
lemma ofPoint_injective : Function.Injective (ofPoint : X → WeilDivisor X) :=
  Finsupp.single_left_injective one_ne_zero

@[simp]
lemma ofPoint_inj {x y : X} : ofPoint x = ofPoint y ↔ x = y :=
  ofPoint_injective.eq_iff

/-- The scaled point divisor `b • ofPoint a` is the single spike `Finsupp.single a b`. This is the
`ofPoint`/`Finsupp.single` bridge in its integer-scaled form, shared by the divisor files that
expand a divisor into its point contributions. -/
lemma single_eq_zsmul_ofPoint (a : X) (b : ℤ) :
    (Finsupp.single a b : WeilDivisor X) = b • ofPoint a :=
  (Finsupp.smul_single_one a b).symm

/-- The sum of the points of a finite set has coefficient `1` on the set and `0` off it. -/
@[simp]
lemma coeff_sum_ofPoint [DecidableEq X] (s : Finset X) (x : X) :
    coeff (∑ y ∈ s, ofPoint y) x = if x ∈ s then 1 else 0 := by
  simp [coeff, ofPoint, sum_apply, Finsupp.single_apply]

/-- A divisor is effective when it is nonnegative in the coefficientwise order, `0 ≤ D`, that is,
when every coefficient is nonnegative. Effective divisors form the submonoid
`AddSubmonoid.nonneg (WeilDivisor X)`. -/
lemma nonneg_iff (D : WeilDivisor X) : 0 ≤ D ↔ ∀ x, 0 ≤ coeff D x :=
  Iff.rfl

/-- An effective divisor has nonnegative coefficients. -/
lemma coeff_nonneg {D : WeilDivisor X} (hD : 0 ≤ D) (x : X) : 0 ≤ coeff D x :=
  hD x

/-- A nonzero effective divisor has some point with positive coefficient. -/
lemma exists_pos_coeff_of_ne_zero {D : WeilDivisor X} (hD : 0 ≤ D) (hD0 : D ≠ 0) :
    ∃ x, 0 < coeff D x := by
  by_contra! h
  exact hD0 (le_antisymm h hD)

/-- The divisor of a single point is effective. -/
@[simp]
lemma ofPoint_nonneg (x : X) : 0 ≤ ofPoint x :=
  Finsupp.single_nonneg.2 zero_le_one

/-- An effective divisor has positive coefficient at every point of its support. -/
lemma coeff_pos_of_mem_support {D : WeilDivisor X} (hD : 0 ≤ D) {x : X} (hx : x ∈ D.support) :
    0 < coeff D x :=
  (coeff_nonneg hD x).lt_of_ne (by rw [coeff_eq_apply]; exact (Finsupp.mem_support_iff.mp hx).symm)

/-- Push forward a formal divisor along a map of point sets by summing coefficients over
fibres. -/
noncomputable def pushforward (f : X → Y) : WeilDivisor X →+ WeilDivisor Y :=
  Finsupp.mapDomain.addMonoidHom f

/-- The pushforward is Mathlib's `Finsupp.mapDomain.addMonoidHom`: rewrite with this lemma to use
the `Finsupp.mapDomain` API. -/
lemma pushforward_eq_mapDomainAddMonoidHom (f : X → Y) :
    pushforward f = Finsupp.mapDomain.addMonoidHom f :=
  (rfl)

/-- The explicit unfolding equation for formal pushforward: `pushforward f D` is `D.mapDomain f`.
Use this for manual rewriting rather than as a simp normal form. -/
lemma pushforward_apply (f : X → Y) (D : WeilDivisor X) :
    pushforward f D = D.mapDomain f :=
  (rfl)

/-- Reindexing a divisor along a bijection of points is pushforward along it: rewrite with this
lemma to use the `pushforward` API for a reindexing. -/
lemma domCongr_eq_pushforward (e : X ≃ Y) (D : WeilDivisor X) :
    Finsupp.domCongr e D = pushforward e D := by
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain, pushforward_apply]

/-- The coefficient of the pushed-forward divisor at `y` is the sum of the coefficients over
the fibre of `f` above `y`. -/
lemma coeff_pushforward [DecidableEq Y] (f : X → Y) (D : WeilDivisor X) (y : Y) :
    coeff (pushforward f D) y = ∑ x ∈ D.support with f x = y, coeff D x := by
  simp [coeff, pushforward_apply, Finsupp.mapDomain, Finsupp.sum, Finsupp.single_apply,
    eq_comm (a := y), Finset.sum_filter]

/-- Pushing a formal divisor forward along an injective map preserves the coefficient
at the image of each point. -/
lemma coeff_pushforward_of_injective {f : X → Y} (hf : Function.Injective f)
    (D : WeilDivisor X) (x : X) :
    coeff (pushforward f D) (f x) = coeff D x := by
  simp only [coeff_eq_apply, pushforward_apply, Finsupp.mapDomain_apply_of_injective hf]

/-- The coefficient of the pushed-forward divisor at a point outside the range of the map is
zero. -/
lemma coeff_pushforward_of_notMem_range {f : X → Y} (D : WeilDivisor X) {y : Y}
    (hy : y ∉ Set.range f) : coeff (pushforward f D) y = 0 := by
  rw [pushforward_apply, coeff_eq_apply, Finsupp.mapDomain_of_notMem_range _ _ hy]

/-- The support of the pushforward of a divisor along an injective map consists of the images of the
points in the support of the divisor. -/
@[simp high, grind =]
lemma mem_support_pushforward_of_injective {f : X → Y} (hf : Function.Injective f)
    {D : WeilDivisor X} {y : Y} : y ∈ (pushforward f D).support ↔ ∃ x ∈ D.support, f x = y := by
  classical
  rw [pushforward_apply, Finsupp.mapDomain_support_of_injective hf, Finset.mem_image]

lemma pushforward_zero (f : X → Y) : pushforward f (0 : WeilDivisor X) = 0 :=
  map_zero (pushforward f)

@[simp]
lemma pushforward_add (f : X → Y) (D E : WeilDivisor X) :
    pushforward f (D + E) = pushforward f D + pushforward f E :=
  map_add (pushforward f) D E

@[simp]
lemma pushforward_ofPoint (f : X → Y) (x : X) :
    pushforward f (ofPoint x) = ofPoint (f x) := by
  simp [pushforward_apply, ofPoint, Finsupp.mapDomain_single]

-- Runs before `Finsupp.domCongr_apply` expands the reindexing.
/-- Reindexing a point divisor along a bijection of points moves its point. -/
@[simp↓]
lemma domCongr_ofPoint (e : X ≃ Y) (x : X) :
    Finsupp.domCongr e (ofPoint x) = ofPoint (e x) := by
  simp [ofPoint]

/-- Reindexing a divisor along a bijection of points moves each coefficient with its point. -/
lemma coeff_domCongr_apply (e : X ≃ Y) (D : WeilDivisor X) (x : X) :
    coeff (Finsupp.domCongr e D) (e x) = coeff D x := by
  simp [coeff]

@[simp]
lemma pushforward_id : pushforward (id : X → X) = AddMonoidHom.id (WeilDivisor X) :=
  Finsupp.mapDomain.addMonoidHom_id

lemma pushforward_comp (g : Y → Z) (f : X → Y) :
    pushforward (g ∘ f) = (pushforward g).comp (pushforward f) :=
  Finsupp.mapDomain.addMonoidHom_comp g f

/-- The pushforward of an effective divisor is effective. -/
lemma pushforward_nonneg {D : WeilDivisor X} (hD : 0 ≤ D) (f : X → Y) :
    0 ≤ pushforward f D :=
  Finsupp.mapDomain_nonneg hD

/-- Pushforward along any map preserves the coefficientwise order. -/
lemma pushforward_mono (f : X → Y) : Monotone (pushforward f) := fun D E h ↦ by
  simpa only [pushforward_apply] using Finsupp.mapDomain_mono h

/-- Pushforward along an injective map preserves and reflects the coefficientwise order. -/
@[simp]
lemma pushforward_le_pushforward_iff_of_injective {f : X → Y} (hf : Function.Injective f)
    {D E : WeilDivisor X} : pushforward f D ≤ pushforward f E ↔ D ≤ E := by
  simpa only [pushforward_apply] using Finsupp.mapDomain_le_mapDomain_iff_le hf D E

/-- Pull a formal divisor back along an injective map of point sets by reading its coefficients
only at the points in the image.  For the inclusion of an open chart into a curve this is the
restriction of a divisor to the chart: the coefficients outside the image are discarded. -/
@[expose] noncomputable def pullback {f : X → Y} (hf : Function.Injective f) :
    WeilDivisor Y →+ WeilDivisor X :=
  Finsupp.comapDomain.addMonoidHom hf

@[simp]
lemma coeff_pullback {f : X → Y} (hf : Function.Injective f) (D : WeilDivisor Y) (x : X) :
    coeff (pullback hf D) x = coeff D (f x) :=
  Finsupp.comapDomain_apply f D hf.injOn x

/-- Pullback along an injection preserves the coefficientwise order. -/
lemma pullback_mono {f : X → Y} (hf : Function.Injective f) : Monotone (pullback hf) := by
  intro D E h x
  simpa only [← coeff_eq_apply, coeff_pullback] using h (f x)

/-- The pullback vanishes exactly when all coefficients along the injection vanish. -/
lemma pullback_eq_zero_iff {f : X → Y} (hf : Function.Injective f) {D : WeilDivisor Y} :
    pullback hf D = 0 ↔ ∀ x, D (f x) = 0 := by
  constructor
  · intro h x
    rw [← coeff_eq_apply, ← coeff_pullback hf, h, coeff_zero]
  · exact fun h ↦ ext fun x ↦ by rw [coeff_pullback, coeff_zero, coeff_eq_apply, h]

/-- A point lies in the support of a pulled-back divisor exactly when its image lies in the
support of the divisor. -/
@[simp high, grind =]
lemma mem_support_pullback {f : X → Y} (hf : Function.Injective f) {D : WeilDivisor Y} {x : X} :
    x ∈ (pullback hf D).support ↔ f x ∈ D.support := by
  simp only [mem_support_iff, coeff_pullback]

@[simp]
lemma pullback_pushforward {f : X → Y} (hf : Function.Injective f) (D : WeilDivisor X) :
    pullback hf (pushforward f D) = D := by
  simp [pullback, pushforward_apply, Finsupp.comapDomain_mapDomain f hf]

/-- Pulling back a divisor supported in the range of an injective map `f` and pushing it
forward along `f` recovers the divisor. -/
lemma pushforward_pullback_of_support_subset {f : X → Y} (hf : Function.Injective f)
    (D : WeilDivisor Y) (hD : ↑D.support ⊆ Set.range f) :
    pushforward f (pullback hf D) = D := by
  rw [pushforward_apply, pullback, Finsupp.comapDomain.addMonoidHom_apply,
    Finsupp.mapDomain_comapDomain f hf D hD]

@[simp]
lemma pullback_ofPoint {f : X → Y} (hf : Function.Injective f) (x : X) :
    pullback hf (ofPoint (f x)) = ofPoint x := by
  rw [← pushforward_ofPoint f x, pullback_pushforward]

/-- A point divisor outside the image of `f` restricts to zero. -/
lemma pullback_ofPoint_of_notMem_range {f : X → Y} (hf : Function.Injective f) {y : Y}
    (hy : y ∉ Set.range f) : pullback hf (ofPoint y) = 0 :=
  ext fun x => by
    rw [coeff_pullback, coeff_ofPoint_of_ne fun h : f x = y => hy ⟨x, h⟩, coeff_zero]

/-- A divisor supported in a set of points lies in the subgroup generated by the point divisors
of that set.  This is the freeness of the divisor group in the form used to describe a subgroup
by the points its members are allowed to involve. -/
lemma mem_closure_ofPoint_image_of_support_subset {S : Set X} {D : WeilDivisor X}
    (hD : ↑D.support ⊆ S) : D ∈ AddSubgroup.closure (ofPoint '' S) := by
  rw [← Submodule.span_int_eq_addSubgroupClosure]
  have : D ∈ Finsupp.supported ℤ ℤ S := hD
  rwa [Finsupp.supported_eq_span_single] at this

/-- A property of divisors that holds for `0` and is unchanged by adding a point holds for every
divisor. Divisors are finitely supported, so each is reached from `0` by adding and removing
points. -/
lemma induction_add_ofPoint {P : WeilDivisor X → Prop} (zero : P 0)
    (add_ofPoint : ∀ D x, P (D + ofPoint x) ↔ P D) (D : WeilDivisor X) : P D := by
  induction D using Finsupp.induction with
  | zero => exact zero
  | single_add a b f _ _ ih =>
    rw [add_comm, single_eq_zsmul_ofPoint]
    clear * - ih add_ofPoint
    induction b using Int.induction_on with
    | zero => rwa [zero_smul, add_zero]
    | succ n ihn => rwa [add_one_zsmul, ← add_assoc, add_ofPoint]
    | pred n ihn => rwa [← add_ofPoint, add_assoc, ← add_one_zsmul, sub_add_cancel]

/-- The unweighted degree of a Weil divisor, summing its coefficients.  On a curve over a
non-algebraically-closed field, use `weightedDegree` with residue-field degrees instead. -/
@[expose] noncomputable def degree : WeilDivisor X →+ ℤ :=
  Finsupp.degree

lemma degree_apply (D : WeilDivisor X) : degree D = ∑ x ∈ D.support, D x :=
  rfl

/-- The degree of the divisor of a finitely supported function `f : X → ℤ` is `∑ᶠ x, f x`. -/
lemma degree_ofSupportFinite {f : X → ℤ} (hf : (Function.support f).Finite) :
    degree (Finsupp.ofSupportFinite f hf) = ∑ᶠ x, f x := by
  rw [degree_apply, Finsupp.ofSupportFinite_support, Finsupp.ofSupportFinite_coe,
    finsum_eq_sum f hf]

@[simp]
lemma degree_ofPoint (x : X) : degree (ofPoint x) = 1 := by
  simp [degree, ofPoint, Finsupp.degree_single]

@[simp]
lemma degree_pushforward (f : X → Y) (D : WeilDivisor X) :
    degree (pushforward f D) = degree D := by
  simp [degree, pushforward_apply, Finsupp.degree_mapDomain]

/-- On a nonempty point type the unweighted degree map is surjective: a single point has degree
`1`, so its integer multiples realise every degree. -/
lemma degree_surjective [Nonempty X] : Function.Surjective (degree : WeilDivisor X →+ ℤ) := by
  intro n
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨n • ofPoint x, by simp [map_zsmul, degree_ofPoint]⟩

/-- On a nonempty point type the unweighted degree map hits all of `ℤ`. -/
lemma degree_range_eq_top [Nonempty X] : (degree : WeilDivisor X →+ ℤ).range = ⊤ :=
  AddMonoidHom.range_eq_top.mpr degree_surjective

/-- The weighted degree of a Weil divisor against an integer-valued weight on points.

For a curve over `k`, the intended weight is `x ↦ [κ(x) : k]`. -/
noncomputable def weightedDegree (w : X → ℤ) : WeilDivisor X →+ ℤ :=
  Finsupp.weight w

/-- The weighted degree is Mathlib's `Finsupp.weight`: rewrite with this lemma to use the
`Finsupp.weight` API. -/
lemma weightedDegree_eq_weight (w : X → ℤ) : weightedDegree w = Finsupp.weight w :=
  (rfl)

lemma weightedDegree_apply (w : X → ℤ) (D : WeilDivisor X) :
    weightedDegree w D = D.sum fun x n => n * w x := by
  simp only [weightedDegree_eq_weight, Finsupp.weight_apply, smul_eq_mul]

/-- The weighted degree is the finite sum `∑ᶠ x, D x * w x` over all points. -/
lemma weightedDegree_eq_finsum (w : X → ℤ) (D : WeilDivisor X) :
    weightedDegree w D = ∑ᶠ x, D x * w x := by
  simp only [weightedDegree_eq_weight, Finsupp.weight_eq_finsum, smul_eq_mul]

/-- **The weighted degree on a fundamental domain.** If `p : Y → X` maps `S` bijectively onto `X`,
then the weighted degree of `D` is the sum of `D (p y) * w (p y)` over `y ∈ S`. For instance, a
divisor on the quotient of `Y` by a group action can be summed over a fundamental domain of the
action. -/
lemma weightedDegree_eq_finsum_mem_of_bijOn {p : Y → X} {S : Set Y}
    (hS : Set.BijOn p S Set.univ) (w : X → ℤ) (D : WeilDivisor X) :
    weightedDegree w D = ∑ᶠ y ∈ S, D (p y) * w (p y) := by
  rw [weightedDegree_eq_finsum, ← finsum_mem_univ]
  exact (finsum_mem_eq_of_bijOn p hS fun _ _ => rfl).symm

@[simp]
lemma weightedDegree_ofPoint (w : X → ℤ) (x : X) :
    weightedDegree w (ofPoint x) = w x := by
  simp [weightedDegree, ofPoint, Finsupp.weight_single]

/-- The weighted degree of the divisor supported at one point is the coefficient times the
weight of the point. -/
@[simp]
lemma weightedDegree_single (w : X → ℤ) (x : X) (n : ℤ) :
    weightedDegree w (Finsupp.single x n) = n * w x := by
  simp [weightedDegree, Finsupp.weight_single]

@[simp]
lemma weightedDegree_pushforward (wY : Y → ℤ) (f : X → Y) (D : WeilDivisor X) :
    weightedDegree wY (pushforward f D) = weightedDegree (wY ∘ f) D := by
  simp [weightedDegree, Finsupp.weight, pushforward_apply]

/-- The image of the weighted degree homomorphism is the subgroup of `ℤ` generated by the
weights. The point divisors generate the free abelian group of Weil divisors and
`weightedDegree w (ofPoint x) = w x`, so the image is `AddSubgroup.closure (Set.range w)`; being
a subgroup of `ℤ`, it is `d·ℤ` for a unique `d ≥ 0`, the index of the weights. -/
lemma weightedDegree_range (w : X → ℤ) :
    (weightedDegree w : WeilDivisor X →+ ℤ).range = AddSubgroup.closure (Set.range w) := by
  rw [weightedDegree_eq_weight, Finsupp.weight, ← LinearMap.range_toAddSubgroup,
    Finsupp.range_linearCombination, Submodule.span_int_eq_addSubgroupClosure]

/-- An effective divisor has nonnegative weighted degree when the weights are nonnegative on its
support. -/
lemma weightedDegree_nonneg {w : X → ℤ} {D : WeilDivisor X} (hw : ∀ x ∈ D.support, 0 ≤ w x)
    (hD : 0 ≤ D) : 0 ≤ weightedDegree w D := by
  rw [weightedDegree_apply]
  exact Finsupp.sum_nonneg fun x hx => mul_nonneg (coeff_nonneg hD x) (hw x hx)

/-- With strictly positive weights on the support, an effective divisor has weighted degree
zero iff it is zero. -/
lemma weightedDegree_eq_zero_iff_of_pos_on_support {w : X → ℤ}
    {D : WeilDivisor X} (hD : 0 ≤ D) (hw : ∀ x ∈ D.support, 0 < w x) :
    weightedDegree w D = 0 ↔ D = 0 := by
  refine ⟨fun hdeg ↦ by_contra fun hD0 ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨x, hxpos⟩ := exists_pos_coeff_of_ne_zero hD hD0
  have hxs : x ∈ D.support := mem_support_iff.mpr hxpos.ne'
  rw [weightedDegree_apply] at hdeg
  exact (Finsupp.sum_pos' (g := fun y n ↦ n * w y)
    (fun y hy ↦ mul_nonneg (coeff_nonneg hD y) (hw y hy).le)
    ⟨x, hxs, mul_pos hxpos (hw x hxs)⟩).ne' hdeg

/-- With strictly positive weights on the support, an effective divisor of weighted degree zero
is zero. -/
lemma eq_zero_of_weightedDegree_eq_zero_of_pos_on_support {w : X → ℤ}
    {D : WeilDivisor X} (hD : 0 ≤ D) (hw : ∀ x ∈ D.support, 0 < w x)
    (hdeg : weightedDegree w D = 0) : D = 0 :=
  (weightedDegree_eq_zero_iff_of_pos_on_support hD hw).mp hdeg

/-- With strictly positive weights, an effective divisor has weighted degree zero iff it is
zero. -/
lemma weightedDegree_eq_zero_iff_of_pos {w : X → ℤ} (hw : ∀ x, 0 < w x)
    {D : WeilDivisor X} (hD : 0 ≤ D) :
    weightedDegree w D = 0 ↔ D = 0 :=
  weightedDegree_eq_zero_iff_of_pos_on_support hD fun x _ => hw x

/-- With strictly positive weights, an effective divisor of weighted degree zero is zero. -/
lemma eq_zero_of_weightedDegree_eq_zero_of_pos {w : X → ℤ} (hw : ∀ x, 0 < w x)
    {D : WeilDivisor X} (hD : 0 ≤ D) (hdeg : weightedDegree w D = 0) : D = 0 :=
  eq_zero_of_weightedDegree_eq_zero_of_pos_on_support hD (fun x _ => hw x) hdeg

/-- With strictly positive weights on the support, a nonzero effective divisor has positive
weighted degree. -/
lemma weightedDegree_pos_of_pos {w : X → ℤ} {D : WeilDivisor X} (hw : ∀ x ∈ D.support, 0 < w x)
    (hD : 0 ≤ D) (hD0 : D ≠ 0) : 0 < weightedDegree w D :=
  lt_of_le_of_ne (weightedDegree_nonneg (fun x hx => (hw x hx).le) hD) fun h =>
    hD0 ((weightedDegree_eq_zero_iff_of_pos_on_support hD hw).1 h.symm)

@[simp]
lemma weightedDegree_one_eq_degree (D : WeilDivisor X) :
    weightedDegree (fun _ : X => (1 : ℤ)) D = degree D := by
  rw [weightedDegree, degree, Finsupp.degree_eq_weight_one]

/-- An effective divisor has nonnegative degree. -/
lemma degree_nonneg {D : WeilDivisor X} (hD : 0 ≤ D) : 0 ≤ degree D := by
  simpa using
    weightedDegree_nonneg (w := fun _ : X => (1 : ℤ)) (fun _ _ => zero_le_one) hD

/-- An effective divisor has degree zero iff it is zero. -/
lemma degree_eq_zero_iff {D : WeilDivisor X} (hD : 0 ≤ D) : degree D = 0 ↔ D = 0 := by
  simpa using
    weightedDegree_eq_zero_iff_of_pos (w := fun _ : X => (1 : ℤ)) (fun _ => zero_lt_one) hD

/-- An effective divisor of degree zero is zero. -/
lemma eq_zero_of_degree_eq_zero {D : WeilDivisor X} (hD : 0 ≤ D) (hdeg : degree D = 0) :
    D = 0 :=
  (degree_eq_zero_iff hD).mp hdeg

/-- A nonzero effective divisor has positive degree. -/
lemma degree_pos {D : WeilDivisor X} (hD : 0 ≤ D) (hD0 : D ≠ 0) : 0 < degree D := by
  simpa using
    weightedDegree_pos_of_pos (w := fun _ : X => (1 : ℤ)) (fun _ _ => zero_lt_one) hD hD0

/-- The subgroup of divisors of unweighted degree zero.

For a smooth proper curve over an algebraically closed field this is the formal divisor group
whose quotient by principal divisors gives the abstract degree-zero Picard group. Over a
general field, use `weightedDegreeZeroSubgroup` with residue-field degrees as weights. -/
@[expose] noncomputable def degreeZeroSubgroup (X : Type*) : AddSubgroup (WeilDivisor X) :=
  (degree : WeilDivisor X →+ ℤ).ker

@[simp]
lemma mem_degreeZeroSubgroup (D : WeilDivisor X) :
    D ∈ degreeZeroSubgroup X ↔ degree D = 0 :=
  AddMonoidHom.mem_ker

@[simp]
lemma degree_coe_degreeZeroSubgroup (D : degreeZeroSubgroup X) :
    degree (D : WeilDivisor X) = 0 :=
  D.property

/-- An effective divisor lying in the unweighted degree-zero subgroup is zero. -/
lemma coe_degreeZeroSubgroup_eq_zero_of_nonneg {D : degreeZeroSubgroup X}
    (hD : 0 ≤ (D : WeilDivisor X)) : (D : WeilDivisor X) = 0 :=
  eq_zero_of_degree_eq_zero hD (degree_coe_degreeZeroSubgroup D)

/-- The formal divisor `[x] - [y]`, a basic source of degree-zero divisors. -/
@[expose] noncomputable def pointDifference (x y : X) : WeilDivisor X :=
  ofPoint x - ofPoint y

@[simp]
lemma pointDifference_self (x : X) : pointDifference x x = 0 := by
  simp [pointDifference]

/-- Point differences telescope additively: `[x] - [y] + ([y] - [z]) = [x] - [z]`. -/
@[simp]
lemma pointDifference_add_pointDifference_cancel (x y z : X) :
    pointDifference x y + pointDifference y z = pointDifference x z := by
  exact sub_add_sub_cancel _ _ _

/-- Reversing a point difference negates it. -/
lemma pointDifference_swap (x y : X) : pointDifference y x = -pointDifference x y :=
  (neg_sub _ _).symm

@[simp]
lemma coeff_pointDifference_left (x y : X) :
    coeff (pointDifference x y) x = 1 - coeff (ofPoint y) x := by
  simp [pointDifference]

@[simp]
lemma coeff_pointDifference_right (x y : X) :
    coeff (pointDifference x y) y = coeff (ofPoint x) y - 1 := by
  simp [pointDifference]

@[simp]
lemma coeff_pointDifference [DecidableEq X] (x y z : X) :
    coeff (pointDifference x y) z =
      (if z = x then 1 else 0) - (if z = y then 1 else 0) := by
  simp [pointDifference, ofPoint, coeff, Finsupp.single_apply, eq_comm]

lemma support_pointDifference_subset [DecidableEq X] (x y : X) :
    (pointDifference x y).support ⊆ {x, y} := by
  refine Finsupp.support_sub.trans ?_
  rw [support_ofPoint, support_ofPoint, Finset.insert_eq]

@[simp]
lemma degree_pointDifference (x y : X) : degree (pointDifference x y) = 0 := by
  simp [pointDifference]

/-- The Abel sum of `pointDifference x y` is the group difference `x - y`. -/
@[simp]
lemma linearCombination_pointDifference [AddCommGroup X] (x y : X) :
    Finsupp.linearCombination ℤ (id : X → X) (pointDifference x y) = x - y := by
  rw [pointDifference, map_sub, linearCombination_ofPoint, linearCombination_ofPoint]

@[simp]
lemma weightedDegree_pointDifference (w : X → ℤ) (x y : X) :
    weightedDegree w (pointDifference x y) = w x - w y := by
  simp [pointDifference]

lemma pointDifference_mem_degreeZeroSubgroup (x y : X) :
    pointDifference x y ∈ degreeZeroSubgroup X := by
  simp

@[simp]
lemma pushforward_pointDifference (f : X → Y) (x y : X) :
    pushforward f (pointDifference x y) = pointDifference (f x) (f y) := by
  simp [pointDifference]

/-- Pushforward as a homomorphism on unweighted degree-zero divisors. -/
@[expose] noncomputable def pushforwardDegreeZero (f : X → Y) :
    degreeZeroSubgroup X →+ degreeZeroSubgroup Y where
  toFun D :=
    ⟨pushforward f D, by
      rw [mem_degreeZeroSubgroup, degree_pushforward, degree_coe_degreeZeroSubgroup]⟩
  map_zero' := Subtype.ext (pushforward_zero f)
  map_add' D E := Subtype.ext (pushforward_add f D E)

@[simp]
lemma pushforwardDegreeZero_apply (f : X → Y) (D : degreeZeroSubgroup X) :
    (pushforwardDegreeZero f D : WeilDivisor Y) = pushforward f D :=
  rfl

@[simp]
lemma pushforwardDegreeZero_id :
    pushforwardDegreeZero (id : X → X) = AddMonoidHom.id (degreeZeroSubgroup X) := by
  ext D x
  simp

lemma pushforwardDegreeZero_comp (g : Y → Z) (f : X → Y) :
    pushforwardDegreeZero (g ∘ f) =
      (pushforwardDegreeZero g).comp (pushforwardDegreeZero f) := by
  ext D z
  simp [pushforward_comp]

/-- The subgroup of divisors of weighted degree zero for a weight function on points.

For a curve over a field `k`, the intended weight is `x ↦ [κ(x) : k]`, giving the formal
degree-zero divisor group before principal divisors are introduced. -/
@[expose] noncomputable def weightedDegreeZeroSubgroup (w : X → ℤ) : AddSubgroup (WeilDivisor X) :=
  (weightedDegree w).ker

@[simp]
lemma mem_weightedDegreeZeroSubgroup (w : X → ℤ) (D : WeilDivisor X) :
    D ∈ weightedDegreeZeroSubgroup w ↔ weightedDegree w D = 0 :=
  AddMonoidHom.mem_ker

@[simp]
lemma weightedDegree_coe_weightedDegreeZeroSubgroup (w : X → ℤ)
    (D : weightedDegreeZeroSubgroup w) : weightedDegree w (D : WeilDivisor X) = 0 :=
  D.property

/-- The degree-corrected representative of a divisor in the weighted degree-zero divisor group.

For a weight-one base point `x₀`, this is `D - weightedDegree(D) • [x₀]`, viewed as a
weighted-degree-zero divisor. -/
noncomputable def weightedAbelJacobiDegreeZeroDivisor (w : X → ℤ) {x₀ : X} (hx₀ : w x₀ = 1) :
    WeilDivisor X →+ weightedDegreeZeroSubgroup w where
  toFun D := ⟨D - weightedDegree w D • ofPoint x₀, by
    rw [mem_weightedDegreeZeroSubgroup, map_sub, map_zsmul, weightedDegree_ofPoint, hx₀]
    simp⟩
  map_zero' := Subtype.ext <| by simp
  map_add' D E := Subtype.ext <| by
    simp only [AddSubgroup.coe_add, map_add, add_zsmul]
    exact add_sub_add_comm _ _ _ _

@[simp]
lemma coe_weightedAbelJacobiDegreeZeroDivisor (w : X → ℤ) {x₀ : X}
    (hx₀ : w x₀ = 1) (D : WeilDivisor X) :
    (weightedAbelJacobiDegreeZeroDivisor w hx₀ D : WeilDivisor X) =
      D - weightedDegree w D • ofPoint x₀ := by
  rfl

/-- For strictly positive weights, an effective divisor lying in the weighted degree-zero
subgroup is zero. -/
lemma coe_weightedDegreeZeroSubgroup_eq_zero_of_nonneg {w : X → ℤ} (hw : ∀ x, 0 < w x)
    {D : weightedDegreeZeroSubgroup w} (hD : 0 ≤ (D : WeilDivisor X)) :
    (D : WeilDivisor X) = 0 :=
  eq_zero_of_weightedDegree_eq_zero_of_pos hw hD
    (weightedDegree_coe_weightedDegreeZeroSubgroup w D)

lemma pointDifference_mem_weightedDegreeZeroSubgroup {w : X → ℤ} {x y : X}
    (h : w x = w y) : pointDifference x y ∈ weightedDegreeZeroSubgroup w := by
  simp [h]

/-! ### Degree-corrected point divisors -/

/-- The divisor `[x] - w(x)[x₀]`.

For the geometric weight `w x = [κ(x) : k]` and a rational base point `x₀` with `w x₀ = 1`,
this is the degree-zero divisor underlying the Abel-Jacobi class of the closed point `x`.
In the algebraically closed/unweighted specialization, this recovers `pointDifference x x₀`. -/
noncomputable def weightedPointBaseDifference (w : X → ℤ) (x₀ x : X) : WeilDivisor X :=
  ofPoint x - w x • ofPoint x₀

/-- The degree-corrected point divisor is `[x]` minus `w x` copies of the base point `[x₀]`.
This exposes the definition as a public equation for use across modules. -/
lemma weightedPointBaseDifference_eq_ofPoint_sub_zsmul (w : X → ℤ) (x₀ x : X) :
    weightedPointBaseDifference w x₀ x = ofPoint x - w x • ofPoint x₀ := by
  rfl

/-- If the point has weight `1`, the degree-corrected point divisor is the usual point
difference. -/
@[simp]
lemma weightedPointBaseDifference_eq_pointDifference_of_weight_eq_one {w : X → ℤ} {x₀ x : X}
    (hx : w x = 1) : weightedPointBaseDifference w x₀ x = pointDifference x x₀ := by
  simp [weightedPointBaseDifference, pointDifference, hx]

/-- Coefficients of the degree-corrected point divisor, used as the pointwise simp form of
`weightedPointBaseDifference`. -/
@[simp]
lemma coeff_weightedPointBaseDifference [DecidableEq X] (w : X → ℤ) (x₀ x y : X) :
    coeff (weightedPointBaseDifference w x₀ x) y =
      (if y = x then 1 else 0) - if y = x₀ then w x else 0 := by
  simp [weightedPointBaseDifference, ofPoint, coeff, Finsupp.single_apply, eq_comm]

/-- The support of `[x] - w(x)[x₀]` is contained in `{x, x₀}`. -/
lemma support_weightedPointBaseDifference_subset [DecidableEq X] (w : X → ℤ) (x₀ x : X) :
    (weightedPointBaseDifference w x₀ x).support ⊆ {x, x₀} := by
  refine Finsupp.support_sub.trans ?_
  rw [support_ofPoint, Finset.insert_eq]
  exact Finset.union_subset_union_right (Finsupp.support_smul.trans (support_ofPoint x₀).subset)

/-- If the base point has weight `1`, the divisor `[x₀] - w(x₀)[x₀]` is zero. -/
lemma weightedPointBaseDifference_self {w : X → ℤ} {x₀ : X} (hx₀ : w x₀ = 1) :
    weightedPointBaseDifference w x₀ x₀ = 0 := by
  simp [weightedPointBaseDifference, hx₀]

/-- The weighted degree of `[x] - w(x)[x₀]` is `w(x) * (1 - w(x₀))`. -/
@[simp]
lemma weightedDegree_weightedPointBaseDifference (w : X → ℤ) (x₀ x : X) :
    weightedDegree w (weightedPointBaseDifference w x₀ x) = w x * (1 - w x₀) := by
  simp [weightedPointBaseDifference, mul_sub]

/-- If the base point has weight `1`, then `[x] - w(x)[x₀]` has weighted degree zero. -/
lemma weightedPointBaseDifference_mem_weightedDegreeZeroSubgroup {w : X → ℤ} {x₀ : X}
    (hx₀ : w x₀ = 1) (x : X) :
    weightedPointBaseDifference w x₀ x ∈ weightedDegreeZeroSubgroup w := by
  simp [hx₀]

/-- Changing the base point in the weighted point-base divisor translates it by
`w(x) • ([x₀] - [y₀])`. -/
lemma weightedPointBaseDifference_change_base (w : X → ℤ) (x₀ y₀ x : X) :
    weightedPointBaseDifference w y₀ x =
      weightedPointBaseDifference w x₀ x + w x • pointDifference x₀ y₀ := by
  simp [weightedPointBaseDifference, pointDifference, sub_eq_add_neg, add_assoc,
    add_left_comm, add_comm]

/-- The difference between the weighted point-base divisors for two base points is
`w(x) • ([x₀] - [y₀])`. -/
lemma weightedPointBaseDifference_sub_change_base (w : X → ℤ) (x₀ y₀ x : X) :
    weightedPointBaseDifference w y₀ x - weightedPointBaseDifference w x₀ x =
      w x • pointDifference x₀ y₀ := by
  rw [weightedPointBaseDifference_change_base, add_sub_cancel_left]

/-- Subtracting two degree-corrected point divisors with the same base point cancels the base
term when the two points have equal weight. -/
lemma weightedPointBaseDifference_sub_same_base (w : X → ℤ) {x₀ x y : X} (hxy : w x = w y) :
    weightedPointBaseDifference w x₀ x - weightedPointBaseDifference w x₀ y =
      pointDifference x y := by
  simp [weightedPointBaseDifference, pointDifference, hxy, sub_eq_add_neg, add_assoc,
    add_left_comm, add_comm]

/-- Pushforward as a homomorphism on weighted degree-zero divisors, when the target weight
pulls back to the source weight. -/
@[expose] noncomputable def pushforwardWeightedDegreeZero (wX : X → ℤ) (wY : Y → ℤ) (f : X → Y)
    (hw : ∀ x, wY (f x) = wX x) :
    weightedDegreeZeroSubgroup wX →+ weightedDegreeZeroSubgroup wY where
  toFun D :=
    ⟨pushforward f D, by
      rw [mem_weightedDegreeZeroSubgroup, weightedDegree_pushforward]
      simp [Function.comp_def, hw]⟩
  map_zero' := Subtype.ext (pushforward_zero f)
  map_add' D E := Subtype.ext (pushforward_add f D E)

@[simp]
lemma pushforwardWeightedDegreeZero_apply (wX : X → ℤ) (wY : Y → ℤ) (f : X → Y)
    (hw : ∀ x, wY (f x) = wX x) (D : weightedDegreeZeroSubgroup wX) :
    (pushforwardWeightedDegreeZero wX wY f hw D : WeilDivisor Y) = pushforward f D :=
  rfl

@[simp]
lemma pushforwardWeightedDegreeZero_id (w : X → ℤ) :
    pushforwardWeightedDegreeZero w w (id : X → X) (fun _ => rfl) =
      AddMonoidHom.id (weightedDegreeZeroSubgroup w) := by
  ext D x
  simp

lemma pushforwardWeightedDegreeZero_comp (wX : X → ℤ) (wY : Y → ℤ) (wZ : Z → ℤ)
    (f : X → Y) (g : Y → Z) (hf : ∀ x, wY (f x) = wX x) (hg : ∀ y, wZ (g y) = wY y) :
    pushforwardWeightedDegreeZero wX wZ (g ∘ f) (fun x => by simp [hg (f x), hf x]) =
      (pushforwardWeightedDegreeZero wY wZ g hg).comp
        (pushforwardWeightedDegreeZero wX wY f hf) := by
  ext D z
  simp [pushforward_comp]

end

end WeilDivisor

end AlgebraicGeometry

end TauCeti
