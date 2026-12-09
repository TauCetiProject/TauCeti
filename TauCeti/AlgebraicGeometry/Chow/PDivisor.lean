/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import TauCeti.AlgebraicGeometry.Normalization.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.FiniteType
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.OrderOfVanishing.Norm
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ZeroLocus

/-!
# `P`-divisors and supports read on the normalization

Let `M` be an integral scheme and `ν : M^ν ⟶ M` its normalization in its function field, along
`Spec k(M) ⟶ M`, which is integral and birational. Following Kresch, a Cartier divisor `D` on `M`
whose local equation is a rational function `x` off an open `V` and `1` on `V` has *support* `|D|`
the image under `ν` of the prime divisors of `M^ν` along which `ν^* D` has nonzero order. These are
the codimension-one points `w` of `M^ν` with `ν w ∉ V` and `ord_w(ν^* x) ≠ 0`; they are locally
finite, so `|D|` is closed. Reading the support on the normalization, rather than off the Weil
divisor of `D` on `M`, keeps the components where orders along different branches cancel: for the
nodal cubic normalized by `𝔸¹_τ` with node at `τ = ±1`, the function `(τ - 1)/(τ + 1)` has Weil
divisor zero but support the node.

A *`P`-divisor* is a triple `(U, U', x)` of nonempty opens covering `M` and a nonzero rational
function `x`, invertible on `U ∩ U'`, such that the divisor given by `x` on `U` and by `1` on `U'`
has support exactly `M ∖ U'`; `x` is its *defining function*. Unlike its Cartier divisor, the
triple remembers `x`, which the intersection of `P`-divisors with rational equivalences uses.
The basic example is the divisor of zeros of a function `x` regular on `U` whose inverse is regular
on `U'`, vanishing exactly off `U'`, such as the pullback of the coordinate along a dominant
morphism `M ⟶ ℙ¹` with `U`, `U'` the preimages of `ℙ¹ ∖ ∞` and `ℙ¹ ∖ 0`.

## Main definitions

* `AlgebraicGeometry.Scheme.cartierSupport M V x`: the support, read on the normalization, of the
  divisor with local equation `x` off `V` and `1` on `V`.
* `TauCeti.AlgebraicGeometry.PDivisor M`: `P`-divisors on `M`, with their support
  `TauCeti.AlgebraicGeometry.PDivisor.support`.
* `TauCeti.AlgebraicGeometry.PDivisor.ofZeroLocus`: the `P`-divisor of zeros of a function.

## Main results

* `AlgebraicGeometry.Scheme.mem_cartierSupport_iff`: a point lies in the support exactly when it
  specializes from the image of a codimension-one point of `M^ν` off `V` where `ν^* x` has nonzero
  order; `AlgebraicGeometry.Scheme.isClosed_cartierSupport`: the support is closed.
* `AlgebraicGeometry.Scheme.cartierSupport_eq_compl_of_mem_maximalIdeal`: if `x⁻¹` is regular on
  `V` and `x` is regular and vanishes at every point off `V`, the support is `M ∖ V`. By Krull's
  principal ideal theorem, a nonunit germ of `ν^* x` vanishes along a codimension-one generization.
* `AlgebraicGeometry.Scheme.cartierSupport_eq_closure` and
  `AlgebraicGeometry.Scheme.cartierSupport_eq_closure_of_forall_exists_algebraMap_eq`: for normal
  `M`, or for `x` regular off `V` on `M` locally of finite type over a field, the support is the
  union of the components of the Weil divisor of `D`, the closure of the points off `V` where `x`
  has nonzero order. In the second case the orders of `x` on `M` are sums of nonnegative orders
  on `M^ν` (`AlgebraicGeometry.Scheme.Hom.ord_norm_eq_finsum_of_isAffineOpen`).

## References

* A. Kresch, *Canonical rational equivalence of intersections of divisors*, Invent. Math. 136
  (1999), 483–496, Definition 1.1, Remark 1.2 and Definition 1.4, and the example on p. 4.
-/

public section

open AlgebraicGeometry Order Topology TopologicalSpace CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme

variable (M : Scheme.{u}) [IsIntegral M]
  [IsLocallyNoetherian (M.fromSpecStalk (genericPoint M)).normalization]

/-- The support, read on the normalization `ν : M^ν ⟶ M`, of the divisor with local equation the
rational function `x` off the open `V` and `1` on `V`: the image under `ν` of the closure of the
points `w` of `M^ν` with `ν w ∉ V` at which `ν^* x` has nonzero order. These are codimension-one
points (`AlgebraicGeometry.Scheme.ord` vanishes elsewhere), and the image is the union of the images
of the prime divisors they define (`AlgebraicGeometry.Scheme.mem_cartierSupport_iff`). -/
noncomputable def cartierSupport (V : M.Opens) (x : M.functionField) : Set M :=
  (M.fromSpecStalk (genericPoint M)).fromNormalization ''
    closure {w | (M.fromSpecStalk (genericPoint M)).fromNormalization w ∉ V ∧
      (M.fromSpecStalk (genericPoint M)).normalization.ord
        ((M.fromSpecStalk (genericPoint M)).fromNormalization.functionFieldMap.hom x) w ≠ 0}

variable {M}

/-- A point lies in the support exactly when it specializes from the image of a point `w` of the
normalization, off `V`, at which the pullback of `x` has nonzero order. -/
theorem mem_cartierSupport_iff {V : M.Opens} {x : M.functionField} {p : M} :
    p ∈ M.cartierSupport V x ↔ ∃ w, (M.fromSpecStalk (genericPoint M)).fromNormalization w ∉ V ∧
      (M.fromSpecStalk (genericPoint M)).normalization.ord
        ((M.fromSpecStalk (genericPoint M)).fromNormalization.functionFieldMap.hom x) w ≠ 0 ∧
      (M.fromSpecStalk (genericPoint M)).fromNormalization w ⤳ p := by
  set ν := (M.fromSpecStalk (genericPoint M)).fromNormalization
  simp only [cartierSupport, Set.mem_image,
    TauCeti.AlgebraicGeometry.Scheme.mem_closure_setOf_ord_ne_zero_iff]
  constructor
  · rintro ⟨z, ⟨w, hwV, hw0, hwz⟩, rfl⟩
    exact ⟨w, hwV, hw0, hwz.map ν.continuous⟩
  · rintro ⟨w, hwV, hw0, hwp⟩
    obtain ⟨z, hwz, rfl⟩ := ν.isClosedMap.specializingMap hwp
    exact ⟨z, ⟨w, hwV, hw0, hwz⟩, rfl⟩

/-- The support is closed. -/
theorem isClosed_cartierSupport (V : M.Opens) (x : M.functionField) :
    IsClosed (M.cartierSupport V x) :=
  (M.fromSpecStalk (genericPoint M)).fromNormalization.isClosedMap _ isClosed_closure

/-- The support misses `V`, where the divisor is trivial. -/
theorem cartierSupport_subset_compl (V : M.Opens) (x : M.functionField) :
    M.cartierSupport V x ⊆ (V : Set M)ᶜ := by
  rintro p hp hpV
  obtain ⟨w, hwV, -, hwp⟩ := mem_cartierSupport_iff.mp hp
  exact hwV (hwp.mem_open V.isOpen hpV)

/-- The zero function, whose orders vanish by convention, has empty support. -/
@[simp]
theorem cartierSupport_zero (V : M.Opens) : M.cartierSupport V 0 = ∅ := by
  simp [cartierSupport]

/-- A function and its inverse have the same support. -/
@[simp]
theorem cartierSupport_inv (V : M.Opens) (x : M.functionField) :
    M.cartierSupport V x⁻¹ = M.cartierSupport V x := by
  simp [cartierSupport, ord_inv]

/-- The trivial divisor, with local equation `1` everywhere, has empty support. -/
@[simp]
theorem cartierSupport_top (x : M.functionField) : M.cartierSupport ⊤ x = ∅ :=
  Set.subset_empty_iff.mp ((cartierSupport_subset_compl ⊤ x).trans (by simp))

/-- **The support of a divisor of zeros.** Let `x` be a nonzero rational function whose inverse is
regular on `V` and which is regular and vanishes at every point off `V`. Then the support of the
divisor given by `x` off `V` and `1` on `V` is all of `M ∖ V` (Kresch, p. 4, for the fibre over `0`
of a dominant morphism to `ℙ¹`). -/
theorem cartierSupport_eq_compl_of_mem_maximalIdeal {V : M.Opens} {x : M.functionField}
    (hx : x ≠ 0)
    (hxV : ∀ p ∈ V, ∃ b : M.presheaf.stalk p, algebraMap _ M.functionField b = x⁻¹)
    (hxVc : ∀ p ∉ V, ∃ a ∈ maximalIdeal (M.presheaf.stalk p),
      algebraMap _ M.functionField a = x) :
    M.cartierSupport V x = (V : Set M)ᶜ := by
  set ν := (M.fromSpecStalk (genericPoint M)).fromNormalization
  refine (cartierSupport_subset_compl V x).antisymm fun p hp ↦ ?_
  obtain ⟨w, rfl⟩ := ν.surjective p
  obtain ⟨a, ha, hax⟩ := hxVc (ν w) hp
  -- The pullback of `x` is a nonzero germ at `w` in the maximal ideal, since `ν` is local.
  have hb : ν.stalkMap w a ∈ maximalIdeal _ := fun hu ↦ ha (isUnit_of_map_unit _ _ hu)
  have hy : ν.functionFieldMap.hom x =
      algebraMap _ (M.fromSpecStalk (genericPoint M)).normalization.functionField
        (ν.stalkMap w a) := by
    rw [← hax, Scheme.Hom.functionFieldMap_algebraMap_stalk]
  have hb0 : ν.stalkMap w a ≠ 0 := by
    rintro h
    rw [h, map_zero, map_eq_zero_iff _ ν.functionFieldMap.hom.injective] at hy
    exact hx hy
  obtain ⟨η, hη1, hηw, hηpos⟩ :=
    TauCeti.AlgebraicGeometry.Scheme.exists_coheight_eq_one_specializes_ord_pos hb hb0
  rw [← hy] at hηpos
  refine mem_cartierSupport_iff.mpr ⟨η, fun hηV ↦ ?_, hηpos.ne', hηw.map ν.continuous⟩
  -- Where `x⁻¹` is regular, the pullback of `x` has no zero.
  obtain ⟨c, hc⟩ := hxV (ν η) hηV
  have hc' := TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_nonneg hη1
    (specializes_refl η) (ν.stalkMap η c)
  rw [← Scheme.Hom.functionFieldMap_algebraMap_stalk, hc, map_inv₀, ord_inv] at hc'
  omega

/-- On a normal scheme, which is its own normalization, the support is the union of the
components of the Weil divisor: the closure of the points off `V` at which `x` has nonzero order
(Kresch, Remark 1.2). -/
theorem cartierSupport_eq_closure [IsLocallyNoetherian M]
    [TauCeti.AlgebraicGeometry.IsNormalScheme M] (V : M.Opens) (x : M.functionField) :
    M.cartierSupport V x = closure {p | p ∉ V ∧ M.ord x p ≠ 0} := by
  set ν := (M.fromSpecStalk (genericPoint M)).fromNormalization
  ext p
  rw [mem_cartierSupport_iff, TauCeti.AlgebraicGeometry.Scheme.mem_closure_setOf_ord_ne_zero_iff]
  simp only [TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap]
  constructor
  · rintro ⟨w, hwV, hw0, hwp⟩
    exact ⟨ν w, hwV, hw0, hwp⟩
  · rintro ⟨q, hqV, hq0, hqp⟩
    obtain ⟨w, rfl⟩ := ν.surjective q
    exact ⟨w, hqV, hq0, hqp⟩

omit [IsLocallyNoetherian (M.fromSpecStalk (genericPoint M)).normalization] in
/-- The normalization of an integral scheme is birational, so the norm of the pullback of a
rational function is that function. -/
private theorem norm_functionFieldMap_fromNormalization (x : M.functionField) :
    letI := (M.fromSpecStalk (genericPoint M)).fromNormalization.functionFieldMap.hom.toAlgebra
    Algebra.norm M.functionField
      ((M.fromSpecStalk (genericPoint M)).fromNormalization.functionFieldMap.hom x) = x := by
  let _ := (M.fromSpecStalk (genericPoint M)).fromNormalization.functionFieldMap.hom.toAlgebra
  have hbij : Function.Bijective (algebraMap M.functionField
      (M.fromSpecStalk (genericPoint M)).normalization.functionField) :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have h1 : Module.finrank M.functionField
      (M.fromSpecStalk (genericPoint M)).normalization.functionField = 1 := by
    rw [← (AlgEquiv.ofBijective (Algebra.ofId _ _) hbij).toLinearEquiv.finrank_eq,
      Module.finrank_self]
  exact (Algebra.norm_algebraMap x).trans (by rw [h1, pow_one])

/-- Over a field, at a point `q` where `x` is regular, `x` has nonzero order exactly when its
pullback has nonzero order at some point of the normalization over `q`: the order of `x` at a
codimension-one `q` is the sum of the nonnegative orders `[κ(w) : κ(q)] ord_w(ν^* x)`, and the
normalization preserves codimension one. -/
private theorem ord_ne_zero_iff_exists_ord_fromNormalization_ne_zero [IsLocallyNoetherian M]
    {k : Type u} [Field k] (s : M ⟶ Spec (.of k)) [LocallyOfFiniteType s] {x : M.functionField}
    {q : M} (a : M.presheaf.stalk q) (ha : algebraMap _ M.functionField a = x) :
    M.ord x q ≠ 0 ↔ ∃ w, (M.fromSpecStalk (genericPoint M)).fromNormalization w = q ∧
      (M.fromSpecStalk (genericPoint M)).normalization.ord
        ((M.fromSpecStalk (genericPoint M)).fromNormalization.functionFieldMap.hom x) w ≠ 0 := by
  set ν := (M.fromSpecStalk (genericPoint M)).fromNormalization with hν
  have : IsSchemeTheoreticallyDominant (M.fromSpecStalk (genericPoint M)) := .of_isDominant _
  have : IsFinite ν := by
    open TauCeti.AlgebraicGeometry in
    exact isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType s
  have hnonneg (w) (hw : ν w = q) :
      0 ≤ (M.fromSpecStalk (genericPoint M)).normalization.ord (ν.functionFieldMap.hom x) w := by
    subst hw
    rw [← ha, Hom.functionFieldMap_algebraMap_stalk]
    rcases eq_or_ne (ν.stalkMap w a) 0 with h0 | h0
    · simp [h0]
    · exact ord_algebraMap_nonneg h0
  by_cases hq1 : coheight q = 1
  · obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hqV₀, -⟩ :=
      M.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ q) isOpen_univ
    have hfin : (ν.appLE V₀ (ν ⁻¹ᵁ V₀) le_rfl).hom.Finite := by
      rw [Hom.appLE_eq_app]
      exact ν.finite_app V₀ hV₀
    have H := Hom.ord_norm_eq_finsum_of_isAffineOpen ν hV₀ (hV₀.preimage ν) hfin hqV₀ hq1
      (ν.functionFieldMap.hom x)
    rw [norm_functionFieldMap_fromNormalization] at H
    rw [H, finsum_mem_eq_finite_toFinset_sum _ (ν.finite_preimage_singleton q), Ne,
      Finset.sum_eq_zero_iff_of_nonneg fun w hw ↦ mul_nonneg
        (hnonneg w (by simpa using hw)) (Nat.cast_nonneg _)]
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, not_forall,
      mul_eq_zero, Nat.cast_eq_zero, (ν.residueDegree_ne_zero_iff _).mpr
        (ν.finite_residueField _), or_false, exists_prop, ne_eq, ← hν]
  · rw [ord_eq_zero_of_coheight_neq_one hq1, ne_self_iff_false, false_iff]
    rintro ⟨w, rfl, hw0⟩
    have hw1 : coheight w = 1 := by
      by_contra h
      exact hw0 (ord_eq_zero_of_coheight_neq_one h _)
    exact hq1 (ν.coheight_apply_eq_one k s w hw1)

/-- **The support of an effective divisor** (Kresch, Remark 1.2). On an integral scheme locally of
finite type over a field, if `x` is regular at every point off `V`, the support is the union of the
components of the Weil divisor: the closure of the points off `V` at which `x` has nonzero order. -/
theorem cartierSupport_eq_closure_of_forall_exists_algebraMap_eq [IsLocallyNoetherian M]
    {k : Type u} [Field k] (s : M ⟶ Spec (.of k)) [LocallyOfFiniteType s] {V : M.Opens}
    {x : M.functionField}
    (hx : ∀ p ∉ V, ∃ a : M.presheaf.stalk p, algebraMap _ M.functionField a = x) :
    M.cartierSupport V x = closure {p | p ∉ V ∧ M.ord x p ≠ 0} := by
  ext p
  rw [mem_cartierSupport_iff, TauCeti.AlgebraicGeometry.Scheme.mem_closure_setOf_ord_ne_zero_iff]
  constructor
  · rintro ⟨w, hwV, hw0, hwp⟩
    obtain ⟨a, ha⟩ := hx _ hwV
    exact ⟨_, hwV, (ord_ne_zero_iff_exists_ord_fromNormalization_ne_zero s a ha).mpr
      ⟨w, rfl, hw0⟩, hwp⟩
  · rintro ⟨q, hqV, hq0, hqp⟩
    obtain ⟨a, ha⟩ := hx q hqV
    obtain ⟨w, rfl, hw0⟩ :=
      (ord_ne_zero_iff_exists_ord_fromNormalization_ne_zero s a ha).mp hq0
    exact ⟨w, hqV, hw0, hqp⟩

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry

variable (M : Scheme.{u}) [IsIntegral M]
  [IsLocallyNoetherian (M.fromSpecStalk (genericPoint M)).normalization]

/-- A **`P`-divisor** on an integral scheme `M` (Kresch, Definition 1.4): nonempty opens `U`, `U'`
covering `M` and a nonzero rational function `x`, its *defining function*, invertible on `U ∩ U'`,
such that the Cartier divisor `D` given by `x` on `U` and by `1` on `U'` has support, read on the
normalization, exactly `M ∖ U'`. Two `P`-divisors with the same Cartier divisor can differ by
their defining functions. -/
@[ext]
structure PDivisor where
  /-- The open on which the divisor is cut out by the defining function. -/
  U : M.Opens
  /-- The open on which the divisor is trivial, the complement of its support. -/
  U' : M.Opens
  nonempty_U : (U : Set M).Nonempty
  nonempty_U' : (U' : Set M).Nonempty
  sup_eq_top : U ⊔ U' = ⊤
  /-- The defining function. -/
  definingFunction : M.functionFieldˣ
  /-- The defining function is invertible at every point of `U ∩ U'`. -/
  exists_isUnit : ∀ p ∈ U ⊓ U', ∃ a : M.presheaf.stalk p, IsUnit a ∧
    algebraMap _ M.functionField a = definingFunction
  /-- The support of the divisor is the complement of `U'`. -/
  cartierSupport_eq : M.cartierSupport U' definingFunction = (U' : Set M)ᶜ

namespace PDivisor

variable {M} (D : PDivisor M)

/-- The support `|D|` of a `P`-divisor, read on the normalization; it is `M ∖ U'`
(`TauCeti.AlgebraicGeometry.PDivisor.support_eq_compl`). -/
noncomputable def support : Set M :=
  M.cartierSupport D.U' D.definingFunction

/-- The support of a `P`-divisor is the complement of the open on which it is trivial. -/
theorem support_eq_compl : D.support = (D.U' : Set M)ᶜ :=
  D.cartierSupport_eq

@[simp]
theorem mem_support_iff {p : M} : p ∈ D.support ↔ p ∉ D.U' := by
  rw [support_eq_compl, Set.mem_compl_iff, SetLike.mem_coe]

/-- The support of a `P`-divisor is closed. -/
theorem isClosed_support : IsClosed D.support :=
  M.isClosed_cartierSupport _ _

/-- The support of a `P`-divisor lies in the open on which the defining function cuts it out. -/
theorem support_subset : D.support ⊆ D.U := fun p hp ↦ by
  have hp' : p ∈ D.U ⊔ D.U' := D.sup_eq_top ▸ trivial
  exact (Opens.mem_sup.mp hp').resolve_right ((D.mem_support_iff).mp hp)

/-- **The `P`-divisor of zeros of a function** (Kresch, p. 4). A nonzero rational function `x`,
regular on `U`, with inverse regular on `U'`, and vanishing at every point off `U'`, is the
defining function of a `P`-divisor whose support is `M ∖ U'`, its zero locus. For a dominant
morphism `M ⟶ ℙ¹`, the pullback of the coordinate on the preimages of `ℙ¹ ∖ ∞` and `ℙ¹ ∖ 0` is an
example, with support the fibre over `0`. -/
noncomputable def ofZeroLocus (U U' : M.Opens) (hU : (U : Set M).Nonempty)
    (hU' : (U' : Set M).Nonempty) (hsup : U ⊔ U' = ⊤) (x : M.functionFieldˣ)
    (hxU : ∀ p ∈ U, ∃ a : M.presheaf.stalk p, algebraMap _ M.functionField a = x)
    (hxU' : ∀ p ∈ U', ∃ b : M.presheaf.stalk p, algebraMap _ M.functionField b = x⁻¹)
    (hx0 : ∀ p ∉ U', ∃ a ∈ maximalIdeal (M.presheaf.stalk p),
      algebraMap _ M.functionField a = x) : PDivisor M where
  U := U
  U' := U'
  nonempty_U := hU
  nonempty_U' := hU'
  sup_eq_top := hsup
  definingFunction := x
  exists_isUnit p hp := by
    obtain ⟨a, ha⟩ := hxU p (Opens.mem_inf.mp hp).1
    obtain ⟨b, hb⟩ := hxU' p (Opens.mem_inf.mp hp).2
    refine ⟨a, IsUnit.of_mul_eq_one b (FaithfulSMul.algebraMap_injective _ M.functionField ?_), ha⟩
    rw [map_mul, ha, hb, map_one, Units.val_inv_eq_inv_val, mul_inv_cancel₀ x.ne_zero]
  cartierSupport_eq := M.cartierSupport_eq_compl_of_mem_maximalIdeal x.ne_zero
    (fun p hp ↦ by simpa using hxU' p hp) hx0

variable {U U' : M.Opens} {hU : (U : Set M).Nonempty} {hU' : (U' : Set M).Nonempty}
  {hsup : U ⊔ U' = ⊤} {x : M.functionFieldˣ}
  {hxU : ∀ p ∈ U, ∃ a : M.presheaf.stalk p, algebraMap _ M.functionField a = x}
  {hxU' : ∀ p ∈ U', ∃ b : M.presheaf.stalk p, algebraMap _ M.functionField b = x⁻¹}
  {hx0 : ∀ p ∉ U', ∃ a ∈ maximalIdeal (M.presheaf.stalk p), algebraMap _ M.functionField a = x}

@[simp]
theorem ofZeroLocus_U : (ofZeroLocus U U' hU hU' hsup x hxU hxU' hx0).U = U :=
  (rfl)

@[simp]
theorem ofZeroLocus_U' : (ofZeroLocus U U' hU hU' hsup x hxU hxU' hx0).U' = U' :=
  (rfl)

@[simp]
theorem ofZeroLocus_definingFunction :
    (ofZeroLocus U U' hU hU' hsup x hxU hxU' hx0).definingFunction = x :=
  (rfl)

end PDivisor

end TauCeti.AlgebraicGeometry
