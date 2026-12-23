/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Normalization.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.Normalization.Order
import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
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
has support exactly `M ∖ U'`; `x` is its *defining function*. The divisor does not depend on the
choice of `U`, so `TauCeti.AlgebraicGeometry.PDivisor` stores `U'` and `x` and asks only that some
such `U` exist. Unlike its Cartier divisor, a `P`-divisor remembers `x`, which the intersection of
`P`-divisors with rational equivalences uses.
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
  on `M^ν`, so `x` has nonzero order where `ν^* x` does over it
  (`TauCeti.AlgebraicGeometry.Scheme.ord_ne_zero_iff_exists_ord_fromNormalization_ne_zero`).
* `TauCeti.AlgebraicGeometry.PDivisor.mem_support_and_coheight_eq_one_iff`: on a normal scheme,
  the codimension-one points of the support of a `P`-divisor are the points off `U'` at which its
  defining function has nonzero order.

## References

* A. Kresch, *Canonical rational equivalence of intersections of divisors*, Invent. Math. 136
  (1999), 483–496, arXiv:alg-geom/9710011: Definition 1.1, Remark 1.2 and Definition 1.4, and the
  example on p. 4 of arXiv v2 (page numbers here refer to that version).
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
divisor given by `x` off `V` and `1` on `V` is all of `M ∖ V` (Kresch, arXiv v2 p. 4, for the
fibre over `0` of a dominant morphism to `ℙ¹`). -/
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
  have hb : ν.stalkMap w a ∈ maximalIdeal _ :=
    (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp ha (isUnit_of_map_unit _ _ hu)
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

/-- If, at every point `q` off `V`, the rational function `x` has nonzero order exactly when its
pullback has nonzero order at some point of the normalization over `q`, then the support is the
closure of the points off `V` at which `x` has nonzero order. -/
private theorem cartierSupport_eq_closure_of_forall_ord_ne_zero_iff [IsLocallyNoetherian M]
    {V : M.Opens} {x : M.functionField}
    (h : ∀ q ∉ V, M.ord x q ≠ 0 ↔ ∃ w, (M.fromSpecStalk (genericPoint M)).fromNormalization w = q ∧
      (M.fromSpecStalk (genericPoint M)).normalization.ord
        ((M.fromSpecStalk (genericPoint M)).fromNormalization.functionFieldMap.hom x) w ≠ 0) :
    M.cartierSupport V x = closure {p | p ∉ V ∧ M.ord x p ≠ 0} := by
  ext p
  rw [mem_cartierSupport_iff, TauCeti.AlgebraicGeometry.Scheme.mem_closure_setOf_ord_ne_zero_iff]
  constructor
  · rintro ⟨w, hwV, hw0, hwp⟩
    exact ⟨_, hwV, (h _ hwV).mpr ⟨w, rfl, hw0⟩, hwp⟩
  · rintro ⟨q, hqV, hq0, hqp⟩
    obtain ⟨w, rfl, hw0⟩ := (h q hqV).mp hq0
    exact ⟨w, hqV, hw0, hqp⟩

/-- On a normal scheme, which is its own normalization, the support is the union of the
components of the Weil divisor: the closure of the points off `V` at which `x` has nonzero order
(Kresch, Remark 1.2). -/
theorem cartierSupport_eq_closure [IsLocallyNoetherian M]
    [TauCeti.AlgebraicGeometry.IsNormalScheme M] (V : M.Opens) (x : M.functionField) :
    M.cartierSupport V x = closure {p | p ∉ V ∧ M.ord x p ≠ 0} := by
  set ν := (M.fromSpecStalk (genericPoint M)).fromNormalization
  refine cartierSupport_eq_closure_of_forall_ord_ne_zero_iff fun q _ ↦ ?_
  simp only [Scheme.Hom.ord_functionFieldMap_of_isIso_stalkMap]
  constructor
  · intro hq0
    obtain ⟨w, rfl⟩ := ν.surjective q
    exact ⟨w, rfl, hq0⟩
  · rintro ⟨w, rfl, hw0⟩
    exact hw0

/-- **The support of an effective divisor** (Kresch, Remark 1.2). On an integral scheme locally of
finite type over a field, if `x` is regular at every point off `V`, the support is the union of the
components of the Weil divisor: the closure of the points off `V` at which `x` has nonzero order. -/
theorem cartierSupport_eq_closure_of_forall_exists_algebraMap_eq [IsLocallyNoetherian M]
    {k : Type u} [Field k] (s : M ⟶ Spec (.of k)) [LocallyOfFiniteType s] {V : M.Opens}
    {x : M.functionField}
    (hx : ∀ p ∉ V, ∃ a : M.presheaf.stalk p, algebraMap _ M.functionField a = x) :
    M.cartierSupport V x = closure {p | p ∉ V ∧ M.ord x p ≠ 0} :=
  cartierSupport_eq_closure_of_forall_ord_ne_zero_iff fun q hqV ↦
    have ⟨a, ha⟩ := hx q hqV
    TauCeti.AlgebraicGeometry.Scheme.ord_ne_zero_iff_exists_ord_fromNormalization_ne_zero s a ha

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry

variable (M : Scheme.{u}) [IsIntegral M]
  [IsLocallyNoetherian (M.fromSpecStalk (genericPoint M)).normalization]

/-- A **`P`-divisor** on an integral scheme `M` (Kresch, Definition 1.4): nonempty opens `U`, `U'`
covering `M` and a nonzero rational function `x`, its *defining function*, invertible on `U ∩ U'`,
such that the Cartier divisor `D` given by `x` on `U` and by `1` on `U'` has support, read on the
normalization, exactly `M ∖ U'`. Since `D` does not depend on the choice of `U`, only its existence
is recorded. Two `P`-divisors with the same Cartier divisor can differ by their defining
functions. -/
@[ext]
structure PDivisor where
  /-- The open on which the divisor is trivial, the complement of its support. -/
  U' : M.Opens
  nonempty_U' : (U' : Set M).Nonempty
  /-- The defining function. -/
  definingFunction : M.functionFieldˣ
  /-- Some nonempty open `U`, on which the divisor is cut out by the defining function, covers `M`
  together with `U'`, and the defining function is invertible at every point of `U ∩ U'`. -/
  exists_open : ∃ U : M.Opens, (U : Set M).Nonempty ∧ U ⊔ U' = ⊤ ∧
    ∀ p ∈ U ⊓ U', ∃ a : M.presheaf.stalk p, IsUnit a ∧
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

section Normal

variable [IsLocallyNoetherian M] [IsNormalScheme M]

/-- **The prime divisors of the support on a normal scheme.** On a normal scheme, the
codimension-one points of the support of a `P`-divisor are the points off `U'` at which its
defining function has nonzero order, the generic points of the components of its Weil divisor. -/
theorem mem_support_and_coheight_eq_one_iff {w : M} :
    w ∈ D.support ∧ coheight w = 1 ↔
      w ∉ D.U' ∧ M.ord (D.definingFunction : M.functionField) w ≠ 0 := by
  constructor
  · rintro ⟨hw, hw1⟩
    have hwU := D.mem_support_iff.mp hw
    have hw' : w ∈ M.cartierSupport D.U' D.definingFunction := by
      rwa [D.cartierSupport_eq]
    rw [M.cartierSupport_eq_closure, Scheme.mem_closure_setOf_ord_ne_zero_iff] at hw'
    obtain ⟨q, -, hq0, hqw⟩ := hw'
    have hq1 : coheight q = 1 := Scheme.coheight_eq_one_of_ord_ne_zero hq0
    -- A codimension-one point specializing to the codimension-one point `w` is `w` itself.
    obtain rfl : w = q := congrArg Subtype.val
      (CodimensionOnePoint.eq_of_specializes (x := ⟨w, hw1⟩) (y := ⟨q, hq1⟩) hqw).symm
    exact ⟨hwU, hq0⟩
  · rintro ⟨hwU, hw0⟩
    exact ⟨D.mem_support_iff.mpr hwU, Scheme.coheight_eq_one_of_ord_ne_zero hw0⟩

/-- On a normal scheme, the defining function of a `P`-divisor has nonzero order at every
codimension-one point of its support. -/
theorem ord_definingFunction_ne_zero {w : M} (hw : w ∈ D.support) (hw1 : coheight w = 1) :
    M.ord (D.definingFunction : M.functionField) w ≠ 0 :=
  ((D.mem_support_and_coheight_eq_one_iff).mp ⟨hw, hw1⟩).2

end Normal

/-- **The `P`-divisor of zeros of a function** (Kresch, arXiv v2 p. 4). A nonzero rational
function `x`, regular on `U`, with inverse regular on `U'`, and vanishing at every point off `U'`,
is the defining function of a `P`-divisor whose support is `M ∖ U'`, its zero locus. For a dominant
morphism `M ⟶ ℙ¹`, the pullback of the coordinate on the preimages of `ℙ¹ ∖ ∞` and `ℙ¹ ∖ 0` is an
example, with support the fibre over `0`. -/
noncomputable def ofZeroLocus (U U' : M.Opens) (hU : (U : Set M).Nonempty)
    (hU' : (U' : Set M).Nonempty) (hsup : U ⊔ U' = ⊤) (x : M.functionFieldˣ)
    (hxU : ∀ p ∈ U, ∃ a : M.presheaf.stalk p, algebraMap _ M.functionField a = x)
    (hxU' : ∀ p ∈ U', ∃ b : M.presheaf.stalk p, algebraMap _ M.functionField b = x⁻¹)
    (hx0 : ∀ p ∉ U', ∃ a ∈ maximalIdeal (M.presheaf.stalk p),
      algebraMap _ M.functionField a = x) : PDivisor M where
  U' := U'
  nonempty_U' := hU'
  definingFunction := x
  exists_open := by
    refine ⟨U, hU, hsup, fun p hp ↦ ?_⟩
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
theorem ofZeroLocus_U' : (ofZeroLocus U U' hU hU' hsup x hxU hxU' hx0).U' = U' :=
  (rfl)

@[simp]
theorem ofZeroLocus_definingFunction :
    (ofZeroLocus U U' hU hU' hsup x hxU hxU' hx0).definingFunction = x :=
  (rfl)

end PDivisor

end TauCeti.AlgebraicGeometry
