/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BrauerGroup.BaseChange
public import TauCeti.Algebra.BrauerGroup.Quaternion
public import TauCeti.Algebra.BrauerGroup.RealClosed
public import TauCeti.Algebra.CentralSimple.TraceForm
public import TauCeti.Algebra.Order.Ring.Ordering.RealClosure
import Mathlib.FieldTheory.IsRealClosed.Real

/-! # Brauer classes vanishing at an ordering

A Brauer class `β` of a field `K` *vanishes at an ordering `P`* of `K` when it becomes trivial
over every real closure of `K` at `P` (`TauCeti.OrderingSpace.IsRealClosure`). The Brauer group of
a real closed field has order two, so this is the vanishing of the local invariant of `β` at `P`.
A class vanishing at every ordering is one that dies under every homomorphism from `K` to a real
closed field in the universe of `K` (`BrauerGroup.forall_vanishesAt_iff`): a real closed field over
`K` contains the real closure of `K` formed by its elements algebraic over `K`. For the function
field of a real surface this is the hypothesis under which period equals index.

Whether a class vanishes at `P` is detected by the reduced trace form `T_A : x ↦ Trd (x²)` of any
central simple algebra `A` in the class: over a real closed field `T_A` has signature `deg A` if
`A` is split and `-deg A` otherwise, and the signature of `T_A` at `P` can be computed in any real
closure. Hence `β` vanishes at `P` as soon as it dies in one real closure at `P`, the set of
orderings at which it vanishes is clopen, and vanishing is compatible with restriction of
orderings along every field extension, algebraic or not. The set of orderings at which `β` does not
vanish is its nonvanishing locus `BrauerGroup.nonvanishingLocus β`.

## Main definitions

* `BrauerGroup.VanishesAt β P`: `β` becomes trivial over every real closure of `K` at `P`.
* `BrauerGroup.nonvanishingLocus β`: the set of orderings at which `β` does not vanish.

## Main results

* `BrauerGroup.vanishesAt_one`, `BrauerGroup.VanishesAt.mul`, `BrauerGroup.VanishesAt.inv` and
  `BrauerGroup.VanishesAt.pow`: the classes vanishing at `P` are closed under the group
  operations.
* `BrauerGroup.forall_vanishesAt_iff`: a class vanishes at every ordering of `K` exactly when it
  becomes trivial over every real closed field in the universe of `K` with a `K`-algebra structure.
* `BrauerGroup.forall_vanishesAt_of_not_isSemireal`: over a nonreal field every class vanishes at
  every ordering, as there are none.
* `BrauerGroup.not_vanishesAt_quaternion`: the class of Hamilton's quaternions does not vanish at
  the ordering of `ℝ`.
* `BrauerGroup.signature_reducedTraceForm_mul_deg_eq_of_mk_eq`: the signature of the reduced trace
  form divided by the degree only depends on the Brauer class.
* `BrauerGroup.signature_reducedTraceForm_of_mk_eq_one`,
  `BrauerGroup.signature_reducedTraceForm_of_mk_ne_one`: over a real closed field the reduced trace
  form of `A` has signature `deg A` or `-deg A` according to whether `A` is split.
* `BrauerGroup.baseChange_mk_eq_one_iff_signature_reducedTraceForm`: the class of `A` dies in a
  real closed field `S` over `K` exactly when the reduced trace form of `A` has signature `deg A`
  at the ordering of `K` induced by `S`.
* `BrauerGroup.vanishesAt_mk_iff_signature_reducedTraceForm`,
  `BrauerGroup.not_vanishesAt_mk_iff_signature_reducedTraceForm`: the class of `A` vanishes
  at `P` exactly when the signature of its reduced trace form at `P` is `deg A`, and does not
  vanish exactly when it is `-deg A`.
* `BrauerGroup.vanishesAt_iff_baseChange_eq_one`: vanishing can be tested over any one real
  closure.
* `BrauerGroup.vanishesAt_baseChange_iff`, `BrauerGroup.preimage_comap_nonvanishingLocus`:
  compatibility with restriction of orderings along any field extension.
* `BrauerGroup.isClopen_setOf_vanishesAt`, `BrauerGroup.isClopen_nonvanishingLocus`: the vanishing
  and nonvanishing loci are clopen.
* `BrauerGroup.vanishesAt_mul_iff`, `BrauerGroup.nonvanishingLocus_mul`: the nonvanishing locus of a
  product is the symmetric difference of the nonvanishing loci.
* `BrauerGroup.vanishesAt_quaternionClass_iff`: the quaternion symbol `(a, b)` vanishes at `P`
  exactly when `a` or `b` is positive at `P`.

## References

* O. Benoist, *The period-index problem for real surfaces*, Publ. Math. IHÉS 130 (2019), §0.2
  and §6.4.
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer (1998), §1.3.
* J. K. Arason, *Primideale im graduierten Wittring und im mod 2 Cohomologiering*, Math. Z. 145
  (1975), 139–143, Hilfssatz 2.
-/

public section

universe u v

namespace BrauerGroup

open TauCeti
open TauCeti.BrauerGroup (baseChange baseChange_comp baseChange_self)

variable {K : Type u} [Field K]

/-- A Brauer class `β` of `K` **vanishes at the ordering `P`** when it becomes trivial over every
real closure of `K` at `P`. -/
def VanishesAt (β : BrauerGroup.{u, u} K) (P : OrderingSpace K) : Prop :=
  ∀ (R : Type u) [Field R] [Algebra K R], P.IsRealClosure R → baseChange K R β = 1

variable {β γ : BrauerGroup.{u, u} K} {P : OrderingSpace K}

/-- Unfolds `BrauerGroup.VanishesAt`. -/
theorem vanishesAt_iff :
    β.VanishesAt P ↔
      ∀ (R : Type u) [Field R] [Algebra K R], P.IsRealClosure R → baseChange K R β = 1 :=
  Iff.rfl

/-- A class vanishing at `P` becomes trivial over a real closure of `K` at `P`. -/
theorem VanishesAt.baseChange_eq_one (hβ : β.VanishesAt P) {R : Type u} [Field R] [Algebra K R]
    (h : P.IsRealClosure R) : baseChange K R β = 1 :=
  hβ R h

/-- The trivial class vanishes at every ordering. -/
@[simp] theorem vanishesAt_one (P : OrderingSpace K) : (1 : BrauerGroup.{u, u} K).VanishesAt P :=
  fun _ _ _ _ ↦ map_one _

theorem VanishesAt.mul (hβ : β.VanishesAt P) (hγ : γ.VanishesAt P) : (β * γ).VanishesAt P :=
  fun R _ _ h ↦ by rw [map_mul, hβ R h, hγ R h, one_mul]

theorem VanishesAt.inv (hβ : β.VanishesAt P) : β⁻¹.VanishesAt P :=
  fun R _ _ h ↦ by rw [map_inv, hβ R h, inv_one]

theorem VanishesAt.pow (hβ : β.VanishesAt P) (n : ℕ) : (β ^ n).VanishesAt P :=
  fun R _ _ h ↦ by rw [map_pow, hβ R h, one_pow]

/-- **Vanishing at all real closures.** A Brauer class vanishes at every ordering of `K` exactly
when it becomes trivial over every real closed field in the universe of `K` with a `K`-algebra
structure. See also `TauCeti.OrderingSpace.isRealClosure_algebraicClosure`. -/
theorem forall_vanishesAt_iff :
    (∀ P : OrderingSpace K, β.VanishesAt P) ↔
      ∀ (S : Type u) [Field S] [IsRealClosed S] [Algebra K S], baseChange K S β = 1 := by
  refine ⟨fun hβ S _ _ _ ↦ ?_, fun hβ P R _ _ h ↦ ?_⟩
  · have h := OrderingSpace.isRealClosure_algebraicClosure (F := K) S default
    rw [← baseChange_comp K (algebraicClosure K S) S, MonoidHom.comp_apply,
      hβ _ _ h, map_one]
  · have := h.isRealClosed
    exact hβ R

/-- Over a nonreal field, in which `-1` is a sum of squares, every Brauer class vanishes at every
ordering, since there is none. -/
theorem forall_vanishesAt_of_not_isSemireal (hK : ¬ IsSemireal K) (β : BrauerGroup.{u, u} K)
    (P : OrderingSpace K) : β.VanishesAt P :=
  ((OrderingSpace.isEmpty_iff_not_isSemireal.mpr hK).false P).elim

open scoped Quaternion in
/-- The Brauer class of Hamilton's quaternions does not vanish at the ordering of `ℝ`: `ℝ` is a
real closure of itself, over which the class is not trivial. -/
theorem not_vanishesAt_quaternion (P : OrderingSpace ℝ) :
    ¬ (TauCeti.BrauerGroup.mk (CSA.of ℝ ℍ[ℝ])).VanishesAt P := fun h ↦
  Quaternion.mk_ne_one <| by
    simpa only [baseChange_self, MonoidHom.id_apply] using
      h.baseChange_eq_one (OrderingSpace.isRealClosure_self P)

/-! ### The signature criterion -/

section Signature

open TauCeti.Algebra TauCeti.OrderingSpace

/-- **The reduced trace form detects the Brauer class at an ordering**: if `A` and `B` are
Brauer equivalent, the signatures `s_A`, `s_B` of their reduced trace forms at any ordering satisfy
`s_A · deg B = s_B · deg A`. So `s_A / deg A` only depends on the class of `A`. -/
theorem signature_reducedTraceForm_mul_deg_eq_of_mk_eq {A B : CSA.{u, v} K}
    (h : TauCeti.BrauerGroup.mk A = TauCeti.BrauerGroup.mk B) (P : OrderingSpace K) :
    P.signature (reducedTraceForm K A).toQuadraticMap * deg K B =
      P.signature (reducedTraceForm K B).toQuadraticMap * deg K A := by
  obtain ⟨n, m, hn, hm, ⟨e⟩⟩ := TauCeti.BrauerGroup.mk_eq_mk_iff.mp h
  have : NeZero n := ⟨hn⟩
  have : NeZero m := ⟨hm⟩
  have hsig := P.signature_congr (equivalent_reducedTraceForm_of_algEquiv e)
  rw [signature_reducedTraceForm_matrix, signature_reducedTraceForm_matrix] at hsig
  have hdeg : (n : ℤ) * deg K A = m * deg K B := by
    exact_mod_cast (deg_matrix K A n).symm.trans ((deg_eq_of_algEquiv e).trans (deg_matrix K B m))
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn : (n : ℤ) ≠ 0) ?_
  linear_combination (deg K B : ℤ) * hsig -
    P.signature (reducedTraceForm K B).toQuadraticMap * hdeg

/-- The reduced trace form of a split central simple algebra has signature its degree at every
ordering. -/
theorem signature_reducedTraceForm_of_mk_eq_one (P : OrderingSpace K) {A : CSA.{u, u} K}
    (h : TauCeti.BrauerGroup.mk A = 1) :
    P.signature (reducedTraceForm K A).toQuadraticMap = deg K A := by
  simpa using signature_reducedTraceForm_mul_deg_eq_of_mk_eq
    (h.trans (TauCeti.BrauerGroup.mk_base (K := K)).symm) P

/-- **The signature of the reduced trace form over a real closed field.** Over a real closed field
`R`, the reduced trace form of a nonsplit central simple algebra `A` has signature `-deg A`: the
class of `A` is that of the quaternions `ℍ[R]`, whose form `⟨2, -2, -2, -2⟩` has signature `-2`. -/
theorem signature_reducedTraceForm_of_mk_ne_one {R : Type u} [Field R] [IsRealClosed R]
    (P : OrderingSpace R) {A : CSA.{u, u} R} (h : TauCeti.BrauerGroup.mk A ≠ 1) :
    P.signature (reducedTraceForm R A).toQuadraticMap = -deg R A := by
  have hA :=
    (eq_one_or_eq_quaternionClass_neg_one_neg_one (TauCeti.BrauerGroup.mk A)).resolve_left h
  have hH := signature_reducedTraceForm_mul_deg_eq_of_mk_eq
    (hA.trans (TauCeti.BrauerGroup.quaternionClass_def _ _)) P
  rw [signature_reducedTraceForm_quaternionAlgebra] at hH
  simp only [neg_one_mul, neg_neg, OrderingSpace.sign_neg, map_one, deg_quaternionAlgebra] at hH
  push_cast at hH
  linarith

/-- Over a real closed field `R`, a central simple algebra is split exactly when its reduced trace
form has signature equal to its degree. -/
theorem mk_eq_one_iff_signature_reducedTraceForm_eq_deg {R : Type u} [Field R] [IsRealClosed R]
    (P : OrderingSpace R) (A : CSA.{u, u} R) :
    TauCeti.BrauerGroup.mk A = 1 ↔ P.signature (reducedTraceForm R A).toQuadraticMap = deg R A := by
  refine ⟨signature_reducedTraceForm_of_mk_eq_one P, fun hsig ↦ by_contra fun h ↦ ?_⟩
  have := deg_pos R A
  rw [signature_reducedTraceForm_of_mk_ne_one P h] at hsig
  omega

/-- **The signature criterion over a real closed field.** Let `S` be a real closed field with a
`K`-algebra structure, algebraic over `K` or not. The class of `A` becomes trivial over `S` exactly
when the reduced trace form of `A` has signature `deg A` at the restriction to `K` of the ordering
of `S`. -/
theorem baseChange_mk_eq_one_iff_signature_reducedTraceForm {S : Type u} [Field S] [IsRealClosed S]
    [Algebra K S] (Q : OrderingSpace S) (A : CSA.{u, u} K) :
    baseChange K S (TauCeti.BrauerGroup.mk A) = 1 ↔
      (comap (algebraMap K S) Q).signature (reducedTraceForm K A).toQuadraticMap = deg K A := by
  have : IsSemireal K := nonempty_iff_isSemireal.mp ⟨comap (algebraMap K S) Q⟩
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  rw [TauCeti.BrauerGroup.baseChange_mk, mk_eq_one_iff_signature_reducedTraceForm_eq_deg Q,
    ← signature_baseChange, baseChange_toQuadraticMap_reducedTraceForm, deg_baseChange]

/-- **The signature criterion for vanishing.** The class of `A` vanishes at an ordering `P`
exactly when the reduced trace form of `A` has signature `deg A` at `P`. -/
theorem vanishesAt_mk_iff_signature_reducedTraceForm (A : CSA.{u, u} K) :
    (TauCeti.BrauerGroup.mk A).VanishesAt P ↔
      P.signature (reducedTraceForm K A).toQuadraticMap = deg K A := by
  obtain ⟨R, _, _, hR⟩ := P.exists_isRealClosure
  have := hR.isRealClosed
  refine ⟨fun h ↦ ?_, fun h R' _ _ hR' ↦ ?_⟩
  · rw [← hR.comap_eq default]
    exact (baseChange_mk_eq_one_iff_signature_reducedTraceForm default A).mp (h R hR)
  · have := hR'.isRealClosed
    rw [baseChange_mk_eq_one_iff_signature_reducedTraceForm default A, hR'.comap_eq]
    exact h

/-- **Vanishing does not depend on the real closure.** A class vanishes at `P` as soon as it
becomes trivial over one real closure of `K` at `P`. -/
theorem vanishesAt_iff_baseChange_eq_one {R : Type u} [Field R] [Algebra K R]
    (h : P.IsRealClosure R) : β.VanishesAt P ↔ baseChange K R β = 1 := by
  induction β using TauCeti.BrauerGroup.inductionOn with
  | _ A =>
    have := h.isRealClosed
    rw [vanishesAt_mk_iff_signature_reducedTraceForm,
      baseChange_mk_eq_one_iff_signature_reducedTraceForm default A, h.comap_eq]

/-- The class of `A` does not vanish at an ordering `P` exactly when the reduced trace form of `A`
has signature `-deg A` at `P`. -/
theorem not_vanishesAt_mk_iff_signature_reducedTraceForm (A : CSA.{u, u} K) :
    ¬ (TauCeti.BrauerGroup.mk A).VanishesAt P ↔
      P.signature (reducedTraceForm K A).toQuadraticMap = -deg K A := by
  obtain ⟨R, _, _, hR⟩ := P.exists_isRealClosure
  have := hR.isRealClosed
  have : IsSemireal K := nonempty_iff_isSemireal.mp ⟨P⟩
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hpos := deg_pos K A
  -- Over the real closure `R`, the signature is `± deg A` according to whether `A` splits.
  have hsig (h : baseChange K R (TauCeti.BrauerGroup.mk A) ≠ 1) :
      P.signature (reducedTraceForm K A).toQuadraticMap = -deg K A := by
    rw [TauCeti.BrauerGroup.baseChange_mk] at h
    have := signature_reducedTraceForm_of_mk_ne_one (default : OrderingSpace R) h
    rwa [← baseChange_toQuadraticMap_reducedTraceForm, hR.signature_baseChange,
      deg_baseChange] at this
  rw [vanishesAt_iff_baseChange_eq_one hR]
  refine ⟨hsig, fun h hv ↦ ?_⟩
  rw [(vanishesAt_mk_iff_signature_reducedTraceForm A).mp
    ((vanishesAt_iff_baseChange_eq_one hR).mpr hv)] at h
  omega

/-- **Vanishing under field extension.** For a field extension `L / K`, algebraic or not, the
restriction of `β` to `L` vanishes at an ordering `Q` of `L` exactly when `β` vanishes at the
restriction of `Q` to `K`. -/
theorem vanishesAt_baseChange_iff {L : Type u} [Field L] [Algebra K L] (Q : OrderingSpace L) :
    (baseChange K L β).VanishesAt Q ↔ β.VanishesAt (comap (algebraMap K L) Q) := by
  induction β using TauCeti.BrauerGroup.inductionOn with
  | _ A =>
    have : IsSemireal K := nonempty_iff_isSemireal.mp ⟨comap (algebraMap K L) Q⟩
    let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    rw [TauCeti.BrauerGroup.baseChange_mk, vanishesAt_mk_iff_signature_reducedTraceForm,
      vanishesAt_mk_iff_signature_reducedTraceForm, ← baseChange_toQuadraticMap_reducedTraceForm,
      signature_baseChange, deg_baseChange]

/-- **The vanishing locus is clopen.** The set of orderings at which a Brauer class vanishes is
open and closed in the space of orderings. -/
theorem isClopen_setOf_vanishesAt (β : BrauerGroup.{u, u} K) :
    IsClopen {P : OrderingSpace K | β.VanishesAt P} := by
  induction β using TauCeti.BrauerGroup.inductionOn with
  | _ A =>
    simp_rw [vanishesAt_mk_iff_signature_reducedTraceForm]
    exact (isLocallyConstant_signature _).isClopen_fiber _

/-- A product of two classes vanishes at `P` exactly when both or neither of them vanish at `P`:
the Brauer group of a real closure has order two. -/
theorem vanishesAt_mul_iff : (β * γ).VanishesAt P ↔ (β.VanishesAt P ↔ γ.VanishesAt P) := by
  obtain ⟨R, _, _, hR⟩ := P.exists_isRealClosure
  have := hR.isRealClosed
  simp only [vanishesAt_iff_baseChange_eq_one hR, map_mul]
  have hq := TauCeti.BrauerGroup.quaternionClass_neg_one_neg_one_ne_one (K := R)
  have hq2 : TauCeti.BrauerGroup.quaternionClass (-1 : Rˣ) (-1) *
      TauCeti.BrauerGroup.quaternionClass (-1) (-1) = 1 := by
    rw [← sq, TauCeti.BrauerGroup.quaternionClass_sq]
  rcases eq_one_or_eq_quaternionClass_neg_one_neg_one (baseChange K R β) with h | h <;>
    rcases eq_one_or_eq_quaternionClass_neg_one_neg_one (baseChange K R γ) with h' | h' <;>
    simp [h, h', hq, hq2]

open TauCeti.BrauerGroup in
/-- **The quaternion symbol at an ordering.** The class of the quaternion algebra `(a, b)`
vanishes at an ordering `P` exactly when `a` or `b` is positive at `P`. -/
theorem vanishesAt_quaternionClass_iff [Invertible (2 : K)] (a b : Kˣ) :
    (quaternionClass a b).VanishesAt P ↔ (a : K) ∈ P.cone ∨ (b : K) ∈ P.cone := by
  rw [quaternionClass_def, vanishesAt_mk_iff_signature_reducedTraceForm,
    signature_reducedTraceForm_quaternionAlgebra, deg_quaternionAlgebra, map_mul,
    ← P.sign_eq_one_iff, ← P.sign_eq_one_iff]
  rcases Int.units_eq_one_or (P.sign a) with ha | ha <;>
    rcases Int.units_eq_one_or (P.sign b) with hb | hb <;> simp [ha, hb]

end Signature

/-! ### The locus where a class survives -/

/-- The **nonvanishing locus** of a Brauer class `β`: the set of orderings at which `β` does not
vanish, that is, survives in the Brauer group of the real closure. -/
def nonvanishingLocus (β : BrauerGroup.{u, u} K) : Set (OrderingSpace K) :=
  {P | ¬ β.VanishesAt P}

@[simp]
theorem mem_nonvanishingLocus : P ∈ β.nonvanishingLocus ↔ ¬ β.VanishesAt P :=
  Iff.rfl

/-- The nonvanishing locus of a Brauer class is open and closed in the space of orderings. -/
theorem isClopen_nonvanishingLocus (β : BrauerGroup.{u, u} K) : IsClopen β.nonvanishingLocus :=
  (isClopen_setOf_vanishesAt β).compl

/-- **The nonvanishing locus under field extension.** For a field extension `L / K`, algebraic or
not, the nonvanishing locus of the restriction of `β` to `L` is the preimage of that of `β` under
restriction of orderings. -/
theorem preimage_comap_nonvanishingLocus {L : Type u} [Field L] [Algebra K L]
    (β : BrauerGroup.{u, u} K) :
    OrderingSpace.comap (algebraMap K L) ⁻¹' β.nonvanishingLocus =
      (baseChange K L β).nonvanishingLocus := by
  ext Q
  simp [vanishesAt_baseChange_iff]

/-- The nonvanishing locus of a product is the symmetric difference of the nonvanishing loci. -/
theorem nonvanishingLocus_mul (β γ : BrauerGroup.{u, u} K) :
    (β * γ).nonvanishingLocus = symmDiff β.nonvanishingLocus γ.nonvanishingLocus := by
  ext P
  simp only [mem_nonvanishingLocus, vanishesAt_mul_iff, Set.mem_symmDiff]
  tauto

@[simp]
theorem nonvanishingLocus_one : (1 : BrauerGroup.{u, u} K).nonvanishingLocus = ∅ := by
  ext P
  simp

/-- Over a nonreal field the nonvanishing locus of every class is empty. -/
theorem nonvanishingLocus_eq_empty_of_not_isSemireal (hK : ¬ IsSemireal K)
    (β : BrauerGroup.{u, u} K) : β.nonvanishingLocus = ∅ :=
  Set.eq_empty_of_forall_notMem fun P h ↦ h (forall_vanishesAt_of_not_isSemireal hK β P)

end BrauerGroup
