/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Ordering
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Signature

/-!
# Pfister's local–global principle

Let `F` be a field in which `2` is invertible. Every ordering `P` of `F` gives a ring
homomorphism `P.wittSignature : WittRing F →+* ℤ`, the signature at `P`. Pfister's local–global
principle says that these signatures detect the Witt ring up to `2`-primary torsion: an element of
`W(F)` has signature zero at every ordering exactly when it is killed by a power of `2`, and
exactly when it has finite additive order. In particular, when `F` is nonreal every element of
`W(F)` is killed by a power of `2`.

For a nondegenerate quadratic form `q` the principle reads: `q` has signature zero at every
ordering, equivalently zero total signature in the sense of `QuadraticForm.HasZeroTotalSignature`,
exactly when some orthogonal sum of `2 ^ m` copies of `q` is hyperbolic. So the forms counted by
the Elman–Lam `u`-invariant `TauCeti.elmanLamInvariant` are the anisotropic forms of torsion Witt
class.

## Implementation notes

The proof avoids the Zorn argument over algebraic extensions. Its key input is
`TauCeti.OrderingSpace.ofWittRingHom`: a ring homomorphism `ψ` from `W(F)` to a local ring `D` in
which `2` is a unit determines an ordering `P` of `F`, whose positive elements are the `a` with
`ψ ⟨a⟩ = 1`, and `ψ` is the signature at `P` followed by `ℤ → D`. Indeed `⟨a⟩ ⊗ ⟨a⟩ = 1` forces
`ψ ⟨a⟩ = ±1` in the local ring `D`, the hyperbolic plane gives `ψ ⟨-a⟩ = -ψ ⟨a⟩`, and the
relation `⟨a⟩ + ⟨b⟩ = ⟨a + b⟩ + ⟨a b (a + b)⟩` shows that the positive elements are closed under
addition.

Now let `x` have signature zero at every ordering. Its annihilator meets the powers of `2`:
otherwise it lies in a prime ideal `𝔭` of `W(F)` avoiding them, and the image of `x` in the
localization `W(F)_𝔭`, a local ring in which `2` is a unit, is a signature of `x`, hence zero,
which contradicts the choice of `𝔭`.

## Main definitions

* `TauCeti.OrderingSpace.wittSignature P`: the signature at the ordering `P`, as a ring
  homomorphism `WittRing F →+* ℤ`.
* `TauCeti.OrderingSpace.ofWittRingHom ψ h2`: the ordering attached to a ring homomorphism from
  the Witt ring to a local ring in which `2` is a unit.

## Main results

* `TauCeti.OrderingSpace.wittSignature_wittClass_formClass`: on the Witt class of a nondegenerate
  form, the signature at `P` is the signature of the form at `P`.
* `TauCeti.OrderingSpace.intCast_wittSignature_ofWittRingHom`: a ring homomorphism from the Witt
  ring to a local ring in which `2` is a unit is the signature at an ordering.
* `TauCeti.WittRing.exists_two_pow_nsmul_eq_zero_iff_forall_wittSignature_eq_zero`: **Pfister's
  local–global principle**.
* `TauCeti.WittRing.isOfFinAddOrder_iff_forall_wittSignature_eq_zero`: the torsion of the Witt ring
  is the kernel of the total signature.
* `TauCeti.WittRing.exists_two_pow_nsmul_eq_zero_of_not_isSemireal`: the Witt ring of a nonreal
  field is `2`-primary torsion.
* `QuadraticForm.exists_two_pow_nsmul_wittClass_formClass_eq_zero_iff` and
  `QuadraticForm.hasZeroTotalSignature_iff_isOfFinAddOrder_wittClass_formClass`: the principle
  for nondegenerate forms.

## References

* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, AMS Graduate Studies in Mathematics 67
  (2005), Chapter VIII, for Pfister's local–global principle and the prime ideals of the Witt
  ring.
* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  AMS Colloquium Publications 56 (2008), Theorem 31.22, p. 128.
* J. Leicht, F. Lorenz, *Die Primideale des Wittschen Ringes*, Invent. Math. 10 (1970), 82–88,
  for the orderings attached to ring homomorphisms out of the Witt ring.
-/

public section

open QuadraticMap

universe u v

namespace TauCeti

/-! ### The signature at an ordering on the Witt ring -/

namespace OrderingSpace

variable {F : Type u} [Field F] [Invertible (2 : F)]

/-- The **signature at an ordering** `P` of `F`, as a ring homomorphism from the Witt ring of `F`
to `ℤ`: the signature of Witt classes for the cone order of `P`. It sends `⟨a⟩` to the sign of
`a` at `P`. -/
noncomputable def wittSignature (P : OrderingSpace F) : WittRing F →+* ℤ :=
  letI := P.linearOrder
  haveI := P.isStrictOrderedRing_linearOrder
  WittRing.signature

/-- The signature at `P` of the Witt class of a regular-form class is its signature for the cone
order of `P`. -/
theorem wittSignature_wittClass (P : OrderingSpace F) (x : RegularFormClass F) :
    P.wittSignature (wittClass x) =
      letI := P.linearOrder
      RegularFormClass.signature x := by
  let := P.linearOrder
  have := P.isStrictOrderedRing_linearOrder
  rw [wittSignature, WittRing.signature_wittClass]

/-- The signature at `P` of the line `⟨a⟩` is the sign of `a` at `P`. -/
@[simp]
theorem wittSignature_wittClass_mk_rankOne (P : OrderingSpace F) (a : Fˣ) :
    P.wittSignature (wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => a⟩)) =
      P.sign a := by
  let := P.linearOrder
  have := P.isStrictOrderedRing_linearOrder
  rw [wittSignature_wittClass, RegularFormClass.signature_mk_rankOne]
  by_cases ha : (a : F) ∈ P.cone
  · have hpos : 0 < (a : F) :=
      lt_of_le_of_ne (P.linearOrder_nonneg_iff.mpr ha) (Ne.symm a.ne_zero)
    simp [hpos, P.sign_of_mem ha]
  · have hpos : ¬ 0 < (a : F) := fun h ↦ ha (P.linearOrder_nonneg_iff.mp h.le)
    simp [hpos, (P.sign_eq_neg_one_iff).mpr ha]

/-- On the Witt class of a nondegenerate form `q`, the signature at `P` is the signature of `q`
at `P`. -/
@[simp]
theorem wittSignature_wittClass_formClass (P : OrderingSpace F) {V : Type v} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {q : QuadraticForm F V} (hq : q.Nondegenerate) :
    P.wittSignature (wittClass (formClass q hq)) = P.signature q := by
  rw [wittSignature_wittClass, P.signature_eq_signature_formClass hq]

/-- An element of the Witt ring of finite additive order has signature zero at every ordering,
because `ℤ` is torsion-free. -/
theorem wittSignature_eq_zero_of_isOfFinAddOrder (P : OrderingSpace F) {x : WittRing F}
    (hx : IsOfFinAddOrder x) : P.wittSignature x = 0 := by
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  have h := congrArg P.wittSignature hnx
  rw [map_nsmul, map_zero, smul_eq_zero] at h
  exact h.resolve_left hn.ne'

/-! ### The ordering attached to a ring homomorphism to a local ring -/

section OfWittRingHom

variable {D : Type*} [CommRing D] (ψ : WittRing F →+* D)

/-- In a local ring in which `2` is a unit, the image of a line is `1` or `-1`, because its
square is the image of `⟨a⟩ ⊗ ⟨a⟩ = 1`. -/
private theorem eq_one_or_eq_neg_one [IsLocalRing D] (h2 : IsUnit (2 : D)) (a : Fˣ) :
    ψ (wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => a⟩)) = 1 ∨
      ψ (wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => a⟩)) = -1 := by
  set y := ψ (wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => a⟩))
  have hy : y * y = 1 := by
    rw [← map_mul, ← map_mul, RegularFormClass.mk_rankOne_mul_self, map_one, map_one]
  have hu : IsUnit ((y + 1) + (1 - y)) := by
    convert h2 using 1
    ring
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with h | h
  · left
    have h0 : (y + 1) * (y - 1) = (y + 1) * 0 := by linear_combination hy
    linear_combination h.mul_left_cancel h0
  · right
    have h0 : (1 - y) * (y + 1) = (1 - y) * 0 := by linear_combination -hy
    linear_combination h.mul_left_cancel h0

/-- The image of the line `⟨-a⟩` is minus that of `⟨a⟩`, since `⟨a⟩ + ⟨-a⟩` is hyperbolic. -/
private theorem map_wittClass_neg (a : Fˣ) :
    ψ (wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => -a⟩)) =
      -ψ (wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => a⟩)) := by
  rw [← neg_one_mul a, ← RegularFormClass.mk_rankOne_mul_mk_rankOne,
    wittClass_mk_rankOne_neg_one_mul, map_neg]

/-- The image of a product of lines is the product of their images. -/
private theorem map_wittClass_mul (a b : Fˣ) :
    ψ (wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => a * b⟩)) =
      ψ (wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => a⟩)) *
        ψ (wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => b⟩)) := by
  rw [← map_mul, ← map_mul, RegularFormClass.mk_rankOne_mul_mk_rankOne]

/-- If the lines `⟨a⟩` and `⟨b⟩` map to `1`, so does `⟨a + b⟩`: apply `ψ` to
`⟨a⟩ + ⟨b⟩ = ⟨c⟩ + ⟨a b c⟩` and cancel `2`. -/
private theorem map_wittClass_eq_one_of_add (h2 : IsUnit (2 : D)) {a b c : Fˣ}
    (h : (a : F) + b = c)
    (ha : ψ (wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => a⟩)) = 1)
    (hb : ψ (wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => b⟩)) = 1) :
    ψ (wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => c⟩)) = 1 := by
  have hrel := congrArg (fun z ↦ ψ (wittClass z))
    (RegularFormClass.mk_rankOne_add_mk_rankOne 1 1 (by simpa using h))
  simp only [map_add, map_wittClass_mul, ha, hb, one_mul] at hrel
  exact (h2.mul_left_cancel (b := 1) (by linear_combination hrel)).symm

/-- The cone of the ordering attached to `ψ`: `0` together with the units `a` whose line `⟨a⟩`
maps to `1`. -/
private def coneOfWittRingHom (h2 : IsUnit (2 : D)) : Subsemiring F where
  carrier := {a | ∀ u : Fˣ, (u : F) = a →
    ψ (wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => u⟩)) = 1}
  zero_mem' u hu := absurd hu u.ne_zero
  one_mem' u hu := by
    obtain rfl : u = 1 := Units.ext hu
    rw [RegularFormClass.mk_rankOne_one, map_one, map_one]
  add_mem' {a b} ha hb u hu := by
    by_cases ha0 : a = 0
    · subst ha0
      exact hb u (by simpa using hu)
    by_cases hb0 : b = 0
    · subst hb0
      exact ha u (by simpa using hu)
    exact map_wittClass_eq_one_of_add ψ h2 (a := Units.mk0 a ha0) (b := Units.mk0 b hb0)
      hu.symm (ha _ rfl) (hb _ rfl)
  mul_mem' {a b} ha hb u hu := by
    have ha0 : a ≠ 0 := by rintro rfl; exact u.ne_zero (by simp at hu)
    have hb0 : b ≠ 0 := by rintro rfl; exact u.ne_zero (by simp at hu)
    obtain rfl : u = Units.mk0 a ha0 * Units.mk0 b hb0 := Units.ext (by simpa using hu)
    rw [map_wittClass_mul, ha _ rfl, hb _ rfl, one_mul]

private theorem mem_coneOfWittRingHom (h2 : IsUnit (2 : D)) {a : Fˣ} :
    (a : F) ∈ coneOfWittRingHom ψ h2 ↔
      ψ (wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => a⟩)) = 1 := by
  refine ⟨fun h ↦ h a rfl, fun h u hu ↦ ?_⟩
  obtain rfl : u = a := Units.ext hu
  exact h

/-- In a nontrivial ring in which `2` is a unit, `1 ≠ -1`. -/
private theorem one_ne_neg_one [Nontrivial D] (h2 : IsUnit (2 : D)) : (1 : D) ≠ -1 := by
  intro h
  have h0 : (2 : D) = 0 := by linear_combination h
  exact h2.ne_zero h0

private theorem isOrdering_coneOfWittRingHom [IsLocalRing D] (h2 : IsUnit (2 : D)) :
    (coneOfWittRingHom ψ h2).IsOrdering := by
  have hs : (coneOfWittRingHom ψ h2).IsSpanning := by
    refine Subsemiring.isSpanning_def.mpr fun a ↦ ?_
    by_cases ha : a = 0
    · exact .inl (ha ▸ zero_mem _)
    rcases eq_one_or_eq_neg_one ψ h2 (Units.mk0 a ha) with h | h
    · exact .inl ((mem_coneOfWittRingHom ψ h2).mpr h)
    · refine .inr ?_
      have hneg : -a = ((-Units.mk0 a ha : Fˣ) : F) := by simp
      rw [hneg, mem_coneOfWittRingHom, map_wittClass_neg, h, neg_neg]
  have hne : coneOfWittRingHom ψ h2 ≠ ⊤ := by
    intro htop
    have hmem : ((-1 : Fˣ) : F) ∈ coneOfWittRingHom ψ h2 := htop ▸ Subsemiring.mem_top _
    rw [mem_coneOfWittRingHom, map_wittClass_neg, RegularFormClass.mk_rankOne_one, map_one,
      map_one] at hmem
    exact one_ne_neg_one h2 hmem.symm
  exact (Subsemiring.IsPreordering.of_isSpanning hs hne).isOrdering_of_isSpanning hs

/-- The **ordering attached to a ring homomorphism** `ψ` from the Witt ring of `F` to a local
ring `D` in which `2` is a unit: a nonzero `a` is positive exactly when `ψ ⟨a⟩ = 1`. By
`TauCeti.OrderingSpace.intCast_wittSignature_ofWittRingHom`, `ψ` is the signature at this
ordering followed by `ℤ → D`. -/
noncomputable def ofWittRingHom [IsLocalRing D] (h2 : IsUnit (2 : D)) : OrderingSpace F where
  cone := coneOfWittRingHom ψ h2
  isOrdering := isOrdering_coneOfWittRingHom ψ h2

/-- A unit `a` is positive at the ordering attached to `ψ` exactly when `ψ ⟨a⟩ = 1`. -/
theorem mem_ofWittRingHom_cone [IsLocalRing D] (h2 : IsUnit (2 : D)) {a : Fˣ} :
    (a : F) ∈ (ofWittRingHom ψ h2).cone ↔
      ψ (wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => a⟩)) = 1 :=
  mem_coneOfWittRingHom ψ h2

/-- The sign of `a` at the ordering attached to `ψ` is `ψ ⟨a⟩`. -/
theorem intCast_sign_ofWittRingHom [IsLocalRing D] (h2 : IsUnit (2 : D)) (a : Fˣ) :
    (((ofWittRingHom ψ h2).sign a : ℤ) : D) =
      ψ (wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => a⟩)) := by
  rcases eq_one_or_eq_neg_one ψ h2 a with h | h
  · rw [sign_of_mem _ ((mem_ofWittRingHom_cone ψ h2).mpr h), h]
    simp
  · have hn : (a : F) ∉ (ofWittRingHom ψ h2).cone := by
      rw [mem_ofWittRingHom_cone, h]
      exact (one_ne_neg_one h2).symm
    rw [(sign_eq_neg_one_iff _).mpr hn, h]
    simp

/-- **A ring homomorphism from the Witt ring to a local ring in which `2` is a unit is a
signature**: it is the signature at the ordering `TauCeti.OrderingSpace.ofWittRingHom ψ h2`
followed by `ℤ → D`. -/
@[simp]
theorem intCast_wittSignature_ofWittRingHom [IsLocalRing D] (h2 : IsUnit (2 : D))
    (x : WittRing F) :
    ((ofWittRingHom ψ h2).wittSignature x : D) = ψ x := by
  obtain ⟨c, rfl⟩ := wittClass_surjective x
  induction c using RegularFormClass.induction_on_rankOne with
  | zero => simp
  | add_rankOne y a ih =>
    rw [map_add, map_add, map_add, Int.cast_add, ih, wittSignature_wittClass_mk_rankOne,
      intCast_sign_ofWittRingHom]

end OfWittRingHom

end OrderingSpace

/-! ### Pfister's local–global principle -/

namespace WittRing

variable {F : Type u} [Field F] [Invertible (2 : F)]

/-- **Pfister's local–global principle**: an element of the Witt ring of `F` is killed by a
power of `2` exactly when its signature vanishes at every ordering of `F`. -/
theorem exists_two_pow_nsmul_eq_zero_iff_forall_wittSignature_eq_zero {x : WittRing F} :
    (∃ m : ℕ, 2 ^ m • x = 0) ↔ ∀ P : OrderingSpace F, P.wittSignature x = 0 := by
  refine ⟨fun ⟨m, hm⟩ P ↦ P.wittSignature_eq_zero_of_isOfFinAddOrder
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2 ^ m, by positivity, hm⟩), fun hx ↦ ?_⟩
  by_contra! hpow
  -- The annihilator of `x` avoids the powers of `2`, so it lies in a prime `𝔭` avoiding them.
  have hdisj : Disjoint ((Submodule.span (WittRing F) {x}).annihilator : Set (WittRing F))
      (Submonoid.powers (2 : WittRing F)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hr ⟨m, rfl⟩
    refine hpow m ?_
    rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← smul_eq_mul]
    exact (Submodule.mem_annihilator_span_singleton _ _).mp hr
  obtain ⟨𝔭, h𝔭, hle, hdisj𝔭⟩ := Ideal.exists_le_prime_disjoint _ _ hdisj
  -- In the localization at `𝔭`, a local ring in which `2` is a unit, `x` maps to a signature.
  let D := Localization.AtPrime 𝔭
  have h2𝔭 : (2 : WittRing F) ∈ 𝔭.primeCompl :=
    fun h ↦ Set.disjoint_left.mp hdisj𝔭 h (Submonoid.mem_powers 2)
  have h2 : IsUnit (2 : D) := by
    simpa only [map_ofNat] using IsLocalization.map_units D (⟨2, h2𝔭⟩ : 𝔭.primeCompl)
  have hψ := OrderingSpace.intCast_wittSignature_ofWittRingHom (algebraMap (WittRing F) D) h2 x
  rw [hx, Int.cast_zero, eq_comm, IsLocalization.map_eq_zero_iff 𝔭.primeCompl D] at hψ
  -- So some `s ∉ 𝔭` kills `x`, although the annihilator of `x` lies in `𝔭`.
  obtain ⟨⟨s, hs⟩, hsx⟩ := hψ
  exact hs (hle ((Submodule.mem_annihilator_span_singleton _ _).mpr hsx))

/-- **The torsion of the Witt ring is the kernel of the total signature**: an element of `W(F)`
has finite additive order exactly when its signature vanishes at every ordering of `F`. -/
theorem isOfFinAddOrder_iff_forall_wittSignature_eq_zero {x : WittRing F} :
    IsOfFinAddOrder x ↔ ∀ P : OrderingSpace F, P.wittSignature x = 0 := by
  refine ⟨fun hx P ↦ P.wittSignature_eq_zero_of_isOfFinAddOrder hx, fun hx ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_two_pow_nsmul_eq_zero_iff_forall_wittSignature_eq_zero.mpr hx
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2 ^ m, by positivity, hm⟩

/-- **The Witt ring of a nonreal field is `2`-primary torsion**: when `-1` is a sum of squares in
`F`, every element of `W(F)` is killed by a power of `2`. -/
theorem exists_two_pow_nsmul_eq_zero_of_not_isSemireal (hF : ¬ IsSemireal F) (x : WittRing F) :
    ∃ m : ℕ, 2 ^ m • x = 0 := by
  have : IsEmpty (OrderingSpace F) := by
    rw [← not_nonempty_iff, OrderingSpace.nonempty_iff_isSemireal]
    exact hF
  exact exists_two_pow_nsmul_eq_zero_iff_forall_wittSignature_eq_zero.mpr isEmptyElim

end WittRing

end TauCeti

/-! ### The principle for nondegenerate forms -/

namespace QuadraticForm

open TauCeti

variable {K : Type u} [Field K] [Invertible (2 : K)]
variable {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {q : QuadraticForm K V}

/-- **Pfister's local–global principle for forms**: a nondegenerate form has signature zero at
every ordering exactly when the orthogonal sum of `2 ^ m` copies of it is hyperbolic for some
`m`, that is, when `2 ^ m` times its Witt class vanishes. -/
theorem exists_two_pow_nsmul_wittClass_formClass_eq_zero_iff (hq : q.Nondegenerate) :
    (∃ m : ℕ, 2 ^ m • wittClass (formClass q hq) = 0) ↔
      ∀ P : OrderingSpace K, P.signature q = 0 := by
  simp only [WittRing.exists_two_pow_nsmul_eq_zero_iff_forall_wittSignature_eq_zero,
    OrderingSpace.wittSignature_wittClass_formClass]

/-- A nondegenerate form has zero total signature exactly when its Witt class is torsion. So the
anisotropic forms counted by the Elman–Lam `u`-invariant `TauCeti.elmanLamInvariant` are the
anisotropic forms of torsion Witt class. -/
theorem hasZeroTotalSignature_iff_isOfFinAddOrder_wittClass_formClass (hq : q.Nondegenerate) :
    q.HasZeroTotalSignature ↔ IsOfFinAddOrder (wittClass (formClass q hq)) := by
  rw [hasZeroTotalSignature_iff_forall_signature_eq_zero hq,
    WittRing.isOfFinAddOrder_iff_forall_wittSignature_eq_zero]
  simp only [OrderingSpace.wittSignature_wittClass_formClass]

end QuadraticForm
