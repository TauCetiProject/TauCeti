/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Saturation
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Eval
import TauCeti.Algebra.Group.Submonoid.NSMulSaturation

/-!
# The monoid ring of a fan

Let `C` be a family of submonoids of a commutative monoid `N`, for instance the lattice points
`σ ∩ N` of the cones `σ` of a fan. The *monoid ring of the fan*, `TauCeti.Toric.FanRing R C`, has a
basis of symbols `z^p`, one for each `p` in the support `⋃ σ ∈ C, σ`, with the product
`z^p z^q = z^(p + q)` if `p` and `q` lie in a common member of `C`, and `z^p z^q = 0` otherwise. Its
spectrum is the union of the affine toric schemes `Spec R[σ ∩ N]`, glued along toric strata; it is
the local model of the central fibre of a toric degeneration.

The ring is defined here by generators `z^p`, `p ∈ N`, and relations. That it has the expected basis
is a theorem, which needs the members of `C` to meet in faces (`TauCeti.Toric.MeetInFaces`). It is
deduced from the restrictions `FanRing R C → R[σ]` to the members of `C`.

## Main declarations

* `TauCeti.Toric.MeetInFaces`: any two members of a family of submonoids meet in a face of each.
* `TauCeti.Toric.FanRing`: the monoid ring of a family of submonoids, with its monomials
  `TauCeti.Toric.FanRing.monomial` and its universal property `TauCeti.Toric.FanRing.lift`.
* `TauCeti.Toric.FanRing.ofMember` and `TauCeti.Toric.FanRing.toMember`: the algebra homomorphisms
  `R[σ] → FanRing R C → R[σ]` for a member `σ`, whose composite is the identity. The second one
  kills the monomials off `σ`; it only needs `σ` itself to meet every member `τ` in a face of `τ`.
* `TauCeti.Toric.FanRing.basis`: the monomials `z^p`, `p` in the support, form a basis.
* `TauCeti.Toric.FanRing.eq_zero_of_forall_toMember_eq_zero`: the restrictions to members that cover
  the support are jointly injective.
* `TauCeti.Toric.FanRing.equivOfGreatest`: if `C` has a greatest member `σ`, then `FanRing R C` is
  the monoid algebra `R[σ]`.

## References

* M. Gross, B. Siebert, *From real affine geometry to complex geometry*, Ann. of Math. **174**
  (2011), the paragraph before Construction 1.17.
* K. Chan, N. C. Leung, Z. N. Ma, *Smoothing, scattering and a conjecture of Fukaya*, Forum Math.
  Pi **13** (2025), arXiv:2205.09926v4, §2.3.
-/

public noncomputable section

open MvPolynomial

namespace TauCeti.Toric

variable {R N : Type*} [CommRing R] [AddCommMonoid N] {C : Set (AddSubmonoid N)}
  {σ τ : AddSubmonoid N} {p q : N}

/-! ### Families of submonoids meeting in faces -/

/-- Any two members of the family `C` of submonoids *meet in a face* of each: if a sum of two
elements of one member lies in another member, then so do the two summands. That is, the
intersection of `σ` with `τ` is a saturated submonoid of `τ`. -/
def MeetInFaces (C : Set (AddSubmonoid N)) : Prop :=
  ∀ σ ∈ C, ∀ τ ∈ C, (σ.comap τ.subtype).AddSaturated

theorem meetInFaces_def : MeetInFaces C ↔
    ∀ σ ∈ C, ∀ τ ∈ C, (σ.comap τ.subtype).AddSaturated :=
  Iff.rfl

/-- To check that a family meets in faces, it suffices to consider the first summand. -/
theorem meetInFaces_iff : MeetInFaces C ↔
    ∀ σ ∈ C, ∀ τ ∈ C, ∀ p ∈ τ, ∀ q ∈ τ, p + q ∈ σ → p ∈ σ :=
  ⟨fun hC σ hσ τ hτ p hp q hq h ↦ (hC σ hσ τ hτ (x := ⟨p, hp⟩) (y := ⟨q, hq⟩) h).1,
    fun hC σ hσ τ hτ ↦ .of_left fun p q h ↦ hC σ hσ τ hτ p p.property q q.property h⟩

/-- The intersection of an upper bound of a family with any member `τ` is saturated in `τ`, since it
is all of `τ`. -/
theorem addSaturated_comap_subtype_of_mem_upperBounds (hσ : σ ∈ upperBounds C) :
    ∀ τ ∈ C, (σ.comap τ.subtype).AddSaturated :=
  fun _ hτ p q _ ↦ ⟨hσ hτ p.property, hσ hτ q.property⟩

namespace MeetInFaces

/-- The intersections of a member of a family meeting in faces with the members of the family are
saturated in the latter. -/
theorem addSaturated_comap_subtype (hC : MeetInFaces C) (hσ : σ ∈ C) :
    ∀ τ ∈ C, (σ.comap τ.subtype).AddSaturated :=
  hC σ hσ

/-- If the summands lie in one member of the family, then their sum lies in another member if and
only if all of them do. -/
theorem add_mem_iff (hC : MeetInFaces C) (hσ : σ ∈ C) (hτ : τ ∈ C) (hp : p ∈ τ) (hq : q ∈ τ) :
    p + q ∈ σ ↔ p ∈ σ ∧ q ∈ σ :=
  (hC σ hσ τ hτ).add_mem_iff (x := ⟨p, hp⟩) (y := ⟨q, hq⟩)

theorem mem_left (hC : MeetInFaces C) (hσ : σ ∈ C) (hτ : τ ∈ C) (hp : p ∈ τ) (hq : q ∈ τ)
    (h : p + q ∈ σ) : p ∈ σ :=
  ((hC.add_mem_iff hσ hτ hp hq).1 h).1

theorem mem_right (hC : MeetInFaces C) (hσ : σ ∈ C) (hτ : τ ∈ C) (hp : p ∈ τ) (hq : q ∈ τ)
    (h : p + q ∈ σ) : q ∈ σ :=
  ((hC.add_mem_iff hσ hτ hp hq).1 h).2

/-- If the summands of a finite sum lie in one member of the family, then the sum lies in another
member if and only if all summands do. -/
theorem sum_mem_iff {ι : Type*} {s : Finset ι} {f : ι → N} (hC : MeetInFaces C) (hσ : σ ∈ C)
    (hτ : τ ∈ C) (hf : ∀ j ∈ s, f j ∈ τ) : ∑ j ∈ s, f j ∈ σ ↔ ∀ j ∈ s, f j ∈ σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha, hC.add_mem_iff hσ hτ hf.1 (sum_mem hf.2), ih hf.2,
      Finset.forall_mem_insert]

/-- If an element lies in one member of the family, then a positive multiple of it lies in another
member if and only if the element does. -/
theorem nsmul_mem_iff (hC : MeetInFaces C) (hσ : σ ∈ C) (hτ : τ ∈ C) (hp : p ∈ τ) {n : ℕ}
    (hn : n ≠ 0) : n • p ∈ σ ↔ p ∈ σ :=
  ⟨fun h ↦ ((hC σ hσ τ hτ).nsmulSaturated (g := ⟨p, hp⟩) h).resolve_left hn,
    fun h ↦ nsmul_mem h n⟩

/-- The preimages of a family meeting in faces meet in faces. -/
theorem image_comap {N' : Type*} [AddCommMonoid N'] (hC : MeetInFaces C) (f : N' →+ N) :
    MeetInFaces (AddSubmonoid.comap f '' C) := by
  rw [meetInFaces_iff]
  rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩ p hp q hq h
  exact hC.mem_left hσ hτ hp hq (map_add f p q ▸ h)

end MeetInFaces

/-! ### The ring and its monomials -/

variable (R C) in
/-- The relations of the monoid ring of a fan: `z^0 = 1`, `z^p = 0` for `p` off the support,
`z^p z^q = z^(p + q)` if `p` and `q` lie in a common member of `C`, and `z^p z^q = 0` if not. -/
private def fanRingIdeal : Ideal (MvPolynomial N R) :=
  Ideal.span ({X 0 - 1} ∪ {r | ∃ p, (∀ σ ∈ C, p ∉ σ) ∧ r = X p} ∪
    {r | ∃ p q, (∃ σ ∈ C, p ∈ σ ∧ q ∈ σ) ∧ r = X p * X q - X (p + q)} ∪
    {r | ∃ p q, (∀ σ ∈ C, ¬(p ∈ σ ∧ q ∈ σ)) ∧ r = X p * X q})

variable (R C) in
/-- The **monoid ring of a fan**, for a family `C` of submonoids of `N` such as the lattice points
of the cones of a fan: the quotient of the polynomial ring on the symbols `z^p`, `p ∈ N`, by the
relations `z^0 = 1`, `z^p = 0` if `p` lies in no member of `C`, `z^p z^q = z^(p + q)` if `p` and
`q` lie in a common member, and `z^p z^q = 0` if they do not. For the empty family it is the zero
ring. -/
def FanRing : Type _ :=
  MvPolynomial N R ⧸ fanRingIdeal R C

namespace FanRing

@[no_expose] instance : CommRing (FanRing R C) :=
  inferInstanceAs (CommRing (MvPolynomial N R ⧸ fanRingIdeal R C))

@[no_expose] instance : Algebra R (FanRing R C) :=
  inferInstanceAs (Algebra R (MvPolynomial N R ⧸ fanRingIdeal R C))

variable (R C) in
/-- The quotient homomorphism from the polynomial ring on the symbols `z^p`. -/
private def mk : MvPolynomial N R →ₐ[R] FanRing R C :=
  Ideal.Quotient.mkₐ R (fanRingIdeal R C)

private theorem mk_surjective : Function.Surjective (mk R C) :=
  Ideal.Quotient.mkₐ_surjective R _

private theorem mk_eq_zero {x : MvPolynomial N R} (hx : x ∈ fanRingIdeal R C) : mk R C x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 hx

variable (R C) in
/-- The monomial `z^p` of the monoid ring of a fan. It is `0` if `p` lies off the support. -/
def monomial (p : N) : FanRing R C :=
  mk R C (X p)

@[simp]
theorem monomial_zero : monomial R C 0 = 1 := by
  rw [monomial, ← map_one (mk R C), ← sub_eq_zero, ← map_sub]
  exact mk_eq_zero (Ideal.subset_span (.inl (.inl (.inl rfl))))

/-- The monomials off the support vanish. -/
theorem monomial_eq_zero (hp : ∀ σ ∈ C, p ∉ σ) : monomial R C p = 0 :=
  mk_eq_zero (Ideal.subset_span (.inl (.inl (.inr ⟨p, hp, rfl⟩))))

/-- Monomials of a common member of the family multiply by adding exponents. -/
theorem monomial_mul_monomial (hσ : σ ∈ C) (hp : p ∈ σ) (hq : q ∈ σ) :
    monomial R C p * monomial R C q = monomial R C (p + q) := by
  rw [monomial, monomial, monomial, ← map_mul, ← sub_eq_zero, ← map_sub]
  exact mk_eq_zero (Ideal.subset_span (.inl (.inr ⟨p, q, ⟨σ, hσ, hp, hq⟩, rfl⟩)))

/-- The product of two monomials whose exponents lie in no common member vanishes. -/
theorem monomial_mul_monomial_eq_zero (h : ∀ σ ∈ C, p ∈ σ → q ∉ σ) :
    monomial R C p * monomial R C q = 0 := by
  rw [monomial, monomial, ← map_mul]
  exact mk_eq_zero (Ideal.subset_span (.inr ⟨p, q, fun σ hσ hpq ↦ h σ hσ hpq.1 hpq.2, rfl⟩))

/-- The monoid ring of the empty fan is zero. -/
instance : Subsingleton (FanRing R (∅ : Set (AddSubmonoid N))) :=
  subsingleton_of_zero_eq_one (by rw [← monomial_zero, monomial_eq_zero (by simp)])

variable (R) in
/-- The monoid homomorphism `p ↦ z^p` on a member of the family. -/
private def monomialHom (hσ : σ ∈ C) : Multiplicative σ →* FanRing R C where
  toFun p := monomial R C p.toAdd
  map_one' := monomial_zero
  map_mul' p q := (monomial_mul_monomial hσ p.toAdd.property q.toAdd.property).symm

/-- The product of monomials with exponents in a common member of the family. -/
theorem prod_monomial {ι : Type*} {s : Finset ι} {f : ι → N} (hσ : σ ∈ C)
    (hf : ∀ j ∈ s, f j ∈ σ) : ∏ j ∈ s, monomial R C (f j) = monomial R C (∑ j ∈ s, f j) := by
  have h := map_prod (monomialHom R hσ) (fun j : s ↦ .ofAdd ⟨f j, hf j j.property⟩) s.attach
  simp only [monomialHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_prod, toAdd_ofAdd,
    AddSubmonoid.coe_finsetSum] at h
  rw [← s.prod_attach, ← s.sum_attach, h]

/-- A power of a monomial on the support. -/
theorem monomial_pow (hσ : σ ∈ C) (hp : p ∈ σ) (n : ℕ) :
    monomial R C p ^ n = monomial R C (n • p) := by
  simpa using prod_monomial (R := R) (s := Finset.range n) hσ fun _ _ ↦ hp

/-- If the members of the family meet in faces, then the product of monomials whose exponents lie in
no common member vanishes. -/
theorem prod_monomial_eq_zero {ι : Type*} {s : Finset ι} {f : ι → N} (hC : MeetInFaces C)
    (h : ∀ σ ∈ C, ∃ j ∈ s, f j ∉ σ) : ∏ j ∈ s, monomial R C (f j) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hC₀ : C = ∅ := Set.eq_empty_of_forall_notMem fun σ hσ ↦ by simpa using h σ hσ
    subst hC₀
    exact Subsingleton.elim _ _
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    by_cases hs : ∃ σ ∈ C, ∀ j ∈ s, f j ∈ σ
    · obtain ⟨σ, hσ, hs⟩ := hs
      rw [prod_monomial hσ hs]
      refine monomial_mul_monomial_eq_zero fun τ hτ haτ hsτ ↦ ?_
      obtain ⟨j, hj, hjτ⟩ := h τ hτ
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hjτ haτ
      · exact hjτ ((hC.sum_mem_iff hτ hσ hs).1 hsτ j hj)
    · push Not at hs
      rw [ih hs, mul_zero]

/-! ### The universal property -/

section Lift

variable {A : Type*} [CommRing A] [Algebra R A]

/-- The universal property of the monoid ring of a fan: elements `f p` of a commutative `R`-algebra
satisfying the relations of the monomials `z^p` define an algebra homomorphism. -/
def lift (f : N → A) (zero : f 0 = 1) (eq_zero : ∀ p, (∀ σ ∈ C, p ∉ σ) → f p = 0)
    (mul : ∀ σ ∈ C, ∀ p ∈ σ, ∀ q ∈ σ, f p * f q = f (p + q))
    (mul_eq_zero : ∀ p q, (∀ σ ∈ C, p ∈ σ → q ∉ σ) → f p * f q = 0) : FanRing R C →ₐ[R] A :=
  Ideal.Quotient.liftₐ (fanRingIdeal R C) (aeval f) <| by
    refine fun x hx ↦ RingHom.mem_ker.1 (Ideal.span_le.2 ?_ hx)
    rintro _ (((rfl | ⟨p, hp, rfl⟩) | ⟨p, q, ⟨σ, hσ, hp, hq⟩, rfl⟩) | ⟨p, q, h, rfl⟩)
    · simp [zero]
    · simp [eq_zero p hp]
    · simp [mul σ hσ p hp q hq]
    · simp [mul_eq_zero p q fun σ hσ hp hq ↦ h σ hσ ⟨hp, hq⟩]

@[simp]
theorem lift_monomial (f : N → A) (zero eq_zero mul mul_eq_zero) (p : N) :
    lift (R := R) (C := C) f zero eq_zero mul mul_eq_zero (monomial R C p) = f p :=
  (Ideal.Quotient.liftₐ_apply _ _ _ _).trans <| (Ideal.Quotient.lift_mk _ _ _).trans <| aeval_X f p

/-- Algebra homomorphisms from the monoid ring of a fan agree if they agree on the monomials of its
support. -/
@[ext]
theorem algHom_ext {A : Type*} [Semiring A] [Algebra R A] {f g : FanRing R C →ₐ[R] A}
    (h : ∀ σ ∈ C, ∀ p ∈ σ, f (monomial R C p) = g (monomial R C p)) : f = g := by
  have hfg : f.comp (mk R C) = g.comp (mk R C) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ← monomial]
    by_cases hp : ∃ σ ∈ C, p ∈ σ
    · obtain ⟨σ, hσ, hp⟩ := hp
      exact h σ hσ p hp
    · push Not at hp
      simp [monomial_eq_zero hp]
  exact (AlgHom.cancel_right mk_surjective).1 hfg

end Lift

/-! ### Members of the family -/

variable (R) in
/-- The algebra homomorphism `R[σ] → FanRing R C` of a member `σ` of the family, `z^p ↦ z^p`. -/
def ofMember (hσ : σ ∈ C) : AddMonoidAlgebra R σ →ₐ[R] FanRing R C :=
  AddMonoidAlgebra.lift R (FanRing R C) σ (monomialHom R hσ)

@[simp]
theorem ofMember_single (hσ : σ ∈ C) (p : σ) (r : R) :
    ofMember R hσ (AddMonoidAlgebra.single p r) = r • monomial R C (p : N) :=
  AddMonoidAlgebra.lift_single _ _ _

open Classical in
variable (R) in
/-- The restriction `FanRing R C → R[σ]` to a member `σ` which meets every member of the family in a
face of the latter: the algebra homomorphism fixing the monomials `z^p` with `p ∈ σ` and killing the
others. In a family meeting in faces every member `σ` has this property, by
`TauCeti.Toric.MeetInFaces.addSaturated_comap_subtype`. -/
def toMember (h : ∀ τ ∈ C, (σ.comap τ.subtype).AddSaturated) (hσ : σ ∈ C) :
    FanRing R C →ₐ[R] AddMonoidAlgebra R σ :=
  lift (fun p ↦ if hp : p ∈ σ then AddMonoidAlgebra.single ⟨p, hp⟩ 1 else 0)
    (by rw [dite_eq_left (zero_mem σ), AddMonoidAlgebra.one_def, AddSubmonoid.zero_def])
    (fun p hp ↦ dite_eq_right (hp σ hσ))
    (fun τ hτ p hp q hq ↦ by
      by_cases hpq : p ∈ σ ∧ q ∈ σ
      · simp [hpq.1, hpq.2, add_mem hpq.1 hpq.2, AddMonoidAlgebra.single_mul_single]
      · have hadd : p + q ∉ σ := mt (h τ hτ (x := ⟨p, hp⟩) (y := ⟨q, hq⟩)) hpq
        rw [dite_eq_right hadd]
        rcases not_and_or.1 hpq with hpq | hpq <;> simp [hpq])
    (fun p q hpq ↦ by
      by_cases hp : p ∈ σ
      · simp [hpq σ hσ hp]
      · simp [hp])

@[simp]
theorem toMember_monomial (h : ∀ τ ∈ C, (σ.comap τ.subtype).AddSaturated) (hσ : σ ∈ C)
    (hp : p ∈ σ) : toMember R h hσ (monomial R C p) = AddMonoidAlgebra.single ⟨p, hp⟩ 1 := by
  simp [toMember, hp]

@[simp]
theorem toMember_monomial_eq_zero (h : ∀ τ ∈ C, (σ.comap τ.subtype).AddSaturated) (hσ : σ ∈ C)
    (hp : p ∉ σ) : toMember R h hσ (monomial R C p) = 0 := by
  simp [toMember, hp]

/-- The monoid algebra `R[σ]` of a member is a retract of the monoid ring of the fan. -/
@[simp]
theorem toMember_ofMember (h : ∀ τ ∈ C, (σ.comap τ.subtype).AddSaturated) (hσ : σ ∈ C)
    (x : AddMonoidAlgebra R σ) : toMember R h hσ (ofMember R hσ x) = x := by
  have hid : (toMember R h hσ).comp (ofMember R hσ) = AlgHom.id R _ := by
    ext p
    simp [toMember_monomial h hσ p.property]
  exact DFunLike.congr_fun hid x

theorem toMember_surjective (h : ∀ τ ∈ C, (σ.comap τ.subtype).AddSaturated) (hσ : σ ∈ C) :
    Function.Surjective (toMember R h hσ) :=
  Function.RightInverse.surjective (toMember_ofMember h hσ)

theorem ofMember_injective (h : ∀ τ ∈ C, (σ.comap τ.subtype).AddSaturated) (hσ : σ ∈ C) :
    Function.Injective (ofMember R hσ) :=
  Function.LeftInverse.injective (toMember_ofMember h hσ)

/-! ### The basis of monomials -/

variable (R C) in
/-- The monomials of the support span the monoid ring of a fan. This needs no condition on the
family. -/
theorem span_range_monomial :
    Submodule.span R (Set.range fun p : {p // ∃ σ ∈ C, p ∈ σ} ↦ monomial R C (p : N)) = ⊤ := by
  set S := Submodule.span R (Set.range fun p : {p // ∃ σ ∈ C, p ∈ σ} ↦ monomial R C (p : N))
  have hmem (p : N) : monomial R C p ∈ S := by
    by_cases hp : ∃ σ ∈ C, p ∈ σ
    · exact Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩
    · push Not at hp
      simp [monomial_eq_zero hp]
  have hmul (x : FanRing R C) (hx : x ∈ S) (q : N) : x * monomial R C q ∈ S := by
    refine (Submodule.image_span_subset (LinearMap.mulRight R (monomial R C q)) _ S).2 ?_
      ⟨x, hx, rfl⟩
    rintro _ ⟨p, rfl⟩
    rw [LinearMap.mulRight_apply]
    by_cases h : ∃ σ ∈ C, (p : N) ∈ σ ∧ q ∈ σ
    · obtain ⟨σ, hσ, hp, hq⟩ := h
      simpa only [monomial_mul_monomial hσ hp hq] using hmem _
    · push Not at h
      simp [monomial_mul_monomial_eq_zero h]
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨x, rfl⟩ := mk_surjective x
  induction x using MvPolynomial.induction_on with
  | C r =>
    have h := S.smul_mem r (hmem 0)
    rwa [monomial_zero, ← Algebra.algebraMap_eq_smul_one, ← (mk R C).commutes] at h
  | add x y hx hy => simpa using add_mem (hx trivial) (hy trivial)
  | mul_X x p hx => simpa [monomial] using hmul _ (hx trivial) p

/-- The coefficient at `p ∈ σ` of the restriction to `σ` of a combination of monomials. -/
private theorem coeff_toMember_linearCombination
    (h : ∀ τ ∈ C, (σ.comap τ.subtype).AddSaturated) (hσ : σ ∈ C)
    (l : {p // ∃ σ ∈ C, p ∈ σ} →₀ R) (hp : p ∈ σ) :
    (toMember R h hσ (Finsupp.linearCombination R
      (fun p : {p // ∃ σ ∈ C, p ∈ σ} ↦ monomial R C (p : N)) l)).coeff ⟨p, hp⟩ =
        l ⟨p, σ, hσ, hp⟩ := by
  classical
  induction l using Finsupp.induction_linear with
  | zero => simp
  | add l m hl hm => simp [hl, hm]
  | single q r =>
    by_cases hq : (q : N) ∈ σ
    · simp [toMember_monomial h hσ hq, Finsupp.single_apply, Subtype.ext_iff]
    · have hqp : (q : N) ≠ p := fun hqp ↦ hq (hqp ▸ hp)
      simp [toMember_monomial_eq_zero h hσ hq, Subtype.ext_iff, hqp]

/-- If the members of the family meet in faces, then the monomials of the support are linearly
independent. -/
theorem linearIndependent_monomial (hC : MeetInFaces C) :
    LinearIndependent R fun p : {p // ∃ σ ∈ C, p ∈ σ} ↦ monomial R C (p : N) := by
  refine linearIndependent_iff.2 fun l hl ↦ Finsupp.ext fun ⟨p, σ, hσ, hp⟩ ↦ ?_
  simpa [hl] using
    (coeff_toMember_linearCombination (hC.addSaturated_comap_subtype hσ) hσ l hp).symm

variable (R) in
/-- The basis of the monoid ring of a fan given by the monomials of its support, for a family whose
members meet in faces. -/
def basis (hC : MeetInFaces C) :
    Module.Basis {p // ∃ σ ∈ C, p ∈ σ} R (FanRing R C) :=
  .mk (linearIndependent_monomial hC) (span_range_monomial R C).ge

theorem coe_basis (hC : MeetInFaces C) :
    ⇑(basis R hC) = fun p : {p // ∃ σ ∈ C, p ∈ σ} ↦ monomial R C (p : N) :=
  Module.Basis.coe_mk _ _

@[simp]
theorem basis_apply (hC : MeetInFaces C) (p : {p // ∃ σ ∈ C, p ∈ σ}) :
    basis R hC p = monomial R C (p : N) :=
  Module.Basis.mk_apply _ _ _

/-- The coordinates of a monomial of the support in the basis of monomials. -/
@[simp]
theorem basis_repr_monomial (hC : MeetInFaces C) (p : {p // ∃ σ ∈ C, p ∈ σ}) :
    (basis R hC).repr (monomial R C (p : N)) = Finsupp.single p 1 := by
  rw [← basis_apply hC, Module.Basis.repr_self]

/-- The coefficients of the restriction to a member are the coordinates in the basis of
monomials. -/
theorem coeff_toMember (hC : MeetInFaces C) (hσ : σ ∈ C) (x : FanRing R C) (p : σ) :
    (toMember R (hC.addSaturated_comap_subtype hσ) hσ x).coeff p =
      (basis R hC).repr x ⟨p, σ, hσ, p.property⟩ := by
  -- Expand `x` in the basis of monomials.
  have hx : Finsupp.linearCombination R (fun p : {p // ∃ σ ∈ C, p ∈ σ} ↦ monomial R C (p : N))
      ((basis R hC).repr x) = x := by
    rw [← coe_basis hC, Module.Basis.linearCombination_repr]
  have h := coeff_toMember_linearCombination (hC.addSaturated_comap_subtype hσ) hσ
    ((basis R hC).repr x) p.property
  rwa [hx] at h

/-- The restrictions to members `σ ∈ D` which cover the support are jointly injective, if each
`σ ∈ D` meets every member of the family in a face of the latter. -/
theorem eq_zero_of_forall_toMember_eq_zero {D : Set (AddSubmonoid N)} (hDC : D ⊆ C)
    (h : ∀ σ ∈ D, ∀ τ ∈ C, (σ.comap τ.subtype).AddSaturated)
    (hD : ∀ σ ∈ C, ∀ p ∈ σ, ∃ τ ∈ D, p ∈ τ) {x : FanRing R C}
    (hx : ∀ σ, ∀ hσ : σ ∈ D, toMember R (h σ hσ) (hDC hσ) x = 0) : x = 0 := by
  -- Write `x` as a combination of the monomials of the support.
  obtain ⟨l, rfl⟩ : x ∈ (Finsupp.linearCombination R
      fun p : {p // ∃ σ ∈ C, p ∈ σ} ↦ monomial R C (p : N)).range := by
    rw [Finsupp.range_linearCombination, span_range_monomial]
    exact Submodule.mem_top
  have hl : l = 0 := Finsupp.ext fun ⟨p, σ, hσ, hp⟩ ↦ by
    obtain ⟨τ, hτ, hpτ⟩ := hD σ hσ p hp
    have hlp := coeff_toMember_linearCombination (h τ hτ) (hDC hτ) l hpτ
    rw [hx τ hτ] at hlp
    simpa using hlp.symm
  simp [hl]

/-- The monoid ring of a fan over a nontrivial ring is nontrivial if some member of the family meets
every member in a face of the latter; in particular, if the family is nonempty and meets in
faces. -/
theorem nontrivial [Nontrivial R] (h : ∀ τ ∈ C, (σ.comap τ.subtype).AddSaturated) (hσ : σ ∈ C) :
    Nontrivial (FanRing R C) :=
  (toMember R h hσ).toRingHom.domain_nontrivial

/-- If the family has a greatest member `σ`, as for the faces of a single cone, then its monoid ring
is the monoid algebra `R[σ]`. The members need not meet in faces. -/
def equivOfGreatest (hσ : IsGreatest C σ) : FanRing R C ≃ₐ[R] AddMonoidAlgebra R σ :=
  .ofAlgHom (toMember R (addSaturated_comap_subtype_of_mem_upperBounds hσ.2) hσ.1) (ofMember R hσ.1)
    (AlgHom.ext fun x ↦
      toMember_ofMember (addSaturated_comap_subtype_of_mem_upperBounds hσ.2) hσ.1 x)
    (algHom_ext fun τ hτ p hp ↦ by simp [toMember_monomial _ hσ.1 (hσ.2 hτ hp)])

@[simp]
theorem equivOfGreatest_apply (hσ : IsGreatest C σ) (x : FanRing R C) :
    equivOfGreatest hσ x =
      toMember R (addSaturated_comap_subtype_of_mem_upperBounds hσ.2) hσ.1 x :=
  (rfl)

@[simp]
theorem equivOfGreatest_symm_apply (hσ : IsGreatest C σ) (x : AddMonoidAlgebra R σ) :
    (equivOfGreatest hσ).symm x = ofMember R hσ.1 x :=
  (rfl)

end FanRing

end TauCeti.Toric
