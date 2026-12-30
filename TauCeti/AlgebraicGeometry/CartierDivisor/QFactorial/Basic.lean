/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.BaseChange
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.Scheme.Regular
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# ℚ-Cartier divisors and ℚ-factorial schemes

On a Noetherian integral scheme `X`, a Weil divisor is *ℚ-Cartier* if some positive multiple of it
is the Weil divisor of a Cartier divisor, and `X` is *ℚ-factorial* if every Weil divisor is
ℚ-Cartier. ℚ-factoriality is the condition under which intersection numbers with arbitrary Weil
divisors make sense, and it holds when the local rings of `X` are unique factorization domains.

A prime divisor `P` through a point `x` with normal local ring `𝒪_{X,x}` can be shown not to be
ℚ-Cartier inside that ring: if `m P` had a local equation `c` there, then, by normality, `c` would
divide the `m`-th power of every function vanishing on `P`. This is impossible if, on
some integral subscheme through `x`, one such function restricts to a prime element that does not
divide the restriction of another
(`TauCeti.AlgebraicGeometry.SchemeWeilDivisor.not_isQCartier_ofPoint_of_prime_of_not_dvd`).

## Main definitions

* `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsQCartier`: ℚ-Cartier Weil divisors.
* `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.qCartierSubgroup`: the subgroup they form.
* `TauCeti.AlgebraicGeometry.IsQFactorial`: ℚ-factorial schemes.

## Main results

* `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.one_tmul_mem_qCartierSubmodule_iff`: a Weil divisor
  is ℚ-Cartier if and only if it is so as a Weil divisor with rational coefficients.
* `TauCeti.AlgebraicGeometry.isQFactorial_iff_forall_ofPoint`: it is enough to test prime divisors.
* `TauCeti.AlgebraicGeometry.IsQFactorial.of_uniqueFactorizationMonoid_stalk`: a scheme with
  factorial local rings is ℚ-factorial.
* `TauCeti.AlgebraicGeometry.IsQFactorial.of_isRegular`: a regular scheme is ℚ-factorial.
* `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.not_isQCartier_ofPoint_of_prime_of_not_dvd`: a
  criterion for a prime divisor through a normal point not to be ℚ-Cartier.

## References

* J. Kollár, S. Mori, *Birational Geometry of Algebraic Varieties*, Notation 0.4.
-/

public section

open AlgebraicGeometry CategoryTheory TensorProduct

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]

namespace SchemeWeilDivisor

/-- A Weil divisor is *ℚ-Cartier* if a positive multiple of it is the Weil divisor of a Cartier
divisor. -/
def IsQCartier (D : SchemeWeilDivisor X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m • D ∈ (Scheme.CartierDivisor.toWeilDivisorHom (X := X)).range

/-- A Weil divisor is ℚ-Cartier if and only if a positive multiple of it comes from a Cartier
divisor. -/
lemma isQCartier_iff {D : SchemeWeilDivisor X} : IsQCartier D ↔
    ∃ m : ℕ, 0 < m ∧ m • D ∈ (Scheme.CartierDivisor.toWeilDivisorHom (X := X)).range :=
  .rfl

/-- A Weil divisor is ℚ-Cartier if and only if it is ℚ-Cartier as a Weil divisor with rational
coefficients. -/
@[simp]
lemma one_tmul_mem_qCartierSubmodule_iff {D : SchemeWeilDivisor X} :
    (1 : ℚ) ⊗ₜ[ℤ] D ∈ Scheme.CartierDivisor.qCartierSubmodule X ↔ IsQCartier D := by
  rw [Scheme.CartierDivisor.mem_qCartierSubmodule_iff, isQCartier_iff]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ exists_congr fun A ↦ ?_
  rw [Nat.cast_smul_eq_nsmul, ← tmul_smul, Scheme.CartierDivisor.toWeilDivisorHom_apply, eq_comm]
  exact (Module.Flat.tensorProduct_mk_injective ℤ (SchemeWeilDivisor X) ℚ).eq_iff

variable (X) in
/-- The subgroup of ℚ-Cartier Weil divisors: those that lie in the ℚ-vector space
`TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.qCartierSubmodule X` of ℚ-Cartier Weil divisors
with rational coefficients. -/
def qCartierSubgroup : AddSubgroup (SchemeWeilDivisor X) :=
  (Scheme.CartierDivisor.qCartierSubmodule X).toAddSubgroup.comap
    (TensorProduct.mk ℤ ℚ (SchemeWeilDivisor X) 1).toAddMonoidHom

/-- The members of `qCartierSubgroup X` are the ℚ-Cartier Weil divisors. -/
@[simp]
lemma mem_qCartierSubgroup_iff {D : SchemeWeilDivisor X} :
    D ∈ qCartierSubgroup X ↔ IsQCartier D := by
  rw [qCartierSubgroup, AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe, mk_apply,
    Submodule.mem_toAddSubgroup, one_tmul_mem_qCartierSubmodule_iff]

/-- The Weil divisor of a Cartier divisor is ℚ-Cartier. -/
lemma _root_.TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.isQCartier_toWeilDivisor
    (D : Scheme.CartierDivisor X) : IsQCartier D.toWeilDivisor :=
  ⟨1, one_pos, D, by simp⟩

/-- Principal Weil divisors are ℚ-Cartier. -/
lemma isQCartier_principalDivisor (g : Additive X.functionFieldˣ) :
    IsQCartier ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) := by
  rw [← Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor]
  exact Scheme.CartierDivisor.isQCartier_toWeilDivisor _

/-- A positive multiple of a Weil divisor is ℚ-Cartier if and only if the divisor is. -/
@[simp]
lemma isQCartier_nsmul_iff {D : SchemeWeilDivisor X} {n : ℕ} (hn : 0 < n) :
    IsQCartier (n • D) ↔ IsQCartier D := by
  refine ⟨fun ⟨m, hm, hD⟩ ↦ ⟨m * n, Nat.mul_pos hm hn, by rwa [mul_nsmul']⟩, fun h ↦ ?_⟩
  exact mem_qCartierSubgroup_iff.mp (nsmul_mem (mem_qCartierSubgroup_iff.mpr h) n)

/-- If `m P` is a Cartier divisor, for a prime divisor `P` through a point `x` with normal local
ring and `m > 0`, then its local equation at `x` is a nonunit of `𝒪_{X,x}` dividing the `m`-th power
of every germ that vanishes on `P`. -/
private theorem exists_not_isUnit_forall_dvd_pow {P : CodimensionOnePoint X} {x : X}
    [IsIntegrallyClosed (X.presheaf.stalk x)] (h : (P : X) ⤳ x) {D : Scheme.CartierDivisor X}
    {m : ℕ} (hm : 0 < m)
    (hD : D.toWeilDivisor = m • WeilDivisor.ofPoint P) :
    ∃ c : X.presheaf.stalk x, ¬IsUnit c ∧
      ∀ s ∈ (IsLocalRing.maximalIdeal (X.presheaf.stalk P)).comap
        (X.presheaf.stalkSpecializes h).hom, c ∣ s ^ m := by
  obtain ⟨U, -, hxU, f, hU⟩ := D.exists_localEquation_le ⊤ (trivial : x ∈ (⊤ : X.Opens))
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have hord (y : CodimensionOnePoint X) (hy : (y : X) ⤳ x) :
      X.ord (f : X.functionField) y = m * WeilDivisor.coeff (WeilDivisor.ofPoint P) y := by
    rw [← D.coeff_toWeilDivisor_eq_ord y (hy.mem_open U.isOpen hxU) f hU, hD]
    simp
  obtain ⟨c, hc⟩ := Scheme.exists_algebraMap_stalk_eq_of_forall_ord_nonneg fun y hy ↦
    (hord y hy).symm ▸ mul_nonneg m.cast_nonneg
      (WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg P) y)
  have hc₀ : c ≠ 0 := by
    rintro rfl
    exact f.ne_zero (by rw [← hc, map_zero])
  refine ⟨c, fun hcu ↦ ?_, fun s hs ↦ ?_⟩
  · have hordP := (Scheme.ord_algebraMap_stalk_eq_zero_iff P.property h hc₀).mpr fun hcP ↦
      Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hcP hcu)
    rw [hc, hord P h, WeilDivisor.coeff_ofPoint_self] at hordP
    omega
  -- `s ^ m / c` has nonnegative order along every prime divisor through `x`
  rcases eq_or_ne s 0 with rfl | hs₀
  · simp [hm.ne']
  have hs₀' : algebraMap (X.presheaf.stalk x) X.functionField s ≠ 0 := by simpa using hs₀
  obtain ⟨d, hd⟩ := Scheme.exists_algebraMap_stalk_eq_of_forall_ord_nonneg (x := x)
    (f := algebraMap (X.presheaf.stalk x) X.functionField s ^ m / f) fun y hy ↦ by
      rw [X.ord_div _ (pow_ne_zero m hs₀') f.ne_zero, X.ord_pow, hord y hy, ← mul_sub]
      refine mul_nonneg m.cast_nonneg (sub_nonneg.mpr ?_)
      have hsy := Scheme.ord_algebraMap_stalk_nonneg y.property hy s
      rcases eq_or_ne y P with rfl | hyP
      · rw [WeilDivisor.coeff_ofPoint_self]
        have := (Scheme.ord_algebraMap_stalk_eq_zero_iff y.property hy hs₀).not.mpr
          (not_not.mpr hs)
        omega
      · rwa [WeilDivisor.coeff_ofPoint_of_ne hyP]
  refine ⟨d, FaithfulSMul.algebraMap_injective (X.presheaf.stalk x) X.functionField ?_⟩
  rw [map_mul, hd, hc, map_pow, mul_div_cancel₀ _ f.ne_zero]

/-- **A criterion for a prime divisor not to be ℚ-Cartier.** Let `P` be a prime divisor through a
point `x` with integrally closed local ring, let `a, b ∈ 𝒪_{X,x}` vanish on `P`, and let
`φ : 𝒪_{X,x} → B` be a local homomorphism to a domain, for example restriction to an integral
subscheme through `x`. If `φ a` is a prime element not dividing `φ b`, then no positive multiple of
`P` is Cartier. -/
theorem not_isQCartier_ofPoint_of_prime_of_not_dvd {P : CodimensionOnePoint X} {x : X}
    [IsIntegrallyClosed (X.presheaf.stalk x)] (h : (P : X) ⤳ x) {B : Type*} [CommRing B]
    [IsDomain B] (φ : X.presheaf.stalk x →+* B) [IsLocalHom φ] {a b : X.presheaf.stalk x}
    (ha : a ∈ (IsLocalRing.maximalIdeal (X.presheaf.stalk P)).comap
      (X.presheaf.stalkSpecializes h).hom)
    (hb : b ∈ (IsLocalRing.maximalIdeal (X.presheaf.stalk P)).comap
      (X.presheaf.stalkSpecializes h).hom)
    (hφa : Prime (φ a)) (hφb : ¬φ a ∣ φ b) : ¬IsQCartier (WeilDivisor.ofPoint P) := by
  -- a local equation `c` of `m P` at `x` divides `a ^ m` and `b ^ m`, so `φ c` is a unit
  rintro ⟨m, hm, D, hD⟩
  obtain ⟨c, hcu, hdvd⟩ := exists_not_isUnit_forall_dvd_pow h hm
    ((Scheme.CartierDivisor.toWeilDivisorHom_apply D).symm.trans hD)
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow hφa m).mp (map_pow φ a m ▸ map_dvd φ (hdvd a ha))
  rcases eq_or_ne i 0 with rfl | hi₀
  · exact hcu (isUnit_of_map_unit φ c
      (associated_one_iff_isUnit.mp (by simpa only [pow_zero] using hi)))
  · exact hφb (hφa.dvd_of_dvd_pow ((dvd_pow_self _ hi₀).trans
      (hi.symm.dvd.trans (map_pow φ b m ▸ map_dvd φ (hdvd b hb)))))

end SchemeWeilDivisor

/-- A Noetherian integral scheme is *ℚ-factorial* if every Weil divisor on it has a positive
multiple that is the Weil divisor of a Cartier divisor. -/
def IsQFactorial (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X] : Prop :=
  ∀ D : SchemeWeilDivisor X, D.IsQCartier

/-- A scheme is ℚ-factorial if and only if all its Weil divisors are ℚ-Cartier. -/
lemma isQFactorial_iff_forall_isQCartier :
    IsQFactorial X ↔ ∀ D : SchemeWeilDivisor X, D.IsQCartier :=
  .rfl

/-- A scheme is ℚ-factorial if and only if the ℚ-Cartier divisors are all the Weil divisors. -/
lemma isQFactorial_iff_qCartierSubgroup_eq_top :
    IsQFactorial X ↔ SchemeWeilDivisor.qCartierSubgroup X = ⊤ := by
  simp [isQFactorial_iff_forall_isQCartier, AddSubgroup.eq_top_iff']

/-- A scheme is ℚ-factorial if and only if all its prime divisors are ℚ-Cartier. -/
theorem isQFactorial_iff_forall_ofPoint :
    IsQFactorial X ↔ ∀ η : CodimensionOnePoint X,
      SchemeWeilDivisor.IsQCartier (WeilDivisor.ofPoint η) := by
  refine ⟨fun h η ↦ h _, fun h ↦ isQFactorial_iff_forall_isQCartier.mpr fun D ↦ ?_⟩
  rw [← SchemeWeilDivisor.mem_qCartierSubgroup_iff]
  exact WeilDivisor.induction_add_ofPoint (zero_mem _) (fun _ η ↦ add_mem_cancel_right
    (SchemeWeilDivisor.mem_qCartierSubgroup_iff.mpr (h η))) D

/-- A Noetherian integral scheme whose local rings are unique factorization domains is
ℚ-factorial: every Weil divisor on it is already Cartier. -/
theorem IsQFactorial.of_uniqueFactorizationMonoid_stalk
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] : IsQFactorial X := fun D ↦
  ⟨1, one_pos, by simpa using Scheme.CartierDivisor.toWeilDivisorHom_surjective D⟩

/-- **A regular scheme is ℚ-factorial**, as its local rings are factorial by the theorem of
Auslander and Buchsbaum. -/
theorem IsQFactorial.of_isRegular [IsRegular X] : IsQFactorial X :=
  .of_uniqueFactorizationMonoid_stalk

end

end TauCeti.AlgebraicGeometry
