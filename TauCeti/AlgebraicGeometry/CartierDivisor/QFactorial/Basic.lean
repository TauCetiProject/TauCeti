/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Submonoid.NSMulSaturation
public import TauCeti.AlgebraicGeometry.CartierDivisor.BaseChange
import TauCeti.RingTheory.Regular.PrimePair

/-!
# ℚ-Cartier divisors and ℚ-factorial schemes

On a Noetherian integral scheme `X`, a Weil divisor is *ℚ-Cartier* if some positive multiple of it
is the Weil divisor of a Cartier divisor, and `X` is *ℚ-factorial* if every Weil divisor is
ℚ-Cartier. This holds when the local rings of `X` are unique factorization domains. On a normal
ℚ-factorial variety over a field, every Weil divisor `D` has intersection numbers with the proper
integral curves: a positive multiple `m D` comes from a Cartier divisor, which is unique by
normality, and one divides its degree on the curve by `m`.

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
  D ∈ (Scheme.CartierDivisor.toWeilDivisorHom (X := X)).range.toAddSubmonoid.nsmulSaturation

/-- A Weil divisor is ℚ-Cartier if and only if a positive multiple of it comes from a Cartier
divisor. -/
lemma isQCartier_iff {D : SchemeWeilDivisor X} : IsQCartier D ↔
    ∃ m : ℕ, 0 < m ∧ m • D ∈ (Scheme.CartierDivisor.toWeilDivisorHom (X := X)).range := by
  simp only [IsQCartier, AddSubmonoid.mem_nsmulSaturation, AddSubgroup.mem_toAddSubmonoid]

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

/-- The zero divisor is ℚ-Cartier. -/
@[simp]
lemma isQCartier_zero : IsQCartier (0 : SchemeWeilDivisor X) :=
  mem_qCartierSubgroup_iff.mp (zero_mem _)

/-- The sum of two ℚ-Cartier divisors is ℚ-Cartier. -/
lemma IsQCartier.add {D E : SchemeWeilDivisor X} (hD : IsQCartier D) (hE : IsQCartier E) :
    IsQCartier (D + E) :=
  mem_qCartierSubgroup_iff.mp
    (add_mem (mem_qCartierSubgroup_iff.mpr hD) (mem_qCartierSubgroup_iff.mpr hE))

/-- The negative of a Weil divisor is ℚ-Cartier if and only if the divisor is. -/
@[simp]
lemma isQCartier_neg_iff {D : SchemeWeilDivisor X} : IsQCartier (-D) ↔ IsQCartier D := by
  rw [← mem_qCartierSubgroup_iff, neg_mem_iff, mem_qCartierSubgroup_iff]

/-- The difference of two ℚ-Cartier divisors is ℚ-Cartier. -/
lemma IsQCartier.sub {D E : SchemeWeilDivisor X} (hD : IsQCartier D) (hE : IsQCartier E) :
    IsQCartier (D - E) :=
  sub_eq_add_neg D E ▸ hD.add (isQCartier_neg_iff.mpr hE)

/-- The Weil divisor of a Cartier divisor is ℚ-Cartier. -/
@[simp]
lemma _root_.TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.isQCartier_toWeilDivisor
    (D : Scheme.CartierDivisor X) : IsQCartier D.toWeilDivisor :=
  isQCartier_iff.mpr ⟨1, one_pos, D, by simp⟩

/-- Principal Weil divisors are ℚ-Cartier. -/
@[simp]
lemma isQCartier_principalDivisor (g : Additive X.functionFieldˣ) :
    IsQCartier ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) := by
  rw [← Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor]
  exact Scheme.CartierDivisor.isQCartier_toWeilDivisor _

/-- A positive multiple of a Weil divisor is ℚ-Cartier if and only if the divisor is. -/
@[simp]
lemma isQCartier_nsmul_iff {D : SchemeWeilDivisor X} {n : ℕ} (hn : 0 < n) :
    IsQCartier (n • D) ↔ IsQCartier D :=
  -- `IsQCartier` is by definition membership in a saturation, which is a saturated submonoid
  ⟨fun h ↦ (AddSubmonoid.nsmulSaturated_nsmulSaturation h).resolve_left hn.ne',
    fun h ↦ nsmul_mem h n⟩

/-- **A criterion for a prime divisor not to be ℚ-Cartier.** Let `P` be a prime divisor through a
point `x` with integrally closed local ring, let `a, b ∈ 𝒪_{X,x}` vanish on `P`, and let
`φ : 𝒪_{X,x} → B` be a local homomorphism, for example restriction to a closed subscheme through
`x`. If `φ a` is a prime element and a nonzerodivisor, and does not divide `φ b`, then no positive
multiple of `P` is Cartier. -/
theorem not_isQCartier_ofPoint_of_prime_of_not_dvd {P : CodimensionOnePoint X} {x : X}
    [IsIntegrallyClosed (X.presheaf.stalk x)] (h : (P : X) ⤳ x) {B : Type*} [CommRing B]
    (φ : X.presheaf.stalk x →+* B) [IsLocalHom φ] {a b : X.presheaf.stalk x}
    (ha : a ∈ (IsLocalRing.maximalIdeal (X.presheaf.stalk P)).comap
      (X.presheaf.stalkSpecializes h).hom)
    (hb : b ∈ (IsLocalRing.maximalIdeal (X.presheaf.stalk P)).comap
      (X.presheaf.stalkSpecializes h).hom)
    (hφa : Prime (φ a)) (hreg : IsLeftRegular (φ a)) (hφb : ¬φ a ∣ φ b) :
    ¬IsQCartier (WeilDivisor.ofPoint P) := by
  -- a local equation `c` of `m P` at `x` divides `a ^ m` and `b ^ m`, so `φ c` is a unit
  rw [isQCartier_iff]
  rintro ⟨m, hm, D, hD⟩
  obtain ⟨f, hf⟩ := D.exists_isLocalEquationAt x
  obtain ⟨c, -, hcu, hdvd⟩ := hf.exists_not_isUnit_forall_dvd_pow h hm
    ((Scheme.CartierDivisor.toWeilDivisorHom_apply D).symm.trans hD)
  have hca : ¬φ a ∣ φ c := fun hac ↦
    hφb (hφa.dvd_of_dvd_pow (hac.trans (map_pow φ b m ▸ map_dvd φ (hdvd b hb))))
  have hcreg : IsSMulRegular (B ⧸ Ideal.span {φ a}) (φ c) := by
    refine (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr fun d hd ↦ ?_
    rw [Ideal.mem_span_singleton] at hd ⊢
    exact (hφa.dvd_or_dvd hd).resolve_left hca
  refine hcu (isUnit_of_map_unit φ c (isUnit_of_dvd_one ?_))
  refine dvd_of_dvd_pow_mul_of_isSMulRegular_quotient (k := m) hreg hcreg ?_
  rw [mul_one, ← map_pow]
  exact map_dvd φ (hdvd a ha)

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
  SchemeWeilDivisor.isQCartier_iff.mpr
    ⟨1, one_pos, by simpa using Scheme.CartierDivisor.toWeilDivisorHom_surjective D⟩

/-- **A regular scheme is ℚ-factorial**, as its local rings are factorial by the theorem of
Auslander and Buchsbaum. -/
theorem IsQFactorial.of_isRegular [IsRegular X] : IsQFactorial X :=
  .of_uniqueFactorizationMonoid_stalk

end

end TauCeti.AlgebraicGeometry
