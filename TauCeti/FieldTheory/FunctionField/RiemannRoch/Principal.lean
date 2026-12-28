/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.LinearSystem.Basic
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
import TauCeti.RingTheory.Algebraic.LinearIndependent

/-!
# Riemann–Roch spaces and principal divisors

The Riemann–Roch space `L(D)` of a divisor of an algebraic function field `F / k` is defined by
a pole bound; the divisor of a function turns that bound into the single inequality
`div f + D ≥ 0`.  This file reads `L(D)` through the principal-divisor homomorphism
`TauCeti.Divisor.principal`: it gives the divisor form of membership, and proves that
multiplication by a nonzero function `z` is a `k`-linear isomorphism `L(A) ≅ L(A - div z)`,
so that `ℓ` depends only on the linear equivalence class of a divisor.  It is Stichtenoth,
*Algebraic Function Fields and Codes*, 2nd ed., Definition 1.4.4 and Lemma 1.4.6.

A nonzero `f ∈ L(D)` gives the effective divisor `div f + D`, every effective divisor linearly
equivalent to `D` arises in this way, and two functions give the same divisor exactly when their
quotient is a nonzero constant.  Over a finite constant field with `q` elements, with `q'` the
number of elements of the full constant field, this counts the complete linear system of `D`:
`q ^ ℓ(D) - 1 = (q' - 1) · #|D|` (Stichtenoth, Section V.1).

## Main definitions

* `TauCeti.Divisor.dimClass`: the dimension `ℓ(c)` of a divisor class, the dimension of the
  Riemann–Roch space of any of its divisors.

## Main results

* `TauCeti.mem_riemannRochSpace_units_iff`: `z ∈ L(D)` is `div z + D ≥ 0`, the divisor form of
  the pole bound defining `L(D)`.
* `TauCeti.riemannRochSpaceEquivSubPrincipal`: **Stichtenoth, Lemma 1.4.6** —
  multiplication by `z` is a `k`-linear isomorphism `L(A) ≅ L(A - div z)`; hence
  `TauCeti.Divisor.dim_eq_of_linearlyEquivalent`, `ℓ` is an invariant of the linear equivalence
  class of a divisor, and `TauCeti.Divisor.dimClass_divisorClass` computes `ℓ` of a divisor class.
* `TauCeti.image_div_riemannRochSpace`: the quotients `f / z` with `f ∈ L(A)` are the functions in
  `L(A + div z)`.
* `TauCeti.Divisor.dim_principal`: the dimension of a principal divisor is the degree of the
  full constant field over `k`.
* `TauCeti.Divisor.eq_of_linearlyEquivalent_of_dim_eq_dim_zero`: a divisor class with
  `ℓ(D) = ℓ(0)` contains at most one effective divisor (Remark 1.4.5).
* `TauCeti.riemannRochSpace_ne_bot_iff`: `L(D) ≠ 0` exactly when `D` is linearly equivalent to
  an effective divisor (Remark 1.4.5(b)).
* `TauCeti.natCard_riemannRochSpace_sub_one`: **the complete linear system of `D` has
  `(q ^ ℓ(D) - 1) / (q' - 1)` elements**, written as `#L(D) - 1 = (q' - 1) · #|D|`, and
  `TauCeti.Divisor.natCard_pow_dimClass_sub_one`: the same count for a divisor class.
* `TauCeti.poles_le_iff_mem_riemannRochSpace`: for effective `D`, `z ∈ L(D)` exactly when the pole
  divisor of `z` is at most `D`.
* `TauCeti.poles_eq_sup_poles_of_mem_riemannRochSpace`: if `u = x - c y` and `y ∈ L((u)_∞)`, then
  `(u)_∞ = (x)_∞ ⊔ (y)_∞`.
* `TauCeti.span_pow_mul_pow_le_riemannRochSpace_zsmul_sup_poles`: the monomials `x ^ i y ^ j` with
  `i + j ≤ n` lie in `L(n ((x)_∞ ⊔ (y)_∞))`.

None of this needs the product formula `deg (div z) = 0` (Stichtenoth, Theorem 1.4.11), which is
separate work; every statement here is independent of it.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Sections I.4 and V.1.
-/

public section

namespace TauCeti

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **The divisor form of membership in `L(D)`**: a nonzero function lies in `L(D)` exactly when
`div f + D` is effective, which is how Stichtenoth states Definition 1.4.4. -/
theorem mem_riemannRochSpace_units_iff (hF : IsFunctionField k F) {D : Divisor k F} {z : Fˣ} :
    (z : F) ∈ riemannRochSpace D ↔ 0 ≤ Divisor.principal hF z + D := by
  rw [mem_riemannRochSpace_iff_neg_le_ord (Units.ne_zero z), WeilDivisor.le_iff]
  refine forall_congr' fun P => ?_
  rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_add, Divisor.coeff_principal]
  omega

/-- Multiplying by `z` moves `L(A)` into `L(A - div z)`: the poles of `z * f` are bounded by
those of `f` together with the poles `z` contributes. -/
theorem mul_mem_riemannRochSpace_sub_principal (hF : IsFunctionField k F) (z : Fˣ)
    {A : Divisor k F} {f : F} (hf : f ∈ riemannRochSpace A) :
    (z : F) * f ∈ riemannRochSpace (A - Divisor.principal hF z) := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  obtain ⟨u, rfl⟩ : ∃ u : Fˣ, (u : F) = f := ⟨Units.mk0 f hf0, rfl⟩
  rw [← Units.val_mul, mem_riemannRochSpace_units_iff hF, Divisor.principal_mul]
  have hcancel : Divisor.principal hF z + Divisor.principal hF u +
      (A - Divisor.principal hF z) = Divisor.principal hF u + A := by abel
  rw [hcancel]
  exact (mem_riemannRochSpace_units_iff hF).mp hf

/-- **Dividing the sections of `A` by `z` gives the sections of `A + div z`**, as sets of
functions. -/
theorem image_div_riemannRochSpace (hF : IsFunctionField k F) (z : Fˣ) (A : Divisor k F) :
    (· / (z : F)) '' (riemannRochSpace A : Set F) =
      riemannRochSpace (A + Divisor.principal hF z) := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun f hf ↦ ?_) fun f hf ↦ ⟨z * f, ?_, ?_⟩
  · simpa [div_eq_inv_mul] using mul_mem_riemannRochSpace_sub_principal hF z⁻¹ hf
  · simpa using mul_mem_riemannRochSpace_sub_principal hF z hf
  · simp

/-- **Stichtenoth, Lemma 1.4.6**: multiplication by a nonzero function `z` is a `k`-linear
isomorphism `L(A) ≅ L(A - div z)`.

This is the whole content of the invariance of `ℓ` under linear equivalence: any two linearly
equivalent divisors differ by a principal divisor, and this isomorphism handles that difference.
It needs no product formula, so it is available before `deg (div z) = 0`. -/
noncomputable def riemannRochSpaceEquivSubPrincipal (hF : IsFunctionField k F) (z : Fˣ)
    (A : Divisor k F) :
    riemannRochSpace A ≃ₗ[k] riemannRochSpace (A - Divisor.principal hF z) := by
  have hback : ∀ f ∈ riemannRochSpace (A - Divisor.principal hF z),
      ((z⁻¹ : Fˣ) : F) * f ∈ riemannRochSpace A := by
    intro f hf
    have h := mul_mem_riemannRochSpace_sub_principal hF z⁻¹ hf
    rwa [Divisor.principal_inv, sub_neg_eq_add, sub_add_cancel] at h
  refine (z.mulLeftLinearEquiv k F).ofSubmodules _ _ (le_antisymm ?_ ?_)
  · rintro f ⟨g, hg, rfl⟩
    exact mul_mem_riemannRochSpace_sub_principal hF z hg
  · intro f hf
    refine ⟨(z.mulLeftLinearEquiv k F).symm f, ?_, ?_⟩
    · exact hback f hf
    · exact (z.mulLeftLinearEquiv k F).apply_symm_apply f

/-- The Riemann–Roch-space equivalence acts by multiplication by `z`. -/
@[simp]
theorem riemannRochSpaceEquivSubPrincipal_apply (hF : IsFunctionField k F) (z : Fˣ)
    (A : Divisor k F) (f : riemannRochSpace A) :
    (riemannRochSpaceEquivSubPrincipal hF z A f : F) = (z : F) * (f : F) := by
  rw [riemannRochSpaceEquivSubPrincipal, LinearEquiv.ofSubmodules_apply,
    Units.mulLeftLinearEquiv_apply]

/-- The inverse Riemann–Roch-space equivalence acts by multiplication by `z⁻¹`. -/
@[simp]
theorem riemannRochSpaceEquivSubPrincipal_symm_apply (hF : IsFunctionField k F) (z : Fˣ)
    (A : Divisor k F) (f : riemannRochSpace (A - Divisor.principal hF z)) :
    ((riemannRochSpaceEquivSubPrincipal hF z A).symm f : F) = (z⁻¹ : Fˣ) * (f : F) := by
  rw [riemannRochSpaceEquivSubPrincipal, LinearEquiv.ofSubmodules_symm_apply,
    Units.symm_mulLeftLinearEquiv_apply]

/-- `ℓ(A - div z) = ℓ(A)`: the dimension of a Riemann–Roch space is unchanged by subtracting a
principal divisor. -/
theorem Divisor.dim_sub_principal (hF : IsFunctionField k F) (z : Fˣ) (A : Divisor k F) :
    Divisor.dim (A - Divisor.principal hF z) = Divisor.dim A := by
  rw [Divisor.dim_def, Divisor.dim_def]
  exact ((riemannRochSpaceEquivSubPrincipal hF z A).finrank_eq).symm

/-- **`ℓ` is an invariant of the divisor class** (Stichtenoth, Lemma 1.4.6): linearly equivalent
divisors have Riemann–Roch spaces of the same dimension. -/
theorem Divisor.dim_eq_of_linearlyEquivalent (hF : IsFunctionField k F) {A B : Divisor k F}
    (h : (Place.orderSystem hF).LinearlyEquivalent A B) :
    Divisor.dim A = Divisor.dim B := by
  obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp h
  have hB : B = A - Divisor.principal hF z := by rw [hz]; abel
  rw [hB, Divisor.dim_sub_principal]

/-- The **dimension `ℓ(c)` of a divisor class** `c`: the dimension of the Riemann–Roch space of
any divisor in `c` (`TauCeti.Divisor.dimClass_divisorClass`), which depends only on the class by
`TauCeti.Divisor.dim_eq_of_linearlyEquivalent`. -/
noncomputable def Divisor.dimClass (hF : IsFunctionField k F)
    (c : (Place.orderSystem hF).ClassGroup) : ℕ :=
  Divisor.dim (Quotient.out c)

/-- The dimension of a divisor class is the dimension of any of its divisors. -/
@[simp]
theorem Divisor.dimClass_divisorClass (hF : IsFunctionField k F) (D : Divisor k F) :
    Divisor.dimClass hF ((Place.orderSystem hF).divisorClass D) = Divisor.dim D :=
  Divisor.dim_eq_of_linearlyEquivalent hF <| by
    rw [← WeilDivisor.OrderSystem.divisorClass_eq_iff, WeilDivisor.OrderSystem.divisorClass_eq_mk',
      QuotientAddGroup.mk'_apply, QuotientAddGroup.out_eq']

/-- The Riemann–Roch dimension of a principal divisor is the degree of the full constant field. -/
@[simp]
theorem Divisor.dim_principal (hF : IsFunctionField k F) (z : Fˣ) :
    Divisor.dim (Divisor.principal hF z) = Module.finrank k (algebraicClosure k F) := by
  have hlin : (Place.orderSystem hF).LinearlyEquivalent (Divisor.principal hF z)
      (0 : Divisor k F) :=
    (Divisor.linearlyEquivalent_iff hF).mpr ⟨z, by simp⟩
  rw [Divisor.dim_eq_of_linearlyEquivalent hF hlin, Divisor.dim_zero hF]

/-- Over an exact constant field, the Riemann–Roch dimension of a principal divisor is one. -/
theorem Divisor.dim_principal_of_isIntegrallyClosedIn (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (z : Fˣ) :
    Divisor.dim (Divisor.principal hF z) = 1 := by
  rw [Divisor.dim_principal hF, isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hex]

/-- **A divisor class with `ℓ(D) = ℓ(0)` contains at most one effective divisor** (Stichtenoth,
Remark 1.4.5): the only effective divisor linearly equivalent to an effective `D` whose
Riemann–Roch space has the dimension of the constant space is `D` itself, so the complete linear
system of `D` is the singleton `{D}`. -/
theorem Divisor.eq_of_linearlyEquivalent_of_dim_eq_dim_zero (hF : IsFunctionField k F)
    {D E : Divisor k F} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hdim : Divisor.dim D = Divisor.dim (0 : Divisor k F))
    (h : (Place.orderSystem hF).LinearlyEquivalent D E) : D = E := by
  obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp h
  have hmem : (z : F) ∈ riemannRochSpace E := by
    rw [mem_riemannRochSpace_units_iff hF, hz]
    simpa using hD
  have hdimE : Divisor.dim E = Divisor.dim (0 : Divisor k F) := by
    rw [← Divisor.dim_eq_of_linearlyEquivalent hF h]
    exact hdim
  have : FiniteDimensional k (riemannRochSpace E) := finiteDimensional_riemannRochSpace hF E
  have heq : riemannRochSpace (0 : Divisor k F) = riemannRochSpace E := by
    refine Submodule.eq_of_le_of_finrank_eq (riemannRochSpace_mono hE) ?_
    rw [← Divisor.dim_def, ← Divisor.dim_def, hdimE]
  have hz0 : Divisor.principal hF z = 0 :=
    (Divisor.principal_eq_zero_iff_mem_algebraicClosure hF z).mpr
      ((mem_riemannRochSpace_zero_iff hF).mp (heq.ge hmem))
  rw [hz0] at hz
  exact sub_eq_zero.mp hz.symm

/-- A divisor class with `ℓ(D) = 1` contains at most one effective divisor. -/
theorem Divisor.eq_of_linearlyEquivalent_of_dim_eq_one (hF : IsFunctionField k F)
    {D E : Divisor k F} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hdim : Divisor.dim D = 1)
    (h : (Place.orderSystem hF).LinearlyEquivalent D E) : D = E := by
  apply Divisor.eq_of_linearlyEquivalent_of_dim_eq_dim_zero hF hD hE ?_ h
  have hpos : 0 < Divisor.dim (0 : Divisor k F) := by
    rw [Divisor.dim_zero hF]
    let _ := hF.finiteDimensional_algebraicClosure
    exact Module.finrank_pos
  have hle := Divisor.dim_mono hF hD
  omega

/-- **A Riemann–Roch space is nonzero exactly when its divisor is linearly equivalent to an
effective divisor** (Stichtenoth, Remark 1.4.5(b)).  A nonzero `f ∈ L(D)` makes `div f + D`
effective and equivalent to `D`; conversely, if `D - D'` is the divisor of `z` with `D'`
effective, then `z⁻¹` is a nonzero element of `L(D)`. -/
theorem riemannRochSpace_ne_bot_iff (hF : IsFunctionField k F) {D : Divisor k F} :
    riemannRochSpace D ≠ ⊥ ↔
      ∃ D' : Divisor k F, 0 ≤ D' ∧ (Place.orderSystem hF).LinearlyEquivalent D D' := by
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨f, hf, hf0⟩
    refine ⟨Divisor.principal hF (Units.mk0 f hf0) + D, ?_, ?_⟩
    · exact (mem_riemannRochSpace_units_iff hF (z := Units.mk0 f hf0)).mp hf
    · refine (Divisor.linearlyEquivalent_iff hF).mpr ⟨(Units.mk0 f hf0)⁻¹, ?_⟩
      rw [Divisor.principal_inv]
      abel
  · rintro ⟨D', hD', hequiv⟩
    obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp hequiv
    refine ⟨((z⁻¹ : Fˣ) : F), ?_, Units.ne_zero _⟩
    refine (mem_riemannRochSpace_units_iff hF).mpr ?_
    rw [Divisor.principal_inv, hz]
    have hcancel : -(D - D') + D = D' := by abel
    rw [hcancel]
    exact hD'

/-- **Counting a complete linear system**: the effective divisors linearly equivalent to `D` number
`(#L(D) - 1) / (q' - 1)`, where `q'` is the number of elements of the full constant field
`algebraicClosure k F`. This is
`TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ncard_setOf_nonneg_add_principalDivisor` for
the places of `F`: the functions `f` with `div f + D` effective are the nonzero elements of `L(D)`,
and those with trivial divisor are the nonzero constants.

Over a finite constant field `#L(D) = q ^ ℓ(D)` (`TauCeti.natCard_riemannRochSpace`). Over an
infinite one both sides are zero. -/
theorem natCard_riemannRochSpace_sub_one (hF : IsFunctionField k F) (D : Divisor k F) :
    Nat.card (riemannRochSpace D) - 1 =
      (Nat.card (algebraicClosure k F) - 1) *
        ((Place.orderSystem hF).completeLinearSystem D).ncard := by
  -- `v` views a nonzero function as an element of `F`.
  let v : Additive Fˣ → F := fun z ↦ ((Additive.toMul z : Fˣ) : F)
  have hv : v ⁻¹' (riemannRochSpace D \ {0}) =
      {z | 0 ≤ D + (Place.orderSystem hF).principalDivisor z} := by
    ext z
    simp [v, mem_riemannRochSpace_units_iff hF, Divisor.principalDivisor_eq, add_comm]
  have hinj : v.Injective := Units.val_injective.comp Additive.toMul.injective
  have hrange : (riemannRochSpace D : Set F) \ {0} ⊆ Set.range v :=
    fun x hx ↦ ⟨Additive.ofMul (Units.mk0 x hx.2), rfl⟩
  rw [mul_comm, ← Divisor.natCard_ker_principalHom hF, ← Divisor.orderSystem_principalDivisor,
    ← WeilDivisor.OrderSystem.ncard_setOf_nonneg_add_principalDivisor, ← hv,
    Set.ncard_preimage_of_injective_subset_range hinj hrange,
    Set.ncard_sdiff_singleton_of_mem (zero_mem _), ← Nat.card_coe_set_eq, SetLike.coe_sort_coe]

/-- **Counting the effective divisors in a divisor class**: a class `c` contains
`(q ^ ℓ(c) - 1) / (q' - 1)` effective divisors, where `q` and `q'` are the numbers of elements of
`k` and of the full constant field. -/
theorem Divisor.natCard_pow_dimClass_sub_one (hF : IsFunctionField k F)
    (c : (Place.orderSystem hF).ClassGroup) :
    Nat.card k ^ dimClass hF c - 1 = (Nat.card (algebraicClosure k F) - 1) *
      {E : Divisor k F | 0 ≤ E ∧ (Place.orderSystem hF).divisorClass E = c}.ncard := by
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  rw [dimClass_divisorClass, ← natCard_riemannRochSpace hF, natCard_riemannRochSpace_sub_one hF]
  congr 2
  ext E
  rw [WeilDivisor.OrderSystem.mem_completeLinearSystem_iff_divisorClass, eq_comm,
    Set.mem_ofPred_eq]

/-- A nonzero function lies in the Riemann–Roch space of its pole divisor. -/
theorem mem_riemannRochSpace_poles (hF : IsFunctionField k F) (z : Fˣ) :
    (z : F) ∈ riemannRochSpace (Divisor.poles hF z) := by
  rw [mem_riemannRochSpace_units_iff hF, ← Divisor.zeros_sub_poles, sub_add_cancel]
  exact Divisor.zeros_nonneg hF z

/-- **The poles of `z` are bounded by an effective divisor `D` exactly when `z ∈ L(D)`**. -/
theorem poles_le_iff_mem_riemannRochSpace (hF : IsFunctionField k F) {D : Divisor k F}
    (hD : 0 ≤ D) (z : Fˣ) :
    Divisor.poles hF z ≤ D ↔ (z : F) ∈ riemannRochSpace D := by
  refine ⟨fun h ↦ riemannRochSpace_mono h (mem_riemannRochSpace_poles hF z), fun h ↦ ?_⟩
  rw [mem_riemannRochSpace_units_iff hF, WeilDivisor.le_iff] at h
  refine WeilDivisor.le_iff.mpr fun P ↦ ?_
  have hP := h P
  rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_add, Divisor.coeff_principal] at hP
  rw [Divisor.coeff_poles]
  have := WeilDivisor.coeff_nonneg hD P
  omega

/-- **The poles of a linear combination `x - c y` with `y ∈ L((x - c y)_∞)`**: if `u = x - c y`
and `y` has no worse poles than `u`, then `(u)_∞ = (x)_∞ ⊔ (y)_∞`. -/
theorem poles_eq_sup_poles_of_mem_riemannRochSpace (hF : IsFunctionField k F) {x y u : Fˣ}
    {c : k} (hu : (u : F) = x - c • (y : F))
    (hy : (y : F) ∈ riemannRochSpace (Divisor.poles hF u)) :
    Divisor.poles hF u = Divisor.poles hF x ⊔ Divisor.poles hF y := by
  have hux : (x : F) = u + c • (y : F) := by
    rw [hu, sub_add_cancel]
  have hsup : 0 ≤ Divisor.poles hF x ⊔ Divisor.poles hF y :=
    le_sup_of_le_left (Divisor.poles_nonneg hF x)
  refine le_antisymm ((poles_le_iff_mem_riemannRochSpace hF hsup u).mpr ?_) (sup_le ?_ ?_)
  · rw [hu]
    exact sub_mem (riemannRochSpace_mono le_sup_left (mem_riemannRochSpace_poles hF x))
      (Submodule.smul_mem _ c
        (riemannRochSpace_mono le_sup_right (mem_riemannRochSpace_poles hF y)))
  · rw [poles_le_iff_mem_riemannRochSpace hF (Divisor.poles_nonneg hF u), hux]
    exact add_mem (mem_riemannRochSpace_poles hF u) (Submodule.smul_mem _ c hy)
  · exact (poles_le_iff_mem_riemannRochSpace hF (Divisor.poles_nonneg hF u) y).mpr hy

/-- The `n`-th power of a nonzero function has poles bounded by `n` times its pole divisor. -/
theorem pow_mem_riemannRochSpace_zsmul_poles (hF : IsFunctionField k F) (z : Fˣ) (n : ℕ) :
    (z : F) ^ n ∈ riemannRochSpace ((n : ℤ) • Divisor.poles hF z) :=
  pow_mem_riemannRochSpace_zsmul (mem_riemannRochSpace_poles hF z) n

/-- `z ^ i ∈ L(m · (z)_∞)` whenever `i ≤ m`: in particular the powers `1, z, …, z^{n-1}` of a
nonzero function lie in `L((n - 1) · (z)_∞)`. -/
theorem pow_mem_riemannRochSpace_zsmul_poles_of_le (hF : IsFunctionField k F) (z : Fˣ) {i : ℕ}
    {m : ℤ} (h : (i : ℤ) ≤ m) : (z : F) ^ i ∈ riemannRochSpace (m • Divisor.poles hF z) :=
  riemannRochSpace_mono (zsmul_le_zsmul_left (Divisor.poles_nonneg hF z) h)
    (pow_mem_riemannRochSpace_zsmul_poles hF z i)

/-- The first `n` powers of a nonzero function span a subspace of `L(m · (z)_∞)` whenever
`n ≤ m + 1`. -/
theorem span_range_pow_le_riemannRochSpace_zsmul_poles (hF : IsFunctionField k F) (z : Fˣ)
    {n : ℕ} {m : ℤ} (h : (n : ℤ) ≤ m + 1) :
    Submodule.span k (Set.range fun i : Fin n ↦ (z : F) ^ (i : ℕ)) ≤
      riemannRochSpace (m • Divisor.poles hF z) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  have := i.isLt
  exact pow_mem_riemannRochSpace_zsmul_poles_of_le hF z (by omega)

/-- For a transcendental function, the first `n` powers are linearly independent, so
`L(m · (z)_∞)` has dimension at least `n` whenever `n ≤ m + 1`. -/
theorem le_dim_zsmul_poles (hF : IsFunctionField k F) (z : Fˣ)
    (hz : Transcendental k (z : F)) {n : ℕ} {m : ℤ} (h : (n : ℤ) ≤ m + 1) :
    n ≤ Divisor.dim (m • Divisor.poles hF z) := by
  have := finiteDimensional_riemannRochSpace hF (m • Divisor.poles hF z)
  rw [Divisor.dim_def, ← hz.finrank_span_range_pow n]
  exact Submodule.finrank_mono (span_range_pow_le_riemannRochSpace_zsmul_poles hF z h)

/-- **The monomials of degree at most `n` in `x` and `y` lie in `L(n ((x)_∞ ⊔ (y)_∞))`**: for
nonzero `x` and `y`, the span of the products `x ^ i y ^ j` with `i + j ≤ n` is contained in
`L(n ((x)_∞ ⊔ (y)_∞))`. -/
theorem span_pow_mul_pow_le_riemannRochSpace_zsmul_sup_poles (hF : IsFunctionField k F)
    (x y : Fˣ) (n : ℤ) :
    Submodule.span k
        ((fun p : ℕ × ℕ ↦ (x : F) ^ p.1 * (y : F) ^ p.2) '' {p | ((p.1 + p.2 : ℕ) : ℤ) ≤ n}) ≤
      riemannRochSpace (n • (Divisor.poles hF x ⊔ Divisor.poles hF y)) := by
  rw [Submodule.span_le]
  rintro _ ⟨p, hp, rfl⟩
  have hH := le_sup_of_le_left (b := Divisor.poles hF y) (Divisor.poles_nonneg hF x)
  have hmem := mul_mem_riemannRochSpace_add
    (pow_mem_riemannRochSpace_zsmul (riemannRochSpace_mono (le_sup_left (b := Divisor.poles hF y))
      (mem_riemannRochSpace_poles hF x)) p.1)
    (pow_mem_riemannRochSpace_zsmul (riemannRochSpace_mono (le_sup_right (a := Divisor.poles hF x))
      (mem_riemannRochSpace_poles hF y)) p.2)
  rw [← add_zsmul] at hmem
  exact riemannRochSpace_mono
    (zsmul_le_zsmul_left hH (by simp only [Set.mem_ofPred_eq] at hp; omega)) hmem

end TauCeti
