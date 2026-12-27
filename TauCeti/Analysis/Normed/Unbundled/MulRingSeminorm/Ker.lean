/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The kernel of a multiplicative seminorm

The elements of seminorm zero for a multiplicative seminorm `p` on a commutative ring `R` form a
prime ideal, the kernel `MulRingSeminorm.ker p` (`MulRingSeminorm.isPrime_ker`). Since `p` is
constant on cosets of its kernel (`MulRingSeminorm.apply_eq_of_sub_mem_ker`), it descends to an
absolute value `MulRingSeminorm.kerLift p` on the domain `R ⧸ p.ker`, which is nonarchimedean
when `p` is (`MulRingSeminorm.isNonarchimedean_kerLift`). A ring homomorphism with the same kernel
as `p` induces an injective ring homomorphism `MulRingSeminorm.kerLiftHom` on `R ⧸ p.ker`.
-/

public section

namespace MulRingSeminorm

variable {R : Type*} [CommRing R] (p : MulRingSeminorm R)

/-- The kernel of a multiplicative seminorm `p`: the ideal of elements `a` with `p a = 0`. It is
prime (`MulRingSeminorm.isPrime_ker`). -/
def ker : Ideal R where
  carrier := {a | p a = 0}
  zero_mem' := map_zero p
  add_mem' {a b} (ha : p a = 0) (hb : p b = 0) :=
    le_antisymm (by simpa [ha, hb] using map_add_le_add p a b) (apply_nonneg p _)
  smul_mem' c a ha := by simp_all [smul_eq_mul]

@[simp]
theorem mem_ker {a : R} : a ∈ p.ker ↔ p a = 0 :=
  Iff.rfl

instance isPrime_ker : p.ker.IsPrime where
  ne_top' h := by simpa using (Ideal.eq_top_iff_one _).mp h
  mem_or_mem' {a b} h := by simpa using h

theorem apply_eq_of_sub_mem_ker {a b : R} (h : a - b ∈ p.ker) : p a = p b :=
  sub_eq_zero.mp <| abs_nonpos_iff.mp <|
    (abs_sub_map_le_sub p a b).trans_eq ((p.mem_ker).mp h)

/-- The function on `R ⧸ p.ker` induced by `p`, before its absolute-value laws are proved. -/
private noncomputable def kerLiftFun : R ⧸ p.ker → ℝ :=
  Quotient.lift p fun _ _ h ↦ p.apply_eq_of_sub_mem_ker ((Submodule.quotientRel_def _).mp h)

private theorem kerLiftFun_mk (a : R) : p.kerLiftFun (Ideal.Quotient.mk p.ker a) = p a := by
  rw [← Ideal.Quotient.mk_eq_mk, Submodule.Quotient.mk, kerLiftFun, Quotient.lift_mk]

/-- The absolute value on `R ⧸ p.ker` induced by a multiplicative seminorm `p`. -/
noncomputable def kerLift : AbsoluteValue (R ⧸ p.ker) ℝ where
  toFun := p.kerLiftFun
  map_mul' u v := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [← map_mul, kerLiftFun_mk, kerLiftFun_mk, kerLiftFun_mk, map_mul]
  nonneg' u := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [kerLiftFun_mk]
    exact apply_nonneg p a
  eq_zero' u := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [kerLiftFun_mk, Ideal.Quotient.eq_zero_iff_mem, mem_ker]
  add_le' u v := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [← map_add, kerLiftFun_mk, kerLiftFun_mk, kerLiftFun_mk]
    exact map_add_le_add p a b

@[simp]
theorem kerLift_mk (a : R) : p.kerLift (Ideal.Quotient.mk p.ker a) = p a :=
  p.kerLiftFun_mk a

/-- The absolute value induced on `R ⧸ p.ker` by a nonarchimedean seminorm is nonarchimedean. -/
theorem isNonarchimedean_kerLift (hp : IsNonarchimedean p) : IsNonarchimedean p.kerLift := by
  intro u v
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [← map_add, kerLift_mk, kerLift_mk, kerLift_mk]
  exact hp a b

section KerLiftHom

variable {S : Type*} [Semiring S] (e : R →+* S)
  (hker : ∀ a, p a = 0 ↔ e a = 0)

/-- The ring homomorphism `R ⧸ p.ker →+* S` induced by a ring homomorphism `e : R →+* S` with the
same kernel as `p`. It is injective (`MulRingSeminorm.kerLiftHom_injective`). -/
noncomputable def kerLiftHom : R ⧸ p.ker →+* S :=
  Ideal.Quotient.lift p.ker e fun a ha ↦ (hker a).mp (p.mem_ker.mp ha)

@[simp]
theorem kerLiftHom_mk (a : R) : p.kerLiftHom e hker (Ideal.Quotient.mk p.ker a) = e a :=
  Ideal.Quotient.lift_mk _ _ _

theorem kerLiftHom_injective : Function.Injective (p.kerLiftHom e hker) :=
  RingHom.lift_injective_of_ker_le_ideal p.ker _ fun a ha ↦
    p.mem_ker.mpr ((hker a).mpr ha)

end KerLiftHom

end MulRingSeminorm
