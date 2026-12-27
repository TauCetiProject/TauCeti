/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Basic
import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
import TauCeti.Algebra.Module.LinearMap.Iterate

/-!
# Frobenius modules with a scalar power of Frobenius

Let `F` be the Frobenius of a linearized Frobenius module over `(S, σ)`. For `a : S` and `d : ℕ`,
this file defines the full subcategory of the modules with `a F ^ d = 1`. For `S = ℚ_(p^d)`, its
Frobenius `σ` and `a = p ^ k`, the finite-dimensional modules with `p ^ k F ^ d = 1` are the
coefficient data of the isogeny `(k, d)`-local systems over a point. The definition has no
finiteness condition.

## Main declarations

* `TauCeti.FrobeniusModuleCat.isPeriodic σ a d`: the modules with `a F ^ d = 1`, a property that is
  closed under isomorphisms.
* `TauCeti.FrobeniusModuleCat.iterate_smul_iterate_frobenius`: if `σ ^ d` fixes `a`, then
  `(a F ^ d) ^ e = a ^ e F ^ (d e)`.
* `TauCeti.FrobeniusModuleCat.isPeriodic_le_isPeriodic_pow`: the modules with `a F ^ d = 1`
  satisfy `a ^ e F ^ (d e) = 1`.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Definition 8.5.7.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.FrobeniusModuleCat

variable {S : Type u} [CommRing S] {σ : S →+* S}

variable (σ) in
/-- The linearized Frobenius modules whose Frobenius `F` satisfies `a F ^ d = 1`. -/
def isPeriodic (a : S) (d : ℕ) : ObjectProperty (FrobeniusModuleCat σ) :=
  fun M ↦ ∀ m : M.carrier, a • M.frobenius^[d] m = m

/-- A module satisfies `isPeriodic σ a d` exactly when `a F ^ d` fixes every element. -/
@[simp]
theorem isPeriodic_iff {a : S} {d : ℕ} {M : FrobeniusModuleCat σ} :
    isPeriodic σ a d M ↔ ∀ m : M.carrier, a • M.frobenius^[d] m = m :=
  Iff.rfl

/-- A morphism of linearized Frobenius modules intertwines the operators `a F ^ d`. -/
theorem semiconj_smul_iterate_frobenius {M N : FrobeniusModuleCat σ} (f : M ⟶ N) (a : S) (d : ℕ) :
    Function.Semiconj f.hom.f (a • M.frobenius^[d]) (a • N.frobenius^[d]) := fun m ↦ by
  have hf : Function.Semiconj f.hom.f M.frobenius N.frobenius := map_frobenius f
  rw [Pi.smul_apply, Pi.smul_apply, map_smul, hf.iterate_right d m]

/-- The condition `a F ^ d = 1` is invariant under isomorphisms. -/
instance (a : S) (d : ℕ) : (isPeriodic σ a d).IsClosedUnderIsomorphisms where
  of_iso {M N} i hM := isPeriodic_iff.2 fun n ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, i.hom.hom.f m = n := ⟨i.inv.hom.f n, by
      rw [← ModuleCat.comp_apply, ← comp_hom_f, i.inv_hom_id, id_hom_f, ModuleCat.id_apply]⟩
    calc a • N.frobenius^[d] (i.hom.hom.f m)
      _ = i.hom.hom.f (a • M.frobenius^[d] m) :=
        (semiconj_smul_iterate_frobenius i.hom a d m).symm
      _ = i.hom.hom.f m := by rw [isPeriodic_iff.1 hM m]

/-- If `a F ^ d = 1`, then `a ^ e F ^ (d e) = 1`. The scalar `a` need not be fixed by `σ ^ d`,
because `a F ^ d = 1` holds on every element. -/
theorem isPeriodic_le_isPeriodic_pow (a : S) (d e : ℕ) :
    isPeriodic σ a d ≤ isPeriodic σ (a ^ e) (d * e) := fun M hM ↦ isPeriodic_iff.2 fun m ↦ by
  induction e generalizing m with
  | zero => rw [pow_zero, one_smul, Nat.mul_zero, Function.iterate_zero_apply]
  | succ e ih =>
    rw [pow_succ', mul_smul, Nat.mul_succ, Function.iterate_add_apply, ih, isPeriodic_iff.1 hM m]

variable (M : FrobeniusModuleCat σ) {a : S}

/-- The operator `a F ^ d` commutes with `F` if `σ a = a`. -/
theorem commute_smul_iterate_frobenius (ha : σ a = a) (d : ℕ) :
    Function.Commute (a • M.frobenius^[d]) M.frobenius := fun m ↦ by
  simp only [Pi.smul_apply, map_smulₛₗ, ha, (Function.Commute.iterate_self M.frobenius d) m]

/-- The iterates of the operator `a F ^ d`: if `σ ^ d` fixes `a`, then
`(a F ^ d) ^ e = a ^ e F ^ (d e)`. -/
theorem iterate_smul_iterate_frobenius {d : ℕ} (ha : σ^[d] a = a) (e : ℕ) (m : M.carrier) :
    (a • M.frobenius^[d])^[e] m = a ^ e • M.frobenius^[d * e] m := by
  let φ : M.carrier →ₛₗ[σ ^ d] M.carrier :=
    M.frobenius.semilinearIterate (RingHom.coe_pow σ d).symm
  have hφ : ⇑φ = M.frobenius^[d] := LinearMap.coe_semilinearIterate _ _
  have ha' : ((σ ^ d : S →+* S) : S →* S) a = a := by
    simpa only [MonoidHom.coe_ofClass, RingHom.coe_pow] using ha
  have he : (⇑(a • φ))^[e] m = a ^ e • φ^[e] m := by
    rw [LinearMap.iterate_smul_apply_eq_twistedNorm_smul,
      MonoidHom.twistedNorm_eq_pow_of_apply_eq_self _ ha']
  rwa [LinearMap.coe_smul, hφ, ← Function.iterate_mul] at he

end TauCeti.FrobeniusModuleCat
