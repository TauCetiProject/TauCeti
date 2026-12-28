/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.BrauerNesbitt
public import TauCeti.NumberTheory.GaloisRepresentation.ResidualHypotheses
import Mathlib.Algebra.CharP.Two

/-!
# Checks for the explicit local condition of Fouquet–Wan

The explicit condition `Representation.FWExplicitCondition` asks a two-dimensional local
representation to be a nonsplit extension `0 → μ ω ^ (1 - m) → ρ → μ ω ^ (-m) → 0` with an
unramified twist `μ` that is quadratic or trivial, on which inertia acts nontrivially. These
examples model the reduction of an unramified twist of the Steinberg representation: the additive
group of a field `k` plays the part of tame inertia, acting through `(1 t; 0 1)`, and `ℤˣ` the part
of Frobenius, acting through a sign. The cyclotomic character is trivial, as for the residual
representation of a weight-two form at a prime `ℓ ≡ 1` modulo `p`.

* With the sign twist, the explicit condition holds, and the auxiliary condition of Fouquet–Wan
  holds exactly when `-1 ≠ 1` in `k`, that is when the twist is nontrivial; this is the shape of
  the residual representation at a prime of nonsplit multiplicative reduction.
* With the trivial twist, the explicit condition holds but the auxiliary condition fails: the
  inertia-invariant line is fixed by the whole group, as at a prime of split multiplicative
  reduction.
-/

public section

noncomputable section

open Module Representation TauCeti.Examples.RepresentationTheory.BrauerNesbitt

namespace TauCeti.Examples.NumberTheory.GaloisRepresentation.ResidualHypotheses

section Model

variable (k : Type*) [CommRing k]

/-- The character of `Multiplicative k × ℤˣ` given by the sign of the second factor, with values
in `kˣ`. -/
def sign : Multiplicative k × ℤˣ →* kˣ :=
  (Units.map (Int.castRingHom k : ℤ →* k)).comp (MonoidHom.snd _ _)

/-- The sign character takes the value `ε` at `(t, ε)`. -/
@[simp]
theorem coe_sign_apply (g : Multiplicative k × ℤˣ) : (sign k g : k) = ((g.2 : ℤ) : k) :=
  (rfl)

/-- The representation of `Multiplicative k × ℤˣ` on `k²` in which `(t, ε)` acts through `ε` times
the unipotent matrix `(1 t; 0 1)`. -/
def signUnipotent : Representation k (Multiplicative k × ℤˣ) (Fin 2 → k) where
  toFun g := (sign k g : k) • unipotent k g.1
  map_one' := by rw [Prod.fst_one, map_one, map_one, Units.val_one, one_smul]
  map_mul' g h := by
    rw [Prod.fst_mul, map_mul, map_mul, Units.val_mul, smul_mul_smul_comm]

/-- The element `(t, ε)` acts through `ε` times the unipotent matrix `(1 t; 0 1)`. -/
theorem signUnipotent_apply (g : Multiplicative k × ℤˣ) :
    signUnipotent k g = (sign k g : k) • unipotent k g.1 :=
  (rfl)

/-- The unipotent representation of `Multiplicative k × ℤˣ` on `k²` in which `(t, ε)` acts
through `(1 t; 0 1)`, ignoring `ε`. -/
abbrev trivialUnipotent : Representation k (Multiplicative k × ℤˣ) (Fin 2 → k) :=
  (unipotent k).comp (MonoidHom.fst _ _)

/-- The inertia subgroup of the model: the elements `(t, 1)`. -/
abbrev inertia : Subgroup (Multiplicative k × ℤˣ) :=
  (MonoidHom.snd _ _).ker

/-- The sign character is quadratic. -/
theorem sign_sq : sign k ^ 2 = 1 := by
  ext g
  simp [← map_pow, Int.units_sq]

/-- The sign character is unramified. -/
theorem inertia_le_ker_sign : inertia k ≤ (sign k).ker := fun g hg ↦ by
  simp only [MonoidHom.mem_ker, MonoidHom.coe_snd] at hg
  simp [sign, hg]

/-- The unipotent matrix `(1 t; 0 1)` fixes the first basis vector and moves every vector by a
multiple of it. -/
private theorem unipotent_apply_sub_mem (t : Multiplicative k) (x : Fin 2 → k) :
    unipotent k t x - x ∈ k ∙ Pi.single 0 1 := by
  refine Submodule.mem_span_singleton.mpr ⟨t.toAdd * x 1, ?_⟩
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_two]

/-- The unipotent matrix `(1 t; 0 1)` fixes the first basis vector. -/
private theorem unipotent_apply_single_zero (t : Multiplicative k) :
    unipotent k t (Pi.single 0 1) = Pi.single 0 1 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The unipotent matrix `(1 1; 0 1)` is not the identity. -/
private theorem unipotent_ofAdd_one_ne_one [Nontrivial k] :
    unipotent k (Multiplicative.ofAdd 1) ≠ 1 := by
  intro h
  have := congrFun (LinearMap.congr_fun h (Pi.single 1 1)) 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this

/-- The element `(1, 1)` lies in the inertia subgroup of the model. -/
private theorem ofAdd_one_one_mem_inertia :
    ((Multiplicative.ofAdd 1, 1) : Multiplicative k × ℤˣ) ∈ inertia k :=
  MonoidHom.mem_ker.mpr rfl

end Model

variable (k : Type*) [Field k]

/-- **The sign-twisted unipotent model satisfies the explicit condition of Fouquet–Wan** with the
sign twist and trivial cyclotomic character, for every weight. -/
theorem fwExplicitCondition_signUnipotent (m : ℤ) :
    (signUnipotent k).FWExplicitCondition (inertia k) 1 m (sign k) := by
  refine ⟨by simp, inertia_le_ker_sign k, sign_sq k, finrank_fin_fun k,
    ⟨Pi.single 0 1, by simp, ?_, fun g x ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [mem_weightSpace]
    intro g
    rw [signUnipotent_apply, LinearMap.smul_apply, unipotent_apply_single_zero]
    simp
  · have hg : ((sign k * 1 ^ (-m)) g : k) = sign k g := by simp
    rw [hg, signUnipotent_apply, LinearMap.smul_apply, ← smul_sub]
    exact Submodule.smul_mem _ _ (unipotent_apply_sub_mem k g.1 x)
  · have h1 := MonoidHom.mem_ker.mp (h (ofAdd_one_one_mem_inertia k))
    rw [signUnipotent_apply] at h1
    simp only [coe_sign_apply, Units.val_one, Int.cast_one, one_smul] at h1
    exact unipotent_ofAdd_one_ne_one k h1

/-- **The auxiliary condition for the sign-twisted model.** The sign-twisted unipotent model
satisfies the auxiliary condition of Fouquet–Wan exactly when the characteristic of `k` is not
`2`, that is, when the sign twist is nontrivial. -/
theorem fwAuxiliaryCondition_signUnipotent_iff :
    (signUnipotent k).FWAuxiliaryCondition ⊤ (inertia k) ↔ ringChar k ≠ 2 := by
  rw [(fwExplicitCondition_signUnipotent k 1).fwAuxiliaryCondition_top_iff_ne_one, ne_eq, ne_eq,
    ← neg_one_eq_one_iff, not_iff_not]
  refine ⟨fun h ↦ ?_, fun h ↦ MonoidHom.ext fun g ↦ Units.ext ?_⟩
  · simpa using congrArg Units.val (DFunLike.congr_fun h (1, -1))
  · obtain h' | h' := Int.units_eq_one_or g.2 <;> simp [h', h]

/-- **The untwisted model satisfies the explicit condition of Fouquet–Wan** with the trivial
twist and trivial cyclotomic character, for every weight. -/
theorem fwExplicitCondition_trivialUnipotent (m : ℤ) :
    (trivialUnipotent k).FWExplicitCondition (inertia k) 1 m 1 := by
  refine ⟨by simp, by simp, by ext; simp, finrank_fin_fun k,
    ⟨Pi.single 0 1, by simp, ?_, fun g x ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [mem_weightSpace]
    intro g
    rw [MonoidHom.comp_apply, MonoidHom.coe_fst, unipotent_apply_single_zero]
    simp
  · have hg : (((1 : Multiplicative k × ℤˣ →* kˣ) * 1 ^ (-m)) g : k) = 1 := by simp
    rw [hg, one_smul]
    exact unipotent_apply_sub_mem k g.1 x
  · exact unipotent_ofAdd_one_ne_one k (MonoidHom.mem_ker.mp (h (ofAdd_one_one_mem_inertia k)))

/-- **The untwisted model fails the auxiliary condition**, although it satisfies the explicit
condition: its inertia-invariant line is fixed by the whole group. -/
theorem not_fwAuxiliaryCondition_trivialUnipotent :
    ¬ (trivialUnipotent k).FWAuxiliaryCondition ⊤ (inertia k) := by
  rw [(fwExplicitCondition_trivialUnipotent k 1).fwAuxiliaryCondition_top_iff_ne_one]
  exact not_not.mpr rfl

end TauCeti.Examples.NumberTheory.GaloisRepresentation.ResidualHypotheses
