/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Adjunction

import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius
import TauCeti.RepresentationTheory.CharacterTable.IsotypicProjection

/-!
# Central idempotents of the Hall algebra in `ℂ[GL_n(k)]`

Let `k` be a finite field and `n` a finite index type. Attached to any element `f` of the Hall
algebra `TauCeti.HallAlgebra k` is the central group-algebra element

`centralIdempotent n f := (f(1) / |GL_n(k)|) ∑_{g ∈ GL_n(k)} conj (f(g)) · g ∈ ℂ[GL_n(k)]`,

built from the conjugacy-class function `f.toClassFunction n` via `TauCeti.ofConjClassesCenter`.
When `f` restricts on `GL_n(k)` to the character of a finite-dimensional complex representation `ρ`,
`centralIdempotent n f` coincides with `TauCeti.Representation.primitiveCentralIdempotent ρ` and
has conjugate-symmetric coefficients. When `ρ` is irreducible, `centralIdempotent n f` is a nonzero
central idempotent, multiplication by `centralIdempotent n h` for any `h : HallAlgebra k` scales
`centralIdempotent n f` by `(h(1) / f(1)) · ⟨h, f⟩_{|n|}`, and in particular two elements of
`HallAlgebra k` restricting to irreducible characters yield orthogonal idempotents whenever their
restrictions differ or their Hall inner product vanishes.

## Main definitions

* `TauCeti.HallAlgebra.centralIdempotent`: the central element of `ℂ[GL_n(k)]` attached to an
  element of `HallAlgebra k`.

## Main statements

* `TauCeti.HallAlgebra.centralIdempotent_coeff`, `TauCeti.HallAlgebra.centralIdempotent_zero`,
  `TauCeti.HallAlgebra.centralIdempotent_mem_center`: basic coefficient formula, vanishing at `0`,
  and centrality in `ℂ[GL_n(k)]`.
* `TauCeti.HallAlgebra.centralIdempotent_eq_primitiveCentralIdempotent`: identification with
  `TauCeti.Representation.primitiveCentralIdempotent ρ` when `f` restricts to `ρ.character`.
* `TauCeti.HallAlgebra.centralIdempotent_coeff_inv`: conjugate-symmetry of coefficients for
  character restrictions.
* `TauCeti.HallAlgebra.isIdempotentElem_centralIdempotent` and
  `TauCeti.HallAlgebra.centralIdempotent_ne_zero`: idempotence and nonvanishing for irreducible
  character restrictions.
* `TauCeti.HallAlgebra.centralIdempotent_mul_eq_smul` and
  `TauCeti.HallAlgebra.centralIdempotent_mul_eq_zero_of_rankInner_eq_zero`: action of any
  `centralIdempotent n h` on an irreducible `centralIdempotent n f` and vanishing under
  Hall-inner-product orthogonality.
* `TauCeti.HallAlgebra.centralIdempotent_mul_centralIdempotent`: orthogonality of central
  idempotents attached to irreducible character restrictions.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* J.-P. Serre, *Linear Representations of Finite Groups*, Section 2.6.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  `src/Lib/LocalGL/Green/TauFunctions.lean` (`New.labelIdem`) and
  `src/Lib/LocalGL/Green/LabelCharacters.lean` (`New.labelIdem_eq_primitiveCentralIdempotent`,
  `New.labelIdem_orthogonal`, `New.isClassFunction_labelIdem_coeff`), generalized from Green label
  characters to arbitrary elements of `TauCeti.HallAlgebra k`.
-/

public section

open Matrix ComplexConjugate
open scoped BigOperators MonoidAlgebra

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k] [Finite k]

section Basic

variable (n : Type*) [Fintype n] [DecidableEq n]

open scoped Classical in
/-- The central element `(f(1) / |GL_n(k)|) ∑_{g ∈ GL_n(k)} conj (f(g)) · g` of `ℂ[GL_n(k)]`
attached to an element `f` of the Hall algebra `HallAlgebra k`. -/
noncomputable def centralIdempotent (f : HallAlgebra k) : ℂ[GL n k] :=
  letI : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  (ofConjClassesCenter (ClassFunction.toConjClasses
    (((f.toClassFunction n).val 1 / (Nat.card (GL n k) : ℂ)) •
      ClassFunction.map (starRingEnd ℂ) (f.toClassFunction n))) : ℂ[GL n k])

variable {n}

/-- The coefficient of `g ∈ GL_n(k)` in `centralIdempotent n f` is
`(f(1) / |GL_n(k)|) · conj (f(g))`. -/
@[simp]
theorem centralIdempotent_coeff (f : HallAlgebra k) (g : GL n k) :
    (centralIdempotent n f).coeff g =
      (f.toClassFunction n).val 1 / (Nat.card (GL n k) : ℂ) *
        conj ((f.toClassFunction n).val g) := by
  simp [centralIdempotent, ofConjClassesCenter_coeff]

/-- The central idempotent attached to `0 : HallAlgebra k` is `0`. -/
@[simp]
theorem centralIdempotent_zero : centralIdempotent n (0 : HallAlgebra k) = 0 := by
  ext g
  simp [toClassFunction_apply]

/-- `centralIdempotent n f` lies in the centre of `ℂ[GL_n(k)]`. -/
theorem centralIdempotent_mem_center (f : HallAlgebra k) :
    centralIdempotent n f ∈ Subalgebra.center ℂ ℂ[GL n k] :=
  Subtype.property _

end Basic

section Character

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- When `f : HallAlgebra k` restricts on `GL_n(k)` to the character of a finite-dimensional
complex representation `ρ`, `centralIdempotent n f` equals
`TauCeti.Representation.primitiveCentralIdempotent ρ`. -/
theorem centralIdempotent_eq_primitiveCentralIdempotent [Fintype (GL n k)]
    {f : HallAlgebra k} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (GL n k) V) (hρ : (f.toClassFunction n).val = ρ.character) :
    centralIdempotent n f = TauCeti.Representation.primitiveCentralIdempotent ρ := by
  ext g
  rw [centralIdempotent_coeff, TauCeti.Representation.primitiveCentralIdempotent_coeff, hρ,
    div_eq_inv_mul]
  simp

/-- When `f : HallAlgebra k` restricts on `GL_n(k)` to the character of a finite-dimensional
complex representation `ρ`, the coefficients of `centralIdempotent n f` are conjugate-symmetric:
inverting the group element conjugates the coefficient. -/
theorem centralIdempotent_coeff_inv {f : HallAlgebra k} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (GL n k) V)
    (hρ : (f.toClassFunction n).val = ρ.character) (g : GL n k) :
    (centralIdempotent n f).coeff g⁻¹ = star ((centralIdempotent n f).coeff g) := by
  have : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  rw [centralIdempotent_eq_primitiveCentralIdempotent ρ hρ]
  exact _root_.Representation.primitiveCentralIdempotent_coeff_inv ρ g

/-- When `f : HallAlgebra k` restricts on `GL_n(k)` to an irreducible complex character,
`centralIdempotent n f` is idempotent. -/
theorem isIdempotentElem_centralIdempotent {f : HallAlgebra k} {V : Type*} [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ (GL n k) V) [ρ.IsIrreducible]
    (hρ : (f.toClassFunction n).val = ρ.character) :
    IsIdempotentElem (centralIdempotent n f) := by
  have : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  have : FiniteDimensional ℂ V := ρ.asModuleEquiv.finiteDimensional
  have : Invertible (Nat.card (GL n k) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [centralIdempotent_eq_primitiveCentralIdempotent ρ hρ]
  exact TauCeti.Representation.isIdempotentElem_primitiveCentralIdempotent ρ

/-- When `f : HallAlgebra k` restricts on `GL_n(k)` to an irreducible complex character,
`centralIdempotent n f` is nonzero. -/
theorem centralIdempotent_ne_zero {f : HallAlgebra k} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL n k) V) [ρ.IsIrreducible]
    (hρ : (f.toClassFunction n).val = ρ.character) :
    centralIdempotent n f ≠ 0 := by
  have : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  have : FiniteDimensional ℂ V := ρ.asModuleEquiv.finiteDimensional
  have : Invertible (Nat.card (GL n k) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [centralIdempotent_eq_primitiveCentralIdempotent ρ hρ]
  exact TauCeti.Representation.primitiveCentralIdempotent_ne_zero ρ

/-- When `f : HallAlgebra k` restricts on `GL_n(k)` to an irreducible complex character,
multiplying `centralIdempotent n f` by `centralIdempotent n h` for any `h : HallAlgebra k` scales
`centralIdempotent n f` by `(h(1) / f(1)) · ⟨h, f⟩_{|n|}`. -/
theorem centralIdempotent_mul_eq_smul [Fintype k] [DecidableEq k] {f : HallAlgebra k}
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL n k) V) [ρ.IsIrreducible]
    (hρ : (f.toClassFunction n).val = ρ.character) (h : HallAlgebra k) :
    centralIdempotent n f * centralIdempotent n h =
      ((h.toClassFunction n).val 1 / (f.toClassFunction n).val 1 *
        rankInner (Fintype.card n) h f) • centralIdempotent n f := by
  classical
  have : FiniteDimensional ℂ V := ρ.asModuleEquiv.finiteDimensional
  have : Invertible (Nat.card (GL n k) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let z : Subalgebra.center ℂ ℂ[GL n k] := ⟨centralIdempotent n h, centralIdempotent_mem_center h⟩
  have hω : TauCeti.Representation.centralCharacter ρ z =
      (h.toClassFunction n).val 1 / (f.toClassFunction n).val 1 *
        rankInner (Fintype.card n) h f := by
    have htr := TauCeti.Representation.trace_asAlgebraHom_center ρ z
    have hsum : LinearMap.trace ℂ V (ρ.asAlgebraHom (z : ℂ[GL n k])) =
        (h.toClassFunction n).val 1 * rankInner (Fintype.card n) h f := by
      rw [← expect_toClassFunction_eq_rankInner n h f, Fintype.expect_eq_sum_div_card,
        ← mul_div_assoc, Finset.mul_sum, Finset.sum_div, ← Nat.card_eq_fintype_card]
      have htr1 := ρ.trace_mul_asAlgebraHom_eq_sum z.val 1
      rw [map_one, one_mul] at htr1
      rw [htr1]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [smul_eq_mul, one_mul, centralIdempotent_coeff, hρ]
      ring
    rw [hsum, ← ρ.char_one] at htr
    rw [hρ, mul_comm _ (rankInner _ h f), mul_div_assoc',
      eq_div_iff ρ.isUnit_char_one.ne_zero, mul_comm (rankInner _ h f)]
    exact htr.symm
  rw [← Subalgebra.mem_center_iff.mp (centralIdempotent_mem_center f) (centralIdempotent n h), ← hω]
  ext x
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ fun _ ↦ by simp,
    MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    centralIdempotent_eq_primitiveCentralIdempotent ρ hρ,
    TauCeti.Representation.primitiveCentralIdempotent_coeff]
  have hcoeff : ∑ g : GL n k, (z : ℂ[GL n k]).coeff g *
        (TauCeti.Representation.primitiveCentralIdempotent ρ).coeff (g⁻¹ * x) =
      ((Nat.card (GL n k) : ℂ)⁻¹ * ρ.character 1) *
        ∑ g : GL n k, (z : ℂ[GL n k]).coeff g • ρ.character (x⁻¹ * g) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [TauCeti.Representation.primitiveCentralIdempotent_coeff, smul_eq_mul, _root_.mul_inv_rev,
      inv_inv]
    ring
  rw [hcoeff, ← ρ.trace_mul_asAlgebraHom_eq_sum z.val x⁻¹,
    TauCeti.Representation.asAlgebraHom_center ρ z, ← Module.End.one_eq_id, mul_smul_comm, mul_one,
    map_smul, smul_eq_mul, smul_eq_mul]
  simp only [_root_.Representation.character]
  ring

/-- If `f : HallAlgebra k` restricts to an irreducible complex character of `GL_n(k)` and
`h : HallAlgebra k` is orthogonal to `f` under `HallAlgebra.rankInner`, then
`centralIdempotent n f * centralIdempotent n h = 0`. -/
theorem centralIdempotent_mul_eq_zero_of_rankInner_eq_zero [Fintype k] [DecidableEq k]
    {f : HallAlgebra k} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL n k) V) [ρ.IsIrreducible]
    (hρ : (f.toClassFunction n).val = ρ.character) {h : HallAlgebra k}
    (horth : rankInner (Fintype.card n) f h = 0) :
    centralIdempotent n f * centralIdempotent n h = 0 := by
  have hsym : rankInner (Fintype.card n) h f = 0 := by
    have hconj := congrArg (starRingEnd ℂ) horth
    rw [map_zero, ← expect_toClassFunction_eq_rankInner n f h] at hconj
    rw [← expect_toClassFunction_eq_rankInner n h f]
    simpa only [Fintype.expect_eq_sum_div_card, map_div₀, map_natCast, map_sum, map_mul,
      starRingEnd_self_apply, mul_comm] using hconj
  rw [centralIdempotent_mul_eq_smul ρ hρ h, hsym, mul_zero, zero_smul]

open scoped Classical in
/-- **Orthogonality of Hall-algebra central idempotents.** For `f₁, f₂ : HallAlgebra k` restricting
to irreducible complex characters of `GL_n(k)`, the product
`centralIdempotent n f₁ * centralIdempotent n f₂` equals `centralIdempotent n f₂` when
`f₁.toClassFunction n = f₂.toClassFunction n` and `0` otherwise. -/
theorem centralIdempotent_mul_centralIdempotent {f₁ f₂ : HallAlgebra k} {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (ρ₁ : Representation ℂ (GL n k) V₁) (ρ₂ : Representation ℂ (GL n k) V₂)
    [ρ₁.IsIrreducible] [ρ₂.IsIrreducible]
    (hρ₁ : (f₁.toClassFunction n).val = ρ₁.character)
    (hρ₂ : (f₂.toClassFunction n).val = ρ₂.character) :
    centralIdempotent n f₁ * centralIdempotent n f₂ =
      if f₁.toClassFunction n = f₂.toClassFunction n then centralIdempotent n f₂ else 0 := by
  have : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  have : FiniteDimensional ℂ V₁ := ρ₁.asModuleEquiv.finiteDimensional
  have : FiniteDimensional ℂ V₂ := ρ₂.asModuleEquiv.finiteDimensional
  have : Invertible (Nat.card (GL n k) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  by_cases h : f₁.toClassFunction n = f₂.toClassFunction n
  · rw [ite_eq_left h]
    have hρ₁' : (f₁.toClassFunction n).val = ρ₂.character := by rw [h, hρ₂]
    rw [centralIdempotent_eq_primitiveCentralIdempotent ρ₂ hρ₁',
      centralIdempotent_eq_primitiveCentralIdempotent ρ₂ hρ₂]
    exact TauCeti.Representation.isIdempotentElem_primitiveCentralIdempotent ρ₂
  · rw [ite_eq_right h, centralIdempotent_eq_primitiveCentralIdempotent ρ₁ hρ₁,
      centralIdempotent_eq_primitiveCentralIdempotent ρ₂ hρ₂,
      TauCeti.Representation.primitiveCentralIdempotent_mul_primitiveCentralIdempotent ρ₁ ρ₂]
    have hne : ¬ Nonempty (ρ₁.Equiv ρ₂) := fun ⟨e⟩ ↦
      h (Subtype.ext (hρ₁.trans ((Representation.char_iso e).trans hρ₂.symm)))
    rw [ite_eq_right hne]

end Character

end TauCeti.HallAlgebra
