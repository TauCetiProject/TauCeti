/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
import TauCeti.Algebra.TypeAHeckeAlgebra.CosetSpanning
public import TauCeti.Algebra.TypeAHeckeAlgebra.GroupAlgebra
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.PathIdeal
public import TauCeti.Combinatorics.Young.StandardTableau.Reading
import TauCeti.Algebra.MonoidAlgebra.Trace
import TauCeti.LinearAlgebra.Matrix.Trace.Pi
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Schur elements and the character expansion of the central Young idempotents

Let `K` be a field and `q` a unit of `K` for which the quantum integers `[d]_Q`, `Q = q²`,
`0 < d ≤ n`, are nonzero. Then the seminormal representations identify the Hecke algebra
`H_n(q)` with a product of full matrix algebras, one for each partition `μ` of `n`
(`TauCeti.TypeAHeckeAlgebra.seminormalPiEquiv`). Write `χ^μ` for the character of the block of
`μ`, the trace of the seminormal representation of shape `μ`
(`TauCeti.TypeAHeckeAlgebra.seminormalCharacter`), and `z_μ` for the central idempotent of that
block (`TauCeti.TypeAHeckeAlgebra.seminormalCentralIdempotent`).

The canonical trace `τ`, the coefficient of `T_1` (`TauCeti.TypeAHeckeAlgebra.canonicalTrace`),
is a trace form, so it is a linear combination of the block characters. Its coefficients are the
inverses of the **Schur elements** `c_μ` (`TauCeti.TypeAHeckeAlgebra.schurElement`):

`τ = ∑_μ c_μ⁻¹ χ^μ`,

and `c_μ⁻¹ = τ(e_t)` for every seminormal path idempotent `e_t` of shape `μ`. The Schur elements
are nonzero, because `τ` is nondegenerate. Since `T_w` and `T_(w⁻¹)` are dual bases for `τ`, this
gives the PBW coefficients of the central idempotents,

`z_μ = c_μ⁻¹ ∑_w χ^μ(T_(w⁻¹)) T_w`,

and the orthogonality relations `∑_w χ^μ(T_w) χ^ν(T_(w⁻¹)) = δ_(μν) c_μ f^μ`, where `f^μ` is the
number of standard tableaux of shape `μ`.

At a group-algebra parameter `q = q⁻¹`, comparing the canonical trace with the trace of the
regular representation gives `c_μ = n! / f^μ`. So `z_μ = (f^μ / n!) ∑_w χ^μ(w⁻¹) w`, the
classical formula for the central idempotents of the group algebra of the symmetric group.
In characteristic zero the rank of an idempotent is its trace, so on a finite-dimensional module
whose character is a multiplicity-free sum of seminormal block characters, the sum of `χ^μ` over
a set of shapes `μ`, the image of `z_Λ` has dimension `f^Λ` or `0`.

## Main definitions

* `TauCeti.TypeAHeckeAlgebra.seminormalCharacter`: the character `χ^μ` of the seminormal block
  of shape `μ`.
* `TauCeti.TypeAHeckeAlgebra.schurElement`: the Schur element `c_μ`.

## Main results

* `TauCeti.TypeAHeckeAlgebra.trace_seminormalBlockRep`: `χ^μ` is the trace of the seminormal
  block representation of shape `μ`.
* `TauCeti.TypeAHeckeAlgebra.seminormalCharacter_seminormalPathIdempotent`: `χ^μ` is `1` on a
  path idempotent of shape `μ` and `0` on a path idempotent of any other shape.
* `TauCeti.TypeAHeckeAlgebra.apply_eq_sum_mul_seminormalCharacter`: every trace form `τ` is
  `∑_μ τ(e_μ) χ^μ`, for path idempotents `e_μ`.
* `TauCeti.TypeAHeckeAlgebra.canonicalTrace_eq_sum_inv_schurElement_mul_seminormalCharacter`:
  `τ = ∑_μ c_μ⁻¹ χ^μ`.
* `TauCeti.TypeAHeckeAlgebra.schurElement_ne_zero`: the Schur elements are nonzero.
* `TauCeti.TypeAHeckeAlgebra.basisTw_repr_seminormalCentralIdempotent`: the coefficient of `T_w`
  in `z_μ` is `c_μ⁻¹ χ^μ(T_(w⁻¹))`.
* `TauCeti.TypeAHeckeAlgebra.sum_seminormalCharacter_Tw_mul_seminormalCharacter_Tw_inv`: the
  orthogonality relations of the characters.
* `TauCeti.TypeAHeckeAlgebra.schurElement_of_eq_inv`: `c_μ = n! / f^μ` when `q = q⁻¹`.
* `TauCeti.TypeAHeckeAlgebra.finrank_range_seminormalCentralIdempotent_of_character_eq_sum`: when
  `q = q⁻¹` in characteristic zero, the image of `z_Λ` on a finite-dimensional module whose
  character is a sum of seminormal block characters over a set of shapes has dimension `f^Λ` or
  `0` according as `Λ` lies in the set.

## References

* M. Geck and G. Pfeiffer, *Characters of Finite Coxeter Groups and Iwahori-Hecke Algebras*,
  OUP (2000), Sections 7.2 and 8.1, for Schur elements of symmetric algebras and the
  canonical trace of Iwahori–Hecke algebras.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open Matrix

variable {K : Type*} [Field K] {q : Kˣ} {n : ℕ}
  (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)

/-! ### The seminormal characters -/

/-- The character `χ^μ` of the seminormal block of shape `μ`: the trace of the matrix of `x` in
the seminormal representation of shape `μ`. -/
noncomputable def seminormalCharacter (μ : n.Partition) : TypeAHeckeAlgebra K q n →ₗ[K] K :=
  Matrix.traceLinearMap _ K K ∘ₗ LinearMap.proj μ ∘ₗ (seminormalPiEquiv hn).toLinearMap

/-- The seminormal character is the trace of the seminormal block. -/
theorem seminormalCharacter_apply (μ : n.Partition) (x : TypeAHeckeAlgebra K q n) :
    seminormalCharacter hn μ x = (seminormalPiEquiv hn x μ).trace :=
  (rfl)

/-- The trace of a Hecke element on the seminormal block of a shape is the seminormal character
of that shape. -/
@[simp]
theorem trace_seminormalBlockRep (μ : n.Partition) (a : TypeAHeckeAlgebra K q n) :
    LinearMap.trace K _ (seminormalBlockRep hn μ a) = seminormalCharacter hn μ a := by
  rw [seminormalCharacter_apply, ← Matrix.trace_mulVecLin_eq]
  exact congrArg _ (LinearMap.ext fun v => seminormalBlockRep_apply hn μ a v)

/-- The seminormal characters are trace forms. -/
theorem seminormalCharacter_mul_comm (μ : n.Partition) (x y : TypeAHeckeAlgebra K q n) :
    seminormalCharacter hn μ (x * y) = seminormalCharacter hn μ (y * x) := by
  rw [seminormalCharacter_apply, seminormalCharacter_apply, map_mul, map_mul, Pi.mul_apply,
    Pi.mul_apply, Matrix.trace_mul_comm]

/-- The degree of the seminormal character of shape `μ` is the number `f^μ` of standard
tableaux of shape `μ`. -/
@[simp]
theorem seminormalCharacter_one (μ : n.Partition) :
    seminormalCharacter hn μ 1 = standardCount (YoungDiagram.ofPartition μ) := by
  rw [seminormalCharacter_apply, map_one, Pi.one_apply, trace_one, standardCount_def]

open Classical in
/-- Multiplying by a central shape idempotent keeps the character of that shape and kills the
characters of all other shapes. -/
@[simp]
theorem seminormalCharacter_mul_seminormalCentralIdempotent (μ ν : n.Partition)
    (x : TypeAHeckeAlgebra K q n) :
    seminormalCharacter hn μ (x * seminormalCentralIdempotent hn ν) =
      if μ = ν then seminormalCharacter hn μ x else 0 := by
  rw [seminormalCharacter_apply, map_mul, seminormalPiEquiv_seminormalCentralIdempotent,
    Pi.mul_apply]
  split_ifs with h
  · subst h
    rw [Pi.single_eq_same, mul_one, seminormalCharacter_apply]
  · rw [Pi.single_eq_of_ne h, mul_zero, trace_zero]

open Classical in
/-- The value of a seminormal character on a central shape idempotent. -/
@[simp]
theorem seminormalCharacter_seminormalCentralIdempotent (μ ν : n.Partition) :
    seminormalCharacter hn μ (seminormalCentralIdempotent hn ν) =
      if μ = ν then (standardCount (YoungDiagram.ofPartition μ) : K) else 0 := by
  simpa using seminormalCharacter_mul_seminormalCentralIdempotent hn μ ν 1

open Classical in
/-- Multiplying by a path idempotent kills the characters of all other shapes. -/
theorem seminormalCharacter_seminormalPathIdempotent_mul {μ : n.Partition}
    {t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)} (h : μ ≠ t.1)
    (x : TypeAHeckeAlgebra K q n) :
    seminormalCharacter hn μ (seminormalPathIdempotent hn t * x) = 0 := by
  rw [seminormalCharacter_apply, map_mul, seminormalPiEquiv_seminormalPathIdempotent_eq_single,
    Pi.mul_apply, Pi.single_eq_of_ne h, zero_mul, trace_zero]

open Classical in
/-- The value of a seminormal character on a path idempotent: `1` for the shape of its tableau and
`0` for every other shape. -/
@[simp]
theorem seminormalCharacter_seminormalPathIdempotent (μ : n.Partition)
    (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    seminormalCharacter hn μ (seminormalPathIdempotent hn t) = if μ = t.1 then 1 else 0 := by
  split_ifs with h
  · obtain ⟨ν, t⟩ := t
    obtain rfl : μ = ν := h
    rw [seminormalCharacter_apply, seminormalPiEquiv_seminormalPathIdempotent_eq_single,
      Pi.single_eq_same, trace_single_eq_same]
  · simpa using seminormalCharacter_seminormalPathIdempotent_mul hn h 1

/-- A combination `∑_μ c_μ χ^μ` of the seminormal characters takes on a path idempotent the
coefficient of the shape of its tableau. -/
theorem sum_mul_seminormalCharacter_seminormalPathIdempotent (c : n.Partition → K)
    (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    ∑ μ, c μ * seminormalCharacter hn μ (seminormalPathIdempotent hn t) = c t.1 := by
  classical
  simp

/-! ### Trace forms -/

/-- **Every trace form is a combination of the seminormal characters**: a linear form `τ` with
`τ (x * y) = τ (y * x)` is `∑_μ τ(e_μ) χ^μ`, where `e_μ` is the path idempotent of any standard
tableau of shape `μ`. -/
theorem apply_eq_sum_mul_seminormalCharacter {τ : TypeAHeckeAlgebra K q n →ₗ[K] K}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (t : ∀ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))
    (x : TypeAHeckeAlgebra K q n) :
    τ x = ∑ μ, τ (seminormalPathIdempotent hn ⟨μ, t μ⟩) * seminormalCharacter hn μ x := by
  classical
  obtain ⟨c, hc, hsum⟩ := LinearMap.exists_apply_eq_sum_mul_trace_of_map_mul_comm
    (τ ∘ₗ (seminormalPiEquiv hn).symm.toLinearMap)
    fun x y => by simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul, hτ]
  have hct (μ) : τ (seminormalPathIdempotent hn ⟨μ, t μ⟩) = c μ := by
    rw [← hc μ (t μ), ← seminormalPiEquiv_seminormalPathIdempotent_eq_single hn ⟨μ, t μ⟩]
    simp
  simpa [seminormalCharacter_apply, hct] using hsum (seminormalPiEquiv hn x)

/-! ### Schur elements -/

/-- The **Schur element** `c_μ` of the shape `μ`: the inverse of the canonical trace of a
seminormal path idempotent of shape `μ`. It does not depend on the tableau
(`TauCeti.TypeAHeckeAlgebra.canonicalTrace_seminormalPathIdempotent`), and the canonical trace
is `∑_μ c_μ⁻¹ χ^μ`. -/
noncomputable def schurElement (μ : n.Partition) : K :=
  (canonicalTrace (permCoxeterSystem n)
    (seminormalPathIdempotent hn ⟨μ, StandardYoungTableau.rowSuperstandard _⟩))⁻¹

/-- The canonical trace of a seminormal path idempotent is the inverse of the Schur element of
its shape. -/
@[simp]
theorem canonicalTrace_seminormalPathIdempotent
    (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    canonicalTrace (permCoxeterSystem n) (seminormalPathIdempotent hn t) =
      (schurElement hn t.1)⁻¹ := by
  rw [schurElement, inv_inv, apply_eq_sum_mul_seminormalCharacter hn
    (canonicalTrace_mul_comm (permCoxeterSystem n))
    (fun _ => StandardYoungTableau.rowSuperstandard _) (seminormalPathIdempotent hn t),
    sum_mul_seminormalCharacter_seminormalPathIdempotent]

/-- **The canonical trace in terms of the seminormal characters**: `τ = ∑_μ c_μ⁻¹ χ^μ`. -/
theorem canonicalTrace_eq_sum_inv_schurElement_mul_seminormalCharacter
    (x : TypeAHeckeAlgebra K q n) :
    canonicalTrace (permCoxeterSystem n) x =
      ∑ μ, (schurElement hn μ)⁻¹ * seminormalCharacter hn μ x := by
  simpa only [canonicalTrace_seminormalPathIdempotent] using
    apply_eq_sum_mul_seminormalCharacter hn (canonicalTrace_mul_comm (permCoxeterSystem n))
      (fun _ => StandardYoungTableau.rowSuperstandard _) x

/-- The canonical trace of an element times a central shape idempotent is a single character
term. -/
theorem canonicalTrace_mul_seminormalCentralIdempotent (μ : n.Partition)
    (x : TypeAHeckeAlgebra K q n) :
    canonicalTrace (permCoxeterSystem n) (x * seminormalCentralIdempotent hn μ) =
      (schurElement hn μ)⁻¹ * seminormalCharacter hn μ x := by
  classical
  rw [canonicalTrace_eq_sum_inv_schurElement_mul_seminormalCharacter hn]
  simp

/-- **The Schur elements are nonzero**, by the nondegeneracy of the canonical trace. -/
theorem schurElement_ne_zero (μ : n.Partition) : schurElement hn μ ≠ 0 := by
  classical
  intro h
  let t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ) :=
    ⟨μ, StandardYoungTableau.rowSuperstandard _⟩
  apply seminormalPathIdempotent_ne_zero hn t
  rw [← forall_canonicalTrace_mul_eq_zero_iff (permCoxeterSystem n)]
  intro y
  rw [canonicalTrace_eq_sum_inv_schurElement_mul_seminormalCharacter hn]
  refine Finset.sum_eq_zero fun ν _ => ?_
  by_cases hν : ν = μ
  · subst hν
    rw [h, _root_.inv_zero, zero_mul]
  · rw [seminormalCharacter_seminormalPathIdempotent_mul hn hν, mul_zero]

/-! ### The character expansion of the central idempotents -/

/-- **The PBW coefficients of a central shape idempotent**: the coefficient of `T_w` in `z_μ` is
`c_μ⁻¹ χ^μ(T_(w⁻¹))`. -/
theorem basisTw_repr_seminormalCentralIdempotent (μ : n.Partition)
    (w : Equiv.Perm (Fin n)) :
    (basisTw q (permCoxeterSystem n)).repr (seminormalCentralIdempotent hn μ) w =
      (schurElement hn μ)⁻¹ * seminormalCharacter hn μ (Tw q (permCoxeterSystem n) w⁻¹) := by
  rw [← canonicalTrace_Tw_inv_mul, canonicalTrace_mul_seminormalCentralIdempotent]

/-- **The character expansion of a central shape idempotent**:
`∑_w χ^μ(T_(w⁻¹)) T_w = c_μ z_μ`. -/
theorem sum_seminormalCharacter_Tw_inv_smul_Tw (μ : n.Partition) :
    ∑ w, seminormalCharacter hn μ (Tw q (permCoxeterSystem n) w⁻¹) •
        Tw q (permCoxeterSystem n) w =
      schurElement hn μ • seminormalCentralIdempotent hn μ := by
  conv_rhs => rw [← (basisTw q (permCoxeterSystem n)).sum_repr
    (seminormalCentralIdempotent hn μ)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [basisTw_repr_seminormalCentralIdempotent, coe_basisTw, smul_smul,
    mul_inv_cancel_left₀ (schurElement_ne_zero hn μ)]

open Classical in
/-- **The orthogonality relations** of the seminormal characters:
`∑_w χ^μ(T_w) χ^ν(T_(w⁻¹)) = δ_(μν) c_μ f^μ`. -/
theorem sum_seminormalCharacter_Tw_mul_seminormalCharacter_Tw_inv (μ ν : n.Partition) :
    ∑ w, seminormalCharacter hn μ (Tw q (permCoxeterSystem n) w) *
        seminormalCharacter hn ν (Tw q (permCoxeterSystem n) w⁻¹) =
      if μ = ν then schurElement hn μ * standardCount (YoungDiagram.ofPartition μ) else 0 := by
  have h := congrArg (seminormalCharacter hn μ) (sum_seminormalCharacter_Tw_inv_smul_Tw hn ν)
  simp only [map_sum, map_smul, smul_eq_mul, seminormalCharacter_seminormalCentralIdempotent]
    at h
  simp_rw [mul_comm (seminormalCharacter hn μ _)]
  rw [h]
  split_ifs with hμν
  · subst hμν
    rfl
  · exact mul_zero _

/-! ### Group-algebra parameters -/

/-- At a group-algebra parameter `q = q⁻¹`, `n!` times the canonical trace of a seminormal path
idempotent is the number of standard tableaux of its shape: both are the trace of right
multiplication by the idempotent on the regular representation. -/
theorem factorial_mul_canonicalTrace_seminormalPathIdempotent (hq : q = q⁻¹)
    (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    (n.factorial : K) * canonicalTrace (permCoxeterSystem n) (seminormalPathIdempotent hn t) =
      standardCount (YoungDiagram.ofPartition t.1) := by
  set e := seminormalPathIdempotent hn t
  let G := groupAlgebraEquiv (permCoxeterSystem n) hq
  have hidem : IsIdempotentElem (LinearMap.mulRight K e) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← LinearMap.mulRight_mul,
      ((completeOrthogonalIdempotents_seminormalPathIdempotent hn).idem t).eq]
  have hrange : LinearMap.range (LinearMap.mulRight K e) =
      (Ideal.span {e}).restrictScalars K := by
    ext x
    simp [Ideal.mem_span_singleton', eq_comm]
  have hreg : LinearMap.trace K _ (LinearMap.mulRight K e) =
      (n.factorial : K) * canonicalTrace (permCoxeterSystem n) e := by
    rw [← LinearMap.trace_conj' _ G.toLinearEquiv, AlgEquiv.linearEquivConj_mulRight,
      MonoidAlgebra.trace_mulRight, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin,
      canonicalTrace_apply, CoxeterSystem.basisTw_repr_eq_coeff_groupAlgebraEquiv _ hq]
  rw [← hreg, LinearMap.trace_eq_finrank_range_of_isIdempotentElem hidem, hrange,
    ← finrank_span_singleton_seminormalPathIdempotent hn t,
    (((Ideal.span {e}).restrictScalarsEquiv K).restrictScalars K).finrank_eq]

/-- At a group-algebra parameter `q = q⁻¹` the criterion says that `n!` is nonzero. -/
private theorem factorial_ne_zero_of_eq_inv
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) (hq : q = q⁻¹) :
    (n.factorial : K) ≠ 0 := by
  refine factorial_ne_zero_of_additiveContent_ne_zero ?_ hn
  have h := congrArg (fun u : Kˣ => (u : K) * q) hq
  simpa [sq] using h

/-- **The Schur elements at a group-algebra parameter**: when `q = q⁻¹`, `c_μ = n! / f^μ`. -/
theorem schurElement_of_eq_inv (hq : q = q⁻¹) (μ : n.Partition) :
    schurElement hn μ = n.factorial / standardCount (YoungDiagram.ofPartition μ) := by
  have h := factorial_mul_canonicalTrace_seminormalPathIdempotent hn hq
    ⟨μ, StandardYoungTableau.rowSuperstandard _⟩
  rw [canonicalTrace_seminormalPathIdempotent] at h
  rw [← h, div_mul_eq_div_div, div_self (factorial_ne_zero_of_eq_inv hn hq), one_div, inv_inv]

/-- **The central idempotents at a group-algebra parameter**: when `q = q⁻¹`, the coefficient
of `T_w` in `z_μ` is `(f^μ / n!) χ^μ(T_(w⁻¹))`. -/
theorem basisTw_repr_seminormalCentralIdempotent_of_eq_inv (hq : q = q⁻¹) (μ : n.Partition)
    (w : Equiv.Perm (Fin n)) :
    (basisTw q (permCoxeterSystem n)).repr (seminormalCentralIdempotent hn μ) w =
      standardCount (YoungDiagram.ofPartition μ) / n.factorial *
        seminormalCharacter hn μ (Tw q (permCoxeterSystem n) w⁻¹) := by
  rw [basisTw_repr_seminormalCentralIdempotent, schurElement_of_eq_inv hn hq, inv_div]

/-- At a group-algebra parameter in characteristic zero, the image of a central shape idempotent
on a finite-dimensional module whose character is a sum of seminormal block characters over a
finite set of shapes has dimension the number of standard tableaux of the shape if it occurs in
the set, and zero otherwise. -/
theorem finrank_range_seminormalCentralIdempotent_of_character_eq_sum [CharZero K] {W : Type*}
    [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) (hq : q = q⁻¹)
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (φ : TypeAHeckeAlgebra K q n →ₐ[K] Module.End K V) (s : Finset n.Partition)
    (h : (groupRepresentationEquiv cs hq φ).character =
      ∑ μ ∈ s, (groupRepresentationEquiv cs hq (seminormalBlockRep
        (additiveContent_sq_ne_zero_of_eq_inv hq) μ)).character)
    (Λ : n.Partition) :
    Module.finrank K (LinearMap.range (φ (seminormalCentralIdempotent
        (additiveContent_sq_ne_zero_of_eq_inv hq) Λ))) =
      if Λ ∈ s then standardCount (YoungDiagram.ofPartition Λ) else 0 := by
  set hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0 :=
    additiveContent_sq_ne_zero_of_eq_inv hq
  have hP : IsIdempotentElem (φ (seminormalCentralIdempotent hn Λ)) :=
    ((completeOrthogonalIdempotents_seminormalCentralIdempotent hn).idem Λ).map φ
  apply Nat.cast_injective (R := K)
  rw [← (LinearMap.IsIdempotentElem.isProj_range _ hP).trace,
    trace_eq_sum_trace_of_character_eq_sum cs s hq φ _ h]
  simp_rw [trace_seminormalBlockRep, seminormalCharacter_seminormalCentralIdempotent,
    Finset.sum_ite_eq']
  split_ifs <;> simp

end TauCeti.TypeAHeckeAlgebra
