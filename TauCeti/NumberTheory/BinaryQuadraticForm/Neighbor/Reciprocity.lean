/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.Neighbor.Basic
import TauCeti.GroupTheory.Index.Pointwise
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Reciprocity of determinant-`p` neighbors

Let `p` be prime, `Γ ≤ SL(2, ℤ)`, `g = diag(p, 1)` and `Δ = Γ g Γ`. The neighbors
`TauCeti.BinaryQuadraticForm.neighbors p Γ Q` of an integral binary quadratic form `Q` are the
`Γ`-classes of the integral transforms `M⁻¹ · Q`, one for each left coset `M Γ ⊆ Δ`. The
**reverse** double coset is `Δ^∨ = {p M⁻¹ : M ∈ Δ} = Γ g' Γ` for `g' = p g⁻¹ = diag(1, p)`. Its
neighbors `TauCeti.BinaryQuadraticForm.reverseNeighbors p Γ P` are the classes of the integral
transforms `M'⁻¹ · P`, one for each left coset `M' Γ ⊆ Δ^∨`.

Since `g' = S g S⁻¹` for `S = [[0, -1], [1, 0]]`, the reverse double coset of `Γ` is the
`S`-conjugate of the forward double coset of `Γ' = S⁻¹ Γ S`: `M' ↦ S⁻¹ M' S` matches the left
cosets of `Γ g' Γ` with those of `Γ' g Γ'`, and `M'⁻¹ · P = S · (M⁻¹ · (S⁻¹ · P))` for
`M = S⁻¹ M' S`. So the reverse neighbors of `P` at level `Γ` are the `S`-transports of the forward
neighbors of `S⁻¹ · P` at level `Γ'`, and their number is the forward count: the tame indices
`[H : H ∩ g H g⁻¹]` and `[H : H ∩ g' H g'⁻¹]` of the finite reduction `H` of `Γ` agree.

**Oriented reciprocity** says that `[P]` is a neighbor of `[Q]` exactly when `[Q]` is a reverse
neighbor of `[P]`: if `P = M⁻¹ · Q` with `M ∈ Δ`, then `Q = M · P = (p M⁻¹)⁻¹ · P`, because the
normalized action of the scalar `p I₂` is trivial
(`TauCeti.BinaryQuadraticForm.normalizedAction_scalar`). When `diag(1, p) ∈ Δ`, the two double
cosets coincide and the neighbor relation is symmetric. This holds at full level and for `Γ₀(N)`
with `p ∤ N`. The two double cosets differ in general: at `Γ(5)` and `p = 3` every element of `Δ`
reduces to `diag(3, 1)` modulo `5`, so every neighbor of `x²` is congruent to `2 x²` modulo `5`,
and every neighbor of such a neighbor to `4 x²`, never to `x²`. No inverse of a determinant-`p`
coefficient map is involved: reciprocity concerns occurrences of classes, not coefficients.

## Main definitions

* `TauCeti.BinaryQuadraticForm.reverseNeighbors p Γ P`: the multiset of `Γ`-classes of the
  integral transforms of `P` by the left cosets of `Γ diag(1, p) Γ`.

## Main results

* `TauCeti.BinaryQuadraticForm.mk_mem_reverseNeighbors_iff`: `[Q]` is a reverse neighbor of `P`
  exactly when `Q = (γ g' δ)⁻¹ · P` for some `γ, δ ∈ Γ`.
* `TauCeti.BinaryQuadraticForm.mk_mem_reverseNeighbors_iff_mk_mem_neighbors`: **oriented
  reciprocity**, `[Q] ∈ ℱ_{Δ^∨}([P])` if and only if `[P] ∈ ℱ_Δ([Q])`.
* `TauCeti.BinaryQuadraticForm.mk_mem_neighbors_comm`: when `diag(1, p) ∈ Γ diag(p, 1) Γ`, the
  neighbor relation is symmetric; `TauCeti.BinaryQuadraticForm.mk_mem_neighbors_top_comm` and
  `TauCeti.BinaryQuadraticForm.mk_mem_neighbors_Gamma0_comm` are the cases `Γ = SL(2, ℤ)` and
  `Γ = Γ₀(N)`, `p ∤ N`.
* `TauCeti.BinaryQuadraticForm.card_reverseNeighbors_of_isPPrimitive`,
  `TauCeti.BinaryQuadraticForm.card_reverseNeighbors_of_not_isPPrimitive`: the reverse neighbors
  are as many as the forward ones, `e (1 + (disc P / p))` and `e (p + 1)`, with the same tame
  index `e`.

## References

* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020), §8.7, Lemma 8.20 and its proof (internal pagination
  p. 72), the symmetry of the neighbor relation at full level.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup
open scoped MatrixGroups Pointwise

namespace TauCeti.BinaryQuadraticForm

variable {p : ℕ} [hp : Fact p.Prime] {Γ : Subgroup SL(2, ℤ)}

/-! ### The reverse double coset -/

section Matrices

/-- `diag(1, u) = u diag(u, 1)⁻¹`; for `u = p` this says that the reverse double coset
`Γ diag(1, p) Γ` is `{p M⁻¹ : M ∈ Γ diag(p, 1) Γ}`. -/
private theorem diagonal_one_eq_scalar_mul_inv {R : Type*} [CommRing R] (u : Rˣ) :
    GeneralLinearGroup.diagonal ![1, u] =
      GeneralLinearGroup.scalar (Fin 2) u * (GeneralLinearGroup.diagonal ![u, 1])⁻¹ := by
  rw [TauCeti.scalar_mul_inv_diagGL]
  congr 1
  funext i
  fin_cases i <;> simp

/-- A conjugate of a scalar matrix acts trivially on binary quadratic forms. -/
private theorem normalizedAction_mul_scalar_mul_inv (R : BinaryQuadraticForm ℚ) (x : GL (Fin 2) ℚ)
    (u : ℚˣ) : R.normalizedAction (x * GeneralLinearGroup.scalar (Fin 2) u * x⁻¹) = R := by
  rw [← GeneralLinearGroup.scalar_commute, mul_inv_cancel_right, normalizedAction_scalar]

/-- Transforming by `(γ g δ)⁻¹` and then by `(δ⁻¹ g' γ⁻¹)⁻¹`, for `g = diag(p, 1)` and
`g' = diag(1, p)`, is the identity on forms over `ℚ`: the composite is `γ (g g')⁻¹ γ⁻¹`, a
conjugate of the scalar `p⁻¹`. -/
private theorem normalizedAction_reverse_mul_forward (R : BinaryQuadraticForm ℚ) (γ δ : SL(2, ℤ)) :
    R.normalizedAction ((mapGL ℚ δ⁻¹ * GeneralLinearGroup.diagonal
        ![1, Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)] * mapGL ℚ γ⁻¹)⁻¹ *
      (mapGL ℚ γ * GeneralLinearGroup.diagonal
        ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero), 1] * mapGL ℚ δ)⁻¹) = R := by
  rw [show (mapGL ℚ δ⁻¹ * GeneralLinearGroup.diagonal
        ![1, Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)] * mapGL ℚ γ⁻¹)⁻¹ *
      (mapGL ℚ γ * GeneralLinearGroup.diagonal
        ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero), 1] * mapGL ℚ δ)⁻¹ =
      mapGL ℚ γ * (GeneralLinearGroup.diagonal
          ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero), 1] *
        GeneralLinearGroup.diagonal
          ![1, Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)])⁻¹ * (mapGL ℚ γ)⁻¹ by
    simp only [map_inv]; group,
    diagonal_one_eq_scalar_mul_inv, ← mul_assoc, ← GeneralLinearGroup.scalar_commute,
    mul_inv_cancel_right, ← map_inv, normalizedAction_mul_scalar_mul_inv]

/-- Transforming by `(γ g' δ)⁻¹` and then by `(δ⁻¹ g γ⁻¹)⁻¹`, for `g = diag(p, 1)` and
`g' = diag(1, p)`, is the identity on forms over `ℚ`: the composite is `γ (g' g)⁻¹ γ⁻¹`, a
conjugate of the scalar `p⁻¹`. -/
private theorem normalizedAction_forward_mul_reverse (R : BinaryQuadraticForm ℚ) (γ δ : SL(2, ℤ)) :
    R.normalizedAction ((mapGL ℚ δ⁻¹ * GeneralLinearGroup.diagonal
        ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero), 1] * mapGL ℚ γ⁻¹)⁻¹ *
      (mapGL ℚ γ * GeneralLinearGroup.diagonal
        ![1, Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)] * mapGL ℚ δ)⁻¹) = R := by
  rw [show (mapGL ℚ δ⁻¹ * GeneralLinearGroup.diagonal
        ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero), 1] * mapGL ℚ γ⁻¹)⁻¹ *
      (mapGL ℚ γ * GeneralLinearGroup.diagonal
        ![1, Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)] * mapGL ℚ δ)⁻¹ =
      mapGL ℚ γ * (GeneralLinearGroup.diagonal
          ![1, Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)] *
        GeneralLinearGroup.diagonal
          ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero), 1])⁻¹ * (mapGL ℚ γ)⁻¹ by
    simp only [map_inv]; group,
    diagonal_one_eq_scalar_mul_inv, inv_mul_cancel_right, ← map_inv,
    normalizedAction_mul_scalar_mul_inv]

end Matrices

/-! ### The reverse neighbors -/

section Reverse

/-- An element lies in `S⁻¹ Γ S` exactly when its conjugate by `S` lies in `Γ`. -/
private theorem mem_toConjAct_S_inv_smul_iff {γ : SL(2, ℤ)} :
    γ ∈ ConjAct.toConjAct S⁻¹ • Γ ↔ S * γ * S⁻¹ ∈ Γ := by
  simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def]

/-- Changing variables by `S` carries `S⁻¹ Γ S`-equivalent forms to `Γ`-equivalent forms. -/
private theorem normalizedOrbitRel_normalizedAction_S {X Y : BinaryQuadraticForm ℤ}
    (h : normalizedOrbitRel (ConjAct.toConjAct S⁻¹ • Γ) X Y) :
    normalizedOrbitRel Γ (X.normalizedAction (S : GL (Fin 2) ℤ))
      (Y.normalizedAction (S : GL (Fin 2) ℤ)) := by
  obtain ⟨γ, hγ, rfl⟩ := normalizedOrbitRel_iff.mp h
  refine normalizedOrbitRel_iff.mpr ⟨S * γ * S⁻¹, mem_toConjAct_S_inv_smul_iff.mp hγ, ?_⟩
  rw [← normalizedAction_mul, ← normalizedAction_mul, ← map_mul, ← map_mul]
  congr 2
  group

variable (p Γ) in
/-- **The reverse neighbors of a binary quadratic form.** For `g' = diag(1, p)`, the multiset of
`Γ`-classes of the integral forms `M'⁻¹ · P`, one for each left coset `M' Γ` of the reverse double
coset `Γ g' Γ = {p M⁻¹ : M ∈ Γ diag(p, 1) Γ}` for which `M'⁻¹ · P` is integral. As
`g' = S diag(p, 1) S⁻¹`, it is computed as the image under `X ↦ S · X` of the neighbors of
`S⁻¹ · P` at level `S⁻¹ Γ S`: conjugation by `S` matches the left cosets of
`(S⁻¹ Γ S) diag(p, 1) (S⁻¹ Γ S)` with those of `Γ g' Γ`, and the finiteness assumption is that
there are finitely many of them. A class is counted once for every coset producing it. Membership
is characterized by `TauCeti.BinaryQuadraticForm.mk_mem_reverseNeighbors_iff`. -/
noncomputable def reverseNeighbors
    [(diagConjSubgroup p (ConjAct.toConjAct S⁻¹ • Γ)).IsFiniteRelIndex
      (ConjAct.toConjAct S⁻¹ • Γ)] (P : BinaryQuadraticForm ℤ) :
    Multiset (Quotient (normalizedOrbitRel Γ)) :=
  ((P.normalizedAction ((S⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℤ)).neighbors p
      (ConjAct.toConjAct S⁻¹ • Γ)).map
    (Quotient.map (fun X ↦ X.normalizedAction (S : GL (Fin 2) ℤ))
      fun _ _ ↦ normalizedOrbitRel_normalizedAction_S)

variable [(diagConjSubgroup p (ConjAct.toConjAct S⁻¹ • Γ)).IsFiniteRelIndex
  (ConjAct.toConjAct S⁻¹ • Γ)] {P Q : BinaryQuadraticForm ℤ}

/-- **Membership in the reverse neighbors.** The class of `Q` is a reverse neighbor of `P`
exactly when, over `ℚ`, `Q = (γ g' δ)⁻¹ · P` for some `γ, δ ∈ Γ` and `g' = diag(1, p)`, that is,
when `Q` is the inverse transform of `P` by an element of the reverse double coset `Γ g' Γ`. -/
theorem mk_mem_reverseNeighbors_iff :
    Quotient.mk _ Q ∈ P.reverseNeighbors p Γ ↔
      ∃ γ ∈ Γ, ∃ δ ∈ Γ, Q.map (Int.castRingHom ℚ) =
        (P.map (Int.castRingHom ℚ)).normalizedAction
          (mapGL ℚ γ * GeneralLinearGroup.diagonal
            ![1, Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)] * mapGL ℚ δ)⁻¹ := by
  have hS := mapGL_S_mul_diagonal_mul_inv (R := ℚ)
    (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)) 1
  rw [reverseNeighbors, Multiset.mem_map]
  constructor
  · rintro ⟨x, hx, hxQ⟩
    induction x using Quotient.inductionOn with | h X => ?_
    obtain ⟨γ, hγ, δ, hδ, hX⟩ := mk_mem_neighbors_iff.mp hx
    obtain ⟨η, hη, hηQ⟩ := normalizedOrbitRel_iff.mp (Quotient.exact hxQ)
    refine ⟨S * γ * S⁻¹, mem_toConjAct_S_inv_smul_iff.mp hγ, S * δ * S⁻¹ * η⁻¹,
      Γ.mul_mem (mem_toConjAct_S_inv_smul_iff.mp hδ) (Γ.inv_mem hη), ?_⟩
    -- over `ℚ`, `Q = η S · X` and `X = (γ g δ)⁻¹ S⁻¹ · P`
    rw [← hηQ, map_intCast_normalizedAction_coe_specialLinearGroup,
      map_intCast_normalizedAction_coe_specialLinearGroup, hX,
      map_intCast_normalizedAction_coe_specialLinearGroup, ← normalizedAction_mul,
      ← normalizedAction_mul, ← normalizedAction_mul, ← hS]
    congr 1
    simp only [map_mul, map_inv]
    group
  · rintro ⟨γ, hγ, δ, hδ, hQ⟩
    refine ⟨Quotient.mk _ (Q.normalizedAction ((S⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℤ)),
      mk_mem_neighbors_iff.mpr ⟨S⁻¹ * γ * S, ?_, S⁻¹ * δ * S, ?_, ?_⟩, ?_⟩
    · rw [mem_toConjAct_S_inv_smul_iff]
      simpa [mul_assoc] using hγ
    · rw [mem_toConjAct_S_inv_smul_iff]
      simpa [mul_assoc] using hδ
    · -- over `ℚ`, `S⁻¹ · Q = (S⁻¹ γ S g S⁻¹ δ S)⁻¹ · (S⁻¹ · P)`
      rw [map_intCast_normalizedAction_coe_specialLinearGroup,
        map_intCast_normalizedAction_coe_specialLinearGroup, hQ, ← normalizedAction_mul,
        ← normalizedAction_mul, ← hS]
      congr 1
      simp only [map_mul, map_inv]
      group
    · -- `S · (S⁻¹ · Q) = Q`
      rw [Quotient.map_mk, map_inv, normalizedAction_inv_normalizedAction]

/-- A class among the reverse neighbors of `P` has the discriminant of `P`. -/
theorem discrim_eq_of_mk_mem_reverseNeighbors (hQ : Quotient.mk _ Q ∈ P.reverseNeighbors p Γ) :
    Q.discrim = P.discrim := by
  obtain ⟨γ, -, δ, -, hQ⟩ := mk_mem_reverseNeighbors_iff.mp hQ
  apply (Int.castRingHom ℚ).injective_int
  rw [← discrim_map, hQ, discrim_normalizedAction, discrim_map]

/-- **The reverse neighbors only depend on the class of `P`.** `Γ`-equivalent forms have the same
multiset of reverse neighbors. -/
theorem reverseNeighbors_eq_of_normalizedOrbitRel {P' : BinaryQuadraticForm ℤ}
    (h : normalizedOrbitRel Γ P P') : P.reverseNeighbors p Γ = P'.reverseNeighbors p Γ := by
  obtain ⟨δ, hδ, rfl⟩ := normalizedOrbitRel_iff.mp h
  rw [reverseNeighbors, reverseNeighbors, neighbors_eq_of_normalizedOrbitRel]
  -- `S⁻¹ · (δ · P) = (S⁻¹ δ S) · (S⁻¹ · P)`, with `S⁻¹ δ S ∈ S⁻¹ Γ S`
  refine normalizedOrbitRel_iff.mpr ⟨S⁻¹ * δ * S, ?_, ?_⟩
  · rw [mem_toConjAct_S_inv_smul_iff]
    simpa [mul_assoc] using hδ
  · rw [← normalizedAction_mul, ← normalizedAction_mul, ← map_mul, ← map_mul]
    congr 2
    group

end Reverse

/-! ### Oriented reciprocity -/

section Reciprocity

variable [(diagConjSubgroup p Γ).IsFiniteRelIndex Γ] {P Q : BinaryQuadraticForm ℤ}

/-- **Oriented reciprocity of neighbors** (Calegari–Geraghty, Lemma 8.20). The class of `Q` is a
reverse neighbor of `P`, for the double coset `Γ diag(1, p) Γ`, exactly when the class of `P` is a
neighbor of `Q`, for `Γ diag(p, 1) Γ`. If `P = M⁻¹ · Q`, then `Q = (p M⁻¹)⁻¹ · P`. -/
theorem mk_mem_reverseNeighbors_iff_mk_mem_neighbors
    [(diagConjSubgroup p (ConjAct.toConjAct S⁻¹ • Γ)).IsFiniteRelIndex
      (ConjAct.toConjAct S⁻¹ • Γ)] :
    Quotient.mk _ Q ∈ P.reverseNeighbors p Γ ↔ Quotient.mk _ P ∈ Q.neighbors p Γ := by
  rw [mk_mem_reverseNeighbors_iff, mk_mem_neighbors_iff]
  constructor
  · rintro ⟨γ, hγ, δ, hδ, hQ⟩
    refine ⟨δ⁻¹, Γ.inv_mem hδ, γ⁻¹, Γ.inv_mem hγ, ?_⟩
    rw [hQ, ← normalizedAction_mul, normalizedAction_forward_mul_reverse]
  · rintro ⟨γ, hγ, δ, hδ, hP⟩
    refine ⟨δ⁻¹, Γ.inv_mem hδ, γ⁻¹, Γ.inv_mem hγ, ?_⟩
    rw [hP, ← normalizedAction_mul, normalizedAction_reverse_mul_forward]

/-- **Symmetry of the neighbor relation for a self-dual double coset.** If `diag(1, p)` lies in
`Γ diag(p, 1) Γ`, so that the forward and reverse double cosets coincide, then the class of `P` is
a neighbor of `Q` exactly when the class of `Q` is a neighbor of `P`. -/
theorem mk_mem_neighbors_comm
    (hΓ : ∃ γ ∈ Γ, ∃ δ ∈ Γ, mapGL ℚ γ * GeneralLinearGroup.diagonal
      ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero), 1] * mapGL ℚ δ =
        GeneralLinearGroup.diagonal ![1, Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)]) :
    Quotient.mk _ P ∈ Q.neighbors p Γ ↔ Quotient.mk _ Q ∈ P.neighbors p Γ := by
  obtain ⟨γ₀, hγ₀, δ₀, hδ₀, h₀⟩ := hΓ
  -- if `P = (γ g δ)⁻¹ · Q`, then `Q = (δ⁻¹ g' γ⁻¹)⁻¹ · P = (δ⁻¹ γ₀ g δ₀ γ⁻¹)⁻¹ · P`
  have key {P Q : BinaryQuadraticForm ℤ} :
      Quotient.mk _ P ∈ Q.neighbors p Γ → Quotient.mk _ Q ∈ P.neighbors p Γ := by
    rw [mk_mem_neighbors_iff, mk_mem_neighbors_iff]
    rintro ⟨γ, hγ, δ, hδ, hP⟩
    refine ⟨δ⁻¹ * γ₀, Γ.mul_mem (Γ.inv_mem hδ) hγ₀, δ₀ * γ⁻¹, Γ.mul_mem hδ₀ (Γ.inv_mem hγ), ?_⟩
    have h : mapGL ℚ (δ⁻¹ * γ₀) * GeneralLinearGroup.diagonal
        ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero), 1] * mapGL ℚ (δ₀ * γ⁻¹) =
        mapGL ℚ δ⁻¹ * GeneralLinearGroup.diagonal
          ![1, Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)] * mapGL ℚ γ⁻¹ := by
      rw [← h₀, map_mul, map_mul]
      group
    rw [hP, h, ← normalizedAction_mul, normalizedAction_reverse_mul_forward]
  exact ⟨key, key⟩

/-- **Symmetry of the neighbor relation at full level** (Calegari–Geraghty, Lemma 8.20). For
`Γ = SL(2, ℤ)`, the class of `P` is a neighbor of `Q` exactly when the class of `Q` is a neighbor
of `P`: `S diag(p, 1) S⁻¹ = diag(1, p)` with `S ∈ SL(2, ℤ)`. -/
theorem mk_mem_neighbors_top_comm :
    Quotient.mk _ P ∈ Q.neighbors p ⊤ ↔ Quotient.mk _ Q ∈ P.neighbors p ⊤ := by
  refine mk_mem_neighbors_comm ⟨S, trivial, S⁻¹, trivial, ?_⟩
  simpa [map_inv] using mapGL_S_mul_diagonal_mul_inv (R := ℚ)
    (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)) 1

/-- **Symmetry of the neighbor relation at level `Γ₀(N)`.** For `p ∤ N`, the class of `P` is a
neighbor of `Q` for `Γ₀(N)` exactly when the class of `Q` is a neighbor of `P`. Writing
`a p - b N = 1`, `diag(1, p) = [[1, -b], [-N, p a]] diag(p, 1) [[a, b], [N, p]]` with both outer
factors in `Γ₀(N)`, although `S ∉ Γ₀(N)` for `N > 1`. -/
theorem mk_mem_neighbors_Gamma0_comm {N : ℕ} [NeZero N] (hpN : p.Coprime N) :
    Quotient.mk _ P ∈ Q.neighbors p (Gamma0 N) ↔ Quotient.mk _ Q ∈ P.neighbors p (Gamma0 N) := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * p - b * N = 1 := by
    refine ⟨Int.gcdA p N, -Int.gcdB p N, ?_⟩
    have h := Int.gcd_eq_gcd_ab (p : ℤ) N
    rw [Int.gcd_natCast_natCast, hpN, Nat.cast_one] at h
    linear_combination -h
  let γ₀ : SL(2, ℤ) := ⟨!![1, -b; -(N : ℤ), p * a], by
    rw [det_fin_two_of]; linear_combination hab⟩
  let δ₀ : SL(2, ℤ) := ⟨!![a, b; (N : ℤ), p], by
    rw [det_fin_two_of]; linear_combination hab⟩
  refine mk_mem_neighbors_comm ⟨γ₀, ?_, δ₀, ?_, ?_⟩
  · rw [Gamma0_mem]
    simp [γ₀]
  · rw [Gamma0_mem]
    simp [δ₀]
  · have habQ : (a : ℚ) * p - b * N = 1 := by exact_mod_cast hab
    apply Units.ext
    rw [coe_mapGL_mul_diagonal_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [γ₀, δ₀, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.diagonal_apply]
    · linear_combination habQ
    · ring
    · ring
    · linear_combination (p : ℚ) * habQ

end Reciprocity

/-! ### The number of reverse neighbors -/

section Card

variable {N : ℕ}

/-- If `Γ(N) ≤ Γ`, then `Γ(N) ≤ S⁻¹ Γ S`, as `Γ(N)` is normal in `SL(2, ℤ)`. -/
private theorem Gamma_le_toConjAct_S_inv_smul (hΓ : Gamma N ≤ Γ) :
    Gamma N ≤ ConjAct.toConjAct S⁻¹ • Γ := fun γ hγ ↦
  mem_toConjAct_S_inv_smul_iff.mpr (hΓ ((Gamma_normal N).conj_mem γ hγ S))

/-- Conjugating the tame group by a scalar matrix changes nothing. -/
private theorem toConjAct_scalar_mul_smul {R : Type*} [CommRing R] (u : Rˣ) (x : GL (Fin 2) R)
    (K : Subgroup (GL (Fin 2) R)) :
    ConjAct.toConjAct (GeneralLinearGroup.scalar (Fin 2) u * x) • K =
      ConjAct.toConjAct x • K := by
  rw [map_mul, mul_smul]
  ext y
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem (a := ConjAct.toConjAct _), ← map_inv,
    ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv]
  rw [mul_assoc _ y, ← GeneralLinearGroup.scalar_commute, ← mul_assoc _ _ y, ← map_mul,
    inv_mul_cancel, map_one, one_mul]

/-- **The reverse tame index is the forward one.** For `p ∤ N`, the tame index
`[H' : H' ∩ g H' g⁻¹]` of the reduction `H'` of `S⁻¹ Γ S` modulo `N` equals the tame index
`[H : H ∩ g H g⁻¹]` of the reduction `H` of `Γ`, for `g = diag(p, 1)`. Indeed `H' = s⁻¹ H s` for
the reduction `s` of `S`, the first index is `[H : H ∩ g' H g'⁻¹]` for `g' = s g s⁻¹ = diag(1, p)`,
`g' H g'⁻¹ = g⁻¹ H g` since `g' = p g⁻¹`, and `H` is finite. -/
private theorem relIndex_conj_diag_toConjAct_S_inv_smul (hpN : p.Coprime N) :
    (ConjAct.toConjAct (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1]) •
        ((ConjAct.toConjAct S⁻¹ • Γ).map
          (SpecialLinearGroup.map (Int.castRingHom (ZMod N)))).map toGL).relIndex
      (((ConjAct.toConjAct S⁻¹ • Γ).map
        (SpecialLinearGroup.map (Int.castRingHom (ZMod N)))).map toGL) =
    (ConjAct.toConjAct (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1]) •
        (Γ.map (SpecialLinearGroup.map (Int.castRingHom (ZMod N)))).map toGL).relIndex
      ((Γ.map (SpecialLinearGroup.map (Int.castRingHom (ZMod N)))).map toGL) := by
  have : NeZero N := ⟨by rintro rfl; exact hp.out.ne_one (Nat.coprime_zero_right p |>.mp hpN)⟩
  set φ : SL(2, ℤ) →* SL(2, ZMod N) := SpecialLinearGroup.map (Int.castRingHom (ZMod N))
  set H := (Γ.map φ).map toGL
  set s : GL (Fin 2) (ZMod N) := toGL (φ S)
  set u := ZMod.unitOfCoprime p hpN
  set g := GeneralLinearGroup.diagonal ![u, 1]
  -- the reduction of `S⁻¹ Γ S` is `s⁻¹ H s`
  have hH : ((ConjAct.toConjAct S⁻¹ • Γ).map φ).map toGL = ConjAct.toConjAct s⁻¹ • H := by
    ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.smul_def,
      ConjAct.ofConjAct_toConjAct]
    simp only [H, Subgroup.mem_map]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨S * z * S⁻¹, mem_toConjAct_S_inv_smul_iff.mp hz, rfl⟩, by simp [s]⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, hzx⟩
      refine ⟨_, ⟨S⁻¹ * z * S, ?_, rfl⟩, ?_⟩
      · rw [mem_toConjAct_S_inv_smul_iff]
        simpa [mul_assoc] using hz
      · rw [map_mul, map_mul, map_mul, map_mul, hzx]
        simp [s, mul_assoc]
  -- `s g s⁻¹ = diag(1, p) = p g⁻¹`, and scalars act trivially
  have hg : ConjAct.toConjAct g • ConjAct.toConjAct s⁻¹ • H =
      ConjAct.toConjAct s⁻¹ • ConjAct.toConjAct g⁻¹ • H := by
    have hsg : s * g * s⁻¹ = GeneralLinearGroup.diagonal ![1, u] := by
      have h := mapGL_S_mul_diagonal_mul_inv (R := ZMod N) u 1
      rwa [mapGL, MonoidHom.comp_apply, algebraMap_int_eq] at h
    rw [smul_smul, smul_smul, ← map_mul, ← map_mul,
      show g * s⁻¹ = s⁻¹ * (s * g * s⁻¹) by group, hsg, diagonal_one_eq_scalar_mul_inv,
      ← mul_assoc, ← GeneralLinearGroup.scalar_commute, mul_assoc, toConjAct_scalar_mul_smul]
  rw [hH, hg, Subgroup.relIndex_pointwise_smul, map_inv ConjAct.toConjAct g,
    Subgroup.relIndex_inv_smul_eq_relIndex_smul]

variable [(diagConjSubgroup p (ConjAct.toConjAct S⁻¹ • Γ)).IsFiniteRelIndex
  (ConjAct.toConjAct S⁻¹ • Γ)] {P : BinaryQuadraticForm ℤ}

/-- **The number of reverse neighbors of a `p`-primitive form.** Let `p` be an odd prime, `N`
prime to `p` and `Γ(N) ≤ Γ`. A `p`-primitive integral form `P` has `e (1 + (disc P / p))` reverse
neighbors, counted with multiplicity, where `e = [H : H ∩ g H g⁻¹]` is the same tame index as for
the forward neighbors (`TauCeti.BinaryQuadraticForm.card_neighbors_of_isPPrimitive`), `H` is the
image of `Γ` in `GL(2, ℤ/N)` and `g = diag(p, 1)`. -/
theorem card_reverseNeighbors_of_isPPrimitive (hp2 : p ≠ 2) (hpN : p.Coprime N)
    (hΓ : Gamma N ≤ Γ) (hP : P.IsPPrimitive p) :
    (Multiset.card (P.reverseNeighbors p Γ) : ℤ) =
      (ConjAct.toConjAct (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1]) •
          (Γ.map (SpecialLinearGroup.map (Int.castRingHom (ZMod N)))).map toGL).relIndex
        ((Γ.map (SpecialLinearGroup.map (Int.castRingHom (ZMod N)))).map toGL) *
      (legendreSym p P.discrim + 1) := by
  rw [reverseNeighbors, Multiset.card_map,
    card_neighbors_of_isPPrimitive hp2 hpN (Gamma_le_toConjAct_S_inv_smul hΓ)
      (isPPrimitive_normalizedAction_iff.mpr hP),
    relIndex_conj_diag_toConjAct_S_inv_smul, discrim_normalizedAction]

/-- **The number of reverse neighbors of a form divisible by `p`.** Let `p` be prime, `N` prime to
`p` and `Γ(N) ≤ Γ`. If `p` divides `P`, every one of the `e (p + 1)` left cosets of
`Γ diag(1, p) Γ` contributes a reverse neighbor, where `e = [H : H ∩ g H g⁻¹]` is the tame index
of the image `H` of `Γ` in `GL(2, ℤ/N)` and `g = diag(p, 1)`. -/
theorem card_reverseNeighbors_of_not_isPPrimitive (hpN : p.Coprime N) (hΓ : Gamma N ≤ Γ)
    (hP : ¬ P.IsPPrimitive p) :
    Multiset.card (P.reverseNeighbors p Γ) =
      (ConjAct.toConjAct (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1]) •
          (Γ.map (SpecialLinearGroup.map (Int.castRingHom (ZMod N)))).map toGL).relIndex
        ((Γ.map (SpecialLinearGroup.map (Int.castRingHom (ZMod N)))).map toGL) * (p + 1) := by
  rw [reverseNeighbors, Multiset.card_map,
    card_neighbors_of_not_isPPrimitive hpN (Gamma_le_toConjAct_S_inv_smul hΓ)
      (isPPrimitive_normalizedAction_iff.not.mpr hP),
    relIndex_conj_diag_toConjAct_S_inv_smul]

end Card

end TauCeti.BinaryQuadraticForm
