/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.NormalizedAction.Integrality
public import TauCeti.NumberTheory.BinaryQuadraticForm.ProjectiveZeros.Card
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.DiagonalConjIndex
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# The determinant-`p` neighbors of an integral binary quadratic form

Let `p` be prime, `Γ ≤ SL(2, ℤ)` and `g = diag(p, 1)`. Each left coset `M Γ` of the double coset
`Γ g Γ` in `GL(2, ℚ)` has an integral representative `M = γ g` of determinant `p`, and for an
integral binary quadratic form `Q` its normalized inverse transform `M⁻¹ · Q` is integral exactly
when `Q` vanishes modulo `p` at the point of `ℙ¹(𝔽_p)` labelling the coset
(`TauCeti.BinaryQuadraticForm.exists_map_eq_normalizedAction_inv_iff`). The **neighbors** of `Q`
are the `Γ`-classes of these integral transforms, one for each contributing coset: the multiset
`TauCeti.BinaryQuadraticForm.neighbors p Γ Q` counts each contributing coset once, also when
different cosets give the same class. Its occurrences are labelled by the contributing cosets
`TauCeti.BinaryQuadraticForm.neighborCosets p Γ Q` together with the integral form
`TauCeti.BinaryQuadraticForm.neighborForm` of the chosen representative.

Changing the representative `M` within its coset changes `M⁻¹ · Q` by an element of `Γ`, and
replacing `Q` by a `Γ`-equivalent form permutes the cosets, so the multiset only depends on the
`Γ`-class of `Q`. Each neighbor has the discriminant of `Q`. Every point of `ℙ¹(𝔽_p)` labels
exactly `e = [H : H ∩ g H g⁻¹]` cosets, where `H` is the reduction of `Γ` modulo a level `N` prime
to `p` with `Γ(N) ≤ Γ` (`CongruenceSubgroup.natCard_diagCosetLine_preimage`). So the number of
neighbors is `e` times the number of projective zeros of `Q` modulo `p`: `e (1 + (Δ(Q) / p))` for
odd `p` and `p`-primitive `Q`, and `e (p + 1)` when `p` divides `Q`. For `e > 1` this is not the
count `1 + (Δ(Q) / p)` of the `p + 1` local branches at `p`: the literal double coset carries `e`
tame branches over each point.

## Main definitions

* `TauCeti.BinaryQuadraticForm.neighborCosets p Γ Q`: the left cosets of `Γ g Γ` whose inverse
  transform of `Q` is integral.
* `TauCeti.BinaryQuadraticForm.neighborForm`: the integral form `(γ g)⁻¹ · Q` at the chosen
  representative `γ` of a contributing coset.
* `TauCeti.BinaryQuadraticForm.neighbors p Γ Q`: the multiset of `Γ`-classes of neighbors of `Q`.

## Main results

* `TauCeti.BinaryQuadraticForm.mk_mem_neighborCosets_iff_mul`: the coset `γ g Γ` contributes
  exactly when `(γ g δ)⁻¹ · Q` is integral, for any `δ ∈ SL(2, ℤ)`.
* `TauCeti.BinaryQuadraticForm.normalizedOrbitRel_neighborForm`: the class of a neighbor does not
  depend on the representative of its coset.
* `TauCeti.BinaryQuadraticForm.neighbors_eq_of_normalizedOrbitRel`: `Γ`-equivalent forms have the
  same neighbors.
* `TauCeti.BinaryQuadraticForm.discrim_eq_of_mk_mem_neighbors`: neighbors have the discriminant
  of `Q`.
* `TauCeti.BinaryQuadraticForm.card_neighbors_of_isPPrimitive`,
  `TauCeti.BinaryQuadraticForm.card_neighbors_of_not_isPPrimitive`: the number of neighbors is
  `e (1 + (Δ(Q) / p))` for `p`-primitive `Q` and odd `p`, and `e (p + 1)` otherwise.

## References

* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020), §8.7: Definition 8.19 of the neighbors of a binary
  quadratic form, and Lemma 8.21 with its preceding paragraph (internal pagination pp. 72–73),
  which count them at full level, where `e = 1`.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups Pointwise LinearAlgebra.Projectivization

namespace TauCeti.BinaryQuadraticForm

variable {p : ℕ} [hp : Fact p.Prime] {Γ : Subgroup SL(2, ℤ)}

section Cosets

variable (p Γ) in
/-- The **contributing cosets** of `Q`: the left cosets `γ g Γ` of the double coset `Γ g Γ`, for
`g = diag(p, 1)`, whose point of `ℙ¹(𝔽_p)` (`CongruenceSubgroup.diagCosetLine`) is a projective
zero of `Q` modulo `p`. These are the cosets `M Γ` for which `M⁻¹ · Q` is integral
(`TauCeti.BinaryQuadraticForm.mk_mem_neighborCosets_iff_mul`). -/
noncomputable def neighborCosets (Q : BinaryQuadraticForm ℤ) :
    Set (Γ ⧸ (diagConjSubgroup p Γ).subgroupOf Γ) :=
  diagCosetLine p Γ ⁻¹' (Q.map (Int.castRingHom (ZMod p))).projectiveZeros

variable {Q : BinaryQuadraticForm ℤ}

/-- A coset contributes to the neighbors of `Q` when its point is a projective zero of `Q`
modulo `p`. -/
theorem mem_neighborCosets_iff {c : Γ ⧸ (diagConjSubgroup p Γ).subgroupOf Γ} :
    c ∈ Q.neighborCosets p Γ ↔
      diagCosetLine p Γ c ∈ (Q.map (Int.castRingHom (ZMod p))).projectiveZeros :=
  Iff.rfl

/-- The integral matrix `γ g δ`, for `g = diag(p, 1)`, viewed in `GL(2, ℚ)`. -/
private theorem coe_mapGL_mul_diagonal_mul (γ δ : SL(2, ℤ)) :
    ((mapGL ℚ γ * GeneralLinearGroup.diagonal
        ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero), 1] * mapGL ℚ δ :
        GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) * diagonal ![(p : ℤ), 1] * δ).map (Int.castRingHom ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, GeneralLinearGroup.coe_diagonal_apply,
      mapGL_coe_matrix, diagonal_apply]

/-- **Integrality of the transforms by a contributing coset.** The coset `γ g Γ`, for
`g = diag(p, 1)`, contributes to the neighbors of `Q` exactly when `(γ g δ)⁻¹ · Q` is integral,
for any `δ ∈ SL(2, ℤ)`. In particular the test does not depend on the integral representative
`γ g δ` (`δ ∈ Γ`) of the coset. -/
theorem mk_mem_neighborCosets_iff_mul (γ : Γ) (δ : SL(2, ℤ)) :
    (γ : Γ ⧸ (diagConjSubgroup p Γ).subgroupOf Γ) ∈ Q.neighborCosets p Γ ↔
      ∃ P : BinaryQuadraticForm ℤ, P.map (Int.castRingHom ℚ) =
        (Q.map (Int.castRingHom ℚ)).normalizedAction
          (mapGL ℚ (γ : SL(2, ℤ)) * GeneralLinearGroup.diagonal
            ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero), 1] * mapGL ℚ δ)⁻¹ := by
  have hA : ((γ : Matrix (Fin 2) (Fin 2) ℤ) * diagonal ![(p : ℤ), 1] * δ).det = p := by
    simp [det_diagonal, Fin.prod_univ_two]
  rw [mem_neighborCosets_iff, diagCosetLine_mk_eq_adjugateLine_mul γ δ
    (transpose_eq_zero.not.mpr (map_ne_zero_of_det_eq hp.out.one_lt hA))
    ((det_transpose _).trans (det_map_eq_zero_of_det_eq hA))]
  exact (exists_map_eq_normalizedAction_inv_iff Q hA (coe_mapGL_mul_diagonal_mul _ _)).symm

/-- The coset `γ g Γ`, for `g = diag(p, 1)`, contributes to the neighbors of `Q` exactly when
`(γ g)⁻¹ · Q` is integral. -/
theorem mk_mem_neighborCosets_iff (γ : Γ) :
    (γ : Γ ⧸ (diagConjSubgroup p Γ).subgroupOf Γ) ∈ Q.neighborCosets p Γ ↔
      ∃ P : BinaryQuadraticForm ℤ, P.map (Int.castRingHom ℚ) =
        (Q.map (Int.castRingHom ℚ)).normalizedAction
          (mapGL ℚ (γ : SL(2, ℤ)) * GeneralLinearGroup.diagonal
            ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero), 1])⁻¹ := by
  simpa using mk_mem_neighborCosets_iff_mul (Q := Q) γ 1

/-- Every coset contributes to the neighbors of a form divisible by `p`. -/
theorem neighborCosets_eq_univ_of_not_isPPrimitive (hQ : ¬ Q.IsPPrimitive p) :
    Q.neighborCosets p Γ = Set.univ := by
  rw [neighborCosets, (isPPrimitive_iff_map_ne_zero Q p).not_left.mp hQ, projectiveZeros_zero,
    Set.preimage_univ]

end Cosets

section NeighborForm

variable {Q : BinaryQuadraticForm ℤ}

/-- The image in `GL(2, ℚ)` of `Q`'s normalized change of variables by `δ ∈ SL(2, ℤ)` is the
normalized change of variables of its image by `δ`. -/
private theorem map_normalizedAction_toGL (P : BinaryQuadraticForm ℤ) (δ : SL(2, ℤ)) :
    (P.normalizedAction (δ : GL (Fin 2) ℤ)).map (Int.castRingHom ℚ) =
      (P.map (Int.castRingHom ℚ)).normalizedAction (mapGL ℚ δ) := by
  rw [map_normalizedAction]
  congr 1
  ext i j
  simp [GeneralLinearGroup.map_apply, mapGL_coe_matrix]

/-- The chosen representative of a contributing coset represents it. -/
private theorem mk_out_mem_neighborCosets (c : Q.neighborCosets p Γ) :
    ((c.val.out : Γ) : Γ ⧸ (diagConjSubgroup p Γ).subgroupOf Γ) ∈ Q.neighborCosets p Γ := by
  rw [QuotientGroup.out_eq']
  exact c.property

variable (Q) in
/-- **The neighbor at a contributing coset.** For a contributing coset `c` with chosen
representative `γ = c.out`, the integral form `P` with `P = (γ g)⁻¹ · Q` over `ℚ`, for
`g = diag(p, 1)` (`TauCeti.BinaryQuadraticForm.map_neighborForm`). Another representative of `c`
gives a `Γ`-equivalent form (`TauCeti.BinaryQuadraticForm.normalizedOrbitRel_neighborForm`). -/
noncomputable def neighborForm (c : Q.neighborCosets p Γ) : BinaryQuadraticForm ℤ :=
  ((mk_mem_neighborCosets_iff c.val.out).mp (mk_out_mem_neighborCosets c)).choose

/-- Over `ℚ`, the neighbor at a contributing coset `c` is `(γ g)⁻¹ · Q` for the chosen
representative `γ = c.out` and `g = diag(p, 1)`. -/
theorem map_neighborForm (c : Q.neighborCosets p Γ) :
    (Q.neighborForm c).map (Int.castRingHom ℚ) =
      (Q.map (Int.castRingHom ℚ)).normalizedAction
        (mapGL ℚ (c.val.out : SL(2, ℤ)) * GeneralLinearGroup.diagonal
          ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero), 1])⁻¹ :=
  ((mk_mem_neighborCosets_iff c.val.out).mp (mk_out_mem_neighborCosets c)).choose_spec

/-- **The class of a neighbor does not depend on the representative.** If `γ ∈ Γ` represents the
contributing coset `c` and `P = (γ g)⁻¹ · Q` over `ℚ`, for `g = diag(p, 1)`, then `P` is
`Γ`-equivalent to the neighbor of `Q` at `c`. -/
theorem normalizedOrbitRel_neighborForm (c : Q.neighborCosets p Γ) {γ : Γ}
    (hγ : (γ : Γ ⧸ (diagConjSubgroup p Γ).subgroupOf Γ) = c) {P : BinaryQuadraticForm ℤ}
    (hP : P.map (Int.castRingHom ℚ) = (Q.map (Int.castRingHom ℚ)).normalizedAction
      (mapGL ℚ (γ : SL(2, ℤ)) * GeneralLinearGroup.diagonal
        ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero), 1])⁻¹) :
    normalizedOrbitRel Γ (Q.neighborForm c) P := by
  -- `c.out` and `γ` represent the same coset, so `γ g = c.out g η` for some `η ∈ Γ`
  have hc : ((c.val.out : Γ) : Γ ⧸ (diagConjSubgroup p Γ).subgroupOf Γ) = γ := by
    rw [QuotientGroup.out_eq', hγ]
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_diagConjSubgroup_iff] at hc
  obtain ⟨η, hη, hηeq⟩ := hc
  have hγη : mapGL ℚ (γ : SL(2, ℤ)) * GeneralLinearGroup.diagonal
        ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero), 1] =
      mapGL ℚ (c.val.out : SL(2, ℤ)) * GeneralLinearGroup.diagonal
        ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero), 1] * mapGL ℚ η := by
    rw [hηeq]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
    group
  refine normalizedOrbitRel_iff.mpr
    ⟨η⁻¹, Γ.inv_mem hη, map_injective (Int.castRingHom ℚ).injective_int ?_⟩
  -- over `ℚ`, `(γ g)⁻¹ · Q = η⁻¹ · ((c.out g)⁻¹ · Q)`
  rw [map_normalizedAction_toGL, map_neighborForm, hP, hγη, ← normalizedAction_mul, map_inv]
  group

/-- Every neighbor of `Q` has the discriminant of `Q`. -/
theorem discrim_neighborForm (c : Q.neighborCosets p Γ) :
    (Q.neighborForm c).discrim = Q.discrim := by
  apply (Int.castRingHom ℚ).injective_int
  rw [← discrim_map, map_neighborForm, discrim_normalizedAction, discrim_map]

end NeighborForm

section Neighbors

/-- **The neighbors of a binary quadratic form.** For `g = diag(p, 1)` and the double coset
`Γ g Γ` with finitely many left cosets, the multiset of `Γ`-classes of the integral forms
`M⁻¹ · Q`, one for each left coset `M Γ` for which `M⁻¹ · Q` is integral. A class is counted once
for every coset producing it. It depends only on the `Γ`-class of `Q`
(`TauCeti.BinaryQuadraticForm.neighbors_eq_of_normalizedOrbitRel`). -/
noncomputable def neighbors (p : ℕ) [Fact p.Prime] (Γ : Subgroup SL(2, ℤ))
    [(diagConjSubgroup p Γ).IsFiniteRelIndex Γ] (Q : BinaryQuadraticForm ℤ) :
    Multiset (Quotient (normalizedOrbitRel Γ)) :=
  letI := Fintype.ofFinite (Q.neighborCosets p Γ)
  Finset.univ.val.map fun c : Q.neighborCosets p Γ ↦ Quotient.mk _ (Q.neighborForm c)

variable [(diagConjSubgroup p Γ).IsFiniteRelIndex Γ] {Q : BinaryQuadraticForm ℤ}

/-- The multiset of neighbors is the image of the contributing cosets under the class of the
neighbor at each coset. -/
theorem neighbors_eq_map [Fintype (Q.neighborCosets p Γ)] :
    Q.neighbors p Γ =
      Finset.univ.val.map fun c : Q.neighborCosets p Γ ↦ Quotient.mk _ (Q.neighborForm c) := by
  rw [neighbors]
  congr!

/-- A class is a neighbor of `Q` when it is the class of the neighbor at a contributing coset. -/
theorem mem_neighbors_iff {x : Quotient (normalizedOrbitRel Γ)} :
    x ∈ Q.neighbors p Γ ↔ ∃ c : Q.neighborCosets p Γ, Quotient.mk _ (Q.neighborForm c) = x := by
  simp [neighbors]

/-- **Multiplicities of neighbors.** A class occurs among the neighbors of `Q` once for every
contributing coset whose neighbor lies in it. -/
theorem count_neighbors [DecidableEq (Quotient (normalizedOrbitRel Γ))]
    (x : Quotient (normalizedOrbitRel Γ)) :
    (Q.neighbors p Γ).count x =
      Nat.card {c : Q.neighborCosets p Γ // Quotient.mk _ (Q.neighborForm c) = x} := by
  classical
  let := Fintype.ofFinite (Q.neighborCosets p Γ)
  rw [neighbors_eq_map, Multiset.count_map, ← Finset.filter_val, Finset.card_val,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [eq_comm (a := x)]

/-- The neighbors of `Q`, counted with multiplicity, are as many as its contributing cosets. -/
theorem card_neighbors : Multiset.card (Q.neighbors p Γ) = Nat.card (Q.neighborCosets p Γ) := by
  let := Fintype.ofFinite (Q.neighborCosets p Γ)
  rw [neighbors_eq_map, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Nat.card_eq_fintype_card]

/-- A class `[P]` among the neighbors of `Q` has the discriminant of `Q`. -/
theorem discrim_eq_of_mk_mem_neighbors {P : BinaryQuadraticForm ℤ}
    (hP : Quotient.mk _ P ∈ Q.neighbors p Γ) : P.discrim = Q.discrim := by
  obtain ⟨c, hc⟩ := mem_neighbors_iff.mp hP
  rw [discrim_eq_of_normalizedOrbitRel (Quotient.exact hc), discrim_neighborForm]

omit [(diagConjSubgroup p Γ).IsFiniteRelIndex Γ] in
/-- Changing variables in `Q` by `δ ∈ Γ` moves the inverse transform at `δ γ g` to the inverse
transform of `Q` at `γ g`. -/
private theorem normalizedAction_inv_mul_normalizedAction (Q : BinaryQuadraticForm ℤ)
    (δ γ : SL(2, ℤ)) :
    ((Q.normalizedAction (δ : GL (Fin 2) ℤ)).map (Int.castRingHom ℚ)).normalizedAction
        (mapGL ℚ (δ * γ) * GeneralLinearGroup.diagonal
          ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero), 1])⁻¹ =
      (Q.map (Int.castRingHom ℚ)).normalizedAction
        (mapGL ℚ γ * GeneralLinearGroup.diagonal
          ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero), 1])⁻¹ := by
  rw [map_normalizedAction_toGL, ← normalizedAction_mul, map_mul]
  congr 1
  group

omit [(diagConjSubgroup p Γ).IsFiniteRelIndex Γ] in
/-- Changing variables in `Q` by `δ ∈ Γ` moves its contributing cosets by left multiplication by
`δ`. -/
private theorem smul_mem_neighborCosets_iff {δ : SL(2, ℤ)} (hδ : δ ∈ Γ)
    (c : Γ ⧸ (diagConjSubgroup p Γ).subgroupOf Γ) :
    (⟨δ, hδ⟩ : Γ) • c ∈ (Q.normalizedAction (δ : GL (Fin 2) ℤ)).neighborCosets p Γ ↔
      c ∈ Q.neighborCosets p Γ := by
  induction c using QuotientGroup.induction_on with | H γ => ?_
  rw [MulAction.Quotient.smul_mk, mk_mem_neighborCosets_iff, mk_mem_neighborCosets_iff,
    smul_eq_mul, Subgroup.coe_mul, normalizedAction_inv_mul_normalizedAction]

/-- **The neighbors only depend on the class of `Q`.** `Γ`-equivalent forms have the same
multiset of neighbors: a change of variables by `δ ∈ Γ` permutes the left cosets of `Γ g Γ` by
left multiplication by `δ`, matching their neighbors. -/
theorem neighbors_eq_of_normalizedOrbitRel {Q' : BinaryQuadraticForm ℤ}
    (h : normalizedOrbitRel Γ Q Q') : Q.neighbors p Γ = Q'.neighbors p Γ := by
  obtain ⟨δ, hδ, rfl⟩ := normalizedOrbitRel_iff.mp h
  let := Fintype.ofFinite (Q.neighborCosets p Γ)
  let := Fintype.ofFinite ((Q.normalizedAction (δ : GL (Fin 2) ℤ)).neighborCosets p Γ)
  -- left multiplication by `δ` matches the contributing cosets of `Q` and of `δ · Q`
  let e : Q.neighborCosets p Γ ≃ (Q.normalizedAction (δ : GL (Fin 2) ℤ)).neighborCosets p Γ :=
    (MulAction.toPerm (⟨δ, hδ⟩ : Γ)).subtypeEquiv fun c ↦
      (smul_mem_neighborCosets_iff hδ c).symm
  rw [neighbors_eq_map, neighbors_eq_map, ← Multiset.map_univ_val_equiv e, Multiset.map_map]
  refine Multiset.map_congr rfl fun c _ ↦ (Quotient.sound (s := normalizedOrbitRel Γ) ?_).symm
  -- the neighbor of `δ · Q` at `δ c` is computed at the representative `δ c.out` of `δ c`
  refine normalizedOrbitRel_neighborForm (e c) (γ := ⟨δ, hδ⟩ * c.val.out) ?_ ?_
  · -- `e c` is `δ • c` by construction of `e`
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
    rfl
  · rw [Subgroup.coe_mul, normalizedAction_inv_mul_normalizedAction, map_neighborForm]

end Neighbors

section Card

variable {N : ℕ} {Q : BinaryQuadraticForm ℤ}

/-- **The number of contributing cosets.** Let `p` be prime, `N` prime to `p` and `Γ(N) ≤ Γ`.
The number of left cosets of `Γ g Γ`, for `g = diag(p, 1)`, contributing to the neighbors of `Q`
is the tame index `e = [H : H ∩ g H g⁻¹]` times the number of projective zeros of `Q` modulo `p`,
where `H` is the image of `Γ` in `GL(2, ℤ/N)`. -/
theorem natCard_neighborCosets (hpN : p.Coprime N) (hΓ : Gamma N ≤ Γ) :
    Nat.card (Q.neighborCosets p Γ) =
      (ConjAct.toConjAct (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1]) •
          (Γ.map (SpecialLinearGroup.map (Int.castRingHom (ZMod N)))).map toGL).relIndex
        ((Γ.map (SpecialLinearGroup.map (Int.castRingHom (ZMod N)))).map toGL) *
      Nat.card (Q.map (Int.castRingHom (ZMod p))).projectiveZeros := by
  have := isFiniteRelIndex_diagConjSubgroup hpN hΓ
  set Z := (Q.map (Int.castRingHom (ZMod p))).projectiveZeros
  -- the contributing cosets are the disjoint union of the fibers over the projective zeros
  let σ : Q.neighborCosets p Γ ≃
      Σ x : Z, diagCosetLine p Γ ⁻¹' {(x : ℙ (ZMod p) (Fin 2 → ZMod p))} :=
    { toFun c := ⟨⟨_, c.property⟩, c.val, rfl⟩
      invFun y := ⟨y.snd.val, by
        rw [neighborCosets, Set.mem_preimage, Set.mem_singleton_iff.mp y.snd.property]
        exact y.fst.property⟩
      left_inv _ := rfl
      right_inv := fun ⟨⟨x, hx⟩, c, hc⟩ ↦ by
        obtain rfl : diagCosetLine p Γ c = x := hc
        rfl }
  have : Fintype Z := Fintype.ofFinite Z
  rw [Nat.card_congr σ, Nat.card_sigma]
  simp_rw [natCard_diagCosetLine_preimage hpN hΓ, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]

variable [(diagConjSubgroup p Γ).IsFiniteRelIndex Γ]

/-- **The number of neighbors of a `p`-primitive form.** Let `p` be an odd prime, `N` prime to `p`
and `Γ(N) ≤ Γ`. A `p`-primitive integral form `Q` has `e (1 + (Δ(Q) / p))` neighbors, counted with
multiplicity, where `e = [H : H ∩ g H g⁻¹]` is the tame index of the image `H` of `Γ` in
`GL(2, ℤ/N)`, `g = diag(p, 1)`, and `(· / p)` is the Legendre symbol. At full level `e = 1`. -/
theorem card_neighbors_of_isPPrimitive (hp2 : p ≠ 2) (hpN : p.Coprime N) (hΓ : Gamma N ≤ Γ)
    (hQ : Q.IsPPrimitive p) :
    (Multiset.card (Q.neighbors p Γ) : ℤ) =
      (ConjAct.toConjAct (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1]) •
          (Γ.map (SpecialLinearGroup.map (Int.castRingHom (ZMod N)))).map toGL).relIndex
        ((Γ.map (SpecialLinearGroup.map (Int.castRingHom (ZMod N)))).map toGL) *
      (legendreSym p Q.discrim + 1) := by
  rw [card_neighbors, natCard_neighborCosets hpN hΓ, Nat.cast_mul,
    card_projectiveZeros_map_of_isPPrimitive hp2 hQ]

/-- **The number of neighbors of a form divisible by `p`.** Let `p` be prime, `N` prime to `p` and
`Γ(N) ≤ Γ`. If `p` divides `Q`, every one of the `e (p + 1)` left cosets of `Γ g Γ` contributes a
neighbor, where `e = [H : H ∩ g H g⁻¹]` is the tame index of the image `H` of `Γ` in `GL(2, ℤ/N)`
and `g = diag(p, 1)`. -/
theorem card_neighbors_of_not_isPPrimitive (hpN : p.Coprime N) (hΓ : Gamma N ≤ Γ)
    (hQ : ¬ Q.IsPPrimitive p) :
    Multiset.card (Q.neighbors p Γ) =
      (ConjAct.toConjAct (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1]) •
          (Γ.map (SpecialLinearGroup.map (Int.castRingHom (ZMod N)))).map toGL).relIndex
        ((Γ.map (SpecialLinearGroup.map (Int.castRingHom (ZMod N)))).map toGL) * (p + 1) := by
  rw [card_neighbors, natCard_neighborCosets hpN hΓ,
    card_projectiveZeros_map_of_not_isPPrimitive hQ]

omit hp in
/-- At level one, `Γ(1) = SL(2, ℤ)` reduces to the trivial group, so the tame index is `1`. -/
private theorem tameIndex_one :
    (ConjAct.toConjAct
          (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p (Nat.coprime_one_right p), 1]) •
          ((⊤ : Subgroup SL(2, ℤ)).map (SpecialLinearGroup.map (Int.castRingHom (ZMod 1)))).map
            toGL).relIndex
        (((⊤ : Subgroup SL(2, ℤ)).map (SpecialLinearGroup.map (Int.castRingHom (ZMod 1)))).map
          toGL) = 1 :=
  Subgroup.relIndex_eq_one.mpr fun x _ ↦ Subsingleton.elim x 1 ▸ Subgroup.one_mem _

/-- **The number of neighbors at full level** (Calegari–Geraghty, Lemma 8.21). For an odd prime `p`
and `Γ = SL(2, ℤ)`, a `p`-primitive integral form `Q` has `1 + (Δ(Q) / p)` neighbors, counted
with multiplicity. -/
theorem card_neighbors_top_of_isPPrimitive (hp2 : p ≠ 2) (hQ : Q.IsPPrimitive p) :
    (Multiset.card (Q.neighbors p ⊤) : ℤ) = legendreSym p Q.discrim + 1 := by
  rw [card_neighbors_of_isPPrimitive hp2 (Nat.coprime_one_right p) le_top hQ, tameIndex_one,
    Nat.cast_one, one_mul]

/-- At full level, every one of the `p + 1` left cosets of `SL(2, ℤ) g SL(2, ℤ)`, for
`g = diag(p, 1)`, contributes a neighbor of a form divisible by `p`. -/
theorem card_neighbors_top_of_not_isPPrimitive (hQ : ¬ Q.IsPPrimitive p) :
    Multiset.card (Q.neighbors p ⊤) = p + 1 := by
  rw [card_neighbors_of_not_isPPrimitive (Nat.coprime_one_right p) le_top hQ, tameIndex_one,
    one_mul]

end Card

end TauCeti.BinaryQuadraticForm
