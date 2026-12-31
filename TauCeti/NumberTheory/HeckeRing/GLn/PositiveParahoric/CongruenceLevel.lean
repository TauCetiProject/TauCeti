/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid
public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
public import TauCeti.RepresentationTheory.HeckeOperator.Basic

/-!
# Left cosets of positive double cosets at the two-depth congruence levels

Let `O` be a commutative ring, `L` a commutative `O`-algebra, `b : I → β` a ranking of the
indices into blocks, `J` and `K` ideals of `O` with `K ⊓ J` in the Jacobson radical, and
`ν = ν_a(ϖ)` the value of an antitone block-central cocharacter at the image `ϖ` of an element `π`
of `O` (`TauCeti.blockCocharacter`). Write `𝒫 = P_b(J, K)` for the image in `GL_I(L)` of the
block congruence subgroup `TauCeti.blockCongruenceSubgroup b J K` and `N` for the image of the
integral block upper unitriangular group `TauCeti.unitriangularSubgroup b O`, a subgroup of `𝒫`.

The double coset `𝒫 ν 𝒫` is `N ν 𝒫` (`TauCeti.exists_map_mul_blockCocharacter_mul_map_eq`), and
an element `n ∈ N` whose conjugate `ν⁻¹ n ν` lies in `𝒫` has `ν⁻¹ n ν ∈ N`, as `ν⁻¹ n ν` is block
upper unitriangular. Hence the left cosets of `𝒫` in `𝒫 ν 𝒫` are the `x 𝒫` for the left cosets
`x N` of `N` in `N ν N`, and distinct cosets of `N` give distinct cosets of `𝒫`: **every coset
system of `N ν N` is a coset system of `𝒫 ν 𝒫`, for every level `(J, K)` at once**
(`TauCeti.isCosetSystem_blockCongruenceSubgroup`). In particular
`[𝒫 : 𝒫 ∩ ν 𝒫 ν⁻¹] = [N : N ∩ ν N ν⁻¹]` does not depend on the level
(`TauCeti.relIndex_blockCongruenceSubgroup_blockCocharacter`), and on the vectors fixed by `𝒫` in
a representation of `GL_I(L)`, the double coset operator `[𝒫' ν 𝒫']` of a deeper level
`𝒫' = P_b(J', K') ⊆ 𝒫` agrees with `[𝒫 ν 𝒫]`
(`Representation.doubleCosetOperator_map_blockCongruenceSubgroup_apply_of_le`).

Conjugation by `ν` maps `N` into itself, so the products of coset systems of `N ν_a(ϖ) N` and
`N ν_{a'}(ϖ) N` form one of `N ν_{a + a'}(ϖ) N`, hence of `𝒫 ν_{a + a'}(ϖ) 𝒫`
(`TauCeti.isCosetSystem_blockCongruenceSubgroup_add`). On the vectors fixed by `𝒫` the double
coset operators therefore satisfy `[𝒫 ν_a(ϖ) 𝒫] ∘ [𝒫 ν_{a'}(ϖ) 𝒫] = [𝒫 ν_{a + a'}(ϖ) 𝒫]`, and
in particular commute with each other
(`Representation.doubleCosetOperator_blockCocharacter_doubleCosetOperator_blockCocharacter_apply`).

Over the valuation ring `O` of a nonarchimedean local field with uniformizer `π`, for the identity
ranking of `{1, …, n}` (in place of `b`), `J = (π^b)` and `K = (π^c)` with `1 ≤ c` and `b ≤ c`,
the subgroup `P_id(J, K)` is the Iwahori level `Iw(b, c)` of matrices upper triangular modulo
`π^c` with diagonal congruent to `1` modulo `π^b` (`TauCeti.blockCongruenceSubgroup_id_eq_inf`),
and
`ν = diag(π, …, π, 1, …, 1)` with `j` entries `π` gives the `U`-operator
`U^j = [Iw(b, c) ν Iw(b, c)]` of Hida theory for `GL_n`. The results above then say that the
`U^j` at the level `Iw(b, c)` commute with each other, and that the inclusion of the
`Iw(b, c)`-invariants into the `Iw(b', c')`-invariants, for `b ≤ b'` and `c ≤ c'`, intertwines
them, because one family of coset representatives serves every level. This is the unweighted,
local part of Geraghty's Lemma 2.3.3 concerning the `U^j`; the weighted operators `U^j_λ`, the
Hecke operators away from `p` and the diamond operators are not treated here. His
representatives are the matrices with blocks `1_j`, `X`, `0`, `1_{n - j}`
times `ν`, with `X` running over the `j × (n - j)` matrices with entries in a set of
representatives of `O ⧸ (π)`; the identification of `N ⧸ (N ∩ ν N ν⁻¹)` with these `X` is not
needed here and is not formalised.

## Main results

* `TauCeti.doubleCoset_blockCocharacter_subset`: `𝒫 ν 𝒫 ⊆ N ν 𝒫`.
* `TauCeti.isCosetSystem_blockCongruenceSubgroup`: a coset system for `N ν N` is one for
  `𝒫 ν 𝒫`, and `TauCeti.isCosetSystem_blockCongruenceSubgroup_out_mul`: the canonical one.
* `TauCeti.relIndex_blockCongruenceSubgroup_blockCocharacter`: the degree of `𝒫 ν 𝒫` is
  `[N : N ∩ ν N ν⁻¹]`, independently of `(J, K)`.
* `TauCeti.isCosetSystem_blockCongruenceSubgroup_add`: products of coset systems of
  `N ν_a(ϖ) N` and `N ν_{a'}(ϖ) N` form a coset system of `𝒫 ν_{a + a'}(ϖ) 𝒫`.
* `Representation.doubleCosetOperator_map_blockCongruenceSubgroup_apply_of_le`: on vectors fixed
  by `𝒫`, the double coset operators of `ν` at the levels `𝒫` and `𝒫' ⊆ 𝒫` agree.
* `Representation.doubleCosetOperator_blockCocharacter_doubleCosetOperator_blockCocharacter_apply`:
  on vectors fixed by `𝒫`, `[𝒫 ν_a(ϖ) 𝒫] ∘ [𝒫 ν_{a'}(ϖ) 𝒫] = [𝒫 ν_{a + a'}(ϖ) 𝒫]`.
* `Representation.doubleCosetOperator_blockCocharacter_apply_comm`: on vectors fixed by `𝒫`, the
  double coset operators `[𝒫 ν_a(ϖ) 𝒫]` and `[𝒫 ν_{a'}(ϖ) 𝒫]` commute.

## References

* D. Geraghty, *Modularity lifting theorems for ordinary Galois representations*, Math. Ann. 373
  (2019); Lemma 2.3.3 and its proof, p. 11, in the numbering of the author's preprint of
  12 March 2010.
* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.1, for coset systems of double cosets.
-/

public section

open Matrix DoubleCoset
open scoped Pointwise

namespace TauCeti

variable {O L I β : Type*} [CommRing O] [CommRing L] [Algebra O L] [Fintype I] [DecidableEq I]
  [LinearOrder β] {b : I → β} {J K : Ideal O} {π : O} {ϖ : Lˣ} {a : β → ℤ}

/-- **The double coset of a positive cocharacter at the level `P_b(J, K)`** is contained in
`N ν_a(ϖ) P_b(J, K)`, for `N` the integral block upper unitriangular matrices, when `K ⊓ J` lies in
the Jacobson radical, `ϖ` is the image of `π ∈ O` and `a` is antitone. -/
theorem doubleCoset_blockCocharacter_subset (hK : K ⊓ J ≤ Ring.jacobson O)
    (hπ : algebraMap O L π = ϖ) (ha : Antitone a) :
    doubleCoset (blockCocharacter b ϖ a)
        ((blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L)))
        ((blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L))) ⊆
      doubleCoset (blockCocharacter b ϖ a)
        ((unitriangularSubgroup b O).map (GeneralLinearGroup.map (algebraMap O L)))
        ((blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L))) := by
  intro x hx
  obtain ⟨_, ⟨q₁, hq₁, rfl⟩, _, ⟨q₂, hq₂, rfl⟩, rfl⟩ := mem_doubleCoset.mp hx
  obtain ⟨u, hu, q, hq, h⟩ := exists_map_mul_blockCocharacter_mul_map_eq hK hπ hq₁ hq₂ ha
  exact mem_doubleCoset.mpr ⟨_, ⟨u, hu, rfl⟩, _, ⟨q, hq, rfl⟩, h⟩

/-- If `x` is the image of an integral block upper unitriangular matrix and `ν_a(ϖ)⁻¹ x ν_a(ϖ)`
lies in the image of `P_b(J, K)`, then `ν_a(ϖ)⁻¹ x ν_a(ϖ)` is itself the image of an integral
block upper unitriangular matrix. -/
private theorem inv_blockCocharacter_mul_mul_mem_of_mem {x : GL I L}
    (hx : x ∈ (unitriangularSubgroup b O).map (GeneralLinearGroup.map (algebraMap O L)))
    (h : (blockCocharacter b ϖ a)⁻¹ * x * blockCocharacter b ϖ a ∈
      (blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L))) :
    (blockCocharacter b ϖ a)⁻¹ * x * blockCocharacter b ϖ a ∈
      (unitriangularSubgroup b O).map (GeneralLinearGroup.map (algebraMap O L)) := by
  obtain ⟨q, -, hq⟩ := h
  obtain ⟨u, hu, rfl⟩ := hx
  have hu' : GeneralLinearGroup.map (algebraMap O L) u ∈ unitriangularSubgroup b L := by
    simpa using ((mem_unitriangularSubgroup b).1 hu).map (algebraMap O L)
  have hy := conj_mem_unitriangularSubgroup
    (leviSubgroup_le_blockTriangularGroup (blockCocharacter_mem_leviSubgroup ϖ a)) hu'
  rw [mem_unitriangularSubgroup, blockUnitriangular_iff_forall_le] at hy
  -- `q` need not be unitriangular, so replace its entries on and below the diagonal blocks by
  -- those of `1`; the image is unchanged, as there the image of `q` agrees with `1` already
  let U : Matrix I I O := of fun i j ↦ if b i < b j then q i j else (1 : Matrix I I O) i j
  have hU : U.BlockUnitriangular b :=
    blockUnitriangular_iff_forall_le.2 fun i j hji ↦ by simp [U, not_lt.2 hji]
  refine ⟨GeneralLinearGroup.mk'' U hU.isUnit_det, (mem_unitriangularSubgroup b).2 hU, ?_⟩
  ext i j
  by_cases hij : b i < b j
  · simp [U, hij, ← hq]
  · simpa [U, hij, Matrix.one_apply, apply_ite (algebraMap O L)] using
      (hy i j (not_lt.1 hij)).symm

/-- **Coset systems of a positive double coset at every level `P_b(J, K)`.** Let `K ⊓ J` lie in
the Jacobson radical, let `ϖ` be the image of `π ∈ O` and `a` be antitone. A coset system for
`N ν_a(ϖ) N`, where `N` is the image of the integral block upper unitriangular matrices, is a
coset system for `P_b(J, K) ν_a(ϖ) P_b(J, K)`. -/
theorem isCosetSystem_blockCongruenceSubgroup (hK : K ⊓ J ≤ Ring.jacobson O)
    (hπ : algebraMap O L π = ϖ) (ha : Antitone a) {ι : Type*} {reps : ι → GL I L}
    (h : Subgroup.IsCosetSystem
      ((unitriangularSubgroup b O).map (GeneralLinearGroup.map (algebraMap O L)))
      ((unitriangularSubgroup b O).map (GeneralLinearGroup.map (algebraMap O L)))
      (blockCocharacter b ϖ a) reps) :
    Subgroup.IsCosetSystem
      ((blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L)))
      (blockCocharacter b ϖ a) reps :=
  h.of_le (Subgroup.map_mono unitriangularSubgroup_le_blockCongruenceSubgroup)
    (doubleCoset_blockCocharacter_subset hK hπ ha)
    (fun _ hn hP ↦ inv_blockCocharacter_mul_mul_mem_of_mem hn hP)

/-- **The canonical coset system at every level `P_b(J, K)`.** Under the hypotheses of
`TauCeti.isCosetSystem_blockCongruenceSubgroup`, the products `n ν_a(ϖ)`, for `n` running over
the chosen representatives of `N ⧸ (N ∩ ν_a(ϖ) N ν_a(ϖ)⁻¹)`, form a coset system for
`P_b(J, K) ν_a(ϖ) P_b(J, K)`; the family does not depend on `(J, K)`. -/
theorem isCosetSystem_blockCongruenceSubgroup_out_mul (hK : K ⊓ J ≤ Ring.jacobson O)
    (hπ : algebraMap O L π = ϖ) (ha : Antitone a) :
    Subgroup.IsCosetSystem
      ((blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L)))
      (blockCocharacter b ϖ a)
      fun i : DecompQuotient
          ((unitriangularSubgroup b O).map (GeneralLinearGroup.map (algebraMap O L)))
          ((unitriangularSubgroup b O).map (GeneralLinearGroup.map (algebraMap O L)))
          (blockCocharacter b ϖ a) ↦
        (i.out : GL I L) * blockCocharacter b ϖ a :=
  isCosetSystem_blockCongruenceSubgroup hK hπ ha (Subgroup.isCosetSystem_out_mul _ _ _)

/-- **The degree of a positive double coset does not depend on the level.** Under the hypotheses
of `TauCeti.isCosetSystem_blockCongruenceSubgroup`, the number of left cosets of `P_b(J, K)` in
`P_b(J, K) ν_a(ϖ) P_b(J, K)` is `[N : N ∩ ν_a(ϖ) N ν_a(ϖ)⁻¹]`, for `N` the image of the integral
block upper unitriangular matrices. -/
theorem relIndex_blockCongruenceSubgroup_blockCocharacter (hK : K ⊓ J ≤ Ring.jacobson O)
    (hπ : algebraMap O L π = ϖ)
    (ha : Antitone a) :
    (ConjAct.toConjAct (blockCocharacter b ϖ a) •
        (blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L))).relIndex
        ((blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L))) =
      (ConjAct.toConjAct (blockCocharacter b ϖ a) •
        (unitriangularSubgroup b O).map (GeneralLinearGroup.map (algebraMap O L))).relIndex
        ((unitriangularSubgroup b O).map (GeneralLinearGroup.map (algebraMap O L))) := by
  rw [← (isCosetSystem_blockCongruenceSubgroup_out_mul hK hπ ha).natCard_eq_relIndex,
    ← (Subgroup.isCosetSystem_out_mul _ _ _).natCard_eq_relIndex]

/-- **Products of coset systems at every level `P_b(J, K)`.** Under the hypotheses of
`TauCeti.isCosetSystem_blockCongruenceSubgroup`, with `a'` antitone as well, if `r` and `r'` are
coset systems of `N ν_a(ϖ) N` and `N ν_{a'}(ϖ) N`, then the products `r i * r' j` form a coset
system of `P_b(J, K) ν_{a + a'}(ϖ) P_b(J, K)`. -/
theorem isCosetSystem_blockCongruenceSubgroup_add (hK : K ⊓ J ≤ Ring.jacobson O)
    (hπ : algebraMap O L π = ϖ) {a' : β → ℤ}
    (ha : Antitone a) (ha' : Antitone a') {ι κ : Type*} {r : ι → GL I L} {r' : κ → GL I L}
    (h : Subgroup.IsCosetSystem
      ((unitriangularSubgroup b O).map (GeneralLinearGroup.map (algebraMap O L)))
      ((unitriangularSubgroup b O).map (GeneralLinearGroup.map (algebraMap O L)))
      (blockCocharacter b ϖ a) r)
    (h' : Subgroup.IsCosetSystem
      ((unitriangularSubgroup b O).map (GeneralLinearGroup.map (algebraMap O L)))
      ((unitriangularSubgroup b O).map (GeneralLinearGroup.map (algebraMap O L)))
      (blockCocharacter b ϖ a') r') :
    Subgroup.IsCosetSystem
      ((blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L)))
      ((blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L)))
      (blockCocharacter b ϖ (a + a')) fun p : ι × κ ↦ r p.1 * r' p.2 := by
  -- conjugation by `ν_a(ϖ)` maps `N` into itself, by positivity
  have hpos {c : β → ℤ} (hc : Antitone c) : ∀ x ∈ (unitriangularSubgroup b O).map
      (GeneralLinearGroup.map (algebraMap O L)),
      blockCocharacter b ϖ c * x * (blockCocharacter b ϖ c)⁻¹ ∈
        (unitriangularSubgroup b O).map (GeneralLinearGroup.map (algebraMap O L)) := by
    rintro _ ⟨u, hu, rfl⟩
    exact blockCocharacter_mul_map_mul_inv_mem hπ hc hu
  have hN := h.mul (hpos ha) (hpos ha') h'
  rw [← blockCocharacter_add] at hN
  exact isCosetSystem_blockCongruenceSubgroup hK hπ (ha.add ha') hN

end TauCeti

namespace Representation

open TauCeti

variable {O L I β A W : Type*} [CommRing O] [CommRing L] [Algebra O L] [Fintype I]
  [DecidableEq I] [LinearOrder β] {b : I → β} {J K J' K' : Ideal O} {π : O} {ϖ : Lˣ}
  {a : β → ℤ} [CommSemiring A] [AddCommMonoid W] [Module A W]

/-- **Double coset operators of positive cocharacters at deeper levels.** Let `K ⊓ J` lie in
the Jacobson radical, `J' ≤ J` and `K' ≤ K`, so that `P_b(J', K') ⊆ P_b(J, K)`, let `ϖ` be
the image of `π ∈ O` and `a` be antitone. On the vectors fixed by `P_b(J, K)` of
a representation of `GL_I(L)`, the double coset operators of `ν_a(ϖ)` at the levels
`P_b(J', K')` and `P_b(J, K)` agree: the inclusion of the `P_b(J, K)`-invariants into the
`P_b(J', K')`-invariants intertwines them. -/
theorem doubleCosetOperator_map_blockCongruenceSubgroup_apply_of_le
    (ρ : Representation A (GL I L) W) (hK : K ⊓ J ≤ Ring.jacobson O) (hJ : J' ≤ J)
    (hK' : K' ≤ K) (hπ : algebraMap O L π = ϖ) (ha : Antitone a) {v : W}
    (hv : v ∈ weightSpace (ρ.comp
      ((blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L))).subtype) 1) :
    ρ.doubleCosetOperator
        ((blockCongruenceSubgroup b J' K').map (GeneralLinearGroup.map (algebraMap O L)))
        (blockCocharacter b ϖ a) v =
      ρ.doubleCosetOperator
        ((blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L)))
        (blockCocharacter b ϖ a) v :=
  doubleCosetOperator_apply_eq_of_isCosetSystem
    (Subgroup.map_mono (blockCongruenceSubgroup_mono hJ hK'))
    (isCosetSystem_blockCongruenceSubgroup_out_mul hK hπ ha)
    (isCosetSystem_blockCongruenceSubgroup_out_mul ((inf_le_inf hK' hJ).trans hK) hπ ha) hv

/-- **Multiplicativity of the double coset operators of positive cocharacters at every level.**
Let `K ⊓ J` lie in the Jacobson radical, `ϖ` be the image of `π ∈ O`, and `a`, `a'` be
antitone. Write `𝒫 = P_b(J, K)`. On the vectors fixed by `𝒫` of a representation
of `GL_I(L)`, `[𝒫 ν_a(ϖ) 𝒫] ∘ [𝒫 ν_{a'}(ϖ) 𝒫] = [𝒫 ν_{a + a'}(ϖ) 𝒫]`. In particular these
operators commute with each other on the `𝒫`-invariants
(`Representation.doubleCosetOperator_blockCocharacter_apply_comm`). -/
theorem doubleCosetOperator_blockCocharacter_doubleCosetOperator_blockCocharacter_apply
    (ρ : Representation A (GL I L) W) (hK : K ⊓ J ≤ Ring.jacobson O)
    (hπ : algebraMap O L π = ϖ) {a' : β → ℤ} (ha : Antitone a) (ha' : Antitone a') {v : W}
    (hv : v ∈ weightSpace (ρ.comp
      ((blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L))).subtype) 1) :
    ρ.doubleCosetOperator
        ((blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L)))
        (blockCocharacter b ϖ a)
        (ρ.doubleCosetOperator
          ((blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L)))
          (blockCocharacter b ϖ a') v) =
      ρ.doubleCosetOperator
        ((blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L)))
        (blockCocharacter b ϖ (a + a')) v := by
  have h := isCosetSystem_blockCongruenceSubgroup_add (b := b) hK hπ ha ha'
    (Subgroup.isCosetSystem_out_mul _ _ _) (Subgroup.isCosetSystem_out_mul _ _ _)
  rw [blockCocharacter_add (b := b) ϖ a a'] at h ⊢
  exact doubleCosetOperator_doubleCosetOperator_apply_of_isCosetSystem
    (isCosetSystem_blockCongruenceSubgroup_out_mul hK hπ ha)
    (isCosetSystem_blockCongruenceSubgroup_out_mul hK hπ ha') h hv

/-- **The double coset operators of positive cocharacters commute at every level.** Under the
hypotheses of
`Representation.doubleCosetOperator_blockCocharacter_doubleCosetOperator_blockCocharacter_apply`,
write `𝒫 = P_b(J, K)`. On the vectors fixed by `𝒫` of a representation of `GL_I(L)`,
`[𝒫 ν_a(ϖ) 𝒫] ∘ [𝒫 ν_{a'}(ϖ) 𝒫] = [𝒫 ν_{a'}(ϖ) 𝒫] ∘ [𝒫 ν_a(ϖ) 𝒫]`. -/
theorem doubleCosetOperator_blockCocharacter_apply_comm
    (ρ : Representation A (GL I L) W) (hK : K ⊓ J ≤ Ring.jacobson O)
    (hπ : algebraMap O L π = ϖ) {a' : β → ℤ} (ha : Antitone a) (ha' : Antitone a') {v : W}
    (hv : v ∈ weightSpace (ρ.comp
      ((blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L))).subtype) 1) :
    ρ.doubleCosetOperator
        ((blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L)))
        (blockCocharacter b ϖ a)
        (ρ.doubleCosetOperator
          ((blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L)))
          (blockCocharacter b ϖ a') v) =
      ρ.doubleCosetOperator
        ((blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L)))
        (blockCocharacter b ϖ a')
        (ρ.doubleCosetOperator
          ((blockCongruenceSubgroup b J K).map (GeneralLinearGroup.map (algebraMap O L)))
          (blockCocharacter b ϖ a) v) := by
  rw [doubleCosetOperator_blockCocharacter_doubleCosetOperator_blockCocharacter_apply ρ hK hπ ha
      ha' hv,
    doubleCosetOperator_blockCocharacter_doubleCosetOperator_blockCocharacter_apply ρ hK hπ ha'
      ha hv, add_comm]

end Representation
