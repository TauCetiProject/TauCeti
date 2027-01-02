/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Levi.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.DominantRepresentative
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ParabolicQuotient
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Automorphism
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.MinimalCosetRep

/-!
# Factoring a Weyl group element along the stabilizer of a dominant weight

Let `b` be a base of a finite reduced crystallographic root pairing with Weyl group `W`, and let `w`
be an element of `W`. Two dominant weights `x` and `c` determine a factorization of `w` into two
elements whose lengths add up. Write `w = v z` with `z` in the stabilizer `W_x` of `x` and `v`
minimal in its coset `v W_x`. The weight

`β = x + v⁻¹ c`

is in general not dominant. Let `γ` be its dominant representative, and let `t` be the element of
`W` with `β = t γ` that is minimal in its coset modulo the stabilizer of `γ`. Then
`w = (v t) (t⁻¹ z)` and

`ℓ(v t) + ℓ(t⁻¹ z) = ℓ(w)`.

The reason is that the inversions of `t⁻¹` are the positive roots whose coroot is negative on `β`.
Since `x` and `c` are dominant, the coroot of a positive root `α` can be negative on `β` only if
`v α` is negative and `α^∨` does not vanish on `x`. So the inversions of `t⁻¹` are inversions of
`v`, which gives `ℓ(v t) = ℓ(v) - ℓ(t)`, and `t⁻¹` is minimal in its coset `t⁻¹ W_x`, which gives
`ℓ(t⁻¹ z) = ℓ(t) + ℓ(z)`.

For the root system dual to that of a quasi-split group, `x = λ - ρ_J^∨` and `c = σ⁻¹ ρ_J^∨`, this
is the finite part of He's factorization of a shrunken element of the Iwahori–Weyl group.

## Main definitions

* `RootPairing.Base.StabilizerFactorization`: the elements `v`, `z` and `t` with their
  characterizing properties. The weights `x` and `c` are arbitrary, and the data exist and are
  unique (the instance `Unique`).
* `RootPairing.Base.StabilizerFactorization.weight` and
  `RootPairing.Base.StabilizerFactorization.dominantWeight`: the weights `β` and `γ`.

## Main results

* `RootPairing.Base.StabilizerFactorization.dominantWeight_sub_mem_rootSpan`: for integral `x` and
  `c`, the weight `γ` is congruent to `x + c` modulo the root lattice.
* `RootPairing.Base.StabilizerFactorization.inversions_transport_inv_subset`: the inversions of
  `t⁻¹` are inversions of `v`.
* `RootPairing.Base.StabilizerFactorization.length_add_length`: **the lengths of `v t` and `t⁻¹ z`
  add up to that of `w`**.
* `RootPairing.Base.StabilizerFactorization.right_inv_mul_transport_smul_dominantWeight` and
  `RootPairing.Base.StabilizerFactorization.length_mul_right_inv_mul_transport_add_length`: the
  element `τ = z⁻¹ t` carries `γ` to `x + w⁻¹ c`, and `ℓ(w τ) + ℓ(τ) = ℓ(w)`.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §5.4.
-/

public section

open Set TauCeti

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N}

section Structure

variable [CharZero R] [IsDomain R] [Preorder R] [Finite ι] [P.IsCrystallographic] [P.IsReduced]

/-- The factorization data of an element `w` of the Weyl group for the weights `x` and `c`: a
factorization `w = v z` with `v` minimal in its coset modulo the standard parabolic subgroup of the
walls through `x` and `z` in that subgroup, and the element `t` carrying a dominant weight to
`x + v⁻¹ c` that is minimal in its coset modulo the walls through this dominant weight. -/
@[ext]
structure StabilizerFactorization (b : P.Base) (w : P.weylGroup) (x c : M) where
  /-- The minimal coset representative `v`. -/
  left : P.weylGroup
  /-- The factor `z` in the parabolic subgroup of the walls through `x`. -/
  right : P.weylGroup
  /-- The element `t` carrying the dominant weight to `x + v⁻¹ c`. -/
  transport : P.weylGroup
  isMinimalCosetRep_left : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b x) left
  right_mem : right ∈ (weylCoxeterSystem P b).parabolic (P.wallIndices b x)
  left_mul_right : left * right = w
  mem_dominantChamber : transport⁻¹ • (x + left⁻¹ • c) ∈ dominantChamber P b
  isMinimalCosetRep_transport : (weylCoxeterSystem P b).IsMinimalCosetRep
    (P.wallIndices b (transport⁻¹ • (x + left⁻¹ • c))) transport

namespace StabilizerFactorization

variable {b : P.Base} {w : P.weylGroup} {x c : M}

attribute [simp] left_mul_right

/-- The weight `β = x + v⁻¹ c`. -/
noncomputable def weight (F : b.StabilizerFactorization w x c) : M := x + F.left⁻¹ • c

/-- The weight `β` is `x + v⁻¹ c`, by definition. -/
theorem weight_def (F : b.StabilizerFactorization w x c) : F.weight = x + F.left⁻¹ • c := (rfl)

/-- The dominant weight `γ = t⁻¹ β` in the orbit of `β`. -/
noncomputable def dominantWeight (F : b.StabilizerFactorization w x c) : M :=
  F.transport⁻¹ • F.weight

/-- The weight `γ` is `t⁻¹ β`, by definition. -/
theorem dominantWeight_def (F : b.StabilizerFactorization w x c) :
    F.dominantWeight = F.transport⁻¹ • F.weight := (rfl)

/-- The weight `γ` is dominant. -/
theorem dominantWeight_mem_dominantChamber (F : b.StabilizerFactorization w x c) :
    F.dominantWeight ∈ dominantChamber P b :=
  F.mem_dominantChamber

/-- The element `t` carries `γ` to `β`. -/
@[simp]
theorem transport_smul_dominantWeight (F : b.StabilizerFactorization w x c) :
    F.transport • F.dominantWeight = F.weight :=
  smul_inv_smul _ _

/-- The factor `z` fixes the weight `x`. -/
@[simp]
theorem right_smul (F : b.StabilizerFactorization w x c) : F.right • x = x :=
  P.parabolic_wallIndices_le_stabilizer b x F.right_mem

/-- The elements `v t` and `t⁻¹ z` multiply to `w`. -/
theorem left_mul_transport_mul (F : b.StabilizerFactorization w x c) :
    F.left * F.transport * (F.transport⁻¹ * F.right) = w := by
  rw [mul_assoc, mul_inv_cancel_left, F.left_mul_right]

/-- The element `z⁻¹ t` carries `γ` to `x + w⁻¹ c`, because `z` fixes `x`. -/
theorem right_inv_mul_transport_smul_dominantWeight (F : b.StabilizerFactorization w x c) :
    (F.right⁻¹ * F.transport) • F.dominantWeight = x + w⁻¹ • c := by
  rw [mul_smul, transport_smul_dominantWeight, weight_def, smul_add,
    inv_smul_eq_iff.2 F.right_smul.symm, smul_smul, ← mul_inv_rev, F.left_mul_right]

/-- The coroot of `α` takes the value `⟨x, α^∨⟩ + ⟨c, (v α)^∨⟩` on `β`. -/
theorem coroot'_weight (F : b.StabilizerFactorization w x c) (i : ι) :
    P.coroot' i F.weight = P.coroot' i x + P.coroot' (P.weylGroupToPerm F.left i) c := by
  rw [weight_def, map_add, ← P.coroot'_weylGroupToPerm_smul F.left i (_ • c), smul_inv_smul]

end StabilizerFactorization

end Structure

namespace StabilizerFactorization

variable [LinearOrder R] [IsStrictOrderedRing R] [Finite ι] [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {w : P.weylGroup} {x c : M}

/-- The weight `γ` is the dominant representative of `β`. -/
theorem dominantWeight_eq_dominantRepresentative (F : b.StabilizerFactorization w x c) :
    F.dominantWeight = P.dominantRepresentative b F.weight :=
  eq_dominantRepresentative_iff.mpr
    ⟨⟨F.transport⁻¹, rfl⟩, F.dominantWeight_mem_dominantChamber⟩

/-- **For integral `x` and `c`, the weight `γ` is congruent to `x + c` modulo the root lattice.** -/
theorem dominantWeight_sub_mem_rootSpan (F : b.StabilizerFactorization w x c)
    (hx : x ∈ P.flip.coweightLattice) (hc : c ∈ P.flip.coweightLattice) :
    F.dominantWeight - (x + c) ∈ P.rootSpan ℤ := by
  have hc' : F.left⁻¹ • c ∈ P.flip.coweightLattice := by
    rw [Subgroup.smul_def]
    exact Equiv.smul_mem_coweightLattice_flip _ hc
  -- Compare `v⁻¹ c` and `c` through their common dominant representative.
  have h₁ := dominantRepresentative_sub_self_mem_rootSpan b hc
  have h₂ := dominantRepresentative_sub_self_mem_rootSpan b hc'
  rw [dominantRepresentative_weylGroup_smul] at h₂
  have h₃ := dominantRepresentative_sub_self_mem_rootSpan b (add_mem hx hc')
  rw [← weight_def, ← dominantWeight_eq_dominantRepresentative, weight_def] at h₃
  convert add_mem h₃ (sub_mem h₁ h₂) using 1
  abel

variable (b w x c) in
/-- **The factorization data exist and are unique**, for all weights `x` and `c`. -/
noncomputable instance : Unique (b.StabilizerFactorization w x c) := by
  have : Nonempty (b.StabilizerFactorization w x c) := by
    obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, -⟩ :=
      (weylCoxeterSystem P b).existsUnique_isMinimalCosetRep_mul (P.wallIndices b x) w
    obtain ⟨g, hg⟩ := P.dominantRepresentative_mem_orbit b (x + u⁻¹ • c)
    have hdom := P.dominantRepresentative_mem_dominantChamber b (x + u⁻¹ • c)
    obtain ⟨t, ⟨ht, htg⟩, -⟩ := existsUnique_isMinimalCosetRep_smul_eq hdom g⁻¹
    have h : t⁻¹ • (x + u⁻¹ • c) = P.dominantRepresentative b (x + u⁻¹ • c) := by
      rw [inv_smul_eq_iff, htg, ← hg]
      exact (inv_smul_smul g _).symm
    exact ⟨⟨u, v, t, hu, hv, huv.symm, h ▸ hdom, h ▸ ht⟩⟩
  have : Subsingleton (b.StabilizerFactorization w x c) := ⟨fun F G ↦ by
    obtain ⟨hl, hr⟩ := Prod.ext_iff.mp
      (((weylCoxeterSystem P b).existsUnique_isMinimalCosetRep_mul (P.wallIndices b x) w).unique
        (y₁ := (F.left, F.right)) (y₂ := (G.left, G.right))
        ⟨F.isMinimalCosetRep_left, F.right_mem, F.left_mul_right.symm⟩
        ⟨G.isMinimalCosetRep_left, G.right_mem, G.left_mul_right.symm⟩)
    have hw : F.weight = G.weight := by rw [weight_def, weight_def, show F.left = G.left from hl]
    have hd : F.dominantWeight = G.dominantWeight := by
      rw [dominantWeight_eq_dominantRepresentative, dominantWeight_eq_dominantRepresentative, hw]
    refine StabilizerFactorization.ext hl hr
      (eq_of_isMinimalCosetRep_of_smul_eq F.dominantWeight_mem_dominantChamber
        F.isMinimalCosetRep_transport ?_ ?_)
    · rw [hd]
      exact G.isMinimalCosetRep_transport
    · rw [F.transport_smul_dominantWeight, hd, G.transport_smul_dominantWeight, hw]⟩
  exact uniqueOfSubsingleton (Classical.arbitrary _)

/-- The inversions of `t⁻¹` are the positive roots whose coroot is negative on `β`. -/
theorem inversions_transport_inv (F : b.StabilizerFactorization w x c) :
    inversions P b F.transport⁻¹ = {i | b.IsPos i ∧ P.coroot' i F.weight < 0} := by
  have := P.flip_isReduced
  rw [← setOf_isPos_and_coroot'_smul_neg_eq_inversions_inv F.dominantWeight_mem_dominantChamber
    F.isMinimalCosetRep_transport, transport_smul_dominantWeight]

/-- **The inversions of `t⁻¹` are inversions of `v`**, for dominant `x` and `c`. -/
theorem inversions_transport_inv_subset (F : b.StabilizerFactorization w x c)
    (hx : x ∈ dominantChamber P b) (hc : c ∈ dominantChamber P b) :
    inversions P b F.transport⁻¹ ⊆ inversions P b F.left := by
  have := P.flip_isReduced
  rw [mem_dominantChamber_iff_forall_mem_posRoots] at hx hc
  intro i hi
  rw [inversions_transport_inv, mem_ofPred_eq, coroot'_weight] at hi
  refine (mem_inversions P b _ i).mpr ⟨hi.1, fun h ↦ hi.2.not_ge ?_⟩
  exact add_nonneg (hx i ((mem_posRoots P b i).mpr hi.1)) (hc _ ((mem_posRoots P b _).mpr h))

/-- The element `t⁻¹` is minimal in its coset modulo the walls through `x`, for dominant `c`. -/
theorem isMinimalCosetRep_transport_inv (F : b.StabilizerFactorization w x c)
    (hc : c ∈ dominantChamber P b) :
    (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b x) F.transport⁻¹ := by
  have := P.flip_isReduced
  rw [isMinimalCosetRep_iff_forall_mem_isPos]
  intro j hj
  by_contra h
  have hj' := b.isPos_of_mem_support j.property
  have hmem : (j : ι) ∈ inversions P b F.transport⁻¹ := (mem_inversions P b _ _).mpr ⟨hj', h⟩
  rw [inversions_transport_inv, mem_ofPred_eq, coroot'_weight, mem_wallIndices.mp hj,
    zero_add] at hmem
  exact hmem.2.not_ge ((mem_dominantChamber_iff_forall_mem_posRoots P b).mp hc _
    ((mem_posRoots P b _).mpr
      (isMinimalCosetRep_iff_forall_mem_isPos.mp F.isMinimalCosetRep_left j hj)))

/-- The length of `t⁻¹ z` is `ℓ(t) + ℓ(z)`, for dominant `c`. -/
theorem length_transport_inv_mul_right (F : b.StabilizerFactorization w x c)
    (hc : c ∈ dominantChamber P b) :
    (weylCoxeterSystem P b).length (F.transport⁻¹ * F.right) =
      (weylCoxeterSystem P b).length F.transport + (weylCoxeterSystem P b).length F.right := by
  rw [(weylCoxeterSystem P b).length_mul_of_isMinimalCosetRep
    (F.isMinimalCosetRep_transport_inv hc) F.right_mem, CoxeterSystem.length_inv]

/-- The length of `v t` is `ℓ(v) - ℓ(t)`, for dominant `x` and `c`. -/
theorem length_left_mul_transport_add_length_transport (F : b.StabilizerFactorization w x c)
    (hx : x ∈ dominantChamber P b) (hc : c ∈ dominantChamber P b) :
    (weylCoxeterSystem P b).length (F.left * F.transport) +
        (weylCoxeterSystem P b).length F.transport =
      (weylCoxeterSystem P b).length F.left := by
  simpa only [length_weylCoxeterSystem_eq] using
    ncard_inversions_mul_add_ncard_inversions (F.inversions_transport_inv_subset hx hc)

/-- **The lengths of `t⁻¹ z` and `v t` add up to that of `w = (v t) (t⁻¹ z)`**, for dominant `x` and
`c`. -/
theorem length_add_length
    (F : b.StabilizerFactorization w x c)
    (hx : x ∈ dominantChamber P b) (hc : c ∈ dominantChamber P b) :
    (weylCoxeterSystem P b).length (F.transport⁻¹ * F.right) +
        (weylCoxeterSystem P b).length (F.left * F.transport) =
      (weylCoxeterSystem P b).length w := by
  have h₁ := F.length_transport_inv_mul_right hc
  have h₂ := F.length_left_mul_transport_add_length_transport hx hc
  have h₃ := (weylCoxeterSystem P b).length_mul_of_isMinimalCosetRep F.isMinimalCosetRep_left
    F.right_mem
  rw [F.left_mul_right] at h₃
  omega

/-- **Right multiplication of `w` by `z⁻¹ t` cancels exactly the length of `z⁻¹ t`**, for dominant
`x` and `c`. -/
theorem length_mul_right_inv_mul_transport_add_length (F : b.StabilizerFactorization w x c)
    (hx : x ∈ dominantChamber P b) (hc : c ∈ dominantChamber P b) :
    (weylCoxeterSystem P b).length (w * (F.right⁻¹ * F.transport)) +
        (weylCoxeterSystem P b).length (F.right⁻¹ * F.transport) =
      (weylCoxeterSystem P b).length w := by
  have h := F.length_add_length hx hc
  rw [← CoxeterSystem.length_inv, mul_inv_rev, inv_inv] at h
  rw [← mul_assoc, ← eq_mul_inv_of_mul_eq F.left_mul_right, add_comm, h]

end StabilizerFactorization

end RootPairing.Base
