/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# Semilinear equivalence of codes

A semilinear monomial transformation applies one automorphism of the alphabet to every
coordinate, rescales by coordinate units, and permutes coordinates. Its induced equivalence
of codes preserves dimension, cardinality, and Hamming data. This
allows conjugate codes over a finite field to be compared without treating field
conjugation as a linear map over that field. Over an alphabet whose only ring automorphism is
the identity, such as `ZMod n`, semilinear equivalence is just monomial equivalence.

Use `TauCeti.semilinearMonomialEquiv u e σ` for the word transformation and
`TauCeti.IsSemilinearEquivalent C D` for the induced relation on codes.
The restriction to codewords is `TauCeti.semilinearCodeEquiv u e σ h`. Invariance of
weight distributions and enumerators is in
`TauCeti.InformationTheory.Coding.Semilinear.WeightEnumerator`.

The conventions extend `TauCeti.monomialEquiv`: the units are applied after the alphabet
automorphism and before relabelling. Codes remain ordinary submodules, and their images
are formed with Mathlib's semilinear `Submodule.map`. When using the semilinear
map projections, make `RingHomInvPair.of_ringEquiv` and
`RingHomInvPair.of_ringEquiv_symm` local instances, as in this file.

The conventions follow Huffman and Pless, *Fundamentals of Error-Correcting Codes*, §1.7.
-/

public section

namespace TauCeti

open Function

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {R ι κ μ : Type*} [CommSemiring R]

/-- Apply `σ` to the alphabet, multiply coordinate `i` by `u i`, then move it to `e i`. -/
def semilinearMonomialEquiv (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R) :
    (ι → R) ≃ₛₗ[(σ : R →+* R)] (κ → R) :=
  { (AddEquiv.piCongrRight fun _ ↦ σ.toAddEquiv).trans (monomialEquiv u e).toAddEquiv with
    map_smul' := by
      intro a x
      ext j
      simp [mul_left_comm] }

/-- At coordinate `j`, apply the alphabet automorphism at `e.symm j`, then multiply by
the unit at that source coordinate. -/
@[simp]
theorem semilinearMonomialEquiv_apply (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (x : ι → R) (j : κ) :
    semilinearMonomialEquiv u e σ x j = (u (e.symm j) : R) * σ (x (e.symm j)) := by
  simp [semilinearMonomialEquiv]

/-- To recover coordinate `i`, read coordinate `e i`, undo its unit scaling, then apply
the inverse alphabet automorphism. -/
@[simp]
theorem semilinearMonomialEquiv_symm_apply (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (y : κ → R) (i : ι) :
    (semilinearMonomialEquiv u e σ).symm y i = σ.symm ((↑(u i)⁻¹ : R) * y (e i)) := by
  simp [semilinearMonomialEquiv]

/-- The identity alphabet automorphism recovers the monomial transformation. -/
@[simp]
theorem semilinearMonomialEquiv_refl (u : ι → Rˣ) (e : ι ≃ κ) :
    semilinearMonomialEquiv u e (RingEquiv.refl R) = monomialEquiv u e := by
  ext x j
  simp only [semilinearMonomialEquiv_apply, RingEquiv.refl_apply]
  exact (monomialEquiv_apply u e x j).symm

/-- The inverse uses the inverse alphabet automorphism and its images of the inverse units. -/
theorem semilinearMonomialEquiv_symm_apply_eq_apply (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (y : κ → R) :
    (semilinearMonomialEquiv u e σ).symm y =
      semilinearMonomialEquiv
        (fun j ↦ Units.map σ.symm.toMonoidHom (u (e.symm j))⁻¹) e.symm σ.symm y := by
  apply funext
  intro i
  simp only [semilinearMonomialEquiv_apply, semilinearMonomialEquiv_symm_apply]
  simp

/-- Composition conjugates the first scaling by the second alphabet automorphism. -/
@[simp]
theorem semilinearMonomialEquiv_trans_apply (u : ι → Rˣ) (v : κ → Rˣ)
    (e : ι ≃ κ) (f : κ ≃ μ) (σ τ : R ≃+* R) (x : ι → R) :
    semilinearMonomialEquiv v f τ (semilinearMonomialEquiv u e σ x) =
      semilinearMonomialEquiv
        (fun i ↦ v (e i) * Units.map τ.toMonoidHom (u i)) (e.trans f) (σ.trans τ) x := by
  apply funext
  intro j
  simp only [semilinearMonomialEquiv_apply]
  simp [mul_assoc]

/-- Semilinear monomial transformations transport support by their coordinate equivalence. -/
@[simp]
theorem support_semilinearMonomialEquiv (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (x : ι → R) : support (semilinearMonomialEquiv u e σ x) = e '' support x := by
  rw [Equiv.image_eq_preimage_symm]
  ext j
  simp [Units.mul_right_eq_zero]

section Hamming

variable [Fintype ι] [Fintype κ] [DecidableEq R]

/-- A semilinear monomial transformation preserves Hamming weight. -/
@[simp]
theorem hammingNorm_semilinearMonomialEquiv (u : ι → Rˣ)
    (e : ι ≃ κ) (σ : R ≃+* R) (x : ι → R) :
    hammingNorm (semilinearMonomialEquiv u e σ x) = hammingNorm x := by
  have h : semilinearMonomialEquiv u e σ x = monomialEquiv u e (fun i ↦ σ (x i)) := by
    ext j
    simp
  rw [h, hammingNorm_monomialEquiv]
  exact hammingNorm_comp (fun _ ↦ σ) (fun _ ↦ σ.injective) (fun _ ↦ σ.map_zero)

/-- A semilinear monomial transformation preserves Hamming distance. -/
@[simp]
theorem hammingDist_semilinearMonomialEquiv (u : ι → Rˣ)
    (e : ι ≃ κ) (σ : R ≃+* R) (x y : ι → R) :
    hammingDist (semilinearMonomialEquiv u e σ x) (semilinearMonomialEquiv u e σ y) =
      hammingDist x y := by
  have h (z : ι → R) :
      semilinearMonomialEquiv u e σ z = monomialEquiv u e (fun i ↦ σ (z i)) := by
    ext j
    simp
  rw [h, h, hammingDist_monomialEquiv]
  exact hammingDist_comp (fun _ ↦ σ) (fun _ ↦ σ.injective)

end Hamming

/-- Codes are semilinearly equivalent when a semilinear monomial transformation carries
one onto the other. The alphabet automorphism is shared by all coordinates. -/
def IsSemilinearEquivalent (C : Submodule R (ι → R)) (D : Submodule R (κ → R)) : Prop :=
  ∃ (σ : R ≃+* R) (u : ι → Rˣ) (e : ι ≃ κ),
    C.map (semilinearMonomialEquiv u e σ).toLinearMap = D

variable {C : Submodule R (ι → R)} {D : Submodule R (κ → R)}
  {E : Submodule R (μ → R)}

/-- Characterize semilinear equivalence by a semilinear image equality. -/
theorem isSemilinearEquivalent_iff : IsSemilinearEquivalent C D ↔
    ∃ (σ : R ≃+* R) (u : ι → Rˣ) (e : ι ≃ κ),
      C.map (semilinearMonomialEquiv u e σ).toLinearMap = D := Iff.rfl

/-- A semilinear monomial transformation mapping one code onto another restricts to a
semilinear equivalence between their codewords. -/
def semilinearCodeEquiv (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (h : C.map (semilinearMonomialEquiv u e σ).toLinearMap = D) :
    C ≃ₛₗ[(σ : R →+* R)] D :=
  (semilinearMonomialEquiv u e σ).ofSubmodules C D h

/-- The induced code equivalence acts by the ambient semilinear monomial transformation. -/
@[simp]
theorem coe_semilinearCodeEquiv_apply (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (h : C.map (semilinearMonomialEquiv u e σ).toLinearMap = D) (x : C) :
    (semilinearCodeEquiv u e σ h x : κ → R) = semilinearMonomialEquiv u e σ x := by
  simp only [semilinearCodeEquiv, LinearEquiv.ofSubmodules_apply]

/-- The inverse code equivalence acts by the inverse ambient semilinear transformation. -/
@[simp]
theorem coe_semilinearCodeEquiv_symm_apply (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R)
    (h : C.map (semilinearMonomialEquiv u e σ).toLinearMap = D) (y : D) :
    ((semilinearCodeEquiv u e σ h).symm y : ι → R) =
      (semilinearMonomialEquiv u e σ).symm y := by
  simp only [semilinearCodeEquiv, LinearEquiv.ofSubmodules_symm_apply]

/-- Monomial equivalence is semilinear equivalence with the identity alphabet automorphism. -/
theorem IsMonomialEquivalent.isSemilinearEquivalent (h : IsMonomialEquivalent C D) :
    IsSemilinearEquivalent C D := by
  obtain ⟨u, e, he⟩ := isMonomialEquivalent_iff.mp h
  exact ⟨RingEquiv.refl R, u, e, by simpa using he⟩

/-- Semilinear equivalence of codes is reflexive. -/
@[refl]
theorem IsSemilinearEquivalent.refl (C : Submodule R (ι → R)) :
    IsSemilinearEquivalent C C := (IsMonomialEquivalent.refl C).isSemilinearEquivalent

/-- Semilinear equivalence of codes is symmetric. -/
@[symm]
theorem IsSemilinearEquivalent.symm (h : IsSemilinearEquivalent C D) :
    IsSemilinearEquivalent D C := by
  obtain ⟨σ, u, e, he⟩ := h
  refine ⟨σ.symm, (fun j ↦ Units.map σ.symm.toMonoidHom (u (e.symm j))⁻¹), e.symm, ?_⟩
  have hinv := (Submodule.map_symm_eq_iff (semilinearMonomialEquiv u e σ)).2 he
  convert hinv using 1
  ext x
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap,
      semilinearMonomialEquiv_symm_apply_eq_apply]

/-- Semilinear equivalence of codes is transitive. -/
@[trans]
theorem IsSemilinearEquivalent.trans (h : IsSemilinearEquivalent C D)
    (h' : IsSemilinearEquivalent D E) : IsSemilinearEquivalent C E := by
  obtain ⟨σ, u, e, rfl⟩ := h
  obtain ⟨τ, v, f, rfl⟩ := h'
  refine ⟨σ.trans τ, (fun i ↦ v (e i) * Units.map τ.toMonoidHom (u i)), e.trans f, ?_⟩
  ext z
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, semilinearMonomialEquiv_trans_apply u v e f σ τ x⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
    exact ⟨x, hx, (semilinearMonomialEquiv_trans_apply u v e f σ τ x).symm.trans hz⟩

/-- Semilinearly equivalent codes have the same cardinality. -/
theorem IsSemilinearEquivalent.card_eq (h : IsSemilinearEquivalent C D) :
    Nat.card C = Nat.card D := by
  obtain ⟨σ, u, e, rfl⟩ := h
  exact Nat.card_congr ((semilinearMonomialEquiv u e σ).submoduleMap C).toEquiv

/-- Semilinearly equivalent codes have the same dimension. -/
theorem IsSemilinearEquivalent.finrank_eq (h : IsSemilinearEquivalent C D) :
    Module.finrank R C = Module.finrank R D := by
  obtain ⟨σ, u, e, rfl⟩ := h
  let g := (semilinearMonomialEquiv u e σ).submoduleMap C
  simpa only [Cardinal.toNat_lift, Module.finrank] using congrArg Cardinal.toNat
    (lift_rank_eq_of_equiv_equiv σ g.toAddEquiv σ.bijective (fun r x ↦ g.map_smulₛₗ r x))

section Invariants

variable [Fintype ι] [Fintype κ] [DecidableEq R]

/-- Semilinearly equivalent codes have the same minimum Hamming distance. -/
theorem IsSemilinearEquivalent.hammingMinDist_eq (h : IsSemilinearEquivalent C D) :
    (C : Set (ι → R)).hammingMinDist = (D : Set (κ → R)).hammingMinDist := by
  obtain ⟨σ, u, e, rfl⟩ := h
  exact (Set.hammingMinDist_image _
    (fun x _ y _ _ ↦ hammingDist_semilinearMonomialEquiv u e σ x y)).symm

end Invariants

section TrivialAutomorphisms

variable [Subsingleton (R ≃+* R)]

/-- When the identity is the only ring automorphism of the alphabet, as for `ZMod n`, semilinear
equivalence is monomial equivalence. -/
@[simp]
theorem isSemilinearEquivalent_iff_isMonomialEquivalent :
    IsSemilinearEquivalent C D ↔ IsMonomialEquivalent C D := by
  refine ⟨?_, IsMonomialEquivalent.isSemilinearEquivalent⟩
  rintro ⟨σ, u, e, h⟩
  obtain rfl := Subsingleton.elim σ (RingEquiv.refl R)
  exact isMonomialEquivalent_iff.mpr ⟨u, e, by simpa using h⟩

end TrivialAutomorphisms

end TauCeti
