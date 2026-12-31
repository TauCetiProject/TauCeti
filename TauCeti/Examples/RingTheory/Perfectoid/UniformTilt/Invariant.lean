/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RingTheory.Huber.Pair.Invariant
public import TauCeti.RingTheory.Perfectoid.Invariant
public import TauCeti.RingTheory.Perfectoid.UniformTilt.OfHom
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Pair.Invariant

/-!
# Checks for invariants of tilted pairs

We specialize the comparison to a perfectoid ring, with no separate hypotheses on the
fixed ring or either tilt. A trivial action makes the tilted inclusion an isomorphism.
For the swap action the compatible idempotent `(1, 0)` is moved, whereas a diagonal
sequence is recovered coordinate by coordinate from the tilt of the invariants.
-/

public section

open CategoryTheory TauCeti.Huber TauCeti.Perfectoid

namespace TauCeti.Examples.InvariantPair

variable (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [UniformSpace A]
  [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]

section Group

variable (G : Type*) [Group G] [Finite G] [MulSemiringAction G A] [ContinuousConstSMul G A]

-- Perfectoidness supplies both Tate tilts, and sharp commutes with the comparison.
example [IsPerfectoidTateRing p A] (P : Pair A) :
    letI := IsPerfectoidTateRing.isUniform p (R := A)
    letI : Fact (IsTopologicallyNilpotent (p : A)) :=
      ⟨IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p⟩
    letI := (RingHom.id A).isTateRing_uniformTilt (p := p) continuous_id
    letI := (RingHom.id (FixedPoints.subring A G)).isTateRing_uniformTilt (p := p) continuous_id
    ∀ x : uniformTilt p (FixedPoints.subring A G),
      uniformTilt.coeff p A 0 ((P.tiltInvariantPairIso p G).hom.hom.toRingHom x) =
        (uniformTilt.coeff p (FixedPoints.subring A G) 0 x : A) := by
  intros
  simp

variable [IsUniform A] [Fact (IsTopologicallyNilpotent (p : A))]

-- Stability of the integral elements passes to the tilted pair.
example [IsTateRing (uniformTilt p A)] (P : Pair A) [IsInvariantSubring G P.plus] :
    IsInvariantSubring G (P.tilt (p := p)).plus := by
  rw [Pair.tilt_plus]
  infer_instance

-- A single moved coordinate prevents the sequence from being fixed.
example (g : G) (x : uniformTilt p A) (n : ℕ)
    (h : g • uniformTilt.coeff p A n x ≠ uniformTilt.coeff p A n x) : g • x ≠ x := by
  intro hx
  exact h (by rw [← uniformTilt.coeff_smul, hx])

-- Triviality on the ring implies triviality on all compatible sequences.
example (h : ∀ (g : G) (a : A), g • a = a) (g : G) (x : uniformTilt p A) : g • x = x :=
  uniformTilt.ext fun n ↦ by rw [uniformTilt.coeff_smul, h]

example [IsTateRing (uniformTilt p A)] [IsTateRing (uniformTilt p (FixedPoints.subring A G))]
    (h : ∀ (g : G) (a : A), g • a = a) (P : Pair A) :
    IsIso (HuberPairCat.ofHom ((invariantPair.inclusion G P).tilt (p := p))) := by
  rw [← Pair.tiltInvariantPairIso_hom_inclusion, isIso_comp_left_iff]
  let Q := P.tilt (p := p)
  let f : Q.Hom (invariantPair G Q) :=
    { toRingHom := (RingHom.id _).codRestrict _ fun x ↦
        uniformTilt.mem_fixedPoints_iff.mpr fun _ g ↦ h g _
      continuous_toRingHom := continuous_id.subtype_mk _
      map_mem_plus := fun _ hx ↦ mem_invariantPair_plus.mpr hx }
  refine ⟨HuberPairCat.ofHom f, ?_, ?_⟩ <;> ext x <;>
    simp [f, Algebra.algebraMap_ofSubring, RingHom.codRestrict_apply]

end Group

section Swap

variable [IsUniform A] [Fact (IsTopologicallyNilpotent (p : A × A))]

-- The action really swaps the two idempotents, even at residue characteristic two.
example :
    (⟨swap, Subgroup.mem_zpowers _⟩ : Swap A) •
      (uniformTilt.mk (fun _ ↦ (1, 0)) (fun _ ↦ by simp [(Fact.out : p.Prime).ne_zero]) :
        uniformTilt p (A × A)) =
      uniformTilt.mk (fun _ ↦ (0, 1)) (fun _ ↦ by simp [(Fact.out : p.Prime).ne_zero]) := by
  apply uniformTilt.ext
  intro n
  simp [Subgroup.smul_def, swap_apply]

-- For the swap the image in the ambient tilt is exactly the diagonal sequences.
example (x : uniformTilt p (A × A)) :
    (∃ y, (uniformTilt.fixedPointsEquiv p (A × A) (Swap A) y : uniformTilt p (A × A)) = x) ↔
      ∀ n, (uniformTilt.coeff p (A × A) n x).1 = (uniformTilt.coeff p (A × A) n x).2 := by
  simp only [← mem_fixedPoints_swap, ← uniformTilt.mem_fixedPoints_iff]
  constructor
  · rintro ⟨y, rfl⟩
    exact Subtype.property _
  · intro hx
    let e := uniformTilt.fixedPointsEquiv p (A × A) (Swap A)
    exact ⟨_, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩

end Swap

end TauCeti.Examples.InvariantPair
