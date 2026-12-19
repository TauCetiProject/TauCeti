/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-!
# Finite semilinear descent and Hilbert 90 for the general linear group

Let a finite group act faithfully on a field by automorphisms. The fixed vectors of a
semilinear action span the vector space, without any restriction on its dimension.
For the entrywise action on the general linear group, every cocycle is a coboundary.

## Main results

* `TauCeti.span_range_sum_eq_top_of_smul`: spanning by sums of semilinear functions.
* `TauCeti.span_fixed_eq_top`: spanning by the fixed vectors of a semilinear action.
* `TauCeti.span_cocycleSum_eq_top`: spanning by sums of twisted vectors.
* `TauCeti.exists_isUnit_cocycleSum`: existence of an invertible sum of twisted matrices.
* `TauCeti.exists_mul_map_eq_of_gl_cocycle`: nonabelian Hilbert 90.

## References

* J.-P. Serre, *Local Fields*, Chapter X.
* Fargues–Fontaine, §8.2.3, Definition 8.2.5.
-/

public section

namespace TauCeti

open Matrix

variable {G L V : Type*} [Monoid G] [Field L] [MulSemiringAction G L]
  [AddCommGroup V] [Module L V]

/-- For a finite monoid acting faithfully on a field, sums of functions with the prescribed
scalar twists span the vector space if the function at the identity is the identity. -/
theorem span_range_sum_eq_top_of_smul [Fintype G] [FaithfulSMul G L]
    (φ : G → V → V)
    (hsmul : ∀ (g : G) (a : L) (v : V), φ g (a • v) = (g • a) • φ g v)
    (hone : ∀ v, φ 1 v = v) :
    Submodule.span L (Set.range fun v => ∑ g, φ g v) = ⊤ := by
  classical
  by_contra hne
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  apply hf
  let χ : G → (L →* L) := fun g => (MulSemiringAction.toRingHom G L g : L →* L)
  have hχ : Function.Injective χ := by
    intro g h e
    apply eq_of_smul_eq_smul (α := L)
    intro a
    exact DFunLike.congr_fun e a
  have hli := (linearIndependent_monoidHom L L).comp χ hχ
  refine LinearMap.ext fun v => ?_
  have hrel : ∑ g, f (φ g v) • ((χ g : L →* L) : L → L) = 0 := by
    funext a
    have hzero : f (∑ g, φ g (a • v)) = 0 :=
      LinearMap.mem_ker.1 (hle (Submodule.subset_span ⟨a • v, rfl⟩))
    simp only [map_sum, hsmul, map_smul, smul_eq_mul] at hzero
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hzero]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [χ, mul_comm]
  have h := Fintype.linearIndependent_iff.1 hli _ hrel 1
  simpa [hone] using h

variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ L]

/-- For a finite group acting faithfully on a field, the fixed vectors of a semilinear group
action span the vector space over that field. -/
theorem span_fixed_eq_top [Finite Γ] [FaithfulSMul Γ L]
    (φ : ∀ g : Γ, V →ₛₗ[MulSemiringAction.toRingHom Γ L g] V)
    (hone : ∀ v, φ 1 v = v) (hmul : ∀ g h v, φ g (φ h v) = φ (g * h) v) :
    Submodule.span L {v | ∀ g, φ g v = v} = ⊤ := by
  classical
  let := Fintype.ofFinite Γ
  -- The ring homomorphism of the scalar action evaluates to scalar multiplication.
  have hspan := span_range_sum_eq_top_of_smul (fun g v => φ g v)
    (fun g a v => (φ g).map_smulₛₗ a v) hone
  apply top_unique
  rw [← hspan]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨v, rfl⟩
  apply Submodule.subset_span
  intro g
  simp only [map_sum, hmul]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)

variable {n : ℕ}

/-- For a finite monoid acting faithfully on a field, the sums of twisted vectors associated
with a family of square matrices span the vector space if the family takes the identity
to the identity matrix. -/
theorem span_cocycleSum_eq_top [Fintype G] [FaithfulSMul G L]
    (c : G → Matrix (Fin n) (Fin n) L)
    (hc1 : c 1 = 1) :
    Submodule.span L (Set.range fun v : Fin n → L =>
      ∑ g, c g *ᵥ (fun i => g • v i)) = ⊤ := by
  apply span_range_sum_eq_top_of_smul
  · intro g a v
    rw [← Matrix.mulVec_smul]
    congr 1
    funext i
    simp [smul_mul']
  · intro v
    simp [hc1]

/-- For a finite monoid acting faithfully on a field and a family of square matrices taking
the identity to the identity matrix, some sum of twisted matrices is invertible. -/
theorem exists_isUnit_cocycleSum [Fintype G] [FaithfulSMul G L]
    (c : G → Matrix (Fin n) (Fin n) L) (hc1 : c 1 = 1) :
    ∃ B : Matrix (Fin n) (Fin n) L, IsUnit
      (∑ g, c g * RingHom.mapMatrix (MulSemiringAction.toRingHom G L g) B) := by
  classical
  set Φ : (Fin n → L) → (Fin n → L) := fun v =>
    ∑ g, c g *ᵥ (fun i => g • v i) with hΦ
  -- The range of the named function is the range in the spanning lemma.
  have hspan : Submodule.span L (Set.range Φ) = ⊤ := span_cocycleSum_eq_top c hc1
  obtain ⟨ι, a, -, hsp, hli⟩ := exists_linearIndependent' L Φ
  rw [hspan] at hsp
  let b : Module.Basis ι L (Fin n → L) := Module.Basis.mk hli hsp.ge
  let : Finite ι := Module.Finite.finite_basis b
  let := Fintype.ofFinite ι
  have hcard : Fintype.card ι = n := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let B : Matrix (Fin n) (Fin n) L := Matrix.of fun i j => a (e j) i
  let X : Matrix (Fin n) (Fin n) L :=
    ∑ g, c g * RingHom.mapMatrix (MulSemiringAction.toRingHom G L g) B
  have hcol : ∀ j, X *ᵥ Pi.single j 1 = Φ (a (e j)) := by
    intro j
    simp only [X, hΦ, Matrix.sum_mulVec, ← Matrix.mulVec_mulVec]
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 1
    funext i
    simp [B]
  have hsurj : Function.Surjective X.mulVec := by
    have htop : LinearMap.range X.mulVecLin = ⊤ := by
      rw [eq_top_iff, ← Module.Basis.span_eq b, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      refine ⟨Pi.single (e.symm k) 1, ?_⟩
      simp only [Matrix.mulVecLin_apply, hcol, Equiv.apply_symm_apply, b,
        Module.Basis.mk_apply, Function.comp_apply]
    intro w
    have hw : w ∈ LinearMap.range X.mulVecLin := htop ▸ Submodule.mem_top
    obtain ⟨u, hu⟩ := hw
    exact ⟨u, hu⟩
  exact ⟨B, Matrix.mulVec_surjective_iff_isUnit.1 hsurj⟩

/-- Nonabelian Hilbert 90 for a finite group acting faithfully on a field: every cocycle for
the entrywise action on the general linear group is a coboundary. -/
theorem exists_mul_map_eq_of_gl_cocycle [Finite Γ] [FaithfulSMul Γ L] (c : Γ → GL (Fin n) L)
    (hc : ∀ g h, c (g * h) = c g * Matrix.GeneralLinearGroup.map
      (MulSemiringAction.toRingHom Γ L g) (c h)) :
    ∃ X : GL (Fin n) L, ∀ g, c g * Matrix.GeneralLinearGroup.map
      (MulSemiringAction.toRingHom Γ L g) X = X := by
  classical
  let := Fintype.ofFinite Γ
  have h1 : Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom Γ L (1 : Γ)) (c 1) =
      c 1 := by
    ext i j
    simp
  have hc1 : c 1 = 1 := by
    have h2 : c 1 * c 1 = c 1 * 1 := by simpa [h1] using (hc 1 1).symm
    exact mul_left_cancel h2
  obtain ⟨B, hunit⟩ := exists_isUnit_cocycleSum
    (fun g => (c g : Matrix (Fin n) (Fin n) L)) (by simp [hc1])
  set act : Γ → Matrix (Fin n) (Fin n) L →+* Matrix (Fin n) (Fin n) L := fun g =>
    RingHom.mapMatrix (MulSemiringAction.toRingHom Γ L g) with hact
  let X : Matrix (Fin n) (Fin n) L := ∑ g, (c g : Matrix (Fin n) (Fin n) L) * act g B
  -- The named sum uses the same entrywise ring homomorphisms as the invertible sum.
  have hunit : IsUnit X := hunit
  have hval (g : Γ) (Y : GL (Fin n) L) :
      ((Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom Γ L g) Y : GL (Fin n) L) :
        Matrix (Fin n) (Fin n) L) =
        act g (Y : Matrix (Fin n) (Fin n) L) := by
    ext i j
    simp [hact]
  have hcomp (g h : Γ) (Y : Matrix (Fin n) (Fin n) L) :
      act g (act h Y) = act (g * h) Y := by
    ext i j
    simp [hact, mul_smul]
  refine ⟨hunit.unit, fun g => ?_⟩
  apply Units.ext
  rw [Units.val_mul, hval, IsUnit.unit_spec]
  simp only [X, map_sum, map_mul, Finset.mul_sum, hcomp]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
  have hgh := congrArg (fun Y : GL (Fin n) L => (Y : Matrix (Fin n) (Fin n) L)) (hc g h)
  simp only [Units.val_mul, hval] at hgh
  simp only [Equiv.coe_mulLeft, ← mul_assoc, hgh]

end TauCeti
