/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Fixed
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Nonabelian Hilbert 90 for general linear groups

Let a finite group `Γ` act faithfully by ring automorphisms on a field `K`. A crossed cocycle is
a map `c : Γ → GL ι K` with `c (g * h) = c g * g (c h)`, where `g (Y)` applies `g` to every entry
of `Y`. This file proves that every crossed cocycle has the form `c g * g (X) = X` for one
invertible matrix `X`. In the finite Galois case, this matrix trivializes a semilinear descent
datum.

## Main declarations

* `TauCeti.GaloisDescent.mapMatrix_toRingHom_mul`: the entrywise actions of `g` and `h` compose
  like the group law.
* `TauCeti.GaloisDescent.cocycle_one`: a crossed cocycle takes the value `1` at the identity.
* `TauCeti.GaloisDescent.span_cocycleSum_eq_top`: the sums `∑ h, c h * h (v)` span `K ^ ι`.
* `TauCeti.GaloisDescent.exists_GL_trivialization`: every crossed cocycle into `GL ι K` is
  trivialized by one invertible matrix.

## References

* J.-P. Serre, *Local Fields* (1979), Chapter X.
-/

public section

namespace TauCeti.GaloisDescent

open Matrix

variable {Γ K : Type*} [Group Γ] [Field K] [MulSemiringAction Γ K] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The entrywise actions of `g` and `h` compose like the group law. -/
theorem mapMatrix_toRingHom_mul (g h : Γ) (B : Matrix ι ι K) :
    RingHom.mapMatrix (MulSemiringAction.toRingHom Γ K g)
        (RingHom.mapMatrix (MulSemiringAction.toRingHom Γ K h) B) =
      RingHom.mapMatrix (MulSemiringAction.toRingHom Γ K (g * h)) B := by
  ext i j
  simp [mul_smul]

/-- A crossed cocycle `c : Γ → GL ι K` takes the value `1` at the identity of `Γ`. -/
theorem cocycle_one (c : Γ → GL ι K)
    (hc : ∀ g h, c (g * h) =
      c g * Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom Γ K g) (c h)) :
    c 1 = 1 := by
  have h1 : Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom Γ K 1) (c 1) = c 1 := by
    ext i j
    simp
  have h2 := hc 1 1
  rw [h1, mul_one] at h2
  have h3 : c 1 * c 1 = c 1 * 1 := by rw [← h2, mul_one]
  exact mul_left_cancel h3

/-- For a crossed cocycle `c` with `c 1 = 1`, the sums `∑ h, c h * h (v)` over `v : ι → K`
span `K ^ ι`. -/
theorem span_cocycleSum_eq_top [Fintype Γ] [FaithfulSMul Γ K] (c : Γ → GL ι K)
    (hc1 : c 1 = 1) :
    Submodule.span K (Set.range fun v : ι → K =>
      ∑ h, (c h : Matrix ι ι K) *ᵥ (fun i => h • v i)) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf0, hle⟩ :=
    Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  apply hf0
  let χ : Γ → (K →* K) := fun h => (MulSemiringAction.toRingHom Γ K h : K →* K)
  have hχ : Function.Injective χ := by
    intro g h hgh
    apply eq_of_smul_eq_smul (α := K)
    intro a
    exact DFunLike.congr_fun hgh a
  have hli := (linearIndependent_monoidHom K K).comp χ hχ
  refine LinearMap.ext fun v => ?_
  have hk : ∀ h : Γ, f ((c h : Matrix ι ι K) *ᵥ (fun i => h • v i)) = 0 := by
    have hrel : ∑ h, f ((c h : Matrix ι ι K) *ᵥ (fun i => h • v i)) •
        ((χ h : K →* K) : K → K) = 0 := by
      funext a
      have hmem : f (∑ h, (c h : Matrix ι ι K) *ᵥ (fun i => h • (a • v) i)) = 0 :=
        LinearMap.mem_ker.1 (hle (Submodule.subset_span ⟨a • v, rfl⟩))
      have hsplit : (∑ h, (c h : Matrix ι ι K) *ᵥ (fun i => h • (a • v) i)) =
          ∑ h, (h • a) • ((c h : Matrix ι ι K) *ᵥ (fun i => h • v i)) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← Matrix.mulVec_smul]
        congr 1
        funext i
        simp [smul_mul']
      rw [hsplit, map_sum] at hmem
      simp only [map_smul, smul_eq_mul] at hmem
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hmem]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp [χ, mul_comm]
    exact Fintype.linearIndependent_iff.1 hli _ hrel
  have := hk 1
  simpa [hc1] using this

/-- **Nonabelian Hilbert 90 for `GL ι K`**: every crossed cocycle `c : Γ → GL ι K` of a
finite group `Γ` that acts faithfully on the field `K` has the form `c g * g (X) = X` for one
`X : GL ι K`. -/
theorem exists_GL_trivialization [Finite Γ] [FaithfulSMul Γ K] (c : Γ → GL ι K)
    (hc : ∀ g h, c (g * h) =
      c g * Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom Γ K g) (c h)) :
    ∃ X : GL ι K,
      ∀ g, c g * Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom Γ K g) X = X := by
  have := Fintype.ofFinite Γ
  have hcoe : ∀ (g : Γ) (Y : GL ι K),
      ((Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom Γ K g) Y : GL ι K) :
        Matrix ι ι K) =
        RingHom.mapMatrix (MulSemiringAction.toRingHom Γ K g) (Y : Matrix ι ι K) := by
    intro g Y
    ext i j
    simp [Matrix.GeneralLinearGroup.map_apply]
  have hc1 := cocycle_one c hc
  set Φ : (ι → K) → (ι → K) := fun v =>
    ∑ h, (c h : Matrix ι ι K) *ᵥ (fun i => h • v i) with hΦ
  have hspan : Submodule.span K (Set.range Φ) = ⊤ := span_cocycleSum_eq_top c hc1
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' K Φ
  rw [hspan] at hsp
  let bas : Module.Basis κ K (ι → K) := Module.Basis.mk hli hsp.ge
  have : Finite κ := Module.Finite.finite_basis bas
  have := Fintype.ofFinite κ
  have hcard : Fintype.card ι = Fintype.card κ := by
    rw [← Module.finrank_eq_card_basis bas, Module.finrank_fintype_fun_eq_card]
  let e : ι ≃ κ := Fintype.equivOfCardEq hcard
  let B : Matrix ι ι K := Matrix.of fun i j => a (e j) i
  let X : Matrix ι ι K := ∑ h, (c h : Matrix ι ι K) *
    RingHom.mapMatrix (MulSemiringAction.toRingHom Γ K h) B
  have hcol : ∀ j, X *ᵥ Pi.single j 1 = Φ (a (e j)) := by
    intro j
    simp only [X, hΦ, Matrix.sum_mulVec, ← Matrix.mulVec_mulVec]
    refine Finset.sum_congr rfl fun h _ => ?_
    congr 1
    funext i
    simp [B]
  have hsurj : Function.Surjective X.mulVec := by
    have htop : LinearMap.range X.mulVecLin = ⊤ := by
      rw [eq_top_iff, ← Module.Basis.span_eq bas, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      refine ⟨Pi.single (e.symm k) 1, ?_⟩
      simp only [Matrix.mulVecLin_apply, hcol, Equiv.apply_symm_apply, bas,
        Module.Basis.mk_apply, Function.comp_apply]
    intro w
    have hw : w ∈ LinearMap.range X.mulVecLin := htop ▸ Submodule.mem_top
    obtain ⟨u, hu⟩ := hw
    exact ⟨u, hu⟩
  have hunit : IsUnit X := Matrix.mulVec_surjective_iff_isUnit.1 hsurj
  refine ⟨hunit.unit, fun g => ?_⟩
  apply Units.ext
  rw [Units.val_mul, hcoe, IsUnit.unit_spec]
  simp only [X, map_sum, map_mul, Finset.mul_sum, mapMatrix_toRingHom_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
  have hgh := congrArg (fun Y : GL ι K => (Y : Matrix ι ι K)) (hc g h)
  simp only [Units.val_mul, hcoe] at hgh
  simp only [Equiv.coe_mulLeft, ← mul_assoc, hgh]

end TauCeti.GaloisDescent
