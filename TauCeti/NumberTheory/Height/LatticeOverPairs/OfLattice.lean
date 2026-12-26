/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.Basic
import Mathlib.LinearAlgebra.Basis.Submodule
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The twisted lattice of an integral lattice

Let `L ⊂ ℚ^C` be a `ℤ`-submodule on which a rational matrix `G` is integral. With a single twist,
allowed at every prime, and the vectors integral at a pair `ι` taken to be those whose
coordinates lie in the `𝒪_ι`-span of `L`, this is a twisted lattice
(`TauCeti.TwistedLattice.ofLattice`). When `L` is the `ℤ`-span of a basis of `ℚ^C`, a vector
with rational coordinates is integral at every pair exactly when its coordinates lie in `L`.
This uses that every prime carries a pair (`TauCeti.PrimePadicIso.exists_prime_eq`). Covolume
bounds of families with rational coordinates are `TauCeti.TwistedLattice.covolumeLE_iff_det_le`.

The construction follows `TauCeti.TwistedLattice.ofIntegralGram`, itself adapted from
`New.TwistedLattice` in `New/Reduction/Lattices/TwistedLattice.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open Matrix Submodule
open scoped ComplexOrder InnerProductSpace

namespace TauCeti

variable {C V S : Type*} [Fintype C] [AddCommMonoid V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- If `G` is integral on `L`, it pairs the `ι.conj.integers`-span of `L` with its `𝒪_ι`-span
into `𝒪_ι`. -/
theorem PrimePadicIso.star_dotProduct_mulVec_mem_integers_of_mem_span (G : Matrix C C ℚ)
    (L : Submodule ℤ (C → ℚ)) (hL : ∀ v ∈ L, ∀ w ∈ L, ∃ n : ℤ, v ⬝ᵥ (G *ᵥ w) = n)
    (ι : PrimePadicIso) {x y : C → ℂ}
    (hx : x ∈ span ι.conj.integers ((fun v i ↦ (v i : ℂ)) '' (L : Set (C → ℚ))))
    (hy : y ∈ span ι.integers ((fun v i ↦ (v i : ℂ)) '' (L : Set (C → ℚ)))) :
    star x ⬝ᵥ (G.map (algebraMap ℚ ℂ) *ᵥ y) ∈ ι.integers := by
  have hgen (v : C → ℚ) (hv : v ∈ L) :
      star (fun i ↦ (v i : ℂ)) ⬝ᵥ (G.map (algebraMap ℚ ℂ) *ᵥ y) ∈ ι.integers := by
    induction hy using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨w, hw, rfl⟩ := hw
      obtain ⟨n, hn⟩ := hL v hv w hw
      rw [star_ratCast_dotProduct_mulVec, hn, Rat.cast_intCast]
      exact intCast_mem _ n
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [mulVec_add, dotProduct_add]; exact add_mem h₁ h₂
    | smul a w _ h =>
      rw [Subring.smul_def, mulVec_smul, dotProduct_smul, smul_eq_mul]
      exact mul_mem a.property h
  induction hx using Submodule.span_induction with
  | mem u hu => obtain ⟨v, hv, rfl⟩ := hu; exact hgen v hv
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [star_add, add_dotProduct]; exact add_mem h₁ h₂
  | smul a u _ h =>
    rw [Subring.smul_def, star_smul, smul_dotProduct, smul_eq_mul]
    exact mul_mem (PrimePadicIso.mem_integers_conj.mp a.property) h

namespace TwistedLattice

/-- The twisted lattice of a `ℤ`-submodule `L ⊂ ℚ^C` on which `G` is integral: one twist,
allowed at every prime, whose vectors integral at `ι` are those with coordinates in the
`𝒪_ι`-span of `L`. -/
noncomputable def ofLattice (lift : V →ₗ[ℂ] S) (coord : S →ₗ[ℂ] (C → ℂ)) (G : Matrix C C ℚ)
    (hpos : (G.map (algebraMap ℚ ℂ)).PosDef)
    (hinner : ∀ x y : S, ⟪x, y⟫_ℂ = star (coord x) ⬝ᵥ (G.map (algebraMap ℚ ℂ) *ᵥ coord y))
    (L : Submodule ℤ (C → ℚ)) (hL : ∀ v ∈ L, ∀ w ∈ L, ∃ n : ℤ, v ⬝ᵥ (G *ᵥ w) = n) :
    TwistedLattice (fun _ : Unit ↦ S) C V where
  lift _ := lift
  allowed _ _ := True
  integral _ ι _ := (span ι.integers ((fun v i ↦ (v i : ℂ)) '' (L : Set (C → ℚ)))).comap
    (coord.restrictScalars ι.integers)
  norm_iso_inner_le_one _ ι _ _ _ hx hy := by
    rw [← PrimePadicIso.mem_integers, hinner]
    exact ι.star_dotProduct_mulVec_mem_integers_of_mem_span G L hL hx hy
  coord := coord
  gram := G
  posDef_gram := hpos
  inner_eq_dotProduct := hinner

variable (lift : V →ₗ[ℂ] S) (coord : S →ₗ[ℂ] (C → ℂ)) (G : Matrix C C ℚ)
  (hpos : (G.map (algebraMap ℚ ℂ)).PosDef)
  (hinner : ∀ x y : S, ⟪x, y⟫_ℂ = star (coord x) ⬝ᵥ (G.map (algebraMap ℚ ℂ) *ᵥ coord y))
  (L : Submodule ℤ (C → ℚ)) (hL : ∀ v ∈ L, ∀ w ∈ L, ∃ n : ℤ, v ⬝ᵥ (G *ᵥ w) = n)

/-- The lift of the twisted lattice of `L` is the given map. -/
@[simp] theorem ofLattice_lift (t : Unit) :
    (ofLattice lift coord G hpos hinner L hL).lift t = lift := (rfl)

/-- The only twist of the twisted lattice of `L` is allowed at every prime. -/
@[simp] theorem ofLattice_allowed (t : Unit) (ℓ : Nat.Primes) :
    (ofLattice lift coord G hpos hinner L hL).allowed t ℓ := trivial

/-- The Gram matrix of the twisted lattice of `L` is `G`. -/
@[simp] theorem ofLattice_gram : (ofLattice lift coord G hpos hinner L hL).gram = G := (rfl)

/-- The coordinates of the twisted lattice of `L` are the given ones. -/
@[simp] theorem ofLattice_coord : (ofLattice lift coord G hpos hinner L hL).coord = coord := (rfl)

/-- A point is integral at `ι` exactly when its coordinates lie in the `𝒪_ι`-span of `L`. -/
@[simp] theorem mem_integral_ofLattice_iff (t : Unit) (ι : PrimePadicIso)
    (ht : (ofLattice lift coord G hpos hinner L hL).allowed t ι.primeIndex) {s : S} :
    s ∈ (ofLattice lift coord G hpos hinner L hL).integral t ι ht ↔
      coord s ∈ span ι.integers ((fun v i ↦ (v i : ℂ)) '' (L : Set (C → ℚ))) := Iff.rfl

/-- A vector is integral at `ι` exactly when its coordinates lie in the `𝒪_ι`-span of `L`. -/
theorem mem_integralVectors_ofLattice_iff (ι : PrimePadicIso) {x : V} :
    x ∈ (ofLattice lift coord G hpos hinner L hL).integralVectors ι ↔
      coord (lift x) ∈ span ι.integers ((fun v i ↦ (v i : ℂ)) '' (L : Set (C → ℚ))) := by
  simp

/-- Expanding a rational vector in the basis `b` commutes with the passage to `ℂ`. -/
private theorem sum_ratCast_mul_repr [DecidableEq C] {κ : Type*} (b : Module.Basis κ ℚ (C → ℚ))
    (v : C → ℚ) (k : κ) :
    ∑ i, (v i : ℂ) * (b.repr (Pi.single i 1) k : ℂ) = (b.repr v k : ℂ) := by
  have h := b.sum_repr_mul_repr (Pi.basisFun ℚ C) v k
  simp only [Pi.basisFun_apply, Pi.basisFun_repr, mul_comm] at h
  exact_mod_cast h

/-- The `k`th coordinate in the basis `b`, extended linearly to `ℂ^C`, is integral at `ι` on
the `𝒪_ι`-span of the `ℤ`-span of `b`. -/
private theorem sum_mul_repr_mem_integers [DecidableEq C] {κ : Type*} (b : Module.Basis κ ℚ (C → ℚ))
    (ι : PrimePadicIso) (k : κ) {w : C → ℂ}
    (hw : w ∈ span ι.integers ((fun v i ↦ (v i : ℂ)) '' (span ℤ (Set.range b) : Set (C → ℚ)))) :
    ∑ i, w i * (b.repr (Pi.single i 1) k : ℂ) ∈ ι.integers := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, hv, rfl⟩ := hw
    obtain ⟨n, hn⟩ := (b.mem_span_iff_repr_mem ℤ v).mp hv k
    rw [sum_ratCast_mul_repr, ← hn, eq_intCast, Rat.cast_intCast]
    exact intCast_mem _ n
  | zero => simp
  | add _ _ _ _ h₁ h₂ =>
    simpa only [Pi.add_apply, add_mul, Finset.sum_add_distrib] using add_mem h₁ h₂
  | smul a w _ h =>
    simpa only [Subring.smul_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] using
      mul_mem a.property h

/-- Let `L` be the `ℤ`-span of a basis `b` of `ℚ^C`. If a vector integral at `ι` has coordinates
`∑ⱼ aⱼ rⱼ`, with complex `aⱼ` and rational vectors `rⱼ`, then `∑ⱼ aⱼ (b.repr rⱼ k)`, its `k`th
coordinate in the basis `b`, is integral at `ι`. -/
theorem sum_mul_repr_mem_integers_of_mem_integralVectors {κ n : Type*} [Fintype n]
    (b : Module.Basis κ ℚ (C → ℚ)) (hb : span ℤ (Set.range b) = L) {ι : PrimePadicIso} {x : V}
    (hx : x ∈ (ofLattice lift coord G hpos hinner L hL).integralVectors ι) {a : n → ℂ}
    {r : n → C → ℚ} (hxr : coord (lift x) = ∑ j, a j • fun c ↦ (r j c : ℂ)) (k : κ) :
    ∑ j, a j * (b.repr (r j) k : ℂ) ∈ ι.integers := by
  classical
  rw [mem_integralVectors_ofLattice_iff, hxr, ← hb] at hx
  -- The coordinate of `∑ⱼ aⱼ rⱼ` is the combination of the coordinates of the `rⱼ`.
  have hsum : ∑ i, (∑ j, a j • fun c ↦ (r j c : ℂ)) i * (b.repr (Pi.single i 1) k : ℂ) =
      ∑ j, a j * (b.repr (r j) k : ℂ) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, sum_ratCast_mul_repr]
  exact hsum ▸ sum_mul_repr_mem_integers b ι k hx

/-- If `L` is the `ℤ`-span of a basis of `ℚ^C`, a vector with rational coordinates is integral at
every pair exactly when its coordinates lie in `L`. -/
theorem forall_mem_integralVectors_ofLattice_iff {κ : Type*} (b : Module.Basis κ ℚ (C → ℚ))
    (hb : span ℤ (Set.range b) = L) {x : V} {v : C → ℚ}
    (hx : coord (lift x) = fun i ↦ (v i : ℂ)) :
    (∀ ι, x ∈ (ofLattice lift coord G hpos hinner L hL).integralVectors ι) ↔ v ∈ L := by
  classical
  simp only [mem_integralVectors_ofLattice_iff, hx]
  refine ⟨fun h ↦ ?_, fun hv ι ↦ subset_span ⟨v, hv, rfl⟩⟩
  subst hb
  refine (b.mem_span_iff_repr_mem ℤ v).mpr fun k ↦ ⟨(b.repr v k).num, ?_⟩
  refine (Rat.den_eq_one_iff _).mp (PrimePadicIso.den_eq_one_of_forall_ratCast_mem_integers ?_)
  exact fun ι ↦ sum_ratCast_mul_repr b v k ▸ sum_mul_repr_mem_integers b ι k (h ι)

end TwistedLattice

end TauCeti
