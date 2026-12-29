/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.OfLattice
public import TauCeti.NumberTheory.Height.LatticeOverPairs.SpanningCompletion
import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.Lattice.RelIndex
import TauCeti.Analysis.SpecialFunctions.Log.ProdPowDvd
import TauCeti.LinearAlgebra.FreeModule.Int.Relation
import TauCeti.NumberTheory.Padics.Basic

/-!
# Index and the lower bound on the twisted lattice of an integral lattice

Let `L ⊂ ℚ^C` be a `ℤ`-submodule on which a positive definite rational matrix `G` is integral,
and consider its twisted lattice `TauCeti.TwistedLattice.ofLattice`. Let `y` be a family whose
coordinates are rational vectors `r`, and let
`A = ℤ·r ∩ L` have finite index `[ℤ·r : A]` in `ℤ·r`. Then `y` has index at most
`log [ℤ·r : A]`: at every pair, the matrix of a basis of the relations `∑ⱼ mⱼ rⱼ ∈ L` (Smith
normal form) makes `y` integral, and its determinant is `±[ℤ·r : A]`, whose norm at a pair over
`ℓ` is `ℓ ^ (-v_ℓ [ℤ·r : A])` (`TauCeti.norm_intCast_eq_inv_pow_factorization`).

Conversely, let `L` be the `ℤ`-span of a basis `b` of `ℚ^C`, and `R` the matrix of the
coordinates of `r` in `b`. The integer relations `∑ⱼ mⱼ rⱼ = ∑ₖ eₖ bₖ` form a direct summand of
`ℤⁿ × ℤᵏ`; a projection onto it gives an integer matrix `U` with `|det U| = [ℤ·r : A]`, whose
rows are such relations, and integer matrices `Y₁`, `Y₂` with `U (Y₁ + R Y₂) = 1`. A matrix `X`
over `𝒪_ι` that makes `y` integral at `ι` has `X R` over `𝒪_ι`, so `X = X (Y₁ + R Y₂) U` is a
matrix over `𝒪_ι` times `U`, and `|ι(det X)| ≤ ℓ ^ (-v_ℓ [ℤ·r : A])`. Hence `y` has index at
most `δ` exactly when `log [ℤ·r : A] ≤ δ`.

When `lift` is injective and `y` is a basis of the ambient space, the lower bound for covolume
and index (`TauCeti.TwistedLattice.CovolumeLE.add_two_mul_index_nonneg_of_span_eq_top`)
applies, since the trivial twist is allowed at every prime of the twisted lattice of `L`, and
gives `0 ≤ c + 2 δ` whenever `y` has covolume at most `c` and index at most `δ`. For `y` with
rational coordinates `r`, the covolume of `y` is the Gram determinant `disc(ℤ·r) = det (rᵀ G r)`
(`TauCeti.TwistedLattice.covolumeLE_iff_det_le`), so with the index bound above this lower
bound gives `disc(ℤ·r) [ℤ·r : A] ^ 2 ≥ 1`, that is `disc(A) ≥ 1`.

## Main results

* `TauCeti.TwistedLattice.indexLe_ofLattice_log_relIndex`: a family with rational coordinates
  `r` has index at most `log [ℤ·r : ℤ·r ∩ L]`.
* `TauCeti.TwistedLattice.log_relIndex_le_of_indexLe`: conversely, when `L` is the `ℤ`-span of a
  basis of `ℚ^C`, index at most `δ` gives `log [ℤ·r : ℤ·r ∩ L] ≤ δ`.
* `TauCeti.TwistedLattice.indexLe_ofLattice_iff`: for such `L`, the family has index at most `δ`
  exactly when `log [ℤ·r : ℤ·r ∩ L] ≤ δ`.
* `TauCeti.TwistedLattice.ofLattice_add_two_mul_index_nonneg`: for injective `lift` and a basis
  `y`, covolume at most `c` and index at most `δ` give `0 ≤ c + 2 δ`.
-/

public section

open Matrix Module

open scoped ComplexOrder InnerProductSpace

namespace TauCeti

namespace TwistedLattice

open PrimePadicIso

section Index

variable {C V S n : Type*} [Fintype C] [AddCommMonoid V] [Module ℂ V] [NormedAddCommGroup S]
  [InnerProductSpace ℂ S] [Fintype n] [DecidableEq n]
  (lift : V →ₗ[ℂ] S) (coord : S →ₗ[ℂ] (C → ℂ)) (G : Matrix C C ℚ)
  (hpos : (G.map (algebraMap ℚ ℂ)).PosDef)
  (hinner : ∀ x y : S, ⟪x, y⟫_ℂ = star (coord x) ⬝ᵥ (G.map (algebraMap ℚ ℂ) *ᵥ coord y))
  (L : Submodule ℤ (C → ℚ)) (hL : ∀ v ∈ L, ∀ w ∈ L, ∃ n : ℤ, v ⬝ᵥ (G *ᵥ w) = n)

/-- **Index of a rational family.** For the twisted lattice of `L`, a family `y` whose
coordinates are rational vectors `r`, such that `ℤ·r ∩ L` has finite index
in `ℤ·r`, has index at most `log [ℤ·r : ℤ·r ∩ L]`. -/
theorem indexLe_ofLattice_log_relIndex {y : n → V} {r : n → C → ℚ}
    (hyr : ∀ i, coord (lift (y i)) = fun c ↦ (r i c : ℂ))
    (hfin : L.toAddSubgroup.relIndex (Submodule.span ℤ (Set.range r)).toAddSubgroup ≠ 0) :
    IndexLe (ofLattice lift coord G hpos hinner L hL).integralVectors y
      (Real.log (L.toAddSubgroup.relIndex (Submodule.span ℤ (Set.range r)).toAddSubgroup)) := by
  obtain ⟨bP, hdet⟩ := L.exists_basis_comap_natAbs_det_eq_relIndex r hfin
  set D := L.toAddSubgroup.relIndex (Submodule.span ℤ (Set.range r)).toAddSubgroup
  -- The matrix with rows `bP i`, the integer relations `∑ⱼ mⱼ rⱼ ∈ L` of a basis.
  let U : Matrix n n ℤ := of fun i j ↦ (bP i : n → ℤ) j
  have hU : U.det = (Pi.basisFun ℤ n).det ((↑) ∘ bP) := by
    -- `Pi.basisFun_det` gives the determinant of the matrix with rows `bP i`, which is `U`.
    rw [Pi.basisFun_det]
    rfl
  have hrow (i : n) : ∑ j, U i j • r j ∈ L := by
    simpa only [U, of_apply, Submodule.mem_comap, Fintype.linearCombination_apply] using
      (bP i).property
  refine indexLe_iff.mpr ⟨fun p ↦ (D.factorization p : ℝ), fun p _ ↦ Nat.cast_nonneg _,
    fun S _ ↦ Nat.sum_factorization_mul_log_le_log D S, fun ι ↦ ?_⟩
  refine ⟨U.map (Int.castRingHom ι.integers), ?_, fun i ↦ ?_⟩
  · have hU0 : U.det ≠ 0 := by
      rw [hU]
      exact Int.natAbs_ne_zero.mp (hdet ▸ hfin)
    have hdetC : ((U.map (Int.castRingHom ι.integers)).det : ℂ) = (U.det : ℂ) := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      simp
    rw [hdetC, map_intCast, TauCeti.norm_intCast_eq_inv_pow_factorization (p := ι.prime) hU0, hU,
      hdet, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, inv_pow]
  · rw [mem_integralVectors_ofLattice_iff]
    refine Submodule.subset_span ⟨_, hrow i, ?_⟩
    rw [map_sum, map_sum]
    funext c
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.map_apply, Subring.smul_def,
      map_smul, hyr, smul_eq_mul, zsmul_eq_mul]
    push_cast
    simp

/-- **The determinant of a matrix that makes a rational family integral.** Let `L` be the
`ℤ`-span of a basis `b` of `ℚ^C`, and `y` a family whose coordinates are rational vectors `r`.
For the twisted lattice of `L`, a matrix `A` over `𝒪_ι` that makes `y` integral at `ι` has
`|ι(det A)| ≤ ℓ ^ (-v_ℓ [ℤ·r : ℤ·r ∩ L])`, where `ℓ` is the prime of `ι`. -/
theorem ofLattice_norm_iso_det_le {κ : Type*} (b : Basis κ ℚ (C → ℚ))
    (hb : Submodule.span ℤ (Set.range b) = L) {y : n → V} {r : n → C → ℚ}
    (hyr : ∀ i, coord (lift (y i)) = fun c ↦ (r i c : ℂ)) {ι : PrimePadicIso}
    {A : Matrix n n ι.integers}
    (hA : ∀ i, ∑ j, A i j • y j ∈ (ofLattice lift coord G hpos hinner L hL).integralVectors ι) :
    ‖ι.iso (A.det : ℂ)‖ ≤ (ι.prime : ℝ)⁻¹ ^
      (L.toAddSubgroup.relIndex (Submodule.span ℤ (Set.range r)).toAddSubgroup).factorization
        ι.prime := by
  classical
  have : Fintype κ := FiniteDimensional.fintypeBasisIndex b
  have : L.IsFullLattice ℚ := hb ▸ b.isFullLattice_span_range
  have hfin := Submodule.IsFullLattice.relIndex_span_ne_zero L r
  obtain ⟨U, Y₁, F, Y₂, hdet, hrel, hUY⟩ :=
    Submodule.exists_natAbs_det_eq_relIndex_mul_add_mul_eq_one r b (hb ▸ hfin)
  rw [hb] at hdet
  have hU0 : U.det ≠ 0 := Int.natAbs_ne_zero.mp (hdet ▸ hfin)
  let Aℂ : Matrix n n ℂ := A.map (↑)
  let R : Matrix n κ ℂ := of fun j k ↦ (b.repr (r j) k : ℂ)
  -- The coordinates in `b` of the rows of `A • y` are integral at `ι`.
  have hAR (i : n) (k : κ) : (Aℂ * R) i k ∈ ι.integers := by
    simp only [Matrix.mul_apply, Aℂ, R, Matrix.map_apply, of_apply]
    exact sum_mul_repr_mem_integers_of_mem_integralVectors lift coord G hpos hinner L hL b hb
      (hA i) (by simp only [map_sum, Subring.smul_def, map_smul, hyr]) k
  -- The rows of `U * R` are the coordinates in `b` of the relations `hrel`.
  have hUR : U.map (Int.castRingHom ℂ) * R = F.map (Int.castRingHom ℂ) := by
    ext i k
    have h := congrArg (fun v ↦ b.repr v k) (hrel i)
    simp only [map_sum, map_zsmul, sum_apply, _root_.smul_apply, b.repr_self] at h
    simp only [Finsupp.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, zsmul_eq_mul, mul_one] at h
    simp only [Matrix.mul_apply, Matrix.map_apply, eq_intCast, R, of_apply]
    exact_mod_cast h
  let Z := Y₁.map (Int.castRingHom ℂ) + R * Y₂.map (Int.castRingHom ℂ)
  have hZU : Z * U.map (Int.castRingHom ℂ) = 1 := by
    refine (mul_eq_one_comm_of_card_eq n n ℂ rfl).mp ?_
    -- `U Z = U Y₁ + (U R) Y₂ = U Y₁ + F Y₂`, which is `1` mapped to `ℂ`.
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hUR]
    calc _ = (U * Y₁ + F * Y₂).map (Int.castRingHom ℂ) := by
          rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul]
      _ = 1 := by simp [hUY]
  -- `A * Z = A * Y₁ + (A * R) * Y₂` has entries in `𝒪_ι`, so its determinant is in `𝒪_ι`.
  have hAZ (i k : n) : (Aℂ * Z) i k ∈ ι.integers := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.add_apply]
    refine add_mem ?_ ?_ <;> rw [Matrix.mul_apply]
    exacts [sum_mem fun j _ ↦ mul_mem (A i j).property (by simp),
      sum_mem fun j _ ↦ mul_mem (hAR i j) (by simp)]
  let W : Matrix n n ι.integers := of fun i k ↦ ⟨_, hAZ i k⟩
  have hdetA : (A.det : ℂ) = (W.det : ℂ) * (U.det : ℂ) := by
    -- The entrywise images of `A` and `W` in `ℂ` are `Aℂ` and `Aℂ * Z`, by definition.
    have h1 : (A.det : ℂ) = Aℂ.det := RingHom.map_det ι.integers.subtype A
    have h2 : (W.det : ℂ) = (Aℂ * Z).det := RingHom.map_det ι.integers.subtype W
    have h3 : (U.det : ℂ) = (U.map (Int.castRingHom ℂ)).det := (Int.castRingHom ℂ).map_det U
    rw [h1, h2, h3, ← det_mul, Matrix.mul_assoc, hZU, Matrix.mul_one]
  -- `|ι(det A)| = |ι(det W)| · |ι(det U)|`, and `|ι(det U)| = ℓ ^ (-v_ℓ |det U|)`.
  rw [hdetA, map_mul, norm_mul, map_intCast]
  rw [TauCeti.norm_intCast_eq_inv_pow_factorization (p := ι.prime) hU0, hdet]
  exact mul_le_of_le_one_left (by positivity) (mem_integers.mp W.det.property)

/-- **The converse of the index bound for a family with rational coordinates.** Let `L` be the
`ℤ`-span of a basis `b` of `ℚ^C`. If a family `y` whose coordinates are rational vectors `r` has
index at most `δ` for the twisted lattice of `L`, then `log [ℤ·r : ℤ·r ∩ L] ≤ δ`. -/
theorem log_relIndex_le_of_indexLe {κ : Type*} (b : Basis κ ℚ (C → ℚ))
    (hb : Submodule.span ℤ (Set.range b) = L) {y : n → V} {r : n → C → ℚ}
    (hyr : ∀ i, coord (lift (y i)) = fun c ↦ (r i c : ℂ)) {δ : ℝ}
    (hδ : IndexLe (ofLattice lift coord G hpos hinner L hL).integralVectors y δ) :
    Real.log (L.toAddSubgroup.relIndex (Submodule.span ℤ (Set.range r)).toAddSubgroup) ≤ δ := by
  obtain ⟨d, -, hsum, hA⟩ := indexLe_iff.mp hδ
  -- At every prime `p`, a pair over `p` shows `v_p [ℤ·r : ℤ·r ∩ L] ≤ d p`.
  have hv {p : ℕ} (hp : p.Prime) :
      ((L.toAddSubgroup.relIndex (Submodule.span ℤ (Set.range r)).toAddSubgroup).factorization p
        : ℝ) ≤ d p := by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨ι, rfl⟩ := exists_prime_eq p
    obtain ⟨A, hle, hAy⟩ := hA ι
    have h := hle.trans (ofLattice_norm_iso_det_le lift coord G hpos hinner L hL b hb hyr hAy)
    -- `p ^ (-d p) ≤ p ^ (-v)` with `p > 1` gives `v ≤ d p`.
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (Nat.cast_nonneg _)] at h
    exact neg_le_neg_iff.mp ((Real.rpow_le_rpow_left_iff (by exact_mod_cast hp.one_lt)).mp h)
  rw [Real.log_nat_eq_sum_factorization]
  refine le_trans (Finset.sum_le_sum fun p hp ↦ ?_)
    (hsum _ fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
  replace hp := Nat.prime_of_mem_primeFactors hp
  exact mul_le_mul_of_nonneg_right (hv hp) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))

/-- **Index of a family with rational coordinates.** Let `L` be the `ℤ`-span of a basis `b` of
`ℚ^C`. A family `y` whose coordinates are rational vectors `r` has index at most `δ` for the
twisted lattice of `L` exactly when `log [ℤ·r : ℤ·r ∩ L] ≤ δ`. -/
theorem indexLe_ofLattice_iff {κ : Type*} (b : Basis κ ℚ (C → ℚ))
    (hb : Submodule.span ℤ (Set.range b) = L) {y : n → V} {r : n → C → ℚ}
    (hyr : ∀ i, coord (lift (y i)) = fun c ↦ (r i c : ℂ)) {δ : ℝ} :
    IndexLe (ofLattice lift coord G hpos hinner L hL).integralVectors y δ ↔
      Real.log (L.toAddSubgroup.relIndex (Submodule.span ℤ (Set.range r)).toAddSubgroup) ≤ δ := by
  refine ⟨log_relIndex_le_of_indexLe lift coord G hpos hinner L hL b hb hyr, fun h ↦ ?_⟩
  have : Finite κ := Module.Finite.finite_basis b
  have : L.IsFullLattice ℚ := hb ▸ b.isFullLattice_span_range
  exact (indexLe_ofLattice_log_relIndex lift coord G hpos hinner L hL hyr
    (Submodule.IsFullLattice.relIndex_span_ne_zero L r)).mono h

end Index

section Basis

variable {C V S n : Type*} [Fintype C] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] [Fintype n]
  [DecidableEq n]
  (lift : V →ₗ[ℂ] S) (coord : S →ₗ[ℂ] (C → ℂ)) (G : Matrix C C ℚ)
  (hpos : (G.map (algebraMap ℚ ℂ)).PosDef)
  (hinner : ∀ x y : S, ⟪x, y⟫_ℂ = star (coord x) ⬝ᵥ (G.map (algebraMap ℚ ℂ) *ᵥ coord y))
  (L : Submodule ℤ (C → ℚ)) (hL : ∀ v ∈ L, ∀ w ∈ L, ∃ n : ℤ, v ⬝ᵥ (G *ᵥ w) = n)

/-- **The lower bound for a basis.** For the twisted lattice of `L` with injective `lift`, a
basis `y` of `V` with covolume at most `c` and index at most `δ` has `0 ≤ c + 2 δ`: the lower
bound for covolume and index with no auxiliary vectors and the trivial twist at every pair. -/
theorem ofLattice_add_two_mul_index_nonneg (hlift : Function.Injective lift) {y : n → V}
    (hy : LinearIndependent ℂ y) (hspan : Submodule.span ℂ (Set.range y) = ⊤) {c δ : ℝ}
    (hc : (ofLattice lift coord G hpos hinner L hL).CovolumeLE y c)
    (hδ : IndexLe (ofLattice lift coord G hpos hinner L hL).integralVectors y δ) :
    0 ≤ c + 2 * δ :=
  hc.add_two_mul_index_nonneg_of_span_eq_top hδ hy hspan (fun _ ↦ ofLattice_allowed ..)
    (by rwa [ofLattice_lift])

end Basis

end TwistedLattice

end TauCeti
