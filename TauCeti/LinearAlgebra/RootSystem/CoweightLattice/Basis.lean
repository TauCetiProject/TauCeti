/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
public import TauCeti.LinearAlgebra.RootSystem.Chamber
public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice
import TauCeti.LinearAlgebra.RootSystem.Flip

/-!
# The fundamental coweights and the index of the coroot lattice

Let `b` be a base of a root system `P` with weight space `M` and coweight space `N`. The simple
roots form a basis of `M` (`RootPairing.Base.toWeightBasis`), so the perfect pairing identifies `N`
with the dual of `M`, and the dual basis is the basis of **fundamental coweights** `ϖᵢ` of `N`,
characterized by `⟨αᵢ, ϖⱼ⟩ = δᵢⱼ`. The coordinate of a coweight `x` at `ϖᵢ` is `⟨αᵢ, x⟩`.

Every root is, up to sign, a natural combination of the simple roots, so a coweight lies in the
coweight lattice `P∨ = RootPairing.coweightLattice` (the coweights at which every root is an
integer) as soon as the simple roots are integers at it. Hence, over a coefficient ring of
characteristic zero, the fundamental coweights form a `ℤ`-basis of `P∨`.

The simple coroots form a `ℤ`-basis of the coroot lattice `Q∨`, and the coordinates of `αⱼ^∨` in
the fundamental coweights are the Cartan integers `⟨αᵢ, αⱼ^∨⟩`. So the matrix of the inclusion
`Q∨ ⊆ P∨` in these bases is the Cartan matrix, and the index of `Q∨` in `P∨` is the absolute value
of its determinant. For an irreducible root system the finite group `P∨ / Q∨` is the stabilizer of
the fundamental alcove in the extended affine Weyl group and the centre of the simply connected
compact group; the determinant computes its order, for instance `r + 1` in type `A_r`, `4` in type
`D₄` and `3` in type `E₆`.

## Main definitions

* `RootPairing.Base.fundamentalCoweightBasis`: the basis of the coweight space dual to the simple
  roots.
* `RootPairing.Base.coweightLatticeBasis`: the fundamental coweights as a `ℤ`-basis of the coweight
  lattice.
* `RootPairing.Base.fundamentalCoweightSum`: the coweight `ρ_J^∨ = ∑_{j ∈ J} ϖⱼ` of a set `J` of
  simple roots.

## Main results

* `RootPairing.Base.fundamentalCoweightBasis_repr`: the coordinates of a coweight are its pairings
  with the simple roots.
* `RootPairing.Base.root'_fundamentalCoweightSum_univ`: every root takes its height as value at the
  sum of all fundamental coweights.
* `RootPairing.Base.mem_coweightLattice_iff`: integrality on the simple roots suffices for
  membership in the coweight lattice.
* `RootPairing.Base.coroot_eq_sum_cartanMatrix_smul_fundamentalCoweightBasis`: the simple coroots in
  the basis of fundamental coweights.
* `RootPairing.Base.relIndex_corootSpan_coweightLattice`: **the index of the coroot lattice in the
  coweight lattice is the absolute value of the determinant of the Cartan matrix.**
* `RootPairing.Base.map_eq_zero_of_forall_root'_eq_zero`: an additive functional with integer values
  on the coweight lattice vanishes at the points where all simple roots vanish; here the roots need
  not span. So such a functional depends only on the values of the simple roots
  (`RootPairing.Base.map_eq_of_forall_root'_eq`).

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Chapter VI, §1.10 and Plates I–IX.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §13.1.
-/

public section

open Module Submodule

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [P.IsRootSystem] (b : P.Base)

/-- **The fundamental coweights** of a base `b` of a root system: the basis `ϖᵢ` of the coweight
space dual to the basis of simple roots, so that `⟨αᵢ, ϖⱼ⟩ = δᵢⱼ`
(`RootPairing.Base.root'_fundamentalCoweightBasis`). -/
noncomputable def fundamentalCoweightBasis : Basis b.support R N := by
  classical
  exact b.toWeightBasis.dualBasis.map P.flip.toPerfPair.symm

/-- **The coordinates of a coweight in the fundamental coweights** are its pairings with the
simple roots. -/
@[simp]
theorem fundamentalCoweightBasis_repr (x : N) (i : b.support) :
    b.fundamentalCoweightBasis.repr x i = P.root' i x := by
  classical
  simp [fundamentalCoweightBasis]

/-- The simple roots pair with the fundamental coweights by the Kronecker delta,
`⟨αᵢ, ϖⱼ⟩ = δᵢⱼ`. -/
@[simp]
theorem root'_fundamentalCoweightBasis [DecidableEq ι] (i j : b.support) :
    P.root' i (b.fundamentalCoweightBasis j) = if i = j then 1 else 0 := by
  rw [← fundamentalCoweightBasis_repr, Basis.repr_self, Finsupp.single_apply]

omit [P.IsRootSystem] in
/-- **A coweight lies in the coweight lattice iff every simple root takes an integer value at
it.** -/
theorem mem_coweightLattice_iff {x : N} :
    x ∈ P.coweightLattice ↔ ∀ i : b.support, ∃ z : ℤ, P.root' i x = z := by
  refine ⟨fun hx i ↦ P.mem_coweightLattice.1 hx i, fun hx ↦ P.mem_coweightLattice.2 fun k ↦ ?_⟩
  choose z hz using hx
  obtain ⟨f, -, hf | hf⟩ := b.exists_root_eq_sum_nat_or_neg k
  · refine ⟨∑ j : b.support, (f j : ℤ) * z j, ?_⟩
    rw [root', hf, ← Finset.sum_coe_sort b.support]
    simp [hz]
  · refine ⟨-∑ j : b.support, (f j : ℤ) * z j, ?_⟩
    rw [root', hf, ← Finset.sum_coe_sort b.support]
    simp [hz]

/-- The fundamental coweights lie in the coweight lattice. -/
theorem fundamentalCoweightBasis_mem_coweightLattice (i : b.support) :
    b.fundamentalCoweightBasis i ∈ P.coweightLattice := by
  classical
  refine b.mem_coweightLattice_iff.2 fun j ↦ ⟨if j = i then 1 else 0, ?_⟩
  rw [root'_fundamentalCoweightBasis]
  split_ifs <;> simp

/-! ### Sums of fundamental coweights -/

/-- **The sum of the fundamental coweights of a set `J` of simple roots**,
`ρ_J^∨ = ∑_{j ∈ J} ϖⱼ`. It is the coweight at which the simple roots in `J` take the value `1` and
the others the value `0` (`RootPairing.Base.root'_fundamentalCoweightSum`). -/
noncomputable def fundamentalCoweightSum (J : Finset b.support) : N :=
  ∑ j ∈ J, b.fundamentalCoweightBasis j

/-- `ρ_J^∨` is the sum of the fundamental coweights of `J`, by definition. -/
theorem fundamentalCoweightSum_def (J : Finset b.support) :
    b.fundamentalCoweightSum J = ∑ j ∈ J, b.fundamentalCoweightBasis j :=
  (rfl)

@[simp]
theorem fundamentalCoweightSum_empty : b.fundamentalCoweightSum ∅ = 0 :=
  Finset.sum_empty

@[simp]
theorem fundamentalCoweightSum_singleton (j : b.support) :
    b.fundamentalCoweightSum {j} = b.fundamentalCoweightBasis j :=
  Finset.sum_singleton _ _

/-- The simple roots in `J` take the value `1` at `ρ_J^∨`, and the other simple roots vanish
there. -/
@[simp]
theorem root'_fundamentalCoweightSum [DecidableEq ι] (J : Finset b.support) (i : b.support) :
    P.root' i (b.fundamentalCoweightSum J) = if i ∈ J then 1 else 0 := by
  simp [fundamentalCoweightSum]

/-- `ρ_J^∨` lies in the coweight lattice. -/
theorem fundamentalCoweightSum_mem_coweightLattice (J : Finset b.support) :
    b.fundamentalCoweightSum J ∈ P.coweightLattice :=
  sum_mem fun j _ ↦ b.fundamentalCoweightBasis_mem_coweightLattice j

/-- `ρ_J^∨` is dominant. -/
theorem fundamentalCoweightSum_mem_dominantChamber [Preorder R] [ZeroLEOneClass R]
    (J : Finset b.support) :
    b.fundamentalCoweightSum J ∈ dominantChamber P.flip b.flip := by
  classical
  refine (mem_dominantChamber _ _ _).mpr fun i hi ↦ ?_
  -- `b.flip.support` is `b.support` by definition.
  rw [flip_coroot', b.root'_fundamentalCoweightSum J ⟨i, hi⟩]
  split_ifs
  exacts [zero_le_one, le_rfl]

variable [CharZero R]

/-- At the sum of all fundamental coweights every root takes its height as value. -/
-- Not `@[simp]`: `Finset.univ_eq_attach` rewrites the index set first.
theorem root'_fundamentalCoweightSum_univ (i : ι) :
    P.root' i (b.fundamentalCoweightSum Finset.univ) = b.height i := by
  classical
  have h := b.apply_root_eq_height_zsmul (P.toLinearMap.flip (b.fundamentalCoweightSum Finset.univ))
    (c := 1) (fun j hj ↦ by simpa using b.root'_fundamentalCoweightSum Finset.univ ⟨j, hj⟩) i
  rwa [zsmul_one] at h

/-- **The fundamental coweights form a `ℤ`-basis of the coweight lattice.** -/
noncomputable def coweightLatticeBasis : Basis b.support ℤ P.coweightLattice :=
  Basis.mk
    (v := fun i ↦ ⟨b.fundamentalCoweightBasis i, b.fundamentalCoweightBasis_mem_coweightLattice i⟩)
    (LinearIndependent.of_comp P.coweightLattice.subtype
      (b.fundamentalCoweightBasis.linearIndependent.restrict_scalars' ℤ))
    (fun x _ ↦ by
      classical
      choose z hz using b.mem_coweightLattice_iff.1 x.property
      refine (mem_span_range_iff_exists_fun ℤ).2 ⟨z, Subtype.ext ?_⟩
      refine b.fundamentalCoweightBasis.ext_elem fun i ↦ ?_
      simp [hz, Finsupp.single_apply])

/-- The `ℤ`-basis of the coweight lattice consists of the fundamental coweights. -/
@[simp]
theorem coe_coweightLatticeBasis (i : b.support) :
    (b.coweightLatticeBasis i : N) = b.fundamentalCoweightBasis i := by
  simp [coweightLatticeBasis]

/-- The coordinates of a point of the coweight lattice in its `ℤ`-basis of fundamental coweights
are its pairings with the simple roots. -/
@[simp]
theorem coweightLatticeBasis_repr (x : P.coweightLattice) (i : b.support) :
    (b.coweightLatticeBasis.repr x i : R) = P.root' i x := by
  rw [← fundamentalCoweightBasis_repr]
  conv_rhs => rw [← b.coweightLatticeBasis.sum_repr x]
  classical
  simp [Finsupp.single_apply]

omit [CharZero R] in
/-- **The simple coroots in the fundamental coweights**: the coefficients of `αᵢ^∨` are the entries
of the column of the Cartan matrix at `i`. -/
theorem coroot_eq_sum_cartanMatrix_smul_fundamentalCoweightBasis [P.IsCrystallographic]
    (i : b.support) :
    P.coroot i = ∑ j, (b.cartanMatrix j i : R) • b.fundamentalCoweightBasis j := by
  rw [← b.fundamentalCoweightBasis.sum_repr (P.coroot i)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [b.fundamentalCoweightBasis_repr, root'_coroot_eq_pairing, ← P.algebraMap_pairingIn ℤ,
    cartanMatrix, cartanMatrixIn_def, eq_intCast]

/-- **The index of the coroot lattice in the coweight lattice is the absolute value of the
determinant of the Cartan matrix**, `[P∨ : Q∨] = |det C|`, for a crystallographic root system
over a ring of characteristic zero. -/
theorem relIndex_corootSpan_coweightLattice [DecidableEq ι] [P.IsCrystallographic] :
    (P.corootSpan ℤ).toAddSubgroup.relIndex P.coweightLattice.toAddSubgroup =
      b.cartanMatrix.det.natAbs := by
  -- `Base.flip` keeps the support, but only up to unfolding, so the coroot basis is restated over
  -- `b.support`; both bases are moved to the `toIntSubmodule` form used by the index formula.
  let bQ : Basis b.support ℤ (P.corootSpan ℤ).toAddSubgroup.toIntSubmodule :=
    b.flip.toWeightBasisInt.map
      (LinearEquiv.ofEq _ _ (Submodule.toAddSubgroup_toIntSubmodule _).symm)
  let bP : Basis b.support ℤ P.coweightLattice.toAddSubgroup.toIntSubmodule :=
    b.coweightLatticeBasis.map
      (LinearEquiv.ofEq _ _ (Submodule.toAddSubgroup_toIntSubmodule _).symm)
  have hP (y) (i) : (bP.repr y i : R) = P.root' i y := by
    simp only [bP, Basis.map_repr, LinearEquiv.trans_apply]
    exact b.coweightLatticeBasis_repr _ i
  have hQ (j) : (bQ j : N) = P.coroot j := b.flip.coe_toWeightBasisInt_apply j
  rw [AddSubgroup.relIndex_eq_natAbs_det _ _ P.corootSpan_le_coweightLattice bQ bP,
    Basis.det_apply]
  congr 2
  ext i j
  rw [Basis.toMatrix_apply, ← Int.cast_inj (α := R), hP, hQ]
  simp [cartanMatrix, cartanMatrixIn_def, ← P.algebraMap_pairingIn ℤ]

/-- **A functional with integer values on the coweight lattice vanishes on the central directions.**
If all simple roots vanish at `x`, then `ψ x = 0`. The roots need not span; for a root system `x`
itself is zero. -/
theorem map_eq_zero_of_forall_root'_eq_zero {ι R M N A : Type*} [Field R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
    (b : P.Base) [Ring A] {ψ : N →+ A}
    (hψ : ∀ x ∈ P.coweightLattice, ∃ n : ℤ, ψ x = n) {x : N}
    (hx : ∀ i ∈ b.support, P.root' i x = 0) : ψ x = 0 := by
  obtain ⟨p, _⟩ := CharP.exists A
  obtain rfl | hp := eq_or_ne p 0
  swap
  · -- In positive characteristic `ψ` is zero, because `N` is divisible.
    rw [← smul_inv_smul₀ (Nat.cast_ne_zero.mpr hp : (p : R) ≠ 0) x, Nat.cast_smul_eq_nsmul,
      map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have := CharP.charP_to_charZero A
  -- Every multiple of `x` by a scalar is in the coweight lattice, so `ψ x` is an integer divisible
  -- by every positive integer.
  have hmem (k : ℕ) : (k : R)⁻¹ • x ∈ P.coweightLattice :=
    b.mem_coweightLattice_iff.2 fun i ↦ ⟨0, by rw [map_smul, hx i i.property]; simp⟩
  obtain ⟨n, hn⟩ := hψ _ (hmem 1)
  obtain ⟨m, hm⟩ := hψ _ (hmem (n.natAbs + 1))
  have hx' : x = (n.natAbs + 1) • ((n.natAbs + 1 : ℕ) : R)⁻¹ • x := by
    rw [← Nat.cast_smul_eq_nsmul R, smul_inv_smul₀ (Nat.cast_ne_zero.mpr n.natAbs.succ_ne_zero)]
  have hnm : n = (n.natAbs + 1 : ℕ) * m := by
    have h : ψ x = ((n.natAbs + 1 : ℕ) * m : ℤ) := by
      rw [hx', map_nsmul, hm]
      simp
    rw [Nat.cast_one, inv_one, one_smul, h] at hn
    exact_mod_cast hn.symm
  have hn0 : n = 0 := Int.eq_zero_of_abs_lt_dvd (Dvd.intro _ hnm.symm) (by simp)
  simpa [hn0] using hn

/-- A functional with integer values on the coweight lattice takes the same value at two points at
which each simple root takes the same value. -/
theorem map_eq_of_forall_root'_eq {ι R M N A : Type*} [Field R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
    (b : P.Base) [Ring A] {ψ : N →+ A}
    (hψ : ∀ x ∈ P.coweightLattice, ∃ n : ℤ, ψ x = n) {x y : N}
    (hxy : ∀ i ∈ b.support, P.root' i x = P.root' i y) : ψ x = ψ y := by
  rw [← sub_eq_zero, ← map_sub]
  exact b.map_eq_zero_of_forall_root'_eq_zero hψ fun i hi ↦ by rw [map_sub, hxy i hi, sub_self]

end RootPairing.Base
