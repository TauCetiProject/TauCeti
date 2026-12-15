/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring
-- Non-public: proof-only imports for quotient ideal arithmetic, residue fields, block charpolys,
-- residual irreducible charpolys, diagonal unipotent factorizations, congruence kernels,
-- transvections, matrix ideal-entry closure, and valuation-subring Smith normal form.
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.LinearAlgebra.Matrix.Charpoly.ResidueField
import TauCeti.LinearAlgebra.Matrix.Diagonal.Factorization
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.ValuationPair

/-!
# Congruence trace homomorphisms for `GL_n`

Over a commutative ring `R`, an ideal `I`, a square matrix `b : Matrix n n R`, and an additive
homomorphism `u : R ⧸ I ^ 2 →+ M`, the map
`g ↦ ofAdd (u (Ideal.Quotient.mk (I ^ 2) (b * (g.val.val - 1)).trace))`
is a group homomorphism from `(GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker` to
`Multiplicative M` that vanishes on the squared congruence kernel
`(GeneralLinearGroup.map (Ideal.Quotient.mk (I ^ 2))).ker`.

When `O` is a valuation subring of a field `K` and `b` has irreducible characteristic polynomial
modulo the maximal ideal of `O`, every nonzero singular matrix `ε` over `K` admits a congruence
element `g` of the form `1 + ε * Y * (1 - ε)` with prescribed trace `(b * (g.val - 1)).trace = a`
for any `a ∈ I`. When the residue field of `O` is finite, such a matrix `b` exists in every
positive dimension `N`, so any `u` nontrivial at `a ∈ I` yields a level-`I` congruence
homomorphism trivial at level `I ^ 2` that is nontrivial on elements of the form
`1 + ε * Y * (1 - ε)` for every nonzero singular matrix `ε` (and in particular on the unipotent
radical `1 + ε M_N(K) (1 - ε)` associated to every nontrivial idempotent `ε ≠ 0, 1`).

## Main definitions

* `Matrix.GeneralLinearGroup.congruenceTraceHom`: the trace homomorphism on the congruence kernel
  `(GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker` induced by `b : Matrix n n R` and
  `u : R ⧸ I ^ 2 →+ M`.

## Main results

* `Matrix.GeneralLinearGroup.congruenceTraceHom_eq_one_of_mem_ker_sq`: `congruenceTraceHom`
  is trivial on the `I ^ 2`-congruence kernel.
* `ValuationSubring.exists_congruence_unipotent_trace_eq`: given `b` with irreducible residual
  characteristic polynomial, `a ∈ I`, and a nonzero non-unit `ε : Matrix n n K`, some element `g`
  of the `I`-congruence kernel has the form `1 + ε * Y * (1 - ε)` and satisfies
  `(b * (g.val - 1)).trace = a`.
* `ValuationSubring.exists_cuspidal_congruence_hom`: over a valuation subring with finite residue
  field, any `a ∈ I` and `u : O ⧸ I ^ 2 →+ M` with `u a ≠ 0` yield a congruence homomorphism
  trivial on the `I ^ 2`-congruence kernel and nontrivial on elements of the form
  `1 + ε * Y * (1 - ε)` for every nonzero non-unit `ε` (in particular on the unipotent radical
  `1 + ε M_N(K) (1 - ε)` for every nontrivial idempotent `ε ≠ 0, 1`).

## Provenance

Adapts `New.Variety.exists_eq_one_add_mul_mul_and_map_trace_ne_zero` and
`New.Variety.exists_isCuspidalType` from `src/Lib/GaloisRep/Main/CuspidalTypes.lean` in
`grh-lean` (<https://github.com/lsernau/grh-lean>, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized from `LocField w` and complex characters to an
arbitrary valuation subring `O : ValuationSubring K`, arbitrary ideal `I`, arbitrary additive
target `M`, and arbitrary nonzero singular matrices `ε`.
-/

public section

open Matrix

namespace Matrix.GeneralLinearGroup

variable {R n M : Type*} [CommRing R] [Fintype n] [DecidableEq n] [AddCommGroup M]

/-- The group homomorphism on the `I`-congruence kernel of `GL n R` sending `g` to
`u (Ideal.Quotient.mk (I ^ 2) (b * (g - 1)).trace)`. Because `(x - 1)(y - 1)` has all entries in
`I ^ 2`, the quadratic error term vanishes in `R ⧸ I ^ 2`. -/
def congruenceTraceHom (I : Ideal R) (b : Matrix n n R) (u : R ⧸ I ^ 2 →+ M) :
    (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker →* Multiplicative M :=
  MonoidHom.mk'
    (fun g ↦ Multiplicative.ofAdd (u (Ideal.Quotient.mk (I ^ 2) (b * (g.val.val - 1)).trace)))
    fun x y ↦ by
      have hx := (mem_ker_map_quotientMk_iff I).mp x.prop
      have hy := (mem_ker_map_quotientMk_iff I).mp y.prop
      have hxy : (x * y).val.val - 1 =
          (x.val.val - 1) + (y.val.val - 1) + (x.val.val - 1) * (y.val.val - 1) := by
        simp only [Subgroup.coe_mul, Units.val_mul]
        noncomm_ring
      have h_quad : (b * ((x.val.val - 1) * (y.val.val - 1))).trace ∈ I ^ 2 := by
        refine Ideal.sum_mem _ fun i _ ↦ ?_
        rw [sq]
        exact Matrix.mul_apply_mem_left (Matrix.mul_apply_mem_mul hx hy) b i i
      have h_zero : Ideal.Quotient.mk (I ^ 2)
          (b * ((x.val.val - 1) * (y.val.val - 1))).trace = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr h_quad
      simp only [hxy, mul_add, trace_add, map_add, h_zero, add_zero, ofAdd_add]

@[simp]
theorem congruenceTraceHom_apply (I : Ideal R) (b : Matrix n n R) (u : R ⧸ I ^ 2 →+ M)
    (g : (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker) :
    congruenceTraceHom I b u g =
      Multiplicative.ofAdd (u (Ideal.Quotient.mk (I ^ 2) (b * (g.val.val - 1)).trace)) := by
  rfl

/-- `congruenceTraceHom` vanishes on the `I ^ 2`-congruence kernel of `GL n R`. -/
theorem congruenceTraceHom_eq_one_of_mem_ker_sq (I : Ideal R) (b : Matrix n n R)
    (u : R ⧸ I ^ 2 →+ M) (g : (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker)
    (hg : g.val ∈ (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk (I ^ 2))).ker) :
    congruenceTraceHom I b u g = 1 := by
  have hmem : (b * (g.val.val - 1)).trace ∈ I ^ 2 :=
    Ideal.sum_mem _ fun i _ ↦
      Matrix.mul_apply_mem_left ((mem_ker_map_quotientMk_iff (I ^ 2)).mp hg) b i i
  rw [congruenceTraceHom_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero, ofAdd_zero]

end Matrix.GeneralLinearGroup

namespace ValuationSubring

/-- Given a valuation subring `O` of a field `K`, an integral matrix `b` whose reduction to the
residue field of `O` has irreducible characteristic polynomial, an element `a ∈ I` of an ideal
`I` of `O`, and a nonzero singular matrix `ε : Matrix n n K` (for instance any nontrivial
idempotent `ε ≠ 0, 1`), there exist `g` in the `I`-congruence kernel of `GL n O` and
`Y : Matrix n n K` such that `g = 1 + ε * Y * (1 - ε)` over `K` and `(b * (g - 1)).trace = a`. -/
theorem exists_congruence_unipotent_trace_eq {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (O : ValuationSubring K) {I : Ideal O} {b : Matrix n n O}
    (hb : Irreducible (b.map (IsLocalRing.residue O)).charpoly) {a : O} (ha : a ∈ I)
    {ε : Matrix n n K} (hε₀ : ε ≠ 0) (hε : ¬ IsUnit ε) :
    ∃ (g : GL n O) (Y : Matrix n n K),
      g ∈ (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker ∧
      (GeneralLinearGroup.map O.subtype g).val = 1 + ε * Y * (1 - ε) ∧
      (b * (g.val - 1)).trace = a := by
  obtain ⟨k, k', d, hε_eq⟩ := O.exists_eq_mul_diagonal_mul ε
  have hb' : Irreducible ((k⁻¹.val * b * k.val).map (IsLocalRing.residue O)).charpoly := by
    rwa [Matrix.charpoly_map, Matrix.coe_units_inv, Matrix.charpoly_units_conj' k,
      ← Matrix.charpoly_map]
  have hd_zero : ∃ j : n, d j = 0 := by
    by_contra! hd_ne
    exact hε (hε_eq ▸ ((GeneralLinearGroup.map O.subtype k).isUnit.mul
      (Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun j ↦ (hd_ne j).isUnit))).mul
      (GeneralLinearGroup.map O.subtype k').isUnit)
  have hd_ne : ∃ i : n, d i ≠ 0 := by
    by_contra! hd_all
    exact hε₀ (by simp [hε_eq, funext hd_all])
  obtain ⟨j, i, hj, hi, h_res_ne⟩ :=
    Matrix.exists_ne_zero_of_irreducible_charpoly hb' hd_zero hd_ne
  obtain ⟨u, hu⟩ : IsUnit ((k⁻¹.val * b * k.val) j i) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp h_res_ne
  have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
  let c : O := u⁻¹.val * a
  let g : GL n O := k * TauCeti.transvectionUnit hne c * k⁻¹
  have hg_sub : g.val - 1 = k.val * Matrix.single i j c * k⁻¹.val := by
    simp [g, TauCeti.coe_transvectionUnit_eq_one_add_single, mul_add, add_mul, mul_assoc]
  obtain ⟨Y, hY⟩ := Matrix.exists_eq_one_add_mul_sub_of_eq_mul_diagonal_mul hε_eq hj hi (c : K)
  refine ⟨g, Y, ?_, ?_, ?_⟩
  · refine (MonoidHom.normal_ker _).conj_mem _ ?_ k
    rw [MonoidHom.mem_ker, TauCeti.map_transvectionUnit,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _ ha), TauCeti.transvectionUnit_zero]
  · have h := congrArg (RingHom.mapMatrix O.subtype) hg_sub
    have hk_inv : k⁻¹.val.map O.subtype = (GeneralLinearGroup.map O.subtype k)⁻¹.val :=
      congrArg Units.val (map_inv (GeneralLinearGroup.map O.subtype) k)
    simp only [map_sub, map_one, map_mul, RingHom.mapMatrix_apply, Matrix.map_single, hk_inv] at h
    exact (eq_add_of_sub_eq' h).trans hY
  · have htr : (b * (g.val - 1)).trace = (k⁻¹.val * b * k.val) j i * c := by
      calc (b * (g.val - 1)).trace
          = ((b * k.val * Matrix.single i j c) * k⁻¹.val).trace := by rw [hg_sub]; simp [mul_assoc]
        _ = (k⁻¹.val * (b * k.val * Matrix.single i j c)).trace := Matrix.trace_mul_comm _ _
        _ = ((k⁻¹.val * b * k.val) * Matrix.single i j c).trace := by simp [mul_assoc]
        _ = (k⁻¹.val * b * k.val) j i * c := Matrix.trace_mul_single ..
    rw [htr, ← hu]
    simp [c]

/-- Over a valuation subring `O` of a field `K` with finite residue field, any `a ∈ I` and additive
homomorphism `u : O ⧸ I ^ 2 →+ M` nontrivial at `a` yield, in every positive dimension `N`, a
group homomorphism on the `I`-congruence kernel of `GL (Fin N) O` that vanishes on the
`I ^ 2`-congruence kernel and is nontrivial on elements of the form `1 + ε * Y * (1 - ε)` for every
nonzero singular matrix `ε` (and in particular on the unipotent radical `1 + ε M_N(K) (1 - ε)`
associated to every nontrivial idempotent `ε ≠ 0, 1`). -/
theorem exists_cuspidal_congruence_hom {K M : Type*} [Field K] [AddCommGroup M]
    (O : ValuationSubring K) [Finite (IsLocalRing.ResidueField O)] (I : Ideal O) {a : O}
    (ha : a ∈ I) (u : O ⧸ I ^ 2 →+ M) (hu : u (Ideal.Quotient.mk (I ^ 2) a) ≠ 0) (N : ℕ)
    [NeZero N] :
    ∃ θ : (GeneralLinearGroup.map (n := Fin N) (Ideal.Quotient.mk I)).ker →* Multiplicative M,
      (∀ g, g.val ∈ (GeneralLinearGroup.map (n := Fin N) (Ideal.Quotient.mk (I ^ 2))).ker →
        θ g = 1) ∧
      ∀ ε : Matrix (Fin N) (Fin N) K, ε ≠ 0 → ¬ IsUnit ε →
        ∃ (g : (GeneralLinearGroup.map (n := Fin N) (Ideal.Quotient.mk I)).ker)
          (Y : Matrix (Fin N) (Fin N) K),
          (GeneralLinearGroup.map O.subtype g.val).val = 1 + ε * Y * (1 - ε) ∧ θ g ≠ 1 := by
  obtain ⟨b, hb⟩ := Matrix.exists_irreducible_charpoly_residue (R := O) N
  refine ⟨GeneralLinearGroup.congruenceTraceHom I b u,
    fun g hg ↦ GeneralLinearGroup.congruenceTraceHom_eq_one_of_mem_ker_sq I b u g hg,
    fun ε hε₀ hε ↦ ?_⟩
  obtain ⟨g, Y, hg, hY, htr⟩ := O.exists_congruence_unipotent_trace_eq hb ha hε₀ hε
  refine ⟨⟨g, hg⟩, Y, hY, ?_⟩
  simp [htr, hu]

end ValuationSubring
