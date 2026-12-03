/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring
-- Non-public: proof-only imports for finite-field extensions, block-triangular charpolys,
-- valuation-subring Smith normal form, and quotient ideal arithmetic.
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.ValuationPair

/-!
# Congruence trace characters and cuspidal types for `GL_n`

Over a commutative ring `R`, an ideal `I`, a square matrix `b : Matrix n n R`, and an additive
homomorphism `u : R ⧸ I ^ 2 →+ M`, the map
`g ↦ ofAdd (u (Ideal.Quotient.mk (I ^ 2) (b * (g.val.val - 1)).trace))`
is a group homomorphism from `(GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker` to
`Multiplicative M` that vanishes on the squared congruence kernel
`(GeneralLinearGroup.map (Ideal.Quotient.mk (I ^ 2))).ker`.

When `O` is a valuation subring of a field `K` and `b` has irreducible characteristic polynomial
modulo the maximal ideal of `O`, every nonzero singular matrix `ε` over `K` (in particular every
nontrivial idempotent `ε ≠ 0, 1`) admits a congruence element `g` of the form
`1 + ε * Y * (1 - ε)` with prescribed trace `(b * (g.val - 1)).trace = a` for any `a ∈ I`. When
the residue field of `O` is finite, such a matrix `b` exists in every positive dimension `N`, so
any `u` nontrivial at `a ∈ I` yields a level-`I` congruence character trivial at level `I ^ 2`
and nontrivial on every unipotent radical `1 + ε M_N(K) (1 - ε)` (a depth-zero cuspidal type).

## Main definitions

* `Matrix.GeneralLinearGroup.congruenceTraceHom`: the trace homomorphism on the congruence kernel
  `(GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker` induced by `b : Matrix n n R` and
  `u : R ⧸ I ^ 2 →+ M`.

## Main results

* `Matrix.exists_ne_zero_of_irreducible_charpoly`: a matrix over a field with irreducible
  characteristic polynomial has a nonzero entry across every nontrivial bipartition of its indices.
* `Matrix.exists_irreducible_charpoly_residue`: over any local ring with finite residue field,
  there exists an `N × N` matrix whose reduction to the residue field has irreducible
  characteristic polynomial.
* `Matrix.GeneralLinearGroup.mem_ker_map_quotient_iff`: entrywise characterization of the
  `I`-congruence kernel of `GL n R`.
* `Matrix.GeneralLinearGroup.transvection_mem_ker_map_quotient`: a transvection `1 + c Eᵢⱼ`
  lies in the `I`-congruence kernel whenever `c ∈ I`.
* `Matrix.GeneralLinearGroup.congruenceTraceHom_eq_one_of_mem_ker_sq`: `congruenceTraceHom`
  is trivial on the `I ^ 2`-congruence kernel.
* `Matrix.exists_eq_one_add_mul_sub_of_eq_mul_diagonal_mul`: if `ε = k * diagonal d * k'` with
  `d j = 0` and `d i ≠ 0`, then `1 + k * single i j c * k⁻¹` has the form `1 + ε * Y * (1 - ε)`.
* `ValuationSubring.exists_congruence_unipotent_trace_eq`: given `b` with irreducible residual
  characteristic polynomial, `a ∈ I`, and a nonzero non-unit `ε : Matrix n n K`, some element `g`
  of the `I`-congruence kernel has the form `1 + ε * Y * (1 - ε)` and satisfies
  `(b * (g.val - 1)).trace = a`.
* `ValuationSubring.exists_cuspidal_congruence_hom`: over a valuation subring with finite residue
  field, any `a ∈ I` and `u : O ⧸ I ^ 2 →+ M` with `u a ≠ 0` yield a congruence homomorphism
  trivial on the `I ^ 2`-congruence kernel and nontrivial on `1 + ε M_N(K) (1 - ε)` for every
  nonzero non-unit `ε` (in particular every nontrivial idempotent).

## Provenance

Adapts `New.Variety.exists_ne_zero_of_irreducible_charpoly`,
`New.Variety.exists_irreducible_charpoly_residue`,
`New.Variety.exists_eq_one_add_mul_mul_and_map_trace_ne_zero`, and
`New.Variety.exists_isCuspidalType` from `src/Lib/GaloisRep/Main/CuspidalTypes.lean` in
`grh-lean` (<https://github.com/lsernau/grh-lean>, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized from `LocField w` and complex characters to an
arbitrary valuation subring `O : ValuationSubring K`, arbitrary ideal `I`, arbitrary additive
target `M`, and arbitrary nonzero singular matrices `ε`.
-/

public section

open Matrix

namespace Matrix

/-- A matrix over a field with irreducible characteristic polynomial is not block triangular:
for every nontrivial bipartition `p` of its index set, some entry in a row satisfying `p` and a
column not satisfying `p` is nonzero. -/
theorem exists_ne_zero_of_irreducible_charpoly {F n : Type*} [Field F] [Fintype n] [DecidableEq n]
    {A : Matrix n n F} (hA : Irreducible A.charpoly) {p : n → Prop} (h₁ : ∃ j : n, p j)
    (h₂ : ∃ i : n, ¬ p i) : ∃ j i : n, p j ∧ ¬ p i ∧ A j i ≠ 0 := by
  let := Prop.linearOrder
  by_contra! h_zero
  have h_block : A.BlockTriangular p := by
    intro j' i' h_lt
    obtain ⟨hj', hi'⟩ : p j' ∧ ¬ p i' := Classical.not_imp.mp h_lt.not_ge
    exact h_zero j' i' hj' hi'
  have h_factor := h_block.charmatrix.det_fintype.trans (Fintype.prod_Prop _)
  rcases hA.isUnit_or_isUnit h_factor with h_unit | h_unit <;>
    simp_all [← charmatrix_toSquareBlock, ← charpoly.eq_1, Fintype.card_subtype,
      Polynomial.isUnit_iff_degree_eq_zero]

/-- Over any commutative local ring with finite residue field, for every `N ≥ 1` there exists an
`N × N` matrix whose reduction to the residue field has irreducible characteristic polynomial. -/
theorem exists_irreducible_charpoly_residue {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite (IsLocalRing.ResidueField R)] (N : ℕ) [NeZero N] :
    ∃ b : Matrix (Fin N) (Fin N) R, Irreducible (b.map (IsLocalRing.residue R)).charpoly := by
  have : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  have : Fact (ringChar (IsLocalRing.ResidueField R)).Prime :=
    ⟨CharP.prime_ringChar (IsLocalRing.ResidueField R)⟩
  let pb : PowerBasis (IsLocalRing.ResidueField R)
      (FiniteField.Extension (IsLocalRing.ResidueField R)
        (ringChar (IsLocalRing.ResidueField R)) N) :=
    Field.powerBasisOfFiniteOfSeparable _ _
  have hdim : pb.dim = N := pb.finrank.symm.trans (FiniteField.finrank_extension ..)
  rw [← hdim]
  obtain ⟨b, hb⟩ : ∃ b : Matrix (Fin pb.dim) (Fin pb.dim) R,
      b.map (IsLocalRing.residue R) = Algebra.leftMulMatrix pb.basis pb.gen :=
    IsLocalRing.residue_surjective.comp_left.comp_left _
  refine ⟨b, ?_⟩
  rw [hb, charpoly_leftMulMatrix pb]
  exact minpoly.irreducible pb.isIntegral_gen

namespace GeneralLinearGroup

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- An invertible matrix over `R` lies in the kernel of reduction modulo an ideal `I` if and only
if every entry of `g - 1` lies in `I`. -/
theorem mem_ker_map_quotient_iff (I : Ideal R) (g : GL n R) :
    g ∈ (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker ↔
      ∀ i j, (g.val - 1) i j ∈ I := by
  constructor
  · intro hg i j
    have h : Ideal.Quotient.mk I (g.val i j) = (1 : Matrix n n (R ⧸ I)) i j :=
      congrArg (fun M : GL n (R ⧸ I) ↦ M.val i j) hg
    rw [← Ideal.Quotient.eq_zero_iff_mem, Matrix.sub_apply, map_sub, h,
      Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  · intro hg
    rw [MonoidHom.mem_ker]
    apply Units.ext
    ext i j
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (hg i j)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h
    simpa [Matrix.one_apply, apply_ite] using h

/-- A transvection `1 + c Eᵢⱼ` lies in the `I`-congruence kernel whenever `c ∈ I`. -/
theorem transvection_mem_ker_map_quotient (I : Ideal R) {i j : n} (hne : i ≠ j) {c : R}
    (hc : c ∈ I) :
    GeneralLinearGroup.transvection i j hne c ∈
      (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker := by
  rw [mem_ker_map_quotient_iff]
  intro p q
  simp only [GeneralLinearGroup.transvection, Matrix.transvection, add_sub_cancel_left,
    Matrix.single_apply]
  split_ifs <;> [exact hc; exact I.zero_mem]

section TraceHom

variable {M : Type*} [AddCommGroup M]

/-- The group homomorphism on the `I`-congruence kernel of `GL n R` sending `g` to
`u (Ideal.Quotient.mk (I ^ 2) (b * (g - 1)).trace)`. Because `(x - 1)(y - 1)` has all entries in
`I ^ 2`, the quadratic error term vanishes in `R ⧸ I ^ 2`. -/
def congruenceTraceHom (I : Ideal R) (b : Matrix n n R) (u : R ⧸ I ^ 2 →+ M) :
    (GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker →* Multiplicative M :=
  MonoidHom.mk'
    (fun g ↦ Multiplicative.ofAdd (u (Ideal.Quotient.mk (I ^ 2) (b * (g.val.val - 1)).trace)))
    fun x y ↦ by
      have hx := (mem_ker_map_quotient_iff I x.val).mp x.prop
      have hy := (mem_ker_map_quotient_iff I y.val).mp y.prop
      have hxy : (x * y).val.val - 1 =
          (x.val.val - 1) + (y.val.val - 1) + (x.val.val - 1) * (y.val.val - 1) := by
        simp only [Subgroup.coe_mul, Units.val_mul]
        noncomm_ring
      have h_quad : (b * ((x.val.val - 1) * (y.val.val - 1))).trace ∈ I ^ 2 := by
        refine Ideal.sum_mem _ fun i _ ↦ Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ ?_
        refine Ideal.sum_mem _ fun k _ ↦ ?_
        rw [sq]
        exact Ideal.mul_mem_mul (hx j k) (hy k i)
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
    Ideal.sum_mem _ fun i _ ↦ Ideal.sum_mem _ fun j _ ↦
      Ideal.mul_mem_left _ _ ((mem_ker_map_quotient_iff (I ^ 2) g.val).mp hg j i)
  rw [congruenceTraceHom_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero, ofAdd_zero]

end TraceHom

end GeneralLinearGroup

/-- If `ε = k * diagonal d * k'` over a field `K` with `d j = 0` and `d i ≠ 0`, then for every
`c : K` the conjugated elementary matrix `1 + k * single i j c * k⁻¹` has the form
`1 + ε * Y * (1 - ε)`. -/
theorem exists_eq_one_add_mul_sub_of_eq_mul_diagonal_mul {K n : Type*} [Field K] [Fintype n]
    [DecidableEq n] {ε : Matrix n n K} {k k' : GL n K} {d : n → K}
    (hε : ε = k.val * diagonal d * k'.val) {i j : n} (hj : d j = 0) (hi : d i ≠ 0) (c : K) :
    ∃ Y : Matrix n n K, 1 + k.val * Matrix.single i j c * k⁻¹.val = 1 + ε * Y * (1 - ε) := by
  let s : Matrix n n K := Matrix.single i j ((d i)⁻¹ * c)
  have hs_diag : s * diagonal d = 0 := by
    ext p q
    simp only [s, Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply, Matrix.zero_apply,
      mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs with h <;> [rw [← h.right, hj, mul_zero]; rfl]
  have hdiag_s : diagonal d * s = Matrix.single i j c := by
    ext p q
    simp only [s, Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    split_ifs with h
    · rw [← h.left]; field_simp [hi]
    · simp
  refine ⟨k'⁻¹.val * s * k⁻¹.val, ?_⟩
  have h1 : (k.val * diagonal d * k'.val) * (k'⁻¹.val * s * k⁻¹.val) =
      k.val * (diagonal d * s) * k⁻¹.val := by
    simp only [mul_assoc, Units.mul_inv_cancel_left]
  have h2 : (k.val * (diagonal d * s) * k⁻¹.val) * (k.val * diagonal d * k'.val) = 0 := by
    have hassoc : (k.val * (diagonal d * s) * k⁻¹.val) * (k.val * diagonal d * k'.val) =
        k.val * diagonal d * (s * diagonal d) * k'.val := by
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [hassoc, hs_diag, Matrix.mul_zero, Matrix.zero_mul]
  rw [← hdiag_s, hε, h1, mul_sub, mul_one, h2, sub_zero]

end Matrix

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
  let g : GL n O := k * GeneralLinearGroup.transvection i j hne c * k⁻¹
  have hg_sub : g.val - 1 = k.val * Matrix.single i j c * k⁻¹.val := by
    simp [g, Matrix.transvection, mul_add, add_mul, mul_assoc]
  obtain ⟨Y, hY⟩ := Matrix.exists_eq_one_add_mul_sub_of_eq_mul_diagonal_mul hε_eq hj hi (c : K)
  refine ⟨g, Y, ?_, ?_, ?_⟩
  · exact (MonoidHom.normal_ker _).conj_mem _
      (GeneralLinearGroup.transvection_mem_ker_map_quotient I hne (Ideal.mul_mem_left _ _ ha)) k
  · have hsing : (Matrix.single i j c).map O.subtype = Matrix.single i j (c : K) := by
      ext p q; simp only [Matrix.map_apply, Matrix.single_apply]; split_ifs <;> simp
    have h := congrArg (RingHom.mapMatrix O.subtype) hg_sub
    have hk_inv : k⁻¹.val.map O.subtype = (GeneralLinearGroup.map O.subtype k)⁻¹.val :=
      congrArg Units.val (map_inv (GeneralLinearGroup.map O.subtype) k)
    simp only [map_sub, map_one, map_mul, RingHom.mapMatrix_apply, hsing, hk_inv] at h
    exact (eq_add_of_sub_eq' h).trans hY
  · rw [hg_sub, ← mul_assoc, ← mul_assoc, Matrix.trace_mul_cycle, ← mul_assoc,
      Matrix.trace_mul_single, ← hu]
    simp [c]

/-- Over a valuation subring `O` of a field `K` with finite residue field, any `a ∈ I` and additive
homomorphism `u : O ⧸ I ^ 2 →+ M` nontrivial at `a` yield, in every positive dimension `N`, a
group homomorphism on the `I`-congruence kernel of `GL (Fin N) O` that vanishes on the
`I ^ 2`-congruence kernel and is nontrivial on `1 + ε M_N(K) (1 - ε)` for every nonzero singular
matrix `ε` (in particular every nontrivial idempotent `ε ≠ 0, 1`). -/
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
