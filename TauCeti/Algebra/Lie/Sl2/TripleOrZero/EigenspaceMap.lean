/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.EigenspaceMap
public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Basic
public import TauCeti.LinearAlgebra.Eigenspace.ZeroEndomorphism
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.Lie.Sl2.Centralizer
import TauCeti.Algebra.Lie.Sl2.Lefschetz
import TauCeti.Algebra.Lie.Sl2.RangeKer
import TauCeti.Algebra.Lie.Sl2.Spectrum
import TauCeti.Algebra.Lie.Sl2.WeightMultiplicity
import TauCeti.LinearAlgebra.Eigenspace.IntCast
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.Eigenspace.Trace

/-!
# The raising and lowering operators of a zero-inclusive triple between eigenspaces

Let `t : TauCeti.IsSl2TripleOrZero h e f` be a zero-inclusive `sl₂` triple in a Lie algebra `L`
over a field `K` of characteristic zero, and let `M` be a finite-dimensional `L`-module, with
`M_μ` the `μ`-eigenspace of `h`. For an `sl₂` triple, `TauCeti/Algebra/Lie/Sl2/EigenspaceMap.lean`
shows that `e` maps `M_μ` onto `M_(μ + 2)` unless `μ + 2 = -n` with `n : ℕ`, and injectively
unless `μ = n`; dually for `f`. This file extends these statements, the gradings of the kernels of
`e` and `f` by weight, and the uniqueness of the third element of a triple given the other two, to
zero-inclusive triples. For the zero triple they hold
because `h = e = f = 0`: then `M = M_0`, every other eigenspace vanishes, and `e` and `f` act by
zero.

Specialised to integer weights `j`, `e` maps `M_j` onto `M_(j + 2)` for `j ≥ -1` and injectively
for `j ≤ -1`, dually `f` maps `M_j` onto `M_(j - 2)` for `j ≤ 1` and injectively for `j ≥ 1`,
and in the adjoint grading `⁅e, L(0)⁆ = L(2)`. These are the statements about the grading of a
triple used in comparing two triples with the same neutral element: the lowering
element is determined by the other two, and the raising element is reached from any other choice
by the centraliser of `h`, whose orbit map at `e` has differential `x ↦ ⁅x, e⁆` from `L(0)` onto
`L(2)`.

For `n : ℕ`, the powers `eⁿ` and `fⁿ` are bijections between `M_(-n)` and `M_n` (the hard
Lefschetz property of `TauCeti/Algebra/Lie/Sl2/Lefschetz.lean`), and `M_n` is spanned by its
primitive vectors, those killed by `e`, together with `f M_(n+2)`. These results feed the
nondegeneracy of the form on primitive vectors in
`TauCeti/Algebra/Lie/Sl2/TripleOrZero/InvariantForm.lean`. The two bijections also hold on a
module of any dimension on which `e` and `f` act locally nilpotently, such as an integrable module
over a Kac–Moody algebra, where they identify the weight spaces exchanged by a simple reflection.

Every weight multiplicity `dim M_i`, `i : ℤ`, is therefore the sum over `k : ℕ` of the dimensions
of the spaces of primitive vectors of weight `|i| + 2k`. The same holds on any subspace stable
under `e` and `f`. On a subspace `W` stable under `h` and `e` only, `eⁿ` embeds `W ∩ M_(-n)` in
`W ∩ M_n`, so the trace of `h` on `W` is a nonnegative integer.

## Main results

* `TauCeti.IsSl2TripleOrZero.toEnd_f_pow_apply_mem_eigenspace`: `fʲ` maps the eigenspace of `h` at
  `μ` into the one at `μ - 2j`.
* `TauCeti.IsSl2TripleOrZero.disjoint_ker_toEnd_e_eigenspace` and
  `TauCeti.IsSl2TripleOrZero.disjoint_ker_toEnd_f_eigenspace`: injectivity of `e` and `f` on the
  eigenspaces of `h`.
* `TauCeti.IsSl2TripleOrZero.ker_toEnd_h_inf_ker_toEnd_e_le_ker_toEnd_f`: a vector killed by `h`
  and `e` is killed by `f`.
* `TauCeti.IsSl2TripleOrZero.f_eq_of_isSl2TripleOrZero` and
  `TauCeti.IsSl2TripleOrZero.e_eq_of_isSl2TripleOrZero`: two elements of a zero-inclusive triple,
  one of them the neutral element, determine the third.
* `TauCeti.IsSl2TripleOrZero.map_toEnd_e_eigenspace` and
  `TauCeti.IsSl2TripleOrZero.map_toEnd_f_eigenspace`: surjectivity of `e` and `f` between
  eigenspaces.
* `TauCeti.IsSl2TripleOrZero.map_toEnd_e_eigenspace_intCast` and
  `TauCeti.IsSl2TripleOrZero.disjoint_ker_toEnd_e_eigenspace_intCast`: at integer weights, `e`
  maps `M_j` onto `M_(j + 2)` for `j ≥ -1`, and injectively for `j ≤ -1`.
* `TauCeti.IsSl2TripleOrZero.map_toEnd_f_eigenspace_intCast` and
  `TauCeti.IsSl2TripleOrZero.disjoint_ker_toEnd_f_eigenspace_intCast`: dually, `f` maps `M_j`
  onto `M_(j - 2)` for `j ≤ 1`, and injectively for `j ≥ 1`.
* `TauCeti.IsSl2TripleOrZero.map_ad_e_eigenspace_zero`: `⁅e, L(0)⁆ = L(2)` in the adjoint
  grading.
* `TauCeti.IsSl2TripleOrZero.isCompl_range_toEnd_e_ker_toEnd_f`: `M = e • M ⊕ ker f`.
* `TauCeti.IsSl2TripleOrZero.bijOn_toEnd_e_pow_eigenspace_neg` and
  `TauCeti.IsSl2TripleOrZero.bijOn_toEnd_f_pow_eigenspace`: `eⁿ` maps `M_(-n)` bijectively onto
  `M_n`, and `fⁿ` maps `M_n` bijectively onto `M_(-n)`.
* `TauCeti.IsSl2TripleOrZero.bijOn_toEnd_e_pow_eigenspace_neg_of_locallyNilpotent` and
  `TauCeti.IsSl2TripleOrZero.bijOn_toEnd_f_pow_eigenspace_of_locallyNilpotent`: the same
  bijections on a module of any dimension on which `e` and `f` act locally nilpotently.
* `TauCeti.IsSl2TripleOrZero.finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two`,
  `TauCeti.IsSl2TripleOrZero.toEnd_f_pow_succ_apply_eq_zero` and
  `TauCeti.IsSl2TripleOrZero.eigenspace_eq_ker_toEnd_e_inf_eigenspace_sup_map_toEnd_f`: the
  primitive vectors of weight `n : ℕ`, those of `M_n` killed by `e`, form a subspace of dimension
  `dim M_n - dim M_(n+2)`, are killed by `f^(n+1)`, and together with `f M_(n+2)` span `M_n`.
* `TauCeti.IsSl2TripleOrZero.ker_toEnd_e_eq_iSup_inf_eigenspace` and
  `TauCeti.IsSl2TripleOrZero.ker_toEnd_f_eq_iSup_inf_eigenspace`: the kernel of `e` is spanned by
  its vectors of weight `n : ℕ`, and the kernel of `f` by its vectors of weight `-n`.
* `TauCeti.IsSl2TripleOrZero.finrank_eigenspace_toEnd_neg`: `dim M_μ = dim M_(-μ)`.
* `TauCeti.IsSl2TripleOrZero.finrank_eigenspace_intCast_eq_finsum` and
  `TauCeti.IsSl2TripleOrZero.finrank_inf_eigenspace_intCast_eq_finsum`: the weight multiplicities
  of `M`, and of a finite-dimensional subspace stable under `e` and `f`, from the dimensions of the
  spaces of primitive vectors.
* `TauCeti.IsSl2TripleOrZero.finrank_inf_eigenspace_neg_le` and
  `TauCeti.IsSl2TripleOrZero.finrank_inf_eigenspace_neg_lt`: on a subspace stable under `e`, the
  multiplicity of the weight `-n` is at most that of `n`, and smaller if the subspace contains
  `eⁿ v` but not `v`, for some `v` of weight `-n`.
* `TauCeti.IsSl2TripleOrZero.exists_natCast_eq_trace_toEnd_h_restrict`: positivity of the trace of
  `h` on a subspace stable under `h` and `e` that contains `e ^ j v` but not `v`, for some `v` of
  negative weight `-j`.
* `TauCeti.IsSl2TripleOrZero.eq_top_of_ker_toEnd_e_le`: a subspace stable under `f` and containing
  the kernel of `e` is everything.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.1, for the zero-inclusive convention.
* W. A. de Graaf, *Computing with nilpotent orbits in simple Lie algebras of exceptional type*,
  LMS J. Comput. Math. 11 (2008), §3, Lemmas 2–3.
-/

public section

open LieModule LieAlgebra Module

namespace TauCeti

namespace IsSl2TripleOrZero

/-! ### Powers of the lowering operator -/

section CommRing

variable {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] {h e f : L}

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **`fʲ` lowers the weight by `2j`.** The power `fʲ` maps the eigenspace of `h` at `μ` into the
eigenspace at `μ - 2j` (`TauCeti.Sl2.f_pow_apply_mem_eigenspace`). -/
theorem toEnd_f_pow_apply_mem_eigenspace (t : IsSl2TripleOrZero h e f) {μ : K} {v : M}
    (hv : v ∈ (toEnd K L M h).eigenspace μ) (j : ℕ) :
    (toEnd K L M f ^ j) v ∈ (toEnd K L M h).eigenspace (μ - 2 * j) :=
  Sl2.f_pow_apply_mem_eigenspace (t.map (toEnd K L M)).lie_h_f_nsmul hv j

/-- **The centralizer of a triple acts on the primitive vectors of each weight.** An element that
commutes with `e` and `f` preserves the space of vectors in `M_μ` killed by `e`. -/
theorem lie_mem_ker_toEnd_e_inf_eigenspace (t : IsSl2TripleOrZero h e f) {x : L} (hex : ⁅e, x⁆ = 0)
    (hfx : ⁅f, x⁆ = 0) {μ : K} {u : M}
    (hu : u ∈ LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace μ) :
    ⁅x, u⁆ ∈ LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace μ := by
  have hhx := t.lie_h_eq_zero hex hfx
  simp only [Submodule.mem_inf, LinearMap.mem_ker, End.mem_eigenspace_iff, toEnd_apply_apply]
    at hu ⊢
  rw [lie_lie_comm_of_lie_eq_zero hex, lie_lie_comm_of_lie_eq_zero hhx, hu.1, hu.2, lie_zero,
    lie_smul]
  exact ⟨rfl, rfl⟩

end CommRing

/-! ### Injectivity -/

section Domain

variable {K L M : Type*} [CommRing K] [IsDomain K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [IsNoetherian K M] [IsTorsionFree K M] {h e f : L} {μ : K}

/-- **The raising operator is injective on the eigenspaces at weights outside `ℕ`.** For the zero
triple these eigenspaces vanish. -/
theorem disjoint_ker_toEnd_e_eigenspace (t : IsSl2TripleOrZero h e f) (hμ : ∀ n : ℕ, μ ≠ n) :
    Disjoint (LinearMap.ker (toEnd K L M e)) ((toEnd K L M h).eigenspace μ) := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [map_zero, End.zero_eigenspace_eq_bot (by simpa using hμ 0)]
    exact disjoint_bot_right
  · exact (t.isSl2Triple hh).disjoint_ker_toEnd_e_eigenspace hμ

/-- **The lowering operator is injective on the eigenspaces at weights outside `-ℕ`.** For the
zero triple these eigenspaces vanish. -/
theorem disjoint_ker_toEnd_f_eigenspace (t : IsSl2TripleOrZero h e f) (hμ : ∀ n : ℕ, μ ≠ -n) :
    Disjoint (LinearMap.ker (toEnd K L M f)) ((toEnd K L M h).eigenspace μ) := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [map_zero, End.zero_eigenspace_eq_bot (by simpa using hμ 0)]
    exact disjoint_bot_right
  · exact (t.isSl2Triple hh).disjoint_ker_toEnd_f_eigenspace hμ

/-- **Injectivity of the raising operator at negative integer weights.** For `j ≤ -1`, `e` is
injective on the eigenspace of `h` at `j`. -/
theorem disjoint_ker_toEnd_e_eigenspace_intCast (t : IsSl2TripleOrZero h e f) {j : ℤ}
    (hj : j ≤ -1) : Disjoint (LinearMap.ker (toEnd K L M e)) ((toEnd K L M h).eigenspace (j : K)) :=
  t.disjoint_ker_toEnd_e_eigenspace fun n hn ↦ by
    have : j = n := by exact_mod_cast hn
    omega

/-- **Injectivity of the lowering operator at positive integer weights.** For `1 ≤ j`, `f` is
injective on the eigenspace of `h` at `j`. -/
theorem disjoint_ker_toEnd_f_eigenspace_intCast (t : IsSl2TripleOrZero h e f) {j : ℤ}
    (hj : 1 ≤ j) : Disjoint (LinearMap.ker (toEnd K L M f)) ((toEnd K L M h).eigenspace (j : K)) :=
  t.disjoint_ker_toEnd_f_eigenspace fun n hn ↦ by
    rw [← Int.cast_natCast, ← Int.cast_neg, Int.cast_inj] at hn
    omega

/-- **A vector killed by `h` and `e` is killed by `f`**, for a zero-inclusive triple; for the zero
triple `2f = 0`, so `f` acts by zero. -/
theorem ker_toEnd_h_inf_ker_toEnd_e_le_ker_toEnd_f (t : IsSl2TripleOrZero h e f) :
    LinearMap.ker (toEnd K L M h) ⊓ LinearMap.ker (toEnd K L M e) ≤
      LinearMap.ker (toEnd K L M f) := by
  rcases eq_or_ne h 0 with rfl | hh
  · intro m _
    have h2 : (2 : K) • ⁅f, m⁆ = 0 := by
      rw [← smul_lie, ← neg_eq_zero, ← neg_lie, ← t.lie_lie_smul_f K, zero_lie, zero_lie]
    simpa using h2
  · exact (t.isSl2Triple hh).ker_toEnd_h_inf_ker_toEnd_e_le_ker_toEnd_f

/-- If the neutral element has nonzero kernel, there is a nonzero space of primitive vectors of
even weight. -/
theorem exists_even_primitive (t : IsSl2TripleOrZero h e f)
    (hk : LinearMap.ker (toEnd K L M h) ≠ ⊥) :
    ∃ n : ℕ, Even n ∧
      (LinearMap.ker (toEnd K L M e) ⊓
        (toEnd K L M h).eigenspace (n : K) : Submodule K M) ≠ ⊥ := by
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  rcases eq_or_ne h 0 with rfl | hh
  · refine ⟨0, Even.zero, (Submodule.ne_bot_iff _).mpr ⟨m, ⟨LinearMap.mem_ker.mpr ?_, ?_⟩, hm0⟩⟩
    · rw [toEnd_apply_apply]
      have he : (2 : K) • ⁅e, m⁆ = 0 := by
        rw [← smul_lie, ← t.lie_h_e_smul K, zero_lie, zero_lie]
      exact (smul_eq_zero.mp he).resolve_left two_ne_zero
    · rwa [Nat.cast_zero, End.eigenspace_zero]
  · have hweight : ⁅h, m⁆ = (0 : K) • m := by
      rw [LinearMap.mem_ker, toEnd_apply_apply] at hm
      rwa [zero_smul]
    obtain ⟨k, P⟩ := (t.isSl2Triple hh).exists_hasPrimitiveVectorWith_pow_toEnd_e hweight hm0
    refine ⟨2 * k, even_two_mul k, (Submodule.ne_bot_iff _).mpr
      ⟨_, ⟨LinearMap.mem_ker.mpr ?_, End.mem_eigenspace_iff.mpr ?_⟩, P.ne_zero⟩⟩
    · rw [toEnd_apply_apply, P.lie_e]
    rw [toEnd_apply_apply, Nat.cast_mul, Nat.cast_ofNat]
    simpa only [zero_add] using P.lie_h

end Domain

section Uniqueness

variable (K : Type*) [CommRing K] [IsDomain K] [CharZero K] {L : Type*} [LieRing L]
  [LieAlgebra K L] [IsNoetherian K L] [IsTorsionFree K L]

include K in
/-- **The neutral and raising elements of a zero-inclusive triple determine the lowering
element.** In a Noetherian torsion-free Lie algebra over a domain `K` of characteristic zero, any
two zero-inclusive triples `(h, e, f)` and `(h, e, f')` satisfy `f = f'`. -/
theorem f_eq_of_isSl2TripleOrZero {h e f f' : L} (t : IsSl2TripleOrZero h e f)
    (t' : IsSl2TripleOrZero h e f') : f = f' := by
  have := HasUniqueDiv.of_isTorsionFree K L
  rcases eq_or_ne h 0 with rfl | hh
  · rw [t.f_eq_zero_iff.mpr rfl, t'.f_eq_zero_iff.mpr rfl]
  · exact (t.isSl2Triple hh).f_eq_of_isSl2Triple K (t'.isSl2Triple hh)

include K in
/-- **The neutral and lowering elements of a zero-inclusive triple determine the raising
element.** In a Noetherian torsion-free Lie algebra over a domain `K` of characteristic zero, any
two zero-inclusive triples `(h, e, f)` and `(h, e', f)` satisfy `e = e'`. -/
theorem e_eq_of_isSl2TripleOrZero {h e e' f : L} (t : IsSl2TripleOrZero h e f)
    (t' : IsSl2TripleOrZero h e' f) : e = e' :=
  f_eq_of_isSl2TripleOrZero K t.symm t'.symm

end Uniqueness

/-! ### Surjectivity -/

section Field

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
  {h e f : L} {μ : K}

/-- **The raising operator maps `M_μ` onto `M_(μ + 2)`** unless `μ + 2` is of the form `-n` with
`n : ℕ`. For the zero triple both sides vanish, as `μ + 2 ≠ 0` and `e = 0`. -/
theorem map_toEnd_e_eigenspace (t : IsSl2TripleOrZero h e f) (hμ : ∀ n : ℕ, μ + 2 ≠ -n) :
    ((toEnd K L M h).eigenspace μ).map (toEnd K L M e) = (toEnd K L M h).eigenspace (μ + 2) := by
  have := HasUniqueDiv.of_isTorsionFree K L
  rcases eq_or_ne h 0 with rfl | hh
  · rw [map_zero, End.zero_eigenspace_eq_bot (μ := μ + 2) (by simpa using hμ 0),
      t.e_eq_zero_iff.mpr rfl, map_zero, Submodule.map_zero]
  · exact (t.isSl2Triple hh).map_toEnd_e_eigenspace hμ

/-- **The lowering operator maps `M_μ` onto `M_(μ - 2)`** unless `μ - 2` is a natural number. For
the zero triple both sides vanish, as `μ - 2 ≠ 0` and `f = 0`. -/
theorem map_toEnd_f_eigenspace (t : IsSl2TripleOrZero h e f) (hμ : ∀ n : ℕ, μ - 2 ≠ n) :
    ((toEnd K L M h).eigenspace μ).map (toEnd K L M f) = (toEnd K L M h).eigenspace (μ - 2) := by
  have := HasUniqueDiv.of_isTorsionFree K L
  rcases eq_or_ne h 0 with rfl | hh
  · rw [map_zero, End.zero_eigenspace_eq_bot (μ := μ - 2) (by simpa using hμ 0),
      t.f_eq_zero_iff.mpr rfl, map_zero, Submodule.map_zero]
  · exact (t.isSl2Triple hh).map_toEnd_f_eigenspace hμ

/-- **Surjectivity of the raising operator at integer weights `j ≥ -1`.** For `j ≥ -1`, `e` maps
the eigenspace of `h` at `j` onto the eigenspace at `j + 2`. -/
theorem map_toEnd_e_eigenspace_intCast (t : IsSl2TripleOrZero h e f) {j : ℤ} (hj : -1 ≤ j) :
    ((toEnd K L M h).eigenspace (j : K)).map (toEnd K L M e) =
      (toEnd K L M h).eigenspace ((j + 2 : ℤ) : K) := by
  rw [Int.cast_add, Int.cast_ofNat]
  refine t.map_toEnd_e_eigenspace fun n hn ↦ ?_
  have : j + 2 = -n := by exact_mod_cast hn
  omega

/-- **Surjectivity of the lowering operator at integer weights `j ≤ 1`.** For `j ≤ 1`, `f` maps
the eigenspace of `h` at `j` onto the eigenspace at `j - 2`. -/
theorem map_toEnd_f_eigenspace_intCast (t : IsSl2TripleOrZero h e f) {j : ℤ} (hj : j ≤ 1) :
    ((toEnd K L M h).eigenspace (j : K)).map (toEnd K L M f) =
      (toEnd K L M h).eigenspace ((j - 2 : ℤ) : K) := by
  rw [Int.cast_sub, Int.cast_ofNat]
  refine t.map_toEnd_f_eigenspace fun n hn ↦ ?_
  have : j - 2 = n := by exact_mod_cast hn
  omega

/-- **The kernel of the lowering operator is graded by `-ℕ`.** The kernel of `f` is spanned by
the vectors it contains of weight `-n` for `h`, `n : ℕ`. For the zero triple the kernel is
everything and is the eigenspace at `0`. -/
theorem ker_toEnd_f_eq_iSup_inf_eigenspace (t : IsSl2TripleOrZero h e f) :
    LinearMap.ker (toEnd K L M f) =
      ⨆ n : ℕ, LinearMap.ker (toEnd K L M f) ⊓ (toEnd K L M h).eigenspace (-(n : K)) := by
  have := HasUniqueDiv.of_isTorsionFree K L
  rcases eq_or_ne h 0 with rfl | hh
  · refine le_antisymm (le_iSup_of_le 0 ?_) (iSup_le fun _ ↦ inf_le_left)
    simp [t.f_eq_zero_iff.mpr rfl]
  · exact (t.isSl2Triple hh).ker_toEnd_f_eq_iSup_inf_eigenspace

/-- **The kernel of the raising operator is graded by `ℕ`.** The kernel of `e` is spanned by the
vectors it contains of weight `n` for `h`, `n : ℕ`; it is
`TauCeti.IsSl2TripleOrZero.ker_toEnd_f_eq_iSup_inf_eigenspace` for the triple `(-h, f, e)`. -/
theorem ker_toEnd_e_eq_iSup_inf_eigenspace (t : IsSl2TripleOrZero h e f) :
    LinearMap.ker (toEnd K L M e) =
      ⨆ n : ℕ, LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K) := by
  simpa using t.symm.ker_toEnd_f_eq_iSup_inf_eigenspace (K := K) (M := M)

/-! ### Primitive vectors -/

/-- **`M = e • M ⊕ ker f`.** For a zero-inclusive triple `(h, e, f)` acting on a
finite-dimensional module, the range of the raising operator and the kernel of the lowering
operator are complementary. For the zero triple the range is `0` and the kernel is everything. -/
theorem isCompl_range_toEnd_e_ker_toEnd_f (t : IsSl2TripleOrZero h e f) :
    IsCompl (LinearMap.range (toEnd K L M e)) (LinearMap.ker (toEnd K L M f)) := by
  have := HasUniqueDiv.of_isTorsionFree K L
  rcases eq_or_ne h 0 with rfl | hh
  · rw [t.e_eq_zero_iff.mpr rfl, t.f_eq_zero_iff.mpr rfl, map_zero, LinearMap.range_zero,
      LinearMap.ker_zero]
    exact isCompl_bot_top
  · exact (t.isSl2Triple hh).isCompl_range_toEnd_e_ker_toEnd_f

/-- **The dimension of the primitive vectors of weight `μ`.** When `e` maps `M_μ` onto
`M_(μ + 2)`, which is the case unless `μ + 2` is of the form `-n` with `n : ℕ`, the vectors of
weight `μ` killed by `e` form a subspace of dimension `dim M_μ - dim M_(μ + 2)`. For the zero
triple the kernel of `e` is everything and `M_(μ + 2)` vanishes. -/
theorem finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two
    (t : IsSl2TripleOrZero h e f) (hμ : ∀ n : ℕ, μ + 2 ≠ -n) :
    finrank K (LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace μ : Submodule K M) +
        finrank K ((toEnd K L M h).eigenspace (μ + 2)) =
      finrank K ((toEnd K L M h).eigenspace μ) := by
  have := HasUniqueDiv.of_isTorsionFree K L
  rcases eq_or_ne h 0 with rfl | hh
  · rw [t.e_eq_zero_iff.mpr rfl, map_zero, LinearMap.ker_zero, top_inf_eq,
      End.zero_eigenspace_eq_bot (μ := μ + 2) (by simpa using hμ 0), finrank_bot, add_zero]
  · exact (t.isSl2Triple hh).finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two hμ

/-- At a natural weight `n`, the dimension of the primitive vectors plus the dimension of
`M_(n + 2)` is the dimension of `M_n`: the raising operator is surjective at these weights. -/
theorem finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two_natCast
    (t : IsSl2TripleOrZero h e f) (n : ℕ) :
    finrank K
        (LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K) : Submodule K M) +
        finrank K ((toEnd K L M h).eigenspace ((n : K) + 2)) =
      finrank K ((toEnd K L M h).eigenspace (n : K)) := by
  apply t.finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two
  intro m hm
  have : ((n + 2 + m : ℕ) : K) = 0 := by push_cast; linear_combination hm
  simp only [Nat.cast_eq_zero] at this
  omega

/-- **A primitive vector of weight `n` is killed by `f^(n + 1)`.** A vector of weight `n : ℕ`
killed by `e` generates a copy of `V(n)`, of which `fⁿ` reaches the lowest weight vector. -/
theorem toEnd_f_pow_succ_apply_eq_zero (t : IsSl2TripleOrZero h e f) {n : ℕ} {u : M}
    (hu : u ∈ LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K)) :
    (toEnd K L M f ^ (n + 1)) u = 0 := by
  have := HasUniqueDiv.of_isTorsionFree K L
  obtain ⟨hue, hun⟩ := Submodule.mem_inf.mp hu
  rcases eq_or_ne h 0 with rfl | hh
  · rw [t.f_eq_zero_iff.mpr rfl, map_zero, zero_pow n.succ_ne_zero, LinearMap.zero_apply]
  rcases eq_or_ne u 0 with rfl | hu0
  · exact map_zero _
  rw [LinearMap.mem_ker, toEnd_apply_apply] at hue
  rw [End.mem_eigenspace_iff, toEnd_apply_apply] at hun
  exact (⟨hu0, hun, hue⟩ : (t.isSl2Triple hh).HasPrimitiveVectorWith u (n : K))
    |>.pow_toEnd_f_eq_zero_of_eq_nat rfl

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **`eⁿ` maps `M_(-n)` bijectively onto `M_n`** for a zero-inclusive triple acting on a
finite-dimensional module (`TauCeti.Sl2.bijOn_e_pow_eigenspace_neg`). -/
theorem bijOn_toEnd_e_pow_eigenspace_neg (t : IsSl2TripleOrZero h e f) (n : ℕ) :
    Set.BijOn (toEnd K L M e ^ n) ((toEnd K L M h).eigenspace (-(n : K)))
      ((toEnd K L M h).eigenspace (n : K)) :=
  have hr := t.map (toEnd K L M)
  Sl2.bijOn_e_pow_eigenspace_neg hr.lie_h_e_nsmul hr.lie_h_f_nsmul hr.lie_e_f n

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **`fⁿ` maps `M_n` bijectively onto `M_(-n)`** for a zero-inclusive triple acting on a
finite-dimensional module (`TauCeti.Sl2.bijOn_f_pow_eigenspace`). -/
theorem bijOn_toEnd_f_pow_eigenspace (t : IsSl2TripleOrZero h e f) (n : ℕ) :
    Set.BijOn (toEnd K L M f ^ n) ((toEnd K L M h).eigenspace (n : K))
      ((toEnd K L M h).eigenspace (-(n : K))) :=
  have hr := t.map (toEnd K L M)
  Sl2.bijOn_f_pow_eigenspace hr.lie_h_e_nsmul hr.lie_h_f_nsmul hr.lie_e_f n

/-- **`M_n` is spanned by the primitive vectors of weight `n` and `f M_(n + 2)`.** For a
zero-inclusive triple acting on a finite-dimensional module and `n : ℕ`, the eigenspace of `h` at
`n` is the sum of its vectors killed by `e` and of the image under `f` of the eigenspace at
`n + 2`. The two summands meet trivially, by
`TauCeti.IsSl2TripleOrZero.isCompl_range_toEnd_e_ker_toEnd_f` for the triple `(-h, f, e)`. -/
theorem eigenspace_eq_ker_toEnd_e_inf_eigenspace_sup_map_toEnd_f (t : IsSl2TripleOrZero h e f)
    (n : ℕ) :
    (toEnd K L M h).eigenspace (n : K) =
      (LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K)) ⊔
        ((toEnd K L M h).eigenspace ((n : K) + 2)).map (toEnd K L M f) := by
  -- `dim P + dim M_(n+2) = dim M_n`, as `e` maps `M_n` onto `M_(n+2)`.
  have hPdim := t.finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two_natCast
    (K := K) (M := M) n
  set P := LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K)
  set Q := ((toEnd K L M h).eigenspace ((n : K) + 2)).map (toEnd K L M f)
  have hQ : Q ≤ (toEnd K L M h).eigenspace (n : K) := by
    rintro - ⟨y, hy, rfl⟩
    simpa using t.lie_mem_eigenspace_sub_two hy
  -- `P ≤ ker e` and `Q ≤ range f` meet trivially.
  have hdisj : Disjoint P Q :=
    (t.symm.isCompl_range_toEnd_e_ker_toEnd_f.disjoint.mono_left LinearMap.map_le_range).symm
      |>.mono_left inf_le_left
  -- `f` is injective on `M_(n+2)`, so `dim Q = dim M_(n+2)`.
  have hfinj : Function.Injective
      ((toEnd K L M f).domRestrict ((toEnd K L M h).eigenspace ((n : K) + 2))) := by
    rw [LinearMap.injective_domRestrict_iff]
    have := t.disjoint_ker_toEnd_f_eigenspace_intCast (K := K) (M := M) (j := n + 2) (by omega)
    push_cast at this
    exact this.symm
  have hQdim : finrank K Q = finrank K ((toEnd K L M h).eigenspace ((n : K) + 2)) := by
    rw [show Q = _ from (LinearMap.range_domRestrict _ _).symm,
      LinearMap.finrank_range_of_inj hfinj]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rw [hdisj.eq_bot, finrank_bot] at hsum
  exact (Submodule.eq_of_le_of_finrank_eq (sup_le inf_le_right hQ) (by omega)).symm

/-! ### Weight multiplicities -/

/-- **The weights of `h` are symmetric.** The eigenspaces of `h` at `μ` and at `-μ` have the same
dimension, for every scalar `μ`; for the zero triple both vanish unless `μ = 0`. -/
theorem finrank_eigenspace_toEnd_neg (t : IsSl2TripleOrZero h e f) (μ : K) :
    finrank K ((toEnd K L M h).eigenspace μ) = finrank K ((toEnd K L M h).eigenspace (-μ)) := by
  rcases eq_or_ne h 0 with rfl | hh
  · rcases eq_or_ne μ 0 with rfl | hμ
    · rw [neg_zero]
    · rw [map_zero, End.zero_eigenspace_eq_bot hμ, End.zero_eigenspace_eq_bot (neg_ne_zero.mpr hμ)]
  · exact TauCeti.finrank_eigenspace_toEnd_neg (t.isSl2Triple hh) μ

/-- **The weight multiplicities from the primitive vectors.** The dimension of the eigenspace of `h`
at an integer `i` is the sum over `k : ℕ` of the dimensions of the spaces of primitive vectors of
weight `|i| + 2k`: a copy of `V(n)` has the weight `i`, and then once, exactly when `n ≥ |i|` has
the parity of `i`. -/
theorem finrank_eigenspace_intCast_eq_finsum (t : IsSl2TripleOrZero h e f) (i : ℤ) :
    finrank K ((toEnd K L M h).eigenspace (i : K)) =
      ∑ᶠ k : ℕ, finrank K (LinearMap.ker (toEnd K L M e) ⊓
        (toEnd K L M h).eigenspace ((i.natAbs + 2 * k : ℕ) : K) : Submodule K M) := by
  let d (μ : K) : ℕ := finrank K ((toEnd K L M h).eigenspace μ)
  let p (n : ℕ) : ℕ :=
    finrank K (LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K) : Submodule K M)
  have hstep (n : ℕ) : p n + d ((n + 2 : ℕ) : K) = d n := by
    rw [Nat.cast_add, Nat.cast_ofNat]
    exact t.finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two_natCast
      (K := K) (M := M) n
  -- By the symmetry `d_(-i) = d_i`, it suffices to treat `n = |i|`.
  have hi : d i = d i.natAbs := by
    rcases Int.natAbs_eq i with hi | hi
    · rw [← Int.cast_natCast, ← hi]
    · rw [← Int.cast_natCast, ← neg_eq_iff_eq_neg.mpr hi, Int.cast_neg]
      exact t.finrank_eigenspace_toEnd_neg _
  -- `h` has finitely many eigenvalues, so `d_j = 0` for all large natural numbers `j`.
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp <| Nat.cofinite_eq_atTop ▸
    (toEnd K L M h).eventually_cofinite_eigenspace_eq_bot (Nat.cast_injective (R := K))
  replace hN (j : ℕ) (hj : N ≤ j) : d j = 0 := by
    simp only [d]
    rw [hN j hj, finrank_bot]
  -- Telescope `p_n + d_(n+2) = d_n` along `n, n + 2, …` until `d` vanishes.
  have htel (n m : ℕ) :
      d n = ∑ k ∈ Finset.range m, p (n + 2 * k) + d ((n + 2 * m : ℕ) : K) := by
    induction m with
    | zero => simp
    | succ m ih => rw [ih, Finset.sum_range_succ, add_assoc, ← hstep (n + 2 * m), mul_add_one,
        ← add_assoc n]
  refine hi.trans ?_
  rw [finsum_eq_sum_range_of_forall_eq_zero (K := N), htel _ N, hN _ (by omega), add_zero]
  intro k hk
  have := hstep (i.natAbs + 2 * k)
  rw [hN (i.natAbs + 2 * k) (by omega)] at this
  exact (Nat.add_eq_zero_iff.mp this).1

omit [FiniteDimensional K M] in
attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **The weight multiplicities of an invariant subspace from its primitive vectors.** This is
`TauCeti.IsSl2TripleOrZero.finrank_eigenspace_intCast_eq_finsum` for a finite-dimensional subspace
`N` of `M` stable under `e` and `f`, stated in terms of the eigenspaces of `h` on `M`, which need
not be finite-dimensional. -/
theorem finrank_inf_eigenspace_intCast_eq_finsum (t : IsSl2TripleOrZero h e f) {N : Submodule K M}
    [FiniteDimensional K N] (he : ∀ m ∈ N, ⁅e, m⁆ ∈ N) (hf : ∀ m ∈ N, ⁅f, m⁆ ∈ N) (i : ℤ) :
    finrank K ↥(N ⊓ (toEnd K L M h).eigenspace (i : K)) =
      ∑ᶠ k : ℕ, finrank K ↥(N ⊓ (LinearMap.ker (toEnd K L M e) ⊓
        (toEnd K L M h).eigenspace ((i.natAbs + 2 * k : ℕ) : K))) := by
  have hh (m : M) (hm : m ∈ N) : toEnd K L M h m ∈ N := by
    rw [toEnd_apply_apply, ← t.lie_e_f, lie_lie]
    exact sub_mem (he _ (hf _ hm)) (hf _ (he _ hm))
  have hid (X : End K N) : toEnd K (End K N) N X = X := by rw [toEnd_module_end, LieHom.id_apply]
  rw [← Module.End.finrank_eigenspace_restrict hh, ← hid ((toEnd K L M h).restrict hh),
    (t.restrict hh (by simpa using he) (by simpa using hf)).finrank_eigenspace_intCast_eq_finsum
      (K := K) (M := N) i]
  refine finsum_congr fun k ↦ ?_
  have heig (μ : K) : End.eigenspace ((toEnd K L M h).restrict hh) μ =
      ((toEnd K L M h).eigenspace μ).comap N.subtype :=
    Module.End.genEigenspace_restrict _ N 1 μ hh
  rw [hid, hid, LinearMap.ker_restrict, heig, ← Submodule.comap_inf,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]

/-- **The primitive vectors generate the module under `f`.** A subspace that is stable under `f` and
contains the kernel of `e` is everything. -/
theorem eq_top_of_ker_toEnd_e_le (t : IsSl2TripleOrZero h e f) {N : Submodule K M}
    (he : LinearMap.ker (toEnd K L M e) ≤ N) (hf : ∀ m ∈ N, ⁅f, m⁆ ∈ N) : N = ⊤ := by
  have := HasUniqueDiv.of_isTorsionFree K L
  have hnil : IsNilpotent (toEnd K L M f) := by
    rcases eq_or_ne h 0 with rfl | hh
    · rw [t.f_eq_zero_iff.mpr rfl, map_zero]
      exact IsNilpotent.zero
    · exact (t.isSl2Triple hh).isNilpotent_toEnd_f
  obtain ⟨m, hm⟩ := hnil
  -- Every vector is `a + f b` with `e a = 0`, so `N + fᵏ M = M` for all `k`.
  have key (k : ℕ) : N ⊔ LinearMap.range (toEnd K L M f ^ k) = ⊤ := by
    induction k with
    | zero => simp [Module.End.one_eq_id]
    | succ k ih =>
      have hsup := t.symm.isCompl_range_toEnd_e_ker_toEnd_f (K := K) (M := M) |>.sup_eq_top
      refine eq_top_iff.mpr (ih ▸ sup_le le_sup_left ?_)
      rintro _ ⟨x, rfl⟩
      obtain ⟨_, ⟨b, rfl⟩, a, ha, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top (x := x))
      rw [map_add, ← mul_apply_eq_comp, ← pow_succ]
      refine add_mem (Submodule.mem_sup_right ⟨b, rfl⟩) (Submodule.mem_sup_left ?_)
      exact Module.End.pow_apply_mem_of_forall_mem k (by simpa using hf) a (he ha)
  simpa [hm] using key m

/-- **An element commuting with `f` is determined by its action on the primitive vectors.** If `x`
commutes with `f` and kills the vectors of weight `n` killed by `e`, for every `n : ℕ`, then it acts
on the module by zero. -/
theorem lie_eq_zero_of_forall_ker_toEnd_e_inf_eigenspace (t : IsSl2TripleOrZero h e f) {x : L}
    (hfx : ⁅f, x⁆ = 0)
    (hx : ∀ n : ℕ, ∀ u ∈ LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K),
      ⁅x, u⁆ = 0) (m : M) : ⁅x, m⁆ = 0 := by
  -- The kernel of `x` is stable under `f`, so it suffices that it contains the primitive vectors.
  suffices h : LinearMap.ker (toEnd K L M x) = ⊤ by
    simpa using h.ge (Submodule.mem_top (x := m))
  refine t.eq_top_of_ker_toEnd_e_le ?_ fun m hm ↦ ?_
  · rw [t.ker_toEnd_e_eq_iSup_inf_eigenspace, iSup_le_iff]
    exact hx
  · rw [LinearMap.mem_ker, toEnd_apply_apply] at hm ⊢
    rw [← lie_lie_comm_of_lie_eq_zero hfx, hm, lie_zero]

/-! ### Traces of the neutral element on subspaces -/

/-- Let `W` be a subspace stable under `e`. The injective map `eⁿ : M_(-n) → M_n` embeds the part of
`W` of weight `-n` in that of weight `n`. -/
theorem finrank_inf_eigenspace_neg_le (t : IsSl2TripleOrZero h e f) {W : Submodule K M}
    (he : ∀ w ∈ W, toEnd K L M e w ∈ W) (n : ℕ) :
    finrank K (W ⊓ (toEnd K L M h).eigenspace (-(n : K)) : Submodule K M) ≤
      finrank K (W ⊓ (toEnd K L M h).eigenspace (n : K) : Submodule K M) := by
  have hbij := t.bijOn_toEnd_e_pow_eigenspace_neg (K := K) (M := M) n
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (toEnd K L M e ^ n).restrict fun x hx ↦
      ⟨End.pow_apply_mem_of_forall_mem n he x hx.1, hbij.mapsTo hx.2⟩) fun x y hxy ↦
    Subtype.ext (hbij.injOn x.property.2 y.property.2 (congrArg Subtype.val hxy))

/-- Let `W` be a subspace stable under `e`, and let `v ∉ W` be a vector of weight `-n` such that
`eⁿ v ∈ W`. Then the part of `W` of weight `-n` has smaller dimension than that of weight `n`. -/
theorem finrank_inf_eigenspace_neg_lt (t : IsSl2TripleOrZero h e f) {W : Submodule K M}
    (he : ∀ w ∈ W, toEnd K L M e w ∈ W) {n : ℕ} {v : M}
    (hv : v ∈ (toEnd K L M h).eigenspace (-(n : K))) (hvW : v ∉ W)
    (hev : (toEnd K L M e ^ n) v ∈ W) :
    finrank K (W ⊓ (toEnd K L M h).eigenspace (-(n : K)) : Submodule K M) <
      finrank K (W ⊓ (toEnd K L M h).eigenspace (n : K) : Submodule K M) := by
  have hbij := t.bijOn_toEnd_e_pow_eigenspace_neg (K := K) (M := M) n
  let g := (toEnd K L M e ^ n).restrict (p := W ⊓ (toEnd K L M h).eigenspace (-(n : K)))
    (q := W ⊓ (toEnd K L M h).eigenspace (n : K)) fun x hx ↦
      ⟨End.pow_apply_mem_of_forall_mem n he x hx.1, hbij.mapsTo hx.2⟩
  refine (t.finrank_inf_eigenspace_neg_le he n).lt_of_ne fun h ↦ hvW ?_
  have hg : Function.Injective g := fun x y hxy ↦
    Subtype.ext (hbij.injOn x.property.2 y.property.2 (congrArg Subtype.val hxy))
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hg
    ⟨_, hev, hbij.mapsTo hv⟩
  exact hbij.injOn w.property.2 hv (congrArg Subtype.val hw) ▸ w.property.1

/-- **Positivity of the trace of `h` on a subspace.** Let an `sl₂` triple act on a
finite-dimensional module, and let `W` be a subspace stable under `h` and `e`. Suppose that some
vector `v ∉ W` of weight `-j`, with `j : ℕ`, satisfies `e ^ j v ∈ W`. Then the trace of `h` on `W`
is a nonzero natural number.

For `n : ℕ` the injective map `eⁿ : M_(-n) → M_n` embeds the part of `W` of weight `-n` in that of
weight `n`, so the trace is a sum of nonnegative integers, and that for `n = j` is positive. -/
theorem exists_natCast_eq_trace_toEnd_h_restrict (t : IsSl2TripleOrZero h e f) {W : Submodule K M}
    (hh : ∀ w ∈ W, toEnd K L M h w ∈ W) (he : ∀ w ∈ W, toEnd K L M e w ∈ W) {j : ℕ}
    {v : M} (hv : v ∈ (toEnd K L M h).eigenspace (-(j : K))) (hvW : v ∉ W)
    (hev : (toEnd K L M e ^ j) v ∈ W) :
    ∃ m : ℕ, (m : K) ≠ 0 ∧ (m : K) = LinearMap.trace K W ((toEnd K L M h).restrict hh) := by
  have hj : j ≠ 0 := fun h ↦ hvW (by simpa [h] using hev)
  have hh₀ : h ≠ 0 := by
    rintro rfl
    have hv₀ : v = 0 := by simpa [End.mem_eigenspace_iff, hj, eq_comm] using hv
    exact hvW (hv₀ ▸ zero_mem W)
  have hf := End.iSup_eigenspace_restrict_eq_top
    (iSup_eigenspace_toEnd_intCast_eq_top (K := K) (M := M) (t.isSl2Triple hh₀)) hh
  have hfin : {n : ℤ | End.eigenspace ((toEnd K L M h).restrict hh) (n : K) ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep
      ((End.eigenspaces_iSupIndep _).comp Int.cast_injective)
  obtain ⟨N, hN⟩ := (hfin.image Int.natAbs).bddAbove
  have hNs (n : ℤ) (hn : End.eigenspace ((toEnd K L M h).restrict hh) (n : K) ≠ ⊥) :
      n ∈ Finset.Icc (-N : ℤ) N := by
    have := hN ⟨n, hn, rfl⟩
    exact Finset.mem_Icc.mpr (by omega)
  have htr := End.trace_eq_sum_finrank_eigenspace_intCast_mul hf (a := fun n ↦ (n : K))
    (fun n x hx ↦ End.mem_eigenspace_iff.mp hx) fun n hn _ ↦ hNs n hn
  let E (n : ℤ) : Submodule K M := (toEnd K L M h).eigenspace (n : K)
  let D (n : ℤ) : ℕ := finrank K (W ⊓ E n : Submodule K M)
  have hD (n : ℤ) : finrank K (End.eigenspace ((toEnd K L M h).restrict hh) (n : K)) = D n :=
    End.finrank_eigenspace_restrict hh _
  have hneg (n : ℕ) : E (-n) = (toEnd K L M h).eigenspace (-(n : K)) := by simp [E]
  have hpos (n : ℕ) : E n = (toEnd K L M h).eigenspace (n : K) := by simp [E]
  have hle (n : ℕ) : D (-n) ≤ D n := by
    simp only [D]
    rw [hneg, hpos]
    exact t.finrank_inf_eigenspace_neg_le he n
  have hlt : D (-j) < D j := by
    simp only [D]
    rw [hneg, hpos]
    exact t.finrank_inf_eigenspace_neg_lt he hv hvW hev
  have hjs : (j : ℤ) ∈ Finset.Icc (-N : ℤ) N := hNs j fun h ↦
    (Nat.zero_le _).not_gt (by rwa [← hD j, h, finrank_bot] at hlt)
  -- The terms of the sum at `n` and `-n` add up to `(D n - D (-n)) * n`.
  have hpos : 0 < ∑ n ∈ Finset.Icc (-N : ℤ) N, (D n : ℤ) * n := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj
    rw [Finset.sum_Icc_neg_natCast_eq_add_sum_range, mul_zero, zero_add]
    have hterm (m : ℕ) : (D (-(m + 1)) : ℤ) * (-(m + 1)) + D (m + 1) * (m + 1) =
      ((D (m + 1) : ℤ) - D (-(m + 1))) * (m + 1) := by ring
    simp only [hterm]
    refine Finset.sum_pos' (fun m _ ↦ mul_nonneg ?_ (by omega))
      ⟨i, Finset.mem_range.mpr (by simp at hjs; omega), mul_pos ?_ (by omega)⟩
    · exact sub_nonneg.mpr (by exact_mod_cast hle (m + 1))
    · exact sub_pos.mpr (by exact_mod_cast hlt)
  lift ∑ n ∈ Finset.Icc (-N : ℤ) N, (D n : ℤ) * n to ℕ using hpos.le with m hm
  refine ⟨m, Nat.cast_ne_zero.mpr (by omega), ?_⟩
  rw [htr, ← Int.cast_natCast (R := K) m, hm]
  push_cast
  exact Finset.sum_congr rfl fun n _ ↦ by rw [hD]

/-! ### The adjoint grading -/

variable [FiniteDimensional K L]

/-- **`⁅e, L(0)⁆ = L(2)`.** For a zero-inclusive triple `(h, e, f)` in a finite-dimensional Lie
algebra over a field of characteristic zero, `ad e` maps the `0`-eigenspace of `ad h` onto its
`2`-eigenspace. For the zero triple both sides vanish. -/
theorem map_ad_e_eigenspace_zero (t : IsSl2TripleOrZero h e f) :
    ((ad K L h).eigenspace 0).map (ad K L e) = (ad K L h).eigenspace 2 := by
  rw [ad_eq_toEnd]
  simpa using t.map_toEnd_e_eigenspace_intCast (K := K) (M := L) (j := 0) (by norm_num)

end Field

/-! ### Locally nilpotent modules -/

section LocallyNilpotent

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] {h e f : L}

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **`eⁿ` maps `M_(-n)` bijectively onto `M_n` on a locally nilpotent module.** For a
zero-inclusive triple acting on a module, of any dimension, on which `e` and `f` act locally
nilpotently (`TauCeti.Sl2.bijOn_e_pow_eigenspace_neg_of_locallyNilpotent`). -/
theorem bijOn_toEnd_e_pow_eigenspace_neg_of_locallyNilpotent (t : IsSl2TripleOrZero h e f)
    (he : ∀ m : M, ∃ a : ℕ, (toEnd K L M e ^ a) m = 0)
    (hf : ∀ m : M, ∃ b : ℕ, (toEnd K L M f ^ b) m = 0) (n : ℕ) :
    Set.BijOn (toEnd K L M e ^ n) ((toEnd K L M h).eigenspace (-(n : K)))
      ((toEnd K L M h).eigenspace (n : K)) :=
  have hr := t.map (toEnd K L M)
  Sl2.bijOn_e_pow_eigenspace_neg_of_locallyNilpotent hr.lie_h_e_nsmul hr.lie_h_f_nsmul hr.lie_e_f
    he hf n

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **`fⁿ` maps `M_n` bijectively onto `M_(-n)` on a locally nilpotent module.** For a
zero-inclusive triple acting on a module, of any dimension, on which `e` and `f` act locally
nilpotently (`TauCeti.Sl2.bijOn_f_pow_eigenspace_of_locallyNilpotent`). -/
theorem bijOn_toEnd_f_pow_eigenspace_of_locallyNilpotent (t : IsSl2TripleOrZero h e f)
    (he : ∀ m : M, ∃ a : ℕ, (toEnd K L M e ^ a) m = 0)
    (hf : ∀ m : M, ∃ b : ℕ, (toEnd K L M f ^ b) m = 0) (n : ℕ) :
    Set.BijOn (toEnd K L M f ^ n) ((toEnd K L M h).eigenspace (n : K))
      ((toEnd K L M h).eigenspace (-(n : K))) :=
  have hr := t.map (toEnd K L M)
  Sl2.bijOn_f_pow_eigenspace_of_locallyNilpotent hr.lie_h_e_nsmul hr.lie_h_f_nsmul hr.lie_e_f
    he hf n

end LocallyNilpotent

end IsSl2TripleOrZero

end TauCeti
