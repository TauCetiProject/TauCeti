/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Solvable
public import TauCeti.Algebra.Lie.Basic
public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.HyperbolicShift.Existence
import TauCeti.Algebra.Lie.InvariantForm.Centralizer
import TauCeti.Algebra.Lie.SkewAdjoint
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.EigenspaceMap
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.PrimitivePair
import TauCeti.Algebra.Ring.Parity
import TauCeti.LinearAlgebra.BilinearForm.Flip
import TauCeti.LinearAlgebra.BilinearForm.Null.Pair
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# Classification of integral alcove shifts in orthogonal and symplectic Lie algebras

Let `(h, e, f)` be a zero-inclusive `sl₂` triple (`TauCeti.IsSl2TripleOrZero`) in the Lie algebra
`skewAdjointLieSubalgebra B` of a nondegenerate symmetric or alternating form `B` on a
finite-dimensional vector space `M` over a field `K` of characteristic zero. This file determines
the elements `y` of the Lie algebra with the following properties
(`TauCeti.IsIntegralAlcoveShift`):

* `y` lies in the derived algebra of the centralizer `𝔷` of the triple;
* `y` is diagonalizable on `M` with integral eigenvalues;
* the only possible integral eigenvalues of `ad y` on `𝔷` are `0`, `1` and `-1`.

For `y = 2 ν` the last condition says that `|α(ν)| < 1` for all roots `α` of `𝔷`, that is, that `ν`
lies in the interior of the union of the closed alcoves containing the origin.

Let `U_n` be the space of primitive vectors of weight `n`, with the form `γ_n(u, v) = B(u, fⁿ v)`
(`LinearMap.BilinForm.primitiveForm`). The dimension of `U_n` is the number of Jordan blocks of `e`
of size `n + 1`. The answer (`TauCeti.isIntegralAlcoveShift_iff_exists_isHyperbolicShift`) is that
these `y` are the hyperbolic shifts (`TauCeti.IsHyperbolicShift`) for the finite sets `J` such
that `γ_n` is symmetric and `dim U_n ≥ 3` for all `n ∈ J`; the set `J` is determined by `y`
(`TauCeti.IsHyperbolicShift.unique`). For alternating `B` the form `γ_n ≠ 0` is symmetric exactly
for odd `n`, and for symmetric `B` exactly for even `n`. So the sizes `j = n + 1` of the Jordan
blocks which occur are the even `j` of multiplicity at least three for the symplectic Lie algebra,
and the odd `j` of multiplicity at least three for the orthogonal one.

This is the shape of the real parts `(h + y) / 2` of the extraneous points in the lists of Ciubotaru
and Harris for the symplectic and spin groups: `y` is a sum of vectors `ε_j v_j` with
`ε_j ∈ {0, 1}`, over the same sizes `j`. The comparison of weight multiplicities by which they
exclude these points thus holds for every nonzero integral alcove shift
(`TauCeti.IsIntegralAlcoveShift.exists_isGreatest_finrank_eigenspace_add_ne`).

## Outline of the proof

For `u, v ∈ U_n` let `T_n(u, v)` be the element of `𝔷` from
`TauCeti/Algebra/Lie/Sl2/TripleOrZero/PrimitivePair.lean`, which maps `p ∈ U_n` to `γ_n(p, v) u -
γ_n(u, p) v`. If `y u = a u` and `y v = b v`, then `⁅y, T_n(u, v)⁆ = (a + b) T_n(u, v)`. So for an
integral alcove shift `y`, `T_n(u, v)` vanishes if `|a + b| ≥ 2`, and then `u` and `v` are
proportional or orthogonal to `U_n`. For alternating `γ_n`, the case `u = v` gives `y = 0` on `U_n`.
For symmetric `γ_n` it leaves the eigenvalues `1` and `-1` once each, besides `0`, or the case that
`U_n` is a hyperbolic plane. In a hyperbolic plane, `𝔷` acts by the abelian Lie algebra `so(2)`, so
the derived algebra acts by zero. This is why `dim U_n ≥ 3`.

Conversely let `y` be a hyperbolic shift for `J`, let `n ∈ J` be such that `γ_n` is symmetric, and
let `u` and `v` be eigenvectors for `1` and `-1` in `U_n`. If `dim U_n ≥ 3`, there is `w ∈ U_n` with
`y w = 0` and `γ_n(w, w) ≠ 0`. Then `⁅T_n(u, w), T_n(w, v)⁆ = γ_n(w, w) T_n(u, v)` lies in the
derived algebra, and `y` is a linear combination of these `T_n(u, v)`.

## Main definitions

* `TauCeti.IsIntegralAlcoveShift`: the conditions on `y` above.

## Main results

* `TauCeti.isIntegralAlcoveShift_iff_exists_isHyperbolicShift`: the classification.
* `TauCeti.isIntegralAlcoveShift_iff_of_isAlt` and `TauCeti.isIntegralAlcoveShift_iff_of_isSymm`:
  the symplectic and orthogonal cases in terms of the parity of `n`.
* `TauCeti.IsHyperbolicShift.exists_primitiveForm_eq_one`: the eigenvectors of a hyperbolic shift
  for `1` and `-1` in `U_n` contain a hyperbolic pair for `γ_n`.
* `TauCeti.IsIntegralAlcoveShift.exists_isGreatest_finrank_eigenspace_add_ne`: the greatest
  integer at which the weight multiplicities of `h + y` and `h` differ, and the difference `1`.
* `TauCeti.IsIntegralAlcoveShift.eq_zero_of_mapDomain_eq`: if these multiplicities are the row and
  column margins of an array with rows symmetric about the diagonal, then `y = 0`.
* `TauCeti.IsSl2TripleOrZero.exists_isIntegralAlcoveShift`: over a separably closed field, every
  admissible `J` occurs.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §8.2, Theorem 8.5 and Remark 8.6, and §10.2, proof of Theorem 10.3.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, Chapter 5, §5.1, and Chapter 6, §6.1, for the centralizer of a triple.
-/

public section

open LieModule Module LinearMap.BilinForm

namespace TauCeti

/-- **Integral alcove shifts.** For elements `e` and `f` of a Lie algebra `L` acting on `M`, an
element `y` of `L` is an integral alcove shift if it lies in the derived algebra of the centralizer
of `e` and `f`, is diagonalizable on `M` with integral eigenvalues, and every integral eigenvalue of
`ad y` on the centralizer is `0`, `1` or `-1`. If `(h, e, f)` is a zero-inclusive triple, the
centralizer of `e` and `f` is that of the triple.

If `K` has characteristic zero, `M` is finite-dimensional and faithful, and the centralizer of the
triple is reductive, as for a triple in the orthogonal or symplectic Lie algebra of a nondegenerate
form, then for `y` with the first two properties all eigenvalues of `ad y` on the centralizer are
integers, and the last property says that the roots of the centralizer take values of absolute value
less than `1` at `ν = y / 2`. -/
structure IsIntegralAlcoveShift (K M : Type*) {L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] (e f y : L) : Prop where
  /-- `y` lies in the derived algebra of the centralizer of `e` and `f`. -/
  mem_map_derivedSeries :
    y ∈ (LieAlgebra.derivedSeries K ↥(lieAnnihilator K L e ⊓ lieAnnihilator K L f) 1).toSubmodule.map
      (lieAnnihilator K L e ⊓ lieAnnihilator K L f).incl.toLinearMap
  /-- The eigenspaces of `y` at the integers span the module. -/
  iSup_eigenspace_toEnd_intCast_eq_top : ⨆ i : ℤ, (toEnd K L M y).eigenspace (i : K) = ⊤
  /-- On the elements commuting with `e` and `f`, `ad y` has no integral eigenvalue of absolute
  value at least two. -/
  eq_zero_of_lie_eq_zsmul (x : L) (hex : ⁅e, x⁆ = 0) (hfx : ⁅f, x⁆ = 0) (i : ℤ) (hi : 2 ≤ |i|)
    (hx : ⁅y, x⁆ = i • x) : x = 0

/-- Membership in the centralizer of `e` and `f`, with the brackets in the other order. -/
private theorem mem_lieAnnihilator_inf {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {e f x : L} : x ∈ lieAnnihilator K L e ⊓ lieAnnihilator K L f ↔ ⁅e, x⁆ = 0 ∧ ⁅f, x⁆ = 0 := by
  rw [LieSubalgebra.mem_inf, mem_lieAnnihilator, mem_lieAnnihilator, ← lie_skew, neg_eq_zero,
    ← lie_skew x f, neg_eq_zero]

namespace IsIntegralAlcoveShift

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
  [LieRingModule L M] [LieModule K L M] {e f y : L}

/-- An integral alcove shift commutes with the raising element. -/
theorem lie_e (s : IsIntegralAlcoveShift K M e f y) : ⁅e, y⁆ = 0 := by
  obtain ⟨z, -, rfl⟩ := s.mem_map_derivedSeries
  exact (mem_lieAnnihilator_inf.mp z.property).1

/-- An integral alcove shift commutes with the lowering element. -/
theorem lie_f (s : IsIntegralAlcoveShift K M e f y) : ⁅f, y⁆ = 0 := by
  obtain ⟨z, -, rfl⟩ := s.mem_map_derivedSeries
  exact (mem_lieAnnihilator_inf.mp z.property).2

end IsIntegralAlcoveShift

/-! ### Eigenvectors in the spaces of primitive vectors -/

section InvariantForm

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
  [LieRingModule L M] [LieModule K L M] {B : LinearMap.BilinForm K M} {h e f y : L} {n : ℕ}
  {u v w : M}

variable (K M) in
/-- The space `U_n` of primitive vectors of weight `n`. -/
private abbrev primitives (h e : L) (n : ℕ) : Submodule K M :=
  LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K)

/-- If `y` commutes with `e` and `f` and is diagonalizable with integral eigenvalues, then `U_n` is
contained in a subspace as soon as the eigenvectors of `y` in `U_n` are. -/
private theorem primitives_le_of_forall (t : IsSl2TripleOrZero h e f) (hey : ⁅e, y⁆ = 0)
    (hfy : ⁅f, y⁆ = 0) (hint : ⨆ i : ℤ, (toEnd K L M y).eigenspace (i : K) = ⊤) {N : Submodule K M}
    (hN : ∀ i : ℤ, ∀ x ∈ primitives K M h e n, ⁅y, x⁆ = (i : K) • x → x ∈ N) :
    primitives K M h e n ≤ N := by
  refine Submodule.le_of_forall_mem_eigenspace_algebraMap (k := K) (f := toEnd K L M y)
    (μ := fun i : ℤ ↦ (i : K)) (fun _ ↦ t.lie_mem_ker_toEnd_e_inf_eigenspace hey hfy) ?_ ?_
  · simp [hint]
  · simpa using hN

/-- The symmetry of `γ_n`, in terms of `B`. -/
private theorem apply_swap (hs : (B.primitiveForm h e f n).IsSymm) (hu : u ∈ primitives K M h e n)
    (hv : v ∈ primitives K M h e n) :
    B v ((toEnd K L M f ^ n) u) = B u ((toEnd K L M f ^ n) v) := by
  simpa only [primitiveForm_apply, RingHom.id_apply] using hs.eq ⟨v, hv⟩ ⟨u, hu⟩

variable [CharZero K]

/-- For symmetric `γ_n` and `x` in the centralizer, `x u` is orthogonal to `u`. -/
private theorem apply_lie_self (hB : B.lieInvariant L) (hs : (B.primitiveForm h e f n).IsSymm)
    {x : L} (hfx : ⁅f, x⁆ = 0) (hu : u ∈ primitives K M h e n)
    (hxu : ⁅x, u⁆ ∈ primitives K M h e n) : B u ((toEnd K L M f ^ n) ⁅x, u⁆) = 0 := by
  have h := apply_lie_toEnd_pow_apply_of_lie_eq_zero hB hfx n u u
  rwa [apply_swap hs hu hxu, self_eq_neg] at h

/-- An eigenvector `u` of `y` in `U_n` for `a` is zero if it is orthogonal for `γ_n` to the
eigenvectors in `U_n` for `-a`: it is orthogonal to all others anyway. -/
private theorem eq_zero_of_forall_apply_eq_zero (hB : B.lieInvariant L)
    (t : IsSl2TripleOrZero h e f) (hey : ⁅e, y⁆ = 0) (hfy : ⁅f, y⁆ = 0)
    (hint : ⨆ i : ℤ, (toEnd K L M y).eigenspace (i : K) = ⊤)
    (hnd : (B.primitiveForm h e f n).Nondegenerate) {a : ℤ} (hu : u ∈ primitives K M h e n)
    (hyu : ⁅y, u⁆ = (a : K) • u)
    (huv : ∀ v ∈ primitives K M h e n, ⁅y, v⁆ = ((-a : ℤ) : K) • v →
      B u ((toEnd K L M f ^ n) v) = 0) : u = 0 := by
  refine congrArg Subtype.val (hnd.1 ⟨u, hu⟩ fun p ↦ ?_)
  rw [primitiveForm_apply]
  refine primitives_le_of_forall t hey hfy hint (N := LinearMap.ker (B u ∘ₗ (toEnd K L M f ^ n)))
    (fun b v hv hyv ↦ ?_) p.property
  rw [LinearMap.mem_ker, LinearMap.comp_apply]
  rcases eq_or_ne b (-a) with rfl | hab
  · exact huv v hv hyv
  · have hab : a + b ≠ 0 := by omega
    exact apply_toEnd_pow_apply_eq_zero_of_lie_eq_smul hB hfy
      (.of_ne_zero (by exact_mod_cast hab)) hyu hyv n

/-- If `y` acts on `U_n` by a nonzero operator, then `U_n` has eigenvectors of `y` for `a > 0` and
`-a` that are isotropic and not orthogonal. -/
private theorem exists_pair (hB : B.lieInvariant L) (t : IsSl2TripleOrZero h e f)
    (hey : ⁅e, y⁆ = 0) (hfy : ⁅f, y⁆ = 0)
    (hint : ⨆ i : ℤ, (toEnd K L M y).eigenspace (i : K) = ⊤)
    (hnd : (B.primitiveForm h e f n).Nondegenerate)
    (hy : ∃ w ∈ primitives K M h e n, ⁅y, w⁆ ≠ 0) :
    ∃ a : ℤ, 0 < a ∧ ∃ u ∈ primitives K M h e n, ∃ v ∈ primitives K M h e n, ⁅y, u⁆ = (a : K) • u ∧
      ⁅y, v⁆ = ((-a : ℤ) : K) • v ∧ B u ((toEnd K L M f ^ n) u) = 0 ∧
      B v ((toEnd K L M f ^ n) v) = 0 ∧ B u ((toEnd K L M f ^ n) v) ≠ 0 := by
  have hself {a : ℤ} (ha : a + a ≠ 0) {u : M} (hu : ⁅y, u⁆ = (a : K) • u) :
      B u ((toEnd K L M f ^ n) u) = 0 :=
    apply_toEnd_pow_apply_eq_zero_of_lie_eq_smul hB hfy (.of_ne_zero (by exact_mod_cast ha)) hu hu
      n
  -- An eigenvector for `a` is not orthogonal to all eigenvectors for `-a`.
  have key {a : ℤ} {u : M} (hu : u ∈ primitives K M h e n) (hyu : ⁅y, u⁆ = (a : K) • u)
      (hu0 : u ≠ 0) : ∃ v ∈ primitives K M h e n, ⁅y, v⁆ = ((-a : ℤ) : K) • v ∧
        B u ((toEnd K L M f ^ n) v) ≠ 0 := by
    by_contra! hcon
    exact hu0 (eq_zero_of_forall_apply_eq_zero hB t hey hfy hint hnd hu hyu hcon)
  obtain ⟨a, ha, u, hu, hyu, hu0⟩ :
      ∃ a : ℤ, 0 < a ∧ ∃ u ∈ primitives K M h e n, ⁅y, u⁆ = (a : K) • u ∧ u ≠ 0 := by
    obtain ⟨a, u, hu, hyu, hau⟩ :
        ∃ a : ℤ, ∃ u ∈ primitives K M h e n, ⁅y, u⁆ = (a : K) • u ∧ (a : K) • u ≠ 0 := by
      obtain ⟨w, hw, hw0⟩ := hy
      by_contra! hcon
      have hker : primitives K M h e n ≤ LinearMap.ker (toEnd K L M y) :=
        primitives_le_of_forall t hey hfy hint fun a u hu hyu ↦ by
          rw [LinearMap.mem_ker, toEnd_apply_apply, hyu, hcon a u hu hyu]
      exact hw0 (by simpa using hker hw)
    obtain ⟨ha, hu0⟩ := smul_ne_zero_iff.mp hau
    rw [Int.cast_ne_zero] at ha
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · obtain ⟨v, hv, hyv, huv⟩ := key hu hyu hu0
      exact ⟨-a, by omega, v, hv, hyv, by rintro rfl; simp at huv⟩
    · exact ⟨a, hpos, u, hu, hyu, hu0⟩
  obtain ⟨v, hv, hyv, huv⟩ := key hu hyu hu0
  exact ⟨a, ha, u, hu, v, hv, hyu, hyv, hself (by omega) hyu, hself (by omega) hyv, huv⟩

/-- If `U_n` is a hyperbolic plane, then the derived algebra of the centralizer kills its isotropic
lines: they are stable under the centralizer, which thus acts on them by scalars. -/
private theorem lie_eq_zero_of_le_span_pair (hB : B.lieInvariant L) (t : IsSl2TripleOrZero h e f)
    (s : IsIntegralAlcoveShift K M e f y) (hs : (B.primitiveForm h e f n).IsSymm)
    (hu : u ∈ primitives K M h e n) (huu : B u ((toEnd K L M f ^ n) u) = 0)
    (huv : B u ((toEnd K L M f ^ n) v) ≠ 0)
    (hle : primitives K M h e n ≤ Submodule.span K {u, v}) : ⁅y, u⁆ = 0 := by
  have key {x : L} (hex : ⁅e, x⁆ = 0) (hfx : ⁅f, x⁆ = 0) : ∃ c : K, ⁅x, u⁆ = c • u := by
    have hxu := t.lie_mem_ker_toEnd_e_inf_eigenspace hex hfx hu
    obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp (hle hxu)
    have h2 := apply_lie_self hB hs hfx hu hxu
    simp only [← hcd, map_add, map_smul, huu, smul_eq_mul, mul_zero, zero_add] at h2
    refine ⟨c, ?_⟩
    rw [← hcd, (mul_eq_zero.mp h2).resolve_right huv, zero_smul, add_zero]
  obtain ⟨z, hz, rfl⟩ := s.mem_map_derivedSeries
  have hker := LieAlgebra.derivedSeries_one_le_ker
    (L := ↥(lieAnnihilator K L e ⊓ lieAnnihilator K L f))
    (((toEnd K L M : L →ₗ[K] End K M).flip u) ∘ₗ
      (lieAnnihilator K L e ⊓ lieAnnihilator K L f).incl.toLinearMap) (fun a b ↦ ?_) hz
  · simpa using hker
  · obtain ⟨hea, hfa⟩ := mem_lieAnnihilator_inf.mp a.property
    obtain ⟨heb, hfb⟩ := mem_lieAnnihilator_inf.mp b.property
    obtain ⟨c, hc⟩ := key hea hfa
    obtain ⟨d, hd⟩ := key heb hfb
    simp [hc, hd, smul_smul, mul_comm]

/-! ### Hyperbolic shifts and the forms on the primitive vectors -/

variable [FiniteDimensional K M] {J : Finset ℕ}

/-- **The hyperbolic pairs of a hyperbolic shift.** Let `B` be an invariant form, let `y` be a
hyperbolic shift for `J`, and let `n ∈ J` be such that `γ_n` is nondegenerate. Then `U_n` has
eigenvectors `u` and `v` of `y` for `1` and `-1` with `γ_n(u, u) = 0`, `γ_n(v, v) = 0` and
`γ_n(u, v) = 1`, and every eigenvector of `y` in `U_n` for `1` or `-1` is a multiple of `u` or `v`,
respectively. This is the converse of `TauCeti.IsSl2TripleOrZero.exists_isHyperbolicShift`. -/
theorem IsHyperbolicShift.exists_primitiveForm_eq_one (s : IsHyperbolicShift K M h e f y J)
    (hB : B.lieInvariant L) (t : IsSl2TripleOrZero h e f)
    (hnd : (B.primitiveForm h e f n).Nondegenerate) (hn : n ∈ J) :
    ∃ u v : ↥(LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K)),
      ⁅y, (u : M)⁆ = u ∧ ⁅y, (v : M)⁆ = -v ∧ B.primitiveForm h e f n u u = 0 ∧
      B.primitiveForm h e f n v v = 0 ∧ B.primitiveForm h e f n u v = 1 ∧
      (∀ w ∈ LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K),
        ⁅y, w⁆ = w → ∃ c : K, c • (u : M) = w) ∧
      ∀ w ∈ LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K),
        ⁅y, w⁆ = -w → ∃ c : K, c • (v : M) = w := by
  have h1 := s.finrank_ker_toEnd_e_inf_eigenspace_inf_eigenspace_one n
  have h2 := s.finrank_ker_toEnd_e_inf_eigenspace_inf_eigenspace_neg_one n
  rw [ite_eq_left hn] at h1 h2
  have hy : ∃ w ∈ primitives K M h e n, ⁅y, w⁆ ≠ 0 := by
    obtain ⟨⟨w, hw⟩, hw0, -⟩ := finrank_eq_one_iff'.mp h1
    refine ⟨w, hw.1, ?_⟩
    rw [show ⁅y, w⁆ = w by simpa using hw.2]
    exact fun h ↦ hw0 (Subtype.ext h)
  obtain ⟨a, ha, u, hu, v, hv, hyu, hyv, huu, hvv, huv⟩ :=
    TauCeti.exists_pair hB t s.lie_e s.lie_f (s.iSup_eigenspace_toEnd_intCast_eq_top t) hnd hy
  have hu0 : u ≠ 0 := by rintro rfl; simp at huv
  have hv0 : v ≠ 0 := by rintro rfl; simp at huv
  obtain rfl : a = 1 := by
    have : a = 0 ∨ a = 1 ∨ a = -1 := by
      exact_mod_cast s.eq_zero_or_eq_one_or_eq_neg_one t hu0 hyu
    omega
  simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul] at hyu hyv
  -- Scale `v` so that `γ_n(u, v) = 1`.
  refine ⟨⟨u, hu⟩, (B u ((toEnd K L M f ^ n) v))⁻¹ • ⟨v, hv⟩, hyu, by simp [hyv],
    by rwa [primitiveForm_apply], by simp [primitiveForm_apply, hvv],
    by simp [primitiveForm_apply, huv], fun w hw hyw ↦ ?_, fun w hw hyw ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨u, hu, by simpa using hyu⟩
      (fun h ↦ hu0 (congrArg Subtype.val h))).mp h1 ⟨w, hw, by simpa using hyw⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨v, hv, by simpa using hyv⟩
      (fun h ↦ hv0 (congrArg Subtype.val h))).mp h2 ⟨w, hw, by simpa using hyw⟩
    refine ⟨c * B u ((toEnd K L M f ^ n) v), ?_⟩
    simpa [smul_smul, huv] using congrArg Subtype.val hc

/-- Let `y` be a hyperbolic shift for `J` such that `γ_n` is symmetric for `n ∈ J`. Then an
eigenvector of `ad y` in the centralizer with an integral eigenvalue of absolute value at least two
acts by zero: it would exchange the eigenspaces of `y` for `1` and `-1`. -/
private theorem IsHyperbolicShift.lie_eq_zero_of_lie_eq_zsmul (s : IsHyperbolicShift K M h e f y J)
    (hB : B.lieInvariant L) (t : IsSl2TripleOrZero h e f)
    (hnd : ∀ n, (B.primitiveForm h e f n).Nondegenerate)
    (hs : ∀ n ∈ J, (B.primitiveForm h e f n).IsSymm) {x : L} (hex : ⁅e, x⁆ = 0) (hfx : ⁅f, x⁆ = 0)
    {i : ℤ} (hi : 2 ≤ |i|) (hx : ⁅y, x⁆ = i • x) (m : M) : ⁅x, m⁆ = 0 := by
  refine t.lie_eq_zero_of_forall_ker_toEnd_e_inf_eigenspace (K := K) hfx (fun n ↦ ?_) m
  suffices hle : primitives K M h e n ≤ LinearMap.ker (toEnd K L M x) from
    fun p hp ↦ by simpa using hle hp
  refine primitives_le_of_forall t s.lie_e s.lie_f (s.iSup_eigenspace_toEnd_intCast_eq_top t)
    fun c p hp hyp ↦ ?_
  rw [LinearMap.mem_ker, toEnd_apply_apply]
  by_contra hxp
  have hxpU := t.lie_mem_ker_toEnd_e_inf_eigenspace hex hfx hp
  have hp0 : p ≠ 0 := by rintro rfl; simp at hxp
  -- `x` moves the eigenvalue `c` of `p` to the eigenvalue `i + c`, so these are `1` and `-1`.
  have hyxp : ⁅y, ⁅x, p⁆⁆ = ((i + c : ℤ) : K) • ⁅x, p⁆ := by
    rw [leibniz_lie, hx, hyp]
    simp [add_smul, Int.cast_smul_eq_zsmul]
  have hc : c = 0 ∨ c = 1 ∨ c = -1 := by
    exact_mod_cast s.eq_zero_or_eq_one_or_eq_neg_one t hp0 hyp
  have hic : i + c = 0 ∨ i + c = 1 ∨ i + c = -1 := by
    exact_mod_cast s.eq_zero_or_eq_one_or_eq_neg_one t hxp hyxp
  have hnJ : n ∈ J := by
    by_contra hnJ
    have h0 := s.lie_eq_zero_of_notMem t hnJ hp
    rw [hyp, smul_eq_zero, Int.cast_eq_zero] at h0
    have := h0.resolve_right hp0
    grind
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, -, -, -, -, huv, h1, h2⟩ :=
    s.exists_primitiveForm_eq_one hB t (hnd n) hnJ
  rw [primitiveForm_apply] at huv
  have hself := apply_lie_self hB (hs n hnJ) hfx hp hxpU
  have hvu : B v ((toEnd K L M f ^ n) u) = 1 := by rwa [apply_swap (hs n hnJ) hu hv]
  obtain ⟨rfl, hic⟩ | ⟨rfl, hic⟩ : (c = 1 ∧ i + c = -1) ∨ (c = -1 ∧ i + c = 1) := by grind
  · obtain ⟨a, rfl⟩ := h1 p hp (by simpa using hyp)
    obtain ⟨b, hb⟩ := h2 _ hxpU (by rw [hyxp, hic]; simp)
    rw [← hb] at hself hxp
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, huv, one_ne_zero, or_false]
      at hself
    rcases hself with rfl | rfl <;> simp at hp0 hxp
  · obtain ⟨a, rfl⟩ := h2 p hp (by simpa using hyp)
    obtain ⟨b, hb⟩ := h1 _ hxpU (by rw [hyxp, hic]; simp)
    rw [← hb] at hself hxp
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, hvu, one_ne_zero, or_false]
      at hself
    rcases hself with rfl | rfl <;> simp at hp0 hxp

/-- If `y` is a hyperbolic shift for `J`, `n ∈ J` and `dim U_n ≥ 3`, then the kernel of `y` on `U_n`
contains an anisotropic vector for `γ_n`. -/
private theorem IsHyperbolicShift.exists_lie_eq_zero_apply_ne_zero
    (s : IsHyperbolicShift K M h e f y J) (hB : B.lieInvariant L) (t : IsSl2TripleOrZero h e f)
    (hnd : (B.primitiveForm h e f n).Nondegenerate) (hs : (B.primitiveForm h e f n).IsSymm)
    (hn : n ∈ J) (h3 : 3 ≤ finrank K (primitives K M h e n)) :
    ∃ w ∈ primitives K M h e n, ⁅y, w⁆ = 0 ∧ B w ((toEnd K L M f ^ n) w) ≠ 0 := by
  have hstab (N : Submodule K M) := primitives_le_of_forall (n := n) (N := N) t s.lie_e s.lie_f
    (s.iSup_eigenspace_toEnd_intCast_eq_top t)
  obtain ⟨⟨u, _⟩, ⟨v, _⟩, -, -, huu, -, huv, h1, h2⟩ :=
    s.exists_primitiveForm_eq_one hB t hnd hn
  rw [primitiveForm_apply] at huu huv
  by_contra! hcon
  -- The kernel of `y` on `U_n` is not zero, because `U_n` is not the plane of `u` and `v`.
  obtain ⟨w, hw, hyw, hw0⟩ : ∃ w ∈ primitives K M h e n, ⁅y, w⁆ = 0 ∧ w ≠ 0 := by
    by_contra! hker
    have hle : primitives K M h e n ≤ Submodule.span K {u, v} := hstab _ fun c p hp hyp ↦ by
      by_cases hp0 : p = 0
      · exact hp0 ▸ Submodule.zero_mem _
      rcases s.eq_zero_or_eq_one_or_eq_neg_one t hp0 hyp with hc | hc | hc <;> rw [hc] at hyp
      · exact absurd (hker p hp (by simpa using hyp)) hp0
      · obtain ⟨a, rfl⟩ := h1 p hp (by simpa using hyp)
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · obtain ⟨a, rfl⟩ := h2 p hp (by simpa using hyp)
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    have := Submodule.finrank_mono hle
    rw [finrank_span_pair_of_null (b := B.compl₂ (toEnd K L M f ^ n)) (by simpa using huu)
      (by simp [huv])] at this
    omega
  -- By polarization the form `γ_n` vanishes on the kernel, so `w` is zero.
  refine hw0 (eq_zero_of_forall_apply_eq_zero (a := 0) hB t s.lie_e s.lie_f
    (s.iSup_eigenspace_toEnd_intCast_eq_top t) hnd hw (by simpa using hyw) fun p hp hyp ↦ ?_)
  have hyp : ⁅y, p⁆ = 0 := by simpa using hyp
  have h := hcon (w + p) (add_mem hw hp) (by rw [lie_add, hyw, hyp, add_zero])
  simp only [map_add, LinearMap.add_apply, hcon w hw hyw, hcon p hp hyp, apply_swap hs hw hp,
    zero_add, add_zero] at h
  exact add_self_eq_zero.mp h

end InvariantForm

/-! ### The classification -/

section SkewAdjoint

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] {B : LinearMap.BilinForm K M} {h e f y : skewAdjointLieSubalgebra B}
  {n : ℕ} {u v w : M} {ε : K} {J : Finset ℕ}

namespace IsIntegralAlcoveShift

/-- Eigenvectors of an integral alcove shift in `U_n` whose eigenvalues add up to at least two in
absolute value are proportional, or orthogonal to `U_n`: the operator `T_n(u, v)` vanishes. -/
private theorem apply_smul_eq_apply_smul (s : IsIntegralAlcoveShift K M e f y)
    (hB : ∀ x y, B y x = ε * B x y) (t : IsSl2TripleOrZero h e f) (hu : u ∈ primitives K M h e n)
    (hv : v ∈ primitives K M h e n) {a b : ℤ} (hyu : ⁅y, u⁆ = (a : K) • u)
    (hyv : ⁅y, v⁆ = (b : K) • v) (hab : 2 ≤ |a + b|) (hw : w ∈ primitives K M h e n) :
    B w ((toEnd K _ M f ^ n) v) • u = B u ((toEnd K _ M f ^ n) w) • v := by
  have hT : skewAdjointOfPrimitivePair hB f n u v = 0 :=
    s.eq_zero_of_lie_eq_zsmul _ (t.lie_e_skewAdjointOfPrimitivePair hB hu hv)
      (t.lie_f_skewAdjointOfPrimitivePair hB hu hv) (a + b) hab <| by
        rw [lie_skewAdjointOfPrimitivePair hB n s.lie_f, hyu, hyv]
        simp [add_smul, Int.cast_smul_eq_zsmul]
  rw [← sub_eq_zero, ← t.skewAdjointOfPrimitivePair_lie hB hu.2 hv.2 hw, hT, zero_lie]

/-- If `γ_n` is alternating, then an integral alcove shift kills `U_n`. -/
private theorem lie_eq_zero_of_isAlt (s : IsIntegralAlcoveShift K M e f y)
    (hB : ∀ x y, B y x = ε * B x y) (t : IsSl2TripleOrZero h e f)
    (hnd : (B.primitiveForm h e f n).Nondegenerate) (ha : (B.primitiveForm h e f n).IsAlt)
    (hw : w ∈ primitives K M h e n) : ⁅y, w⁆ = 0 := by
  suffices hle : primitives K M h e n ≤ LinearMap.ker (toEnd K _ M y) by simpa using hle hw
  refine primitives_le_of_forall t s.lie_e s.lie_f s.iSup_eigenspace_toEnd_intCast_eq_top
    fun a u hu hyu ↦ ?_
  rw [LinearMap.mem_ker, toEnd_apply_apply, hyu]
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  suffices u = 0 by rw [this, smul_zero]
  -- For `a ≠ 0`, `T_n(u, u) = 0` gives `γ_n(p, u) u = γ_n(u, p) u` for all `p`.
  by_contra hu0
  refine hu0 (congrArg Subtype.val (hnd.2 ⟨u, hu⟩ fun p ↦ ?_))
  have h1 := s.apply_smul_eq_apply_smul hB t hu hu hyu hyu (by grind) p.property
  have h2 := ha.neg_eq p ⟨u, hu⟩
  simp only [primitiveForm_apply] at h2 ⊢
  have h3 := smul_left_injective K hu0 h1
  exact self_eq_neg.mp (h3.trans h2.symm)

/-- If `γ_n` is symmetric and an integral alcove shift does not kill `U_n`, then it has there the
eigenvalues `1` and `-1` once each and `0` otherwise, and `dim U_n ≥ 3`. -/
private theorem exists_pair_of_isSymm (s : IsIntegralAlcoveShift K M e f y)
    (hB : ∀ x y, B y x = ε * B x y) (t : IsSl2TripleOrZero h e f)
    (hnd : (B.primitiveForm h e f n).Nondegenerate) (hs : (B.primitiveForm h e f n).IsSymm)
    (hy : ∃ w ∈ primitives K M h e n, ⁅y, w⁆ ≠ 0) :
    (∃ u ∈ primitives K M h e n, ∃ v ∈ primitives K M h e n, u ≠ 0 ∧ v ≠ 0 ∧ ⁅y, u⁆ = u ∧
      ⁅y, v⁆ = -v ∧ ∀ p ∈ primitives K M h e n, ⁅y, p⁆ ∈ Submodule.span K {u, v}) ∧
      3 ≤ finrank K (primitives K M h e n) := by
  have hinv := B.lieInvariant_skewAdjointLieSubalgebra
  have hstab (N : Submodule K M) := primitives_le_of_forall (n := n) (N := N) t s.lie_e s.lie_f
    s.iSup_eigenspace_toEnd_intCast_eq_top
  obtain ⟨a, ha, u, hu, v, hv, hyu, hyv, huu, hvv, huv⟩ :=
    exists_pair hinv t s.lie_e s.lie_f s.iSup_eigenspace_toEnd_intCast_eq_top hnd hy
  have hvu : B v ((toEnd K _ M f ^ n) u) ≠ 0 := by rwa [apply_swap hs hu hv]
  have hu0 : u ≠ 0 := by rintro rfl; simp at huv
  have hv0 : v ≠ 0 := by rintro rfl; simp at huv
  -- `y` lies in the derived algebra of the centralizer, so `U_n` is not the plane of `u` and `v`.
  have hnle : ¬ primitives K M h e n ≤ Submodule.span K {u, v} := fun hle ↦ by
    have := lie_eq_zero_of_le_span_pair hinv t s hs hu huu huv hle
    rw [hyu, smul_eq_zero, Int.cast_eq_zero] at this
    exact this.elim ha.ne' hu0
  -- An eigenvector whose eigenvalue is far from `-a` or from `a` lies in this plane.
  have hpos {c : ℤ} {w : M} (hw : w ∈ primitives K M h e n) (hyw : ⁅y, w⁆ = (c : K) • w)
      (hc : 2 ≤ |c + a|) : w ∈ Submodule.span K {u, v} := by
    rw [← Submodule.smul_mem_iff _ hvu, s.apply_smul_eq_apply_smul hB t hw hu hyw hyu hc hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hneg {c : ℤ} {w : M} (hw : w ∈ primitives K M h e n) (hyw : ⁅y, w⁆ = (c : K) • w)
      (hc : 2 ≤ |c + -a|) : w ∈ Submodule.span K {u, v} := by
    rw [← Submodule.smul_mem_iff _ huv, s.apply_smul_eq_apply_smul hB t hw hv hyw hyv hc hu]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  obtain rfl : a = 1 := by
    by_contra ha1
    exact hnle (hstab _ fun c w hw hyw ↦ (le_total 0 c).elim
      (fun hc ↦ hpos hw hyw (by grind)) fun hc ↦ hneg hw hyw (by grind))
  refine ⟨⟨u, hu, v, hv, hu0, hv0, by simpa using hyu, by simpa using hyv, fun p hp ↦ ?_⟩, ?_⟩
  · refine hstab ((Submodule.span K {u, v}).comap (toEnd K _ M y)) (fun c w hw hyw ↦ ?_) hp
    rw [Submodule.mem_comap, toEnd_apply_apply, hyw]
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · exact Submodule.smul_mem _ _ (hneg hw hyw (by grind))
    · simp
    · exact Submodule.smul_mem _ _ (hpos hw hyw (by grind))
  · have := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge (Submodule.span_le.mpr (Set.pair_subset hu hv)) hnle)
    rwa [finrank_span_pair_of_null (b := B.compl₂ (toEnd K _ M f ^ n)) (by simpa using huu)
      (by simpa using huv)] at this

/-- **Integral alcove shifts are hyperbolic shifts.** For a nondegenerate symmetric or alternating
form `B`, an integral alcove shift of a triple in `skewAdjointLieSubalgebra B` is a hyperbolic shift
for a finite set `J` such that `γ_n` is symmetric and `dim U_n ≥ 3` for all `n ∈ J`. -/
theorem exists_isHyperbolicShift (s : IsIntegralAlcoveShift K M e f y)
    (t : IsSl2TripleOrZero h e f) (hB : B.IsSymm ∨ B.IsAlt) (hnd : B.Nondegenerate) :
    ∃ J : Finset ℕ, IsHyperbolicShift K M h e f y J ∧
      ∀ n ∈ J, (B.primitiveForm h e f n).IsSymm ∧ 3 ≤ finrank K
        ↥(LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
          (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) := by
  obtain ⟨ε, -, hBε⟩ := exists_forall_apply_swap_eq_mul hB
  have hinv := B.lieInvariant_skewAdjointLieSubalgebra
  have hγ := t.nondegenerate_primitiveForm hinv hnd
  -- `J` is the set of the `n` such that `y` does not kill `U_n`.
  have hfin : {n : ℕ | ∃ w ∈ primitives K M h e n, ⁅y, w⁆ ≠ 0}.Finite := by
    refine ((toEnd K _ M h).finite_hasEigenvalue.preimage
      (Nat.cast_injective.injOn)).subset ?_
    rintro n ⟨w, hw, hyw⟩
    exact End.hasEigenvalue_of_hasEigenvector ⟨hw.2, by rintro rfl; simp at hyw⟩
  have hJ {n : ℕ} (hn : ∃ w ∈ primitives K M h e n, ⁅y, w⁆ ≠ 0) :
      (B.primitiveForm h e f n).IsSymm :=
    (isSymm_or_isAlt_primitiveForm hinv hB n).resolve_right fun ha ↦ by
      obtain ⟨w, hw, hyw⟩ := hn
      exact hyw (s.lie_eq_zero_of_isAlt hBε t (hγ n) ha hw)
  refine ⟨hfin.toFinset, .of_forall_lie_mem_span t s.lie_e s.lie_f (fun n hn ↦ ?_) fun n hn ↦ ?_,
    fun n hn ↦ ?_⟩ <;> rw [Set.Finite.mem_toFinset] at hn
  · exact (s.exists_pair_of_isSymm hBε t (hγ n) (hJ hn) hn).1
  · simpa [-Submodule.mem_inf] using hn
  · exact ⟨hJ hn, (s.exists_pair_of_isSymm hBε t (hγ n) (hJ hn) hn).2⟩

end IsIntegralAlcoveShift

/-- For `w ∈ U_n` anisotropic and orthogonal to `u` and `v`, the operator `T_n(u, v)` is a multiple
of the bracket `⁅T_n(u, w), T_n(w, v)⁆`, so it lies in the derived algebra of the centralizer. -/
private theorem skewAdjointOfPrimitivePair_mem_map_derivedSeries (hB : ∀ x y, B y x = ε * B x y)
    (t : IsSl2TripleOrZero h e f) (hu : u ∈ primitives K M h e n) (hv : v ∈ primitives K M h e n)
    (hw : w ∈ primitives K M h e n) (huw : B u ((toEnd K _ M f ^ n) w) = 0)
    (hvw : B v ((toEnd K _ M f ^ n) w) = 0) (hww : B w ((toEnd K _ M f ^ n) w) ≠ 0) :
    skewAdjointOfPrimitivePair hB f n u v ∈ (LieAlgebra.derivedSeries K
      ↥(lieAnnihilator K (skewAdjointLieSubalgebra B) e ⊓
        lieAnnihilator K (skewAdjointLieSubalgebra B) f) 1).toSubmodule.map
      (lieAnnihilator K (skewAdjointLieSubalgebra B) e ⊓
        lieAnnihilator K (skewAdjointLieSubalgebra B) f).incl.toLinearMap := by
  have hT0 : skewAdjointOfPrimitivePair hB f n w w = 0 := by
    -- As `γ_n(w, w) ≠ 0`, the sign `(-1)ⁿ ε` of `γ_n` is `1`, so `T_n` is antisymmetric.
    have hε : ε = (-1) ^ n := mul_right_cancel₀ hww ((hB _ _).symm.trans
      (apply_toEnd_pow_apply_of_lieInvariant B.lieInvariant_skewAdjointLieSubalgebra f n w w))
    subst hε
    have h := skewAdjointOfPrimitivePair_swap hB f n w w
    rw [neg_one_pow_mul_neg_one_pow, one_smul] at h
    exact (smul_eq_zero.mp (by linear_combination (norm := module) h :
      (2 : K) • skewAdjointOfPrimitivePair hB f n w w = 0)).resolve_left two_ne_zero
  have hbr : ⁅skewAdjointOfPrimitivePair hB f n u w, skewAdjointOfPrimitivePair hB f n w v⁆ =
      B w ((toEnd K _ M f ^ n) w) • skewAdjointOfPrimitivePair hB f n u v := by
    rw [lie_skewAdjointOfPrimitivePair hB n (t.lie_f_skewAdjointOfPrimitivePair hB hu hw),
      t.skewAdjointOfPrimitivePair_lie hB hu.2 hw.2 hw,
      t.skewAdjointOfPrimitivePair_lie hB hu.2 hw.2 hv, huw, hvw]
    simp only [zero_smul, sub_zero, zero_sub, map_smul, LinearMap.smul_apply, map_neg, hT0,
      smul_zero, neg_zero, add_zero]
  rw [← Submodule.smul_mem_iff _ hww]
  exact ⟨_, LieAlgebra.lie_mem_derivedSeries_one
    (L := ↥(lieAnnihilator K (skewAdjointLieSubalgebra B) e ⊓
      lieAnnihilator K (skewAdjointLieSubalgebra B) f))
    ⟨_, mem_lieAnnihilator_inf.mpr ⟨t.lie_e_skewAdjointOfPrimitivePair hB hu hw,
      t.lie_f_skewAdjointOfPrimitivePair hB hu hw⟩⟩
    ⟨_, mem_lieAnnihilator_inf.mpr ⟨t.lie_e_skewAdjointOfPrimitivePair hB hw hv,
      t.lie_f_skewAdjointOfPrimitivePair hB hw hv⟩⟩, hbr⟩

namespace IsHyperbolicShift

/-- The component of a hyperbolic shift at `n ∈ J` lies in the derived algebra of the centralizer:
it is `T_n(u, v)` for eigenvectors `u` and `v` for `1` and `-1` with `γ_n(u, v) = 1`. -/
private theorem exists_mem_map_derivedSeries (s : IsHyperbolicShift K M h e f y J)
    (hB : ∀ x y, B y x = ε * B x y) (t : IsSl2TripleOrZero h e f)
    (hnd : (B.primitiveForm h e f n).Nondegenerate) (hs : (B.primitiveForm h e f n).IsSymm)
    (hn : n ∈ J) (h3 : 3 ≤ finrank K (primitives K M h e n)) :
    ∃ z ∈ (LieAlgebra.derivedSeries K
      ↥(lieAnnihilator K (skewAdjointLieSubalgebra B) e ⊓
        lieAnnihilator K (skewAdjointLieSubalgebra B) f) 1).toSubmodule.map
      (lieAnnihilator K (skewAdjointLieSubalgebra B) e ⊓
        lieAnnihilator K (skewAdjointLieSubalgebra B) f).incl.toLinearMap, ⁅f, z⁆ = 0 ∧
      (∀ p ∈ primitives K M h e n, ⁅z, p⁆ = ⁅y, p⁆) ∧
      ∀ m : ℕ, m ≠ n → ∀ p ∈ primitives K M h e m, ⁅z, p⁆ = 0 := by
  have hinv := B.lieInvariant_skewAdjointLieSubalgebra
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, hyu, hyv, huu, hvv, huv, h1, h2⟩ :=
    s.exists_primitiveForm_eq_one hinv t hnd hn
  rw [primitiveForm_apply] at huu hvv huv
  obtain ⟨w, hw, hyw, hww⟩ := s.exists_lie_eq_zero_apply_ne_zero hinv t hnd hs hn h3
  have hyu1 : ⁅y, u⁆ = (1 : K) • u := by rw [hyu, one_smul]
  have hyv1 : ⁅y, v⁆ = (-1 : K) • v := by rw [hyv, neg_one_smul]
  have hyw0 : ⁅y, w⁆ = (0 : K) • w := by rw [hyw, zero_smul]
  have horth {a b : K} {u v : M} (hu : ⁅y, u⁆ = a • u) (hv : ⁅y, v⁆ = b • v) (hab : a + b ≠ 0) :=
    apply_toEnd_pow_apply_eq_zero_of_lie_eq_smul hinv s.lie_f (.of_ne_zero hab) hu hv n
  refine ⟨skewAdjointOfPrimitivePair hB f n u v,
    skewAdjointOfPrimitivePair_mem_map_derivedSeries hB t hu hv hw (horth hyu1 hyw0 (by simp))
      (horth hyv1 hyw0 (by simp)) hww,
    t.lie_f_skewAdjointOfPrimitivePair hB hu hv, fun p hp ↦ ?_,
    fun m hm p hp ↦ t.skewAdjointOfPrimitivePair_lie_eq_zero hB hu.2 hv.2 hp hm⟩
  -- Compare the two sides on the eigenvectors of `y` in `U_n`.
  rw [← sub_eq_zero, ← sub_lie, ← toEnd_apply_apply K, ← LinearMap.mem_ker]
  refine primitives_le_of_forall t s.lie_e s.lie_f (s.iSup_eigenspace_toEnd_intCast_eq_top t)
    (fun c p hp hyp ↦ ?_) hp
  rw [LinearMap.mem_ker, toEnd_apply_apply, sub_lie, sub_eq_zero,
    t.skewAdjointOfPrimitivePair_lie hB hu.2 hv.2 hp]
  by_cases hp0 : p = 0
  · simp [hp0]
  rcases s.eq_zero_or_eq_one_or_eq_neg_one t hp0 hyp with hc | hc | hc <;> rw [hc] at hyp
  · rw [horth hyp hyv1 (by simp), horth hyu1 hyp (by simp), hyp]
    simp
  · obtain ⟨c, rfl⟩ := h1 p hp (by simpa using hyp)
    simp [huu, huv, hyu]
  · obtain ⟨c, rfl⟩ := h2 p hp (by simpa using hyp)
    simp [hvv, huv, hyv]

/-- **Hyperbolic shifts are integral alcove shifts.** Let `y` be a hyperbolic shift for `J` of a
triple in `skewAdjointLieSubalgebra B`, for a nondegenerate symmetric or alternating form `B`. If
`γ_n` is symmetric and `dim U_n ≥ 3` for all `n ∈ J`, then `y` is an integral alcove shift. -/
theorem isIntegralAlcoveShift (s : IsHyperbolicShift K M h e f y J)
    (t : IsSl2TripleOrZero h e f) (hB : B.IsSymm ∨ B.IsAlt) (hnd : B.Nondegenerate)
    (hJ : ∀ n ∈ J, (B.primitiveForm h e f n).IsSymm ∧ 3 ≤ finrank K
      ↥(LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
        (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K))) :
    IsIntegralAlcoveShift K M e f y where
  iSup_eigenspace_toEnd_intCast_eq_top := s.iSup_eigenspace_toEnd_intCast_eq_top t
  eq_zero_of_lie_eq_zsmul x hex hfx i hi hx := by
    have hinv := B.lieInvariant_skewAdjointLieSubalgebra
    exact (isFaithful_iff' K _ M).mp inferInstance x (s.lie_eq_zero_of_lie_eq_zsmul hinv t
      (t.nondegenerate_primitiveForm hinv hnd) (fun n hn ↦ (hJ n hn).1) hex hfx hi hx)
  mem_map_derivedSeries := by
    obtain ⟨ε, -, hBε⟩ := exists_forall_apply_swap_eq_mul hB
    have hγ := t.nondegenerate_primitiveForm B.lieInvariant_skewAdjointLieSubalgebra hnd
    choose! z hz hfz hzn hzm using fun n hn ↦
      s.exists_mem_map_derivedSeries hBε t (hγ n) (hJ n hn).1 hn (hJ n hn).2
    -- `y` and `∑ z_n` commute with `f` and agree on the primitive vectors.
    suffices y - ∑ n ∈ J, z n = 0 from sub_eq_zero.mp this ▸ Submodule.sum_mem _ hz
    have hf : ⁅f, y - ∑ n ∈ J, z n⁆ = 0 := by
      rw [lie_sub, s.lie_f, lie_sum, Finset.sum_eq_zero hfz, sub_zero]
    refine (isFaithful_iff' K _ M).mp inferInstance _
      (t.lie_eq_zero_of_forall_ker_toEnd_e_inf_eigenspace (K := K) hf fun m p hp ↦ ?_)
    rw [sub_lie, sum_lie, sub_eq_zero]
    by_cases hm : m ∈ J
    · rw [Finset.sum_eq_single_of_mem m hm fun k hk hkm ↦ hzm k hk m hkm.symm p hp, hzn m hm p hp]
    · rw [s.lie_eq_zero_of_notMem t hm hp, Finset.sum_eq_zero fun k hk ↦
        hzm k hk m (ne_of_mem_of_not_mem hk hm).symm p hp]

end IsHyperbolicShift

/-- **Classification of integral alcove shifts.** Let `(h, e, f)` be a zero-inclusive triple in
`skewAdjointLieSubalgebra B`, for a nondegenerate symmetric or alternating form `B`. An element `y`
is an integral alcove shift of the triple exactly when it is a hyperbolic shift for a finite set `J`
such that `γ_n` is symmetric and `dim U_n ≥ 3` for all `n ∈ J`. -/
theorem isIntegralAlcoveShift_iff_exists_isHyperbolicShift (t : IsSl2TripleOrZero h e f)
    (hB : B.IsSymm ∨ B.IsAlt) (hnd : B.Nondegenerate) :
    IsIntegralAlcoveShift K M e f y ↔ ∃ J : Finset ℕ, IsHyperbolicShift K M h e f y J ∧
      ∀ n ∈ J, (B.primitiveForm h e f n).IsSymm ∧ 3 ≤ finrank K
        ↥(LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
          (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) :=
  ⟨fun s ↦ s.exists_isHyperbolicShift t hB hnd,
    fun ⟨_, s, hJ⟩ ↦ s.isIntegralAlcoveShift t hB hnd hJ⟩

/-- The form `γ_n` of a nondegenerate form is nonzero if `dim U_n ≥ 3`. -/
private theorem primitiveForm_ne_zero (t : IsSl2TripleOrZero h e f) (hnd : B.Nondegenerate)
    (h3 : 3 ≤ finrank K (primitives K M h e n)) : B.primitiveForm h e f n ≠ 0 := by
  have := Module.nontrivial_of_finrank_pos (R := K) (three_pos.trans_le h3)
  exact (t.nondegenerate_primitiveForm B.lieInvariant_skewAdjointLieSubalgebra hnd n).ne_zero

/-- **The symplectic case.** For a nondegenerate alternating form, the integral alcove shifts of a
triple are the hyperbolic shifts for the finite sets `J` of odd `n` with `dim U_n ≥ 3`, that is, for
the sets of even sizes `n + 1` of Jordan blocks of `e` of multiplicity at least three. -/
theorem isIntegralAlcoveShift_iff_of_isAlt (t : IsSl2TripleOrZero h e f) (hB : B.IsAlt)
    (hnd : B.Nondegenerate) :
    IsIntegralAlcoveShift K M e f y ↔ ∃ J : Finset ℕ, IsHyperbolicShift K M h e f y J ∧
      ∀ n ∈ J, Odd n ∧ 3 ≤ finrank K
        ↥(LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
          (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) := by
  rw [isIntegralAlcoveShift_iff_exists_isHyperbolicShift t (.inr hB) hnd]
  exact exists_congr fun J ↦ and_congr_right fun _ ↦ forall₂_congr fun n _ ↦
    and_congr_left fun h3 ↦ isSymm_primitiveForm_iff_odd B.lieInvariant_skewAdjointLieSubalgebra hB
      (primitiveForm_ne_zero t hnd h3)

/-- **The orthogonal case.** For a nondegenerate symmetric form, the integral alcove shifts of a
triple are the hyperbolic shifts for the finite sets `J` of even `n` with `dim U_n ≥ 3`, that is,
for the sets of odd sizes `n + 1` of Jordan blocks of `e` of multiplicity at least three. -/
theorem isIntegralAlcoveShift_iff_of_isSymm (t : IsSl2TripleOrZero h e f) (hB : B.IsSymm)
    (hnd : B.Nondegenerate) :
    IsIntegralAlcoveShift K M e f y ↔ ∃ J : Finset ℕ, IsHyperbolicShift K M h e f y J ∧
      ∀ n ∈ J, Even n ∧ 3 ≤ finrank K
        ↥(LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
          (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) := by
  rw [isIntegralAlcoveShift_iff_exists_isHyperbolicShift t (.inl hB) hnd]
  exact exists_congr fun J ↦ and_congr_right fun _ ↦ forall₂_congr fun n _ ↦
    and_congr_left fun h3 ↦ isSymm_primitiveForm_iff_even
      B.lieInvariant_skewAdjointLieSubalgebra hB (primitiveForm_ne_zero t hnd h3)

/-- **Integral alcove shifts over a separably closed field.** Let `(h, e, f)` be a zero-inclusive
triple in the orthogonal or symplectic Lie algebra of a nondegenerate form `B` over a separably
closed field of characteristic zero. Every finite set `J` such that `γ_n` is symmetric and
`dim U_n ≥ 3` for all `n ∈ J` is the set of an integral alcove shift. -/
theorem IsSl2TripleOrZero.exists_isIntegralAlcoveShift [IsSepClosed K]
    (t : IsSl2TripleOrZero h e f) (hB : B.IsSymm ∨ B.IsAlt) (hnd : B.Nondegenerate)
    (hJ : ∀ n ∈ J, (B.primitiveForm h e f n).IsSymm ∧ 3 ≤ finrank K
      ↥(LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
        (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K))) :
    ∃ y : skewAdjointLieSubalgebra B,
      IsIntegralAlcoveShift K M e f y ∧ IsHyperbolicShift K M h e f y J := by
  obtain ⟨y, s⟩ := t.exists_isHyperbolicShift_of_two_le_finrank hB hnd (J := J)
    fun n hn ↦ (Nat.le_succ 2).trans (hJ n hn).2
  exact ⟨y, s.isIntegralAlcoveShift t hB hnd hJ, s⟩

/-! ### Comparison of weight multiplicities -/

namespace IsIntegralAlcoveShift

/-- **The greatest discrepancy for an integral alcove shift.** Let `y ≠ 0` be an integral alcove
shift of a triple in the orthogonal or symplectic Lie algebra of a nondegenerate form. Then there is
a size `n₀ + 1` of Jordan blocks of `e`, of multiplicity at least three, that is the greatest
integer at which the weight multiplicities of `h + y` and `h` on the standard module differ, and
there the multiplicity for `h + y` is the greater one, by one. -/
theorem exists_isGreatest_finrank_eigenspace_add_ne (s : IsIntegralAlcoveShift K M e f y)
    (t : IsSl2TripleOrZero h e f) (hB : B.IsSymm ∨ B.IsAlt) (hnd : B.Nondegenerate) (hy : y ≠ 0) :
    ∃ n₀ : ℕ, 3 ≤ finrank K ↥(LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
        (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n₀ : K)) ∧
      IsGreatest {i : ℤ |
        finrank K ((toEnd K (skewAdjointLieSubalgebra B) M (h + y)).eigenspace (i : K)) ≠
          finrank K ((toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (i : K))} (n₀ + 1) ∧
      finrank K ((toEnd K (skewAdjointLieSubalgebra B) M (h + y)).eigenspace
          ((n₀ + 1 : ℤ) : K)) =
        finrank K ((toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace ((n₀ + 1 : ℤ) : K)) +
          1 := by
  obtain ⟨J, s', hJ⟩ := s.exists_isHyperbolicShift t hB hnd
  have hne : J.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h0 ↦
    hy ((isFaithful_iff' K _ M).mp inferInstance y (IsHyperbolicShift.lie_eq_zero (h0 ▸ s') t))
  have hn₀ := J.isGreatest_max' hne
  exact ⟨_, (hJ _ hn₀.1).2, s'.isGreatest_finrank_eigenspace_add_ne t hn₀,
    s'.finrank_eigenspace_add_eq_add_one t hn₀⟩

/-- **Property A excludes integral alcove shifts.** Let `a` be a finitely supported array of
multiplicities with rows symmetric about the diagonal. If its row margin is given by the weight
multiplicities of `h + y` for an integral alcove shift `y`, and its column margin by those of `h`,
then `y = 0`. -/
theorem eq_zero_of_mapDomain_eq (s : IsIntegralAlcoveShift K M e f y)
    (t : IsSl2TripleOrZero h e f) (hB : B.IsSymm ∨ B.IsAlt) (hnd : B.Nondegenerate)
    {a : ℤ × ℤ →₀ ℕ} (ha : ∀ i j, a (i, i + j) = a (i, i - j))
    (hfst : ∀ i : ℤ, a.mapDomain Prod.fst i =
      finrank K ((toEnd K (skewAdjointLieSubalgebra B) M (h + y)).eigenspace (i : K)))
    (hsnd : ∀ i : ℤ, a.mapDomain Prod.snd i =
      finrank K ((toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (i : K))) : y = 0 := by
  obtain ⟨J, s', -⟩ := s.exists_isHyperbolicShift t hB hnd
  obtain rfl := s'.eq_empty_of_mapDomain_eq t ha hfst hsnd
  exact (isFaithful_iff' K _ M).mp inferInstance y (s'.lie_eq_zero t)

end IsIntegralAlcoveShift

end SkewAdjoint

end TauCeti
