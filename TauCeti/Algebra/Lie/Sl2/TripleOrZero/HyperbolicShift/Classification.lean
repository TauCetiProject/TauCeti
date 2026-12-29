/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.HyperbolicShift.Existence
import TauCeti.Algebra.Lie.SkewAdjoint
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.EigenspaceMap
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.PrimitivePair
import TauCeti.Algebra.Lie.ToEndPow
import TauCeti.LinearAlgebra.BilinearForm.Null.Pair
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair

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
that `γ_n` is symmetric and `dim U_n ≥ 3` for all `n ∈ J`. For alternating `B` the form `γ_n ≠ 0` is
symmetric exactly for odd `n`, and for symmetric `B` exactly for even `n`. So the sizes `j = n + 1`
of the Jordan blocks which occur are the even `j` of multiplicity at least three for the symplectic
Lie algebra, and the odd `j` of multiplicity at least three for the orthogonal one.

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

Conversely let `y` be a hyperbolic shift, and let `u` and `v` be eigenvectors for `1` and `-1` in
`U_n`. If `dim U_n ≥ 3`, there is `w ∈ U_n` with `y w = 0` and `γ_n(w, w) ≠ 0`. Then
`⁅T_n(u, w), T_n(w, v)⁆ = γ_n(w, w) T_n(u, v)` lies in the derived algebra, and `y` is a linear
combination of these `T_n(u, v)`.

## Main definitions

* `TauCeti.IsIntegralAlcoveShift`: the conditions on `y` above.

## Main results

* `TauCeti.isIntegralAlcoveShift_iff_exists_isHyperbolicShift`: the classification.
* `TauCeti.isIntegralAlcoveShift_iff_of_isAlt` and `TauCeti.isIntegralAlcoveShift_iff_of_isSymm`:
  the symplectic and orthogonal cases in terms of the parity of `n`.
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

In terms of `ν = y / 2`, the last condition says that the roots of the centralizer take values of
absolute value less than `1` at `ν`. -/
structure IsIntegralAlcoveShift (K M : Type*) {L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] (e f y : L) : Prop where
  /-- `y` is a linear combination of brackets of elements commuting with `e` and `f`. -/
  mem_span_lie : y ∈ Submodule.span K
    {z : L | ∃ a b : L, ⁅e, a⁆ = 0 ∧ ⁅f, a⁆ = 0 ∧ ⁅e, b⁆ = 0 ∧ ⁅f, b⁆ = 0 ∧ ⁅a, b⁆ = z}
  /-- The eigenspaces of `y` at the integers span the module. -/
  iSup_eigenspace_toEnd_intCast_eq_top : ⨆ i : ℤ, (toEnd K L M y).eigenspace (i : K) = ⊤
  /-- On the elements commuting with `e` and `f`, `ad y` has no integral eigenvalue of absolute
  value at least two. -/
  eq_zero_of_lie_eq_zsmul (x : L) (hex : ⁅e, x⁆ = 0) (hfx : ⁅f, x⁆ = 0) (i : ℤ) (hi : 2 ≤ |i|)
    (hx : ⁅y, x⁆ = i • x) : x = 0

namespace IsIntegralAlcoveShift

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
  [LieRingModule L M] [LieModule K L M] {e f y : L}

/-- An integral alcove shift commutes with the raising element. -/
theorem lie_e (s : IsIntegralAlcoveShift K M e f y) : ⁅e, y⁆ = 0 := by
  refine Submodule.span_le (p := LinearMap.ker (toEnd K L L e)) |>.mpr ?_ s.mem_span_lie
  rintro _ ⟨a, b, ha, -, hb, -, rfl⟩
  simp [leibniz_lie _ a b, ha, hb]

/-- An integral alcove shift commutes with the lowering element. -/
theorem lie_f (s : IsIntegralAlcoveShift K M e f y) : ⁅f, y⁆ = 0 := by
  refine Submodule.span_le (p := LinearMap.ker (toEnd K L L f)) |>.mpr ?_ s.mem_span_lie
  rintro _ ⟨a, b, -, ha, -, hb, rfl⟩
  simp [leibniz_lie _ a b, ha, hb]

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

/-- If `Y` is diagonalizable with integral eigenvalues and preserves `p`, then `p` is contained in a
subspace as soon as its eigenvectors are. -/
private theorem le_of_forall_apply_eq_smul {Y : End K M}
    (hY : ⨆ i : ℤ, Y.eigenspace (i : K) = ⊤) {p N : Submodule K M} (hp : ∀ x ∈ p, Y x ∈ p)
    (hN : ∀ i : ℤ, ∀ x ∈ p, Y x = (i : K) • x → x ∈ N) : p ≤ N := by
  rw [← inf_top_eq p, ← hY]
  refine (p.inf_iSup_eigenspace_algebraMap (k := K) hp fun i : ℤ ↦ (i : K)).trans_le ?_
  exact iSup_le fun i x hx ↦ hN i x hx.1 (End.mem_eigenspace_iff.mp hx.2)

/-- The symmetry of `γ_n`, in terms of `B`. -/
private theorem apply_swap (hs : (B.primitiveForm h e f n).IsSymm) (hu : u ∈ primitives K M h e n)
    (hv : v ∈ primitives K M h e n) :
    B v ((toEnd K L M f ^ n) u) = B u ((toEnd K L M f ^ n) v) := by
  simpa only [primitiveForm_apply, RingHom.id_apply] using hs.eq ⟨v, hv⟩ ⟨u, hu⟩

/-- Eigenvectors of `y` are orthogonal for `γ_n` unless their eigenvalues add up to zero. -/
private theorem apply_eq_zero_of_add_ne_zero (hB : B.lieInvariant L) (hfy : ⁅f, y⁆ = 0) {a b : K}
    (hyu : ⁅y, u⁆ = a • u) (hyv : ⁅y, v⁆ = b • v) (hab : a + b ≠ 0) (n : ℕ) :
    B u ((toEnd K L M f ^ n) v) = 0 := by
  refine (hB.isSkewAdjoint_toEnd y).apply_eq_zero_of_mem_genEigenspace (.of_ne_zero hab)
    (End.mem_eigenspace_iff.mpr hyu) (End.mem_eigenspace_iff.mpr ?_)
  rw [toEnd_apply_apply, lie_pow_toEnd_of_lie_eq_zero (by rw [← lie_skew, hfy, neg_zero]), hyv,
    map_smul]

variable [CharZero K]

/-- For symmetric `γ_n` and `x` in the centralizer, `x u` is orthogonal to `u`. -/
private theorem apply_lie_self (hB : B.lieInvariant L) (hs : (B.primitiveForm h e f n).IsSymm)
    {x : L} (hfx : ⁅f, x⁆ = 0) (hu : u ∈ primitives K M h e n)
    (hxu : ⁅x, u⁆ ∈ primitives K M h e n) : B u ((toEnd K L M f ^ n) ⁅x, u⁆) = 0 := by
  have h := apply_lie_toEnd_pow_apply_of_lie_eq_zero hB hfx n u u
  rwa [apply_swap hs hu hxu, self_eq_neg] at h

/-- If `y` acts on `U_n` by a nonzero operator, then `U_n` has eigenvectors of `y` for `a > 0` and
`-a` that are not orthogonal. -/
private theorem exists_pair (hB : B.lieInvariant L) (t : IsSl2TripleOrZero h e f)
    (hey : ⁅e, y⁆ = 0) (hfy : ⁅f, y⁆ = 0)
    (hint : ⨆ i : ℤ, (toEnd K L M y).eigenspace (i : K) = ⊤)
    (hnd : (B.primitiveForm h e f n).Nondegenerate) (hs : (B.primitiveForm h e f n).IsSymm)
    (hy : ∃ w ∈ primitives K M h e n, ⁅y, w⁆ ≠ 0) :
    ∃ a : ℤ, 0 < a ∧ ∃ u ∈ primitives K M h e n, ∃ v ∈ primitives K M h e n, ⁅y, u⁆ = (a : K) • u ∧
      ⁅y, v⁆ = ((-a : ℤ) : K) • v ∧ B u ((toEnd K L M f ^ n) v) ≠ 0 := by
  have hstab (N : Submodule K M) := le_of_forall_apply_eq_smul (N := N)
    (p := primitives K M h e n) hint
    (fun _ ↦ t.lie_mem_ker_toEnd_e_inf_eigenspace hey hfy)
  obtain ⟨a, u, hu, hyu, hau⟩ :
      ∃ a : ℤ, ∃ u ∈ primitives K M h e n, ⁅y, u⁆ = (a : K) • u ∧ (a : K) • u ≠ 0 := by
    obtain ⟨w, hw, hw0⟩ := hy
    by_contra! hcon
    exact hw0 (hstab (LinearMap.ker (toEnd K L M y))
      (fun a u hu hyu ↦ hyu.trans (hcon a u hu hyu)) hw)
  obtain ⟨ha, hu0⟩ := smul_ne_zero_iff.mp hau
  obtain ⟨v, hv, hyv, huv⟩ : ∃ v ∈ primitives K M h e n, ⁅y, v⁆ = ((-a : ℤ) : K) • v ∧
      B u ((toEnd K L M f ^ n) v) ≠ 0 := by
    by_contra! hcon
    refine hu0 (congrArg Subtype.val (hnd.1 ⟨u, hu⟩ fun p ↦ ?_))
    rw [primitiveForm_apply]
    refine hstab (LinearMap.ker (B u ∘ₗ (toEnd K L M f ^ n))) (fun b v hv hyv ↦ ?_) p.property
    rcases eq_or_ne b (-a) with rfl | hab
    · exact hcon v hv hyv
    · exact apply_eq_zero_of_add_ne_zero hB hfy hyu hyv
        (by exact_mod_cast fun h ↦ hab (by omega)) n
  rcases lt_or_gt_of_ne (Int.cast_ne_zero.mp ha) with hneg | hpos
  · exact ⟨-a, by omega, v, hv, u, hu, hyv, by rwa [neg_neg], by rwa [apply_swap hs hu hv]⟩
  · exact ⟨a, hpos, u, hu, v, hv, hyu, hyv, huv⟩

omit [CharZero K] in
/-- Two isotropic vectors for `B(u, fⁿ v)` that are not orthogonal span a plane. -/
private theorem finrank_span_pair (huu : B u ((toEnd K L M f ^ n) u) = 0)
    (hvv : B v ((toEnd K L M f ^ n) v) = 0) (huv : B u ((toEnd K L M f ^ n) v) ≠ 0) :
    finrank K (Submodule.span K {u, v}) = 2 := by
  have hli : LinearIndependent K ![u, v] := by
    apply linearIndependent_pair_of_null (b := B.compl₂ (toEnd K L M f ^ n)) <;>
      rwa [LinearMap.compl₂_apply]
  rw [← Matrix.range_cons_cons_empty u v ![], finrank_span_eq_card hli, Fintype.card_fin]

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
  have hspan := Submodule.span_le
    (p := LinearMap.ker ((toEnd K L M : L →ₗ[K] End K M).flip u)) |>.mpr ?_ s.mem_span_lie
  · simpa using hspan
  · rintro _ ⟨a, b, hea, hfa, heb, hfb, rfl⟩
    obtain ⟨c, hc⟩ := key hea hfa
    obtain ⟨d, hd⟩ := key heb hfb
    simp [hc, hd, smul_smul, mul_comm]

/-! ### Hyperbolic shifts and the forms on the primitive vectors -/

variable [FiniteDimensional K M] {J : Finset ℕ}

/-- For `n ∈ J`, the eigenvectors `u` and `v` of a hyperbolic shift for `1` and `-1` in `U_n` are
not orthogonal, and unique up to scalars. -/
private theorem IsHyperbolicShift.exists_pair (s : IsHyperbolicShift K M h e f y J)
    (hB : B.lieInvariant L) (t : IsSl2TripleOrZero h e f)
    (hnd : (B.primitiveForm h e f n).Nondegenerate) (hs : (B.primitiveForm h e f n).IsSymm)
    (hn : n ∈ J) :
    ∃ u ∈ primitives K M h e n, ∃ v ∈ primitives K M h e n, ⁅y, u⁆ = u ∧ ⁅y, v⁆ = -v ∧
      B u ((toEnd K L M f ^ n) v) ≠ 0 ∧
      (∀ w ∈ primitives K M h e n, ⁅y, w⁆ = w → ∃ c : K, c • u = w) ∧
      ∀ w ∈ primitives K M h e n, ⁅y, w⁆ = -w → ∃ c : K, c • v = w := by
  have h1 := s.finrank_ker_toEnd_e_inf_eigenspace_inf_eigenspace_one n
  have h2 := s.finrank_ker_toEnd_e_inf_eigenspace_inf_eigenspace_neg_one n
  rw [ite_eq_left hn] at h1 h2
  have hy : ∃ w ∈ primitives K M h e n, ⁅y, w⁆ ≠ 0 := by
    obtain ⟨⟨w, hw⟩, hw0, -⟩ := finrank_eq_one_iff'.mp h1
    refine ⟨w, hw.1, ?_⟩
    rw [show ⁅y, w⁆ = w by simpa using hw.2]
    exact fun h ↦ hw0 (Subtype.ext h)
  obtain ⟨a, ha, u, hu, v, hv, hyu, hyv, huv⟩ :=
    TauCeti.exists_pair hB t s.lie_e s.lie_f (s.iSup_eigenspace_toEnd_intCast_eq_top t) hnd hs hy
  have hu0 : u ≠ 0 := by rintro rfl; simp at huv
  have hv0 : v ≠ 0 := by rintro rfl; simp at huv
  obtain rfl : a = 1 := by
    have : a = 0 ∨ a = 1 ∨ a = -1 := by
      exact_mod_cast s.eq_zero_or_eq_one_or_eq_neg_one t hu0 hyu
    omega
  simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul] at hyu hyv
  refine ⟨u, hu, v, hv, hyu, hyv, huv, fun w hw hyw ↦ ?_, fun w hw hyw ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨u, hu, by simpa using hyu⟩
      (fun h ↦ hu0 (congrArg Subtype.val h))).mp h1 ⟨w, hw, by simpa using hyw⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨v, hv, by simpa using hyv⟩
      (fun h ↦ hv0 (congrArg Subtype.val h))).mp h2 ⟨w, hw, by simpa using hyw⟩
    exact ⟨c, congrArg Subtype.val hc⟩

/-- Let `y` be a hyperbolic shift for `J` such that `γ_n` is symmetric for `n ∈ J`. Then an
eigenvector of `ad y` in the centralizer with an integral eigenvalue of absolute value at least two
acts by zero: it would exchange the eigenspaces of `y` for `1` and `-1`. -/
private theorem IsHyperbolicShift.lie_eq_zero_of_lie_eq_zsmul (s : IsHyperbolicShift K M h e f y J)
    (hB : B.lieInvariant L) (t : IsSl2TripleOrZero h e f)
    (hnd : ∀ n, (B.primitiveForm h e f n).Nondegenerate)
    (hs : ∀ n ∈ J, (B.primitiveForm h e f n).IsSymm) {x : L} (hex : ⁅e, x⁆ = 0) (hfx : ⁅f, x⁆ = 0)
    {i : ℤ} (hi : 2 ≤ |i|) (hx : ⁅y, x⁆ = i • x) (m : M) : ⁅x, m⁆ = 0 := by
  refine t.lie_eq_zero_of_forall_ker_toEnd_e_inf_eigenspace (K := K) hfx (fun n ↦ ?_) m
  refine le_of_forall_apply_eq_smul (N := LinearMap.ker (toEnd K L M x))
    (s.iSup_eigenspace_toEnd_intCast_eq_top t)
    (fun _ ↦ t.lie_mem_ker_toEnd_e_inf_eigenspace s.lie_e s.lie_f) fun c p hp hyp ↦ ?_
  rw [toEnd_apply_apply] at hyp
  rw [LinearMap.mem_ker, toEnd_apply_apply]
  by_contra hxp
  have hxpU := t.lie_mem_ker_toEnd_e_inf_eigenspace hex hfx hp
  have hp0 : p ≠ 0 := by rintro rfl; simp at hxp
  -- `x` moves the eigenvalue `c` of `p` to the eigenvalue `i + c`, so these are `1` and `-1`.
  have hyxp : ⁅y, ⁅x, p⁆⁆ = ((i + c : ℤ) : K) • ⁅x, p⁆ := by
    rw [leibniz_lie, hx, hyp, lie_smul, zsmul_lie, ← Int.cast_smul_eq_zsmul K, ← add_smul,
      Int.cast_add]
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
  obtain ⟨u, hu, v, hv, -, -, huv, h1, h2⟩ := s.exists_pair hB t (hnd n) (hs n hnJ) hnJ
  have hself := apply_lie_self hB (hs n hnJ) hfx hp hxpU
  have hvu : B v ((toEnd K L M f ^ n) u) ≠ 0 := by rwa [apply_swap (hs n hnJ) hu hv]
  obtain ⟨rfl, hic⟩ | ⟨rfl, hic⟩ : (c = 1 ∧ i + c = -1) ∨ (c = -1 ∧ i + c = 1) := by grind
  · obtain ⟨a, rfl⟩ := h1 p hp (by simpa using hyp)
    obtain ⟨b, hb⟩ := h2 _ hxpU (by rw [hyxp, hic]; simp)
    rw [← hb] at hself hxp
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, huv, or_false] at hself
    rcases hself with rfl | rfl <;> simp at hp0 hxp
  · obtain ⟨a, rfl⟩ := h2 p hp (by simpa using hyp)
    obtain ⟨b, hb⟩ := h1 _ hxpU (by rw [hyxp, hic]; simp)
    rw [← hb] at hself hxp
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, hvu, or_false] at hself
    rcases hself with rfl | rfl <;> simp at hp0 hxp

/-- If `y` is a hyperbolic shift for `J`, `n ∈ J` and `dim U_n ≥ 3`, then the kernel of `y` on `U_n`
contains an anisotropic vector for `γ_n`. -/
private theorem IsHyperbolicShift.exists_lie_eq_zero_apply_ne_zero
    (s : IsHyperbolicShift K M h e f y J) (hB : B.lieInvariant L) (t : IsSl2TripleOrZero h e f)
    (hnd : (B.primitiveForm h e f n).Nondegenerate) (hs : (B.primitiveForm h e f n).IsSymm)
    (hn : n ∈ J) (h3 : 3 ≤ finrank K (primitives K M h e n)) :
    ∃ w ∈ primitives K M h e n, ⁅y, w⁆ = 0 ∧ B w ((toEnd K L M f ^ n) w) ≠ 0 := by
  have hstab (N : Submodule K M) := le_of_forall_apply_eq_smul (N := N)
    (p := primitives K M h e n) (s.iSup_eigenspace_toEnd_intCast_eq_top t)
    (fun _ ↦ t.lie_mem_ker_toEnd_e_inf_eigenspace s.lie_e s.lie_f)
  obtain ⟨u, -, v, -, hyu, hyv, huv, h1, h2⟩ := s.exists_pair hB t hnd hs hn
  by_contra! hcon
  -- The kernel of `y` on `U_n` is not zero, because `U_n` is not the plane of `u` and `v`.
  obtain ⟨w, hw, hyw, hw0⟩ : ∃ w ∈ primitives K M h e n, ⁅y, w⁆ = 0 ∧ w ≠ 0 := by
    by_contra! hker
    have hle : primitives K M h e n ≤ Submodule.span K {u, v} := hstab _ fun c p hp hyp ↦ by
      rw [toEnd_apply_apply] at hyp
      by_cases hp0 : p = 0
      · exact hp0 ▸ Submodule.zero_mem _
      rcases s.eq_zero_or_eq_one_or_eq_neg_one t hp0 hyp with hc | hc | hc <;> rw [hc] at hyp
      · exact absurd (hker p hp (by simpa using hyp)) hp0
      · obtain ⟨a, rfl⟩ := h1 p hp (by simpa using hyp)
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · obtain ⟨a, rfl⟩ := h2 p hp (by simpa using hyp)
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    have huu : B u ((toEnd K L M f ^ n) u) = 0 :=
      apply_eq_zero_of_add_ne_zero (a := 1) (b := 1) hB s.lie_f (by simpa using hyu)
        (by simpa using hyu) (by rw [one_add_one_eq_two]; exact two_ne_zero) n
    have hvv : B v ((toEnd K L M f ^ n) v) = 0 :=
      apply_eq_zero_of_add_ne_zero (a := -1) (b := -1) hB s.lie_f (by simpa using hyv)
        (by simpa using hyv)
        (by rw [← neg_add, one_add_one_eq_two]; exact neg_ne_zero.mpr two_ne_zero) n
    have := Submodule.finrank_mono hle
    rw [finrank_span_pair huu hvv huv] at this
    omega
  -- By polarization the kernel is isotropic, and it is orthogonal to the other eigenvectors.
  refine hw0 (congrArg Subtype.val (hnd.1 ⟨w, hw⟩ fun p ↦ ?_))
  rw [primitiveForm_apply]
  refine hstab (LinearMap.ker (B w ∘ₗ (toEnd K L M f ^ n))) (fun c p hp hyp ↦ ?_) p.property
  rw [toEnd_apply_apply] at hyp
  rw [LinearMap.mem_ker, LinearMap.comp_apply]
  rcases eq_or_ne c 0 with rfl | hc
  · have hyp : ⁅y, p⁆ = 0 := by simpa using hyp
    have h := hcon (w + p) (add_mem hw hp) (by rw [lie_add, hyw, hyp, add_zero])
    simp only [map_add, LinearMap.add_apply, hcon w hw hyw, hcon p hp hyp, apply_swap hs hw hp,
      zero_add, add_zero] at h
    exact add_self_eq_zero.mp h
  · exact apply_eq_zero_of_add_ne_zero (a := 0) hB s.lie_f (by simpa using hyw) hyp
      (by simpa using hc) n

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
        rw [lie_skewAdjointOfPrimitivePair hB n s.lie_f, hyu, hyv, map_smul, map_smul,
          LinearMap.smul_apply, ← add_smul, ← Int.cast_add, Int.cast_smul_eq_zsmul]
  rw [← sub_eq_zero, ← t.skewAdjointOfPrimitivePair_lie hB hu.2 hv.2 hw, hT, zero_lie]

/-- If `γ_n` is alternating, then an integral alcove shift kills `U_n`. -/
private theorem lie_eq_zero_of_isAlt (s : IsIntegralAlcoveShift K M e f y)
    (hB : ∀ x y, B y x = ε * B x y) (t : IsSl2TripleOrZero h e f)
    (hnd : (B.primitiveForm h e f n).Nondegenerate) (ha : (B.primitiveForm h e f n).IsAlt)
    (hw : w ∈ primitives K M h e n) : ⁅y, w⁆ = 0 := by
  refine le_of_forall_apply_eq_smul (N := LinearMap.ker (toEnd K _ M y))
    s.iSup_eigenspace_toEnd_intCast_eq_top
    (fun _ ↦ t.lie_mem_ker_toEnd_e_inf_eigenspace s.lie_e s.lie_f) (fun a u hu hyu ↦ ?_) hw
  rw [toEnd_apply_apply] at hyu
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
  have hstab (N : Submodule K M) := le_of_forall_apply_eq_smul (N := N)
    (p := primitives K M h e n) s.iSup_eigenspace_toEnd_intCast_eq_top
    (fun _ ↦ t.lie_mem_ker_toEnd_e_inf_eigenspace s.lie_e s.lie_f)
  obtain ⟨a, ha, u, hu, v, hv, hyu, hyv, huv⟩ :=
    exists_pair hinv t s.lie_e s.lie_f s.iSup_eigenspace_toEnd_intCast_eq_top hnd hs hy
  have hvu : B v ((toEnd K _ M f ^ n) u) ≠ 0 := by rwa [apply_swap hs hu hv]
  have hu0 : u ≠ 0 := by rintro rfl; simp at huv
  have hv0 : v ≠ 0 := by rintro rfl; simp at huv
  have huu : B u ((toEnd K _ M f ^ n) u) = 0 := apply_eq_zero_of_add_ne_zero hinv s.lie_f hyu hyu
    (by exact_mod_cast (by omega : a + a ≠ 0)) n
  have hvv : B v ((toEnd K _ M f ^ n) v) = 0 := apply_eq_zero_of_add_ne_zero hinv s.lie_f hyv hyv
    (by exact_mod_cast (by omega : -a + -a ≠ 0)) n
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
    rw [Submodule.mem_comap, hyw]
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · exact Submodule.smul_mem _ _ (hneg hw hyw (by grind))
    · simp
    · exact Submodule.smul_mem _ _ (hpos hw hyw (by grind))
  · have := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge (Submodule.span_le.mpr (Set.pair_subset hu hv)) hnle)
    rwa [finrank_span_pair huu hvv huv] at this

/-- **Integral alcove shifts are hyperbolic shifts.** For a nondegenerate symmetric or alternating
form `B`, an integral alcove shift of a triple in `skewAdjointLieSubalgebra B` is a hyperbolic shift
for a finite set `J` such that `γ_n` is symmetric and `dim U_n ≥ 3` for all `n ∈ J`. -/
theorem exists_isHyperbolicShift (s : IsIntegralAlcoveShift K M e f y)
    (t : IsSl2TripleOrZero h e f) (hB : B.IsSymm ∨ B.IsAlt) (hnd : B.Nondegenerate) :
    ∃ J : Finset ℕ, IsHyperbolicShift K M h e f y J ∧
      ∀ n ∈ J, (B.primitiveForm h e f n).IsSymm ∧ 3 ≤ finrank K
        ↥(LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
          (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) := by
  obtain ⟨ε, hBε⟩ := exists_forall_apply_swap_eq_mul hB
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
private theorem skewAdjointOfPrimitivePair_mem_span_lie (hB : ∀ x y, B y x = ε * B x y)
    (t : IsSl2TripleOrZero h e f) (hs : (B.primitiveForm h e f n).IsSymm)
    (hu : u ∈ primitives K M h e n) (hv : v ∈ primitives K M h e n)
    (hw : w ∈ primitives K M h e n) (huw : B u ((toEnd K _ M f ^ n) w) = 0)
    (hvw : B v ((toEnd K _ M f ^ n) w) = 0) (hww : B w ((toEnd K _ M f ^ n) w) ≠ 0) :
    skewAdjointOfPrimitivePair hB f n u v ∈ Submodule.span K {z : skewAdjointLieSubalgebra B |
      ∃ a b : skewAdjointLieSubalgebra B,
        ⁅e, a⁆ = 0 ∧ ⁅f, a⁆ = 0 ∧ ⁅e, b⁆ = 0 ∧ ⁅f, b⁆ = 0 ∧ ⁅a, b⁆ = z} := by
  have hT0 : skewAdjointOfPrimitivePair hB f n w w = 0 := by
    refine Subtype.ext (LinearMap.ext (t.lie_eq_zero_of_forall_ker_toEnd_e_inf_eigenspace
      (K := K) (M := M) (t.lie_f_skewAdjointOfPrimitivePair hB hw hw) fun m p hp ↦ ?_))
    rcases eq_or_ne m n with rfl | hmn
    · rw [t.skewAdjointOfPrimitivePair_lie hB hw.2 hw.2 hp, apply_swap hs hw hp, sub_self]
    · exact t.skewAdjointOfPrimitivePair_lie_eq_zero hB hw.2 hw.2 hp hmn
  have hbr : ⁅skewAdjointOfPrimitivePair hB f n u w, skewAdjointOfPrimitivePair hB f n w v⁆ =
      B w ((toEnd K _ M f ^ n) w) • skewAdjointOfPrimitivePair hB f n u v := by
    rw [lie_skewAdjointOfPrimitivePair hB n (t.lie_f_skewAdjointOfPrimitivePair hB hu hw),
      t.skewAdjointOfPrimitivePair_lie hB hu.2 hw.2 hw,
      t.skewAdjointOfPrimitivePair_lie hB hu.2 hw.2 hv, huw, hvw]
    simp only [zero_smul, sub_zero, zero_sub, map_smul, LinearMap.smul_apply, map_neg, hT0,
      smul_zero, neg_zero, add_zero]
  rw [← Submodule.smul_mem_iff _ hww]
  exact Submodule.subset_span ⟨_, _, t.lie_e_skewAdjointOfPrimitivePair hB hu hw,
    t.lie_f_skewAdjointOfPrimitivePair hB hu hw, t.lie_e_skewAdjointOfPrimitivePair hB hw hv,
    t.lie_f_skewAdjointOfPrimitivePair hB hw hv, hbr⟩

namespace IsHyperbolicShift

/-- The component of a hyperbolic shift at `n ∈ J` lies in the derived algebra of the centralizer:
it is `γ_n(u, v)⁻¹ T_n(u, v)` for the eigenvectors `u` and `v` for `1` and `-1`. -/
private theorem exists_mem_span_lie (s : IsHyperbolicShift K M h e f y J)
    (hB : ∀ x y, B y x = ε * B x y) (t : IsSl2TripleOrZero h e f)
    (hnd : (B.primitiveForm h e f n).Nondegenerate) (hs : (B.primitiveForm h e f n).IsSymm)
    (hn : n ∈ J) (h3 : 3 ≤ finrank K (primitives K M h e n)) :
    ∃ z ∈ Submodule.span K {z : skewAdjointLieSubalgebra B |
      ∃ a b : skewAdjointLieSubalgebra B,
        ⁅e, a⁆ = 0 ∧ ⁅f, a⁆ = 0 ∧ ⁅e, b⁆ = 0 ∧ ⁅f, b⁆ = 0 ∧ ⁅a, b⁆ = z}, ⁅f, z⁆ = 0 ∧
      (∀ p ∈ primitives K M h e n, ⁅z, p⁆ = ⁅y, p⁆) ∧
      ∀ m : ℕ, m ≠ n → ∀ p ∈ primitives K M h e m, ⁅z, p⁆ = 0 := by
  have hinv := B.lieInvariant_skewAdjointLieSubalgebra
  obtain ⟨u, hu, v, hv, hyu, hyv, huv, h1, h2⟩ := s.exists_pair hinv t hnd hs hn
  obtain ⟨w, hw, hyw, hww⟩ := s.exists_lie_eq_zero_apply_ne_zero hinv t hnd hs hn h3
  have hyu1 : ⁅y, u⁆ = (1 : K) • u := by rw [hyu, one_smul]
  have hyv1 : ⁅y, v⁆ = (-1 : K) • v := by rw [hyv, neg_one_smul]
  have hyw0 : ⁅y, w⁆ = (0 : K) • w := by rw [hyw, zero_smul]
  have horth {a b : K} {u v : M} := apply_eq_zero_of_add_ne_zero hinv s.lie_f (a := a) (b := b)
    (u := u) (v := v)
  have huu := horth hyu1 hyu1 (by rw [one_add_one_eq_two]; exact two_ne_zero) n
  have hvv := horth hyv1 hyv1
    (by rw [← neg_add, one_add_one_eq_two]; exact neg_ne_zero.mpr two_ne_zero) n
  refine ⟨(B u ((toEnd K _ M f ^ n) v))⁻¹ • skewAdjointOfPrimitivePair hB f n u v,
    Submodule.smul_mem _ _ (skewAdjointOfPrimitivePair_mem_span_lie hB t hs hu hv hw
      (horth hyu1 hyw0 (by simp) n) (horth hyv1 hyw0 (by simp) n) hww),
    by rw [lie_smul, t.lie_f_skewAdjointOfPrimitivePair hB hu hv, smul_zero], fun p hp ↦ ?_,
    fun m hm p hp ↦ by
      rw [smul_lie, t.skewAdjointOfPrimitivePair_lie_eq_zero hB hu.2 hv.2 hp hm, smul_zero]⟩
  -- Compare the two sides on the eigenvectors of `y` in `U_n`.
  rw [← sub_eq_zero, ← sub_lie, ← toEnd_apply_apply K, ← LinearMap.mem_ker]
  refine le_of_forall_apply_eq_smul (s.iSup_eigenspace_toEnd_intCast_eq_top t)
    (fun _ ↦ t.lie_mem_ker_toEnd_e_inf_eigenspace s.lie_e s.lie_f) (fun c p hp hyp ↦ ?_) hp
  rw [toEnd_apply_apply] at hyp
  rw [LinearMap.mem_ker, toEnd_apply_apply, sub_lie, sub_eq_zero, smul_lie,
    t.skewAdjointOfPrimitivePair_lie hB hu.2 hv.2 hp]
  by_cases hp0 : p = 0
  · simp [hp0]
  rcases s.eq_zero_or_eq_one_or_eq_neg_one t hp0 hyp with hc | hc | hc <;> rw [hc] at hyp
  · rw [horth hyp hyv1 (by simp), horth hyu1 hyp (by simp), hyp]
    simp
  · obtain ⟨c, rfl⟩ := h1 p hp (by simpa using hyp)
    simp [huu, huv, hyu, smul_smul, mul_comm c]
  · obtain ⟨c, rfl⟩ := h2 p hp (by simpa using hyp)
    simp [hvv, huv, hyv, smul_smul, mul_comm c]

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
    exact Subtype.ext (LinearMap.ext (s.lie_eq_zero_of_lie_eq_zsmul hinv t
      (t.nondegenerate_primitiveForm hinv hnd) (fun n hn ↦ (hJ n hn).1) hex hfx hi hx))
  mem_span_lie := by
    obtain ⟨ε, hBε⟩ := exists_forall_apply_swap_eq_mul hB
    have hγ := t.nondegenerate_primitiveForm B.lieInvariant_skewAdjointLieSubalgebra hnd
    choose! z hz hfz hzn hzm using fun n hn ↦
      s.exists_mem_span_lie hBε t (hγ n) (hJ n hn).1 hn (hJ n hn).2
    -- `y` and `∑ z_n` commute with `f` and agree on the primitive vectors.
    suffices y - ∑ n ∈ J, z n = 0 from sub_eq_zero.mp this ▸ Submodule.sum_mem _ hz
    have hf : ⁅f, y - ∑ n ∈ J, z n⁆ = 0 := by
      rw [lie_sub, s.lie_f, lie_sum, Finset.sum_eq_zero hfz, sub_zero]
    refine Subtype.ext (LinearMap.ext (t.lie_eq_zero_of_forall_ker_toEnd_e_inf_eigenspace
      (K := K) (M := M) hf fun m p hp ↦ ?_))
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
    hy (Subtype.ext (LinearMap.ext (IsHyperbolicShift.lie_eq_zero (h0 ▸ s') t)))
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
  exact Subtype.ext (LinearMap.ext (s'.lie_eq_zero t))

end IsIntegralAlcoveShift

end SkewAdjoint

end TauCeti
