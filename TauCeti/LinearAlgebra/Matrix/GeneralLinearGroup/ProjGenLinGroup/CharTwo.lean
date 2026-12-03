/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InvariantLine
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.ProjectiveImage
import Mathlib.Algebra.CharP.Reduced
import Mathlib.LinearAlgebra.Matrix.CharP
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.KleinFour
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# `2`-subgroups of `PGL(2, K)` in characteristic two

Let `K` be a field of characteristic two. By Cayley–Hamilton a `2 × 2` matrix `A` satisfies
`A ^ 2 = (trace A) • A + (det A) • 1`. So if `trace A = 0` then `A ^ 2` is scalar, while if
`trace A ≠ 0` then `A` is scalar as soon as `A ^ 2` is, and `A ^ 2` has trace `(trace A) ^ 2 ≠ 0`;
by induction, `A` is scalar as soon as some power `A ^ 2 ^ n` is. Hence
**every element of `PGL(2, K)` whose order is a power of two has order at most two**: `PGL(2, K)`
has no element of order four, so no subgroup isomorphic to the symmetric group `S₄`, and every
`2`-subgroup is an elementary abelian `2`-group. In characteristic two the classes of two
invertible matrices commute only if the matrices do, since a scalar `u` with `u ^ 2 = 1` is `1`.

Over a perfect field the square roots needed to normalise determinants exist. A nontrivial
element of order two of `PGL(2, K)` then lifts to `μ • 1 + N` with `N ≠ 0` and `N ^ 2 = 0`, and
the kernel of `N` is the unique line it fixes. If the projective image of a representation
`ρ : G →* GL(2, K)` normalises a nontrivial `2`-subgroup `Q` of `PGL(2, K)`, the lifts of the
elements of `Q` commute with one such `N`, so they fix its kernel, and conjugating by `ρ g` shows
that every `ρ g` preserves that line. So **the projective image of a two-dimensional
representation without an invariant line has no nontrivial normal `2`-subgroup**. In particular
it is not isomorphic to the alternating group `A₄`, whose Klein four subgroup is normal, nor to a
dihedral group of order `2 n` with `n` even, whose rotation of order two is central.

These are the characteristic-two exclusions in the proof of Khare and Wintenberger's Lemma 6.1:
together with Dickson's classification of the finite subgroups of `PGL(2, k)`, for `k` an
algebraic closure of `𝔽₂`, they show that the projective image of an irreducible representation
over `k` with solvable image is dihedral of order `2 n` with `n` odd. Perfectness is needed for
the second part: over `K = 𝔽₂(s)` the representation of `ℤ` sending `1` to `!![0, s; 1, 0]`,
whose square is the scalar `s`, has projective image of order two but no invariant line, since
`s` has no square root in `K`.

## Main results

* `Matrix.mem_span_singleton_of_mulVec_eq_zero_fin_two`: a nonzero `2 × 2` matrix over a field
  kills at most a line, and `Matrix.mulVec_eq_zero_of_commute_of_sq_eq_zero_fin_two`: a
  square-zero matrix commuting with it kills that line.
* `Matrix.mem_range_scalar_of_pow_two_pow_mem_range_scalar_fin_two`: in characteristic two, a
  `2 × 2` matrix with nonzero trace and a scalar `2 ^ n`-th power is scalar.
* `Matrix.ProjGenLinGroup.sq_eq_one_of_pow_two_pow_eq_one`: elements of `PGL(2, K)` of
  `2`-power order have order at most two, so `2`-subgroups have exponent two
  (`Matrix.ProjGenLinGroup.sq_eq_one_of_isPGroup`) and are commutative
  (`Matrix.ProjGenLinGroup.commute_of_isPGroup`); `Matrix.ProjGenLinGroup.orderOf_ne_four` and
  `Matrix.ProjGenLinGroup.isEmpty_mulEquiv_perm_fin_four` exclude elements of order four and
  subgroups isomorphic to `S₄`.
* `Matrix.ProjGenLinGroup.commute_of_commute_mk`: lifts of commuting elements of `PGL(2, R)`
  commute, and `Matrix.ProjGenLinGroup.exists_sq_sub_scalar_eq_zero_of_mk_sq_eq_one`: over a
  perfect ring, a lift of an element of order at most two is a scalar plus a square-zero matrix.
* `MonoidHom.hasInvariantLine_of_le_normalizer`: over a perfect field of characteristic two, a
  representation whose projective image normalises a nontrivial `2`-subgroup of `PGL(2, K)` has
  an invariant line.
* `MonoidHom.eq_bot_of_isPGroup_of_not_hasInvariantLine`,
  `MonoidHom.isEmpty_mulEquiv_of_isPGroup`,
  `MonoidHom.isEmpty_mulEquiv_alternatingGroup_fin_four`,
  `MonoidHom.isEmpty_mulEquiv_dihedralGroup`: the projective image of a representation without an
  invariant line has no nontrivial normal `2`-subgroup, so it is neither `A₄` nor dihedral of
  order `2 n` with `n ≠ 0` even.

## References

* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (I)*, Invent. Math. 178
  (2009), Lemma 6.1 and its proof.
-/

public section

open Matrix

open scoped MatrixGroups

namespace Matrix

section Field

variable {K : Type*} [Field K]

/-- A nonzero `2 × 2` matrix over a field kills at most a line: if `N ≠ 0` kills a nonzero
vector `v`, every vector killed by `N` is a multiple of `v`. -/
theorem mem_span_singleton_of_mulVec_eq_zero_fin_two {N : Matrix (Fin 2) (Fin 2) K} (hN : N ≠ 0)
    {v u : Fin 2 → K} (hv : v ≠ 0) (hNv : N *ᵥ v = 0) (hNu : N *ᵥ u = 0) : u ∈ K ∙ v := by
  have hker : LinearMap.ker (toLin' N) ≠ ⊤ := fun h ↦
    hN (toLin'.injective (by rw [LinearMap.ker_eq_top.1 h, map_zero]))
  have hlt := Submodule.finrank_lt hker
  rw [Module.finrank_fin_fun] at hlt
  have hle : K ∙ v ≤ LinearMap.ker (toLin' N) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (by simpa using hNv)
  have heq := Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_singleton hv]; omega)
  rw [heq]
  simpa using hNu

/-- Over a field, a square-zero `2 × 2` matrix commuting with a nonzero `2 × 2` matrix `N` kills
every vector that `N` kills. -/
theorem mulVec_eq_zero_of_commute_of_sq_eq_zero_fin_two {N M : Matrix (Fin 2) (Fin 2) K}
    (hN : N ≠ 0) (hM : M ^ 2 = 0) (hNM : Commute N M) {v : Fin 2 → K} (hNv : N *ᵥ v = 0) :
    M *ᵥ v = 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact mulVec_zero M
  -- `M v` is killed by `N`, so it is a multiple `d • v`; then `d ^ 2 • v = M ^ 2 *ᵥ v = 0`.
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1
    (mem_span_singleton_of_mulVec_eq_zero_fin_two hN hv hNv
      (u := M *ᵥ v) (by rw [mulVec_mulVec, hNM.eq, ← mulVec_mulVec, hNv, mulVec_zero]))
  have h : (d * d) • v = 0 := by
    rw [← smul_smul, hd, ← mulVec_smul, hd, mulVec_mulVec, ← sq, hM, zero_mulVec]
  rw [← hd, (smul_eq_zero.1 h).resolve_right hv |> mul_self_eq_zero.1, zero_smul]

end Field

section CharTwo

variable {K : Type*} [Field K] [CharP K 2]

/-- In characteristic two, a `2 × 2` matrix with nonzero trace whose `2 ^ n`-th power is scalar
is itself scalar. -/
theorem mem_range_scalar_of_pow_two_pow_mem_range_scalar_fin_two
    {A : Matrix (Fin 2) (Fin 2) K} (htr : A.trace ≠ 0) {n : ℕ}
    (hA : A ^ 2 ^ n ∈ Set.range (scalar (Fin 2))) : A ∈ Set.range (scalar (Fin 2)) := by
  induction n generalizing A with
  | zero => simpa using hA
  | succ n ih =>
    have hsq := sq_eq_trace_smul_sub_det_smul_one_fin_two A
    -- `A ^ 2` has trace `trace A ^ 2 - 2 det A = trace A ^ 2 ≠ 0`, and a scalar `2 ^ n`-th power.
    have htr2 : (A ^ 2).trace ≠ 0 := by
      rw [hsq, trace_sub, trace_smul, trace_smul, trace_one, Fintype.card_fin]
      simpa [CharTwo.two_eq_zero] using htr
    obtain ⟨c, hc⟩ := ih htr2 (by rwa [← pow_mul, ← pow_succ'])
    -- So `trace A • A = A ^ 2 + det A • 1` is scalar, and `A` is scalar.
    have hc' : A ^ 2 = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [← hc, scalar_apply, smul_one_eq_diagonal]
    have hA' : A.trace • A = (c + A.det) • (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [add_smul, ← hc', hsq, sub_add_cancel]
    refine ⟨A.trace⁻¹ * (c + A.det), ?_⟩
    rw [scalar_apply, ← smul_one_eq_diagonal, mul_smul, ← hA', smul_smul, inv_mul_cancel₀ htr,
      one_smul]

end CharTwo

end Matrix

namespace Matrix.ProjGenLinGroup

variable {K : Type*} [Field K] [CharP K 2]

/-- **In characteristic two, an element of `PGL(2, K)` of `2`-power order has order at most
two.** -/
theorem sq_eq_one_of_pow_two_pow_eq_one {x : PGL(2, K)} {n : ℕ} (hx : x ^ 2 ^ n = 1) :
    x ^ 2 = 1 := by
  -- A traceless lift squares to a scalar; a lift with nonzero trace is itself scalar.
  induction x using ProjGenLinGroup.induction_on with | mk g =>
  by_cases htr : (g : Matrix (Fin 2) (Fin 2) K).trace = 0
  · exact mk_sq_eq_one_of_trace_eq_zero htr
  · rw [← map_pow, mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar,
      Units.val_pow_eq_pow_val] at hx
    rw [mk_eq_one.2 (GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2
      (mem_range_scalar_of_pow_two_pow_mem_range_scalar_fin_two htr hx)), one_pow]

/-- In characteristic two, every element of a `2`-subgroup of `PGL(2, K)` has order at most two,
so a `2`-subgroup of `PGL(2, K)` is an elementary abelian `2`-group. -/
theorem sq_eq_one_of_isPGroup {Q : Subgroup PGL(2, K)} (hQ : IsPGroup 2 Q) {x : PGL(2, K)}
    (hx : x ∈ Q) : x ^ 2 = 1 := by
  obtain ⟨n, hn⟩ := hQ ⟨x, hx⟩
  exact sq_eq_one_of_pow_two_pow_eq_one (n := n) (by simpa using congrArg Subtype.val hn)

/-- In characteristic two, any two elements of a `2`-subgroup of `PGL(2, K)` commute: they are
their own inverses. -/
theorem commute_of_isPGroup {Q : Subgroup PGL(2, K)} (hQ : IsPGroup 2 Q) {x y : PGL(2, K)}
    (hx : x ∈ Q) (hy : y ∈ Q) : Commute x y := by
  have hinv {z : PGL(2, K)} (hz : z ∈ Q) : z⁻¹ = z :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, sq_eq_one_of_isPGroup hQ hz])
  calc x * y = (x * y)⁻¹ := (hinv (Q.mul_mem hx hy)).symm
    _ = y * x := by rw [_root_.mul_inv_rev, hinv hx, hinv hy]

/-- In characteristic two, `PGL(2, K)` has no element of order four. -/
theorem orderOf_ne_four (x : PGL(2, K)) : orderOf x ≠ 4 := fun h ↦ by
  have h2 := orderOf_dvd_of_pow_eq_one (sq_eq_one_of_pow_two_pow_eq_one (n := 2)
    (by rw [show 2 ^ 2 = 4 by norm_num, ← h, pow_orderOf_eq_one]))
  rw [h] at h2
  norm_num at h2

/-- In characteristic two, no subgroup of `PGL(2, K)` is isomorphic to the symmetric group `S₄`,
which has an element of order four. -/
theorem isEmpty_mulEquiv_perm_fin_four (H : Subgroup PGL(2, K)) :
    IsEmpty (H ≃* Equiv.Perm (Fin 4)) := by
  refine ⟨fun e ↦ orderOf_ne_four ((e.symm (finRotate 4) : H) : PGL(2, K)) ?_⟩
  rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq, ← Equiv.Perm.lcm_cycleType]
  simp [cycleType_finRotate]

/-- Over a reduced ring of characteristic two, two invertible `2 × 2` matrices whose classes in
`PGL(2, R)` commute already commute. -/
theorem commute_of_commute_mk {R : Type*} [CommRing R] [IsReduced R] [CharP R 2]
    {a b : GL (Fin 2) R} (h : Commute (mk a) (mk b)) : Commute a b := by
  -- `b * a * u = a * b` for a scalar `u`; taking determinants, `u ^ 2 = 1`, so `u = 1`.
  obtain ⟨u, hu⟩ := mk_eq_mk_iff.1 (show mk (b * a) = mk (a * b) by
    rw [map_mul, map_mul]
    exact h.eq.symm)
  have hu2 : u ^ 2 = 1 := by
    have hdet := congrArg GeneralLinearGroup.det hu
    rw [map_mul, map_mul, map_mul, GeneralLinearGroup.det_scalar, Fintype.card_fin,
      mul_comm (GeneralLinearGroup.det b)] at hdet
    exact mul_eq_left.1 hdet
  have hu1 : u = 1 := Units.ext (frobenius_inj R 2 (by
    simpa [frobenius_def] using congrArg Units.val hu2))
  rw [hu1, map_one, mul_one] at hu
  exact hu.symm

/-- Over a perfect ring of characteristic two, a lift `a` of an element of `PGL(2, R)` of order
at most two is a scalar `μ • 1` plus a matrix of square zero. -/
theorem exists_sq_sub_scalar_eq_zero_of_mk_sq_eq_one {R : Type*} [CommRing R] [CharP R 2]
    [PerfectRing R 2] {a : GL (Fin 2) R} (h : mk a ^ 2 = 1) :
    ∃ μ : R, ((a : Matrix (Fin 2) (Fin 2) R) - scalar (Fin 2) μ) ^ 2 = 0 := by
  -- `a ^ 2` is a scalar `c`, and `c = μ ^ 2` has a square root `μ`.
  rw [← map_pow, mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨μ, rfl⟩ := surjective_frobenius R 2 c
  refine ⟨μ, ?_⟩
  rw [sub_pow_char_of_commute (p := 2) (scalar_commute μ (Commute.all μ) _).symm, ← map_pow,
    ← frobenius_def, hc, Units.val_pow_eq_pow_val, sub_self]

end Matrix.ProjGenLinGroup

namespace MonoidHom

variable {G : Type*} [Group G] {K : Type*} [Field K] [CharP K 2] [PerfectRing K 2]
  {ρ : G →* GL (Fin 2) K}

/-- **A representation whose projective image normalises a nontrivial `2`-subgroup of
`PGL(2, K)` has an invariant line**, over a perfect field `K` of characteristic two. The line is
the unique line fixed by the lifts of any nontrivial element of the subgroup. -/
theorem hasInvariantLine_of_le_normalizer {Q : Subgroup PGL(2, K)} (hQ : IsPGroup 2 Q)
    (hQ₁ : Q ≠ ⊥) (hρ : ρ.projectiveImage ≤ Subgroup.normalizer Q) : ρ.HasInvariantLine := by
  obtain ⟨⟨x, hxQ⟩, hx₁⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hQ₁
  induction x using ProjGenLinGroup.induction_on with | mk a =>
  replace hx₁ : ProjGenLinGroup.mk a ≠ 1 := fun h ↦ hx₁ (Subtype.ext h)
  -- The lift `a` is `μ • 1 + N` with `N ^ 2 = 0` and `N ≠ 0`; take `v ≠ 0` with `N v = 0`.
  obtain ⟨μ, hN2⟩ := ProjGenLinGroup.exists_sq_sub_scalar_eq_zero_of_mk_sq_eq_one
    (ProjGenLinGroup.sq_eq_one_of_isPGroup hQ hxQ)
  set N : Matrix (Fin 2) (Fin 2) K := (a : Matrix (Fin 2) (Fin 2) K) - scalar (Fin 2) μ with hN
  have hN0 : N ≠ 0 := fun h ↦ hx₁ (ProjGenLinGroup.mk_eq_one.2
    (GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2 ⟨μ, (sub_eq_zero.1 h).symm⟩))
  obtain ⟨v, hv, hNv⟩ := (exists_mulVec_eq_zero_iff (M := N)).2
    (pow_eq_zero_iff two_ne_zero |>.1 (by rw [← det_pow, hN2, det_zero]))
  refine hasInvariantLine_iff_exists_mulVec_mem_span.2 ⟨v, hv, fun g ↦ ?_⟩
  -- The conjugate `b = P⁻¹ a P`, `P = ρ g`, lifts an element of `Q`, so it commutes with `a`.
  set P : GL (Fin 2) K := ρ g
  have hbQ : ProjGenLinGroup.mk (P⁻¹ * a * P) ∈ Q := by
    have := (Subgroup.mem_normalizer_iff''.1 (hρ (ρ.mk_mem_projectiveImage g))
      (ProjGenLinGroup.mk a)).1 hxQ
    simpa [map_mul, map_inv] using this
  have hcomm : Commute a (P⁻¹ * a * P) := ProjGenLinGroup.commute_of_commute_mk
    (ProjGenLinGroup.commute_of_isPGroup hQ hxQ hbQ)
  -- Hence `M = P⁻¹ N P = b - μ • 1` squares to zero and commutes with `N`, so it kills `v`, and
  -- `N` kills `P v`, which therefore lies on the line `K ∙ v`.
  have hs (M : Matrix (Fin 2) (Fin 2) K) : Commute (scalar (Fin 2) μ) M :=
    scalar_commute μ (Commute.all μ) M
  set M : Matrix (Fin 2) (Fin 2) K :=
    ((P⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * N * P with hM
  have hPM : (P : Matrix (Fin 2) (Fin 2) K) * M = N * P := by
    rw [hM, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  have hNM : Commute N M := by
    have hM' : M = ((P⁻¹ * a * P : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) -
        scalar (Fin 2) μ := by
      rw [hM, hN, Units.val_mul, Units.val_mul, mul_sub, sub_mul, ← (hs _).eq,
        mul_assoc (scalar (Fin 2) μ), Units.inv_mul, mul_one]
    rw [hN, hM']
    exact (hcomm.units_val.sub_right (hs _).symm).sub_left ((hs _).sub_right (hs _))
  have hM2 : M ^ 2 = 0 := by
    rw [hM, sq, show ((P⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * N * P *
        (((P⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * N * P) =
        ((P⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * N ^ 2 * P by
      simp only [sq, mul_assoc, Units.mul_inv_cancel_left], hN2, mul_zero, zero_mul]
  refine mem_span_singleton_of_mulVec_eq_zero_fin_two hN0 hv hNv ?_
  rw [mulVec_mulVec, ← hPM, ← mulVec_mulVec,
    mulVec_eq_zero_of_commute_of_sq_eq_zero_fin_two hN0 hM2 hNM hNv, mulVec_zero]

/-- **The projective image of a two-dimensional representation without an invariant line has no
nontrivial normal `2`-subgroup**, over a perfect field of characteristic two. -/
theorem eq_bot_of_isPGroup_of_not_hasInvariantLine (hρ : ¬ ρ.HasInvariantLine)
    (N : Subgroup ρ.projectiveImage) [N.Normal] (hN : IsPGroup 2 N) : N = ⊥ := by
  by_contra hN₁
  refine hρ (hasInvariantLine_of_le_normalizer (Q := N.map ρ.projectiveImage.subtype)
    (hN.map _) ?_ ?_)
  · rwa [Ne, Subgroup.map_eq_bot_iff_of_injective _ ρ.projectiveImage.subtype_injective]
  · have := Subgroup.le_normalizer_map (H := N) ρ.projectiveImage.subtype
    rwa [Subgroup.normalizer_eq_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at this

/-- Over a perfect field of characteristic two, the projective image of a two-dimensional
representation without an invariant line is not isomorphic to any group with a nontrivial normal
`2`-subgroup. -/
theorem isEmpty_mulEquiv_of_isPGroup (hρ : ¬ ρ.HasInvariantLine) {H : Type*} [Group H]
    {N : Subgroup H} [N.Normal] (hN : IsPGroup 2 N) (hN₁ : N ≠ ⊥) :
    IsEmpty (ρ.projectiveImage ≃* H) := by
  refine ⟨fun e ↦ hN₁ ?_⟩
  rw [← Subgroup.map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective N,
    eq_bot_of_isPGroup_of_not_hasInvariantLine hρ (N.comap e.toMonoidHom)
      (hN.comap_of_injective _ e.injective), Subgroup.map_bot]

/-- Over a perfect field of characteristic two, the projective image of a two-dimensional
representation without an invariant line is not isomorphic to the alternating group `A₄`: the
Klein four subgroup of `A₄` is a nontrivial normal `2`-subgroup. -/
theorem isEmpty_mulEquiv_alternatingGroup_fin_four (hρ : ¬ ρ.HasInvariantLine) :
    IsEmpty (ρ.projectiveImage ≃* alternatingGroup (Fin 4)) := by
  have h4 : Nat.card (Fin 4) = 4 := Nat.card_fin 4
  have := alternatingGroup.normal_kleinFour h4
  have hcard := alternatingGroup.kleinFour_card_of_card_eq_four h4
  refine isEmpty_mulEquiv_of_isPGroup hρ (N := alternatingGroup.kleinFour (Fin 4))
    (IsPGroup.of_card (n := 2) (by rw [hcard]; norm_num)) fun h ↦ ?_
  rw [h, Subgroup.card_bot] at hcard
  norm_num at hcard

/-- Over a perfect field of characteristic two, the projective image of a two-dimensional
representation without an invariant line is not isomorphic to a dihedral group of order `2 n`
with `n ≠ 0` even: the rotation by a half turn generates a central subgroup of order two. -/
theorem isEmpty_mulEquiv_dihedralGroup (hρ : ¬ ρ.HasInvariantLine) {n : ℕ} (hn : Even n)
    (hn₀ : n ≠ 0) : IsEmpty (ρ.projectiveImage ≃* DihedralGroup n) := by
  obtain ⟨m, rfl⟩ := hn
  have h2m : ((m : ZMod (m + m)) + m) = 0 := by
    rw [← Nat.cast_add, ZMod.natCast_self]
  -- The half-turn rotation `r m` is central, nontrivial, and squares to one.
  have hcen : DihedralGroup.r (m : ZMod (m + m)) ∈ Subgroup.center (DihedralGroup (m + m)) := by
    rw [Subgroup.mem_center_iff]
    rintro (i | i)
    · simp only [DihedralGroup.r_mul_r, add_comm]
    · simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq]
      linear_combination h2m
  have hsq : DihedralGroup.r (m : ZMod (m + m)) ^ 2 = 1 := by
    rw [sq, DihedralGroup.r_mul_r, h2m, DihedralGroup.one_def]
  have hne : DihedralGroup.r (m : ZMod (m + m)) ≠ 1 := by
    rw [DihedralGroup.one_def, Ne, DihedralGroup.r.injEq, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ hn₀ (by have := Nat.le_of_dvd (by omega) h; omega)
  have := Subgroup.normal_of_le_center (Subgroup.zpowers_le.2 hcen)
  refine isEmpty_mulEquiv_of_isPGroup hρ
    (N := Subgroup.zpowers (DihedralGroup.r (m : ZMod (m + m)))) (IsPGroup.of_card (n := 1) ?_)
    (by rwa [Ne, Subgroup.zpowers_eq_bot])
  rw [Nat.card_zpowers, orderOf_eq_prime hsq hne, pow_one]

end MonoidHom
