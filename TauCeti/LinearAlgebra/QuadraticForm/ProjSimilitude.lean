/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.ProjectiveImage
public import TauCeti.LinearAlgebra.Matrix.IsometryMatrices.Similitude
public import TauCeti.LinearAlgebra.QuadraticForm.Arf.Trace
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Similitude
import Mathlib.Algebra.CharP.Two
import TauCeti.Algebra.CharP.Two
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.FiniteField.CharTwo
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Radical

/-!
# Projective similitude groups of quadratic forms

For a quadratic map `Q` on coordinate vectors `n → R`, `QuadraticMap.projSimilitudeGroup Q` is the
image in `PGL(n, R)` of the similitudes of `Q`, the linear automorphisms `g` with `Q ∘ g = c • Q`
for a unit `c`. It is the stabilizer of `Q` up to scalars, that is of the quadric hypersurface
`Q = 0`. Unlike `Matrix.projSimilitudeGroup`, which is defined through a Gram matrix and so only
describes quadrics when `2` is invertible, it is defined from `Q` itself and works in every
characteristic.

When every unit is a square, the projective similitude group is the image of the orthogonal group.
In characteristic two the only scalar isometry of a nonzero form is the identity, so over a perfect
(for instance finite) field of characteristic two the projective similitude group has the same
order as `O(Q)`. With the
order of `O(Q)` from
`TauCeti.QuadraticMap.natCard_orthogonalGroup_of_finrank_eq_two_mul_add_two`, this gives the
orders of the stabilizers in `PGL₄(𝔽_q)`, for `q` even, of the smooth quadric surfaces:
`2 (q³ - q)²` for the split quadric `ℙ¹ × ℙ¹` (Arf invariant zero) and `2 (q⁶ - q²)` for the
non-split one (Arf invariant one). The odd characteristic counterparts are
`Matrix.natCard_projSimilitudeGroup_of_card_eq_four_of_isSquare` and
`Matrix.natCard_projSimilitudeGroup_of_card_eq_four_of_not_isSquare`.

## Main results

* `QuadraticMap.projSimilitudeGroup`: the stabilizer in `PGL(n, R)` of a quadric.
* `QuadraticMap.projSimilitudeGroup_def`: it is the projective image of the similitude group.
* `QuadraticMap.mk_mem_projSimilitudeGroup_iff`: membership of the class of an invertible matrix.
* `QuadraticMap.projSimilitudeGroup_comp_mulVecLin`: a change of coordinates conjugates it.
* `QuadraticMap.projSimilitudeGroup_eq_projSimilitudeGroup_toMatrix'`: when `2` is invertible, it
  is the Gram-matrix stabilizer `Matrix.projSimilitudeGroup` of `QuadraticForm.toMatrix' Q`.
* `QuadraticMap.projSimilitudeGroup_eq_projectiveImage_orthogonalToGeneralLinear`: when every
  unit is a square, the projective similitude group is the projective orthogonal group.
* `QuadraticMap.natCard_projSimilitudeGroup_of_charTwo`: over a perfect field of characteristic
  two, the projective similitude group of a nonzero form has the order of its orthogonal group.
* `QuadraticMap.natCard_projSimilitudeGroup_of_card_eq_four_of_traceArf_eq_zero` and
  `QuadraticMap.natCard_projSimilitudeGroup_of_card_eq_four_of_traceArf_eq_one`: the
  stabilizers of the split and non-split quadric surfaces in characteristic two.
* `QuadraticMap.natCard_projSimilitudeGroup_of_card_eq_four_of_finrank_radical_eq_one`:
  the stabilizer of the quadric cone in characteristic two.

## References

* J. Bergström, C. Faber, S. Payne, *Polynomial point counts and odd cohomology vanishing on
  moduli spaces of stable curves*, Annals of Mathematics 199 (2024), §6.
-/

public section

open scoped MatrixGroups Pointwise

open Matrix Module

namespace QuadraticMap

open TauCeti (matrixLinearEquiv)
open TauCeti.QuadraticMap (orthogonalGroup)

section CommRing

variable {R n N : Type*} [CommRing R] [Fintype n] [DecidableEq n] [AddCommMonoid N] [Module R N]

/-- The similitudes of a quadratic map on coordinate vectors, as invertible matrices. -/
noncomputable def similitudeToGeneralLinear (Q : QuadraticMap R (n → R) N) :
    similitudeGroup Q →* GL n R :=
  (matrixLinearEquiv (n := n) (R := R)).symm.toMonoidHom.comp (similitudeToLinearEquiv Q)

/-- A similitude acts through its coordinate matrix. -/
@[simp]
theorem similitudeToGeneralLinear_mulVec {Q : QuadraticMap R (n → R) N} (p : similitudeGroup Q)
    (v : n → R) :
    ((similitudeToGeneralLinear Q p : GL n R) : Matrix n n R) *ᵥ v =
      (p : ((n → R) ≃ₗ[R] (n → R)) × Rˣ).1 v := by
  rw [← TauCeti.matrixGeneralLinearEquiv_apply]
  simp [similitudeToGeneralLinear]

/-- The **projective similitude group** of a quadratic map `Q` on `n → R`: the image in
`PGL(n, R)` of the linear automorphisms `g` with `Q ∘ g = c • Q` for a unit `c`. It is the
stabilizer in `PGL(n, R)` of `Q` up to unit scalars, that is of the quadric hypersurface `Q = 0` as
a point of the projective space of quadrics. Unlike `Matrix.projSimilitudeGroup`, which uses a
Gram matrix, this sees the quadratic map itself and so also covers characteristic two. -/
noncomputable def projSimilitudeGroup (Q : QuadraticMap R (n → R) N) : Subgroup PGL(n, R) :=
  (similitudeToGeneralLinear Q).projectiveImage

/-- The projective similitude group is the projective image of the similitude group, so the
`MonoidHom.projectiveImage` API applies to it. -/
theorem projSimilitudeGroup_def (Q : QuadraticMap R (n → R) N) :
    Q.projSimilitudeGroup = (similitudeToGeneralLinear Q).projectiveImage := (rfl)

variable {Q : QuadraticMap R (n → R) N}

/-- The class of `g` in `PGL(n, R)` stabilizes `Q` up to scalars exactly when `Q (g v) = c • Q v`
for a unit `c`: rescaling `g` by a unit `u` rescales the multiplier by `u²`. -/
@[simp]
theorem mk_mem_projSimilitudeGroup_iff {g : GL n R} :
    ProjGenLinGroup.mk g ∈ Q.projSimilitudeGroup ↔
      ∃ c : Rˣ, ∀ v, Q ((g : Matrix n n R) *ᵥ v) = (c : R) • Q v := by
  rw [projSimilitudeGroup_def, MonoidHom.mk_mem_projectiveImage_iff]
  constructor
  · rintro ⟨p, u, rfl⟩
    refine ⟨u * u * (p : ((n → R) ≃ₗ[R] (n → R)) × Rˣ).2, fun v ↦ ?_⟩
    rw [GeneralLinearGroup.coe_mul_scalar, smul_mulVec, similitudeToGeneralLinear_mulVec,
      QuadraticMap.map_smul, similitudeGroup_map_app, smul_smul, Units.val_mul, Units.val_mul]
  · rintro ⟨c, hc⟩
    refine ⟨⟨(matrixLinearEquiv g, c), mem_similitudeGroup_iff.mpr fun v ↦ ?_⟩, 1, ?_⟩
    · simpa using hc v
    · simp [similitudeToGeneralLinear]

/-- An element of `PGL(n, R)` stabilizes `Q` up to scalars exactly when it is the class of an
invertible matrix `g` with `Q (g v) = c • Q v` for a unit `c`. -/
theorem mem_projSimilitudeGroup_iff {x : PGL(n, R)} :
    x ∈ Q.projSimilitudeGroup ↔ ∃ g : GL n R, ProjGenLinGroup.mk g = x ∧
      ∃ c : Rˣ, ∀ v, Q ((g : Matrix n n R) *ᵥ v) = (c : R) • Q v := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg, hc⟩ ↦ hg ▸ mk_mem_projSimilitudeGroup_iff.mpr hc⟩
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective x
  exact ⟨g, rfl, mk_mem_projSimilitudeGroup_iff.mp h⟩

/-- **A change of coordinates conjugates the projective similitude group.** For an invertible `P`,
the stabilizer of `Q ∘ P` is the conjugate of the stabilizer of `Q` by the class of `P⁻¹`, since
`P` carries the quadric `Q ∘ P = 0` to `Q = 0`. -/
theorem projSimilitudeGroup_comp_mulVecLin (P : GL n R) :
    (Q.comp (P : Matrix n n R).mulVecLin).projSimilitudeGroup =
      MulAut.conj (ProjGenLinGroup.mk P⁻¹) • Q.projSimilitudeGroup := by
  ext x
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective x
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, ← map_inv, inv_inv,
    MulAut.conj_apply, ← map_mul, mk_mem_projSimilitudeGroup_iff, comp_apply, mulVecLin_apply,
    Units.val_mul, ← mulVec_mulVec]
  refine exists_congr fun c ↦ ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · simpa only [GeneralLinearGroup.mulVec_inv_mulVec] using
      h (((P⁻¹ : GL n R) : Matrix n n R) *ᵥ v)
  · simpa only [GeneralLinearGroup.inv_mulVec_mulVec] using h ((P : Matrix n n R) *ᵥ v)

/-- The order of the projective similitude group is invariant under a change of coordinates. -/
theorem natCard_projSimilitudeGroup_comp_mulVecLin (P : GL n R) :
    Nat.card (Q.comp (P : Matrix n n R).mulVecLin).projSimilitudeGroup =
      Nat.card Q.projSimilitudeGroup := by
  rw [projSimilitudeGroup_comp_mulVecLin]
  exact Nat.card_congr (Subgroup.equivSMul _ _).toEquiv.symm

/-- **Comparison with the Gram-matrix stabilizer.** When `2` is invertible, a quadratic form is
determined by its Gram matrix `QuadraticForm.toMatrix'`, and its projective similitude group is
the stabilizer `Matrix.projSimilitudeGroup` of that matrix. -/
theorem projSimilitudeGroup_eq_projSimilitudeGroup_toMatrix' [Invertible (2 : R)]
    (Q : QuadraticForm R (n → R)) :
    Q.projSimilitudeGroup = Matrix.projSimilitudeGroup Q.toMatrix' := by
  have hinj : Function.Injective (QuadraticForm.toMatrix' : QuadraticForm R (n → R) → _) :=
    (LinearMap.toMatrix₂' R).injective.comp (QuadraticMap.associated_rightInverse R).injective
  ext x
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective x
  rw [mk_mem_projSimilitudeGroup_iff, Matrix.mk_mem_projSimilitudeGroup_iff]
  refine exists_congr fun c ↦ ?_
  have hcomp := QuadraticForm.toMatrix'_comp Q (g : Matrix n n R).mulVecLin
  rw [Matrix.toMatrix'_mulVecLin] at hcomp
  rw [← hcomp, ← QuadraticForm.toMatrix'_smul, hinj.eq_iff, QuadraticMap.ext_iff]
  simp

/-- **When every unit is a square, the projective similitude group is the projective orthogonal
group**: a similitude with multiplier `u²` becomes orthogonal after rescaling by `u⁻¹`. -/
theorem projSimilitudeGroup_eq_projectiveImage_orthogonalToGeneralLinear
    (h : ∀ c : Rˣ, IsSquare (c : R)) :
    Q.projSimilitudeGroup = (orthogonalToGeneralLinear Q).projectiveImage := by
  ext x
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective x
  rw [mk_mem_projSimilitudeGroup_iff, MonoidHom.mk_mem_projectiveImage_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨r, hr⟩ := h c
    let u : Rˣ := (isUnit_of_mul_isUnit_left (hr ▸ c.isUnit : IsUnit (r * r))).unit
    have hu : u * u = c := Units.ext hr.symm
    let g' : GL n R := g * GeneralLinearGroup.scalar n u⁻¹
    have hg' : matrixLinearEquiv g' ∈ orthogonalGroup Q :=
      TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun v ↦ by
      rw [MulEquiv.trans_apply, TauCeti.matrixGeneralLinearEquiv_apply,
        GeneralLinearGroup.coe_mul_scalar, smul_mulVec, QuadraticMap.map_smul, hc, ← hu]
      simp [smul_smul, mul_mul_mul_comm]
    refine ⟨⟨_, hg'⟩, u, Units.ext (ext_iff_mulVec.mpr fun v ↦ ?_)⟩
    rw [GeneralLinearGroup.coe_mul_scalar, smul_mulVec, orthogonalToGeneralLinear_mulVec,
      Subgroup.coe_mk, MulEquiv.trans_apply, TauCeti.matrixGeneralLinearEquiv_apply,
      GeneralLinearGroup.coe_mul_scalar, smul_mulVec]
    simp [smul_smul]
  · rintro ⟨o, u, rfl⟩
    refine ⟨u * u, fun v ↦ ?_⟩
    rw [GeneralLinearGroup.coe_mul_scalar, smul_mulVec, QuadraticMap.map_smul,
      orthogonalToGeneralLinear_mulVec,
      TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup o.property, Units.val_mul]

end CommRing

section CharTwo

variable {K n : Type*} [Field K] [CharP K 2] [Fintype n] [DecidableEq n]
  {Q : QuadraticForm K (n → K)}

/-- **In characteristic two, a nonzero quadratic form has no nontrivial scalar isometries**:
`Q (u v) = u² Q v` forces `u² = 1`, so `u = 1`. Hence the orthogonal group embeds in
`PGL(n, K)`. -/
theorem mk_comp_orthogonalToGeneralLinear_injective_of_charTwo (hQ : Q ≠ 0) :
    Function.Injective (ProjGenLinGroup.mk.comp (orthogonalToGeneralLinear Q)) := by
  rw [injective_iff_map_eq_one]
  intro o ho
  obtain ⟨u, hu⟩ := (MonoidHom.mk_apply_eq_one_iff _).mp ho
  have hov (v : n → K) : (o : (n → K) ≃ₗ[K] (n → K)) v = (u : K) • v := by
    rw [← orthogonalToGeneralLinear_mulVec, ← hu, GeneralLinearGroup.coe_scalar, scalar_apply,
      diagonal_const_mulVec]
  obtain ⟨v, hv⟩ : ∃ v, Q v ≠ 0 := by
    by_contra! h
    exact hQ (QuadraticMap.ext h)
  have hu1 : (u : K) = 1 := by
    have h := TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup o.property v
    rw [hov, QuadraticMap.map_smul, smul_eq_mul] at h
    exact CharTwo.mul_self_inj.mp ((mul_right_cancel₀ hv (h.trans (one_mul _).symm)).trans
      (one_mul 1).symm)
  exact Subtype.ext (LinearEquiv.ext fun w ↦ by simp [hov, hu1])

variable [PerfectRing K 2]

/-- **In characteristic two, the projective similitude group of a nonzero quadratic form over a
perfect field has the same order as its orthogonal group**, since every element of the field is a
square and the only scalar isometry is the identity. This applies to every finite field of
characteristic two. -/
theorem natCard_projSimilitudeGroup_of_charTwo (hQ : Q ≠ 0) :
    Nat.card Q.projSimilitudeGroup = Nat.card (orthogonalGroup Q) := by
  have hsq (c : Kˣ) : IsSquare (c : K) := by
    obtain ⟨r, hr⟩ := surjective_frobenius K 2 c
    exact ⟨r, by rw [← hr, frobenius_def, pow_two]⟩
  rw [projSimilitudeGroup_eq_projectiveImage_orthogonalToGeneralLinear hsq,
    MonoidHom.projectiveImage_def]
  exact Nat.card_congr (MonoidHom.ofInjective
    (mk_comp_orthogonalToGeneralLinear_injective_of_charTwo hQ)).toEquiv.symm

end CharTwo

section QuadricSurface

variable {K n : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K] [Fintype n] [DecidableEq n]
  {Q : QuadraticForm K (n → K)}

/-- **The stabilizer of a smooth quadric surface in characteristic two.** Over a finite field with
`q` elements and characteristic two, the stabilizer in `PGL₄(𝔽_q)` of the quadric of a quadratic
form `Q` with nondegenerate polar form has `2 q² (q² - ε) (q² - 1)` elements, where
`ε = (-1) ^ Arf(Q)`. -/
theorem natCard_projSimilitudeGroup_of_card_eq_four_of_charTwo (hn : Fintype.card n = 4)
    (hQ : Q.polarBilin.Nondegenerate) :
    (Nat.card Q.projSimilitudeGroup : ℤ) =
      2 * (Nat.card K : ℤ) ^ 2 * ((Nat.card K : ℤ) ^ 2 - (-1) ^ Q.traceArf.val) *
        ((Nat.card K : ℤ) ^ 2 - 1) := by
  have : CharP K 2 := TauCeti.charP_two_of_algebra_zmod_two K
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    obtain ⟨i⟩ : Nonempty n := Fintype.card_pos_iff.mp (by omega)
    exact Pi.single_ne_zero_iff.mpr one_ne_zero (hQ.1 (Pi.single i 1) fun w ↦ by simp [polar])
  rw [natCard_projSimilitudeGroup_of_charTwo hQ0,
    TauCeti.QuadraticMap.natCard_orthogonalGroup_of_finrank_eq_two_mul_add_two hQ (m := 1)
      (by rw [finrank_fintype_fun_eq_card, hn])]
  simp

/-- **The stabilizer of the split quadric surface** `ℙ¹ × ℙ¹` in `PGL₄(𝔽_q)`, for `q` even, has
`2 (q³ - q)²` elements: twice the order of `PGL₂(𝔽_q)²`, the factor two exchanging the rulings.
The quadric is split exactly when the Arf invariant of `Q` vanishes. -/
theorem natCard_projSimilitudeGroup_of_card_eq_four_of_traceArf_eq_zero
    (hn : Fintype.card n = 4) (hQ : Q.polarBilin.Nondegenerate) (hArf : Q.traceArf = 0) :
    (Nat.card Q.projSimilitudeGroup : ℤ) = 2 * ((Nat.card K : ℤ) ^ 3 - Nat.card K) ^ 2 := by
  rw [natCard_projSimilitudeGroup_of_card_eq_four_of_charTwo hn hQ, hArf, ZMod.val_zero]
  ring

/-- **The stabilizer of the non-split quadric surface** in `PGL₄(𝔽_q)`, for `q` even, has
`2 (q⁶ - q²)` elements: twice the order of `PGL₂(𝔽_{q²})`. The quadric is non-split exactly when
the Arf invariant of `Q` is one. -/
theorem natCard_projSimilitudeGroup_of_card_eq_four_of_traceArf_eq_one
    (hn : Fintype.card n = 4) (hQ : Q.polarBilin.Nondegenerate) (hArf : Q.traceArf = 1) :
    (Nat.card Q.projSimilitudeGroup : ℤ) =
      2 * ((Nat.card K : ℤ) ^ 6 - (Nat.card K : ℤ) ^ 2) := by
  rw [natCard_projSimilitudeGroup_of_card_eq_four_of_charTwo hn hQ, hArf, ZMod.val_one]
  ring

end QuadricSurface

/-- **The stabilizer of the quadric cone in characteristic two.** Over a finite field
of even order `q`, the stabilizer in `PGL₄` of a quadric with a one-dimensional quadratic
radical has order `q⁷ - q⁶ - q⁵ + q⁴`. Its vertex is the projectivization of the radical,
which is strictly smaller than the kernel of the polar form. -/
theorem natCard_projSimilitudeGroup_of_card_eq_four_of_finrank_radical_eq_one
    {K n : Type*} [Field K] [Finite K] [CharP K 2] [Fintype n] [DecidableEq n]
    (Q : QuadraticForm K (n → K)) (hn : Fintype.card n = 4)
    (hrad : finrank K Q.radical = 1) :
    (Nat.card Q.projSimilitudeGroup : ℤ) =
      (Nat.card K : ℤ) ^ 7 - (Nat.card K : ℤ) ^ 6 - (Nat.card K : ℤ) ^ 5 +
        (Nat.card K : ℤ) ^ 4 := by
  have hdim : finrank K ((n → K) ⧸ Q.radical) = 3 := by
    have h := Q.radical.finrank_quotient_add_finrank
    rw [finrank_fintype_fun_eq_card, hn, hrad] at h
    omega
  have hQ : Q ≠ 0 := by
    rintro rfl
    have htop : (0 : QuadraticForm K (n → K)).radical = ⊤ := by
      ext
      simp [mem_radical_iff']
    rw [htop, finrank_top, finrank_fintype_fun_eq_card, hn] at hrad
    contradiction
  have hmaps : Nat.card (((n → K) ⧸ Q.radical) →ₗ[K] Q.radical) = Nat.card K ^ 3 := by
    rw [Module.natCard_eq_pow_finrank (K := K), Module.finrank_linearMap, hdim, hrad, mul_one]
  -- The regular ternary quotient contributes q(q² - 1), vertex scaling q - 1,
  -- and the maps from the quotient to the vertex line q³.
  rw [natCard_projSimilitudeGroup_of_charTwo hQ,
    Q.natCard_orthogonalGroup_eq_natCard_lift_mul,
    TauCeti.QuadraticMap.natCard_orthogonalGroup_of_finrank_eq_two_mul_add_one
      Q.radical_lift_radical (m := 1) hdim,
    TauCeti.natCard_linearEquiv_eq_natCard_GL K hrad hrad, TauCeti.natCard_GL, hmaps]
  have hq : 1 ≤ Nat.card K := Nat.card_pos
  simp only [Finset.prod_range_one, Fintype.card_fin, Nat.choose_eq_zero_of_lt (by decide : 1 < 2),
    pow_zero, one_mul, zero_add, mul_one, pow_one]
  zify [hq, one_le_pow₀ hq (n := 2)]
  ring

end QuadraticMap
