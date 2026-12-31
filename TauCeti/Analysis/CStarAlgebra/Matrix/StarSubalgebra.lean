/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Algebra.Star.Projection.Minimal
import TauCeti.Algebra.Star.PartialIsometry
import TauCeti.Algebra.Star.Projection.Add
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.FiniteSpectrum
import TauCeti.Analysis.CStarAlgebra.Matrix.ProjectionCorner
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Trace.Positive
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Minimal projections and central decompositions of matrix `⋆`-subalgebras

In any `⋆`-subalgebra `𝒜` of a `⋆`-algebra `A`, a nonzero star projection `f ∈ 𝒜` is *minimal*
(`StarSubalgebra.IsMinimalProjection`) when its only star subprojections in `𝒜` are `0` and `f`,
and a nonzero central star projection `e ∈ 𝒜` is *minimal central*
(`StarSubalgebra.IsMinimalCentralProjection`) when its only central star subprojections in `𝒜` are
`0` and `e`. Those general definitions live in `TauCeti/Algebra/Star/Projection/Minimal.lean`.

For a unital `⋆`-subalgebra `𝒜` of the complex matrix algebra `Matrix m m ℂ` over a finite index
type `m`, this file develops the projection decomposition used to factor `𝒜` into simple matrix
blocks without introducing a Wedderburn isomorphism or changing coordinates:

* Every nonzero star projection in a matrix `⋆`-subalgebra `𝒜` over a star field dominates a
  minimal one (`StarSubalgebra.exists_isMinimalProjection_mul_eq`), and over `ℂ` every corner
  `f * a * f` with `a ∈ 𝒜` is a scalar multiple of `f`
  (`StarSubalgebra.exists_mul_mul_eq_smul_of_isMinimalProjection`).
* The unit decomposes as a finite sum of pairwise orthogonal minimal central projections
  (`StarSubalgebra.exists_isMinimalCentralProjection_sum_eq_one`, in
  `TauCeti/Algebra/Star/Projection/Minimal.lean`).
* For a minimal central projection `e ∈ 𝒜` and a minimal projection `f ∈ 𝒜` with `f * e = f`,
  there is a nonempty finite family of partial isometries `v i ∈ 𝒜` with
  `(v i)ᴴ * v j = δ_{ij} f` and `∑ i, v i * (v i)ᴴ = e`
  (`StarSubalgebra.exists_partialIsometry_of_isMinimalCentralProjection`).
* Corners `uᴴ * a * w` between elements `u, w ∈ 𝒜` right-absorbed by a minimal projection `f ∈ 𝒜`
  (`u * f = u`, `w * f = w`) are scalar multiples of `f`
  (`StarSubalgebra.exists_conjTranspose_mul_mul_eq_smul_of_isMinimalProjection`), and for a family
  `v i ∈ 𝒜` with `(v i)ᴴ * v i = f` whose final projections sum to a central element `e`, twirling
  any matrix `X` by `v` lands in the commutant of `𝒜`
  (`StarSubalgebra.commute_sum_mul_conjTranspose_mul`).

These partial isometries supply the matrix-unit factorization of `𝒜 e` used in the adjacent-
boundary enlargement argument (following Bravyi–Poulin–Terhal) for commuting-projector codes.

## Main results

* `StarSubalgebra.exists_isMinimalProjection_mul_eq`
* `StarSubalgebra.exists_mul_mul_eq_smul_of_isMinimalProjection`
* `StarSubalgebra.exists_partialIsometry_of_isMinimalCentralProjection`
* `StarSubalgebra.exists_conjTranspose_mul_mul_eq_smul_of_isMinimalProjection`
* `StarSubalgebra.commute_sum_mul_conjTranspose_mul`

## References

* K. R. Davidson, *C\*-Algebras by Example*, Fields Institute Monographs 6, AMS (1996), §III.1.
* S. Bravyi, D. Poulin, B. Terhal, *Tradeoffs for reliable quantum information storage in 2D
  systems*, Phys. Rev. Lett. 104 (2010), 050503; arXiv:0909.5200v1, proof of Lemma 1.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace StarSubalgebra

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Every nonzero star projection in `𝒜` dominates a minimal star projection in `𝒜`. -/
theorem exists_isMinimalProjection_mul_eq {K : Type*} [Field K] [StarRing K]
    (𝒜 : StarSubalgebra K (Matrix m m K))
    {p : Matrix m m K} (hp_mem : p ∈ 𝒜) (hp : IsStarProjection p) (hp_ne : p ≠ 0) :
    ∃ f, 𝒜.IsMinimalProjection f ∧ f * p = f := by
  let P (q : Matrix m m K) : Prop := q ∈ 𝒜 ∧ IsStarProjection q ∧ q ≠ 0 ∧ q * p = q
  obtain ⟨f, hf, hmin⟩ := exists_minimalFor_of_wellFoundedLT P Matrix.rank
    ⟨p, hp_mem, hp, hp_ne, hp.isIdempotentElem.eq⟩
  refine ⟨f, ⟨hf.1, hf.2.1, hf.2.2.1, fun q hq_mem hq hqf => ?_⟩, hf.2.2.2⟩
  by_contra h
  push Not at h
  have hqP : P q := ⟨hq_mem, hq, h.1, by rw [← hqf, Matrix.mul_assoc, hf.2.2.2]⟩
  have hlt := hq.rank_lt_of_mul_eq_left hf.2.1.isSelfAdjoint hqf h.2
  exact not_le_of_gt hlt (hmin hqP hlt.le)

/-- Every corner `f * a * f` of `𝒜` at a minimal star projection `f ∈ 𝒜` is a scalar multiple
of `f`. -/
theorem exists_mul_mul_eq_smul_of_isMinimalProjection (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ))
    {f a : Matrix m m ℂ} (hf : 𝒜.IsMinimalProjection f) (ha : a ∈ 𝒜) :
    ∃ c : ℂ, f * a * f = c • f := by
  let e : Matrix m m ℂ ≃⋆ₐ[ℂ] CStarMatrix m m ℂ := CStarMatrix.ofMatrixStarAlgEquiv
  obtain ⟨ι, κ, hι_inj, hι1, _, hcorner⟩ :=
    CStarMatrix.exists_projectionCorner (hf.isStarProjection.map e)
  let φ : CStarMatrix (Fin (CStarMatrix.ofMatrix.symm (e f)).rank)
      (Fin (CStarMatrix.ofMatrix.symm (e f)).rank) ℂ →⋆ₙₐ[ℂ] Matrix m m ℂ :=
    e.symm.toNonUnitalStarAlgHom.comp ι
  let B₀ := 𝒜.toNonUnitalStarSubalgebra.comap φ
  have h1 : (1 : CStarMatrix (Fin (CStarMatrix.ofMatrix.symm (e f)).rank)
      (Fin (CStarMatrix.ofMatrix.symm (e f)).rank) ℂ) ∈ B₀ := by
    rw [NonUnitalStarSubalgebra.mem_comap]
    simpa [φ, hι1, StarSubalgebra.mem_toNonUnitalStarSubalgebra] using hf.mem
  let B := B₀.toStarSubalgebra h1
  have : FiniteDimensional ℂ (CStarMatrix (Fin (CStarMatrix.ofMatrix.symm (e f)).rank)
      (Fin (CStarMatrix.ofMatrix.symm (e f)).rank) ℂ) :=
    Module.Finite.equiv (CStarMatrix.ofMatrixₗ (R := ℂ) (A := ℂ))
  have : IsClosed (B : Set (CStarMatrix (Fin (CStarMatrix.ofMatrix.symm (e f)).rank)
      (Fin (CStarMatrix.ofMatrix.symm (e f)).rank) ℂ)) :=
    B.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
  have : FiniteDimensional ℂ B :=
    Module.Finite.of_injective B.toSubalgebra.val.toLinearMap Subtype.val_injective
  have htriv : ∀ p : B, IsStarProjection p → p = 0 ∨ p = 1 := fun p hp => by
    have hq_mem : φ p.val ∈ 𝒜 := StarSubalgebra.mem_toNonUnitalStarSubalgebra.1 <|
      (NonUnitalStarSubalgebra.mem_comap _ _ _).1 <| by
        simpa only [← StarSubalgebra.mem_toNonUnitalStarSubalgebra, B,
          NonUnitalStarSubalgebra.toStarSubalgebra_toNonUnitalStarSubalgebra] using p.property
    have hq_proj : IsStarProjection (φ p.val) := (hp.map B.subtype).map φ
    have hq_mul : φ p.val * f = φ p.val := by
      have : φ (p.val * 1) = φ p.val := by rw [mul_one]
      rwa [map_mul, show φ 1 = f by simp [φ, hι1]] at this
    rcases hf.eq_zero_or_eq _ hq_mem hq_proj hq_mul with h0 | h1p
    · left; exact Subtype.ext (hι_inj (by simpa [φ, map_zero] using congrArg e h0))
    · right; exact Subtype.ext (hι_inj (by simpa [φ, hι1] using congrArg e h1p))
  have hsurj : Function.Surjective (algebraMap ℂ B) :=
    TauCeti.algebraMap_surjective_iff_forall_isStarProjection_eq_zero_or_one.2 htriv
  have hy_mem : κ (e a) ∈ B := by
    dsimp only [B]
    rw [← StarSubalgebra.mem_toNonUnitalStarSubalgebra,
      NonUnitalStarSubalgebra.toStarSubalgebra_toNonUnitalStarSubalgebra,
      NonUnitalStarSubalgebra.mem_comap, StarSubalgebra.mem_toNonUnitalStarSubalgebra]
    simp only [φ, NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply, hcorner]
    simpa [map_mul] using 𝒜.mul_mem (𝒜.mul_mem hf.mem ha) hf.mem
  obtain ⟨c, hc⟩ := hsurj ⟨κ (e a), hy_mem⟩
  have hκ_eq : κ (e a) = c • 1 := by
    simpa [Algebra.algebraMap_eq_smul_one] using congrArg Subtype.val hc.symm
  refine ⟨c, ?_⟩
  have := congrArg φ hκ_eq
  simp only [φ, NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
    hcorner, map_smul, hι1] at this
  simpa [map_mul, map_smul] using this

private theorem partialIsometry_sum_proj (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ))
    {e f : Matrix m m ℂ} (he : 𝒜.IsMinimalCentralProjection e) (hf : IsStarProjection f)
    (hfe : f * e = f) {k : ℕ} (v : Fin k → Matrix m m ℂ) (hv_mem : ∀ i, v i ∈ 𝒜)
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0) :
    let s := ∑ i, v i * (v i)ᴴ
    s ∈ 𝒜 ∧ IsStarProjection s ∧ s * e = s ∧ (∀ i, v i * f = v i) ∧ (∀ i, v i * e = v i) := by
  intro s
  have hpi (i : Fin k) : IsStarPartialIsometry (v i) :=
    .of_star_mul_self_eq hf (by simpa [star_eq_conjTranspose] using hv_orth i i)
  have hv_f (i : Fin k) : v i * f = v i :=
    hf.mul_eq_self_of_star_mul_self_eq (by simpa [star_eq_conjTranspose] using hv_orth i i)
  have hv_e (i : Fin k) : v i * e = v i :=
    (hpi i).mul_eq_self_of_star_mul_self_mul_eq
      (by simpa [star_eq_conjTranspose, hv_orth i i] using hfe)
  have hs_mem : s ∈ 𝒜 := 𝒜.sum_mem fun i _ => 𝒜.mul_mem (hv_mem i) (𝒜.star_mem' (hv_mem i))
  have hs_proj : IsStarProjection s :=
    IsStarProjection.sum_of_mul_eq_zero (fun i _ => (hpi i).isStarProjection_mul_star_self)
      fun i _ j _ hij => ((hpi i).star_mul_eq_zero_iff (hpi j)).mp (by
        simpa [star_eq_conjTranspose, hij] using hv_orth i j)
  have hs_e : s * e = s := by
    simp only [s, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_assoc, (he.commute (v i)ᴴ (𝒜.star_mem' (hv_mem i))).symm.eq,
      ← Matrix.mul_assoc, hv_e i]
  exact ⟨hs_mem, hs_proj, hs_e, hv_f, hv_e⟩

private theorem partialIsometry_sum_eq_central (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ))
    {e f : Matrix m m ℂ} (he : 𝒜.IsMinimalCentralProjection e) (hf : 𝒜.IsMinimalProjection f)
    (hfe : f * e = f) {k : ℕ} (hk : 0 < k) (v : Fin k → Matrix m m ℂ) (hv_mem : ∀ i, v i ∈ 𝒜)
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0)
    (hzero : ∀ a ∈ 𝒜, (e - ∑ i, v i * (v i)ᴴ) * a * f = 0) :
    ∑ i, v i * (v i)ᴴ = e := by
  set s := ∑ i, v i * (v i)ᴴ
  obtain ⟨hs_mem, hs_proj, hs_e, hv_f, -⟩ :=
    partialIsometry_sum_proj 𝒜 he hf.isStarProjection hfe v hv_mem hv_orth
  have hes_proj : IsStarProjection (e - s) := hs_proj.sub_of_mul_eq_left he.isStarProjection hs_e
  have hse : e * s = s :=
    hs_proj.isSelfAdjoint.mul_eq_right_of_mul_eq_left he.isStarProjection.isSelfAdjoint hs_e
  have hkill (b : Matrix m m ℂ) (hb : b ∈ 𝒜) : (e - s) * b * s = 0 := by
    simp only [s, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hstep : (e - s) * b * (v i * (v i)ᴴ) = ((e - s) * (b * v i) * f) * (v i)ᴴ := by
      simp only [Matrix.mul_assoc, hv_f i]
    rw [hstep, hzero _ (𝒜.mul_mem hb (hv_mem i)), Matrix.zero_mul]
  have hs_cent : ∀ a ∈ 𝒜, Commute s a := fun a ha => by
    have h1 : (e - s) * a * s = 0 := hkill a ha
    have h2 : s * a * (e - s) = 0 := by
      have hsh : sᴴ = s := hs_proj.isSelfAdjoint.isHermitian.eq
      have hesh : (e - s)ᴴ = e - s := hes_proj.isSelfAdjoint.isHermitian.eq
      simpa [conjTranspose_mul, hsh, hesh, Matrix.mul_assoc] using
        congrArg conjTranspose (hkill aᴴ (𝒜.star_mem' ha))
    have hl : s * a = s * a * s := by
      have : s * a * e = s * a * s := sub_eq_zero.1 (by simpa [Matrix.mul_sub] using h2)
      rwa [Matrix.mul_assoc, ← (he.commute a ha).eq, ← Matrix.mul_assoc, hs_e] at this
    have hr : a * s = s * a * s := by
      have : e * a * s = s * a * s := sub_eq_zero.1 (by simpa [Matrix.sub_mul] using h1)
      rwa [(he.commute a ha).eq, Matrix.mul_assoc, hse] at this
    exact hl.trans hr.symm
  have hs_ne : s ≠ 0 := fun hs0 => by
    have : (v ⟨0, hk⟩)ᴴ * s * v ⟨0, hk⟩ = f := by
      simp [s, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc, hv_orth, hv_f]
    rw [hs0, Matrix.mul_zero, Matrix.zero_mul] at this
    exact hf.ne_zero this.symm
  exact (he.eq_zero_or_eq s hs_mem hs_proj hs_cent hs_e).resolve_left hs_ne

/-- For a nonempty family `v` in `𝒜` with `(v i)ᴴ * v j = δ_{ij} f`, either
`s = ∑ i, v i * (v i)ᴴ` equals `e`, or there is a further partial isometry `w ∈ 𝒜` with
`wᴴ * w = f`, orthogonal to all `v i`, such that `e - (s + w * wᴴ)` has smaller rank than
`e - s`. -/
private theorem partialIsometry_step (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ))
    {e f : Matrix m m ℂ} (he : 𝒜.IsMinimalCentralProjection e) (hf : 𝒜.IsMinimalProjection f)
    (hfe : f * e = f)
    {k : ℕ} (hk : 0 < k) (v : Fin k → Matrix m m ℂ) (hv_mem : ∀ i, v i ∈ 𝒜)
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0) :
    let s := ∑ i, v i * (v i)ᴴ
    s = e ∨ ∃ w ∈ 𝒜, wᴴ * w = f ∧
      (∀ i, (v i)ᴴ * w = 0) ∧ (∀ i, wᴴ * v i = 0) ∧
      (e - (s + w * wᴴ)).rank < (e - s).rank := by
  intro s
  by_cases hzero : ∀ a ∈ 𝒜, (e - s) * a * f = 0
  · exact Or.inl (partialIsometry_sum_eq_central 𝒜 he hf hfe hk v hv_mem hv_orth hzero)
  right; push Not at hzero
  obtain ⟨hs_mem, hs_proj, hs_e, -, hv_e⟩ :=
    partialIsometry_sum_proj 𝒜 he hf.isStarProjection hfe v hv_mem hv_orth
  have hes_proj : IsStarProjection (e - s) := hs_proj.sub_of_mul_eq_left he.isStarProjection hs_e
  obtain ⟨a, ha, hx_ne⟩ := hzero
  set x := (e - s) * a * f
  have hxx : xᴴ * x = f * (aᴴ * (e - s) * a) * f := by
    simp only [x, conjTranspose_mul, hf.isStarProjection.isSelfAdjoint.isHermitian.eq,
      hes_proj.isSelfAdjoint.isHermitian.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (e - s) (e - s), hes_proj.isIdempotentElem.eq]
  obtain ⟨c, hc⟩ := 𝒜.exists_mul_mul_eq_smul_of_isMinimalProjection hf
    (𝒜.mul_mem (𝒜.mul_mem (𝒜.star_mem' ha) (𝒜.sub_mem he.mem hs_mem)) ha)
  obtain ⟨r, hr_pos, rfl⟩ := hf.isStarProjection.isIdempotentElem
    |>.exists_pos_real_of_conjTranspose_mul_self_eq_smul hx_ne (hxx.trans hc)
  set w : Matrix m m ℂ := ((Real.sqrt r : ℂ)⁻¹) • x
  have hw_mem : w ∈ 𝒜 := 𝒜.smul_mem (𝒜.mul_mem (𝒜.mul_mem (𝒜.sub_mem he.mem hs_mem) ha) hf.mem) _
  have hww : wᴴ * w = f := by
    have hsq : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = r := by
      exact_mod_cast Real.mul_self_sqrt hr_pos.le
    have hr0 : (Real.sqrt r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hr_pos).ne'
    have hsc : (Real.sqrt r : ℂ)⁻¹ * (Real.sqrt r : ℂ)⁻¹ * r = 1 := by rw [← hsq]; field_simp
    have hxx' : xᴴ * x = (r : ℂ) • f := by rw [hxx, ← star_eq_conjTranspose]; exact hc
    calc wᴴ * w = ((Real.sqrt r : ℂ)⁻¹ * (Real.sqrt r : ℂ)⁻¹) • (xᴴ * x) := by
          simp [w, conjTranspose_smul, smul_smul]
      _ = f := by rw [hxx', smul_smul, hsc, one_smul]
  have hvw (i : Fin k) : (v i)ᴴ * w = 0 := by
    have hev : e * (v i)ᴴ = (v i)ᴴ := by
      simpa [conjTranspose_mul, ← star_eq_conjTranspose, he.isStarProjection.isSelfAdjoint.star_eq]
        using congrArg conjTranspose (hv_e i)
    have hfv : f * (v i)ᴴ = (v i)ᴴ :=
      hf.isStarProjection.mul_star_eq_star_of_star_mul_self_eq
        (by simpa [star_eq_conjTranspose] using hv_orth i i)
    have hves : (v i)ᴴ * (e - s) = 0 := by
      rw [Matrix.mul_sub, (he.commute (v i)ᴴ (𝒜.star_mem' (hv_mem i))).symm.eq, hev]
      simp [s, Finset.mul_sum, ← Matrix.mul_assoc, hv_orth, hfv]
    simp only [w, Matrix.mul_smul, x, ← Matrix.mul_assoc, hves, Matrix.zero_mul, smul_zero]
  have hwe : w * e = w := by simp [w, x, Matrix.mul_assoc, hfe]
  have hww_e : w * wᴴ * e = w * wᴴ := by
    rw [Matrix.mul_assoc, (he.commute wᴴ (𝒜.star_mem' hw_mem)).symm.eq, ← Matrix.mul_assoc, hwe]
  have hww_proj := (IsStarPartialIsometry.of_star_mul_self_eq hf.isStarProjection
    (by simpa [star_eq_conjTranspose] using hww)).isStarProjection_mul_star_self
  have hww_ne : w * wᴴ ≠ 0 := fun h0 => hf.ne_zero
    (by rw [← hww, Matrix.self_mul_conjTranspose_eq_zero.mp h0, Matrix.mul_zero])
  exact ⟨w, hw_mem, hww, hvw,
    fun i => by simpa [conjTranspose_mul] using congrArg conjTranspose (hvw i),
    he.isStarProjection.rank_sub_add_lt_rank_sub hs_proj hww_proj hww_ne hs_e hww_e
      (by simp [s, Finset.sum_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (v _)ᴴ w, hvw])⟩

/-- For a minimal central projection `e ∈ 𝒜` and a minimal projection `f ∈ 𝒜` with `f * e = f`,
there is a nonempty finite family of partial isometries `v : Fin k → Matrix m m ℂ` in `𝒜` such
that `(v i)ᴴ * v j = δ_{ij} f` and `∑ i, v i * (v i)ᴴ = e`. -/
theorem exists_partialIsometry_of_isMinimalCentralProjection
    (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ)) {e f : Matrix m m ℂ}
    (he : 𝒜.IsMinimalCentralProjection e) (hf : 𝒜.IsMinimalProjection f) (hfe : f * e = f) :
    ∃ (k : ℕ) (v : Fin k → Matrix m m ℂ), 0 < k ∧
      (∀ i, v i ∈ 𝒜) ∧
      (∀ i j, (v i)ᴴ * v j = if i = j then f else 0) ∧
      ∑ i, v i * (v i)ᴴ = e := by
  suffices h : ∀ n, ∀ (k : ℕ) (v : Fin k → Matrix m m ℂ),
      (e - ∑ i, v i * (v i)ᴴ).rank = n → 0 < k → (∀ i, v i ∈ 𝒜) →
      (∀ i j, (v i)ᴴ * v j = if i = j then f else 0) →
      ∃ (k' : ℕ) (v' : Fin k' → Matrix m m ℂ), 0 < k' ∧ (∀ i, v' i ∈ 𝒜) ∧
        (∀ i j, (v' i)ᴴ * v' j = if i = j then f else 0) ∧ ∑ i, v' i * (v' i)ᴴ = e by
    have h0_orth : ∀ i j : Fin 1, fᴴ * f = if i = j then f else 0 := fun i j => by
      simp [hf.isStarProjection.isSelfAdjoint.isHermitian.eq,
        hf.isStarProjection.isIdempotentElem.eq, Subsingleton.elim i j]
    exact h (e - ∑ _ : Fin 1, f * fᴴ).rank 1 (fun _ => f) rfl Nat.one_pos
      (fun _ => hf.mem) h0_orth
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k v hr hk hv_mem hv_orth
    rcases partialIsometry_step 𝒜 he hf hfe hk v hv_mem hv_orth with hdone |
      ⟨w, hw_mem, hww, hvw, hwv, hlt⟩
    · exact ⟨k, v, hk, hv_mem, hv_orth, hdone⟩
    · let v' : Fin (k + 1) → Matrix m m ℂ := Fin.snoc v w
      have hsum_snoc : ∑ i : Fin (k + 1), v' i * (v' i)ᴴ = (∑ i, v i * (v i)ᴴ) + w * wᴴ := by
        rw [Fin.sum_univ_castSucc]
        simp [v']
      have hlt' : (e - ∑ i : Fin (k + 1), v' i * (v' i)ᴴ).rank < n := by
        rw [hsum_snoc, ← hr]; exact hlt
      refine ih _ hlt' (k + 1) v' rfl (Nat.succ_pos k) ?_ ?_
      · intro i; refine Fin.lastCases ?_ ?_ i <;> simp [v', hw_mem, hv_mem]
      · intro i j
        refine Fin.lastCases (Fin.lastCases ?_ (fun j => ?_) j)
          (fun i => Fin.lastCases ?_ (fun j => ?_) j) i
        · simp [v', hww]
        · simp [v', hwv j, (Fin.castSucc_ne_last j).symm]
        · simp [v', hvw i, Fin.castSucc_ne_last]
        · simp [v', hv_orth i j]

/-- Every corner `uᴴ * a * w` of `𝒜` between elements `u, w ∈ 𝒜` right-absorbed by a minimal
projection `f ∈ 𝒜` (`u * f = u` and `w * f = w`) is a scalar multiple of `f`. -/
theorem exists_conjTranspose_mul_mul_eq_smul_of_isMinimalProjection
    (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ)) {f u w a : Matrix m m ℂ}
    (hf : 𝒜.IsMinimalProjection f) (hu : u ∈ 𝒜) (hw : w ∈ 𝒜)
    (huf : u * f = u) (hwf : w * f = w) (ha : a ∈ 𝒜) :
    ∃ c : ℂ, uᴴ * a * w = c • f := by
  have hfud : f * uᴴ = uᴴ := by
    simpa [conjTranspose_mul, hf.isStarProjection.isSelfAdjoint.isHermitian.eq] using
      congrArg conjTranspose huf
  obtain ⟨c, hc⟩ := 𝒜.exists_mul_mul_eq_smul_of_isMinimalProjection hf
    (𝒜.mul_mem (𝒜.mul_mem (𝒜.star_mem' hu) ha) hw)
  refine ⟨c, ?_⟩
  rw [← hc,
    show f * (star u * a * w) = star u * a * w by
      simpa only [← Matrix.mul_assoc, star_eq_conjTranspose] using congrArg (· * a * w) hfud,
    show (star u * a * w) * f = star u * a * w by simp only [Matrix.mul_assoc, hwf],
    star_eq_conjTranspose]

omit [DecidableEq m] in
private theorem isEmpty_of_mul_eq_zero_of_sum_mul_conjTranspose {κ : Type*} [Fintype κ]
    {e f : Matrix m m ℂ} (hf : IsIdempotentElem f) (hf_ne : f ≠ 0)
    {v : κ → Matrix m m ℂ} (hv_orth : ∀ i, (v i)ᴴ * v i = f)
    (hv_sum : ∑ i, v i * (v i)ᴴ = e) (hev0 : ∀ i, e * v i = 0) : IsEmpty κ := by
  classical
  have he_sa : eᴴ = e := by
    rw [← hv_sum, conjTranspose_sum]
    exact Finset.sum_congr rfl fun l _ => by simp [conjTranspose_mul]
  have he0 : e = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp <| by
    rw [he_sa]
    calc e * e = e * ∑ l, v l * (v l)ᴴ := by rw [hv_sum]
      _ = ∑ l, e * v l * (v l)ᴴ := by simp only [Finset.mul_sum, Matrix.mul_assoc]
      _ = 0 := Finset.sum_eq_zero fun l _ => by rw [hev0 l, Matrix.zero_mul]
  have htr : (Fintype.card κ : ℂ) * (f.rank : ℂ) = 0 := by
    have := congrArg Matrix.trace hv_sum
    rw [he0, trace_zero, trace_sum] at this
    have hterm (l : κ) : (v l * (v l)ᴴ).trace = (f.rank : ℂ) := by
      rw [trace_mul_comm, hv_orth l, IsIdempotentElem.trace_eq_rank hf]
    simpa [hterm, Finset.sum_const, nsmul_eq_mul] using this
  have hrk : (f.rank : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (mt Matrix.rank_eq_zero_iff.mp hf_ne)
  exact Fintype.card_eq_zero_iff.1
    (Nat.cast_eq_zero.1 ((mul_eq_zero.1 htr).resolve_right hrk))

/-- Twirling any matrix `X` by partial isometries `v` in `𝒜` with common minimal initial
projection `f ∈ 𝒜` whose final projections sum to a central element `e = ∑ i, v i * (v i)ᴴ`
produces an element commuting with every `a ∈ 𝒜`. -/
theorem commute_sum_mul_conjTranspose_mul {κ : Type*} [Fintype κ]
    (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ)) {e f : Matrix m m ℂ}
    (he_comm : ∀ a ∈ 𝒜, Commute e a) (hf : 𝒜.IsMinimalProjection f)
    {v : κ → Matrix m m ℂ} (hv_mem : ∀ i, v i ∈ 𝒜) (hv_orth : ∀ i, (v i)ᴴ * v i = f)
    (hv_sum : ∑ i, v i * (v i)ᴴ = e)
    (X : Matrix m m ℂ) {a : Matrix m m ℂ} (ha : a ∈ 𝒜) :
    Commute a (∑ l : κ, v l * X * (v l)ᴴ) := by
  let T := ∑ l : κ, v l * X * (v l)ᴴ
  have he_mem : e ∈ 𝒜 :=
    hv_sum ▸ 𝒜.sum_mem fun l _ => 𝒜.mul_mem (hv_mem l) (𝒜.star_mem' (hv_mem l))
  have hvf (l : κ) : v l * f = v l :=
    hf.isStarProjection.mul_eq_self_of_star_mul_self_eq
      (by simpa [star_eq_conjTranspose] using hv_orth l)
  have hfv (l : κ) : f * (v l)ᴴ = (v l)ᴴ :=
    hf.isStarProjection.mul_star_eq_star_of_star_mul_self_eq
      (by simpa [star_eq_conjTranspose] using hv_orth l)
  obtain ⟨c, hc⟩ := 𝒜.exists_mul_mul_eq_smul_of_isMinimalProjection hf he_mem
  have hfe : f * e = c • f := by
    calc f * e = f * (f * e) := by rw [← Matrix.mul_assoc, hf.isStarProjection.isIdempotentElem.eq]
      _ = f * e * f := by rw [Matrix.mul_assoc, (he_comm f hf.mem).symm.eq, ← Matrix.mul_assoc]
      _ = c • f := hc
  have hve (l : κ) : v l * e = c • v l := by
    rw [← hvf l, Matrix.mul_assoc, hfe, Matrix.mul_smul, hvf l]
  have hev (l : κ) : e * v l = c • v l := by rw [(he_comm _ (hv_mem l)).eq, hve l]
  have hvde (l : κ) : (v l)ᴴ * e = c • (v l)ᴴ := by
    rw [← star_eq_conjTranspose, ← (he_comm _ (𝒜.star_mem' (hv_mem l))).eq, star_eq_conjTranspose,
      ← hfv l, ← Matrix.mul_assoc, (he_comm f hf.mem).eq, hfe, Matrix.smul_mul, hfv l]
  by_cases hc0 : c = 0
  · have : IsEmpty κ := isEmpty_of_mul_eq_zero_of_sum_mul_conjTranspose
      hf.isStarProjection.isIdempotentElem hf.ne_zero hv_orth hv_sum
      (fun l => by simpa [hc0] using hev l)
    simp [Commute.zero_right]
  have heT : e * T = c • T := by
    simp only [T, Finset.mul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp only [← Matrix.mul_assoc, hev l, Matrix.smul_mul]
  have hTe : T * e = c • T := by
    simp only [T, Finset.sum_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp only [Matrix.mul_assoc, hvde l, Matrix.mul_smul]
  have hmid : e * a * T = T * a * e := by
    rw [← hv_sum]; simp only [T, Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    obtain ⟨cpq, hfix⟩ := 𝒜.exists_conjTranspose_mul_mul_eq_smul_of_isMinimalProjection
      hf (hv_mem p) (hv_mem q) (hvf p) (hvf q) ha
    calc v p * ((v p)ᴴ * (a * (v q * (X * (v q)ᴴ))))
        = v p * (((v p)ᴴ * a * v q) * (X * (v q)ᴴ)) := by simp only [Matrix.mul_assoc]
      _ = cpq • (v p * (X * (v q)ᴴ)) := by
            rw [hfix, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc (v p) f, hvf p]
      _ = v p * (X * ((v p)ᴴ * (a * (v q * (v q)ᴴ)))) := by
            rw [← Matrix.mul_assoc (v p)ᴴ a, ← Matrix.mul_assoc ((v p)ᴴ * a) (v q),
              hfix, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, hfv q]
  rw [Commute, SemiconjBy]
  exact smul_right_injective (Matrix m m ℂ) hc0 <| by
    calc c • (a * T) = a * (e * T) := by rw [heT, Matrix.mul_smul]
      _ = e * a * T := by rw [← Matrix.mul_assoc, (he_comm a ha).symm.eq]
      _ = (T * e) * a := by rw [hmid, Matrix.mul_assoc, (he_comm a ha).symm.eq, ← Matrix.mul_assoc]
      _ = c • (T * a) := by rw [hTe, Matrix.smul_mul]

end StarSubalgebra
