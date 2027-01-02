/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Center.Rational
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Mahler
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.LinearAlgebra.Matrix.Charpoly.InvariantSubmodule
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Determinant

/-!
# Conjugating elliptic rational matrices into a compact set

Let `K` be a number field with adele ring `𝔸`, let `ι` be a finite type with `n` elements, and let
`C` be a compact subset of `GL_ι(𝔸)`. For `γ ∈ GL_ι(K)` let `x ∈ GL_ι(𝔸)` be such that
`x⁻¹ γ x z ∈ C` for some idele `z`. If the characteristic polynomial of `γ` is irreducible over `K`,
then `x` lies in `𝔸ˣ GL_ι(K) D` for a compact set `D` that depends only on `C`.
In particular the elements `x` that centralize `γ` form a compact set modulo the centre and their
rational elements: the torus of `γ` is anisotropic modulo the centre. For other `γ` the statement
fails, for instance for diagonal matrices. This is why the elliptic part of the trace formula
converges without truncation.

By Mahler's criterion it is enough to show that `x⁻¹ ξ` is not small for nonzero `ξ ∈ K^ι`, when
`|det x| = 1`. Put `c = x⁻¹ γ x z` and `u = x⁻¹ ξ`. The matrix with columns `c ^ j u`, for `j < n`,
is `x⁻¹` times the matrix with columns `γ ^ j ξ`, times the diagonal matrix of the powers `z ^ j`.
Since `ξ` is a cyclic vector for `γ`, its determinant is an idele, of norm `|det x|⁻¹ |z| ^ (∑ j)`.
Here `|z| ^ n = |det c|` is bounded below on `C`. So the determinant is not small, and `u` is not
small, as the determinant is continuous in `u` and `c`, and vanishes for `u = 0`.

## Main results

In the namespace `Matrix.GeneralLinearGroup`:

* `exists_mem_nhds_zero_forall_inv_mulVec_mem_eq_zero_of_irreducible_charpoly`:
  the absence of small vectors.
* `exists_isCompact_forall_mem_centerMulRange_mul_of_irreducible_charpoly`:
  the compactness statement.

## References

* R. Godement, *Domaines fondamentaux des groupes arithmétiques*, Séminaire Bourbaki 257 (1963), for
  the use of Mahler's criterion to prove compactness for anisotropic groups.
* J. Arthur, *An introduction to the trace formula*, in: Harmonic analysis, the trace formula, and
  Shimura varieties, Clay Math. Proc. 4 (2005), for the role of the elliptic classes.
-/

public section

open IsDedekindDomain NumberField Matrix Set Topology
open scoped NumberField.AdeleRing NNReal Pointwise

namespace Matrix.GeneralLinearGroup

open TauCeti TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The square matrix with columns `v, A v, A ^ 2 v, …`, in an enumeration of the index type. -/
private noncomputable def iterates {R : Type*} [CommRing R] (A : Matrix ι ι R) (v : ι → R) :
    Matrix ι ι R :=
  .of fun a b ↦ (A ^ (Fintype.equivFin ι b : ℕ) *ᵥ v) a

private theorem det_iterates_ne_zero {A : Matrix ι ι K} (hA : Irreducible A.charpoly) {v : ι → K}
    (hv : v ≠ 0) : (iterates A v).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← linearIndependent_col_iff_isUnit]
  exact (linearIndependent_pow_mulVec_of_irreducible_charpoly hA hv).comp _
    (Fintype.equivFin ι).injective

variable [NumberField K]

/-- The iterates of `x⁻¹ ξ` under `x⁻¹ γ x z` are those of `ξ` under `γ`, transformed by `x⁻¹` and
scaled by the powers of `z`. -/
private theorem iterates_conj (x : GL ι 𝔸[K]) (γ : GL ι K) (z : 𝔸[K]ˣ) (ξ : ι → K) :
    iterates (x⁻¹ * map (algebraMap K 𝔸[K]) γ * x * scalar ι z : GL ι 𝔸[K]).val
      ((↑x⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ)) =
      (↑x⁻¹ : Matrix ι ι 𝔸[K]) * (iterates γ.val ξ).map (algebraMap K 𝔸[K]) *
        diagonal fun b ↦ (z : 𝔸[K]) ^ (Fintype.equivFin ι b : ℕ) := by
  ext a b
  set j := (Fintype.equivFin ι b : ℕ)
  have hcomm : Commute (x⁻¹ * map (algebraMap K 𝔸[K]) γ * x) (scalar ι z) :=
    Subgroup.mem_center_iff.1 (TauCeti.scalar_mem_center z) _
  have hpow : (x⁻¹ * map (algebraMap K 𝔸[K]) γ * x * scalar ι z) ^ j * x⁻¹ =
      scalar ι (z ^ j) * (x⁻¹ * map (algebraMap K 𝔸[K]) (γ ^ j)) := by
    have hconj : (x⁻¹ * map (algebraMap K 𝔸[K]) γ * x) ^ j =
        x⁻¹ * map (algebraMap K 𝔸[K]) γ ^ j * x := by
      simpa using conj_pow (i := j) (a := x⁻¹) (b := map (algebraMap K 𝔸[K]) γ)
    rw [hcomm.mul_pow, (hcomm.pow_pow j j).eq, hconj, map_pow, map_pow, mul_assoc,
      mul_inv_cancel_right]
  have hval := congrArg (fun g : GL ι 𝔸[K] ↦ (g.val *ᵥ (algebraMap K 𝔸[K] ∘ ξ)) a) hpow
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, ← mulVec_mulVec] at hval
  have hmap : (map (algebraMap K 𝔸[K]) (γ ^ j)).val *ᵥ (algebraMap K 𝔸[K] ∘ ξ) =
      algebraMap K 𝔸[K] ∘ (γ.val ^ j *ᵥ ξ) := by
    ext i
    rw [← Units.val_pow_eq_pow_val]
    exact (RingHom.map_mulVec (algebraMap K 𝔸[K]) (γ ^ j).val ξ i).symm
  rw [hmap] at hval
  rw [mul_diagonal, mul_comm]
  refine hval.trans ?_
  have hscalar : (scalar ι (z ^ j)).val = diagonal fun _ : ι ↦ (z : 𝔸[K]) ^ j := by
    rw [coe_scalar, scalar_apply, Units.val_pow_eq_pow_val]
  rw [hscalar, mulVec_diagonal, Matrix.mul_apply]
  -- both sides are now `z ^ j` times the dot product of a row of `x⁻¹` with `γ ^ j ξ`
  rfl

/-- For `γ` with irreducible characteristic polynomial and `ξ ≠ 0`, the determinant of the iterates
of `x⁻¹ ξ` under `x⁻¹ γ x z` is an idele, of norm `|det x|⁻¹ |z| ^ (∑ j)`. -/
private theorem exists_idele_det_iterates (x : GL ι 𝔸[K]) {γ : GL ι K} (z : 𝔸[K]ˣ)
    (hγ : Irreducible γ.val.charpoly) {ξ : ι → K} (hξ : ξ ≠ 0) :
    ∃ u : 𝔸[K]ˣ, (iterates (x⁻¹ * map (algebraMap K 𝔸[K]) γ * x * scalar ι z : GL ι 𝔸[K]).val
        ((↑x⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ))).det = u ∧
      ideleNorm u = (ideleNorm (det x))⁻¹ * ideleNorm z ^ ∑ b : ι, (Fintype.equivFin ι b : ℕ) := by
  let d : 𝔸[K]ˣ := IdeleGroup.unitEmbedding (𝓞 K) K (Units.mk0 _ (det_iterates_ne_zero hγ hξ))
  have hd : ideleNorm d = 1 := ideleNorm_unitEmbedding _
  have hdval : (d : 𝔸[K]) = algebraMap K 𝔸[K] (iterates γ.val ξ).det := rfl
  refine ⟨(det x)⁻¹ * d * z ^ ∑ b : ι, (Fintype.equivFin ι b : ℕ), ?_, ?_⟩
  · rw [iterates_conj, det_mul, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det, Units.val_mul, Units.val_mul, hdval,
      Units.val_pow_eq_pow_val, ← map_inv]
    rfl
  · rw [map_mul, map_mul, map_inv, map_pow, hd, mul_one]

/-- **No small vectors for conjugators of elliptic matrices into a compact set.** For a compact
subset `C` of `GL_ι(𝔸_K)` and a real number `R` there is a neighbourhood `U` of `0` in `𝔸_K^ι` such
that `x⁻¹ ξ ∉ U` for all nonzero `ξ ∈ K^ι` and all `x` with `|det x| ≤ R` for which `x⁻¹ γ x z ∈ C`
for some idele `z` and some `γ ∈ GL_ι(K)` with irreducible characteristic polynomial. -/
theorem exists_mem_nhds_zero_forall_inv_mulVec_mem_eq_zero_of_irreducible_charpoly
    {C : Set (GL ι 𝔸[K])} (hC : IsCompact C) (R : ℝ) :
    ∃ U ∈ 𝓝 (0 : ι → 𝔸[K]), ∀ x : GL ι 𝔸[K], ((ideleNorm (det x) : ℝ≥0) : ℝ) ≤ R →
      ∀ (γ : GL ι K) (z : 𝔸[K]ˣ), Irreducible γ.val.charpoly →
      x⁻¹ * map (algebraMap K 𝔸[K]) γ * x * scalar ι z ∈ C →
      ∀ ξ : ι → K, (↑x⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ) ∈ U → ξ = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨_, Filter.univ_mem, fun _ _ _ _ _ _ ξ _ ↦ Subsingleton.elim ξ 0⟩
  set n := Fintype.card ι
  set N := ∑ b : ι, (Fintype.equivFin ι b : ℕ)
  obtain ⟨m, hm, hmC⟩ := hC.exists_forall_le' (f := fun y ↦ ((ideleNorm (det y) : ℝ≥0) : ℝ))
    (continuous_coe_ideleNorm.comp GeneralLinearGroup.continuous_det).continuousOn (a := 0)
    fun y _ ↦ coe_ideleNorm_pos _
  -- It is convenient to use the `n`-th power of the determinant, as `|z| ^ n` is bounded below.
  obtain ⟨W, hW, hWδ⟩ := Filter.mem_comap.1 (tendsto_coe_ideleNorm_comap_nhds_zero (K := K)
    (Iio_mem_nhds (show (0 : ℝ) < ((max R 1)⁻¹) ^ n * m ^ N by positivity)))
  refine ⟨{u | ∀ c ∈ C, (iterates c.val u).det ^ n ∈ W},
    hC.eventually_forall_of_forall_eventually fun c _ ↦ ?_, fun x hx γ z hγ hc ξ hξ ↦ ?_⟩
  · have hcont : Continuous fun p : (ι → 𝔸[K]) × GL ι 𝔸[K] ↦ (iterates p.2.val p.1).det ^ n := by
      refine .pow (.matrix_det (continuous_matrix fun a b ↦ ?_)) n
      exact continuous_pi_iff.1 (((Units.continuous_val.comp continuous_snd).pow _).matrix_mulVec
        continuous_fst) a
    refine hcont.continuousAt.preimage_mem_nhds ?_
    have h0 : iterates c.val (0 : ι → 𝔸[K]) = 0 := by ext; simp [iterates]
    simpa [h0, det_zero, n] using hW
  · by_contra hξ0
    obtain ⟨u, hu, hnorm⟩ := exists_idele_det_iterates x z hγ hξ0
    have hlt : ((ideleNorm (u ^ n) : ℝ≥0) : ℝ) < ((max R 1)⁻¹) ^ n * m ^ N :=
      hWδ (show ((u ^ n : 𝔸[K]ˣ) : 𝔸[K]) ∈ W by
        rw [Units.val_pow_eq_pow_val, ← hu]; exact hξ _ hc)
    have hz : ideleNorm (det (x⁻¹ * map (algebraMap K 𝔸[K]) γ * x * scalar ι z)) =
        ideleNorm z ^ n := by
      simp [map_mul, map_inv, n]
    have hzn := hmC _ hc
    rw [hz, Units.val_pow_eq_pow_val, NNReal.coe_pow] at hzn
    refine hlt.not_ge ?_
    rw [map_pow, hnorm, mul_pow, pow_right_comm, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_pow, NNReal.coe_pow, NNReal.coe_inv]
    gcongr
    · exact coe_ideleNorm_pos _
    · exact hx.trans (le_max_left _ _)

/-- **Conjugators of elliptic matrices into a compact set are compact modulo `𝔸ˣ GL_ι(K)`.** For a
compact subset `C` of `GL_ι(𝔸_K)` there is a compact set `D` such that `x ∈ 𝔸ˣ GL_ι(K) D` whenever
`x⁻¹ γ x z ∈ C` for some idele `z` and some `γ ∈ GL_ι(K)` with irreducible characteristic
polynomial. -/
theorem exists_isCompact_forall_mem_centerMulRange_mul_of_irreducible_charpoly
    {C : Set (GL ι 𝔸[K])} (hC : IsCompact C) :
    ∃ D : Set (GL ι 𝔸[K]), IsCompact D ∧ ∀ (x : GL ι 𝔸[K]) (γ : GL ι K) (z : 𝔸[K]ˣ),
      Irreducible γ.val.charpoly → x⁻¹ * map (algebraMap K 𝔸[K]) γ * x * scalar ι z ∈ C →
      x ∈ (centerMulRange ι K 𝔸[K] : Set (GL ι 𝔸[K])) * D := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨{1}, isCompact_singleton, fun x _ _ _ _ ↦ ⟨1, one_mem _, 1, rfl, Subsingleton.elim _ _⟩⟩
  obtain ⟨U, hU, h0⟩ :=
    exists_mem_nhds_zero_forall_inv_mulVec_mem_eq_zero_of_irreducible_charpoly hC 1
  obtain ⟨D, hD, hmem⟩ := exists_isCompact_forall_mem_range_map_mul hU one_pos
  refine ⟨D, hD, fun x γ z hγ hx ↦ ?_⟩
  -- multiplying `x` by a scalar matrix, we may assume that its determinant has norm one
  set c := ideleNorm (det x) with hc
  obtain ⟨t, ht⟩ := ideleNorm_surjective (K := K)
    (Units.mk0 (c.val ^ (Fintype.card ι : ℝ)⁻¹) (NNReal.rpow_pos c.ne_zero.bot_lt).ne')
  have ht' : ideleNorm t ^ Fintype.card ι = c := by
    rw [ht]; exact Units.ext (NNReal.rpow_inv_natCast_pow _ Fintype.card_ne_zero)
  have hdet : ideleNorm (det ((scalar ι t)⁻¹ * x)) = 1 := by
    simp [map_mul, map_inv, ht', ← hc]
  have hconj : ((scalar ι t)⁻¹ * x)⁻¹ * map (algebraMap K 𝔸[K]) γ * ((scalar ι t)⁻¹ * x) =
      x⁻¹ * map (algebraMap K 𝔸[K]) γ * x := by
    have := Subgroup.mem_center_iff.1 (TauCeti.scalar_mem_center (ι := ι) t)
      (map (algebraMap K 𝔸[K]) γ)
    calc _ = x⁻¹ * (scalar ι t * map (algebraMap K 𝔸[K]) γ) * (scalar ι t)⁻¹ * x := by group
      _ = _ := by rw [← this]; group
  obtain ⟨_, ⟨δ, rfl⟩, d, hd, h⟩ := mem_mul.1 <| hmem ((scalar ι t)⁻¹ * x) (by rw [hdet]; simp)
    (h0 _ (by rw [hdet]; simp) γ z hγ (by rwa [hconj]))
  exact mem_mul.2 ⟨scalar ι t * map (algebraMap K 𝔸[K]) δ,
    mul_mem (scalar_mem_centerMulRange t) (map_mem_centerMulRange δ), d, hd, by
      rw [mul_assoc, h, mul_inv_cancel_left]⟩

end Matrix.GeneralLinearGroup
