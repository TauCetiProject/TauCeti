/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.LinearAlgebra.Projectivization.PSL.Stabilizer
-- Non-public: `AddMonoidHom.map_ofMul_conj` says that characters are invariant under conjugation.
import TauCeti.Algebra.Group.TypeTags.Hom
-- Non-public: `Projectivization.instIsPretransitiveGL` provides some `σ` with `σ ∞ = c`.
import TauCeti.LinearAlgebra.Projectivization.MultipleTransitivity
-- Non-public: `TauCeti.GL2Borel.stabilizer_mk_infty` identifies the stabilizer of `∞` with the
-- Borel subgroup.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjectiveLine

/-!
# The diagonal of a cusp stabilizer and its ratio

Let `K` be a field, `Γ ≤ GL₂(K)` a subgroup and `c` a point of `ℙ¹(K)`, with stabilizer `Γ_c` in
`Γ`. For `σ ∈ GL₂(K)` with `σ ∞ = c` and `γ ∈ Γ_c`, the matrix `σ⁻¹ γ σ` fixes `∞`, so it is upper
triangular, `!![a, b; 0, d]`. Its diagonal `(a, d)` does not depend on `σ`: another choice is `σ g`
with `g` upper triangular, and conjugating by `g` does not change the diagonal. Intrinsically, `a`
is the eigenvalue of `γ` on the line `c` and `d` its eigenvalue on `K² / c`. This gives a
homomorphism `Subgroup.cuspDiag Γ c : Γ_c →* Kˣ × Kˣ` whose kernel is the group of translations of
`Γ` at `c`, so that `Γ_c` modulo its translations embeds in `Kˣ × Kˣ`.

The **diagonal ratio** `Subgroup.cuspDiagRatio Γ c γ = a / d` measures how `γ` rotates the
translations at `c`: conjugation by `γ` sends the translation `σ !![1, b; 0, 1] σ⁻¹` to
`σ !![1, (a / d) b; 0, 1] σ⁻¹`. Its kernel consists of the scalar multiples of translations, the
elements with `tr(γ)² = 4 det γ`; modulo scalars, `Γ_c` is thus an extension of the image of
`cuspDiagRatio Γ c` by a group of translations. When `K` is an imaginary quadratic field, `Γ`
acts on hyperbolic three-space and `a, d` are units, an element of ratio `u` acts on the
horospheres at `c` as the rotation `x ↦ u x` followed by a translation.

A nontrivial ratio kills characters: if the translations have finite index in `Γ_c` and some
`γ₀ ∈ Γ_c` has ratio `u ≠ 1`, then every homomorphism `φ` from `Γ_c` to a torsion-free commutative
group vanishes. Indeed `u` then has finite order `n`, so `1 + u + ⋯ + u^(n-1) = 0`, and the
conjugates of a translation `t` by `1, γ₀, …, γ₀^(n-1)` multiply to `1`, which gives `n φ(t) = 0`;
every element of `Γ_c` has a power that is a translation. For Bianchi groups this says that the
first cohomology of a cusp stabilizer with complex coefficients vanishes at every rotating cusp,
so that only the cusps whose stabilizer consists of translations up to scalars contribute to the
Eisenstein part of `H¹`.

## Main definitions

* `Subgroup.cuspDiag Γ c`: the diagonal `(a, d)` of `σ⁻¹ γ σ`, for `γ ∈ Γ_c` and any `σ ∞ = c`.
* `Subgroup.cuspDiagRatio Γ c`: the diagonal ratio `a / d`.

## Main results

* `Subgroup.cuspDiag_fst_val` and `Subgroup.cuspDiag_snd_val`: the diagonal computed from any `σ`
  with `σ ∞ = c`.
* `Subgroup.ker_cuspDiag`: the kernel of the diagonal is the group of translations at `c`.
* `Subgroup.relIndex_eq_natCard_range_cuspDiag`: the index of the translations in `Γ_c` is the
  order of the image of the diagonal.
* `Subgroup.range_cuspDiagRatio_eq_of_range_cuspDiag_eq`: if the diagonal takes exactly the
  values in `H × H`, the diagonal ratio takes exactly the values in `H`.
* `Subgroup.upperRightHom_conj_of_mem_stabilizer`: conjugation by `γ ∈ Γ_c` multiplies
  translation parameters at `c` by the diagonal ratio of `γ`.
* `Subgroup.cuspDiagRatio_eq_one_iff_discr_eq_zero` and
  `Subgroup.cuspDiagRatio_eq_one_iff_exists_scalar`: the diagonal ratio of `γ` is `1` iff
  `tr(γ)² = 4 det γ`, iff `γ` is a scalar multiple of a translation at `c`.
* `Subgroup.apply_eq_zero_of_cuspDiagRatio_ne_one`: a diagonal ratio `≠ 1` of finite order forces
  every character of `Γ_c` with torsion-free values to vanish on the translations.
* `Subgroup.eq_zero_of_cuspDiagRatio_ne_one`: if the translations have finite index in `Γ_c`
  and the diagonal ratio is nontrivial, every character of `Γ_c` with torsion-free values vanishes.

## References

* J. Elstrodt, F. Grunewald, J. Mennicke, *Groups acting on hyperbolic space*, Springer, 1998,
  Chapter 7, §2.
* M. H. Sengun, *Arithmetic aspects of Bianchi groups*, in *Computations with Modular Forms*,
  Contrib. Math. Comput. Sci. 6, Springer, 2014, §3.
-/

public section

open Matrix MulAction Projectivization TauCeti
open scoped LinearAlgebra.Projectivization
open Matrix.SpecialLinearGroup (lineStab toGL)
open Matrix.GeneralLinearGroup (upperRightHom)

namespace Subgroup

variable {K : Type*} [Field K] (Γ : Subgroup (GL (Fin 2) K)) (c : ℙ K (Fin 2 → K))

/-- For `σ ∞ = c`, conjugation by `σ⁻¹` carries the stabilizer of `c` in `Γ` into the Borel
subgroup. -/
private noncomputable def conjBorel (σ : GL (Fin 2) K)
    (hσ : σ • Projectivization.mk K ![(1 : K), 0] (by simp) = c) : stabilizer Γ c →* GL2Borel K :=
  ((MulAut.conj σ⁻¹).toMonoidHom.comp (Γ.subtype.comp (stabilizer Γ c).subtype)).codRestrict
    (GL2Borel K) fun γ ↦ by
      have hγ : ((γ : Γ) : GL (Fin 2) K) • c = c := mem_stabilizer_iff.mp γ.property
      rw [← GL2Borel.stabilizer_mk_infty, mem_stabilizer_iff]
      simp [mul_smul, hσ, hγ, inv_smul_eq_iff]

private theorem coe_conjBorel (σ : GL (Fin 2) K)
    (hσ : σ • Projectivization.mk K ![(1 : K), 0] (by simp) = c) (γ : stabilizer Γ c) :
    (conjBorel Γ c σ hσ γ : GL (Fin 2) K) = σ⁻¹ * ((γ : Γ) : GL (Fin 2) K) * σ := by
  simp [conjBorel]

/-- The diagonal of `σ⁻¹ γ σ` does not depend on `σ`. -/
private theorem diag_conjBorel_eq {σ τ : GL (Fin 2) K}
    (hσ : σ • Projectivization.mk K ![(1 : K), 0] (by simp) = c)
    (hτ : τ • Projectivization.mk K ![(1 : K), 0] (by simp) = c) (γ : stabilizer Γ c) :
    GL2Borel.diag (conjBorel Γ c τ hτ γ) = GL2Borel.diag (conjBorel Γ c σ hσ γ) := by
  -- `τ = σ g` with `g` fixing `∞`, so `τ⁻¹ γ τ = g⁻¹ (σ⁻¹ γ σ) g` in the Borel subgroup.
  have hg : σ⁻¹ * τ ∈ GL2Borel K := by
    rw [← GL2Borel.stabilizer_mk_infty, mem_stabilizer_iff, mul_smul, hτ, ← hσ, inv_smul_smul]
  have h : conjBorel Γ c τ hτ γ = (⟨_, hg⟩ : GL2Borel K)⁻¹ * conjBorel Γ c σ hσ γ * ⟨_, hg⟩ :=
    Subtype.ext (by simp only [coe_conjBorel, coe_mul, coe_inv]; group)
  rw [h, map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]

/-- The **diagonal of a cusp stabilizer**: for `γ` in the stabilizer `Γ_c` of `c` in `Γ`, the
diagonal `(a, d)` of the upper-triangular matrix `σ⁻¹ γ σ`, for any `σ ∈ GL₂(K)` with `σ ∞ = c`
(`Subgroup.cuspDiag_fst_val`, `Subgroup.cuspDiag_snd_val`). The entry `a` is the eigenvalue of `γ`
on the line `c`, and `d` its eigenvalue on `K² / c`. -/
noncomputable def cuspDiag : stabilizer Γ c →* Kˣ × Kˣ :=
  GL2Borel.diag.comp (conjBorel Γ c _
    (exists_smul_eq (GL (Fin 2) K) (Projectivization.mk K ![(1 : K), 0] (by simp)) c).choose_spec)

variable {Γ c}

/-- The first diagonal entry of a cusp stabilizer element, computed from any `σ` with
`σ ∞ = c`. -/
theorem cuspDiag_fst_val {σ : GL (Fin 2) K}
    (hσ : σ • Projectivization.mk K ![(1 : K), 0] (by simp) = c) (γ : stabilizer Γ c) :
    ((cuspDiag Γ c γ).1 : K) = (σ⁻¹ * ((γ : Γ) : GL (Fin 2) K) * σ : GL (Fin 2) K) 0 0 := by
  rw [cuspDiag, MonoidHom.comp_apply, diag_conjBorel_eq Γ c hσ, GL2Borel.diag_fst_val,
    coe_conjBorel]

/-- The second diagonal entry of a cusp stabilizer element, computed from any `σ` with
`σ ∞ = c`. -/
theorem cuspDiag_snd_val {σ : GL (Fin 2) K}
    (hσ : σ • Projectivization.mk K ![(1 : K), 0] (by simp) = c) (γ : stabilizer Γ c) :
    ((cuspDiag Γ c γ).2 : K) = (σ⁻¹ * ((γ : Γ) : GL (Fin 2) K) * σ : GL (Fin 2) K) 1 1 := by
  rw [cuspDiag, MonoidHom.comp_apply, diag_conjBorel_eq Γ c hσ, GL2Borel.diag_snd_val,
    coe_conjBorel]

/-- The diagonal computed from `σ` is the diagonal of the Borel element `σ⁻¹ γ σ`. -/
private theorem cuspDiag_eq_diag_conjBorel {σ : GL (Fin 2) K}
    (hσ : σ • Projectivization.mk K ![(1 : K), 0] (by simp) = c) (γ : stabilizer Γ c) :
    cuspDiag Γ c γ = GL2Borel.diag (conjBorel Γ c σ hσ γ) := by
  rw [cuspDiag, MonoidHom.comp_apply, diag_conjBorel_eq Γ c hσ]

/-- The two diagonal entries multiply to the determinant. -/
theorem cuspDiag_fst_mul_snd (γ : stabilizer Γ c) :
    (cuspDiag Γ c γ).1 * (cuspDiag Γ c γ).2 = GeneralLinearGroup.det ((γ : Γ) : GL (Fin 2) K) := by
  obtain ⟨σ, hσ⟩ :=
    exists_smul_eq (GL (Fin 2) K) (Projectivization.mk K ![(1 : K), 0] (by simp)) c
  rw [cuspDiag_eq_diag_conjBorel hσ, ← GL2Borel.det_diag, coe_conjBorel]
  simp [mul_comm]

/-- The two diagonal entries add up to the trace. -/
theorem cuspDiag_fst_val_add_snd_val (γ : stabilizer Γ c) :
    ((cuspDiag Γ c γ).1 : K) + (cuspDiag Γ c γ).2 =
      trace (((γ : Γ) : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) := by
  obtain ⟨σ, hσ⟩ :=
    exists_smul_eq (GL (Fin 2) K) (Projectivization.mk K ![(1 : K), 0] (by simp)) c
  rw [cuspDiag_fst_val hσ, cuspDiag_snd_val hσ, ← trace_fin_two, Units.val_mul, Units.val_mul,
    trace_units_conj']

variable (Γ c) in
/-- **The kernel of the diagonal is the group of translations** of `Γ` at `c`. -/
theorem ker_cuspDiag :
    (cuspDiag Γ c).ker =
      (((lineStab c.submodule).map toGL).subgroupOf Γ).subgroupOf (stabilizer Γ c) := by
  obtain ⟨σ, hσ⟩ :=
    exists_smul_eq (GL (Fin 2) K) (Projectivization.mk K ![(1 : K), 0] (by simp)) c
  ext γ
  rw [MonoidHom.mem_ker, cuspDiag_eq_diag_conjBorel hσ, ← MonoidHom.mem_ker,
    GL2Borel.mem_ker_diag_iff, mem_subgroupOf, mem_subgroupOf,
    SpecialLinearGroup.mem_map_toGL_lineStab_iff_exists_conj hσ]
  -- `σ⁻¹ γ σ = !![1, b; 0, 1]` iff `σ !![1, b; 0, 1] σ⁻¹ = γ`.
  refine exists_congr fun b ↦ ?_
  rw [Subtype.ext_iff, GL2Borel.coe_unipotentHom, coe_conjBorel]
  constructor <;> intro h <;> rw [← h] <;> group

variable (Γ c) in
/-- The index of the translations at `c` in the stabilizer `Γ_c` is the order of the image of the
diagonal. -/
theorem relIndex_eq_natCard_range_cuspDiag :
    (((lineStab c.submodule).map toGL).subgroupOf Γ).relIndex (stabilizer Γ c) =
      Nat.card (cuspDiag Γ c).range := by
  rw [relIndex, ← ker_cuspDiag, index_ker]

variable (Γ c) in
/-- The **diagonal ratio** of a cusp stabilizer: for `γ ∈ Γ_c` with `σ⁻¹ γ σ = !![a, b; 0, d]`,
`σ ∞ = c`, the ratio `a / d`. Conjugation by `γ` multiplies the translation parameters at `c` by
it (`Subgroup.upperRightHom_conj_of_mem_stabilizer`), and it is `1` exactly on the scalar
multiples of translations (`Subgroup.cuspDiagRatio_eq_one_iff_exists_scalar`). -/
noncomputable def cuspDiagRatio : stabilizer Γ c →* Kˣ :=
  divMonoidHom.comp (cuspDiag Γ c)

/-- The diagonal ratio is the quotient of the two diagonal entries. -/
theorem cuspDiagRatio_apply (γ : stabilizer Γ c) :
    cuspDiagRatio Γ c γ = (cuspDiag Γ c γ).1 / (cuspDiag Γ c γ).2 :=
  (rfl)

/-- The diagonal ratio computed from any `σ` with `σ ∞ = c`. -/
theorem cuspDiagRatio_val {σ : GL (Fin 2) K}
    (hσ : σ • Projectivization.mk K ![(1 : K), 0] (by simp) = c) (γ : stabilizer Γ c) :
    (cuspDiagRatio Γ c γ : K) = (σ⁻¹ * ((γ : Γ) : GL (Fin 2) K) * σ : GL (Fin 2) K) 0 0 /
      (σ⁻¹ * ((γ : Γ) : GL (Fin 2) K) * σ : GL (Fin 2) K) 1 1 := by
  rw [cuspDiagRatio_apply, Units.val_div_eq_div_val, cuspDiag_fst_val hσ, cuspDiag_snd_val hσ]

/-- Translations have diagonal ratio `1`. -/
theorem cuspDiagRatio_eq_one_of_mem {γ : stabilizer Γ c}
    (hγ : (γ : Γ) ∈ ((lineStab c.submodule).map toGL).subgroupOf Γ) : cuspDiagRatio Γ c γ = 1 := by
  have h : γ ∈ (cuspDiag Γ c).ker := by rw [ker_cuspDiag]; exact hγ
  rw [cuspDiagRatio_apply, MonoidHom.mem_ker.mp h, Prod.fst_one, Prod.snd_one, div_one]

/-- If the diagonal takes exactly the values in `H × H`, the diagonal ratio takes exactly the
values in `H`. -/
theorem range_cuspDiagRatio_eq_of_range_cuspDiag_eq {H : Subgroup Kˣ}
    (h : (cuspDiag Γ c).range = H.prod H) : (cuspDiagRatio Γ c).range = H := by
  rw [cuspDiagRatio, MonoidHom.range_comp, h]
  refine le_antisymm ?_ fun u hu ↦ ⟨(u, 1), ⟨hu, H.one_mem⟩, div_one u⟩
  rintro _ ⟨x, hx, rfl⟩
  exact H.div_mem hx.1 hx.2

/-- **A cusp stabilizer rotates the translations by its diagonal ratio**: for `σ ∞ = c` and
`γ ∈ Γ_c`, `γ (σ !![1, b; 0, 1] σ⁻¹) γ⁻¹ = σ !![1, u b; 0, 1] σ⁻¹` with `u` the diagonal ratio
of `γ`. -/
theorem upperRightHom_conj_of_mem_stabilizer {σ : GL (Fin 2) K}
    (hσ : σ • Projectivization.mk K ![(1 : K), 0] (by simp) = c) (γ : stabilizer Γ c) (b : K) :
    ((γ : Γ) : GL (Fin 2) K) * (σ * upperRightHom b * σ⁻¹) * ((γ : Γ) : GL (Fin 2) K)⁻¹ =
      σ * upperRightHom ((cuspDiagRatio Γ c γ : K) * b) * σ⁻¹ := by
  have hx : (σ⁻¹ * ((γ : Γ) : GL (Fin 2) K) * σ) 1 0 = 0 := by
    rw [← coe_conjBorel Γ c σ hσ γ]
    exact GL2Borel.apply_one_zero _
  rw [cuspDiagRatio_val hσ, ← GeneralLinearGroup.upperRightHom_conj_of_upperTriangular hx]
  group

/-- **The diagonal ratio is `1` iff `tr(γ)² = 4 det γ`**, that is, iff the characteristic
polynomial of `γ` has a double root. -/
theorem cuspDiagRatio_eq_one_iff_discr_eq_zero (γ : stabilizer Γ c) :
    cuspDiagRatio Γ c γ = 1 ↔
      (((γ : Γ) : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).discr = 0 := by
  rw [discr_fin_two, ← cuspDiag_fst_val_add_snd_val, ← GeneralLinearGroup.val_det_apply,
    ← cuspDiag_fst_mul_snd, cuspDiagRatio_apply, div_eq_one, Units.ext_iff, Units.val_mul]
  set a : K := ((cuspDiag Γ c γ).1 : K)
  set d : K := ((cuspDiag Γ c γ).2 : K)
  rw [show (a + d) ^ 2 - 4 * (a * d) = (a - d) ^ 2 by ring, sq_eq_zero_iff, sub_eq_zero]

/-- **The diagonal ratio is `1` iff `γ` is a scalar multiple of a translation** at `c`. -/
theorem cuspDiagRatio_eq_one_iff_exists_scalar (γ : stabilizer Γ c) :
    cuspDiagRatio Γ c γ = 1 ↔ ∃ z : Kˣ,
      (GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * ((γ : Γ) : GL (Fin 2) K) ∈
        (lineStab c.submodule).map toGL := by
  obtain ⟨σ, hσ⟩ :=
    exists_smul_eq (GL (Fin 2) K) (Projectivization.mk K ![(1 : K), 0] (by simp)) c
  constructor
  · intro h
    have had : (cuspDiag Γ c γ).1 = (cuspDiag Γ c γ).2 := by
      rwa [cuspDiagRatio_apply, div_eq_one] at h
    refine ⟨(cuspDiag Γ c γ).1, ?_⟩
    -- `σ⁻¹ (z⁻¹ γ) σ = z⁻¹ (σ⁻¹ γ σ)` is upper triangular with both diagonal entries `1`.
    have hscalar (u : Kˣ) :
        GL2Borel.diag (⟨_, GL2Borel.scalar_mem K u⟩ : GL2Borel K) = (u, u) := by
      ext <;> simp
    let y : GL2Borel K := ⟨_, GL2Borel.scalar_mem K (cuspDiag Γ c γ).1⁻¹⟩ * conjBorel Γ c σ hσ γ
    have hy : y ∈ (GL2Borel.diag (R := K)).ker := by
      rw [MonoidHom.mem_ker, map_mul, hscalar, ← cuspDiag_eq_diag_conjBorel hσ]
      ext
      · simp
      · simp [had]
    obtain ⟨b, hb⟩ := (GL2Borel.mem_ker_diag_iff y).mp hy
    rw [SpecialLinearGroup.mem_map_toGL_lineStab_iff_exists_conj hσ]
    refine ⟨b, ?_⟩
    have hb' := congrArg (fun g : GL2Borel K ↦ σ * (g : GL (Fin 2) K) * σ⁻¹) hb
    simp only [y, coe_mul, coe_conjBorel, GL2Borel.coe_unipotentHom] at hb'
    rw [← hb', ← map_inv, ← mul_assoc σ, ← GeneralLinearGroup.scalar_commute]
    group
  · rintro ⟨z, hz⟩
    obtain ⟨b, hb⟩ := (SpecialLinearGroup.mem_map_toGL_lineStab_iff_exists_conj hσ).mp hz
    -- `γ = σ (z !![1, b; 0, 1]) σ⁻¹`, whose discriminant is that of `z !![1, b; 0, 1]`.
    have hγ : ((γ : Γ) : GL (Fin 2) K) =
        σ * (GeneralLinearGroup.scalar (Fin 2) z * upperRightHom b) * σ⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul.mp hb.symm, ← mul_assoc σ, ← GeneralLinearGroup.scalar_commute]
      group
    rw [cuspDiagRatio_eq_one_iff_discr_eq_zero, hγ, Units.val_mul, Units.val_mul,
      coe_units_inv, discr_conj, discr_fin_two]
    simp only [upperRightHom, AddChar.coe_mk, Units.val_mul, GeneralLinearGroup.coe_scalar,
      scalar_apply, trace_fin_two, Fin.isValue, diagonal_mul, of_apply, cons_val', cons_val_zero,
      cons_val_fin_one, mul_one, cons_val_one, det_mul, det_diagonal, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, det_fin_two, mul_zero, sub_zero]
    ring

/-- **A rotation kills the characters on the translations.** If some element of `Γ_c` has diagonal
ratio `u ≠ 1` of finite order, then every homomorphism from `Γ_c` to a torsion-free commutative
monoid vanishes on the translations of `Γ` at `c`: with `u ^ n = 1`, the conjugates of a
translation `t` by `1, γ₀, …, γ₀ ^ (n - 1)` multiply to `1`, since `1 + u + ⋯ + u ^ (n - 1) = 0`. -/
theorem apply_eq_zero_of_cuspDiagRatio_ne_one {M : Type*} [AddCommMonoid M] [IsAddTorsionFree M]
    {γ₀ : stabilizer Γ c} (hγ₀ : cuspDiagRatio Γ c γ₀ ≠ 1)
    (hfin : IsOfFinOrder (cuspDiagRatio Γ c γ₀)) (φ : Additive (stabilizer Γ c) →+ M)
    {t : stabilizer Γ c} (ht : (t : Γ) ∈ ((lineStab c.submodule).map toGL).subgroupOf Γ) :
    φ (Additive.ofMul t) = 0 := by
  set u := cuspDiagRatio Γ c γ₀ with hu_def
  obtain ⟨n, hn, hun⟩ := hfin.exists_pow_eq_one
  have hu : (∑ i ∈ Finset.range n, (u : K) ^ i) = 0 := by
    have h := geom_sum_mul (u : K) n
    rw [← Units.val_pow_eq_pow_val, hun, Units.val_one, sub_self, mul_eq_zero] at h
    exact h.resolve_right (sub_ne_zero.mpr fun h ↦ hγ₀ (Units.ext h))
  obtain ⟨σ, hσ⟩ :=
    exists_smul_eq (GL (Fin 2) K) (Projectivization.mk K ![(1 : K), 0] (by simp)) c
  obtain ⟨b, hb⟩ := (SpecialLinearGroup.mem_map_toGL_lineStab_iff_exists_conj hσ).mp
    (mem_subgroupOf.mp ht)
  -- The product of the conjugates of `t` by `γ₀ ^ i`, `i < m`, is the translation with
  -- parameter `(1 + u + ⋯ + u ^ (m - 1)) b`.
  have key (m : ℕ) : ∃ s : stabilizer Γ c,
      ((s : Γ) : GL (Fin 2) K) = σ * upperRightHom ((∑ i ∈ Finset.range m, (u : K) ^ i) * b) *
        σ⁻¹ ∧ φ (Additive.ofMul s) = m • φ (Additive.ofMul t) := by
    induction m with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨s, hs, hφ⟩ := ih
      refine ⟨s * (γ₀ ^ m * t * (γ₀ ^ m)⁻¹), ?_, ?_⟩
      · have h := upperRightHom_conj_of_mem_stabilizer hσ (γ₀ ^ m) b
        rw [map_pow, ← hu_def, Units.val_pow_eq_pow_val] at h
        simp only [coe_mul, coe_inv, hs, ← hb, h, Finset.sum_range_succ, add_mul,
          AddChar.map_add_eq_mul]
        group
      · rw [ofMul_mul, map_add, hφ, φ.map_ofMul_conj, succ_nsmul]
  obtain ⟨s, hs, hφ⟩ := key n
  rw [hu, zero_mul, AddChar.map_zero_eq_one, mul_one, mul_inv_cancel] at hs
  have hs1 : s = 1 := Subtype.ext (Subtype.ext hs)
  rw [hs1, ofMul_one, map_zero] at hφ
  exact (nsmul_eq_zero_iff_right hn.ne').mp hφ.symm

/-- **A rotation kills the characters of a cusp stabilizer.** If the translations of `Γ` at `c`
have finite index in `Γ_c` and some element of `Γ_c` has diagonal ratio `≠ 1`, then every
homomorphism from `Γ_c` to a torsion-free commutative monoid vanishes. -/
theorem eq_zero_of_cuspDiagRatio_ne_one {M : Type*} [AddCommMonoid M] [IsAddTorsionFree M]
    (hΓ : (((lineStab c.submodule).map toGL).subgroupOf Γ).relIndex (stabilizer Γ c) ≠ 0)
    {γ₀ : stabilizer Γ c} (hγ₀ : cuspDiagRatio Γ c γ₀ ≠ 1)
    (φ : Additive (stabilizer Γ c) →+ M) : φ = 0 := by
  -- Every element of `Γ_c` has a positive power that is a translation, of diagonal ratio `1`.
  have hpow (γ : stabilizer Γ c) : ∃ n, 0 < n ∧
      ((γ ^ n : stabilizer Γ c) : Γ) ∈ ((lineStab c.submodule).map toGL).subgroupOf Γ := by
    obtain ⟨n, hn, -, h⟩ := exists_pow_mem_of_relIndex_ne_zero hΓ γ.property
    exact ⟨n, hn, by simpa using h.1⟩
  have hfin : IsOfFinOrder (cuspDiagRatio Γ c γ₀) := by
    obtain ⟨n, hn, h⟩ := hpow γ₀
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, cuspDiagRatio_eq_one_of_mem h]⟩
  refine AddMonoidHom.ext fun γ ↦ ?_
  obtain ⟨m, hm, hγm⟩ := hpow (Additive.toMul γ)
  rw [zero_apply, ← nsmul_eq_zero_iff_right hm.ne', ← map_nsmul]
  exact apply_eq_zero_of_cuspDiagRatio_ne_one hγ₀ hfin φ hγm

end Subgroup
