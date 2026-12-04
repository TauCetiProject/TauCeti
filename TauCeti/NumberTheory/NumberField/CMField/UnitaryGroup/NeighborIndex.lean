/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Neighbor
import TauCeti.LinearAlgebra.Matrix.CokernelIndex
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Lattice

/-!
# One neighbour step lowers the index of the standard lattice

Let `E` be a CM field, `L = Ôⁱ` the standard lattice
(`NumberField.FiniteAdeleRing.piIntegralAdeles`) in the finite adeles `𝔸_fⁱ`, and
`γ ∈ G_f` an element of the finite adelic unitary group
(`TauCeti.finiteAdelicUnitaryGroup`). The *lattice index* of `γ` is
`[L : L ∩ γ⁻¹L]`, expressed here as the relative index
(`TauCeti.finiteAdelicUnitaryGroup.relIndexLattice`) of the preimage of `L` under
`γ` in `L`.

The main result is the neighbour index-drop inequality: if `z ∈ L`, if `γ z` is
a neighbour vector at a finite place `w`, and if `ρ ∈ G_f` maps the neighbour of
`γ z` into `L` (`TauCeti.finiteAdelicUnitaryGroup.MapsNeighbor`), then one
neighbour step lowers the index by at least the norm `q_w` of the place:
`q_w · [L : L ∩ (ργ)⁻¹L] ≤ [L : L ∩ γ⁻¹L]`
(`TauCeti.finiteAdelicUnitaryGroup.absNorm_mul_relIndexLattice_le`). The proof
counts cosets: the `q_w` multiples of `z` by representatives of the residue
field `k_w` at `w` lie in `L ∩ (ργ)⁻¹L` and are pairwise distinct modulo
`L ∩ γ⁻¹L`.

## Attribution

Adapted from `New.SiegelWeil.q_mul_norm_finMultiplier_mul_sq_le` in
`src/Lib/SiegelWeil/NeighbourLattices.lean` of [ShortProof]
(https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026
Anthropic, PBC): the coset-counting argument, the use of residue-field
representatives and the tower law for relative indices follow that proof, with
`|Δ_f(g)|²` replaced throughout by the relative index
`[L : L ∩ g⁻¹L]`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- The **lattice index** `[L : L ∩ g⁻¹L]` of an element `g` of the finite adelic
unitary group, where `L = Ôⁱ` is the standard lattice
(`NumberField.FiniteAdeleRing.piIntegralAdeles`): the relative index in `L` of
the preimage of `L` under the action of `g`. -/
def relIndexLattice (g : finiteAdelicUnitaryGroup E ι) : ℕ :=
  ((FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).comap
    (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom)).relIndex
    (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι)

/-- The lattice index of `g` is the relative index in `L` of the preimage of
`L` under `g`. -/
theorem relIndexLattice_def (g : finiteAdelicUnitaryGroup E ι) :
    relIndexLattice g =
      ((FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).comap
        (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom)).relIndex
        (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι) := by
  rfl

/-- The lattice index of the identity is `1`: its preimage of `L` is `L`
itself. -/
@[simp]
theorem relIndexLattice_one : relIndexLattice (1 : finiteAdelicUnitaryGroup E ι) = 1 := by
  have h1 : (((1 : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) = 1 := by
    simp
  rw [relIndexLattice_def, h1]
  convert AddSubgroup.relIndex_self (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι) using 2
  ext x
  simp [AddSubgroup.mem_comap]

/-- A vector lies in the preimage of the standard lattice under `g` exactly when
its image under `g` is integral in every coordinate. -/
theorem mem_comap_piIntegralAdeles {g : finiteAdelicUnitaryGroup E ι} {a : ι → 𝔸ᶠ[E]} :
    a ∈ (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).comap
        (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom) ↔
      ∀ i, (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ a) i ∈
        FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  simp only [AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply,
    FiniteAdeleRing.mem_piIntegralAdeles]

/-! ### Finiteness of the lattice index -/

/-- Some positive integer clears the denominators of every entry of a matrix
over the finite adeles. -/
private theorem exists_natCast_mul_mem (g : finiteAdelicUnitaryGroup E ι) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ i j, (m : 𝔸ᶠ[E]) *
        (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j) ∈
        FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  classical
  choose m hm0 hm using fun i j ↦
    FiniteAdeleRing.exists_natCast_mul_mem_integralAdeles
      (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j)
  refine ⟨∏ p : ι × ι, m p.1 p.2, Finset.prod_ne_zero_iff.2 fun p _ ↦ hm0 p.1 p.2,
    fun i j ↦ ?_⟩
  have hprod : ((∏ p : ι × ι, m p.1 p.2 : ℕ) : 𝔸ᶠ[E]) =
      (m i j : 𝔸ᶠ[E]) * ∏ p ∈ Finset.univ.erase (i, j), (m p.1 p.2 : 𝔸ᶠ[E]) := by
    rw [Nat.cast_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (i, j))]
  rw [hprod, mul_assoc, mul_left_comm]
  exact mul_mem (by
    rw [← Nat.cast_prod]
    exact (FiniteAdeleRing.integralAdeles (𝓞 E) E).natCast_mem _) (hm i j)

/-- The additive subgroup `m • L` of multiples of the standard lattice by a
natural number `m`, as the image of `L` under scalar multiplication by `m`. -/
private def smulSubgroup (m : ℕ) : AddSubgroup (ι → 𝔸ᶠ[E]) :=
  (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).map
    (((m : 𝔸ᶠ[E]) • (LinearMap.id : (ι → 𝔸ᶠ[E]) →ₗ[𝔸ᶠ[E]] (ι → 𝔸ᶠ[E]))).toAddMonoidHom)

omit [IsCMField E] [Fintype ι] [DecidableEq ι] in
private theorem mem_smulSubgroup {m : ℕ} {a : ι → 𝔸ᶠ[E]} :
    a ∈ smulSubgroup (E := E) (ι := ι) m ↔
      ∃ y ∈ FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι, (m : 𝔸ᶠ[E]) • y = a := by
  simp only [smulSubgroup, AddSubgroup.mem_map, LinearMap.toAddMonoidHom_coe,
    LinearMap.smul_apply, LinearMap.id_apply]

/-- The multiples `m • L` lie in `L ∩ g⁻¹L` when `m` clears the denominators of
the entries of `g`. -/
private theorem smulSubgroup_le {g : finiteAdelicUnitaryGroup E ι} {m : ℕ}
    (hm : ∀ i j, (m : 𝔸ᶠ[E]) * (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j) ∈
      FiniteAdeleRing.integralAdeles (𝓞 E) E) :
    smulSubgroup (E := E) (ι := ι) m ≤
      (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).comap
          (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom) ⊓
        FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι := by
  intro a ha
  obtain ⟨y, hy, rfl⟩ := mem_smulSubgroup.1 ha
  have hmÔ : (m : 𝔸ᶠ[E]) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E :=
    (FiniteAdeleRing.integralAdeles (𝓞 E) E).natCast_mem _
  refine AddSubgroup.mem_inf.2 ⟨?_, ?_⟩
  · rw [mem_comap_piIntegralAdeles]
    have hmul : ((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ ((m : 𝔸ᶠ[E]) • y) =
        ((m : 𝔸ᶠ[E]) • ((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E])) *ᵥ y := by
      rw [Matrix.mulVec_smul, Matrix.smul_mulVec]
    rw [hmul]
    intro i
    rw [Matrix.mulVec, dotProduct]
    exact (FiniteAdeleRing.integralAdeles (𝓞 E) E).sum_mem fun j _ ↦
      mul_mem (by simpa [Matrix.smul_apply, smul_eq_mul] using hm i j)
        ((FiniteAdeleRing.mem_piIntegralAdeles.1 hy) j)
  · rw [FiniteAdeleRing.mem_piIntegralAdeles]
    intro i
    rw [Pi.smul_apply, smul_eq_mul]
    exact mul_mem hmÔ ((FiniteAdeleRing.mem_piIntegralAdeles.1 hy) i)

omit [IsCMField E] in
/-- The scalar `(m : 𝔸ᶠ[E])`, for `m ≠ 0`, is a unit of the finite adeles: it is
the image of the nonzero element `(m : E)` of the field. -/
private theorem isUnit_natCast (m : ℕ) (hm : m ≠ 0) : IsUnit (m : 𝔸ᶠ[E]) := by
  have hmE : (m : E) ≠ 0 := Nat.cast_ne_zero.2 hm
  refine ⟨⟨algebraMap E 𝔸ᶠ[E] (m : E), algebraMap E 𝔸ᶠ[E] (m : E)⁻¹, ?_, ?_⟩, ?_⟩
  · rw [← map_mul, mul_inv_cancel₀ hmE, map_one]
  · rw [← map_mul, inv_mul_cancel₀ hmE, map_one]
  · exact map_natCast (algebraMap E 𝔸ᶠ[E]) m

omit [IsCMField E] in
/-- The inverse of `(m : 𝔸ᶠ[E])` in the finite adeles is the image of
`(m : E)⁻¹`: the two scalars multiply to `1` in this order. -/
private theorem algebraMap_inv_mul_natCast (m : ℕ) (hm : m ≠ 0) :
    algebraMap E 𝔸ᶠ[E] (m : E)⁻¹ * (m : 𝔸ᶠ[E]) = 1 := by
  have hmE : (m : E) ≠ 0 := Nat.cast_ne_zero.2 hm
  rw [← map_natCast (algebraMap E 𝔸ᶠ[E]) m, ← map_mul, inv_mul_cancel₀ hmE, map_one]

omit [IsCMField E] in
/-- The inverse of `(m : 𝔸ᶠ[E])` in the finite adeles is the image of
`(m : E)⁻¹`: the two scalars multiply to `1` in this order. -/
private theorem natCast_mul_algebraMap_inv (m : ℕ) (hm : m ≠ 0) :
    (m : 𝔸ᶠ[E]) * algebraMap E 𝔸ᶠ[E] (m : E)⁻¹ = 1 := by
  have hmE : (m : E) ≠ 0 := Nat.cast_ne_zero.2 hm
  rw [← map_natCast (algebraMap E 𝔸ᶠ[E]) m, ← map_mul, mul_inv_cancel₀ hmE, map_one]

omit [IsCMField E] in
/-- The scalar `algebraMap E 𝔸ᶠ[E] (m : E)⁻¹`, for `m ≠ 0`, is a unit of the
finite adeles. -/
private theorem isUnit_algebraMap_inv_natCast (m : ℕ) (hm : m ≠ 0) :
    IsUnit (algebraMap E 𝔸ᶠ[E] (m : E)⁻¹) := by
  have hmE : (m : E) ≠ 0 := Nat.cast_ne_zero.2 hm
  refine ⟨⟨algebraMap E 𝔸ᶠ[E] (m : E)⁻¹, algebraMap E 𝔸ᶠ[E] (m : E), ?_, ?_⟩, rfl⟩
  · rw [← map_mul, inv_mul_cancel₀ hmE, map_one]
  · rw [← map_mul, mul_inv_cancel₀ hmE, map_one]

omit [IsCMField E] in
/-- The additive map of the matrix `algebraMap (m : E)⁻¹ • 1` is scalar
multiplication by that scalar. -/
private theorem invSMul_one_mulVecLin_apply (m : ℕ) (v : ι → 𝔸ᶠ[E]) :
    (((algebraMap E 𝔸ᶠ[E] (m : E)⁻¹ • (1 : Matrix ι ι 𝔸ᶠ[E])).mulVecLin).toAddMonoidHom) v =
      algebraMap E 𝔸ᶠ[E] (m : E)⁻¹ • v := by
  rw [LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply, Matrix.smul_mulVec,
    Matrix.one_mulVec]

omit [IsCMField E] in
/-- The additive map of the matrix `(m : 𝔸ᶠ[E]) • 1` is scalar multiplication
by `(m : 𝔸ᶠ[E])`. -/
private theorem smul_one_mulVecLin_apply (m : ℕ) (v : ι → 𝔸ᶠ[E]) :
    (((m : 𝔸ᶠ[E]) • (1 : Matrix ι ι 𝔸ᶠ[E])).mulVecLin.toAddMonoidHom) v =
      (m : 𝔸ᶠ[E]) • v := by
  rw [LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply, Matrix.smul_mulVec,
    Matrix.one_mulVec]

omit [IsCMField E] in
/-- Multiplying `m • L` by the inverse scalar `algebraMap (m : E)⁻¹` recovers
the standard lattice `L`. -/
private theorem smulSubgroup_map_invSMul (m : ℕ) (hm : m ≠ 0) :
    (smulSubgroup (E := E) (ι := ι) m).map
        (((algebraMap E 𝔸ᶠ[E] (m : E)⁻¹ • (1 : Matrix ι ι 𝔸ᶠ[E])).mulVecLin).toAddMonoidHom) =
      FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι := by
  have hcomp : (((algebraMap E 𝔸ᶠ[E] (m : E)⁻¹ •
        (1 : Matrix ι ι 𝔸ᶠ[E])).mulVecLin).toAddMonoidHom).comp
        (((m : 𝔸ᶠ[E]) • (LinearMap.id : (ι → 𝔸ᶠ[E]) →ₗ[𝔸ᶠ[E]] (ι → 𝔸ᶠ[E]))).toAddMonoidHom) =
      AddMonoidHom.id (ι → 𝔸ᶠ[E]) := by
    ext v
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, invSMul_one_mulVecLin_apply,
      LinearMap.toAddMonoidHom_coe, LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
      algebraMap_inv_mul_natCast m hm, one_smul]
  rw [smulSubgroup, AddSubgroup.map_map, hcomp, AddSubgroup.map_id]

omit [IsCMField E] in
/-- The image of the standard lattice `L` under the inverse scalar
`algebraMap (m : E)⁻¹` is the preimage of `L` under multiplication by `m`. -/
private theorem piIntegralAdeles_map_invSMul (m : ℕ) (hm : m ≠ 0) :
    (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).map
        (((algebraMap E 𝔸ᶠ[E] (m : E)⁻¹ • (1 : Matrix ι ι 𝔸ᶠ[E])).mulVecLin).toAddMonoidHom) =
      (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).comap
        (((m : 𝔸ᶠ[E]) • (1 : Matrix ι ι 𝔸ᶠ[E])).mulVecLin.toAddMonoidHom) := by
  ext v
  simp only [AddSubgroup.mem_map, AddSubgroup.mem_comap, smul_one_mulVecLin_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [invSMul_one_mulVecLin_apply, smul_smul, natCast_mul_algebraMap_inv m hm, one_smul]
    exact hy
  · intro hv
    refine ⟨(m : 𝔸ᶠ[E]) • v, hv, ?_⟩
    rw [invSMul_one_mulVecLin_apply, smul_smul, algebraMap_inv_mul_natCast m hm, one_smul]

omit [IsCMField E] in
/-- The index of `m • L` in `L`, transported along the inclusion `Ôⁱ → 𝔸_fⁱ`,
is the generalised index of `det (m • 1)`: it is the cardinality of the
cokernel of `m • 1` over `Ô`. -/
private theorem relIndex_smulSubgroup (m : ℕ) (hm : m ≠ 0) :
    ((smulSubgroup (E := E) (ι := ι) m).relIndex
      (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι) : ℚ) =
      FiniteAdeleRing.genIndex E (Matrix.det ((m : 𝔸ᶠ[E]) • (1 : Matrix ι ι 𝔸ᶠ[E]))) := by
  classical
  set Ô := FiniteAdeleRing.integralAdeles (𝓞 E) E
  set C : Matrix ι ι Ô := (m : Ô) • 1 with hC
  have hCmap : C.map (algebraMap Ô 𝔸ᶠ[E]) = (m : 𝔸ᶠ[E]) • (1 : Matrix ι ι 𝔸ᶠ[E]) := by
    ext i j
    by_cases h : i = j <;> simp [hC, h, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, map_natCast]
  have hCunit : IsUnit (C.map (algebraMap Ô 𝔸ᶠ[E])).det := by
    rw [hCmap, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (isUnit_natCast (E := E) m hm).pow _
  set ψ : (ι → 𝔸ᶠ[E]) →+ (ι → 𝔸ᶠ[E]) :=
    (((m : 𝔸ᶠ[E]) • (1 : Matrix ι ι 𝔸ᶠ[E])).mulVecLin).toAddMonoidHom
  have hψ_apply (v : ι → 𝔸ᶠ[E]) : ψ v = (m : 𝔸ᶠ[E]) • v :=
    smul_one_mulVecLin_apply (E := E) m v
  have hinv : Function.Injective
      (((algebraMap E 𝔸ᶠ[E] (m : E)⁻¹ • (1 : Matrix ι ι 𝔸ᶠ[E])).mulVecLin).toAddMonoidHom) :=
    Matrix.mulVec_injective_of_isUnit (by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one]
      exact (isUnit_algebraMap_inv_natCast (E := E) m hm).pow _)
  have hstep : (smulSubgroup (E := E) (ι := ι) m).relIndex
        (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι) =
      (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).relIndex
        ((FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).comap ψ) := by
    have h := AddSubgroup.relIndex_map_map_of_injective
      (smulSubgroup (E := E) (ι := ι) m) (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι) hinv
    rw [smulSubgroup_map_invSMul (E := E) m hm, piIntegralAdeles_map_invSMul (E := E) m hm] at h
    exact h.symm
  rw [hstep]
  have hcomap : (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).comap ψ =
      ((LinearMap.range ((Algebra.linearMap Ô 𝔸ᶠ[E]).compLeft ι)).comap
        ((C.map (algebraMap Ô 𝔸ᶠ[E])).mulVecLin.restrictScalars Ô)).toAddSubgroup := by
    ext v
    rw [AddSubgroup.mem_comap, hψ_apply, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
      ← Submodule.mem_toAddSubgroup,
      FiniteAdeleRing.toAddSubgroup_range_compLeft_algebraLinearMap,
      LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, hCmap, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  rw [hcomap, ← FiniteAdeleRing.toAddSubgroup_range_compLeft_algebraLinearMap,
    Matrix.relIndex_comap_mulVecLin_map_eq_cardQuot
      (FaithfulSMul.algebraMap_injective Ô 𝔸ᶠ[E]) hCunit, ← hCmap]
  exact NumberField.FiniteAdeleRing.cardQuot_range_mulVecLin_eq_genIndex_det

/-- **The lattice index is finite.** For every `g ∈ G_f`, the index
`[L : L ∩ g⁻¹L]` is nonzero. -/
theorem relIndexLattice_ne_zero (g : finiteAdelicUnitaryGroup E ι) :
    relIndexLattice g ≠ 0 := by
  obtain ⟨m, hm0, hm⟩ := exists_natCast_mul_mem g
  have hdvd := AddSubgroup.relIndex_dvd_of_le_left
    (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι) (smulSubgroup_le hm)
  have hidx : ((FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).comap
        (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom) ⊓
      FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).relIndex
        (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι) = relIndexLattice g := by
    rw [AddSubgroup.inf_relIndex_right]; rfl
  rw [hidx] at hdvd
  have hne : (smulSubgroup (E := E) (ι := ι) m).relIndex
      (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι) ≠ 0 := by
    have hEq := relIndex_smulSubgroup (E := E) (ι := ι) m hm0
    have hgen : FiniteAdeleRing.genIndex E
        (Matrix.det ((m : 𝔸ᶠ[E]) • (1 : Matrix ι ι 𝔸ᶠ[E]))) ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one, map_pow]
      exact pow_ne_zero _ (fun h ↦ FiniteAdeleRing.genIndex_eq_zero_iff.1 h
        (isUnit_natCast (E := E) m hm0))
    exact fun h ↦ hgen (by rw [← hEq, h, Nat.cast_zero])
  intro h
  rw [h] at hdvd
  exact hne (Nat.eq_zero_of_zero_dvd hdvd)

/-! ### The neighbour index drop -/

omit [DecidableEq ι] in
/-- If the multiples of a neighbour vector `x` at `w` by two local integers are
congruent modulo the standard lattice, the two integers have the same residue
at `w`. -/
private theorem residue_eq_zero_of_single_smul_mem
    {w : HeightOneSpectrum (𝓞 E)} {x : ι → 𝔸ᶠ[E]} (hx : w.IsNeighborVector x)
    {d : w.adicCompletion E} (hd : d ∈ w.adicCompletionIntegers E)
    (h : FiniteAdeleRing.single E w d • x ∈ FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι) :
    IsLocalRing.residue (w.adicCompletionIntegers E) ⟨d, hd⟩ = 0 := by
  obtain ⟨k, hk⟩ := hx.exists_valued_eq
  have hval : Valued.v (((FiniteAdeleRing.single E w d • x) k) w) ≤ 1 :=
    (mem_adicCompletionIntegers _ _ _).1
      ((FiniteAdeleRing.mem_integralAdeles.1
        ((FiniteAdeleRing.mem_piIntegralAdeles.1 h) k)) w)
  have happly : ((FiniteAdeleRing.single E w d • x) k) w = d * x k w := by
    simp [Pi.smul_apply, smul_eq_mul, FiniteAdeleRing.mul_apply]
  rw [happly, Valuation.map_mul, hk] at hval
  have hle : Valued.v d ≤ WithZero.exp (-1 : ℤ) := by
    have h2 : (Valued.v d * WithZero.exp 1) * (WithZero.exp (1 : ℤ))⁻¹ ≤
        1 * (WithZero.exp (1 : ℤ))⁻¹ :=
      mul_le_mul_of_nonneg_right hval (inv_nonneg.2 WithZero.exp_pos.le)
    rwa [mul_assoc, mul_inv_cancel₀ WithZero.exp_ne_zero, mul_one, one_mul,
      WithZero.inv_exp] at h2
  have hd1 : Valued.v d < 1 :=
    hle.trans_lt (WithZero.exp_lt_one_iff.2 (by norm_num))
  rw [IsLocalRing.residue_eq_zero_iff]
  exact (Valuation.mem_maximalIdeal_iff _ _).2 hd1

/-- If `ρ` maps the neighbour of `γ z` into `L`, then `L ∩ γ⁻¹L ⊆ L ∩ (ργ)⁻¹L`:
the neighbour condition on `γ z` transports along `ρ`. -/
private theorem comap_inf_le_of_mapsNeighbor {γ ρ : finiteAdelicUnitaryGroup E ι}
    {z : ι → 𝔸ᶠ[E]} (hz : z ∈ FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι)
    (hρ : MapsNeighbor ρ (((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z)) :
    (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).comap
        (((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom) ⊓
      FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι ≤
    (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).comap
        ((((ρ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *
          ((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E])).mulVecLin.toAddMonoidHom) ⊓
      FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι := by
  intro a ha
  obtain ⟨hγa, haL⟩ := AddSubgroup.mem_inf.1 ha
  refine AddSubgroup.mem_inf.2 ⟨?_, haL⟩
  rw [AddSubgroup.mem_comap] at hγa ⊢
  simp only [LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply] at hγa ⊢
  rw [FiniteAdeleRing.mem_piIntegralAdeles] at hγa ⊢
  intro i
  rw [← Matrix.mulVec_mulVec]
  refine hρ.mulVec_mem_of_star_dotProduct_mem _ hγa ?_ i
  rw [Matrix.star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup
    (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp γ.property) z a]
  exact TauCeti.dotProduct_mem
    (forall_star_apply_mem_integralAdeles_iff.2 (FiniteAdeleRing.mem_piIntegralAdeles.1 hz))
    (FiniteAdeleRing.mem_piIntegralAdeles.1 haL)

/-- The residue representatives `single w (σ a) • z` lie in `L ∩ (ργ)⁻¹L`:
they are integral multiples of `z`, and `ρ` maps the neighbour of `γ z` into
`L`. -/
private theorem single_smul_mem_comap_inf {w : HeightOneSpectrum (𝓞 E)}
    {γ ρ : finiteAdelicUnitaryGroup E ι} {z : ι → 𝔸ᶠ[E]}
    (hz : z ∈ FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι)
    (hρ : MapsNeighbor ρ (((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z))
    (σ : IsLocalRing.ResidueField (w.adicCompletionIntegers E) → w.adicCompletionIntegers E)
    (a : IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :
    FiniteAdeleRing.single E w ((σ a : w.adicCompletionIntegers E) : w.adicCompletion E) • z ∈
      (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).comap
          ((((ρ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *
            ((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E])).mulVecLin.toAddMonoidHom) ⊓
        FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι := by
  have hcÔ : FiniteAdeleRing.single E w
        ((σ a : w.adicCompletionIntegers E) : w.adicCompletion E) ∈
      FiniteAdeleRing.integralAdeles (𝓞 E) E :=
    FiniteAdeleRing.single_mem_integralAdeles w (SetLike.coe_mem (σ a))
  refine AddSubgroup.mem_inf.2 ⟨?_, ?_⟩
  · rw [AddSubgroup.mem_comap]
    simp only [LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply, Matrix.mulVec_smul]
    rw [FiniteAdeleRing.mem_piIntegralAdeles]
    intro i
    rw [← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul]
    exact mul_mem hcÔ (hρ.mulVec_mem i)
  · rw [FiniteAdeleRing.mem_piIntegralAdeles]
    intro i
    rw [Pi.smul_apply, smul_eq_mul]
    exact mul_mem hcÔ ((FiniteAdeleRing.mem_piIntegralAdeles.1 hz) i)

/-- Two residue representatives whose difference lies in `L ∩ γ⁻¹L` have the
same residue: their difference is a multiple of the neighbour vector `γ z` by
a local integer, which forces the residue of that integer to vanish. -/
private theorem residue_eq_of_sub_mem_comap_inf {w : HeightOneSpectrum (𝓞 E)}
    {γ : finiteAdelicUnitaryGroup E ι} {z : ι → 𝔸ᶠ[E]}
    (hx : w.IsNeighborVector (((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z))
    {σ : IsLocalRing.ResidueField (w.adicCompletionIntegers E) → w.adicCompletionIntegers E}
    (hσ : Function.RightInverse σ (IsLocalRing.residue (w.adicCompletionIntegers E)))
    {a a' : IsLocalRing.ResidueField (w.adicCompletionIntegers E)}
    (h : -(FiniteAdeleRing.single E w
          ((σ a : w.adicCompletionIntegers E) : w.adicCompletion E) • z) +
        FiniteAdeleRing.single E w
          ((σ a' : w.adicCompletionIntegers E) : w.adicCompletion E) • z ∈
      (FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι).comap
          (((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom) ⊓
        FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι) : a = a' := by
  obtain ⟨hγdiff, -⟩ := AddSubgroup.mem_inf.1 h
  rw [AddSubgroup.mem_comap] at hγdiff
  simp only [LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply] at hγdiff
  have h_smul : (FiniteAdeleRing.single E w
        ((σ a' : w.adicCompletionIntegers E) : w.adicCompletion E) -
        FiniteAdeleRing.single E w
          ((σ a : w.adicCompletionIntegers E) : w.adicCompletion E)) •
        (((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z) ∈
      FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι := by
    have h1 : ((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ
          (-(FiniteAdeleRing.single E w
              ((σ a : w.adicCompletionIntegers E) : w.adicCompletion E) • z) +
            FiniteAdeleRing.single E w
              ((σ a' : w.adicCompletionIntegers E) : w.adicCompletion E) • z) =
        (FiniteAdeleRing.single E w
            ((σ a' : w.adicCompletionIntegers E) : w.adicCompletion E) -
          FiniteAdeleRing.single E w
            ((σ a : w.adicCompletionIntegers E) : w.adicCompletion E)) •
          (((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_smul,
        sub_smul, sub_eq_add_neg, add_comm]
    rwa [h1] at hγdiff
  have h_smul' : FiniteAdeleRing.single E w
        (((σ a' : w.adicCompletionIntegers E) : w.adicCompletion E) -
          ((σ a : w.adicCompletionIntegers E) : w.adicCompletion E)) •
        (((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z) ∈
      FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι := by
    rwa [← map_sub (FiniteAdeleRing.single E w)] at h_smul
  have hres := residue_eq_zero_of_single_smul_mem hx (sub_mem (SetLike.coe_mem (σ a'))
    (SetLike.coe_mem (σ a))) h_smul'
  have hsub : (⟨((σ a' : w.adicCompletionIntegers E) : w.adicCompletion E) -
      ((σ a : w.adicCompletionIntegers E) : w.adicCompletion E),
      sub_mem (SetLike.coe_mem (σ a')) (SetLike.coe_mem (σ a))⟩ :
      w.adicCompletionIntegers E) = σ a' - σ a := by
    ext
    simp
  rw [hsub, map_sub, hσ, hσ, sub_eq_zero] at hres
  exact hres.symm

/-- **One neighbour step lowers the index.** Let `z ∈ L`, let
`γ z` be a neighbour vector at a finite place `w`, and let `ρ ∈ G_f` map the
neighbour of `γ z` into `L`. Then
`q_w · [L : L ∩ (ργ)⁻¹L] ≤ [L : L ∩ γ⁻¹L]`, where `q_w` is the absolute norm
of `w`, the order of its residue field. -/
theorem absNorm_mul_relIndexLattice_le {w : HeightOneSpectrum (𝓞 E)}
    {γ ρ : finiteAdelicUnitaryGroup E ι} {z : ι → 𝔸ᶠ[E]}
    (hz : z ∈ FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι)
    (hx : w.IsNeighborVector (((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z))
    (hρ : MapsNeighbor ρ (((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z)) :
    w.asIdeal.absNorm * relIndexLattice (ρ * γ) ≤ relIndexLattice γ := by
  classical
  set L := FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι
  set Aγ : Matrix ι ι 𝔸ᶠ[E] := ((γ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) with hAγ
  set Aρ : Matrix ι ι 𝔸ᶠ[E] := ((ρ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) with hAρ
  set H : AddSubgroup (ι → 𝔸ᶠ[E]) := L.comap Aγ.mulVecLin.toAddMonoidHom ⊓ L with hH
  set K : AddSubgroup (ι → 𝔸ᶠ[E]) := L.comap (Aρ * Aγ).mulVecLin.toAddMonoidHom ⊓ L with hK
  have hAργ : (((ρ * γ : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) =
      Aρ * Aγ := by
    rw [hAρ, hAγ, Subgroup.coe_mul, Units.val_mul]
  have hHrel : H.relIndex L = relIndexLattice γ := by
    rw [hH, AddSubgroup.inf_relIndex_right]; rfl
  have hKrel : K.relIndex L = relIndexLattice (ρ * γ) := by
    have h1 : K.relIndex L = (L.comap
        (((ρ * γ : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) :
          Matrix ι ι 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).relIndex L := by
      rw [hK, AddSubgroup.inf_relIndex_right, hAργ]
    rw [h1]; rfl
  have h_le : H ≤ K := comap_inf_le_of_mapsNeighbor (E := E) hz hρ
  have h_tower : H.relIndex K * K.relIndex L = H.relIndex L :=
    AddSubgroup.relIndex_mul_relIndex H K L h_le inf_le_right
  have h_fin : Finite (K ⧸ H.addSubgroupOf K) :=
    Nat.finite_of_card_ne_zero (left_ne_zero_of_mul (h_tower.trans_ne (by
      rw [hHrel]; exact relIndexLattice_ne_zero γ)))
  obtain ⟨σ, hσ⟩ := (IsLocalRing.residue_surjective
    (R := w.adicCompletionIntegers E)).hasRightInverse
  have h_mem (a : IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :
      FiniteAdeleRing.single E w ((σ a : w.adicCompletionIntegers E) : w.adicCompletion E) • z ∈
        K := single_smul_mem_comap_inf (E := E) hz hρ σ a
  have := h_fin
  let classOf (a : IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :
      K ⧸ H.addSubgroupOf K :=
    QuotientAddGroup.mk ⟨FiniteAdeleRing.single E w
      ((σ a : w.adicCompletionIntegers E) : w.adicCompletion E) • z, h_mem a⟩
  have h_inj : Function.Injective classOf := by
    intro a a' h_eq
    exact residue_eq_of_sub_mem_comap_inf (E := E) hx hσ
      (AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq.1 h_eq))
  have h_card : w.asIdeal.absNorm ≤ H.relIndex K := by
    rw [← w.natCard_residueField_adicCompletionIntegers_eq_absNorm (K := E)]
    exact Nat.card_le_card_of_injective classOf h_inj
  rw [← hHrel, ← hKrel, ← h_tower]
  exact Nat.mul_le_mul_right _ h_card

end TauCeti.finiteAdelicUnitaryGroup
