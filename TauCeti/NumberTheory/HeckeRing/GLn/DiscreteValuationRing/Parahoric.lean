/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.TwoBlockLabel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule

import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Parahoric representatives for a minuscule double coset

For a discrete valuation ring `R` embedded in a field `K`, let `U = GLₙ(R)` inside `GLₙ(K)`.
The left cosets in `U ηⱼ U`, where `ηⱼ = diag(π 1ⱼ, 1)`, are indexed by the left cosets of the
two-block parahoric in `GLₙ(R)`. A representative `g` of a parahoric coset contributes the
actual matrix `g ηⱼ`. This direction of the cosets is the one used for Hecke operators on
spherical vectors.

The conjugates of `GLₙ(R)` by `ηⱼ` on either side are described by the parahoric subgroup
(`HeckeRing.GLn.minusculeDiag_inv_mul_map_mul_mem_integralGL_iff` and, through the inverse
transpose, `HeckeRing.GLn.minusculeDiag_mul_map_mul_minusculeDiag_inv_mem_integralGL_iff`); so two
integral matrices differing by such a conjugate share a parahoric coset
(`HeckeRing.GLn.mk_eq_mk_of_map_mul_conj_mul_inv_eq_one`).

The edge indexing follows `New.Columns.HeckeEdges.heckeSplit_apply_rep` and the parahoric step of
`New.Columns.HeckeEdges.eq_of_origin_eq_of_mem_parahoric` in
[lsernau/grh-lean, `New/UpperBound/Divisibility/HeckeEdges.lean`][short-proof]. The local
conjugation calculation is `HeckeRing.GLn.map_mem_conjAct_minusculeDiag_iff`.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/HeckeEdges.lean
-/

public section

open DoubleCoset IsLocalRing Matrix TauCeti TauCeti.GeneralLinear
open scoped Pointwise

namespace HeckeRing.GLn

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] {ϖ : R} {π : Kˣ} {n : ℕ}

/-- **The parahoric subgroup is `GLₙ(R) ∩ ηⱼ GLₙ(R) ηⱼ⁻¹`**, stated with
`TauCeti.parahoricSubgroup` in place of the entry conditions of
`HeckeRing.GLn.map_mem_conjAct_minusculeDiag_iff`. -/
theorem map_mem_conjAct_minusculeDiag_iff_mem_parahoricSubgroup (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (j : ℕ) (g : GL (Fin n) R) :
    GeneralLinearGroup.map (algebraMap R K) g ∈
        ConjAct.toConjAct (minusculeDiag π n j) • integralGL R K (Fin n) ↔
      g ∈ parahoricSubgroup (twoBlockLabel j) (maximalIdeal R) := by
  simpa only [mem_parahoricSubgroup, twoBlockLabel_lt_iff, and_imp] using
    map_mem_conjAct_minusculeDiag_iff hϖ hπ j g

/-- For `g ∈ GLₙ(R)` the conjugate `ηⱼ⁻¹ g ηⱼ` is integral exactly when `g` lies in the two-block
parahoric subgroup. -/
theorem minusculeDiag_inv_mul_map_mul_mem_integralGL_iff (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (j : ℕ) (g : GL (Fin n) R) :
    (minusculeDiag π n j)⁻¹ * GeneralLinearGroup.map (algebraMap R K) g * minusculeDiag π n j ∈
        integralGL R K (Fin n) ↔
      g ∈ parahoricSubgroup (twoBlockLabel j) (maximalIdeal R) :=
  Subgroup.mem_conjAct_smul_iff.symm.trans
    (map_mem_conjAct_minusculeDiag_iff_mem_parahoricSubgroup hϖ hπ j g)

/-- **Conjugating by `ηⱼ` the other way round.** For `g ∈ GLₙ(R)` the conjugate `ηⱼ g ηⱼ⁻¹` is
integral exactly when the inverse transpose `(g⁻¹)ᵀ` lies in the two-block parahoric subgroup. -/
theorem minusculeDiag_mul_map_mul_minusculeDiag_inv_mem_integralGL_iff (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (j : ℕ) (g : GL (Fin n) R) :
    minusculeDiag π n j * GeneralLinearGroup.map (algebraMap R K) g * (minusculeDiag π n j)⁻¹ ∈
        integralGL R K (Fin n) ↔
      GeneralLinearGroup.inverseTranspose g ∈
        parahoricSubgroup (twoBlockLabel j) (maximalIdeal R) := by
  have hmap : GeneralLinearGroup.map (algebraMap R K) (GeneralLinearGroup.inverseTranspose g) =
      GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map (algebraMap R K) g) :=
    GeneralLinearGroup.map_inverseTranspose (algebraMap R K) g
  have h : minusculeDiag π n j * GeneralLinearGroup.map (algebraMap R K) g *
      (minusculeDiag π n j)⁻¹ = GeneralLinearGroup.inverseTranspose
        ((minusculeDiag π n j)⁻¹ *
          GeneralLinearGroup.map (algebraMap R K) (GeneralLinearGroup.inverseTranspose g) *
          minusculeDiag π n j) := by
    rw [map_mul, map_mul, map_inv, hmap,
      GeneralLinearGroup.inverseTranspose_inverseTranspose, inverseTranspose_minusculeDiag, inv_inv]
  rw [h, inverseTranspose_mem_integralGL_iff,
    minusculeDiag_inv_mul_map_mul_mem_integralGL_iff hϖ hπ]

/-- **Two integral matrices differing by a conjugate of an integral matrix** lie in the same coset
of the two-block parahoric subgroup: if `a · (ηⱼ v ηⱼ⁻¹) · b⁻¹ = 1` with `a`, `b`, `v` in
`GLₙ(R)`, then `a⁻¹ b = ηⱼ v ηⱼ⁻¹` is parahoric. -/
theorem mk_eq_mk_of_map_mul_conj_mul_inv_eq_one (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (j : ℕ) {a b v : GL (Fin n) R}
    (h : GeneralLinearGroup.map (algebraMap R K) a * (minusculeDiag π n j *
        GeneralLinearGroup.map (algebraMap R K) v * (minusculeDiag π n j)⁻¹) *
      (GeneralLinearGroup.map (algebraMap R K) b)⁻¹ = 1) :
    (QuotientGroup.mk a :
        GL (Fin n) R ⧸ parahoricSubgroup (twoBlockLabel j) (maximalIdeal R)) =
      QuotientGroup.mk b := by
  refine QuotientGroup.eq.mpr
    ((minusculeDiag_inv_mul_map_mul_mem_integralGL_iff hϖ hπ j (a⁻¹ * b)).mp ?_)
  have hab : GeneralLinearGroup.map (algebraMap R K) (a⁻¹ * b) = minusculeDiag π n j *
      GeneralLinearGroup.map (algebraMap R K) v * (minusculeDiag π n j)⁻¹ := by
    rw [_root_.map_mul, map_inv]
    exact inv_mul_eq_iff_eq_mul.mpr (mul_inv_eq_one.mp h).symm
  have hconj : (minusculeDiag π n j)⁻¹ * (minusculeDiag π n j *
      GeneralLinearGroup.map (algebraMap R K) v * (minusculeDiag π n j)⁻¹) * minusculeDiag π n j =
      GeneralLinearGroup.map (algebraMap R K) v := by
    group
  rw [hab, hconj]
  exact MonoidHom.mem_range.mpr ⟨v, rfl⟩

/-- The decomposition quotient of `GLₙ(R) ηⱼ GLₙ(R)` is the quotient of `GLₙ(R)` by the
parahoric whose upper-right `j × (n - j)` block vanishes modulo the maximal ideal. -/
noncomputable def minusculeDecompQuotientEquivParahoric
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (j : ℕ) :
    DecompQuotient (integralGL R K (Fin n)) (integralGL R K (Fin n)) (minusculeDiag π n j) ≃
      GL (Fin n) R ⧸ parahoricSubgroup (twoBlockLabel j) (maximalIdeal R) := by
  let f := GeneralLinearGroup.map (n := Fin n) (algebraMap R K)
  have hf : Function.Injective f := GeneralLinearGroup.map_injective
    (TauCeti.IsDiscreteValuationRing.injective_algebraMap_of_irreducible hϖ hπ)
  let e : GL (Fin n) R ≃* integralGL R K (Fin n) := MonoidHom.ofInjective hf
  refine (TauCeti.QuotientGroup.congrOfMapEq e ?_).symm
  ext x
  obtain ⟨g, rfl⟩ := e.surjective x
  refine (Subgroup.mem_map_equiv (f := e)).trans ?_
  rw [MulEquiv.symm_apply_apply, Subgroup.mem_subgroupOf, MonoidHom.ofInjective_apply hf]
  exact (map_mem_conjAct_minusculeDiag_iff_mem_parahoricSubgroup hϖ hπ j g).symm

/-- A parahoric class represented by `g` is sent back to the decomposition class of its
entrywise image in the ambient field. -/
@[simp]
theorem minusculeDecompQuotientEquivParahoric_symm_mk
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (j : ℕ) (g : GL (Fin n) R) :
    (minusculeDecompQuotientEquivParahoric (n := n) hϖ hπ j).symm (QuotientGroup.mk g) =
      QuotientGroup.mk ((GeneralLinearGroup.map (algebraMap R K)).rangeRestrict g) := by
  rw [minusculeDecompQuotientEquivParahoric, Equiv.symm_symm,
    TauCeti.QuotientGroup.congrOfMapEq_mk]
  exact congrArg QuotientGroup.mk (Subtype.ext (MonoidHom.ofInjective_apply _))

/-- The decomposition class of an integral matrix `g` maps to the parahoric class of `g`. -/
@[simp]
theorem minusculeDecompQuotientEquivParahoric_mk
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (j : ℕ) (g : GL (Fin n) R) :
    minusculeDecompQuotientEquivParahoric (n := n) hϖ hπ j
      (QuotientGroup.mk ((GeneralLinearGroup.map (algebraMap R K)).rangeRestrict g)) =
        QuotientGroup.mk g :=
  (Equiv.eq_symm_apply _).1
    (minusculeDecompQuotientEquivParahoric_symm_mk hϖ hπ j g).symm

/-- Any choice of representatives of the two-block parahoric, multiplied on the right by `ηⱼ`,
represents each left coset in `GLₙ(R) ηⱼ GLₙ(R)` exactly once. -/
theorem isCosetSystem_minusculeDiag_of_parahoric
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) {j : ℕ}
    {reps : (GL (Fin n) R ⧸ parahoricSubgroup (twoBlockLabel j) (maximalIdeal R)) → GL (Fin n) R}
    (hreps : ∀ q, QuotientGroup.mk (reps q) = q) :
    Subgroup.IsCosetSystem (integralGL R K (Fin n)) (integralGL R K (Fin n))
      (minusculeDiag π n j)
      (fun q ↦ GeneralLinearGroup.map (algebraMap R K) (reps q) * minusculeDiag π n j) := by
  let U := integralGL R K (Fin n)
  let d := minusculeDiag π n j
  let e := minusculeDecompQuotientEquivParahoric (n := n) hϖ hπ j
  let s : DecompQuotient U U d → U := fun q ↦
    (GeneralLinearGroup.map (algebraMap R K)).rangeRestrict (reps (e q))
  have hs (q : DecompQuotient U U d) : QuotientGroup.mk (s q) = q := by
    dsimp only [s]
    rw [← minusculeDecompQuotientEquivParahoric_symm_mk, hreps]
    exact e.symm_apply_apply q
  -- Reindex back to parahoric classes, writing the composition as a pointwise function.
  have h : Subgroup.IsCosetSystem U U d (fun q ↦ (s (e.symm q) : GL (Fin n) K) * d) :=
    (Subgroup.isCosetSystem_mul_of_section hs).comp_equiv e.symm
  simpa only [s, Equiv.apply_symm_apply, MonoidHom.coe_rangeRestrict] using h

end HeckeRing.GLn
