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

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Parahoric representatives for a minuscule double coset

For a discrete valuation ring `R` embedded in a field `K`, let `U = GLₙ(R)` inside `GLₙ(K)`.
The left cosets in `U ηⱼ U`, where `ηⱼ = diag(π 1ⱼ, 1)`, are indexed by the left cosets of the
two-block parahoric in `GLₙ(R)`. A representative `g` of a parahoric coset contributes the
actual matrix `g ηⱼ`. This direction of the cosets is the one used for Hecke operators on
spherical vectors.

The edge indexing follows `New.Columns.HeckeEdges.heckeSplit_apply_rep` in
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

/-- The decomposition quotient of `GLₙ(R) ηⱼ GLₙ(R)` is the quotient of `GLₙ(R)` by the
parahoric whose upper-right `j × (n - j)` block vanishes modulo the maximal ideal. -/
noncomputable def minusculeDecompQuotientEquivParahoric
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (j : ℕ) :
    DecompQuotient (integralGL R K (Fin n)) (integralGL R K (Fin n)) (minusculeDiag π n j) ≃
      GL (Fin n) R ⧸ parahoricSubgroup (twoBlockLabel j) (maximalIdeal R) := by
  let f := GeneralLinearGroup.map (n := Fin n) (algebraMap R K)
  have hf : Function.Injective f := GeneralLinearGroup.map_injective
    (TauCeti.IsDiscreteValuationRing.injective_of_map_ne_zero _ hϖ (hπ ▸ π.ne_zero))
  let e : GL (Fin n) R ≃* integralGL R K (Fin n) := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), MonoidHom.rangeRestrict_surjective f⟩
  refine (TauCeti.QuotientGroup.congrOfMapEq e ?_).symm
  ext x
  obtain ⟨g, rfl⟩ := e.surjective x
  refine (Subgroup.mem_map_equiv (f := e)).trans ?_
  -- Forgetting the range subtype of `e` recovers the entrywise inclusion.
  have he : (e g : GL (Fin n) K) = GeneralLinearGroup.map (algebraMap R K) g := rfl
  rw [MulEquiv.symm_apply_apply, Subgroup.mem_subgroupOf, he]
  simpa only [mem_parahoricSubgroup, twoBlockLabel_lt_iff, and_imp] using
    (map_mem_conjAct_minusculeDiag_iff hϖ hπ j g).symm

/-- A parahoric class represented by `g` is sent back to the decomposition class of its
entrywise image in the ambient field. -/
@[simp]
theorem minusculeDecompQuotientEquivParahoric_symm_mk
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (j : ℕ) (g : GL (Fin n) R) :
    (minusculeDecompQuotientEquivParahoric (n := n) hϖ hπ j).symm (QuotientGroup.mk g) =
      QuotientGroup.mk ((GeneralLinearGroup.map (algebraMap R K)).rangeRestrict g) := by
  rw [minusculeDecompQuotientEquivParahoric, Equiv.symm_symm,
    TauCeti.QuotientGroup.congrOfMapEq_mk]
  rfl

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
  refine (Subgroup.isCosetSystem_congr (fun q ↦ ?_)).mpr
    ((Subgroup.isCosetSystem_out_mul U U d).comp_equiv e.symm)
  let y := (GeneralLinearGroup.map (n := Fin n) (algebraMap R K)).rangeRestrict (reps q)
  have hy : (QuotientGroup.mk y : DecompQuotient U U d) = e.symm q := by
    rw [← hreps q, minusculeDecompQuotientEquivParahoric_symm_mk]
  have h := QuotientGroup.eq.mp (hy.trans (QuotientGroup.out_eq' (e.symm q)).symm)
  have hz := conj_mem_of_stabilizer d ⟨y⁻¹ * (e.symm q).out, h⟩
  apply QuotientGroup.eq.mpr
  simpa [y, d, U, Function.comp_apply, mul_assoc] using hz

end HeckeRing.GLn
