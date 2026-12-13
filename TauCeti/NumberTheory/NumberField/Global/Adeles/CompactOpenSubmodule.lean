/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Lattice
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.Topology.Algebra.Module.Quotient

/-!
# Bases of compact open adelic submodules

A compact open integral submodule in a finite power of the finite adeles is the integral
span of an adelic basis. Clearing a common denominator reduces to a finite-index
submodule of the integral coordinate module.
-/

public noncomputable section

open IsDedekindDomain Matrix Module NumberField
open scoped NumberField.AdeleRing

namespace NumberField.FiniteAdeleRing

variable {E : Type*} [Field E] [NumberField E] {ι : Type*} [Finite ι]

local notation "Ô" => IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E

/-- Every compact open `Ô`-submodule of a finite power of the finite adeles is the `Ô`-span of
an adelic basis. -/
theorem exists_basis_span_eq_of_isCompact_of_isOpen {L : Submodule Ô (ι → 𝔸ᶠ[E])}
    (hcompact : IsCompact (L : Set (ι → 𝔸ᶠ[E]))) (hopen : IsOpen (L : Set (ι → 𝔸ᶠ[E]))) :
    ∃ b : Basis ι 𝔸ᶠ[E] (ι → 𝔸ᶠ[E]), Submodule.span Ô (Set.range b) = L := by
  classical
  let := Fintype.ofFinite ι
  have hC : IsCompact (⋃ i : ι, (fun x : ι → 𝔸ᶠ[E] ↦ x i) '' (L : Set (ι → 𝔸ᶠ[E]))) :=
    isCompact_iUnion fun i ↦ hcompact.image (continuous_apply i)
  obtain ⟨d, hd, hden⟩ := FiniteAdeleRing.mul_nonZeroDivisor_mem_integralAdeles_of_isCompact hC
  obtain ⟨u, hu⟩ : IsUnit (algebraMap (𝓞 E) 𝔸ᶠ[E] d) := by
    rw [IsScalarTower.algebraMap_apply (𝓞 E) E 𝔸ᶠ[E]]
    exact ((IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := E) hd).isUnit).map _
  let f : (ι → Ô) →ₗ[Ô] (ι → 𝔸ᶠ[E]) :=
    (↑u⁻¹ : 𝔸ᶠ[E]) • (Algebra.linearMap Ô 𝔸ᶠ[E]).compLeft ι
  have hf (x : ι → Ô) (i : ι) : f x i = (↑u⁻¹ : 𝔸ᶠ[E]) * ↑(x i) := rfl
  let N := L.comap f
  have hcont (i : ι) : Continuous (fun x : ι → Ô ↦ (↑u⁻¹ : 𝔸ᶠ[E]) * ↑(x i)) :=
    continuous_const.mul (continuous_subtypeVal.comp (continuous_apply i))
  have hN : IsOpen (N : Set (ι → Ô)) := hopen.preimage <|
    continuous_pi fun i ↦ (hcont i).congr fun x ↦ (hf x i).symm
  let := Submodule.Quotient.discreteTopology_of_isOpen N hN
  have hquot : IsCompact (Set.univ : Set ((ι → Ô) ⧸ N)) := by
    rw [← Set.image_univ_of_surjective N.mkQ_surjective]
    exact isCompact_univ.image N.continuous_mkQ
  have : Finite ((ι → Ô) ⧸ N) := Set.finite_univ_iff.mp hquot.finite_of_discrete
  obtain ⟨A, hA, huA, -⟩ := exists_range_mulVecLin_eq_and_genIndex_det_eq_cardQuot
    (Submodule.cardQuot_ne_zero N)
  obtain ⟨g, hg⟩ := (Matrix.isUnit_iff_isUnit_det (A.map (algebraMap Ô 𝔸ᶠ[E]))).mpr huA
  let e : (ι → 𝔸ᶠ[E]) ≃ₗ[𝔸ᶠ[E]] (ι → 𝔸ᶠ[E]) :=
    (Matrix.toLin'OfInv (Units.inv_mul g) (Units.mul_inv g)).trans
      (LinearEquiv.smulOfUnit (M := ι → 𝔸ᶠ[E]) u⁻¹)
  have he (v : ι → 𝔸ᶠ[E]) : e v = (↑u⁻¹ : 𝔸ᶠ[E]) • ((g : Matrix ι ι 𝔸ᶠ[E]) *ᵥ v) := rfl
  let b := (Pi.basisFun 𝔸ᶠ[E] ι).map e
  have hb (j : ι) : f (A.col j) = b j := by
    funext i
    simp only [b, Basis.map_apply, Pi.basisFun_apply, he, mulVec_single_one, hg, Pi.smul_apply,
      smul_eq_mul, hf, Matrix.col_apply, Matrix.map_apply, Subalgebra.algebraMap_apply]
  have hsurj : N.map f = L := by
    refine le_antisymm (Submodule.map_comap_le f L) fun x hx ↦ ?_
    let y : ι → Ô := fun i ↦ ⟨x i * ↑u, hu ▸ hden _ (Set.mem_iUnion.2 ⟨i, x, hx, rfl⟩)⟩
    have hy : f y = x := funext fun i ↦ by
      rw [hf]
      simp only [y, mul_left_comm (↑u⁻¹ : 𝔸ᶠ[E]), Units.inv_mul, mul_one]
    exact Submodule.mem_map.mpr ⟨y, Submodule.mem_comap.mpr (hy ▸ hx), hy⟩
  refine ⟨b, ?_⟩
  rw [← hsurj, ← hA, Matrix.range_mulVecLin, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext j
  simp only [Function.comp_apply, hb]

end NumberField.FiniteAdeleRing
