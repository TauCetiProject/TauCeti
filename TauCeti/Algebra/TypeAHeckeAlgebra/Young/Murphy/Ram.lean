/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Cocenter.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.SchurElement
public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy.Cellular
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.HallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Ram
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.Polynomial.Laurent.Detection
import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.CycleBlock
import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Schur
import TauCeti.Algebra.TypeAHeckeAlgebra.Cocenter.BaseChange
import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy.BaseChange
import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy.Seminormal

/-!
# Ram's Frobenius formula for the characters of the type-A Hecke algebras

Let `R` be a commutative ring, `q` a unit of `R` and `Q = q ^ 2`. For a partition `λ` of `n` let
`χ^λ` be the character of the Specht module `S^λ` of the Hecke algebra on `n` strands, the cell
module of Murphy's cellular basis. For a partition `μ` of `n` let `ζ_μ` be the cycle-block element,
the product of the cycle words `ζ_(μᵢ)` on consecutive blocks of strands; these elements span the
cocenter. Ram's formula computes the character table:

`q_μ = ∑_λ χ^λ(ζ_μ) s_λ`, that is, `χ^λ(ζ_μ) = ⟨q_μ, s_λ⟩`

for the Hall inner product, where `q_μ = ∏ᵢ q_(μᵢ)` are Ram's deformed power sums at `Q`. At `Q = 1`
it is Frobenius's formula `p_μ = ∑_λ χ^λ(μ) s_λ`.

Ram states the formula for the irreducible characters at a generic parameter. With the characters
of the Specht modules it holds over every commutative ring and at every unit `q`, roots of unity
included, and this is the form proved here. Where the `Q`-integers `[d]_Q`, `0 < d ≤ n`, are nonzero
in a field, `χ^λ` is the irreducible character of the seminormal module of shape `λ`
(`TauCeti.TypeAHeckeAlgebra.murphyCharacter_eq_seminormalCharacter`).

Both sides are the trace of `ζ_μ` on tensor space against a product density. For real `q > 0` this
trace is `q_μ(p)` on one side, and `∑_λ s_λ(p) χ^λ(ζ_μ)` on the other
(`TauCeti.TypeAHeckeAlgebra.atomicTrace_eq_sum_aeval_schurPoly_mul_seminormalCharacter`). Since the
characters of Murphy's Specht modules are compatible with coefficient change, the difference of the
two sides is the specialization of a polynomial over `ℤ[u, u⁻¹]` that vanishes at every real
`u > 0`, so it is zero. Conversely the formula gives the Schur expansion of the trace on tensor
space over every commutative ring.

## Main definitions

* `TauCeti.TypeAHeckeAlgebra.murphyCharacter q μ`: the character `χ^μ` of the Specht module `S^μ`.

## Main results

* `TauCeti.TypeAHeckeAlgebra.murphyCharacter_map`: the characters are compatible with coefficient
  change.
* `TauCeti.TypeAHeckeAlgebra.murphyCharacter_eq_seminormalCharacter`: on a split semisimple fibre
  they are the seminormal characters.
* `TauCeti.TypeAHeckeAlgebra.ramPsumPart_eq_sum_murphyCharacter_smul_schurPoly`,
  `TauCeti.TypeAHeckeAlgebra.stableRamPsumPart_eq_sum_murphyCharacter_smul_stableSchur`: Ram's
  formula `q_μ = ∑_λ χ^λ(ζ_μ) s_λ`, in every finite alphabet and in the symmetric functions.
* `TauCeti.TypeAHeckeAlgebra.stableHallInner_stableRamPsumPart_stableSchur`: **Ram's formula**
  `⟨q_μ, s_λ⟩ = χ^λ(ζ_μ)`; `TauCeti.TypeAHeckeAlgebra.seminormalCharacter_cycleBlock` is the case of
  the irreducible characters over a field.
* `TauCeti.TypeAHeckeAlgebra.atomicTrace_eq_sum_aeval_schurPoly_mul_murphyCharacter`: the trace of
  `x` on tensor space against the product density of the weights `p` is `∑_λ s_λ(p) χ^λ(x)`.

## References

* A. Ram, *A Frobenius formula for the characters of the Hecke algebras*, Invent. Math. 106
  (1991), 461–488, Theorem 4.14.
* A. Mathas, *Iwahori–Hecke Algebras and Schur Algebras of the Symmetric Group*, University Lecture
  Series 15, AMS (1999), Chapter 3, for Murphy's basis and the Specht modules.
-/

public section

open OrderDual (toDual ofDual)
open scoped TauCeti.PartitionLex

namespace TauCeti.TypeAHeckeAlgebra

open InfiniteTypeAHeckeAlgebra (cycleBlock cycleBlock_mem_stage)

/-! ### The characters of the Specht modules -/

section Character

variable {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ}

/-- **The character `χ^μ` of the Specht module** `S^μ` of the Hecke algebra on `n` strands, the cell
module of Murphy's cellular basis at the partition `μ` of `n`: the trace of the matrices by which
the algebra acts on the tableau basis. -/
noncomputable def murphyCharacter (μ : n.Partition) : TypeAHeckeAlgebra R q n →ₗ[R] R :=
  Matrix.traceLinearMap _ R R ∘ₗ ((murphyCellularBasis q n).cellRep (toDual μ)).toLinearMap

/-- The character `χ^μ` is the trace of the matrix of the action on the tableau basis. -/
theorem murphyCharacter_apply (μ : n.Partition) (x : TypeAHeckeAlgebra R q n) :
    murphyCharacter q μ x = ((murphyCellularBasis q n).cellRep (toDual μ) x).trace :=
  (rfl)

/-- The characters of the Specht modules are trace forms. -/
theorem murphyCharacter_mul_comm (μ : n.Partition) (x y : TypeAHeckeAlgebra R q n) :
    murphyCharacter q μ (x * y) = murphyCharacter q μ (y * x) := by
  rw [murphyCharacter_apply, murphyCharacter_apply, map_mul, map_mul, Matrix.trace_mul_comm]

/-- The degree of `χ^μ` is the number `f^μ` of standard tableaux of shape `μ`. -/
@[simp]
theorem murphyCharacter_one (μ : n.Partition) :
    murphyCharacter q μ 1 = standardCount (YoungDiagram.ofPartition μ) := by
  rw [murphyCharacter_apply, map_one, Matrix.trace_one, standardCount_def]
  rfl

variable {q}

/-- **The characters of the Specht modules are compatible with coefficient change.** -/
@[simp]
theorem murphyCharacter_map {S : Type*} [CommRing S] [Algebra R S] {q' : Sˣ}
    (h : algebraMap R S q = q') (μ : n.Partition) (x : TypeAHeckeAlgebra R q n) :
    murphyCharacter q' μ (map n h x) = algebraMap R S (murphyCharacter q μ x) := by
  rw [murphyCharacter_apply, murphyCharacter_apply, cellRep_murphyCellularBasis_map,
    AddMonoidHom.map_trace (algebraMap R S)]

/-- **On a split semisimple fibre the character of the Specht module is the seminormal
character.** -/
theorem murphyCharacter_eq_seminormalCharacter {K : Type*} [Field K] {q : Kˣ}
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) (μ : n.Partition) :
    murphyCharacter q μ = seminormalCharacter hn μ := by
  have key (p : (n.Partition)ᵒᵈ) (x : TypeAHeckeAlgebra K q n) :
      ((murphyCellularBasis q n).cellRep p x).trace =
        (seminormalPiEquiv hn x (ofDual p)).trace := by
    obtain ⟨P, ⟨P, rfl⟩, h⟩ := exists_isUnit_mul_cellRep_murphyCellularBasis_eq hn p
    rw [← Units.inv_mul_cancel_left P ((murphyCellularBasis q n).cellRep p x), h x,
      Matrix.trace_mul_comm, mul_assoc, Units.mul_inv, mul_one]
  ext x
  rw [murphyCharacter_apply, seminormalCharacter_apply, key, OrderDual.ofDual_toDual]

end Character

/-! ### Ram's formula -/

section Ram

open MvPolynomial

/-- Ram's formula at a positive real parameter. -/
private theorem ramPsumPart_eq_sum_of_real (σ : Type*) [Fintype σ] [LinearOrder σ] {q : ℝˣ}
    (hq : 0 < (q : ℝ)) {n : ℕ} (μ : n.Partition) :
    ramPsumPart σ ℝ ((q : ℝ) ^ 2) μ =
      ∑ l : n.Partition, C (murphyCharacter q l
        ((stageEquiv ℝ q n).symm ⟨cycleBlock q μ, cycleBlock_mem_stage μ⟩)) * schurPoly σ ℝ l := by
  refine MvPolynomial.funext fun p ↦ ?_
  have h := atomicTrace_cycleBlock_eq_aeval_ramPsumPart q p μ
  rw [atomicTrace_eq_sum_aeval_schurPoly_mul_seminormalCharacter hq
    (additiveContent_sq_ne_zero hq)] at h
  simp only [← coe_aeval_eq_eval, RingHom.coe_coe, map_sum, map_mul, aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, ← h,
    murphyCharacter_eq_seminormalCharacter (additiveContent_sq_ne_zero hq)]
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- Both sides of Ram's formula specialize along the evaluation `ℤ[u, u⁻¹] → S`, `u ↦ q`. -/
private theorem map_eval₂_ramPsumPart_sub_sum (σ : Type*) [Fintype σ] [DecidableEq σ]
    {S : Type*} [CommRing S] (q : Sˣ) {n : ℕ} (μ : n.Partition) :
    MvPolynomial.map (LaurentPolynomial.eval₂ (Int.castRingHom S) q)
        (ramPsumPart σ _ ((LaurentPolynomial.genericUnit ℤ : LaurentPolynomial ℤ) ^ 2) μ -
          ∑ l : n.Partition, C (murphyCharacter (LaurentPolynomial.genericUnit ℤ) l
            ((stageEquiv _ _ n).symm ⟨cycleBlock _ μ, cycleBlock_mem_stage μ⟩)) *
              schurPoly σ _ l) =
      ramPsumPart σ S ((q : S) ^ 2) μ -
        ∑ l : n.Partition, C (murphyCharacter q l
          ((stageEquiv S q n).symm ⟨cycleBlock q μ, cycleBlock_mem_stage μ⟩)) *
            schurPoly σ S l := by
  let _ : Algebra (LaurentPolynomial ℤ) S :=
    (LaurentPolynomial.eval₂ (Int.castRingHom S) q).toAlgebra
  have h : algebraMap (LaurentPolynomial ℤ) S (LaurentPolynomial.genericUnit ℤ) = q :=
    congrArg Units.val (LaurentPolynomial.units_map_eval₂_genericUnit (Int.castRingHom S) q)
  have hf : LaurentPolynomial.eval₂ (Int.castRingHom S) q = algebraMap (LaurentPolynomial ℤ) S :=
    (RingHom.algebraMap_toAlgebra _).symm
  simp only [hf, map_sub, map_sum, map_mul, map_ramPsumPart, map_pow, h, map_C, map_schurPoly,
    ← murphyCharacter_map h, map_stageEquiv_symm_cycleBlock]

variable {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ}

/-- **Ram's formula in a finite alphabet**: `q_μ = ∑_λ χ^λ(ζ_μ) s_λ`, over every commutative ring
and at every unit parameter `q`, with `Q = q ^ 2`. The Schur polynomials of the partitions with more
parts than the alphabet has letters vanish. -/
theorem ramPsumPart_eq_sum_murphyCharacter_smul_schurPoly (σ : Type*) [Fintype σ] [DecidableEq σ]
    (μ : n.Partition) :
    ramPsumPart σ R ((q : R) ^ 2) μ =
      ∑ l : n.Partition, murphyCharacter q l
        ((stageEquiv R q n).symm ⟨cycleBlock q μ, cycleBlock_mem_stage μ⟩) • schurPoly σ R l := by
  let _ : LinearOrder σ := LinearOrder.lift' _ (Fintype.equivFin σ).injective
  -- The universal difference vanishes, since it does at every positive real parameter.
  have huniv : ramPsumPart σ _ ((LaurentPolynomial.genericUnit ℤ : LaurentPolynomial ℤ) ^ 2) μ -
      ∑ l : n.Partition, C (murphyCharacter (LaurentPolynomial.genericUnit ℤ) l
        ((stageEquiv _ _ n).symm ⟨cycleBlock _ μ, cycleBlock_mem_stage μ⟩)) * schurPoly σ _ l =
        0 := by
    ext d : 1
    let u (k : ℕ) : ℝˣ := Units.mk0 (k + 1 : ℝ) (by positivity)
    have hu : Function.Injective u := fun a b h ↦ by simpa [u] using congrArg Units.val h
    refine RingHom.laurent_eval₂_family_injective (Int.castRingHom ℝ) Int.cast_injective u
      (Set.infinite_range_of_injective hu) (funext fun k ↦ ?_)
    have hk : 0 < (u k : ℝ) := by
      simp only [u, Units.val_mk0]
      positivity
    have h := (map_eval₂_ramPsumPart_sub_sum σ (u k) μ).trans <| sub_eq_zero.mpr <| by
      -- The order on `σ` comes with its own decidable equality.
      convert ramPsumPart_eq_sum_of_real σ hk μ
    refine (MvPolynomial.coeff_map _ _ _).symm.trans ((congrArg (fun P ↦ P.coeff d) h).trans ?_)
    simp
  have h := map_eval₂_ramPsumPart_sub_sum σ q μ
  rw [huniv, map_zero] at h
  simpa only [smul_eq_C_mul] using (sub_eq_zero.mp h.symm)

/-- **Ram's formula in the symmetric functions**: `q_μ = ∑_λ χ^λ(ζ_μ) s_λ`, with `Q = q ^ 2`. -/
theorem stableRamPsumPart_eq_sum_murphyCharacter_smul_stableSchur (μ : n.Partition) :
    stableRamPsumPart R ((q : R) ^ 2) μ =
      ∑ l : n.Partition, murphyCharacter q l
        ((stageEquiv R q n).symm ⟨cycleBlock q μ, cycleBlock_mem_stage μ⟩) • stableSchur R l :=
  stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    simp [ramPsumPart_eq_sum_murphyCharacter_smul_schurPoly q (Fin d) μ]

/-- **Ram's formula**: `⟨q_μ, s_λ⟩ = χ^λ(ζ_μ)`. The Hall pairing of the product `q_μ` of Ram's
deformed power sums at `Q = q ^ 2` with the Schur function `s_λ` is the value of the character of
the Specht module `S^λ` of the Hecke algebra on the cycle-block element `ζ_μ`. It holds over every
commutative ring and at every unit parameter; at `q = 1` it is Frobenius's formula. -/
theorem stableHallInner_stableRamPsumPart_stableSchur (μ l : n.Partition) :
    stableHallInner R n (stableRamPsumPart R ((q : R) ^ 2) μ) (stableSchur R l) =
      murphyCharacter q l
        ((stageEquiv R q n).symm ⟨cycleBlock q μ, cycleBlock_mem_stage μ⟩) := by
  classical
  simp [stableRamPsumPart_eq_sum_murphyCharacter_smul_stableSchur q μ, Finsupp.single_apply]

/-- **Ram's formula for the irreducible characters**: over a field in which the `Q`-integers
`[d]_Q`, `0 < d ≤ n`, `Q = q ^ 2`, are nonzero, the irreducible character of the Hecke algebra of
shape `λ` takes the value `⟨q_μ, s_λ⟩` on the cycle-block element `ζ_μ`. -/
theorem seminormalCharacter_cycleBlock {K : Type*} [Field K] {q : Kˣ}
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) (μ l : n.Partition) :
    seminormalCharacter hn l
        ((stageEquiv K q n).symm ⟨cycleBlock q μ, cycleBlock_mem_stage μ⟩) =
      stableHallInner K n (stableRamPsumPart K ((q : K) ^ 2) μ) (stableSchur K l) := by
  rw [stableHallInner_stableRamPsumPart_stableSchur, murphyCharacter_eq_seminormalCharacter hn]

/-- **The Schur expansion of the atomic trace on positive letters**: over every commutative ring and
at every unit `q`, the trace of `x` on the words in the finite alphabet `ι`, against the product
density of the weights `p`, is `∑_λ s_λ(p) χ^λ(x)`. -/
theorem atomicTrace_eq_sum_aeval_schurPoly_mul_murphyCharacter {ι : Type*} [LinearOrder ι]
    [Fintype ι] (p : ι → R) (x : TypeAHeckeAlgebra R q n) :
    atomicTrace (fun _ ↦ True) q p n x =
      ∑ l : n.Partition, aeval p (schurPoly ι R l) * murphyCharacter q l x := by
  let τ : TypeAHeckeAlgebra R q n →ₗ[R] R :=
    ∑ l : n.Partition, aeval p (schurPoly ι R l) • murphyCharacter q l
  have hτ (x) : τ x = ∑ l : n.Partition, aeval p (schurPoly ι R l) * murphyCharacter q l x := by
    simp [τ]
  -- Both sides are trace forms, and they agree on the elements `ζ_μ` by Ram's formula.
  have key : atomicTrace (fun _ ↦ True) q p n ∘ₗ (stageEquiv R q n).symm.toLinearMap =
      τ ∘ₗ (stageEquiv R q n).symm.toLinearMap := by
    refine InfiniteTypeAHeckeAlgebra.trace_eq_of_cycleBlock_values
      (fun x y ↦ by simp [atomicTrace_mul_comm _ q p ((stageEquiv R q n).symm x)])
      (fun x y ↦ by simp [hτ, murphyCharacter_mul_comm q _ ((stageEquiv R q n).symm x)])
      fun μ ↦ ?_
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, hτ,
      atomicTrace_cycleBlock_eq_aeval_ramPsumPart,
      ramPsumPart_eq_sum_murphyCharacter_smul_schurPoly q ι μ, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  simpa [hτ] using LinearMap.congr_fun key (stageEquiv R q n x)

end Ram

end TauCeti.TypeAHeckeAlgebra
