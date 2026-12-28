/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Grading
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Dominant

/-!
# The modules `V(λ)` separate the negative half

For `λ` dominant and `q ≠ 0`, the kernel of `f → V(λ)`, `x ↦ x⁻ u_λ`, is the left ideal
`Σᵢ f θᵢ^(⟨λ, hᵢ⟩ + 1)`. It has no nonzero component in a degree `ν` with `νᵢ ≤ ⟨λ, hᵢ⟩` for all
`i`, so `x ↦ x⁻ u_λ` is injective on the elements of `f` supported in such degrees. If there are
finitely many simple roots, then `⟨λ, hᵢ⟩` can be made as large as we like for all `i` at once, so
for every nonzero `x ∈ f` some `V(λ)` with `λ` dominant has `x⁻ u_λ ≠ 0` (Lusztig, *Introduction to
Quantum Groups*, Chapter 3).

This is how an identity in the negative half is checked on integrable modules, for example in the
proof of the braid relations of Lusztig's automorphisms.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.decompose_mem_of_mem_integrableKernel`: the component of
  degree `ν` of an element of the kernel lies in every subspace containing the products
  `y θᵢ^(⟨λ, hᵢ⟩ + 1)` of degree `ν`.
* `TauCeti.QuantizedEnvelopingAlgebra.decompose_eq_zero_of_mem_integrableKernel`: the kernel has no
  component in a degree `ν` with `νᵢ ≤ ⟨λ, hᵢ⟩` for all `i`.
* `TauCeti.QuantizedEnvelopingAlgebra.eq_zero_of_negativeHalf_smul_highestVector_eq_zero`:
  injectivity of `x ↦ x⁻ u_λ` on the elements supported in such degrees.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_negativeHalf_smul_highestVector_ne_zero`: the `V(λ)`
  separate the elements of the negative half.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 3.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {lam : X}

local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "𝒜" => halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q)

/-- The component of degree `ν` of an element of the left ideal `Σᵢ f θᵢ^(max(⟨λ, hᵢ⟩, 0) + 1)`
lies in a subspace `T` as soon as `T` contains the products `y θᵢ^(max(⟨λ, hᵢ⟩, 0) + 1)` of degree
`ν` with `y` homogeneous. Only the `i` with `νᵢ > max(⟨λ, hᵢ⟩, 0)` give such products.

The case `T = ⊥`, for a degree `ν` in which there are no such products, is
`decompose_eq_zero_of_mem_integrableKernel`: the component vanishes. -/
theorem decompose_mem_of_mem_integrableKernel {T : Submodule K H} {ν : ι →₀ ℕ}
    (h : ∀ (i : ι) (δ : ι →₀ ℕ), δ + Finsupp.single i ((D.coweight lam i).toNat + 1) = ν →
      ∀ y ∈ 𝒜 δ, y * halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) i ^
        ((D.coweight lam i).toNat + 1) ∈ T) {x : H}
    (hx : x ∈ integrableKernel D q lam) : (DirectSum.decompose 𝒜 x ν : H) ∈ T := by
  rw [integrableKernel_def] at hx
  induction hx using Submodule.iSup_induction' with
  | mem i x hx =>
    obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [smul_eq_mul, DirectSum.coe_decompose_mul_of_right_mem 𝒜 ν
      (halfGenerator_pow_mem_halfGradedPiece _ _ i _)]
    split_ifs with hle
    · exact h i _ (tsub_add_cancel_of_le hle) _ (SetLike.coe_mem _)
    · exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact add_mem hx hy

/-- The left ideal `Σᵢ f θᵢ^(max(⟨λ, hᵢ⟩, 0) + 1)` has no nonzero component in a degree `ν` with
`νᵢ ≤ max(⟨λ, hᵢ⟩, 0)` for all `i`. -/
theorem decompose_eq_zero_of_mem_integrableKernel {x : H} (hx : x ∈ integrableKernel D q lam)
    {ν : ι →₀ ℕ} (hν : ∀ i, ν i ≤ (D.coweight lam i).toNat) :
    (DirectSum.decompose 𝒜 x ν : H) = 0 := by
  refine (Submodule.mem_bot K).mp (decompose_mem_of_mem_integrableKernel (fun i δ hδ => ?_) hx)
  have h1 := DFunLike.congr_fun hδ i
  rw [add_apply, Finsupp.single_eq_same] at h1
  have h2 := hν i
  omega

/-- The integrable kernel intersects the degree-`ν` piece trivially when
`νᵢ ≤ max(⟨λ, hᵢ⟩, 0)` for every `i`. -/
theorem disjoint_halfGradedPiece_integrableKernel {ν : ι →₀ ℕ}
    (hν : ∀ i, ν i ≤ (D.coweight lam i).toNat) :
    Disjoint (𝒜 ν) ((integrableKernel D q lam).restrictScalars K) := by
  rw [disjoint_iff]
  refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
  obtain ⟨hx, hker⟩ := Submodule.mem_inf.mp hx
  rw [← DirectSum.decompose_of_mem_same 𝒜 hx]
  exact decompose_eq_zero_of_mem_integrableKernel hker hν

/-- **`x ↦ x⁻ u_λ` is injective in small degrees**: if every degree `ν` in which `x ∈ f` has a
nonzero component satisfies `νᵢ ≤ ⟨λ, hᵢ⟩` for all `i`, and `x⁻ u_λ = 0` in `V(λ)`, then `x = 0`.
Here `λ` need not be assumed dominant: it is as soon as `x ≠ 0`. -/
theorem eq_zero_of_negativeHalf_smul_highestVector_eq_zero (hq : q ≠ 0) {x : H}
    (hx : ∀ ν, (DirectSum.decompose 𝒜 x ν : H) ≠ 0 → ∀ i, (ν i : ℤ) ≤ D.coweight lam i)
    (h : negativeHalf D q x • highestVector D q lam = 0) : x = 0 := by
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  refine Finset.sum_eq_zero fun ν _ => ?_
  by_contra hne
  have hlam : D.IsDominant lam :=
    D.isDominant_iff.mpr fun i => (Int.natCast_nonneg _).trans (hx ν hne i)
  rw [negativeHalf_smul_highestVector_eq_zero_iff hq hlam] at h
  exact hne (decompose_eq_zero_of_mem_integrableKernel h fun i => by have := hx ν hne i; omega)

/-- **The modules `V(λ)`, `λ` dominant, separate the negative half**: if there are finitely many
simple roots and `x ∈ f` is nonzero, then `x⁻ u_λ ≠ 0` for some dominant `λ`. -/
theorem exists_negativeHalf_smul_highestVector_ne_zero [Finite ι] (hq : q ≠ 0) {x : H}
    (hx : x ≠ 0) :
    ∃ lam : X, D.IsDominant lam ∧ negativeHalf D q x • highestVector D q lam ≠ 0 := by
  classical
  obtain ⟨lam, hlam⟩ := D.exists_forall_le_coweight
    ((DirectSum.decompose 𝒜 x).support.sup Finsupp.degree)
  have hdom : D.IsDominant lam :=
    D.isDominant_iff.mpr fun i => (Int.natCast_nonneg _).trans (hlam i)
  refine ⟨lam, hdom, fun h => hx ?_⟩
  refine eq_zero_of_negativeHalf_smul_highestVector_eq_zero hq (fun ν hν i => ?_) h
  refine le_trans ?_ (hlam i)
  have h : ν.degree ≤ (DirectSum.decompose 𝒜 x).support.sup Finsupp.degree :=
    Finset.le_sup (f := Finsupp.degree)
      (DFinsupp.mem_support_iff.mpr fun h0 => hν (by rw [h0, Submodule.coe_zero]))
  exact_mod_cast (Finsupp.le_degree i ν).trans h

end TauCeti.QuantizedEnvelopingAlgebra
