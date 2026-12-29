/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Crystal.Operators
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.Integrable
public import TauCeti.RepresentationTheory.Crystal.Basis.WordLattice

/-!
# Kashiwara's lattice `L(λ)` of `V(λ)`

Let `q` be generic in a field `K`, and let `O` be a ring with a map to `K`; in the theory of crystal
bases, `K` is the field of rational functions in `q` and `O` is the ring of those regular at
`q = 0`. Kashiwara's lattice `L(λ)` (`crystalLattice`) is the `O`-span of the vectors
`𝐟_(i₁) ⋯ 𝐟_(iₗ) u_λ` of `V(λ)`, where the `𝐟ᵢ` are Kashiwara's lowering operators
(`kashiwaraF`, usually written as `fᵢ` with a tilde). It is the smallest `O`-submodule of `V(λ)`
that contains the highest vector `u_λ` and is stable under every `𝐟ᵢ`, and it is the sum of its
intersections with the weight spaces.

For `O` the ring of rational functions regular at `q = 0`, Kashiwara proved, by his grand loop,
that `L(λ)` is a crystal lattice of `V(λ)`, with a crystal basis `B(λ)` formed by the nonzero
classes of the `𝐟_(i₁) ⋯ 𝐟_(iₗ) u_λ` modulo `q L(λ)`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.crystalLattice`: the lattice `L(λ)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.highestVector_mem_crystalLattice`,
  `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraF_mem_crystalLattice`: `u_λ ∈ L(λ)`, and `L(λ)` is
  stable under the `𝐟ᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.crystalLattice_le`: `L(λ)` is the smallest such submodule.
* `quantumDividedPower_normalizedF_smul_highestVector_mem_crystalLattice`, in the same namespace:
  `fᵢ^(n) u_λ ∈ L(λ)`, where `fᵢ = Fᵢ Kᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.crystalLattice_le_iSup_inf_weightSpace`: `L(λ)` is the sum of
  the `L(λ) ∩ V(λ)_μ`.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), (3.3.1).
* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.4.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) {q : K} (hq : IsGenericQuantumParameter q)
  (O : Type*) [CommSemiring O] [Algebra O K] (lam : X)

/-- Kashiwara's lowering operators `𝐟ⱼ` on `V(λ)`, for generic `q`. -/
local notation "𝐟" => fun j => kashiwaraF D q (IrreducibleIntegrable D q lam) j
  (IsIntegrable.isIntegrableAlong (isIntegrable_irreducibleIntegrable hq) (singleton j))
  (hq.pow (D.symmetrizer_pos j))

/-- **Kashiwara's lattice `L(λ)`**: the `O`-span of the vectors `𝐟_(i₁) ⋯ 𝐟_(iₗ) u_λ` of `V(λ)`,
where the `𝐟ᵢ` are Kashiwara's lowering operators (`kashiwaraF`) and `u_λ` is the highest vector.
-/
noncomputable def crystalLattice : Submodule O (IrreducibleIntegrable D q lam) :=
  wordLattice O 𝐟 (highestVector D q lam)

theorem crystalLattice_def :
    crystalLattice D hq O lam = wordLattice O 𝐟 (highestVector D q lam) := (rfl)

variable {D O lam}

@[simp]
theorem highestVector_mem_crystalLattice : highestVector D q lam ∈ crystalLattice D hq O lam :=
  mem_wordLattice_self

/-- `L(λ)` is stable under Kashiwara's lowering operators. -/
theorem kashiwaraF_mem_crystalLattice (i : ι) {x : IrreducibleIntegrable D q lam}
    (hx : x ∈ crystalLattice D hq O lam) :
    kashiwaraF D q (IrreducibleIntegrable D q lam) i
        ((isIntegrable_irreducibleIntegrable hq).isIntegrableAlong {i})
        (hq.pow (D.symmetrizer_pos i)) x ∈ crystalLattice D hq O lam :=
  apply_mem_wordLattice (F := 𝐟) i hx

/-- `L(λ)` is contained in every `O`-submodule which contains `u_λ` and is stable under
Kashiwara's lowering operators. -/
theorem crystalLattice_le {N : Submodule O (IrreducibleIntegrable D q lam)}
    (hu : highestVector D q lam ∈ N)
    (hN : ∀ i, ∀ x ∈ N, kashiwaraF D q (IrreducibleIntegrable D q lam) i
      ((isIntegrable_irreducibleIntegrable hq).isIntegrableAlong {i})
      (hq.pow (D.symmetrizer_pos i)) x ∈ N) :
    crystalLattice D hq O lam ≤ N :=
  wordLattice_le hu hN

/-- The vectors `fᵢ^(n) u_λ = 𝐟ᵢⁿ u_λ`, where `fᵢ = Fᵢ Kᵢ`, lie in `L(λ)`. -/
theorem quantumDividedPower_normalizedF_smul_highestVector_mem_crystalLattice (i : ι) (n : ℕ) :
    quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) n • highestVector D q lam ∈
      crystalLattice D hq O lam := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← kashiwaraF_quantumDividedPower_smul _ _ (e_smul_highestVector i)]
    exact kashiwaraF_mem_crystalLattice hq i ih

/-- `L(λ)` is the sum of its intersections with the weight spaces of `V(λ)`. -/
theorem crystalLattice_le_iSup_inf_weightSpace :
    crystalLattice D hq O lam ≤ ⨆ μ, crystalLattice D hq O lam ⊓
      (weightSpace D q (IrreducibleIntegrable D q lam) μ).restrictScalars O :=
  wordLattice_le_iSup_inf highestVector_mem_weightSpace fun i μ =>
    ⟨μ - D.root i, fun _ hx => kashiwaraF_mem_weightSpace _ _ hx⟩

end TauCeti.QuantizedEnvelopingAlgebra
