/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.Bar
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.WeylLattice.Over
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Bar

/-!
# The bar involutions preserve the lattices of `V(λ)`

Let `A = ℤ[v, v⁻¹]`, let `K` be a field over `A`, and let `σ` be an involution of `K` with
`σ v = v⁻¹`. The bar maps of Lusztig and Kashiwara of the highest-weight module `V(λ)` preserve the
Weyl lattice `V_A(λ)`. For a ring `R` over which `K` is an algebra, they preserve the `R`-span
`V_R(λ)` of `V_A(λ)` if `σ` preserves the image of `R` in `K`. This is the case for
`R = ℚ[v, v⁻¹]`, if `R → K` sends the variable to `v`. Then `V_R(λ)` is the rational form used for
global bases.

These statements hold for every `v`, also for a root of unity. The proof uses that `V_A(λ)` is
spanned by the words in the divided powers `fᵢ^(n)` of `fᵢ = Fᵢ Kᵢ` on the highest vector. Both bar
involutions of the quantized enveloping algebra send `fᵢ^(n)` into Lusztig's integral form `U_A`,
which preserves `V_A(λ)`.

## Main results

The names are in the namespace `TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable`.

* `lusztigBar_mem_weylLattice_iff`, `kashiwaraBar_mem_weylLattice_iff`: the bar maps preserve
  `V_A(λ)`.
* `lusztigBar_mem_weylLatticeOver_iff`, `kashiwaraBar_mem_weylLatticeOver_iff`: they preserve
  `V_R(λ)` if `σ` preserves the image of `R`.
* `lusztigBar_mem_weylLatticeOver_rat_iff`, `kashiwaraBar_mem_weylLatticeOver_rat_iff`: the case
  `R = ℚ[v, v⁻¹]`, for a map `R → K` which sends the variable to `v`.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485, §4.2.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 19.
-/

public section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] (D : CartanDatum ι X Y)
  {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K] {lam : X} {σ : K →+* K}
  (hσ : σ (laurentParameter K) = (laurentParameter K)⁻¹) (hσ₂ : Function.Involutive σ)

local notation "v" => laurentParameter K
local notation "U" => QuantizedEnvelopingAlgebra D (laurentParameter K)
local notation "V" => IrreducibleIntegrable D (laurentParameter K) lam

/-! ### The Weyl lattice -/

private theorem lusztigBar_mem_weylLattice {w : V} (hw : w ∈ weylLattice D K lam) :
    lusztigBar D lam (laurentParameter_ne_zero K) hσ hσ₂ w ∈ weylLattice D K lam := by
  have hv := laurentParameter_ne_zero K
  rw [← lusztigBarₛₗ_apply]
  refine map_mem_weylLattice (map_algebraMap_laurentPolynomial_int_mem_range hσ)
    (τ := (QuantizedEnvelopingAlgebra.lusztigBar D hv hσ hσ₂ : U →+* U)) _
    (fun x w => ?_) (by simp) (fun i n => ?_) hw
  · simpa only [lusztigBarₛₗ_apply, RingHom.coe_coe] using lusztigBar_smul D hv hσ hσ₂ x w
  · rw [RingHom.coe_coe, lusztigBar_mem_integralForm_iff]
    exact quantumDividedPower_normalizedF_mem_integralForm i n

private theorem kashiwaraBar_mem_weylLattice {w : V} (hw : w ∈ weylLattice D K lam) :
    kashiwaraBar D lam (laurentParameter_ne_zero K) hσ hσ₂ w ∈ weylLattice D K lam := by
  have hv := laurentParameter_ne_zero K
  rw [← kashiwaraBarₛₗ_apply]
  refine map_mem_weylLattice (map_algebraMap_laurentPolynomial_int_mem_range hσ)
    (τ := (QuantizedEnvelopingAlgebra.kashiwaraBar D hv hσ hσ₂ : U →+* U)) _
    (fun x w => ?_) (by simp) (fun i n => ?_) hw
  · simpa only [kashiwaraBarₛₗ_apply, RingHom.coe_coe] using kashiwaraBar_smul D hv hσ hσ₂ x w
  · rw [RingHom.coe_coe, kashiwaraBar_quantumDividedPower_normalizedF]
    exact quantumDividedPower_normalizedF_mem_integralForm i n

/-- **Lusztig's bar map `ψ_λ` preserves the Weyl lattice `V_A(λ)`.** -/
@[simp]
theorem lusztigBar_mem_weylLattice_iff {w : V} :
    lusztigBar D lam (laurentParameter_ne_zero K) hσ hσ₂ w ∈ weylLattice D K lam ↔
      w ∈ weylLattice D K lam :=
  ⟨fun h => by simpa using lusztigBar_mem_weylLattice D hσ hσ₂ h,
    lusztigBar_mem_weylLattice D hσ hσ₂⟩

/-- **Kashiwara's bar map preserves the Weyl lattice `V_A(λ)`.** -/
@[simp]
theorem kashiwaraBar_mem_weylLattice_iff {w : V} :
    kashiwaraBar D lam (laurentParameter_ne_zero K) hσ hσ₂ w ∈ weylLattice D K lam ↔
      w ∈ weylLattice D K lam :=
  ⟨fun h => by simpa using kashiwaraBar_mem_weylLattice D hσ hσ₂ h,
    kashiwaraBar_mem_weylLattice D hσ hσ₂⟩

/-! ### The lattices over other rings -/

section Over

variable {R : Type*} [CommRing R] [Algebra R K]
  (hR : ∀ r, σ (algebraMap R K r) ∈ (algebraMap R K).range)

include hR

private theorem lusztigBar_mem_weylLatticeOver {w : V} (hw : w ∈ weylLatticeOver D K lam R) :
    lusztigBar D lam (laurentParameter_ne_zero K) hσ hσ₂ w ∈ weylLatticeOver D K lam R := by
  simpa using map_mem_weylLatticeOver hR (lusztigBarₛₗ D lam (laurentParameter_ne_zero K) hσ hσ₂)
    (by simp) hw

private theorem kashiwaraBar_mem_weylLatticeOver {w : V} (hw : w ∈ weylLatticeOver D K lam R) :
    kashiwaraBar D lam (laurentParameter_ne_zero K) hσ hσ₂ w ∈ weylLatticeOver D K lam R := by
  simpa using map_mem_weylLatticeOver hR (kashiwaraBarₛₗ D lam (laurentParameter_ne_zero K) hσ hσ₂)
    (by simp) hw

/-- **Lusztig's bar map `ψ_λ` preserves `V_R(λ)`** if `σ` preserves the image of `R` in `K`. -/
@[simp]
theorem lusztigBar_mem_weylLatticeOver_iff {w : V} :
    lusztigBar D lam (laurentParameter_ne_zero K) hσ hσ₂ w ∈ weylLatticeOver D K lam R ↔
      w ∈ weylLatticeOver D K lam R :=
  ⟨fun h => by simpa using lusztigBar_mem_weylLatticeOver D hσ hσ₂ hR h,
    lusztigBar_mem_weylLatticeOver D hσ hσ₂ hR⟩

/-- **Kashiwara's bar map preserves `V_R(λ)`** if `σ` preserves the image of `R` in `K`. -/
@[simp]
theorem kashiwaraBar_mem_weylLatticeOver_iff {w : V} :
    kashiwaraBar D lam (laurentParameter_ne_zero K) hσ hσ₂ w ∈ weylLatticeOver D K lam R ↔
      w ∈ weylLatticeOver D K lam R :=
  ⟨fun h => by simpa using kashiwaraBar_mem_weylLatticeOver D hσ hσ₂ hR h,
    kashiwaraBar_mem_weylLatticeOver D hσ hσ₂ hR⟩

end Over

/-! ### The rational form -/

section Rat

variable [Algebra ℚ[T;T⁻¹] K] (hT : algebraMap ℚ[T;T⁻¹] K (T 1) = laurentParameter K)

include hT

/-- **Lusztig's bar map `ψ_λ` preserves `V_ℚ(λ)`**, the span of `V_A(λ)` over `ℚ[v, v⁻¹]`,
for a map `ℚ[v, v⁻¹] → K` which sends the variable to `v`. -/
@[simp]
theorem lusztigBar_mem_weylLatticeOver_rat_iff {w : V} :
    lusztigBar D lam (laurentParameter_ne_zero K) hσ hσ₂ w ∈ weylLatticeOver D K lam ℚ[T;T⁻¹] ↔
      w ∈ weylLatticeOver D K lam ℚ[T;T⁻¹] :=
  lusztigBar_mem_weylLatticeOver_iff D hσ hσ₂
    (map_algebraMap_laurentPolynomial_rat_mem_range hT hσ)

/-- **Kashiwara's bar map preserves `V_ℚ(λ)`**, the span of `V_A(λ)` over `ℚ[v, v⁻¹]`,
for a map `ℚ[v, v⁻¹] → K` which sends the variable to `v`. -/
@[simp]
theorem kashiwaraBar_mem_weylLatticeOver_rat_iff {w : V} :
    kashiwaraBar D lam (laurentParameter_ne_zero K) hσ hσ₂ w ∈ weylLatticeOver D K lam ℚ[T;T⁻¹] ↔
      w ∈ weylLatticeOver D K lam ℚ[T;T⁻¹] :=
  kashiwaraBar_mem_weylLatticeOver_iff D hσ hσ₂
    (map_algebraMap_laurentPolynomial_rat_mem_range hT hσ)

end Rat

end TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable
