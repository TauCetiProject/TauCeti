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
`R = ℚ[v, v⁻¹]`, where `V_R(λ)` is the rational form used for global bases.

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
  `R = ℚ[v, v⁻¹]`.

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

section Semilinear

variable {D}

include hσ in
/-- An additive map of `V(λ)` which is semilinear along `σ` and along `τ : U → U` preserves
`V_A(λ)` if it fixes the highest vector and `τ` sends the `fᵢ^(n)` into `U_A`. -/
private theorem map_mem_weylLattice {τ : U →+* U} (g : V →ₛₗ[τ] V)
    (hg : ∀ (c : K) w, g (c • w) = σ c • g w)
    (hu : g (highestVector D v lam) = highestVector D v lam)
    (hf : ∀ i n, τ (quantumDividedPower (v ^ D.symmetrizer i) (normalizedF D v i) n) ∈
      integralForm D K) {w : V} (hw : w ∈ weylLattice D K lam) : g w ∈ weylLattice D K lam := by
  rw [← Submodule.restrictScalars_mem ℤ[T;T⁻¹],
    restrictScalars_weylLattice_eq_span_normalizedF] at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨l, rfl⟩ := hw
    dsimp only
    rw [LinearMap.map_smulₛₗ, hu, map_list_prod, List.map_map]
    refine smul_mem_weylLattice (list_prod_mem fun x hx => ?_) highestVector_mem_weylLattice
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact hf p.1 p.2
  | zero => rw [map_zero]; exact zero_mem _
  | add w w' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul a w _ h =>
    rw [← algebraMap_smul K a w, hg, map_algebraMap_laurentPolynomial_int hσ, algebraMap_smul,
      ← Submodule.restrictScalars_mem ℤ[T;T⁻¹]]
    exact Submodule.smul_mem _ _ h

/-- An additive map of `V(λ)` which is semilinear along `σ` and preserves `V_A(λ)` preserves
`V_R(λ)` if `σ` preserves the image of `R`. -/
private theorem map_mem_weylLatticeOver {R : Type*} [CommRing R] [Algebra R K]
    (hR : ∀ r, σ (algebraMap R K r) ∈ (algebraMap R K).range) (g : V →ₛₗ[σ] V)
    (hg : ∀ w ∈ weylLattice D K lam, g w ∈ weylLattice D K lam) {w : V}
    (hw : w ∈ weylLatticeOver D K lam R) : g w ∈ weylLatticeOver D K lam R := by
  rw [mem_weylLatticeOver_iff] at hw
  induction hw using Submodule.span_induction with
  | mem w hw => exact mem_weylLatticeOver_of_mem_weylLattice (hg w hw)
  | zero => rw [map_zero]; exact zero_mem _
  | add w w' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul r w _ h =>
    obtain ⟨s, hs⟩ := hR r
    rw [← algebraMap_smul K r w, map_smulₛₗ, ← hs, algebraMap_smul]
    exact Submodule.smul_mem _ _ h

end Semilinear

/-! ### The Weyl lattice -/

private theorem lusztigBar_mem_weylLattice {w : V} (hw : w ∈ weylLattice D K lam) :
    lusztigBar D lam (laurentParameter_ne_zero K) hσ hσ₂ w ∈ weylLattice D K lam :=
  map_mem_weylLattice hσ _ (lusztigBar_scalar_smul D _ hσ hσ₂) (lusztigBar_highestVector D _ hσ hσ₂)
    (fun i n => (lusztigBar_mem_integralForm_iff D hσ hσ₂).2
      (quantumDividedPower_normalizedF_mem_integralForm i n)) hw

private theorem kashiwaraBar_mem_weylLattice {w : V} (hw : w ∈ weylLattice D K lam) :
    kashiwaraBar D lam (laurentParameter_ne_zero K) hσ hσ₂ w ∈ weylLattice D K lam := by
  refine map_mem_weylLattice hσ _ (kashiwaraBar_scalar_smul D _ hσ hσ₂)
    (kashiwaraBar_highestVector D _ hσ hσ₂) (fun i n => ?_) hw
  rw [RingHom.coe_coe, kashiwaraBar_quantumDividedPower_normalizedF]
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
theorem lusztigBar_mem_weylLatticeOver_iff {w : V} :
    lusztigBar D lam (laurentParameter_ne_zero K) hσ hσ₂ w ∈ weylLatticeOver D K lam R ↔
      w ∈ weylLatticeOver D K lam R :=
  ⟨fun h => by simpa using lusztigBar_mem_weylLatticeOver D hσ hσ₂ hR h,
    lusztigBar_mem_weylLatticeOver D hσ hσ₂ hR⟩

/-- **Kashiwara's bar map preserves `V_R(λ)`** if `σ` preserves the image of `R` in `K`. -/
theorem kashiwaraBar_mem_weylLatticeOver_iff {w : V} :
    kashiwaraBar D lam (laurentParameter_ne_zero K) hσ hσ₂ w ∈ weylLatticeOver D K lam R ↔
      w ∈ weylLatticeOver D K lam R :=
  ⟨fun h => by simpa using kashiwaraBar_mem_weylLatticeOver D hσ hσ₂ hR h,
    kashiwaraBar_mem_weylLatticeOver D hσ hσ₂ hR⟩

end Over

/-! ### The rational form -/

section Rat

variable [Algebra ℚ[T;T⁻¹] K] (hT : algebraMap ℚ[T;T⁻¹] K (T 1) = laurentParameter K)

include hσ hT

/-- An endomorphism of `K` which inverts `v` preserves the image of `ℚ[v, v⁻¹]`. -/
private theorem map_algebraMap_rat_mem_range (a : ℚ[T;T⁻¹]) :
    σ (algebraMap ℚ[T;T⁻¹] K a) ∈ (algebraMap ℚ[T;T⁻¹] K).range := by
  have h : (algebraMap ℚ[T;T⁻¹] K).comp (invert : ℚ[T;T⁻¹] ≃ₐ[ℚ] ℚ[T;T⁻¹]).toRingEquiv.toRingHom =
      σ.comp (algebraMap ℚ[T;T⁻¹] K) :=
    LaurentPolynomial.ringHom_ext' (Subsingleton.elim _ _)
      (by simpa [hT, hσ] using algebraMap_T_zpow (R := ℚ) (B := K) (-1))
  exact ⟨invert a, DFunLike.congr_fun h a⟩

/-- **Lusztig's bar map `ψ_λ` preserves `V_ℚ(λ)`**, the span of `V_A(λ)` over `ℚ[v, v⁻¹]`. -/
theorem lusztigBar_mem_weylLatticeOver_rat_iff {w : V} :
    lusztigBar D lam (laurentParameter_ne_zero K) hσ hσ₂ w ∈ weylLatticeOver D K lam ℚ[T;T⁻¹] ↔
      w ∈ weylLatticeOver D K lam ℚ[T;T⁻¹] :=
  lusztigBar_mem_weylLatticeOver_iff D hσ hσ₂ (map_algebraMap_rat_mem_range hσ hT)

/-- **Kashiwara's bar map preserves `V_ℚ(λ)`**, the span of `V_A(λ)` over `ℚ[v, v⁻¹]`. -/
theorem kashiwaraBar_mem_weylLatticeOver_rat_iff {w : V} :
    kashiwaraBar D lam (laurentParameter_ne_zero K) hσ hσ₂ w ∈ weylLatticeOver D K lam ℚ[T;T⁻¹] ↔
      w ∈ weylLatticeOver D K lam ℚ[T;T⁻¹] :=
  kashiwaraBar_mem_weylLatticeOver_iff D hσ hσ₂ (map_algebraMap_rat_mem_range hσ hT)

end Rat

end TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable
