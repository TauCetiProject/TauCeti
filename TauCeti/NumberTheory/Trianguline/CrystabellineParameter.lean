/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Genericity.Basic
public import TauCeti.NumberTheory.LocalField.CharacterWeight
public import TauCeti.NumberTheory.Trianguline.GenericParameter
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.NumberTheory.LocalField.Norm.Basic

/-!
# Genericity of the refinement parameters of crystabelline modules

Let `K` and `E` be finite extensions of `ℚ_p`, with `E` receiving all `[K : ℚ_p]` embeddings
`σ : K → E`. A crystabelline `(φ, Γ)`-module `D` of rank `n` over the Robba ring is described by
a *smooth parameter* `φ = (φ_1, …, φ_n)`, smooth characters `φ_i : Kˣ → Eˣ`, and Hodge–Tate–Sen
weights `h = (h_{i,σ})`. Ding requires `φ` to be **generic**:

```text
φ_i φ_j⁻¹ ∉ {1, |·|_K}      for all i ≠ j,
```

where `|·|_K` is the normalized absolute value of `K` (`TauCeti.normAbsCharacter`). This is the
condition `TauCeti.IsStronglyGenericEigenvalues |·|_K φ` on the family `φ` in the character group
`Kˣ →* Eˣ`: no ordered pair at distinct positions has ratio `1` or `|·|_K`. Each ordering
`w ∈ S_n` of the `φ_i` is a refinement of `D`. For `D` in Ding's class `ΦΓ_nc(φ, h)`, whose
refinements are all noncritical, the refinement `w` gives a triangulation of `D` with successive
parameters

```text
δ_i = φ_{w⁻¹(i)} z^{h_i},      z^{h_i}(x) = ∏_σ σ(x) ^ h_{i,σ}.
```

The main result (`TauCeti.isGenericTriangulineParameter_refinement_iff`) is that `φ` is generic
in Ding's sense exactly when the refinement parameters `δ` are generic in the sense of Breuil,
Hellmann and Schraen (`TauCeti.IsGenericTriangulineParameter`, the locus `T₀ⁿ`), whatever the
weights `h` and the refinement `w`. In particular all refinement parameters of `D` are then
regular (`TauCeti.IsGenericTriangulineParameter.isRegularTriangulineParameter`).

The two conditions match because a smooth algebraic character is trivial
(`MonoidHom.mem_algebraicCharacters_iff_eq_one_of_isOpen_ker`), because the absolute value `|·|_K`
is smooth (`TauCeti.isSmoothCharacter_normAbsCharacter`), and because `ε = N_{K/ℚ_p} |·|_K` with
`N_{K/ℚ_p} = ∏_σ σ` algebraic.

## Main results

* `TauCeti.isSmoothCharacter_normAbsCharacter`: the absolute value `|·|_K` is a smooth character.
* `TauCeti.isGenericTriangulineParameter_mul_algebraicCharacter_iff`: for smooth `φ` and any
  integral weights `h`, the tuple `(φ_i z^{h_i})` is a generic trianguline parameter exactly when
  `φ` is generic.
* `TauCeti.isGenericTriangulineParameter_refinement_iff`: the same for the refinement parameters
  `(φ_{w⁻¹(i)} z^{h_i})` attached to any `w ∈ S_n`.

## References

* Y. Ding, *p-adic Hodge parameters in the crystabelline representations of `GL_n`*,
  Publ. Math. IHÉS 142 (2025), §2.1, pp. 9–10.
* C. Breuil, E. Hellmann and B. Schraen, *A local model for the trianguline variety and
  applications*, Publ. Math. IHÉS 130 (2019), §3.4.
-/

public section

noncomputable section

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]
  {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FinitePadicExtension K p]

section Smooth

variable (p K) in
/-- **The absolute value of `K` is smooth.** The character `|·|_K = |N_{K/ℚ_p}(·)|_p` of `Kˣ`
has open kernel: it is the unramified character `μ_{p⁻¹}` of `ℚ_pˣ` composed with the continuous
norm. -/
theorem isSmoothCharacter_normAbsCharacter (E : Type*) [CommRing E] [Algebra ℚ_[p] E] :
    IsSmoothCharacter (normAbsCharacter p K E) := by
  rw [normAbsCharacter_eq_comp_normUnits, normAbsCharacter_self, MonoidHom.comp_assoc]
  exact ((isSmoothCharacter_unramifiedCharacter ℚ_[p] (padicPrimeUnit p)⁻¹).comp
    (continuous_normUnits ℚ_[p] K)).unitsMap _

end Smooth

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [FinitePadicExtension E p] [Fintype (K →ₐ[ℚ_[p]] E)] {ι : Type*}

/-- **Generic smooth parameters give generic trianguline parameters.** Let `φ` be a tuple of
smooth characters of `Kˣ` and `h` a tuple of integral weights. The tuple `δ_i = φ_i z^{h_i}`, where
`z^{h_i} = ∏_σ σ ^ h_{i,σ}`, is a generic trianguline parameter exactly when `φ` is generic in
Ding's sense: `φ_i ≠ φ_j` and `φ_i ≠ |·|_K φ_j` for all `i ≠ j`. -/
theorem isGenericTriangulineParameter_mul_algebraicCharacter_iff
    (hE : Fintype.card (K →ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] K) {φ : ι → Kˣ →* Eˣ}
    (hφ : ∀ i, IsSmoothCharacter (φ i)) (h : ι → (K →ₐ[ℚ_[p]] E) → ℤ) :
    IsGenericTriangulineParameter p (fun i ↦ φ i * algebraicCharacter ℚ_[p] K E (h i)) ↔
      IsStronglyGenericEigenvalues (normAbsCharacter p K E) φ := by
  set N := normAbsCharacter p K E
  set z := fun i ↦ algebraicCharacter ℚ_[p] K E (h i)
  -- The norm `N_{K/ℚ_p}`, read in `E`, is the algebraic character with exponents `1`.
  set Nm := (Units.map (algebraMap ℚ_[p] E : ℚ_[p] →* E)).comp (Algebra.normUnits ℚ_[p] (S := K))
  have hNm : Nm ∈ algebraicCharacters ℚ_[p] K E :=
    mem_algebraicCharacters.2 ⟨1, algebraicCharacter_one hE⟩
  have hε : normUnitPartCharacter p K E = Nm * N :=
    normUnitPartCharacter_eq_mul_normAbsCharacter p K E
  have hz (i j : ι) : z i / z j ∈ algebraicCharacters ℚ_[p] K E :=
    div_mem (algebraicCharacter_mem_algebraicCharacters _)
      (algebraicCharacter_mem_algebraicCharacters _)
  rw [isGenericTriangulineParameter_iff, isStronglyGenericEigenvalues_iff]
  refine forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ and_congr ?_ ?_
  · -- `δ_i / δ_j = (φ_i / φ_j) (z_i / z_j)`, and `φ_i / φ_j` is smooth.
    have e : φ i * z i / (φ j * z j) = φ i / φ j * (z i / z j) :=
      mul_div_mul_comm (φ i) (z i) (φ j) (z j)
    rw [e, Subgroup.mul_mem_cancel_right _ (hz i j),
      MonoidHom.mem_algebraicCharacters_iff_eq_one_of_isOpen_ker
        (isSmoothCharacter_iff.1 ((hφ i).div (hφ j)))]
    -- The division of `Kˣ →* Eˣ` is the pointwise one, so `div_eq_one` is applied explicitly.
    exact (div_eq_one (a := φ i) (b := φ j)).not
  · -- `ε δ_j / δ_i = (|·|_K φ_j / φ_i) (N z_j / z_i)`, and `|·|_K φ_j / φ_i` is smooth.
    have e : normUnitPartCharacter p K E * (φ j * z j) / (φ i * z i) =
        N * φ j / φ i * (Nm * z j / z i) := by
      -- Compare values in the commutative group `Eˣ`.
      refine MonoidHom.ext fun x ↦ ?_
      simp only [hε, mul_apply, div_apply, div_eq_mul_inv, mul_inv, mul_assoc, mul_comm,
        mul_left_comm]
    have ha : Nm * z j / z i ∈ algebraicCharacters ℚ_[p] K E :=
      div_mem (mul_mem hNm (algebraicCharacter_mem_algebraicCharacters _))
        (algebraicCharacter_mem_algebraicCharacters _)
    rw [e, Subgroup.mul_mem_cancel_right _ ha,
      MonoidHom.mem_algebraicCharacters_iff_eq_one_of_isOpen_ker (isSmoothCharacter_iff.1
        (((isSmoothCharacter_normAbsCharacter p K E).mul (hφ j)).div (hφ i)))]
    exact ((div_eq_one (a := N * φ j) (b := φ i)).trans eq_comm).not

/-- **Refinement parameters of a generic smooth parameter are generic.** Let `φ` be a tuple of
smooth characters of `Kˣ`, `h` a tuple of integral weights and `w` a permutation of the indices.
The refinement parameters `δ_i = φ_{w⁻¹(i)} z^{h_i}` form a generic trianguline parameter exactly
when `φ` is generic in Ding's sense: `φ_i ≠ φ_j` and `φ_i ≠ |·|_K φ_j` for all `i ≠ j`. -/
theorem isGenericTriangulineParameter_refinement_iff
    (hE : Fintype.card (K →ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] K) {φ : ι → Kˣ →* Eˣ}
    (hφ : ∀ i, IsSmoothCharacter (φ i)) (h : ι → (K →ₐ[ℚ_[p]] E) → ℤ) (w : Equiv.Perm ι) :
    IsGenericTriangulineParameter p (fun i ↦ φ (w⁻¹ i) * algebraicCharacter ℚ_[p] K E (h i)) ↔
      IsStronglyGenericEigenvalues (normAbsCharacter p K E) φ :=
  (isGenericTriangulineParameter_mul_algebraicCharacter_iff hE (φ := φ ∘ ⇑w⁻¹)
    (fun i ↦ hφ (w⁻¹ i)) h).trans (isStronglyGenericEigenvalues_comp_equiv w⁻¹)

end TauCeti
