/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting

/-!
# Witt-to-Iwasawa factorization for isotropic splittings

Given an isotropic splitting `D : TauCeti.IsotropicSplitting A A₀ p` of a hermitian Gram matrix
`A : Matrix n n R`, this file proves an abstract Witt-to-Iwasawa factorization for
`Matrix.unitaryGroupOf A`: if every left-invertible `n × p` frame can be right-multiplied by an
element of a subgroup `B ≤ GL p R` into a distinguished class `P`, and any two isotropic frames in
`P` differ on the left by an element of `C ⊆ unitaryGroupOf A`, then every `u ∈ unitaryGroupOf A`
factors as `u * κ ∈ D.parabolic` with `κ ∈ C` and action on `D.k` in `B`.

## Main results

* `TauCeti.IsotropicSplitting.exists_mul_mul_k_eq_k_mul_of_witt`: produces `κ ∈ C` and `b ∈ B`
  with `(u * κ) * D.k = D.k * b`.
* `TauCeti.IsotropicSplitting.exists_mul_mem_parabolic_of_witt`: specializes to `B = ⊤`, giving
  `κ ∈ C` with `u * κ ∈ D.parabolic`.

## Provenance

Adapted from `New.Space.Splitting.iwasawa_of_witt` in
`src/Lib/Adelic/Witt/IwasawaDecomposition.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), part 1,
  §§3.3.2, 3.8.1.
-/

public section

noncomputable section

open Matrix

namespace TauCeti.IsotropicSplitting

variable {R : Type*} [CommRing R] [StarRing R]
  {n n₀ p : Type*} [Fintype n] [Fintype n₀] [Fintype p]
  [DecidableEq n] [DecidableEq n₀] [DecidableEq p]
  {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R} (D : IsotropicSplitting A A₀ p)

/-- **Abstract Witt-to-Iwasawa factorization**: let `P` be a class of frames such that every
left-invertible frame can be right-multiplied into `P` by an element of a subgroup `B ≤ GL p R`,
and any two isotropic frames in `P` differ on the left by an element of `C ⊆ unitaryGroupOf A`.
Then for every `u ∈ unitaryGroupOf A`, there exist `κ ∈ C` and `b ∈ B` such that
`(u * κ) * D.k = D.k * b`. -/
theorem exists_mul_mul_k_eq_k_mul_of_witt {P : Matrix n p R → Prop} {C : Set (unitaryGroupOf A)}
    {B : Subgroup (GL p R)} (u : unitaryGroupOf A)
    (hB : ∀ {X : Matrix n p R}, (∃ L : Matrix p n R, L * X = 1) →
      ∃ b ∈ B, P (X * (b : Matrix p p R)))
    (hWitt : ∀ {X Y : Matrix n p R}, P X → P Y → Xᴴ * A * X = 0 → Yᴴ * A * Y = 0 →
      ∃ κ ∈ C, ((κ : GL n R) : Matrix n n R) * X = Y) :
    ∃ κ ∈ C, ∃ b ∈ B,
      (((u * κ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k = D.k * (b : Matrix p p R) := by
  have hleft (g : unitaryGroupOf A) :
      ∃ L : Matrix p n R, L * ((((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k) = 1 :=
    ⟨D.kCoord * ((g : GL n R) : Matrix n n R), by simp [Matrix.mul_assoc]⟩
  obtain ⟨b₁, hb₁, hP₁⟩ := hB (hleft 1)
  obtain ⟨b₂, hb₂, hP₂⟩ := hB (hleft u)
  have hiso (g : unitaryGroupOf A) (b : GL p R) :
      ((((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k * (b : Matrix p p R))ᴴ * A *
        ((((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k * (b : Matrix p p R)) = 0 := by
    calc ((((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k * (b : Matrix p p R))ᴴ * A *
          ((((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k * (b : Matrix p p R))
        = (D.k * (b : Matrix p p R))ᴴ * A * (D.k * (b : Matrix p p R)) := by
          rw [Matrix.mul_assoc ((((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R)),
            conjTranspose_mul_mul_mul_of_star_mul_mul_eq (R := R)
              (mem_unitaryGroupOf_iff.mp (g⁻¹).property)]
      _ = (b : Matrix p p R)ᴴ * (D.kᴴ * A * D.k) * (b : Matrix p p R) := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [D.gram_kk, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨κ, hκ, hκeq⟩ := hWitt hP₁ hP₂ (hiso 1 b₁) (hiso u b₂)
  refine ⟨κ, hκ, b₂ * b₁⁻¹, mul_mem hb₂ (inv_mem hb₁), ?_⟩
  have hκeq' : ((κ : GL n R) : Matrix n n R) * D.k * (b₁ : Matrix p p R) =
      (((u⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k * (b₂ : Matrix p p R) := by
    simpa [Matrix.mul_assoc] using hκeq
  calc (((u * κ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k
      = ((u : GL n R) : Matrix n n R) * (((κ : GL n R) : Matrix n n R) * D.k *
          (b₁ : Matrix p p R)) * ((b₁⁻¹ : GL p R) : Matrix p p R) := by
        simp [Matrix.mul_assoc]
    _ = ((u : GL n R) : Matrix n n R) * ((((u⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) *
          D.k * (b₂ : Matrix p p R)) * ((b₁⁻¹ : GL p R) : Matrix p p R) := by
        rw [hκeq']
    _ = D.k * ((b₂ * b₁⁻¹ : GL p R) : Matrix p p R) := by
        simp [Matrix.mul_assoc]

/-- Under the hypotheses of `exists_mul_mul_k_eq_k_mul_of_witt` with `B = ⊤`, every element
`u ∈ unitaryGroupOf A` can be right-multiplied by some `κ ∈ C` into the parabolic subgroup
`D.parabolic`. -/
theorem exists_mul_mem_parabolic_of_witt {P : Matrix n p R → Prop} {C : Set (unitaryGroupOf A)}
    (u : unitaryGroupOf A)
    (hB : ∀ {X : Matrix n p R}, (∃ L : Matrix p n R, L * X = 1) →
      ∃ b : GL p R, P (X * (b : Matrix p p R)))
    (hWitt : ∀ {X Y : Matrix n p R}, P X → P Y → Xᴴ * A * X = 0 → Yᴴ * A * Y = 0 →
      ∃ κ ∈ C, ((κ : GL n R) : Matrix n n R) * X = Y) :
    ∃ κ ∈ C, u * κ ∈ D.parabolic := by
  obtain ⟨κ, hκ, b, -, hb⟩ := D.exists_mul_mul_k_eq_k_mul_of_witt (B := ⊤) u
    (fun hX ↦ let ⟨b, hb⟩ := hB hX; ⟨b, Subgroup.mem_top b, hb⟩) hWitt
  exact ⟨κ, hκ, D.mem_parabolic_iff.mpr ⟨b, hb⟩⟩

end TauCeti.IsotropicSplitting
