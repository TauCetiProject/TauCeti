/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.Pairing
public import TauCeti.NumberTheory.WeilNumber.Mixed

import TauCeti.LinearAlgebra.BilinearMap.Splitting
import TauCeti.LinearAlgebra.Charpoly.Inverse
import TauCeti.LinearAlgebra.PerfectPairing.Prod

/-!
# Weights under a perfect pairing with a multiplier

Let `B : V × V' → K` be a perfect pairing of finite-dimensional vector spaces over a field `K` of
characteristic zero, and let `F`, `F'` be endomorphisms with `B (F x) (F' y) = c • B x y`, written
`B.compl₁₂ F F' = c • B`. The model is Poincaré duality for a smooth proper geometrically
connected variety of dimension `d` over `𝔽_q`: the cup product pairs `Hⁱ` with `H²ᵈ⁻ⁱ` into
`H²ᵈ = ℚ_ℓ(-d)`, the geometric Frobenius acts on the target by `c = q ^ d`, a Weil `q`-number of
weight `2 d`, and so the weights of `H²ᵈ⁻ⁱ` are `2 d` minus those of `Hⁱ`.

If `c ≠ 0`, the characteristic roots of `F'` are the `c / α` for the characteristic roots `α` of
`F`, with multiplicity (`LinearMap.aroots_charpoly_eq_map_div_of_compl₁₂_eq_smul`). So if `c` is a
Weil `q`-number of weight `w`, then:

* `F'` is pure of weight `w - n` exactly when `F` is pure of weight `n`
  (`TauCeti.IsPure.of_compl₁₂_eq_smul`, `LinearMap.isPure_iff_of_compl₁₂_eq_smul`);
* `F'` is mixed exactly when `F` is (`TauCeti.IsMixed.of_compl₁₂_eq_smul`,
  `LinearMap.isMixed_iff_of_compl₁₂_eq_smul`), and then the weights of `F'` are the `w - n` for the
  weights `n` of `F`, with multiplicity (`LinearMap.weightMultiset_of_compl₁₂_eq_smul`).

The same holds for real `ι`-weights through a field embedding `ι` into `ℂ`, with no assumption on
`c` beyond `c ≠ 0`: the `ι`-weights of the characteristic roots of `F'` are the `ι`-weight of `c`
minus those of `F` (`LinearMap.map_iotaWeight_aroots_charpoly_of_compl₁₂_eq_smul`), and similarly
for `ι`-purity (`LinearMap.forall_isIotaPure_aroots_charpoly_of_compl₁₂_eq_smul`,
`LinearMap.forall_isIotaPure_aroots_charpoly_iff_of_compl₁₂_eq_smul`). Neither `F` nor `F'` needs
to be assumed invertible: a perfect pairing scaled by `c ≠ 0` forces it
(`LinearMap.isUnit_of_compl₁₂_eq_smul`).

For a self-pairing, `V' = V` and `F' = F`, this says that the weight multiset of a mixed `F` is
stable under `n ↦ w - n`.

## References

* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS 43 (1974), §2, (2.5)–(2.6).
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.2, Stabilités (1.2.5).
-/

public section

open Module Polynomial TauCeti

variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'] (B : V →ₗ[K] V' →ₗ[K] K)
  [B.IsPerfPair] {F : End K V} {F' : End K V'} {c : K}

/-! ### Weil weights -/

section Pure

variable [Algebra ℚ K] {q : ℝ} {n w : ℤ}

namespace TauCeti

/-- **Purity under a perfect pairing.** If `B` is perfect, `B (F x) (F' y) = c • B x y`, `c` is a
Weil `q`-number of weight `w` and `F` is pure of weight `n`, then `F'` is pure of weight `w - n`:
its characteristic roots are the `c / α` for those `α` of `F`. -/
theorem IsPure.of_compl₁₂_eq_smul (hF : IsPure q n F) (B : V →ₗ[K] V' →ₗ[K] K) [B.IsPerfPair]
    (h : B.compl₁₂ F F' = c • B) (hc : IsWeilNumber q w c) : IsPure q (w - n) F' := by
  rw [isPure_iff_forall_mem_aroots (AlgebraicClosure K),
    B.aroots_charpoly_eq_map_div_of_compl₁₂_eq_smul _ h hc.ne_zero, Multiset.forall_mem_map_iff]
  intro α hα
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact ((isWeilNumber_map_iff _).mpr hc).mul (hF.isWeilNumber_of_mem_aroots hα).inv

/-- **Mixedness under a perfect pairing.** If `B` is perfect, `B (F x) (F' y) = c • B x y` with `c`
a Weil `q`-number and `F` is mixed, then `F'` is mixed. -/
theorem IsMixed.of_compl₁₂_eq_smul (hF : IsMixed q F) (B : V →ₗ[K] V' →ₗ[K] K) [B.IsPerfPair]
    (h : B.compl₁₂ F F' = c • B) (hc : IsWeilNumber q w c) : IsMixed q F' := by
  rw [isMixed_iff_forall_mem_aroots (AlgebraicClosure K),
    B.aroots_charpoly_eq_map_div_of_compl₁₂_eq_smul _ h hc.ne_zero, Multiset.forall_mem_map_iff]
  intro α hα
  obtain ⟨m, hm⟩ := hF.exists_isWeilNumber_of_mem_aroots hα
  rw [div_eq_mul_inv]
  exact ⟨_, ((isWeilNumber_map_iff _).mpr hc).mul hm.inv⟩

end TauCeti

namespace LinearMap

/-- If `B` is perfect, `B (F x) (F' y) = c • B x y` and `c` is a Weil `q`-number of weight `w`,
then `F'` is pure of weight `w - n` exactly when `F` is pure of weight `n`. -/
theorem isPure_iff_of_compl₁₂_eq_smul (h : B.compl₁₂ F F' = c • B) (hc : IsWeilNumber q w c) :
    IsPure q (w - n) F' ↔ IsPure q n F :=
  ⟨fun h' ↦ by simpa using h'.of_compl₁₂_eq_smul B.flip (flip_compl₁₂_eq_smul h) hc,
    fun hF ↦ hF.of_compl₁₂_eq_smul B h hc⟩

/-- If `B` is perfect and `B (F x) (F' y) = c • B x y` with `c` a Weil `q`-number, then `F'` is
mixed exactly when `F` is. -/
theorem isMixed_iff_of_compl₁₂_eq_smul (h : B.compl₁₂ F F' = c • B) (hc : IsWeilNumber q w c) :
    IsMixed q F' ↔ IsMixed q F :=
  ⟨fun hF' ↦ hF'.of_compl₁₂_eq_smul B.flip (flip_compl₁₂_eq_smul h) hc,
    fun hF ↦ hF.of_compl₁₂_eq_smul B h hc⟩

/-- **Weights under a perfect pairing.** If `B` is perfect, `B (F x) (F' y) = c • B x y`, `c` is a
Weil `q`-number of weight `w` and `F` is mixed, then the weights of `F'` are the `w - n` for the
weights `n` of `F`, with multiplicity. -/
theorem weightMultiset_of_compl₁₂_eq_smul (h : B.compl₁₂ F F' = c • B) (hc : IsWeilNumber q w c)
    (hF : IsMixed q F) : weightMultiset q F' = (weightMultiset q F).map (w - ·) := by
  rw [weightMultiset_def, B.aroots_charpoly_eq_map_div_of_compl₁₂_eq_smul _ h hc.ne_zero,
    weightMultiset_def, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun α hα ↦ ?_
  obtain ⟨m, hm⟩ := hF.exists_isWeilNumber_of_mem_aroots hα
  rw [Function.comp_apply, Function.comp_apply, hm.weilWeight_eq, div_eq_mul_inv,
    sub_eq_add_neg]
  exact (((isWeilNumber_map_iff _).mpr hc).mul hm.inv).weilWeight_eq

end LinearMap

end Pure

/-! ### `ι`-weights -/

section IotaWeight

variable {Ω : Type*} [Field Ω] [Algebra K Ω] (ι : Ω →+* ℂ)

namespace LinearMap

/-- **`ι`-weights under a perfect pairing.** If `B` is perfect and `B (F x) (F' y) = c • B x y`
with `c ≠ 0`, then for every field embedding `ι : Ω → ℂ` of a field over `K`, the `ι`-weights of
the characteristic roots of `F'` in `Ω` are the `ι`-weight of `c` minus those of `F`, with
multiplicity. -/
theorem map_iotaWeight_aroots_charpoly_of_compl₁₂_eq_smul (h : B.compl₁₂ F F' = c • B)
    (hc : c ≠ 0) (q : ℝ) :
    (F'.charpoly.aroots Ω).map (iotaWeight ι q) =
      (F.charpoly.aroots Ω).map (iotaWeight ι q (algebraMap K Ω c) - iotaWeight ι q ·) := by
  rw [B.aroots_charpoly_eq_map_div_of_compl₁₂_eq_smul _ h hc, Multiset.map_map]
  refine Multiset.map_congr rfl fun α hα ↦
    iotaWeight_div ((FaithfulSMul.algebraMap_eq_zero_iff K Ω).not.mpr hc) ?_
  rintro rfl
  exact zero_notMem_aroots_charpoly (B.isUnit_of_compl₁₂_eq_smul h hc) Ω hα

variable {ι}

/-- **`ι`-purity under a perfect pairing.** If `B` is perfect, `B (F x) (F' y) = c • B x y`, `c` is
`ι`-pure of weight `γ` for a field embedding `ι : Ω → ℂ` of a field over `K`, and the
characteristic roots of `F` in `Ω` are all `ι`-pure of weight `δ`, then those of `F'` are all
`ι`-pure of weight `γ - δ`. -/
theorem forall_isIotaPure_aroots_charpoly_of_compl₁₂_eq_smul (h : B.compl₁₂ F F' = c • B)
    {q γ δ : ℝ} (hc : IsIotaPure ι q γ (algebraMap K Ω c))
    (hF : ∀ α ∈ F.charpoly.aroots Ω, IsIotaPure ι q δ α) :
    ∀ β ∈ F'.charpoly.aroots Ω, IsIotaPure ι q (γ - δ) β := by
  have hc₀ : c ≠ 0 := fun h₀ ↦ hc.ne_zero (by rw [h₀, map_zero])
  rw [B.aroots_charpoly_eq_map_div_of_compl₁₂_eq_smul _ h hc₀, Multiset.forall_mem_map_iff]
  exact fun α hα ↦ hc.div (hF α hα)

/-- If `B` is perfect, `B (F x) (F' y) = c • B x y` and `c` is `ι`-pure of weight `γ` for a field
embedding `ι : Ω → ℂ` of a field over `K`, then the characteristic roots of `F'` in `Ω` are all
`ι`-pure of weight `γ - δ` exactly when those of `F` are all `ι`-pure of weight `δ`. -/
theorem forall_isIotaPure_aroots_charpoly_iff_of_compl₁₂_eq_smul (h : B.compl₁₂ F F' = c • B)
    {q γ δ : ℝ} (hc : IsIotaPure ι q γ (algebraMap K Ω c)) :
    (∀ β ∈ F'.charpoly.aroots Ω, IsIotaPure ι q (γ - δ) β) ↔
      ∀ α ∈ F.charpoly.aroots Ω, IsIotaPure ι q δ α :=
  ⟨fun h' ↦ by
    simpa using forall_isIotaPure_aroots_charpoly_of_compl₁₂_eq_smul B.flip
      (flip_compl₁₂_eq_smul h) hc h',
    forall_isIotaPure_aroots_charpoly_of_compl₁₂_eq_smul B h hc⟩

end LinearMap

end IotaWeight

/-! ### Examples -/

/- Poincaré duality for the projective line over `𝔽₂`: the cup product pairs `H⁰ = ℚ` with
`H² = ℚ(-1)` into `H²`. Geometric Frobenius acts by `1` on `H⁰` and by `2` on `H²`, so the pairing
(multiplication on `ℚ`, with `F = 2` and `F' = 1`) is scaled by `c = 2`, a Weil `2`-number of
weight `2`. As `F` is pure of weight `2`, `F'` is pure of weight `2 - 2 = 0`. -/
example : IsPure (2 : ℝ) 0 (1 : End ℚ ℚ) := by
  have h : (LinearMap.mul ℚ ℚ).compl₁₂ ((2 : ℚ) • 1 : End ℚ ℚ) 1 = (2 : ℚ) • LinearMap.mul ℚ ℚ := by
    ext
    simp
  have h2 : IsWeilNumber (2 : ℝ) 2 (2 : ℚ) := by
    simpa using isWeilNumber_ratCast (K := ℚ) (q := 2) (by norm_num)
  simpa using (isPure_smul_one (V := ℚ) h2).of_compl₁₂_eq_smul (LinearMap.mul ℚ ℚ) h h2
