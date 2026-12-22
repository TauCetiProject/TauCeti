/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight

/-!
# Bar-invariant integral bases of modules over a quantized enveloping algebra

Let `M` be a module over the quantized enveloping algebra `U` over a field `K`, let `σ` be an
endomorphism of `K`, and let `K` be an algebra over a ring `A`. A *bar-invariant integral basis* of
`M` is a `K`-basis `b` of weight vectors with a `σ`-semilinear map `ψ : M → M` such that

* the `A`-span of `b` is stable under the divided powers `Eᵢ^(n)` and `Fᵢ^(n)`;
* `ψ (Eᵢ m) = Eᵢ ψ m`, `ψ (Fᵢ m) = Fᵢ ψ m` and `ψ (K_y m) = K_(-y) ψ m`;
* `ψ` fixes every `b j`.

For `K = ℚ(v)`, `q = v`, `σ : v ↦ v⁻¹` and `A = ℤ[v, v⁻¹]` or `ℚ[v, v⁻¹]`, these are conditions
(a), (b) and (c) in Lusztig's definition of a based module. That definition also requires that `M`
is integrable, and condition (d), that the basis is a basis at `v = ∞`. Neither is part of the
definition here.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis`: bar-invariant integral bases.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.of_basis`: it is enough to check the conditions on
  the vectors of the basis.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.map_quantumDividedPower_e_smul`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.map_quantumDividedPower_f_smul`: `ψ` commutes with
  the divided powers if `σ q = q⁻¹`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.tower_top`: change of the ring `A`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.directSum`: direct sums.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  27.1.2.
* H. Bao and W. Wang, *Canonical bases in tensor products revisited*, Amer. J. Math. 138 (2016),
  §2.1.
-/

public section

open Module Submodule

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {M I : Type*} [AddCommGroup M] [Module K M]

/-- **Bar-invariant integral bases**: conditions (a), (b) and (c) in the definition of a based
module. The basis `b` consists of weight vectors, its `A`-span is stable under the divided powers of
the `Eᵢ` and `Fᵢ`, and the `σ`-semilinear map `ψ` fixes `b`, commutes with the `Eᵢ` and `Fᵢ`, and
satisfies `ψ (K_y m) = K_(-y) ψ m`.

This is weaker than a based module: neither integrability of `M` nor condition (d), that `b` is a
basis at `v = ∞`, is required. -/
structure IsBarBasis (D : CartanDatum ι X Y) (q : K) [Module (QuantizedEnvelopingAlgebra D q) M]
    [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] (A : Type*) [CommRing A] [Algebra A K]
    [Module A M] [IsScalarTower A K M] {σ : K →+* K} (ψ : M →ₛₗ[σ] M) (b : Basis I K M) : Prop where
  exists_mem_weightSpace : ∀ j, ∃ μ, b j ∈ weightSpace D q M μ
  e_smul_mem : ∀ i n, ∀ x ∈ span A (Set.range b),
    quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n • x ∈ span A (Set.range b)
  f_smul_mem : ∀ i n, ∀ x ∈ span A (Set.range b),
    quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • x ∈ span A (Set.range b)
  map_e_smul : ∀ i m, ψ (e D q i • m) = e D q i • ψ m
  map_f_smul : ∀ i m, ψ (f D q i • m) = f D q i • ψ m
  map_k_smul : ∀ y m, ψ (k D q y • m) = k D q (-y) • ψ m
  map_basis : ∀ j, ψ (b j) = b j

namespace IsBarBasis

variable {D : CartanDatum ι X Y} {q : K} [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] {A : Type*} [CommRing A] [Algebra A K]
  [Module A M] [IsScalarTower A K M] {σ : K →+* K} {ψ : M →ₛₗ[σ] M} {b : Basis I K M}

/-- The bar map of a bar-invariant integral basis is determined by the basis. -/
theorem eq_of_isBarBasis (h : IsBarBasis D q A ψ b) {ψ' : M →ₛₗ[σ] M}
    (h' : IsBarBasis D q A ψ' b) : ψ = ψ' :=
  b.ext fun j => (h.map_basis j).trans (h'.map_basis j).symm

/-- The span over `A` of a set is stable under an element of `U` that maps the set into it. -/
private theorem smul_mem_span {S T : Set M} {u : QuantizedEnvelopingAlgebra D q}
    (h : ∀ x ∈ S, u • x ∈ span A T) {x : M} (hx : x ∈ span A S) : u • x ∈ span A T := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [← algebraMap_smul K a x, smul_comm, algebraMap_smul]
    exact Submodule.smul_mem _ _ hx

/-- It is enough to check the conditions on the vectors of the basis. -/
private theorem of_forall_basis (hw : ∀ j, ∃ μ, b j ∈ weightSpace D q M μ)
    (he : ∀ i n j, quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n • b j ∈
      span A (Set.range b))
    (hf : ∀ i n j, quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • b j ∈
      span A (Set.range b))
    (hψe : ∀ i j, ψ (e D q i • b j) = e D q i • b j)
    (hψf : ∀ i j, ψ (f D q i • b j) = f D q i • b j)
    (hψk : ∀ y j, ψ (k D q y • b j) = k D q (-y) • b j) (hψ : ∀ j, ψ (b j) = b j) :
    IsBarBasis D q A ψ b where
  exists_mem_weightSpace := hw
  e_smul_mem i n _ hx := smul_mem_span (by rintro _ ⟨j, rfl⟩; exact he i n j) hx
  f_smul_mem i n _ hx := smul_mem_span (by rintro _ ⟨j, rfl⟩; exact hf i n j) hx
  map_e_smul i := LinearMap.congr_fun (b.ext (f₁ := ψ.comp (Algebra.lsmul K K M (e D q i)))
    (f₂ := (Algebra.lsmul K K M (e D q i)).comp ψ) fun j => by simp [hψ, hψe])
  map_f_smul i := LinearMap.congr_fun (b.ext (f₁ := ψ.comp (Algebra.lsmul K K M (f D q i)))
    (f₂ := (Algebra.lsmul K K M (f D q i)).comp ψ) fun j => by simp [hψ, hψf])
  map_k_smul y := LinearMap.congr_fun (b.ext (f₁ := ψ.comp (Algebra.lsmul K K M (k D q y)))
    (f₂ := (Algebra.lsmul K K M (k D q (-y))).comp ψ) fun j => by simp [hψ, hψk])
  map_basis := hψ

/-- **Criterion.** If `σ q = q⁻¹`, it is enough to check the conditions on the vectors of the basis.
The condition on the torus is then automatic. -/
theorem of_basis (hσ : σ q = q⁻¹) (hw : ∀ j, ∃ μ, b j ∈ weightSpace D q M μ)
    (he : ∀ i n j, quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n • b j ∈
      span A (Set.range b))
    (hf : ∀ i n j, quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • b j ∈
      span A (Set.range b))
    (hψe : ∀ i j, ψ (e D q i • b j) = e D q i • b j)
    (hψf : ∀ i j, ψ (f D q i • b j) = f D q i • b j) (hψ : ∀ j, ψ (b j) = b j) :
    IsBarBasis D q A ψ b := by
  refine of_forall_basis hw he hf hψe hψf (fun y j => ?_) hψ
  obtain ⟨μ, hμ⟩ := hw j
  simp [hψ, mem_weightSpace.mp hμ y, mem_weightSpace.mp hμ (-y), hσ]

section DividedPower

variable (h : IsBarBasis D q A ψ b) (hσ : σ q = q⁻¹)
include h hσ

omit [CommRing A] [Algebra A K] [Module A M] [IsScalarTower A K M] h in
/-- An operator that commutes with `ψ` has divided powers that commute with `ψ`. -/
private theorem map_quantumDividedPower_smul {u : QuantizedEnvelopingAlgebra D q}
    (hu : ∀ m, ψ (u • m) = u • ψ m) (d n : ℕ) (m : M) :
    ψ (quantumDividedPower (q ^ d) u n • m) = quantumDividedPower (q ^ d) u n • ψ m := by
  have hpow (n : ℕ) (m : M) : ψ (u ^ n • m) = u ^ n • ψ m := by
    induction n generalizing m with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, ih, hu, mul_smul]
  rw [quantumDividedPower_def, smul_assoc, smul_assoc, map_smulₛₗ, hpow, map_inv₀,
    RingHom.map_quantumFactorial, map_pow, hσ, inv_pow, quantumFactorial_inv]

/-- `ψ` commutes with the divided powers of `Eᵢ`. -/
theorem map_quantumDividedPower_e_smul (i : ι) (n : ℕ) (m : M) :
    ψ (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n • m) =
      quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n • ψ m :=
  map_quantumDividedPower_smul hσ (h.map_e_smul i) _ n m

/-- `ψ` commutes with the divided powers of `Fᵢ`. -/
theorem map_quantumDividedPower_f_smul (i : ι) (n : ℕ) (m : M) :
    ψ (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • m) =
      quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • ψ m :=
  map_quantumDividedPower_smul hσ (h.map_f_smul i) _ n m

end DividedPower

/-- **Change of rings.** A bar-invariant integral basis over `A` is one over every `A`-algebra `A'`
between `A` and `K`. For example, `ℤ[v, v⁻¹]` can be replaced by `ℚ[v, v⁻¹]`. -/
theorem tower_top (h : IsBarBasis D q A ψ b) (A' : Type*) [CommRing A'] [Algebra A A']
    [Algebra A' K] [IsScalarTower A A' K] [Module A' M] [IsScalarTower A' K M] :
    IsBarBasis D q A' ψ b := by
  have : IsScalarTower A A' M := .of_algebraMap_smul fun a m => by
    rw [← algebraMap_smul K (algebraMap A A' a) m, ← IsScalarTower.algebraMap_apply,
      algebraMap_smul]
  have hle : span A (Set.range b) ≤ (span A' (Set.range b)).restrictScalars A :=
    span_le_restrictScalars A A' _
  exact { h with
    e_smul_mem := fun i n _ hx => smul_mem_span (by
      rintro _ ⟨j, rfl⟩
      exact hle (h.e_smul_mem i n _ (subset_span ⟨j, rfl⟩))) hx
    f_smul_mem := fun i n _ hx => smul_mem_span (by
      rintro _ ⟨j, rfl⟩
      exact hle (h.f_smul_mem i n _ (subset_span ⟨j, rfl⟩))) hx }

section DirectSum

open DirectSum

variable {S : Type*} [DecidableEq S] {P : S → Type*} {J : S → Type*} [∀ s, AddCommGroup (P s)]
  [∀ s, Module K (P s)] [∀ s, Module (QuantizedEnvelopingAlgebra D q) (P s)]
  [∀ s, IsScalarTower K (QuantizedEnvelopingAlgebra D q) (P s)] [∀ s, Module A (P s)]
  [∀ s, IsScalarTower A K (P s)] {φ : ∀ s, P s →ₛₗ[σ] P s} {c : ∀ s, Basis (J s) K (P s)}
  {Ψ : (⨁ s, P s) →ₛₗ[σ] ⨁ s, P s} {B : Basis (Σ s, J s) K (⨁ s, P s)}

/-- **Direct sums.** The union of bar-invariant integral bases of the summands is a bar-invariant
integral basis of the direct sum, for the map that acts as the given ones on the summands. -/
theorem directSum (h : ∀ s, IsBarBasis D q A (φ s) (c s))
    (hB : ∀ s j, B ⟨s, j⟩ = lof K S P s (c s j))
    (hΨ : ∀ s x, Ψ (lof K S P s x) = lof K S P s (φ s x)) : IsBarBasis D q A Ψ B := by
  have hU (s : S) (u : QuantizedEnvelopingAlgebra D q) (x : P s) :
      u • lof K S P s x = lof K S P s (u • x) :=
    ((lof (QuantizedEnvelopingAlgebra D q) S P s).map_smul u x).symm
  have hmem {s : S} {x : P s} (hx : x ∈ span A (Set.range (c s))) :
      lof K S P s x ∈ span A (Set.range B) := by
    have h1 : (lof A S P s) x ∈ (span A (Set.range (c s))).map (lof A S P s) :=
      mem_map_of_mem hx
    rw [map_span] at h1
    refine span_mono ?_ h1
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨⟨s, j⟩, hB s j⟩
  refine of_forall_basis ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s, j⟩
    obtain ⟨μ, hμ⟩ := (h s).exists_mem_weightSpace j
    exact ⟨μ, hB s j ▸ map_mem_weightSpace (lof (QuantizedEnvelopingAlgebra D q) S P s) hμ⟩
  · rintro i n ⟨s, j⟩
    rw [hB, hU]
    exact hmem ((h s).e_smul_mem i n _ (subset_span ⟨j, rfl⟩))
  · rintro i n ⟨s, j⟩
    rw [hB, hU]
    exact hmem ((h s).f_smul_mem i n _ (subset_span ⟨j, rfl⟩))
  · rintro i ⟨s, j⟩
    rw [hB, hU, hΨ, (h s).map_e_smul, (h s).map_basis]
  · rintro i ⟨s, j⟩
    rw [hB, hU, hΨ, (h s).map_f_smul, (h s).map_basis]
  · rintro y ⟨s, j⟩
    rw [hB, hU, hΨ, (h s).map_k_smul, (h s).map_basis, hU]
  · rintro ⟨s, j⟩
    rw [hB, hΨ, (h s).map_basis]

end DirectSum

end IsBarBasis

end TauCeti.QuantizedEnvelopingAlgebra
