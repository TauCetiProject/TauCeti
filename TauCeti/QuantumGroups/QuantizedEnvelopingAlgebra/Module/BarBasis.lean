/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.ChevalleyTwist
import TauCeti.Algebra.Field.Basic
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.QuantumGroups.QuantumInteger.Semilinear

/-!
# Bar-invariant integral bases of modules over a quantized enveloping algebra

Let `M` be a module over the quantized enveloping algebra `U` over a field `K`, let `σ` be an
endomorphism of `K`, and let `K` be an algebra over a commutative semiring `A`. A *bar-invariant
integral basis* of `M` is a `K`-basis `b` of weight vectors with a `σ`-semilinear map `ψ : M → M`
such that

* the `A`-span of `b` is stable under the divided powers `Eᵢ^(n)` and `Fᵢ^(n)`;
* `ψ (Eᵢ m) = Eᵢ ψ m`, `ψ (Fᵢ m) = Fᵢ ψ m` and `ψ (K_y m) = K_(-y) ψ m`;
* `ψ` fixes every `b j`.

For `K = ℚ(v)`, `q = v`, `σ : v ↦ v⁻¹` and `A = ℤ[v, v⁻¹]` or `ℚ[v, v⁻¹]`, these are conditions
(a), (b) and (c) in the definition of a based module. Lusztig defines based modules among the
finite-dimensional modules; Bao and Wang replace finite dimensionality by integrability. Both
definitions also require condition (d), that the basis is a basis at `v = ∞`. Neither a finiteness
condition, nor integrability, nor condition (d) is part of the definition here.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis`: bar-invariant integral bases.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.unique`: the basis determines `ψ`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.of_basis_of_map_k_smul`: it is enough to check the
  conditions on the vectors of the basis.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.of_basis`: if `σ q = q⁻¹` and the basis consists of
  weight vectors fixed by `ψ`, it is enough to check the conditions on `Eᵢ`, `Fᵢ` and their divided
  powers on the vectors of the basis; the condition on the `K_y` is then automatic.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.map_mem_weightSpace`: `ψ` preserves the weight
  spaces.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.involutive`: `ψ` is an involution if `σ` is one.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.map_mem_span`: `ψ` preserves the `A`-span of the
  basis if `σ` maps the image of `A` in `K` into itself.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.eq_of_sub_mem_smul`: a vector of the `A`-span that
  is fixed by `ψ` and congruent to `b j` modulo `N`, for an ideal `N` that contains no nonzero
  `σ`-fixed element of `A`, is `b j`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.map_quantumDividedPower_e_smul`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.map_quantumDividedPower_f_smul`: `ψ` commutes with
  the divided powers, with no condition on `σ`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.tower_top`: change of the semiring `A`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.directSum`: direct sums.
* `TauCeti.QuantizedEnvelopingAlgebra.isBarBasis_chevalleyTwist_iff`: a basis with a semilinear map
  is a bar-invariant integral basis of `M` if and only if it is one of the Chevalley twist of `M`.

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

/-- **Bar-invariant integral bases.** The basis `b` consists of weight vectors, its `A`-span
is stable under the divided powers of the `Eᵢ` and `Fᵢ`, and the `σ`-semilinear map `ψ` fixes `b`,
commutes with the `Eᵢ` and `Fᵢ`, and satisfies `ψ (K_y m) = K_(-y) ψ m`.

For `K = ℚ(v)`, `q = v`, `σ : v ↦ v⁻¹` and `A = ℤ[v, v⁻¹]` or `ℚ[v, v⁻¹]`, these are conditions
(a), (b) and (c) in the definition of a based module, which Lusztig gives for finite-dimensional
modules, and Bao and Wang for integrable ones. Neither finite dimensionality, nor integrability, nor
condition (d), that `b` is a basis at `v = ∞`, is required.

If `q ^ D.symmetrizer i = ±1`, then the divided powers of `Eᵢ` and `Fᵢ` with `n ≥ 1` are `0`, by the
convention `x / 0 = 0` in the quantum factorials, so the stability conditions for this `i` say
nothing. -/
structure IsBarBasis (D : CartanDatum ι X Y) (q : K) [Module (QuantizedEnvelopingAlgebra D q) M]
    [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] (A : Type*) [CommSemiring A] [Algebra A K]
    [Module A M] [IsScalarTower A K M] {σ : K →+* K} (ψ : M →ₛₗ[σ] M) (b : Basis I K M) : Prop where
  exists_mem_weightSpace : ∀ j, ∃ μ, b j ∈ weightSpace D q M μ
  quantumDividedPower_e_smul_mem : ∀ i n, ∀ x ∈ span A (Set.range b),
    quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n • x ∈ span A (Set.range b)
  quantumDividedPower_f_smul_mem : ∀ i n, ∀ x ∈ span A (Set.range b),
    quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • x ∈ span A (Set.range b)
  map_e_smul : ∀ i m, ψ (e D q i • m) = e D q i • ψ m
  map_f_smul : ∀ i m, ψ (f D q i • m) = f D q i • ψ m
  map_k_smul : ∀ y m, ψ (k D q y • m) = k D q (-y) • ψ m
  map_basis : ∀ j, ψ (b j) = b j

namespace IsBarBasis

variable {D : CartanDatum ι X Y} {q : K} [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] {A : Type*} [CommSemiring A] [Algebra A K]
  [Module A M] [IsScalarTower A K M] {σ : K →+* K} {ψ : M →ₛₗ[σ] M} {b : Basis I K M}

/-- The bar map of a bar-invariant integral basis is determined by the basis. -/
protected theorem unique (h : IsBarBasis D q A ψ b) {ψ' : M →ₛₗ[σ] M}
    (h' : IsBarBasis D q A ψ' b) : ψ = ψ' :=
  b.ext fun j => (h.map_basis j).trans (h'.map_basis j).symm

/-- The span over `A` of a set is stable under an element of `U` that maps the set into it. -/
private theorem smul_mem_span {S T : Set M} {u : QuantizedEnvelopingAlgebra D q}
    (h : ∀ x ∈ S, u • x ∈ span A T) {x : M} (hx : x ∈ span A S) : u • x ∈ span A T :=
  span_le (p := (span A T).comap ((Algebra.lsmul K K M u).restrictScalars A)).mpr h hx

/-- **Criterion.** It is enough to check the conditions on the vectors of the basis. For `σ q = q⁻¹`
the condition on the torus is automatic, see `of_basis`. The condition for `K_0 = 1` says that `ψ`
fixes the basis. -/
theorem of_basis_of_map_k_smul (hw : ∀ j, ∃ μ, b j ∈ weightSpace D q M μ)
    (he : ∀ i n j, quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n • b j ∈
      span A (Set.range b))
    (hf : ∀ i n j, quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • b j ∈
      span A (Set.range b))
    (hψe : ∀ i j, ψ (e D q i • b j) = e D q i • b j)
    (hψf : ∀ i j, ψ (f D q i • b j) = f D q i • b j)
    (hψk : ∀ y j, ψ (k D q y • b j) = k D q (-y) • b j) : IsBarBasis D q A ψ b :=
  have hψ (j : I) : ψ (b j) = b j := by simpa using hψk 0 j
  { exists_mem_weightSpace := hw
    quantumDividedPower_e_smul_mem i n _ hx :=
      smul_mem_span (by rintro _ ⟨j, rfl⟩; exact he i n j) hx
    quantumDividedPower_f_smul_mem i n _ hx :=
      smul_mem_span (by rintro _ ⟨j, rfl⟩; exact hf i n j) hx
    map_e_smul i := LinearMap.congr_fun (b.ext (f₁ := ψ.comp (Algebra.lsmul K K M (e D q i)))
      (f₂ := (Algebra.lsmul K K M (e D q i)).comp ψ) fun j => by simp [hψ, hψe])
    map_f_smul i := LinearMap.congr_fun (b.ext (f₁ := ψ.comp (Algebra.lsmul K K M (f D q i)))
      (f₂ := (Algebra.lsmul K K M (f D q i)).comp ψ) fun j => by simp [hψ, hψf])
    map_k_smul y := LinearMap.congr_fun (b.ext (f₁ := ψ.comp (Algebra.lsmul K K M (k D q y)))
      (f₂ := (Algebra.lsmul K K M (k D q (-y))).comp ψ) fun j => by simp [hψ, hψk])
    map_basis := hψ }

/-- **Criterion.** If `σ q = q⁻¹` and `ψ` fixes the vectors of `b`, which are weight vectors, it is
enough to check the conditions on `Eᵢ`, `Fᵢ` and their divided powers on the vectors of `b`. The
condition on the torus is then automatic. -/
theorem of_basis (hσ : σ q = q⁻¹) (hw : ∀ j, ∃ μ, b j ∈ weightSpace D q M μ)
    (he : ∀ i n j, quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n • b j ∈
      span A (Set.range b))
    (hf : ∀ i n j, quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • b j ∈
      span A (Set.range b))
    (hψe : ∀ i j, ψ (e D q i • b j) = e D q i • b j)
    (hψf : ∀ i j, ψ (f D q i • b j) = f D q i • b j) (hψ : ∀ j, ψ (b j) = b j) :
    IsBarBasis D q A ψ b := by
  refine of_basis_of_map_k_smul hw he hf hψe hψf fun y j => ?_
  obtain ⟨μ, hμ⟩ := hw j
  simp [hψ, mem_weightSpace.mp hμ y, mem_weightSpace.mp hμ (-y), hσ]

/-- `ψ` preserves the weight spaces. -/
theorem map_mem_weightSpace (h : IsBarBasis D q A ψ b) {μ : X} {m : M}
    (hm : m ∈ weightSpace D q M μ) : ψ m ∈ weightSpace D q M μ := by
  rw [← b.linearCombination_repr m, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine sum_mem fun j hj => ?_
  rw [map_smulₛₗ, h.map_basis]
  exact Submodule.smul_mem _ _
    (mem_weightSpace_of_repr_ne_zero h.exists_mem_weightSpace hm (Finsupp.mem_support_iff.mp hj))

/-- If `σ` is an involution, then so is `ψ`. -/
theorem involutive (h : IsBarBasis D q A ψ b) (hσ : Function.Involutive σ) :
    Function.Involutive ψ := fun m => by
  have hσ' (c : K) : σ (σ c) = c := hσ c
  rw [← b.linearCombination_repr m, Finsupp.linearCombination_apply, Finsupp.sum]
  simp [map_sum, h.map_basis, hσ']

/-- If `σ` maps the image of `A` in `K` into itself, then `ψ` preserves the `A`-span of the basis.
For `σ : v ↦ v⁻¹` this applies to `A = ℤ[v, v⁻¹]` and `A = ℚ[v, v⁻¹]`. -/
theorem map_mem_span (h : IsBarBasis D q A ψ b)
    (hσ : ∀ a : A, ∃ a' : A, algebraMap A K a' = σ (algebraMap A K a)) {x : M}
    (hx : x ∈ span A (Set.range b)) : ψ x ∈ span A (Set.range b) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [h.map_basis]
    exact subset_span ⟨j, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    obtain ⟨a', ha'⟩ := hσ a
    rw [← algebraMap_smul K a x, map_smulₛₗ, ← ha', algebraMap_smul]
    exact Submodule.smul_mem _ _ hx

/-- The coordinates of a combination of the basis vectors with coefficients in a ring `S` over which
`K` is an algebra. -/
private theorem repr_sum_smul {S : Type*} [CommRing S] [Algebra S K] [Module S M]
    [IsScalarTower S K M] (b : Basis I K M) (c : I →₀ S) (l : I) :
    b.repr (c.sum fun i a => a • b i) l = algebraMap S K (c l) := by
  have h : (c.sum fun i a => a • b i) =
      Finsupp.linearCombination K b (c.mapRange (algebraMap S K) (map_zero _)) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    simp
  rw [h, b.repr_linearCombination, Finsupp.mapRange_apply]

/-- **Uniqueness of invariant lifts.** Let `K` be an algebra over the ring `O`, and let `N` be an
ideal of `O` such that `0` is the only element of `K` that is fixed by `σ` and lies both in the
image of `A` and in the image of `N`. If a vector `x` of the `A`-span of the basis is fixed by `ψ`
and congruent to `b j` modulo `N` times the `O`-span of the basis, then `x = b j`. -/
theorem eq_of_sub_mem_smul {A O : Type*} [CommRing A] [Algebra A K] [Module A M]
    [IsScalarTower A K M] [CommRing O] [Algebra O K] [Module O M] [IsScalarTower O K M]
    (h : IsBarBasis D q A ψ b) {N : Ideal O}
    (hN : ∀ a : A, ∀ p ∈ N, algebraMap A K a = algebraMap O K p →
      σ (algebraMap A K a) = algebraMap A K a → algebraMap A K a = 0)
    {x : M} {j : I} (hx : x ∈ span A (Set.range b)) (hψ : ψ x = x)
    (hxj : x - b j ∈ N • span O (Set.range b)) : x = b j := by
  have hyA : x - b j ∈ span A (Set.range b) := sub_mem hx (subset_span ⟨j, rfl⟩)
  have hyψ : ψ (x - b j) = x - b j := by rw [map_sub, hψ, h.map_basis]
  refine sub_eq_zero.mp (b.ext_elem fun l => ?_)
  -- The coordinate of `x - b j` at `l` comes from `A` and from `N`, and it is fixed by `σ`.
  have hσ : b.repr (x - b j) l = σ (b.repr (x - b j) l) := by
    have h1 := LinearMap.repr_apply_of_forall_apply_eq_smul (Φ := ψ) (a := fun _ => 1) (b := b)
      (b' := b) (fun m => by rw [one_smul, h.map_basis]) (x - b j) l
    rwa [hyψ, mul_one] at h1
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hyA
  obtain ⟨d, hd, hd'⟩ := (mem_ideal_smul_span_iff_exists_sum N b _).mp hxj
  have hcl := hc ▸ repr_sum_smul b c l
  have hdl := hd' ▸ repr_sum_smul b d l
  rw [map_zero, zero_apply, hcl]
  exact hN _ _ (hd l) (hcl.symm.trans hdl) (by rw [← hcl, ← hσ])

/-! ### Divided powers -/

/-- The equations that the torus and the commutator `[Eᵢ, Fᵢ]` give on two weight vectors whose
weights differ by `αᵢ`: here `t = qᵢ`, `s = σ qᵢ`, and `u`, `u t²` are the eigenvalues of `Kᵢ`. -/
private theorem eq_or_eq_inv_of_commutator {t s u : K} (ht : t ≠ 0) (hu : u ≠ 0)
    (ht2 : t ^ 2 ≠ 1) (hs : s ^ 2 = (t ^ 2)⁻¹)
    (h1 : (s - s⁻¹)⁻¹ * (u⁻¹ - u) = (t - t⁻¹)⁻¹ * (u - u⁻¹))
    (h2 : (s - s⁻¹)⁻¹ * ((u * t ^ 2)⁻¹ - u * t ^ 2) =
      (t - t⁻¹)⁻¹ * (u * t ^ 2 - (u * t ^ 2)⁻¹)) : s = t ∨ s = t⁻¹ := by
  rw [← inv_pow] at hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | hs'
  · exact Or.inr h
  have hδ : t - t⁻¹ ≠ 0 := (sub_inv_eq_zero_iff ht).not.mpr ht2
  have hd : s - s⁻¹ = t - t⁻¹ := by rw [hs', inv_neg, inv_inv]; ring
  rw [hd] at h1 h2
  have h1' := mul_left_cancel₀ (inv_ne_zero hδ) h1
  have h2' := mul_left_cancel₀ (inv_ne_zero hδ) h2
  have e1 : 2 * (u ^ 2 - 1) = 0 := by field_simp at h1'; linear_combination -h1'
  have e2 : 2 * (u ^ 2 * t ^ 4 - 1) = 0 := by field_simp at h2'; linear_combination -h2'
  have e3 : (t ^ 2 - 1) * (2 * (t ^ 2 + 1)) = 0 := by linear_combination e2 - t ^ 4 * e1
  rcases mul_eq_zero.mp ((mul_eq_zero.mp e3).resolve_left (sub_ne_zero.mpr ht2)) with h0 | h0
  · exact Or.inr (by rw [hs']; linear_combination -t⁻¹ * h0)
  · exact Or.inl (by rw [hs']; field_simp; linear_combination -h0)

/-- If two vectors of the basis have weights that differ by `αᵢ`, then `σ qᵢ` is `qᵢ` or `qᵢ⁻¹`. -/
private theorem map_parameter_eq (h : IsBarBasis D q A ψ b) {i : ι} {j l : I} {μ : X}
    (hj : b j ∈ weightSpace D q M μ) (hl : b l ∈ weightSpace D q M (μ + D.root i)) :
    σ (q ^ D.symmetrizer i) = q ^ D.symmetrizer i ∨
      σ (q ^ D.symmetrizer i) = (q ^ D.symmetrizer i)⁻¹ := by
  -- The torus and the commutator on one vector of the basis.
  have key {j : I} {μ : X} (hj : b j ∈ weightSpace D q M μ) :
      σ (q ^ D.symmetrizer i) ^ D.pairing μ (D.coroot i) =
          ((q ^ D.symmetrizer i) ^ D.pairing μ (D.coroot i))⁻¹ ∧
        (σ (q ^ D.symmetrizer i) - (σ (q ^ D.symmetrizer i))⁻¹)⁻¹ *
            (((q ^ D.symmetrizer i) ^ D.pairing μ (D.coroot i))⁻¹ -
              (q ^ D.symmetrizer i) ^ D.pairing μ (D.coroot i)) =
          (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ *
            ((q ^ D.symmetrizer i) ^ D.pairing μ (D.coroot i) -
              ((q ^ D.symmetrizer i) ^ D.pairing μ (D.coroot i))⁻¹) := by
    have hK := simpleK_smul_of_mem_weightSpace hj i
    have hK' := simpleKInv_smul_of_mem_weightSpace hj i
    rw [zpow_neg] at hK'
    have h1 : σ (q ^ D.symmetrizer i) ^ D.pairing μ (D.coroot i) =
        ((q ^ D.symmetrizer i) ^ D.pairing μ (D.coroot i))⁻¹ := by
      have h0 := h.map_k_smul (D.simpleTorus i) (b j)
      rw [← simpleK_def, ← simpleKInv_def, hK, h.map_basis, hK', map_smulₛₗ, h.map_basis,
        map_zpow₀] at h0
      exact smul_left_injective K (b.ne_zero j) h0
    refine ⟨h1, smul_left_injective K (b.ne_zero j) ?_⟩
    have hc : (e D q i * f D q i - f D q i * e D q i) • b j =
        ((q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ *
          ((q ^ D.symmetrizer i) ^ D.pairing μ (D.coroot i) -
            ((q ^ D.symmetrizer i) ^ D.pairing μ (D.coroot i))⁻¹)) • b j := by
      rw [e_mul_f_sub_f_mul_e_self, smul_assoc, sub_smul, hK, hK', ← sub_smul, smul_smul]
    have hψ : ψ ((e D q i * f D q i - f D q i * e D q i) • b j) =
        (e D q i * f D q i - f D q i * e D q i) • b j := by
      simp only [sub_smul, mul_smul, map_sub, h.map_e_smul, h.map_f_smul, h.map_basis]
    rw [hc, map_smulₛₗ, h.map_basis] at hψ
    simpa only [map_mul, map_inv₀, map_sub, map_zpow₀, h1, inv_inv] using hψ
  rcases eq_or_ne (q ^ D.symmetrizer i) 0 with ht | ht
  · exact Or.inl (by rw [ht, map_zero])
  by_cases ht2 : (q ^ D.symmetrizer i) ^ 2 = 1
  · rcases sq_eq_one_iff.mp ht2 with h0 | h0 <;> rw [h0] <;> simp
  obtain ⟨hj1, hj2⟩ := key hj
  obtain ⟨hl1, hl2⟩ := key hl
  have hp : D.pairing (μ + D.root i) (D.coroot i) = D.pairing μ (D.coroot i) + 2 := by simp
  have hs0 : σ (q ^ D.symmetrizer i) ≠ 0 := (map_ne_zero σ).mpr ht
  rw [hp, zpow_add₀ ht, zpow_add₀ hs0, hj1, mul_inv] at hl1
  rw [hp, zpow_add₀ ht] at hl2
  exact eq_or_eq_inv_of_commutator ht (zpow_ne_zero _ ht) ht2
    (by exact_mod_cast mul_left_cancel₀ (inv_ne_zero (zpow_ne_zero _ ht)) hl1) hj2
    (by exact_mod_cast hl2)

/-- `ψ` commutes with the divided powers of an element `x` with which it commutes, if `σ qᵢ` is `qᵢ`
or `qᵢ⁻¹` whenever `x` acts nontrivially. -/
private theorem map_quantumDividedPower_smul_of {x : QuantizedEnvelopingAlgebra D q}
    (hx : ∀ m, ψ (x • m) = x • ψ m) {t : K}
    (ht : ∀ j, x • b j ≠ 0 → σ t = t ∨ σ t = t⁻¹) (n : ℕ) (m : M) :
    ψ (quantumDividedPower t x n • m) = quantumDividedPower t x n • ψ m := by
  rw [ψ.map_quantumDividedPower_smul hx]
  by_cases h0 : ∃ j, x • b j ≠ 0
  · obtain ⟨j, hj⟩ := h0
    rcases ht j hj with h1 | h1 <;> simp [h1]
  -- Now `x` acts as zero, so the parameter does not matter.
  push Not at h0
  have hx0 : Algebra.lsmul K K M x = 0 := b.ext fun j => by simpa using h0 j
  have hx1 (m : M) : x • m = 0 := LinearMap.congr_fun hx0 m
  cases n with
  | zero => simp
  | succ n => simp only [quantumDividedPower_def, pow_succ, smul_assoc, mul_smul, hx1, smul_zero]

/-- `ψ` commutes with the divided powers of `Eᵢ`. -/
theorem map_quantumDividedPower_e_smul (h : IsBarBasis D q A ψ b) (i : ι) (n : ℕ) (m : M) :
    ψ (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n • m) =
      quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n • ψ m := by
  refine map_quantumDividedPower_smul_of (b := b) (h.map_e_smul i) (fun j hj => ?_) n m
  obtain ⟨μ, hμ⟩ := h.exists_mem_weightSpace j
  obtain ⟨l, hl⟩ := Finsupp.ne_iff.mp (b.repr.map_ne_zero_iff.mpr hj)
  exact h.map_parameter_eq hμ
    (mem_weightSpace_of_repr_ne_zero h.exists_mem_weightSpace (e_smul_mem_weightSpace hμ i) hl)

/-- `ψ` commutes with the divided powers of `Fᵢ`. -/
theorem map_quantumDividedPower_f_smul (h : IsBarBasis D q A ψ b) (i : ι) (n : ℕ) (m : M) :
    ψ (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • m) =
      quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • ψ m := by
  refine map_quantumDividedPower_smul_of (b := b) (h.map_f_smul i) (fun j hj => ?_) n m
  obtain ⟨μ, hμ⟩ := h.exists_mem_weightSpace j
  obtain ⟨l, hl⟩ := Finsupp.ne_iff.mp (b.repr.map_ne_zero_iff.mpr hj)
  exact h.map_parameter_eq
    (mem_weightSpace_of_repr_ne_zero h.exists_mem_weightSpace (f_smul_mem_weightSpace hμ i) hl)
    (by rwa [sub_add_cancel])

/-- **Change of scalars.** A bar-invariant integral basis over `A` is one over every `A`-algebra
`A'` between `A` and `K`. For example, `ℤ[v, v⁻¹]` can be replaced by `ℚ[v, v⁻¹]`. -/
theorem tower_top (h : IsBarBasis D q A ψ b) (A' : Type*) [CommSemiring A'] [Algebra A A']
    [Algebra A' K] [IsScalarTower A A' K] [Module A' M] [IsScalarTower A' K M] :
    IsBarBasis D q A' ψ b := by
  have : IsScalarTower A A' M := .to₁₂₄ A A' K M
  have hle : span A (Set.range b) ≤ (span A' (Set.range b)).restrictScalars A :=
    span_le_restrictScalars A A' _
  exact { h with
    quantumDividedPower_e_smul_mem := fun i n _ hx => smul_mem_span (by
      rintro _ ⟨j, rfl⟩
      exact hle (h.quantumDividedPower_e_smul_mem i n _ (subset_span ⟨j, rfl⟩))) hx
    quantumDividedPower_f_smul_mem := fun i n _ hx => smul_mem_span (by
      rintro _ ⟨j, rfl⟩
      exact hle (h.quantumDividedPower_f_smul_mem i n _ (subset_span ⟨j, rfl⟩))) hx }

section DirectSum

open _root_.DirectSum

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
  -- The inclusion of a summand does not depend on the ring over which it is linear.
  have hlof (s : S) (x : P s) :
      lof K S P s x = lof (QuantizedEnvelopingAlgebra D q) S P s x := by
    rw [lof_eq_of, lof_eq_of]
  have hU (s : S) (u : QuantizedEnvelopingAlgebra D q) (x : P s) :
      u • lof K S P s x = lof K S P s (u • x) := by
    rw [hlof, hlof, map_smul]
  have hmem {s : S} {x : P s} (hx : x ∈ span A (Set.range (c s))) :
      lof K S P s x ∈ span A (Set.range B) := by
    have h1 : Set.MapsTo (lof A S P s) (Set.range (c s)) (Set.range B) := by
      rintro _ ⟨j, rfl⟩
      exact ⟨⟨s, j⟩, by rw [hB, lof_eq_of, lof_eq_of]⟩
    simpa only [lof_eq_of, SetLike.mem_coe] using mapsTo_span h1 hx
  refine of_basis_of_map_k_smul ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s, j⟩
    obtain ⟨μ, hμ⟩ := (h s).exists_mem_weightSpace j
    refine ⟨μ, ?_⟩
    rw [hB, hlof]
    exact QuantizedEnvelopingAlgebra.map_mem_weightSpace
      (lof (QuantizedEnvelopingAlgebra D q) S P s) hμ
  · rintro i n ⟨s, j⟩
    rw [hB, hU]
    exact hmem ((h s).quantumDividedPower_e_smul_mem i n _ (subset_span ⟨j, rfl⟩))
  · rintro i n ⟨s, j⟩
    rw [hB, hU]
    exact hmem ((h s).quantumDividedPower_f_smul_mem i n _ (subset_span ⟨j, rfl⟩))
  · rintro i ⟨s, j⟩
    rw [hB, hU, hΨ, (h s).map_e_smul, (h s).map_basis]
  · rintro i ⟨s, j⟩
    rw [hB, hU, hΨ, (h s).map_f_smul, (h s).map_basis]
  · rintro y ⟨s, j⟩
    rw [hB, hU, hΨ, (h s).map_k_smul, (h s).map_basis, hU]

end DirectSum

end IsBarBasis

section ChevalleyTwist

variable {D : CartanDatum ι X Y} {q : K} [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] {A : Type*} [CommSemiring A] [Algebra A K]
  [Module A M] [IsScalarTower A K M] [Module A (ChevalleyTwist D q M)]
  [IsScalarTower A K (ChevalleyTwist D q M)] {σ : K →+* K} {ψ : M →ₛₗ[σ] M} {b : Basis I K M}

local notation "ω" => chevalleyTwist D q M

/-- **The Chevalley twist.** The basis `b` with the map `ψ` is a bar-invariant integral basis of the
Chevalley twist of `M` if and only if it is one of `M`. Here `b` and `ψ` are transported along the
identity map from `M` to its twist. -/
@[simp]
theorem isBarBasis_chevalleyTwist_iff :
    IsBarBasis D q A ((ω).toLinearMap.comp (ψ.comp (ω).symm.toLinearMap)) (b.map ω) ↔
      IsBarBasis D q A ψ b := by
  have hmem {x : M} : ω x ∈ span A (Set.range (b.map ω)) ↔ x ∈ span A (Set.range b) := by
    rw [b.coe_map, Set.range_comp]
    -- The restriction of `ω` to `A` is the same function as `ω`.
    exact apply_mem_span_image_iff_mem_span (f := ((ω).restrictScalars A).toLinearMap)
      ((ω).restrictScalars A).injective
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hψ (j : I) : ψ (b j) = b j := by simpa using h.map_basis j
    refine .of_basis_of_map_k_smul (fun j => ?_) (fun i n j => ?_) (fun i n j => ?_)
      (fun i j => ?_) (fun i j => ?_) fun y j => ?_
    · obtain ⟨μ, hμ⟩ := h.exists_mem_weightSpace j
      exact ⟨-μ, by simpa only [b.map_apply, chevalleyTwist_mem_weightSpace_iff] using hμ⟩
    · simpa [hmem] using h.quantumDividedPower_f_smul_mem i n _ (hmem.mpr (subset_span ⟨j, rfl⟩))
    · simpa [hmem] using h.quantumDividedPower_e_smul_mem i n _ (hmem.mpr (subset_span ⟨j, rfl⟩))
    · simpa [hψ] using h.map_f_smul i (ω (b j))
    · simpa [hψ] using h.map_e_smul i (ω (b j))
    · simpa [hψ] using h.map_k_smul (-y) (ω (b j))
  · refine .of_basis_of_map_k_smul (fun j => ?_) (fun i n j => ?_) (fun i n j => ?_)
      (fun i j => ?_) (fun i j => ?_) fun y j => ?_
    · obtain ⟨μ, hμ⟩ := h.exists_mem_weightSpace j
      exact ⟨-μ, by rwa [b.map_apply, chevalleyTwist_mem_weightSpace_iff, neg_neg]⟩
    · simpa [hmem] using h.quantumDividedPower_f_smul_mem i n _ (subset_span ⟨j, rfl⟩)
    · simpa [hmem] using h.quantumDividedPower_e_smul_mem i n _ (subset_span ⟨j, rfl⟩)
    · simp [h.map_f_smul, h.map_basis]
    · simp [h.map_e_smul, h.map_basis]
    · simp [h.map_k_smul, h.map_basis]

/-- **The Chevalley twist** of a module with a bar-invariant integral basis has the same basis, with
the same bar map. -/
alias ⟨_, IsBarBasis.chevalleyTwist⟩ := isBarBasis_chevalleyTwist_iff

end ChevalleyTwist

end TauCeti.QuantizedEnvelopingAlgebra
