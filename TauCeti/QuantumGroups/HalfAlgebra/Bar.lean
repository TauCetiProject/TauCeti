/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Grading
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
import TauCeti.QuantumGroups.HalfAlgebra.BaseChange
import TauCeti.QuantumGroups.HalfAlgebra.InverseBraiding

/-!
# The bar involution of Lusztig's half algebra

Let `χ` be a symmetric braiding matrix over a commutative ring `R`, and let `τ` be an endomorphism
of `R` with `τ (χ i j) = (χ i j)⁻¹`; for a Cartan datum over `ℚ(v)` or `ℤ[v, v⁻¹]`, this is
`v ↦ v⁻¹`. The bar map `halfBar` is the `τ`-semilinear ring endomorphism of the half algebra
`Half χ hχ` that fixes the generators `θᵢ`. It exists because the radical of Lusztig's form is the
same for `χ` and for its inverse (`TauCeti.halfEquivInv`). It is an involution if `τ` is.

The bar map exchanges the two skew derivatives up to a twist. If `σᵢ` is the scaling
`θⱼ ↦ χᵢⱼ θⱼ`, then `σᵢ (bar (Rᵢ x)) = Lᵢ (bar x)` and `σᵢ (bar (Lᵢ x)) = Rᵢ (bar x)`.

## Main definitions

* `TauCeti.halfBar`: the bar map, as a ring endomorphism.
* `TauCeti.halfBarₛₗ`: the bar map, as a semilinear map.

## Main results

* `TauCeti.halfBar_smul`, `TauCeti.halfBar_generator`, `TauCeti.halfBar_list_prod`: its values.
* `TauCeti.halfBar_halfBar`: it is an involution.
* `TauCeti.halfBar_quantumDividedPower`: it fixes the divided powers of the generators.
* `TauCeti.halfScale_halfBar_halfRemoveRight`, `TauCeti.halfScale_halfBar_halfRemove`: the relation
  to the skew derivatives.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.
-/

public section

namespace TauCeti

variable {R I : Type*} [CommRing R] [DecidableEq I] (χ : I → I → R) (hχ : ∀ i j, χ i j = χ j i)

/-- Extension of coefficients of half algebras along a ring homomorphism, as a ring homomorphism. -/
private noncomputable def halfMapRingHom {S : Type*} [CommRing S] (τ : R →+* S) :
    Half χ hχ →+* Half (fun i j ↦ τ (χ i j)) (fun i j ↦ congrArg τ (hχ i j)) :=
  letI := τ.toAlgebra
  (halfMap S χ hχ).toRingHom

private theorem halfMapRingHom_generator {S : Type*} [CommRing S] (τ : R →+* S) (i : I) :
    halfMapRingHom χ hχ τ (halfGenerator χ hχ i) = halfGenerator _ _ i :=
  let := τ.toAlgebra
  halfMap_generator S χ hχ i

private theorem halfMapRingHom_algebraMap {S : Type*} [CommRing S] (τ : R →+* S) (r : R) :
    halfMapRingHom χ hχ τ (algebraMap R _ r) = algebraMap S _ (τ r) := by
  let := τ.toAlgebra
  exact ((halfMap S χ hχ).commutes r).trans (IsScalarTower.algebraMap_apply R S _ r)

variable (τ : R →+* R) (hτ : ∀ i j, τ (χ i j) * χ i j = 1)

/-- The bar map of the half algebra: the ring endomorphism that fixes the generators and acts on
scalars by `τ`, where `τ` inverts the braiding. -/
noncomputable def halfBar : Half χ hχ →+* Half χ hχ :=
  ((halfEquivInv hχ (fun i j ↦ congrArg τ (hχ i j)) hτ).symm : _ →+* Half χ hχ).comp
    (halfMapRingHom χ hχ τ)

/-- The bar map fixes the generators. -/
@[simp]
theorem halfBar_generator (i : I) :
    halfBar χ hχ τ hτ (halfGenerator χ hχ i) = halfGenerator χ hχ i := by
  simp [halfBar, halfMapRingHom_generator]

/-- The bar map acts by `τ` on scalars. -/
@[simp]
theorem halfBar_algebraMap (r : R) :
    halfBar χ hχ τ hτ (algebraMap R _ r) = algebraMap R _ (τ r) := by
  simp [halfBar, halfMapRingHom_algebraMap]

/-- The bar map is semilinear. -/
@[simp]
theorem halfBar_smul (r : R) (x : Half χ hχ) :
    halfBar χ hχ τ hτ (r • x) = τ r • halfBar χ hχ τ hτ x := by
  rw [Algebra.smul_def, map_mul, halfBar_algebraMap, ← Algebra.smul_def]

/-- The bar map as a semilinear map. -/
noncomputable def halfBarₛₗ : Half χ hχ →ₛₗ[τ] Half χ hχ where
  __ := halfBar χ hχ τ hτ
  map_smul' := halfBar_smul χ hχ τ hτ

@[simp]
theorem halfBarₛₗ_apply (x : Half χ hχ) : halfBarₛₗ χ hχ τ hτ x = halfBar χ hχ τ hτ x := (rfl)

/-- The bar map fixes products of generators. -/
@[simp]
theorem halfBar_list_prod (w : List I) :
    halfBar χ hχ τ hτ (w.map (halfGenerator χ hχ)).prod = (w.map (halfGenerator χ hχ)).prod := by
  simp [map_list_prod, Function.comp_def]

/-- An induction principle: a property of elements of the half algebra that holds for scalars and
generators and is stable under sums and products holds for all elements. -/
private theorem half_induction {P : Half χ hχ → Prop} (h1 : ∀ r, P (algebraMap R _ r))
    (hg : ∀ i, P (halfGenerator χ hχ i)) (hadd : ∀ x y, P x → P y → P (x + y))
    (hmul : ∀ x y, P x → P y → P (x * y)) (x : Half χ hχ) : P x := by
  have hx : x ∈ Algebra.adjoin R (Set.range (halfGenerator χ hχ)) := by
    rw [adjoin_range_halfGenerator]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hg i
  | algebraMap r => exact h1 r
  | add x y _ _ hx hy => exact hadd x y hx hy
  | mul x y _ _ hx hy => exact hmul x y hx hy

/-- The bar map is an involution if `τ` is. -/
theorem halfBar_halfBar (hinv : Function.Involutive τ) (x : Half χ hχ) :
    halfBar χ hχ τ hτ (halfBar χ hχ τ hτ x) = x := by
  induction x using half_induction with
  | h1 r => simp [hinv r]
  | hg i => simp
  | hadd x y hx hy => simp [hx, hy]
  | hmul x y hx hy => simp [hx, hy]

/-- The bar map conjugates a scaling of the generators into the scaling by the images under `τ`. -/
theorem halfBar_halfScale (c : I → R) (x : Half χ hχ) :
    halfBar χ hχ τ hτ (halfScale χ hχ c x) =
      halfScale χ hχ (fun i ↦ τ (c i)) (halfBar χ hχ τ hτ x) := by
  induction x using half_induction with
  | h1 r => simp
  | hg i => simp
  | hadd x y hx hy => simp [hx, hy]
  | hmul x y hx hy => simp [hx, hy]

/-- The scaling by `χ i` cancels its conjugate under the bar map. -/
theorem halfScale_halfBar_halfScale (i : I) (x : Half χ hχ) :
    halfScale χ hχ (χ i) (halfBar χ hχ τ hτ (halfScale χ hχ (χ i) x)) = halfBar χ hχ τ hτ x := by
  rw [halfBar_halfScale, ← AlgHom.comp_apply, halfScale_comp_halfScale,
    show (χ i * fun j ↦ τ (χ i j)) = 1 from funext fun j ↦ by
      rw [Pi.mul_apply, mul_comm, hτ, Pi.one_apply], halfScale_one, AlgHom.id_apply]

/-- The bar map carries the right skew derivative to the left one, up to a scaling. -/
theorem halfScale_halfBar_halfRemoveRight (i : I) (x : Half χ hχ) :
    halfScale χ hχ (χ i) (halfBar χ hχ τ hτ (halfRemoveRight χ hχ i x)) =
      halfRemove χ hχ i (halfBar χ hχ τ hτ x) := by
  induction x using half_induction with
  | h1 r => simp [Algebra.algebraMap_eq_smul_one]
  | hg j => by_cases h : i = j <;> simp [h]
  | hadd x y hx hy => simp [hx, hy]
  | hmul x y hx hy =>
    rw [halfRemoveRight_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul, hx, hy,
      halfScale_halfBar_halfScale, map_mul, SigmaDerivation.leibniz]

/-- The bar map carries the left skew derivative to the right one, up to a scaling. -/
theorem halfScale_halfBar_halfRemove (i : I) (x : Half χ hχ) :
    halfScale χ hχ (χ i) (halfBar χ hχ τ hτ (halfRemove χ hχ i x)) =
      halfRemoveRight χ hχ i (halfBar χ hχ τ hτ x) := by
  induction x using half_induction with
  | h1 r => simp [Algebra.algebraMap_eq_smul_one]
  | hg j => by_cases h : i = j <;> simp [h]
  | hadd x y hx hy => simp [hx, hy]
  | hmul x y hx hy =>
    rw [SigmaDerivation.leibniz, map_add, map_add, map_mul, map_mul, map_mul, map_mul, hx, hy,
      halfScale_halfBar_halfScale, map_mul, halfRemoveRight_mul]

/-- The bar map preserves the multidegree. -/
theorem halfBar_mem_halfGradedPiece {ν : I →₀ ℕ} {x : Half χ hχ}
    (hx : x ∈ halfGradedPiece χ hχ ν) : halfBar χ hχ τ hτ x ∈ halfGradedPiece χ hχ ν := by
  rw [halfGradedPiece_eq_wordSpan, GradedAlgebra.wordSpan_def] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact Submodule.subset_span ⟨w, hw, (halfBar_list_prod χ hχ τ hτ w).symm⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [halfBar_smul]; exact Submodule.smul_mem _ _ hx

/-- The bar map fixes the quantum divided powers `θᵢ^(n)` for a parameter inverted by `τ`. -/
theorem halfBar_quantumDividedPower {K : Type*} [Field K] (χ : I → I → K)
    (hχ : ∀ i j, χ i j = χ j i) (τ : K →+* K) (hτ : ∀ i j, τ (χ i j) * χ i j = 1) {t : K}
    (ht : τ t = t⁻¹) (i : I) (n : ℕ) :
    halfBar χ hχ τ hτ (quantumDividedPower t (halfGenerator χ hχ i) n) =
      quantumDividedPower t (halfGenerator χ hχ i) n := by
  rw [quantumDividedPower_def, halfBar_smul, map_pow, halfBar_generator, map_inv₀,
    RingHom.map_quantumFactorial, ht, quantumFactorial_inv]

end TauCeti
