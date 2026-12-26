/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.BaseChange
public import TauCeti.QuantumGroups.HalfAlgebra.Grading
public import TauCeti.QuantumGroups.HalfAlgebra.InverseBraiding
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
import TauCeti.Algebra.Algebra.Hom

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
* `TauCeti.halfBarEquiv`: the bar map as a ring automorphism, if `τ` is an involution.

## Main results

* `TauCeti.halfEquivInv_halfBar`: after `TauCeti.halfEquivInv`, it is the extension of coefficients
  `TauCeti.halfMapRingHom` along `τ`.
* `TauCeti.halfBar_smul`, `TauCeti.halfBar_generator`, `TauCeti.halfBar_list_prod`: its values.
* `TauCeti.halfBar_unique`: it is determined by its values on scalars and generators.
* `TauCeti.halfBar_halfBar`: it is an involution if `τ` is.
* `TauCeti.halfAugmentation_halfBar`: it acts by `τ` on constant terms.
* `TauCeti.halfBar_mem_halfGradedPiece`, `TauCeti.halfBar_mem_halfGradedPiece_iff`: it preserves the
  multidegree.
* `TauCeti.halfBar_quantumDividedPower`, `TauCeti.halfBar_quantumDividedPower_generator`: its values
  on divided powers; it fixes those of the generators for a parameter `t` with `τ t = t⁻¹`.
* `TauCeti.halfScale_halfBar_halfRemoveRight`, `TauCeti.halfScale_halfBar_halfRemove`: the relation
  to the skew derivatives.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.
-/

public section

namespace TauCeti

variable {R I : Type*} [CommRing R] [DecidableEq I] (χ : I → I → R) (hχ : ∀ i j, χ i j = χ j i)

variable (τ : R →+* R) (hτ : ∀ i j, τ (χ i j) * χ i j = 1)

/-- The bar map of the half algebra: the ring endomorphism that fixes the generators and acts on
scalars by `τ`, where `τ` inverts the braiding. -/
noncomputable def halfBar : Half χ hχ →+* Half χ hχ :=
  ((halfEquivInv hχ (fun i j ↦ congrArg τ (hχ i j)) hτ).symm : _ →+* Half χ hχ).comp
    (halfMapRingHom χ hχ τ)

/-- After the identification of the halves for `χ` and for its inverse, the bar map is the extension
of coefficients along `τ`. -/
@[simp]
theorem halfEquivInv_halfBar (x : Half χ hχ) :
    halfEquivInv hχ (fun i j ↦ congrArg τ (hχ i j)) hτ (halfBar χ hχ τ hτ x) =
      halfMapRingHom χ hχ τ x := by
  simp [halfBar]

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

/-- The bar map as a semilinear map. -/
noncomputable def halfBarₛₗ : Half χ hχ →ₛₗ[τ] Half χ hχ :=
  (halfBar χ hχ τ hτ).toSemilinearMapOfAlgebra (halfBar_algebraMap χ hχ τ hτ)

@[simp]
theorem halfBarₛₗ_apply (x : Half χ hχ) : halfBarₛₗ χ hχ τ hτ x = halfBar χ hχ τ hτ x :=
  RingHom.toSemilinearMapOfAlgebra_apply ..

/-- The bar map is semilinear. -/
@[simp]
theorem halfBar_smul (r : R) (x : Half χ hχ) :
    halfBar χ hχ τ hτ (r • x) = τ r • halfBar χ hχ τ hτ x := by
  simpa only [halfBarₛₗ_apply] using (halfBarₛₗ χ hχ τ hτ).map_smulₛₗ r x

/-- The bar map fixes products of generators. -/
@[simp]
theorem halfBar_list_prod (w : List I) :
    halfBar χ hχ τ hτ (w.map (halfGenerator χ hχ)).prod = (w.map (halfGenerator χ hχ)).prod := by
  simp [map_list_prod, Function.comp_def]

/-- The bar map is the only ring endomorphism of the half algebra that acts by `τ` on scalars and
fixes the generators. -/
theorem halfBar_unique {f : Half χ hχ →+* Half χ hχ}
    (hf : ∀ r, f (algebraMap R _ r) = algebraMap R _ (τ r))
    (hg : ∀ i, f (halfGenerator χ hχ i) = halfGenerator χ hχ i) : f = halfBar χ hχ τ hτ :=
  half_ringHom_ext χ hχ (fun r ↦ by rw [hf, halfBar_algebraMap])
    fun i ↦ by rw [hg, halfBar_generator]

/-- The bar map acts by `τ` on constant terms. -/
@[simp]
theorem halfAugmentation_halfBar (x : Half χ hχ) :
    halfAugmentation χ hχ (halfBar χ hχ τ hτ x) = τ (halfAugmentation χ hχ x) := by
  induction x using half_induction with
  | algebraMap r => simp
  | generator i => simp
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [hx, hy]

/-- The bar map is an involution if `τ` is. -/
@[simp]
theorem halfBar_halfBar (hinv : Function.Involutive τ) (x : Half χ hχ) :
    halfBar χ hχ τ hτ (halfBar χ hχ τ hτ x) = x := by
  induction x using half_induction with
  | algebraMap r => simp [hinv r]
  | generator i => simp
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [hx, hy]

/-- The bar involution of the half algebra, for an involution `τ`, as a ring automorphism. -/
noncomputable def halfBarEquiv (hinv : Function.Involutive τ) : Half χ hχ ≃+* Half χ hχ :=
  RingEquiv.ofRingHom (halfBar χ hχ τ hτ) (halfBar χ hχ τ hτ)
    (RingHom.ext <| halfBar_halfBar χ hχ τ hτ hinv) (RingHom.ext <| halfBar_halfBar χ hχ τ hτ hinv)

@[simp]
theorem halfBarEquiv_apply (hinv : Function.Involutive τ) (x : Half χ hχ) :
    halfBarEquiv χ hχ τ hτ hinv x = halfBar χ hχ τ hτ x := by
  simp only [halfBarEquiv, RingEquiv.ofRingHom_apply]

/-- The bar involution is its own inverse. -/
@[simp]
theorem halfBarEquiv_symm (hinv : Function.Involutive τ) :
    (halfBarEquiv χ hχ τ hτ hinv).symm = halfBarEquiv χ hχ τ hτ hinv := by
  simp only [halfBarEquiv, RingEquiv.ofRingHom_symm]

/-- The bar map intertwines the scaling of the generators by `c` with the scaling by `τ ∘ c`. -/
theorem halfBar_halfScale (c : I → R) (x : Half χ hχ) :
    halfBar χ hχ τ hτ (halfScale χ hχ c x) =
      halfScale χ hχ (fun i ↦ τ (c i)) (halfBar χ hχ τ hτ x) := by
  induction x using half_induction with
  | algebraMap r => simp
  | generator i => simp
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [hx, hy]

/-- The scalings by `χ i` on the two sides of the bar map cancel: the bar map turns the inner one
into the scaling by `τ ∘ χ i`, which is inverse to the scaling by `χ i`. -/
@[simp]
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
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | generator j => by_cases h : i = j <;> simp [h]
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy =>
    simp only [halfRemoveRight_mul, SigmaDerivation.leibniz, map_add, map_mul, hx, hy,
      halfScale_halfBar_halfScale]

/-- The bar map carries the left skew derivative to the right one, up to a scaling. -/
theorem halfScale_halfBar_halfRemove (i : I) (x : Half χ hχ) :
    halfScale χ hχ (χ i) (halfBar χ hχ τ hτ (halfRemove χ hχ i x)) =
      halfRemoveRight χ hχ i (halfBar χ hχ τ hτ x) := by
  induction x using half_induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | generator j => by_cases h : i = j <;> simp [h]
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy =>
    simp only [SigmaDerivation.leibniz, halfRemoveRight_mul, map_add, map_mul, hx, hy,
      halfScale_halfBar_halfScale]

/-- The bar map preserves the multidegree. -/
theorem halfBar_mem_halfGradedPiece {ν : I →₀ ℕ} {x : Half χ hχ}
    (hx : x ∈ halfGradedPiece χ hχ ν) : halfBar χ hχ τ hτ x ∈ halfGradedPiece χ hχ ν := by
  rw [halfGradedPiece_eq_wordSpan, GradedAlgebra.wordSpan_def] at hx ⊢
  rw [← halfBarₛₗ_apply]
  refine Submodule.mapsTo_span ?_ hx
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, hw, by rw [halfBarₛₗ_apply, halfBar_list_prod]⟩

/-- The bar involution preserves and reflects the multidegree. This is not a `simp` lemma, because
`GradedAlgebra.mem_quotientPiece_iff` rewrites membership in a graded piece. -/
theorem halfBar_mem_halfGradedPiece_iff (hinv : Function.Involutive τ) {ν : I →₀ ℕ}
    {x : Half χ hχ} :
    halfBar χ hχ τ hτ x ∈ halfGradedPiece χ hχ ν ↔ x ∈ halfGradedPiece χ hχ ν :=
  ⟨fun h ↦ by simpa only [halfBar_halfBar χ hχ τ hτ hinv] using
    halfBar_mem_halfGradedPiece χ hχ τ hτ h, halfBar_mem_halfGradedPiece χ hχ τ hτ⟩

section Field

variable {K : Type*} [Field K] (χ : I → I → K) (hχ : ∀ i j, χ i j = χ j i) (τ : K →+* K)
  (hτ : ∀ i j, τ (χ i j) * χ i j = 1)

/-- The bar map sends the quantum divided power of `x` for the parameter `t` to that of its image
for the parameter `τ t`. -/
theorem halfBar_quantumDividedPower (t : K) (x : Half χ hχ) (n : ℕ) :
    halfBar χ hχ τ hτ (quantumDividedPower t x n) =
      quantumDividedPower (τ t) (halfBar χ hχ τ hτ x) n :=
  τ.map_quantumDividedPower_of_map_smul _ (halfBar_smul χ hχ τ hτ) t x n

/-- The bar map fixes the quantum divided powers `θᵢ^(n)` for a parameter inverted by `τ`. -/
@[simp]
theorem halfBar_quantumDividedPower_generator {t : K} (ht : τ t = t⁻¹) (i : I) (n : ℕ) :
    halfBar χ hχ τ hτ (quantumDividedPower t (halfGenerator χ hχ i) n) =
      quantumDividedPower t (halfGenerator χ hχ i) n := by
  rw [halfBar_quantumDividedPower, halfBar_generator, ht, quantumDividedPower_inv]

end Field

end TauCeti
