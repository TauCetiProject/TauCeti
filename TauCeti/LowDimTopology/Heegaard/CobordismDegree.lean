/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearMap.RelativeSquare
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# The degree of a cobordism map in Heegaard Floer homology

Let `W` be a compact oriented four-dimensional cobordism whose boundary components carry torsion
restrictions of a spinᶜ structure `𝔰` on `W`. The Heegaard Floer map of `(W, 𝔰)` is homogeneous of
degree

`(c₁(𝔰)² - 2 χ(W) - 3 σ(W)) / 4`

for the absolute rational gradings (Ozsváth–Szabó, Theorem 7.1). This file sets up that number from
the rational cohomology of `W`: with `A = H²(W, ∂W; ℚ)`, `B = H²(W; ℚ)`, `j : A → B` forgetting
the boundary condition and `P x y = ⟨x ∪ y, [W, ∂W]⟩`, the form `P x (j y)` is the intersection
form of `W`, and `σ(W)` is its signature, the difference of its two indices of inertia. Since
`c₁(𝔰)` is torsion on `∂W`, it has a rational lift to `A`, and `c₁(𝔰)²` is the relative square
`LinearMap.relativeSquare P j c₁(𝔰)`, which does not depend on the lift. The **cobordism degree**
`LinearMap.cobordismDegree P j c χ` is `(c² - 2 χ - 3 σ) / 4` for a class `c ∈ B` and an integer
`χ`, the Euler characteristic of `W`. The intersection form may be degenerate, for instance when
the boundary has positive first Betti number; its radical contributes to neither index.

The normalizations of the degree are visible at this level.

* **Product cobordisms and one-handles.** When the relative group vanishes, the degree is `-χ / 2`
  (`LinearMap.cobordismDegree_of_subsingleton`). For `Y × [0, 1]` with `Y` a rational homology
  sphere, the relative group `H²(Y × [0, 1], Y × {0, 1}; ℚ) ≅ H¹(Y; ℚ)` vanishes and `χ = 0`, so
  the degree is `0`. Attaching a one-handle to it gives a cobordism to `Y # (S¹ × S²)` whose
  relative group `H₂(Y; ℚ)` also vanishes, with `χ = -1`, so its degree is `1 / 2`.
* **Orthogonal sums.** Squares, signatures and Euler characteristics add, so the degree is additive
  under orthogonal sums of the cohomological data
  (`LinearMap.cobordismDegree_compl₁₂_fst_add_compl₁₂_snd`).
* **Blowups.** Blowing up a point adds an orthogonal summand `⟨-1⟩`, spanned by the exceptional
  sphere, raises `χ` by one, lowers `σ` by one, and adds an odd integer `k` to `c₁`, its value on
  the exceptional sphere. This summand alone has degree `(-k² - 2 + 3) / 4 = (1 - k²) / 4`
  (`LinearMap.cobordismDegree_neg_mul_one`), so the degree changes by `(1 - k²) / 4`
  (`LinearMap.cobordismDegree_blowup`). For `k = ±1`, the spinᶜ structures of maximal degree over
  the blowup, it is unchanged: `-1 - 2 + 3 = 0`. Without the factor `3` in front of `σ` it would
  change.
* **Two-handles.** Attaching a two-handle to `S³ × [0, 1]` along an unknot with framing `-a`,
  `a > 0`, gives rank-one groups with intersection form `⟨-a⟩`, Euler characteristic `1` and
  signature `-1`. If `c₁` takes the value `k` on the core of the handle, then `c² = -k² / a` and the
  degree is `(a - k²) / (4 a)` (`LinearMap.cobordismDegree_neg_mul_smul_one`). For `a = 1` this is
  the exceptional sphere of a blowup.
* **Changing the spinᶜ structure.** Twisting `𝔰` by a class `l ∈ H²(W, ∂W)` changes `c₁` by
  `2 j l`, and the degree by `P l c + P l (j l)` (`LinearMap.cobordismDegree_add_two_smul`).
* **Reversing the orientation.** It negates the intersection pairing, hence `c²` and `σ`, so the
  degrees of `W` and of its reverse add up to `-χ(W)`
  (`LinearMap.cobordismDegree_neg_add_cobordismDegree`).
* **Negative-definite cobordisms.** If the intersection form is negative definite, then
  `σ = -dim A` and the degree is `(c² - 2 χ + 3 dim A) / 4`
  (`LinearMap.cobordismDegree_of_negDef`); for `χ = dim A` this is `(c² + dim A) / 4`. For a
  negative-definite plumbing `X` with a ball removed, a cobordism from `S³` with `χ = b₂(X)`, this
  is the familiar normalization `(K² + |V|) / 4` of the lattice correction term.

## Main definitions

* `LinearMap.cobordismDegree`: the number `(c² - 2 χ - 3 σ) / 4`.

## Main results

* `LinearMap.cobordismDegree_of_subsingleton`: with a trivial relative group the degree is `-χ / 2`;
  product cobordisms have degree `0` and one-handle cobordisms degree `1 / 2`.
* `LinearMap.cobordismDegree_compl₁₂_fst_add_compl₁₂_snd`: additivity under orthogonal sums.
* `LinearMap.cobordismDegree_neg_mul_smul_one`: the two-handle along an unknot with framing `-a`
  has degree `(a - k²) / (4 a)`.
* `LinearMap.cobordismDegree_blowup`: a blowup changes the degree by `(1 - k²) / 4`.
* `LinearMap.cobordismDegree_neg_add_cobordismDegree`: a cobordism and its reverse have degrees
  adding up to `-χ`.
* `LinearMap.cobordismDegree_add_two_smul`: the change of the degree under a twist of the spinᶜ
  structure.
* `LinearMap.cobordismDegree_of_negDef`: the degree `(c² - 2 χ + 3 dim A) / 4` of a
  negative-definite cobordism.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic triangles and invariants for smooth four-manifolds*,
  Adv. Math. **202** (2006), [arXiv:math/0110169](https://arxiv.org/abs/math/0110169), Theorem 7.1
  and equation (11) (the degree of the cobordism maps).
* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. **173** (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), §9 (the degree for negative-definite
  cobordisms).
-/

public section

namespace LinearMap

open QuadraticMap

variable {K A B : Type*} [Field K] [LinearOrder K] [AddCommGroup A] [Module K A] [AddCommGroup B]
  [Module K B] (P : A →ₗ[K] B →ₗ[K] K) (j : A →ₗ[K] B)

/-- The **cobordism degree** `(c² - 2 χ - 3 σ) / 4`, where `c²` is the relative square of `c`
(`LinearMap.relativeSquare`) and `σ` is the signature of the intersection form `P x (j y)`, the
difference of its positive and negative indices of inertia. For a cobordism `W` with
`A = H²(W, ∂W; ℚ)`, `B = H²(W; ℚ)`, `c = c₁(𝔰)` and `χ = χ(W)` it is the degree of the Heegaard
Floer map of `(W, 𝔰)`. -/
noncomputable def cobordismDegree (c : B) (χ : ℤ) : K :=
  (P.relativeSquare j c - 2 * χ - 3 * ((sigPos (BilinMap.toQuadraticMap (P.compl₂ j)) : ℤ) -
    sigNeg (BilinMap.toQuadraticMap (P.compl₂ j)))) / 4

theorem cobordismDegree_def (c : B) (χ : ℤ) :
    P.cobordismDegree j c χ =
      (P.relativeSquare j c - 2 * χ - 3 * ((sigPos (BilinMap.toQuadraticMap (P.compl₂ j)) : ℤ) -
        sigNeg (BilinMap.toQuadraticMap (P.compl₂ j)))) / 4 :=
  (rfl)

variable {P j}

/-- **Cobordisms with trivial relative group have degree `-χ / 2`.** If the relative group `A`
is trivial, then the square and the signature vanish. For the product `Y × [0, 1]` of a rational
homology sphere, whose Euler characteristic is `0`, the degree is `0`. For the one-handle
cobordism from `Y` to `Y # (S¹ × S²)`, with `A ≅ H₂(Y; ℚ) = 0` and Euler characteristic `-1`, it is
`1 / 2`. -/
@[simp]
theorem cobordismDegree_of_subsingleton [Subsingleton A] (c : B) (χ : ℤ) :
    P.cobordismDegree j c χ = -χ / 2 := by
  have h0 : Module.finrank K A = 0 := Module.finrank_zero_of_subsingleton
  rw [cobordismDegree_def, relativeSquare_of_subsingleton,
    QuadraticForm.sigPos_eq_zero_of_finrank_eq_zero _ h0,
    QuadraticForm.sigNeg_eq_zero_of_finrank_eq_zero _ h0]
  -- `2 / 4 = 1 / 2` in every field, including those of characteristic two, where both vanish.
  have h4 : (2 : K) / 4 = 1 / 2 := by
    rcases eq_or_ne (2 : K) 0 with h2 | h2
    · simp [show (4 : K) = 2 * 2 by norm_num, h2]
    · rw [div_eq_div_iff (by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2) h2]
      ring
  linear_combination (-(χ : K)) * h4

variable [IsStrictOrderedRing K]

/-- **Changing the spinᶜ structure.** Replacing `c` by `c + 2 j l`, as twisting a spinᶜ structure
by a relative class `l` does to its first Chern class, changes the degree by `P l c + P l (j l)`.
-/
theorem cobordismDegree_add_two_smul (hP : (P.compl₂ j).IsSymm) {x : A} {c : B} (hx : j x = c)
    (l : A) (χ : ℤ) :
    P.cobordismDegree j (c + (2 : K) • j l) χ =
      P.cobordismDegree j c χ + (P l c + P l (j l)) := by
  rw [cobordismDegree_def, cobordismDegree_def, relativeSquare_add_two_smul hP hx]
  field_simp
  ring

/-- **Negative-definite cobordisms.** If the intersection form `P x (j y)` is negative definite on
the finite-dimensional space `A`, its signature is `-dim A` and the degree is
`(c² - 2 χ + 3 dim A) / 4`; for `χ = dim A` this is `(c² + dim A) / 4`. -/
theorem cobordismDegree_of_negDef [FiniteDimensional K A]
    (hneg : (-BilinMap.toQuadraticMap (P.compl₂ j)).PosDef) (c : B) (χ : ℤ) :
    P.cobordismDegree j c χ =
      (P.relativeSquare j c - 2 * χ + 3 * Module.finrank K A) / 4 := by
  have hpos : sigPos (BilinMap.toQuadraticMap (P.compl₂ j)) = 0 := by
    simpa using QuadraticForm.sigNeg_eq_zero_of_posDef hneg
  have hneg' : sigNeg (BilinMap.toQuadraticMap (P.compl₂ j)) = Module.finrank K A := by
    rw [← sigPos_neg]
    exact QuadraticForm.sigPos_eq_finrank_of_posDef hneg
  rw [cobordismDegree_def, hpos, hneg']
  push_cast
  ring

/-- **Reversing the orientation.** Negating the pairing, as reversing the orientation of the
cobordism does, negates both the square of `c` and the signature, so the degrees of a cobordism and
of its reverse add up to `-χ`. -/
theorem cobordismDegree_neg_add_cobordismDegree (c : B) (χ : ℤ) :
    (-P).cobordismDegree j c χ + P.cobordismDegree j c χ = -χ := by
  have hP : (-P).compl₂ j = -P.compl₂ j := by
    ext
    simp
  rw [cobordismDegree_def, cobordismDegree_def, neg_relativeSquare, hP,
    BilinMap.toQuadraticMap_neg, sigPos_neg, sigNeg_neg]
  push_cast
  ring

section Prod

variable {A₁ A₂ B₁ B₂ : Type*} [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂] [Module K A₂]
  [AddCommGroup B₁] [Module K B₁] [AddCommGroup B₂] [Module K B₂]
  {P₁ : A₁ →ₗ[K] B₁ →ₗ[K] K} {P₂ : A₂ →ₗ[K] B₂ →ₗ[K] K} {j₁ : A₁ →ₗ[K] B₁} {j₂ : A₂ →ₗ[K] B₂}

/-- **Additivity under orthogonal sums.** For finite-dimensional relative groups, classes `c₁`,
`c₂` in the ranges of `j₁`, `j₂` and integers `χ₁`, `χ₂`, the degree of the orthogonal sum at
`(c₁, c₂)` and `χ₁ + χ₂` is the sum of the two degrees. -/
theorem cobordismDegree_compl₁₂_fst_add_compl₁₂_snd [FiniteDimensional K A₁]
    [FiniteDimensional K A₂] (h₁ : (P₁.compl₂ j₁).IsSymm) (h₂ : (P₂.compl₂ j₂).IsSymm)
    {c₁ : B₁} {c₂ : B₂} (hc₁ : c₁ ∈ range j₁) (hc₂ : c₂ ∈ range j₂) (χ₁ χ₂ : ℤ) :
    cobordismDegree
        (P₁.compl₁₂ (fst K A₁ A₂) (fst K B₁ B₂) + P₂.compl₁₂ (snd K A₁ A₂) (snd K B₁ B₂))
        (j₁.prodMap j₂) (c₁, c₂) (χ₁ + χ₂) =
      P₁.cobordismDegree j₁ c₁ χ₁ + P₂.cobordismDegree j₂ c₂ χ₂ := by
  rw [cobordismDegree_def, cobordismDegree_def, cobordismDegree_def,
    relativeSquare_compl₁₂_fst_add_compl₁₂_snd h₁ h₂ hc₁ hc₂,
    compl₁₂_fst_add_compl₁₂_snd_compl₂_prodMap, BilinForm.toQuadraticMap_prod,
    QuadraticForm.sigPos_prod, QuadraticForm.sigNeg_prod]
  push_cast
  ring

end Prod

section Blowup

/-- The rank-one intersection form `-a s t` is negative definite for `a > 0`. -/
private theorem posDef_neg_toQuadraticMap_compl₂_neg_mul_smul {a : K} (ha : 0 < a) :
    (-BilinMap.toQuadraticMap
      ((-(LinearMap.mul K K)).compl₂ (a • LinearMap.id : K →ₗ[K] K))).PosDef := by
  intro x hx
  simpa [mul_left_comm] using mul_pos ha (mul_self_pos.2 hx)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The intersection form `-s t` of the exceptional sphere is symmetric. -/
private theorem isSymm_compl₂_neg_mul :
    ((-(LinearMap.mul K K)).compl₂ (LinearMap.id : K →ₗ[K] K)).IsSymm :=
  isSymm_def.2 fun _ _ ↦ by simp [mul_comm]

/-- **A two-handle along a framed unknot.** The rank-one cohomological data with pairing `-s t` and
`j` multiplication by `a > 0`, whose intersection form `-a s t` is that of the two-handle cobordism
attached along an unknot with framing `-a`, has degree `(a - k²) / (4 a)` at the class `k` and Euler
characteristic `1`. -/
theorem cobordismDegree_neg_mul_smul_one {a : K} (ha : 0 < a) (k : K) :
    (-(LinearMap.mul K K)).cobordismDegree (a • LinearMap.id) k 1 = (a - k ^ 2) / (4 * a) := by
  have hj : (a • LinearMap.id : K →ₗ[K] K) (k / a) = k := by simp [mul_div_cancel₀ _ ha.ne']
  have hsq : (-(LinearMap.mul K K)).relativeSquare (a • LinearMap.id) k = -(k ^ 2 / a) := by
    have := relativeSquare_of_injective (P := -(LinearMap.mul K K)) (j := a • LinearMap.id)
      (fun x y h => by simpa [ha.ne'] using h) (k / a)
    rw [hj] at this
    rw [this]
    simp only [LinearMap.neg_apply, LinearMap.mul_apply']
    ring
  rw [cobordismDegree_of_negDef (posDef_neg_toQuadraticMap_compl₂_neg_mul_smul ha), hsq,
    Module.finrank_self]
  field_simp
  ring

/-- **The exceptional sphere.** The summand `⟨-1⟩` of a blowup, with pairing `-s t`, Euler
characteristic `1` and first Chern class `k`, has degree `(1 - k²) / 4`. -/
theorem cobordismDegree_neg_mul_one (k : K) :
    (-(LinearMap.mul K K)).cobordismDegree LinearMap.id k 1 = (1 - k ^ 2) / 4 := by
  simpa using cobordismDegree_neg_mul_smul_one one_pos k

/-- **Blowing up a point.** Adding the orthogonal summand `⟨-1⟩` of the exceptional sphere, on
which the first Chern class takes the value `k`, and raising the Euler characteristic by one
changes the degree by `(1 - k²) / 4`. For `k = ±1` the degree is unchanged. -/
theorem cobordismDegree_blowup [FiniteDimensional K A] (hP : (P.compl₂ j).IsSymm) {c : B}
    (hc : c ∈ range j) (k : K) (χ : ℤ) :
    (P.compl₁₂ (fst K A K) (fst K B K) + (-(LinearMap.mul K K)).compl₁₂ (snd K A K)
        (snd K B K)).cobordismDegree (j.prodMap LinearMap.id) (c, k) (χ + 1) =
      P.cobordismDegree j c χ + (1 - k ^ 2) / 4 := by
  rw [cobordismDegree_compl₁₂_fst_add_compl₁₂_snd (χ₁ := χ) (χ₂ := 1) hP
    isSymm_compl₂_neg_mul hc (⟨k, LinearMap.id_apply k⟩ : k ∈ range (LinearMap.id : K →ₗ[K] K)),
    cobordismDegree_neg_mul_one]

end Blowup

end LinearMap
