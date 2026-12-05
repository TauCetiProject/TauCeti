/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Prod

/-!
# The square of a class through a relative lift

Let `j : A → B` be a linear map and `P : A × B → R` a bilinear pairing such that the bilinear form
`P x (j y)` on `A` is symmetric. Every `c` in the range of `j` then has a well-defined **relative
square**

`c² = P x c`  for any `x` with `j x = c`

(`LinearMap.relativeSquare`). It does not depend on the lift: if `j x = j x' = c`, then
`P x c = P x (j x') = P x' (j x) = P x' c` by symmetry
(`LinearMap.relativeSquare_eq_of_apply_eq`). No subtraction or division is used, so this holds
over every commutative semiring. Outside the range of `j` the relative square is `0` by convention.

The model is a compact oriented four-manifold `W` with boundary, over `ℚ`: `A = H²(W, ∂W)`,
`B = H²(W)`, `j` the map forgetting the boundary condition, and `P x y = ⟨x ∪ y, [W, ∂W]⟩`.
The form `P x (j y)` is the intersection form of `W`. A class `c ∈ H²(W)` restricting to a torsion
class on `∂W` lies in the range of `j` rationally, and `c²` is its rational square; this is how
the square `c₁(𝔰)²` of the first Chern class of a spinᶜ structure enters the degree
`(c₁(𝔰)² - 2 χ(W) - 3 σ(W)) / 4` of the Heegaard Floer cobordism maps. The form `P x (j y)` may be
degenerate, as for cobordisms between three-manifolds with positive first Betti number. When `j`
is injective the lift is unique and no symmetry is needed (`LinearMap.relativeSquare_of_injective`);
when `j` is an isomorphism, `c² = P (j⁻¹ c) c` (`LinearMap.relativeSquare_linearEquiv`), which for
a nonsingular intersection matrix `Q` is the familiar `c · Q⁻¹ c`.

The relative square is a quadratic function on the range of `j`: it is homogeneous of degree two
(`LinearMap.relativeSquare_smul`), even (`LinearMap.relativeSquare_neg`), and its polarization is
`P x c'` for a lift `x` of `c` (`LinearMap.relativeSquare_add`). In particular translating by
twice a class of the range changes it by

`(c + 2 j l)² = c² + 4 (P l c + P l (j l))`

(`LinearMap.relativeSquare_add_two_smul`), the change of `c₁²` under a change of spinᶜ structure
by a relative class `l`. The form `P x (j y)` of an orthogonal sum of pairings is the product
`LinearMap.BilinForm.prod` of the two forms
(`LinearMap.compl₁₂_fst_add_compl₁₂_snd_compl₂_prodMap`), and the relative square is additive
under orthogonal sums (`LinearMap.relativeSquare_compl₁₂_fst_add_compl₁₂_snd`), as for boundary
sums and blowups of four-manifolds, and negating the pairing, as reversing the orientation of `W`
does, negates it (`LinearMap.neg_relativeSquare`).

## Main definitions

* `LinearMap.relativeSquare`: the square `P x c` of `c = j x`, independent of the lift `x`.

## Main results

* `LinearMap.relativeSquare_eq_of_apply_eq`: `c² = P x c` for every lift `x` of `c`.
* `LinearMap.relativeSquare_add`: the polarization identity on the range of `j`.
* `LinearMap.relativeSquare_add_two_smul`: `(c + 2 j l)² = c² + 4 (P l c + P l (j l))`.
* `LinearMap.relativeSquare_of_injective`: `(j x)² = P x (j x)` when `j` is injective.
* `LinearMap.relativeSquare_linearEquiv`: `c² = P (j⁻¹ c) c` when `j` is an isomorphism.
* `LinearMap.relativeSquare_compl₁₂_fst_add_compl₁₂_snd`: additivity under orthogonal sums.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic triangles and invariants for smooth four-manifolds*,
  Adv. Math. **202** (2006), [arXiv:math/0110169](https://arxiv.org/abs/math/0110169), §7
  (the rational square of `c₁` for cobordisms with torsion boundary restrictions, equation (11) of
  Theorem 7.1).
-/

public section

namespace LinearMap

variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid B]
  [Module R B] (P : A →ₗ[R] B →ₗ[R] R) (j : A →ₗ[R] B)

/-- The **relative square** of `c`: the value `P x c` for any `x` with `j x = c`, which does not
depend on `x` when the form `P x (j y)` is symmetric (`LinearMap.relativeSquare_eq_of_apply_eq`).
It is `0` when `c` is not in the range of `j`. -/
noncomputable def relativeSquare (c : B) : R :=
  open Classical in
  if h : c ∈ range j then P (Classical.choose (mem_range.1 h)) c else 0

variable {P j}

/-- **The relative square through any lift.** If the form `P x (j y)` is symmetric and `j x = c`,
then `c² = P x c`. -/
theorem relativeSquare_eq_of_apply_eq (hP : (P.compl₂ j).IsSymm) {x : A} {c : B} (hx : j x = c) :
    P.relativeSquare j c = P x c := by
  have hc : c ∈ range j := ⟨x, hx⟩
  have hspec : j (Classical.choose (mem_range.1 hc)) = c := Classical.choose_spec (mem_range.1 hc)
  rw [relativeSquare, dite_eq_left hc]
  calc P (Classical.choose (mem_range.1 hc)) c
      = P (Classical.choose (mem_range.1 hc)) (j x) := by rw [hx]
    _ = P x (j (Classical.choose (mem_range.1 hc))) := hP.eq _ _
    _ = P x c := by rw [hspec]

/-- The relative square of `j x` is `P x (j x)`, the value of the form `P x (j y)` on the diagonal.
-/
theorem relativeSquare_apply (hP : (P.compl₂ j).IsSymm) (x : A) :
    P.relativeSquare j (j x) = P x (j x) :=
  relativeSquare_eq_of_apply_eq hP rfl

/-- Outside the range of `j` the relative square is `0`. -/
theorem relativeSquare_of_notMem_range {c : B} (hc : c ∉ range j) : P.relativeSquare j c = 0 :=
  dite_eq_right hc

/-- The relative square of `0` is `0`. -/
@[simp]
theorem relativeSquare_zero : P.relativeSquare j 0 = 0 := by
  rw [relativeSquare, dite_eq_left (zero_mem _), map_zero]

/-- If the relative group `A` is trivial, every relative square vanishes. -/
@[simp]
theorem relativeSquare_of_subsingleton [Subsingleton A] (c : B) : P.relativeSquare j c = 0 := by
  by_cases hc : c ∈ range j
  · obtain ⟨x, rfl⟩ := hc
    rw [Subsingleton.elim x 0, map_zero, relativeSquare_zero]
  · exact relativeSquare_of_notMem_range hc

/-- **Homogeneity.** On the range of `j`, `(t • c)² = t² c²`. -/
theorem relativeSquare_smul (hP : (P.compl₂ j).IsSymm) {c : B} (hc : c ∈ range j) (t : R) :
    P.relativeSquare j (t • c) = t ^ 2 * P.relativeSquare j c := by
  obtain ⟨x, rfl⟩ := hc
  rw [← map_smul, relativeSquare_apply hP, relativeSquare_apply hP]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- **Polarization.** If `j x = c` and `c'` lies in the range of `j`, then
`(c + c')² = c² + 2 P x c' + c'²`. -/
theorem relativeSquare_add (hP : (P.compl₂ j).IsSymm) {x : A} {c c' : B} (hx : j x = c)
    (hc' : c' ∈ range j) :
    P.relativeSquare j (c + c') =
      P.relativeSquare j c + 2 * P x c' + P.relativeSquare j c' := by
  obtain ⟨y, rfl⟩ := hc'
  subst hx
  have hsymm : P y (j x) = P x (j y) := hP.eq y x
  rw [← map_add, relativeSquare_apply hP, relativeSquare_apply hP, relativeSquare_apply hP]
  simp only [map_add, LinearMap.add_apply, hsymm]
  ring

/-- **Translation by twice a class of the range.** If `j x = c`, then
`(c + 2 j l)² = c² + 4 (P l c + P l (j l))`. For a four-manifold this is the change of the square
of the first Chern class under the change of spinᶜ structure by a relative class `l`. -/
theorem relativeSquare_add_two_smul (hP : (P.compl₂ j).IsSymm) {x : A} {c : B} (hx : j x = c)
    (l : A) :
    P.relativeSquare j (c + (2 : R) • j l) =
      P.relativeSquare j c + 4 * (P l c + P l (j l)) := by
  subst hx
  have hsymm : P x (j l) = P l (j x) := hP.eq x l
  rw [relativeSquare_add hP rfl ⟨(2 : R) • l, map_smul j 2 l⟩, relativeSquare_smul hP ⟨l, rfl⟩,
    relativeSquare_apply hP, relativeSquare_apply hP l, map_smul, smul_eq_mul, hsymm]
  ring

/-- When `j` is injective, the lift of `j x` is `x` itself, so `(j x)² = P x (j x)` without any
symmetry assumption. -/
theorem relativeSquare_of_injective (hj : Function.Injective j) (x : A) :
    P.relativeSquare j (j x) = P x (j x) := by
  have hc : j x ∈ range j := ⟨x, rfl⟩
  rw [relativeSquare, dite_eq_left hc, hj (Classical.choose_spec (mem_range.1 hc))]

/-- When `j` is an isomorphism, `c² = P (j⁻¹ c) c` for every `c`. -/
@[simp]
theorem relativeSquare_linearEquiv (e : A ≃ₗ[R] B) (c : B) :
    P.relativeSquare e.toLinearMap c = P (e.symm c) c := by
  simpa using relativeSquare_of_injective (P := P) e.injective (e.symm c)

section Ring

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  {P : A →ₗ[R] B →ₗ[R] R} {j : A →ₗ[R] B}

/-- The relative square is even: `(-c)² = c²`. -/
theorem relativeSquare_neg (hP : (P.compl₂ j).IsSymm) (c : B) :
    P.relativeSquare j (-c) = P.relativeSquare j c := by
  by_cases hc : c ∈ range j
  · obtain ⟨x, rfl⟩ := hc
    rw [← map_neg, relativeSquare_apply hP, relativeSquare_apply hP]
    simp
  · rw [relativeSquare_of_notMem_range hc, relativeSquare_of_notMem_range]
    exact fun h ↦ hc (by simpa using neg_mem h)

/-- Negating the pairing negates the relative square. For a four-manifold this is the reversal of
its orientation, which negates the fundamental class `[W, ∂W]`. -/
@[simp]
theorem neg_relativeSquare (c : B) : (-P).relativeSquare j c = -P.relativeSquare j c := by
  by_cases hc : c ∈ range j
  · rw [relativeSquare, dite_eq_left hc, relativeSquare, dite_eq_left hc, LinearMap.neg_apply,
      LinearMap.neg_apply]
  · rw [relativeSquare_of_notMem_range hc, relativeSquare_of_notMem_range hc, neg_zero]

end Ring

section Prod

variable {A₁ A₂ B₁ B₂ : Type*} [AddCommMonoid A₁] [Module R A₁] [AddCommMonoid A₂] [Module R A₂]
  [AddCommMonoid B₁] [Module R B₁] [AddCommMonoid B₂] [Module R B₂]
  {P₁ : A₁ →ₗ[R] B₁ →ₗ[R] R} {P₂ : A₂ →ₗ[R] B₂ →ₗ[R] R} {j₁ : A₁ →ₗ[R] B₁} {j₂ : A₂ →ₗ[R] B₂}

/-- The form `P x (j y)` of the orthogonal sum `P₁ x₁ y₁ + P₂ x₂ y₂` of two pairings, with
`j = j₁ × j₂`, is the product of the forms `P₁ x₁ (j₁ y₁)` and `P₂ x₂ (j₂ y₂)`. -/
theorem compl₁₂_fst_add_compl₁₂_snd_compl₂_prodMap :
    (P₁.compl₁₂ (fst R A₁ A₂) (fst R B₁ B₂) + P₂.compl₁₂ (snd R A₁ A₂) (snd R B₁ B₂)).compl₂
      (j₁.prodMap j₂) = BilinForm.prod (P₁.compl₂ j₁) (P₂.compl₂ j₂) := by
  ext x y <;> simp

/-- **Additivity under orthogonal sums.** For the orthogonal sum of two pairings and classes
`c₁`, `c₂` in the ranges of `j₁` and `j₂`, `(c₁, c₂)² = c₁² + c₂²`. -/
theorem relativeSquare_compl₁₂_fst_add_compl₁₂_snd (h₁ : (P₁.compl₂ j₁).IsSymm)
    (h₂ : (P₂.compl₂ j₂).IsSymm) {c₁ : B₁} {c₂ : B₂} (hc₁ : c₁ ∈ range j₁)
    (hc₂ : c₂ ∈ range j₂) :
    (P₁.compl₁₂ (fst R A₁ A₂) (fst R B₁ B₂) + P₂.compl₁₂ (snd R A₁ A₂) (snd R B₁ B₂)).relativeSquare
        (j₁.prodMap j₂) (c₁, c₂) =
      P₁.relativeSquare j₁ c₁ + P₂.relativeSquare j₂ c₂ := by
  obtain ⟨x₁, rfl⟩ := hc₁
  obtain ⟨x₂, rfl⟩ := hc₂
  have h : ((P₁.compl₁₂ (fst R A₁ A₂) (fst R B₁ B₂) +
      P₂.compl₁₂ (snd R A₁ A₂) (snd R B₁ B₂)).compl₂ (j₁.prodMap j₂)).IsSymm := by
    rw [compl₁₂_fst_add_compl₁₂_snd_compl₂_prodMap, ← BilinForm.isSymm_iff]
    exact BilinForm.isSymm_prod_iff.2 ⟨BilinForm.isSymm_iff.2 h₁, BilinForm.isSymm_iff.2 h₂⟩
  rw [relativeSquare_eq_of_apply_eq h (x := (x₁, x₂))
      (prodMap_apply j₁ j₂ (x₁, x₂)),
    relativeSquare_apply h₁, relativeSquare_apply h₂]
  simp

end Prod

end LinearMap
