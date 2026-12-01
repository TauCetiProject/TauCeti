/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.LinearAlgebra.BilinearForm.AlternatingFourForm

/-!
# Fourfold cup pairings of degree-one classes

Let `X` be a space, `k` a commutative ring in which `2` is invertible, and `μ ∈ H₄(X; k)` a
homology class, such as the fundamental class of a closed oriented four-manifold. For classes
`a, b, c, d ∈ H¹(X; k)` the **fourfold cup pairing**

`(a, b, c, d) ↦ ⟨(a ⌣ b) ⌣ (c ⌣ d), μ⟩`

is an alternating `k`-multilinear form on `H¹(X; k)` (`TopCat.singularCupFourForm`). Indeed
classes of degree one anticommute, `b ⌣ a = -(a ⌣ b)`, so exchanging two adjacent arguments
changes the sign of the pairing, and since `2` is invertible a pairing with a repeated argument
vanishes. Its value is the cup pairing `⟨α ⌣ β, μ⟩` on `H²(X; k)`
(`TopCat.singularCupPairing`) of the products `α = a ⌣ b` and `β = c ⌣ d`.

Pairings of products through an alternating four-form are controlled by the indices of inertia
of the bilinear form (`LinearMap.BilinForm.apply_eq_zero_of_alternatingMap_of_sigPos_lt_three`):
if the fourfold pairing is nonzero, the cup pairing on `H²(X; k)` is positive definite on one
three-dimensional subspace and negative definite on another. Hence, over an ordered field `k` with
`H²(X; k)` finite dimensional, if the cup pairing on `H²(X; k)` against `μ` has positive index of
inertia at most two, every fourfold cup pairing of degree-one classes vanishes
(`TopCat.singularCupPairing_singularCup_eq_zero_of_sigPos_lt_three`), and likewise for the negative
index (`TopCat.singularCupPairing_singularCup_eq_zero_of_sigNeg_lt_three`).

For a closed oriented four-manifold `X` with `b₂⁺(X) = 1`, `k = ℝ` and `μ` the fundamental class,
this says that `⟨a₁ ⌣ a₂ ⌣ a₃ ⌣ a₄, [X]⟩ = 0` for all `aᵢ ∈ H¹(X; ℝ)`. This vanishing removes the
terms with fourfold products of degree-one classes from the Chern character of the index bundle
over the Picard torus, in the Seiberg–Witten wall-crossing formula for `b₂⁺ = 1` (Okonek–Teleman,
Lemma 13). On the four-torus, where `b₂⁺ = 3`, the four coordinate classes have fourfold pairing
`±1` with the fundamental class, so a hypothesis of this kind is needed.

## Main definitions

* `TopCat.singularCupFourForm`: the alternating four-form `(a, b, c, d) ↦ ⟨(a ⌣ b) ⌣ (c ⌣ d), μ⟩`
  on `H¹(X; k)`.

## Main results

* `TopCat.singularCupFourForm_eq_zero_of_sigPos_lt_three`,
  `TopCat.singularCupFourForm_eq_zero_of_sigNeg_lt_three`: the fourfold cup pairing vanishes when
  an index of inertia of the cup pairing on `H²(X; k)` is at most two.
* `TopCat.singularCupPairing_singularCup_eq_zero_of_sigPos_lt_three`,
  `TopCat.singularCupPairing_singularCup_eq_zero_of_sigNeg_lt_three`: the same statement for the
  values `⟨(a ⌣ b) ⌣ (c ⌣ d), μ⟩`.

## References

* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with `b₊ = 1` and the
  universal wall crossing formula*, Internat. J. Math. 7 (1996), 811–832.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology QuadraticMap

universe w

namespace TopCat

variable (X : TopCat.{w}) (k : Type w)

section FourForm

variable {X k} [CommRing k]

/-- Classes of degree one anticommute: `b ⌣ a = -(a ⌣ b)`. -/
private theorem singularCup_one_one_comm
    (a b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1) :
    X.singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl b a =
      -X.singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl a b := by
  rw [X.singularCup_gradedComm_tensorUnit k (μ := (λ_ _).hom) (by simp [unitors_inv_equal])
    (show 1 + 1 = 2 from rfl) a b]
  simp

/-- Exchanging the middle two of four classes of degree one changes the sign of their product:
`(a ⌣ c) ⌣ (b ⌣ d) = -((a ⌣ b) ⌣ (c ⌣ d))`. -/
private theorem singularCup_singularCup_swap_middle
    (a b c d : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1) :
    X.singularCup k (λ_ _).inv (λ_ _).hom 2 2 4 rfl
        (X.singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl a c)
        (X.singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl b d) =
      -X.singularCup k (λ_ _).inv (λ_ _).hom 2 2 4 rfl
        (X.singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl a b)
        (X.singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl c d) := by
  -- Reassociate both sides as `a ⌣ (- ⌣ -)` and move `c` past `b`.
  rw [X.singularCup_assoc_unit k rfl rfl rfl rfl a c,
    X.singularCup_assoc_unit k rfl rfl rfl rfl a b,
    X.singularCup_left_comm_tensorUnit k (μ := (λ_ _).hom) (by simp [unitors_inv_equal])
      (by monoidal) (show 1 + 1 = 2 from rfl) (show 1 + 2 = 3 from rfl)
      (show 1 + 1 = 2 from rfl) (show 1 + 2 = 3 from rfl) b c d]
  simp

/-- The fourfold cup pairing vanishes when two of its four arguments agree: it changes sign under
the exchange of two adjacent arguments, and `2` is invertible. -/
private theorem singularCupPairing_singularCup_eq_zero_of_eq [Invertible (2 : k)]
    (μ : ((singularHomologyFunctor (ModuleCat.{w} k) 4).obj (𝟙_ (ModuleCat.{w} k))).obj X)
    (v : Fin 4 → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    {i j : Fin 4} (hv : v i = v j) (hij : i ≠ j) :
    X.singularCupPairing k (p := 2) (q := 2) (n := 4) rfl μ
        (X.singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl (v 0) (v 1))
        (X.singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl (v 2) (v 3)) = 0 := by
  let m := X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ (𝟙_ (ModuleCat.{w} k))).hom 1 1 2
    rfl
  let B := X.singularCupPairing k (p := 2) (q := 2) (n := 4) rfl μ
  -- The pairing as a function `f` of four classes changes sign under the exchange of two
  -- adjacent arguments, so it vanishes when two of its arguments agree.
  set f := fun a b c d ↦ B (m a b) (m c d) with hf
  have h01 (a b c d) : f b a c d = -f a b c d := by
    simp only [hf, m, singularCup_one_one_comm a b, map_neg, LinearMap.neg_apply]
  have h12 (a b c d) : f a c b d = -f a b c d := by
    simp only [hf, B, m, singularCupPairing_apply]
    rw [singularCup_singularCup_swap_middle a b c d]
    simp
  have h23 (a b c d) : f a b d c = -f a b c d := by
    simp only [hf, m, singularCup_one_one_comm c d, map_neg]
  -- Since `2` is invertible, an element `y` with `y = -y` vanishes.
  have hneg {y : k} (h : y = -y) : y = 0 := by
    have h2 : (2 : k) * y = 0 := by
      rw [two_mul]
      nth_rw 1 [h]
      exact neg_add_cancel y
    rwa [(isUnit_of_invertible (2 : k)).mul_right_eq_zero] at h2
  have hz01 (a c d) : f a a c d = 0 := hneg (h01 a a c d)
  have hz12 (a b d) : f a b b d = 0 := hneg (h12 a b b d)
  have hz23 (a b c) : f a b c c = 0 := hneg (h23 a b c c)
  have hz02 (a b d) : f a b a d = 0 := by rw [h12 a a b d, hz01, neg_zero]
  have hz13 (a b c) : f a b c b = 0 := by rw [h23 a b b c, hz12, neg_zero]
  have hz03 (a b c) : f a b c a = 0 := by rw [h23 a b a c, hz02, neg_zero]
  -- The value at `v` is `f` at the four entries of `v`, by the definition of `f`.
  change f (v 0) (v 1) (v 2) (v 3) = 0
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, ne_eq,
      not_true_eq_false] at hv hij <;> rw [hv] <;>
    first
    | exact hz01 _ _ _ | exact hz12 _ _ _ | exact hz23 _ _ _
    | exact hz02 _ _ _ | exact hz13 _ _ _ | exact hz03 _ _ _

variable (X k) [Invertible (2 : k)]
  (μ : ((singularHomologyFunctor (ModuleCat.{w} k) 4).obj (𝟙_ (ModuleCat.{w} k))).obj X)

/-- **The fourfold cup pairing** on a homology class `μ ∈ H₄(X; k)`, when `2` is invertible in
`k`: the alternating `k`-multilinear form `(a, b, c, d) ↦ ⟨(a ⌣ b) ⌣ (c ⌣ d), μ⟩` on `H¹(X; k)`,
the cup pairing on `H²(X; k)` of `a ⌣ b` and `c ⌣ d`. -/
def singularCupFourForm :
    X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1 [⋀^Fin 4]→ₗ[k] k :=
  let m := X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ (𝟙_ (ModuleCat.{w} k))).hom 1 1 2
    rfl
  let B := X.singularCupPairing k (p := 2) (q := 2) (n := 4) rfl μ
  { toMultilinearMap := MultilinearMap.mk' (fun v ↦ B (m (v 0) (v 1)) (m (v 2) (v 3)))
      (fun v i x y ↦ by fin_cases i <;> simp)
      (fun v i c x ↦ by fin_cases i <;> simp)
    map_eq_zero_of_eq' := fun v _ _ hv hij ↦
      singularCupPairing_singularCup_eq_zero_of_eq μ v hv hij }

/-- The value of the fourfold cup pairing, `⟨(a ⌣ b) ⌣ (c ⌣ d), μ⟩`. -/
@[simp]
theorem singularCupFourForm_apply
    (v : Fin 4 → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1) :
    X.singularCupFourForm k μ v =
      X.singularCupPairing k (p := 2) (q := 2) (n := 4) rfl μ
        (X.singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl (v 0) (v 1))
        (X.singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl (v 2) (v 3)) :=
  (rfl)

/-- The fourfold cup pairing of `a, b, c, d` is the cup pairing of `a ⌣ b` and `c ⌣ d`. -/
theorem singularCupPairing_singularCup_eq_singularCupFourForm
    (a b c d : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1) :
    X.singularCupPairing k (p := 2) (q := 2) (n := 4) rfl μ
        (X.singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl a b)
        (X.singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl c d) =
      X.singularCupFourForm k μ ![a, b, c, d] :=
  (rfl)

end FourForm

section Signature

variable {X k} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  [FiniteDimensional k (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 2)]
  (μ : ((singularHomologyFunctor (ModuleCat.{w} k) 4).obj (𝟙_ (ModuleCat.{w} k))).obj X)

/-- **Vanishing of fourfold cup pairings when the positive index of inertia is small.** Over an
ordered field `k`, if `H²(X; k)` is finite dimensional and the cup pairing on `H²(X; k)` against
`μ ∈ H₄(X; k)` has positive index of inertia at most two, then
`⟨(a ⌣ b) ⌣ (c ⌣ d), μ⟩ = 0` for all `a, b, c, d ∈ H¹(X; k)`. For the fundamental class of a closed
oriented four-manifold this applies when `b₂⁺ ≤ 2`, in particular when `b₂⁺ = 1`. -/
theorem singularCupPairing_singularCup_eq_zero_of_sigPos_lt_three
    (hsig : sigPos (LinearMap.BilinMap.toQuadraticMap
      (X.singularCupPairing k (p := 2) (q := 2) (n := 4) rfl μ)) < 3)
    (a b c d : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1) :
    X.singularCupPairing k (p := 2) (q := 2) (n := 4) rfl μ
        (X.singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl a b)
        (X.singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl c d) = 0 :=
  LinearMap.BilinForm.apply_eq_zero_of_alternatingMap_of_sigPos_lt_three _
    (F := X.singularCupFourForm k μ)
    (fun _ _ _ _ ↦ X.singularCupPairing_singularCup_eq_singularCupFourForm k μ _ _ _ _) hsig a b c d

/-- **Vanishing of fourfold cup pairings when the negative index of inertia is small.** Over an
ordered field `k`, if `H²(X; k)` is finite dimensional and the cup pairing on `H²(X; k)` against
`μ ∈ H₄(X; k)` has negative index of inertia at most two, then
`⟨(a ⌣ b) ⌣ (c ⌣ d), μ⟩ = 0` for all `a, b, c, d ∈ H¹(X; k)`. -/
theorem singularCupPairing_singularCup_eq_zero_of_sigNeg_lt_three
    (hsig : sigNeg (LinearMap.BilinMap.toQuadraticMap
      (X.singularCupPairing k (p := 2) (q := 2) (n := 4) rfl μ)) < 3)
    (a b c d : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1) :
    X.singularCupPairing k (p := 2) (q := 2) (n := 4) rfl μ
        (X.singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl a b)
        (X.singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl c d) = 0 :=
  LinearMap.BilinForm.apply_eq_zero_of_alternatingMap_of_sigNeg_lt_three _
    (F := X.singularCupFourForm k μ)
    (fun _ _ _ _ ↦ X.singularCupPairing_singularCup_eq_singularCupFourForm k μ _ _ _ _) hsig a b c d

/-- **The fourfold cup pairing vanishes when the positive index of inertia is small**: under the
hypotheses of `TopCat.singularCupPairing_singularCup_eq_zero_of_sigPos_lt_three`, the alternating
four-form `TopCat.singularCupFourForm` is zero. -/
theorem singularCupFourForm_eq_zero_of_sigPos_lt_three
    (hsig : sigPos (LinearMap.BilinMap.toQuadraticMap
      (X.singularCupPairing k (p := 2) (q := 2) (n := 4) rfl μ)) < 3) :
    X.singularCupFourForm k μ = 0 := by
  ext v
  rw [singularCupFourForm_apply, _root_.zero_apply]
  exact singularCupPairing_singularCup_eq_zero_of_sigPos_lt_three μ hsig _ _ _ _

/-- **The fourfold cup pairing vanishes when the negative index of inertia is small**: under the
hypotheses of `TopCat.singularCupPairing_singularCup_eq_zero_of_sigNeg_lt_three`, the alternating
four-form `TopCat.singularCupFourForm` is zero. -/
theorem singularCupFourForm_eq_zero_of_sigNeg_lt_three
    (hsig : sigNeg (LinearMap.BilinMap.toQuadraticMap
      (X.singularCupPairing k (p := 2) (q := 2) (n := 4) rfl μ)) < 3) :
    X.singularCupFourForm k μ = 0 := by
  ext v
  rw [singularCupFourForm_apply, _root_.zero_apply]
  exact singularCupPairing_singularCup_eq_zero_of_sigNeg_lt_three μ hsig _ _ _ _

end Signature

end TopCat
