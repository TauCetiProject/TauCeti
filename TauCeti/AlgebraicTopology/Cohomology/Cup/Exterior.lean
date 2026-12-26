/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Iterated cup products of classes of degree one

Let `k` be a commutative ring and write `Hⁿ(X)` for the singular cohomology of a space `X` with
coefficients in `k`, with the cup product along `k ≅ k ⊗ k`. The iterated cup product
`a₀ ⌣ (a₁ ⌣ (⋯ ⌣ aₙ₋₁))` of `n` classes of degree one, with the unit class as the empty product,
is a multilinear map `H¹(X)ⁿ → Hⁿ(X)` (`TopCat.singularCupMultilinear`), natural in `X`
(`TopCat.singularCohomologyMap_singularCupMultilinear`).

When the cup square of every class of degree one vanishes, this map is alternating: graded
commutativity gives `b ⌣ (a ⌣ c) = -(a ⌣ (b ⌣ c))` for `a` and `b` of degree one, so a repeated
factor can be moved next to its twin, where it squares to zero. It then induces a linear map
`⋀ⁿ H¹(X) → Hⁿ(X)` (`TopCat.singularCupExteriorPower`), sending `a₀ ∧ ⋯ ∧ aₙ₋₁` to the iterated
cup product. Graded commutativity alone only shows that the square of a class of degree one has
order two, and over `ℤ / 2` the square of the generator of `H¹(ℝP²)` is nonzero, so the
vanishing of the squares is a hypothesis. It holds on a torus with integer coefficients, where
each map `⋀ⁿ H¹ → Hⁿ` is bijective (`AddCircle.bijective_singularCupExteriorPower_pi`).

These maps are multiplicative: for `x ∈ ⋀ᵖ H¹(X)` and `y ∈ ⋀^q H¹(X)`, the wedge product
`x ∧ y ∈ ⋀ᵖ⁺^q H¹(X)` goes to the cup product of the images of `x` and `y`
(`TopCat.singularCupExteriorPower_wedge`). For `x = a₀ ∧ ⋯ ∧ aₚ₋₁` this is the associativity of
the cup product, by induction on `p` from the case of a single vector
(`TopCat.singularCupExteriorPower_ι_mul`), and both sides are linear in `x`.

## Main definitions

* `TopCat.singularCupMultilinear`: the iterated cup product of classes of degree one.
* `TopCat.singularCupAlternatingMap`: the same, as an alternating map, when the squares of the
  classes of degree one vanish.
* `TopCat.singularCupExteriorPower`: the induced map `⋀ⁿ H¹(X) → Hⁿ(X)`.

## Main results

* `TopCat.singularCohomologyMap_singularCupMultilinear`: naturality of the iterated cup product.
* `TopCat.singularCohomologyMap_mem_span_range_singularCupMultilinear`,
  `TopCat.singularCup_mem_span_range_singularCupMultilinear`: pullbacks, and cup products with a
  class of degree one, preserve the span of the iterated cup products.
* `TopCat.singularCupExteriorPower_ιMulti`: the exterior power map sends `a₀ ∧ ⋯ ∧ aₙ₋₁` to the
  iterated cup product.
* `TopCat.range_singularCupExteriorPower`: its range is the span of the iterated cup products.
* `TopCat.singularCupExteriorPower_ι_mul`, `TopCat.singularCupExteriorPower_wedge`: the exterior
  power maps send the wedge product to the cup product.
* `TopCat.singularCohomologyMap_eq_det_smul_of_surjective`: when cup squares of classes of degree
  one vanish, `H¹(X)` is free of rank `n` and the iterated cup products of `n` classes of degree
  one span `Hⁿ(X)`, a self-map of `X` acts on `Hⁿ(X)` by its determinant on `H¹(X)`.
* `TopCat.integralCohomologyEquiv_integralCupProd`: for integral cohomology in the convention of
  `TopCat.integralCohomology`, the iterated cup product `TopCat.integralCupProd` is this one, read
  in unit coefficients through `TopCat.integralCohomologyEquiv`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, Theorem 3.11 (graded commutativity) and Example 3.16 (the exterior algebra of a
  torus).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

universe w

namespace TopCat

variable {k : Type w} [CommRing k] (X : TopCat.{w})

section Multilinear

variable (k) in
/-- The iterated cup product `a₀ ⌣ (a₁ ⌣ (⋯ ⌣ aₙ₋₁))` of `n` classes of degree one, a
multilinear map `H¹(X)ⁿ → Hⁿ(X)`; the empty product is the unit class. -/
def singularCupMultilinear : (n : ℕ) → MultilinearMap (RingHom.id k)
    (fun _ : Fin n ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n)
  | 0 => MultilinearMap.constOfIsEmpty (RingHom.id k) _ X.singularCohomologyZeroOne
  | n + 1 => LinearMap.uncurryLeft
      { toFun := fun a ↦
          (X.singularCup k (λ_ _).inv (λ_ _).hom 1 n (n + 1) (add_comm 1 n) a).compMultilinearMap
            (singularCupMultilinear n)
        map_add' := fun a b ↦ by rw [map_add, LinearMap.add_compMultilinearMap]
        map_smul' := fun c a ↦ by rw [map_smul, LinearMap.smul_compMultilinearMap]; rfl }

/-- The empty cup product is the unit class. -/
@[simp]
theorem singularCupMultilinear_zero_apply
    (v : Fin 0 → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1) :
    X.singularCupMultilinear k 0 v = X.singularCohomologyZeroOne :=
  (rfl)

/-- The iterated cup product of `n + 1` classes is the cup product of the first one with the
iterated cup product of the others. -/
theorem singularCupMultilinear_succ_apply (n : ℕ)
    (v : Fin (n + 1) → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1) :
    X.singularCupMultilinear k (n + 1) v =
      X.singularCup k (λ_ _).inv (λ_ _).hom 1 n (n + 1) (add_comm 1 n) (v 0)
        (X.singularCupMultilinear k n (Fin.tail v)) :=
  (rfl)

/-- The cup product of a single class of degree one is that class. -/
@[simp]
theorem singularCupMultilinear_one_apply
    (v : Fin 1 → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1) :
    X.singularCupMultilinear k 1 v = v 0 := by
  rw [singularCupMultilinear_succ_apply, singularCupMultilinear_zero_apply]
  exact X.singularCup_singularCohomologyZeroOne_right _ (v 0)

/-- **Naturality of the iterated cup product**: pulling back an iterated cup product along a
continuous map `f` is the iterated cup product of the pulled-back classes. -/
theorem singularCohomologyMap_singularCupMultilinear {Y : TopCat.{w}} (f : Y ⟶ X) (n : ℕ)
    (v : Fin n → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1) :
    TopCat.singularCohomologyMap f n (X.singularCupMultilinear k n v) =
      Y.singularCupMultilinear k n (fun i ↦ TopCat.singularCohomologyMap f 1 (v i)) := by
  induction n with
  | zero =>
    rw [singularCupMultilinear_zero_apply, singularCupMultilinear_zero_apply]
    exact TauCeti.singularCohomologyMap_singularCohomologyZeroOne f
  | succ n ih =>
    rw [singularCupMultilinear_succ_apply, singularCupMultilinear_succ_apply,
      ← singularCup_naturality, ih]
    simp only [Fin.tail_def]

/-- Pulling back along a continuous map `f` sends cup products of classes of degree one to cup
products of classes of degree one, so it maps their span into their span. -/
theorem singularCohomologyMap_mem_span_range_singularCupMultilinear {Y : TopCat.{w}} (f : Y ⟶ X)
    {n : ℕ} {x : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n}
    (hx : x ∈ Submodule.span k (Set.range (X.singularCupMultilinear k n))) :
    TopCat.singularCohomologyMap f n x ∈
      Submodule.span k (Set.range (Y.singularCupMultilinear k n)) := by
  refine (Submodule.span_le
    (p := (Submodule.span k (Set.range (Y.singularCupMultilinear k n))).comap
      (TopCat.singularCohomologyMap f n).hom).2 ?_) hx
  rintro _ ⟨v, rfl⟩
  exact Submodule.subset_span ⟨_, (X.singularCohomologyMap_singularCupMultilinear f n v).symm⟩

/-- The cup product with a class `a` of degree one maps the span of the cup products of `n`
classes of degree one into the span of the cup products of `n + 1` such classes. -/
theorem singularCup_mem_span_range_singularCupMultilinear {n : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    {x : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n}
    (hx : x ∈ Submodule.span k (Set.range (X.singularCupMultilinear k n))) :
    X.singularCup k (λ_ _).inv (λ_ _).hom 1 n (n + 1) (add_comm 1 n) a x ∈
      Submodule.span k (Set.range (X.singularCupMultilinear k (n + 1))) := by
  refine (Submodule.span_le
    (p := (Submodule.span k (Set.range (X.singularCupMultilinear k (n + 1)))).comap
      (X.singularCup k (λ_ _).inv (λ_ _).hom 1 n (n + 1) (add_comm 1 n) a)).2 ?_) hx
  rintro _ ⟨v, rfl⟩
  refine Submodule.subset_span ⟨Fin.cons a v, ?_⟩
  rw [singularCupMultilinear_succ_apply, Fin.cons_zero, Fin.tail_cons]

end Multilinear

section Alternating

variable {X}
variable (hX : ∀ a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1,
  X.singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl a a = 0)
include hX

/-- If the squares of the classes of degree one vanish, the cup product of a class of degree one
with an iterated cup product containing it vanishes. -/
private lemma singularCup_singularCupMultilinear_eq_zero (n : ℕ)
    (w : Fin n → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    (j : Fin n) :
    X.singularCup k (λ_ _).inv (λ_ _).hom 1 n (n + 1) (add_comm 1 n) (w j)
      (X.singularCupMultilinear k n w) = 0 := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [singularCupMultilinear_succ_apply]
    cases j using Fin.cases with
    | zero =>
      -- `a ⌣ (a ⌣ b) = (a ⌣ a) ⌣ b = 0`
      rw [← X.singularCup_assoc_tensorUnit k (μ := (λ_ _).hom) (MonObj.mul_assoc _) rfl
        (by omega) (add_comm 1 n) (add_comm 1 (n + 1)), hX, map_zero, LinearMap.zero_apply]
    | succ j =>
      -- `a ⌣ (c ⌣ b) = -(c ⌣ (a ⌣ b))`, and `a ⌣ b = 0` as `a` occurs in `b`
      have h := ih (Fin.tail w) j
      simp only [Fin.tail_def] at h ⊢
      rw [X.singularCup_left_comm_tensorUnit k (μ := (λ_ _).hom) (IsCommMonObj.mul_comm _)
        (MonObj.mul_assoc _) (add_comm 1 n) (add_comm 1 (n + 1)) (add_comm 1 n)
        (add_comm 1 (n + 1)), h, map_zero, smul_zero]

/-- If the squares of the classes of degree one vanish, an iterated cup product of classes of
degree one with a repeated factor vanishes. -/
private lemma singularCupMultilinear_eq_zero_of_eq (n : ℕ)
    (v : Fin n → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    {i j : Fin n} (hv : v i = v j) (hij : i ≠ j) :
    X.singularCupMultilinear k n v = 0 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [singularCupMultilinear_succ_apply]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j => rw [hv]; exact singularCup_singularCupMultilinear_eq_zero hX _ (Fin.tail v) j
    | succ i =>
      cases j using Fin.cases with
      | zero => rw [← hv]; exact singularCup_singularCupMultilinear_eq_zero hX _ (Fin.tail v) i
      | succ j => rw [ih (Fin.tail v) hv (fun h ↦ hij (congrArg Fin.succ h)), map_zero]

variable (k) in
/-- When the squares of the classes of degree one vanish, the iterated cup product of `n` classes
of degree one, as an alternating map `H¹(X)ⁿ → Hⁿ(X)`. -/
def singularCupAlternatingMap (n : ℕ) :
    X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1 [⋀^Fin n]→ₗ[k]
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n where
  __ := X.singularCupMultilinear k n
  map_eq_zero_of_eq' v _ _ hv hij := singularCupMultilinear_eq_zero_of_eq hX n v hv hij

@[simp]
theorem singularCupAlternatingMap_apply (n : ℕ)
    (v : Fin n → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1) :
    singularCupAlternatingMap k hX n v = X.singularCupMultilinear k n v :=
  (rfl)

variable (k) in
/-- When the squares of the classes of degree one vanish, the linear map `⋀ⁿ H¹(X) → Hⁿ(X)`
induced by the cup product, sending `a₀ ∧ ⋯ ∧ aₙ₋₁` to `a₀ ⌣ (a₁ ⌣ (⋯ ⌣ aₙ₋₁))`. -/
def singularCupExteriorPower (n : ℕ) :
    ⋀[k]^n (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1) →ₗ[k]
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n :=
  exteriorPower.alternatingMapLinearEquiv (singularCupAlternatingMap k hX n)

@[simp]
theorem singularCupExteriorPower_ιMulti (n : ℕ)
    (v : Fin n → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1) :
    singularCupExteriorPower k hX n (exteriorPower.ιMulti k n v) =
      X.singularCupMultilinear k n v :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v

/-- The range of the exterior power map `⋀ⁿ H¹(X) → Hⁿ(X)` is the span of the cup products of
`n` classes of degree one. -/
theorem range_singularCupExteriorPower (n : ℕ) :
    LinearMap.range (singularCupExteriorPower k hX n) =
      Submodule.span k (Set.range (X.singularCupMultilinear k n)) := by
  rw [LinearMap.range_eq_map, ← exteriorPower.ιMulti_span, Submodule.map_span, ← Set.range_comp]
  congr 2
  ext v
  exact singularCupExteriorPower_ιMulti hX n v

/-- **The exterior power map is multiplicative on a vector**: for `a ∈ H¹(X)` and `z ∈ ⋀ᵐ H¹(X)`,
the map `⋀ᵐ⁺¹ H¹(X) → Hᵐ⁺¹(X)` sends `a ∧ z` to `a ⌣ z`. The product `a ∧ z` is taken in the
exterior algebra, where it lies in `⋀ᵐ⁺¹ H¹(X)` by
`TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower`. -/
theorem singularCupExteriorPower_ι_mul {m : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    (z : ⋀[k]^m (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)) :
    singularCupExteriorPower k hX (m + 1)
        ⟨ExteriorAlgebra.ι k a * z, TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower a z.property⟩ =
      X.singularCup k (λ_ _).inv (λ_ _).hom 1 m (m + 1) (add_comm 1 m) a
        (singularCupExteriorPower k hX m z) := by
  -- Both sides are linear in `z`; compare them on `z = w₀ ∧ ⋯ ∧ wₘ₋₁`.
  have key : (singularCupExteriorPower k hX (m + 1)).comp (TauCeti.ExteriorAlgebra.wedgeLeft a m) =
      (X.singularCup k (λ_ _).inv (λ_ _).hom 1 m (m + 1) (add_comm 1 m) a).comp
        (singularCupExteriorPower k hX m) := by
    ext v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti, singularCupExteriorPower_ιMulti,
      singularCupMultilinear_succ_apply, Fin.cons_zero, Fin.tail_cons]
  exact (congrArg (singularCupExteriorPower k hX (m + 1))
    (Subtype.ext (TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply a m z).symm)).trans
      (LinearMap.congr_fun key z)

/-- The case `x = v₀ ∧ ⋯ ∧ vₚ₋₁` of `singularCupExteriorPower_wedge`, by induction on `p`, for any
`z ∈ ⋀ⁿ H¹(X)` equal to `x ∧ y` in the exterior algebra. -/
private lemma singularCupExteriorPower_ιMulti_mul {q : ℕ}
    (y : ⋀[k]^q (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)) :
    ∀ (p : ℕ) (v : Fin p → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
      (n : ℕ) (h : p + q = n)
      (z : ⋀[k]^n (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)),
      (z : ExteriorAlgebra k
        (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)) =
        ExteriorAlgebra.ιMulti k p v * y →
      singularCupExteriorPower k hX n z =
        X.singularCup k (λ_ _).inv (λ_ _).hom p q n h (X.singularCupMultilinear k p v)
          (singularCupExteriorPower k hX q y)
  | 0, v, n, h, z, hz => by
    obtain rfl : q = n := by omega
    obtain rfl : z = y := Subtype.ext (by simp [hz])
    rw [singularCupMultilinear_zero_apply, singularCup_singularCohomologyZeroOne_left]
  | p + 1, v, n, h, z, hz => by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨p + q, by omega⟩
    -- `v' ∧ y`, for `v = v₀ ∧ v'`, moved to degree `n`.
    let z' := LinearEquiv.ofEq _ _ (congrArg (⋀[k]^·
      (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1))
        (show p + q = n by omega)) (exteriorPower.wedge k _ p q
          (exteriorPower.ιMulti k p (Fin.tail v)) y)
    -- `(v₀ ∧ v') ∧ y = v₀ ∧ (v' ∧ y)`, then the case `p = 1` and associativity of `⌣`.
    obtain rfl : z = ⟨_, TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower (v 0) z'.property⟩ :=
      Subtype.ext (by
        simp [z', hz, ExteriorAlgebra.ιMulti_succ_apply, mul_assoc, Matrix.vecTail, Fin.tail_def,
          Function.comp_def])
    rw [singularCupExteriorPower_ι_mul hX (v 0) z',
      singularCupExteriorPower_ιMulti_mul y p (Fin.tail v) n (by omega) z' (by simp [z']),
      singularCupMultilinear_succ_apply,
      X.singularCup_assoc_tensorUnit k (μ := (λ_ _).hom) (MonObj.mul_assoc _) (add_comm 1 p) h
        (by omega : p + q = n) (add_comm 1 n)]

/-- **The exterior power maps are multiplicative**: for `x ∈ ⋀ᵖ H¹(X)` and `y ∈ ⋀^q H¹(X)`, the
map `⋀ᵖ⁺^q H¹(X) → Hᵖ⁺^q(X)` sends the wedge product `x ∧ y` to `x ⌣ y`, the cup product of the
images of `x` and `y`. -/
theorem singularCupExteriorPower_wedge {p q : ℕ}
    (x : ⋀[k]^p (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1))
    (y : ⋀[k]^q (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)) :
    singularCupExteriorPower k hX (p + q) (exteriorPower.wedge k _ p q x y) =
      X.singularCup k (λ_ _).inv (λ_ _).hom p q (p + q) rfl (singularCupExteriorPower k hX p x)
        (singularCupExteriorPower k hX q y) := by
  -- Both sides are linear in `x`; compare them on `x = v₀ ∧ ⋯ ∧ vₚ₋₁`, by induction on `p`.
  suffices key :
      (singularCupExteriorPower k hX (p + q)).comp ((exteriorPower.wedge k _ p q).flip y) =
      (X.singularCup k (λ_ _).inv (λ_ _).hom p q (p + q) rfl).flip
        (singularCupExteriorPower k hX q y) ∘ₗ singularCupExteriorPower k hX p from
    LinearMap.congr_fun key x
  ext v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    singularCupExteriorPower_ιMulti]
  exact singularCupExteriorPower_ιMulti_mul hX y p v (p + q) rfl _ (by simp)

/-- **A self-map acts on top cup products by its determinant on `H¹`.** Suppose that the cup square
of every class of `H¹(X; k)` vanishes, that `H¹(X; k)` has a basis of `n` elements, and that the
cup products of `n` classes of degree one span `Hⁿ(X; k)`. Then every continuous `g : X → X` pulls
back each class of `Hⁿ(X; k)` to the determinant of `g^*` on `H¹(X; k)` times itself: the cup
product map `⋀ⁿ H¹(X; k) → Hⁿ(X; k)` is natural, and `⋀ⁿ` of an endomorphism of a free module of
rank `n` is multiplication by its determinant. -/
theorem singularCohomologyMap_eq_det_smul_of_surjective {n : ℕ}
    (b : Module.Basis (Fin n) k
      (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1))
    (hC : Function.Surjective (singularCupExteriorPower k hX n)) (g : X ⟶ X)
    (x : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n) :
    TopCat.singularCohomologyMap g n x =
      LinearMap.det (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
        (M := 𝟙_ (ModuleCat.{w} k)) g 1).hom • x := by
  -- The cup product map `⋀ⁿ H¹(X; k) → Hⁿ(X; k)` intertwines `⋀ⁿ g^*` with `g^*`.
  have hnat : (TopCat.singularCohomologyMap g n).hom ∘ₗ singularCupExteriorPower k hX n =
      singularCupExteriorPower k hX n ∘ₗ
        exteriorPower.map n (TopCat.singularCohomologyMap g 1).hom := by
    refine LinearMap.ext_on (exteriorPower.ιMulti_span k n _) ?_
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, singularCupExteriorPower_ιMulti,
      exteriorPower.map_apply_ιMulti, singularCupExteriorPower_ιMulti]
    exact singularCohomologyMap_singularCupMultilinear X g n v
  obtain ⟨y, rfl⟩ := hC x
  calc TopCat.singularCohomologyMap g n (singularCupExteriorPower k hX n y)
      = singularCupExteriorPower k hX n
          (exteriorPower.map n (TopCat.singularCohomologyMap g 1).hom y) :=
        LinearMap.congr_fun hnat y
    _ = singularCupExteriorPower k hX n
          (LinearMap.det (TopCat.singularCohomologyMap g 1).hom • y) := by
        rw [b.map_exteriorPower_top_eq_det_smul, LinearMap.smul_apply, LinearMap.id_apply]
    _ = _ := map_smul _ _ _

end Alternating

section Integral

/-! ### Integral coefficients -/

-- Cohomology with unit coefficients carries the `ℤ`-linear structure of a category of modules;
-- for `k = ℤ`, instance search would otherwise find the `ℤ`-linear structure
-- `Linear.preadditiveIntLinear` of a preadditive category instead.
attribute [local instance 1100] ModuleCat.instLinear

variable (X : TopCat.{0})

/-- In unit coefficients, the iterated integral cup product `TopCat.integralCupProd` of classes of
degree one is the iterated cup product `TopCat.singularCupMultilinear`. -/
theorem integralCohomologyEquiv_integralCupProd (r : ℕ) (v : Fin r → X.integralCohomology 1) :
    X.integralCohomologyEquiv r (X.integralCupProd r v) =
      X.singularCupMultilinear ℤ r (fun i ↦ X.integralCohomologyEquiv 1 (v i)) := by
  induction r with
  | zero =>
    rw [integralCupProd_zero, singularCupMultilinear_zero_apply]
    exact X.integralCohomologyEquiv_integralCohomologyOne
  | succ r ih =>
    rw [integralCupProd_succ, integralCohomologyEquiv_integralCup, ih,
      singularCupMultilinear_succ_apply]
    simp only [Fin.tail_def]

end Integral

end TopCat
