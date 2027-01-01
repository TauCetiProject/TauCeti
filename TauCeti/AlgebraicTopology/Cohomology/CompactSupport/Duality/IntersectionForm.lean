/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.CupPairing
public import TauCeti.AlgebraicTopology.Singular.IntersectionForm

/-!
# The Poincaré duality isomorphism and the homological intersection form

Let `M` be a closed manifold of dimension `n` with a homological orientation, and write
`[M]_ℤ ∈ Hₙ(M; ℤ)` for its fundamental class with chain coefficients `ℤ`
(`TauCeti.HomologicalOrientation.intFundamentalClass`). Capping with `[M]_ℤ` is bijective
(`TauCeti.HomologicalOrientation.bijective_singularCapLinearMap_intFundamentalClass`), which gives
the **Poincaré duality isomorphism**

`PD : Hᵖ(M; ℤ) ≃ H_q(M; ℤ)`, `α ↦ [M]_ℤ ⌢ α`, `p + q = n`

(`TauCeti.HomologicalOrientation.poincareDualEquiv`). This file transports the cup pairing
`⟨α ⌣ β, [M]_ℤ⟩` along it to homology. In a middle degree `p + p = n` the resulting bilinear
form on `H_p(M; ℤ)` is the **intersection pairing**
(`TauCeti.HomologicalOrientation.intersectionPairing`)

`x · y = ⟨PD⁻¹ x ⌣ PD⁻¹ y, [M]_ℤ⟩`.

By `⟨β, [M]_ℤ ⌢ α⟩ = ⟨α ⌣ β, [M]_ℤ⟩` it is computed by evaluating the dual of one class on the
other: `x · y = ⟨PD⁻¹ y, x⟩`
(`TauCeti.HomologicalOrientation.intersectionPairing_eq_singularKronecker`), and
`PD α · y = (-1)^(p p) ⟨α, y⟩`
(`TauCeti.HomologicalOrientation.intersectionPairing_poincareDualEquiv_left`). By graded
commutativity of the cup product it is symmetric in even degree
(`TauCeti.HomologicalOrientation.isSymm_intersectionPairing`), and since it takes values in the
torsion-free group `ℤ`, classes of finite order lie in its radical
(`TauCeti.HomologicalOrientation.intersectionPairing_eq_zero_of_isOfFinAddOrder_left`,
`TauCeti.HomologicalOrientation.intersectionPairing_eq_zero_of_isOfFinAddOrder_right`).

**Four-manifolds.** For `n = 4` the classes of embedded surfaces, such as pseudoholomorphic curves,
live in `TauCeti.secondHomology M = H₂(M; ℤ)`, computed with chain coefficients `ULift ℤ`. Reading
them with chain coefficients `ℤ` (`TauCeti.uliftIntHomologyIso`), the intersection pairing becomes
the **intersection form** `TauCeti.HomologicalOrientation.intersectionForm`, a symmetric
`TauCeti.IntersectionForm M`. A class `e ∈ H²(M; ℤ)` has the Poincaré dual
`PD_M(e) = [M] ⌢ e ∈ H₂(M; ℤ)` (`TauCeti.HomologicalOrientation.secondPoincareDualEquiv`), and the
intersection number of `PD_M(e)` with a class `y` is the evaluation `⟨e, y⟩`
(`TauCeti.HomologicalOrientation.intersectionForm_secondPoincareDualEquiv_left`). This is the
convention `A = PD_M(e)`, `A · y = e · y` in which the canonical class and the labels of
Seiberg–Witten theory on a symplectic four-manifold are compared with classes of curves.

## Main definitions

* `TauCeti.HomologicalOrientation.intersectionPairing`: the intersection pairing on
  `H_p(M; ℤ)`, `p + p = n`.
* `TauCeti.HomologicalOrientation.secondPoincareDualEquiv`: Poincaré duality
  `H²(M; ℤ) ≃ H₂(M; ℤ)` of a four-manifold, into `TauCeti.secondHomology M`.
* `TauCeti.HomologicalOrientation.intersectionForm`: the intersection form of a closed oriented
  four-manifold on `TauCeti.secondHomology M`.

## Main results

* `TauCeti.HomologicalOrientation.intersectionPairing_poincareDualEquiv`:
  `PD α · PD β = ⟨α ⌣ β, [M]_ℤ⟩`.
* `TauCeti.HomologicalOrientation.intersectionPairing_eq_singularKronecker`: `x · y = ⟨PD⁻¹ y, x⟩`.
* `TauCeti.HomologicalOrientation.isSymm_intersectionPairing`: symmetry in even degree.
* `TauCeti.HomologicalOrientation.intersectionPairing_eq_zero_of_isOfFinAddOrder_right`: torsion
  classes pair to zero.
* `TauCeti.HomologicalOrientation.intersectionForm_secondPoincareDualEquiv_left`:
  `PD_M(e) · y = ⟨e, y⟩` on a four-manifold.
* `TauCeti.HomologicalOrientation.intersectionForm_neg`: reversing the orientation negates
  intersection numbers.
* `TauCeti.HomologicalOrientation.secondPoincareDualEquiv_neg`: reversing the orientation negates
  Poincaré duals.
* `TauCeti.HomologicalOrientation.intersectionForm_map_of_homeomorph`: a homeomorphism carrying the
  fundamental class to the fundamental class preserves intersection numbers.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Theorem 3.30 and the identity `⟨ψ, x ⌢ φ⟩ = ⟨φ ⌣ ψ, x⟩` before it.
* R. E. Gompf and A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, Graduate Studies in
  Mathematics 20, AMS, 1999, Section 1.2 (the intersection form of a four-manifold).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Module AlgebraicTopology

namespace TauCeti.HomologicalOrientation

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)

-- The cohomology of `ModuleCat ℤ` carries two `ℤ`-linear structures, that of a category of modules
-- and that of a preadditive category; the cup pairing and the cap product use the first.
attribute [local instance 1100] ModuleCat.instLinear

/-! ### Poincaré duality and the intersection pairing -/

section Pairing

variable {p : ℕ}

/-- **The intersection pairing** of a closed oriented manifold `M` of dimension `n = p + p` on
`H_p(M; ℤ)`: the cup pairing `⟨α ⌣ β, [M]_ℤ⟩` of the Poincaré duals,
`x · y = ⟨PD⁻¹ x ⌣ PD⁻¹ y, [M]_ℤ⟩`. -/
def intersectionPairing (h : p + p = n) :
    LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
        (TopCat.of M)) :=
  ((TopCat.of M).singularCupPairing ℤ h (o.intFundamentalClass hn)).compl₁₂
    (o.poincareDualEquiv hn h).symm.toLinearMap (o.poincareDualEquiv hn h).symm.toLinearMap

/-- The intersection number of `x` and `y` is the cup pairing of their Poincaré duals. -/
theorem intersectionPairing_apply (h : p + p = n)
    (x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of M)) :
    o.intersectionPairing hn h x y =
      (TopCat.of M).singularCupPairing ℤ h (o.intFundamentalClass hn)
        ((o.poincareDualEquiv hn h).symm x) ((o.poincareDualEquiv hn h).symm y) :=
  (rfl)

/-- **Intersection numbers of Poincaré duals**: `PD α · PD β = ⟨α ⌣ β, [M]_ℤ⟩`. -/
@[simp]
theorem intersectionPairing_poincareDualEquiv (h : p + p = n)
    (α β : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) p) :
    o.intersectionPairing hn h (o.poincareDualEquiv hn h α) (o.poincareDualEquiv hn h β) =
      (TopCat.of M).singularCupPairing ℤ h (o.intFundamentalClass hn) α β := by
  rw [intersectionPairing_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- **The intersection number is an evaluation**: `x · y = ⟨PD⁻¹ y, x⟩`, the Kronecker pairing of
the Poincaré dual of `y` with `x`. -/
theorem intersectionPairing_eq_singularKronecker (h : p + p = n)
    (x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of M)) :
    o.intersectionPairing hn h x y =
      ((TopCat.of M).singularKronecker ℤ p ((o.poincareDualEquiv hn h).symm y)).hom x := by
  rw [intersectionPairing_apply,
    TopCat.singularCupPairing_eq_singularKronecker_singularCapLinearMap, ← poincareDualEquiv_apply,
    LinearEquiv.apply_symm_apply]

/-- **The intersection number of a Poincaré dual is an evaluation**: `PD α · y = (-1)^(p p) ⟨α, y⟩`.
In even degree the sign is `+1` (`intersectionPairing_poincareDualEquiv_left_of_even`). -/
theorem intersectionPairing_poincareDualEquiv_left (h : p + p = n)
    (α : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) p)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of M)) :
    o.intersectionPairing hn h (o.poincareDualEquiv hn h α) y =
      (-1) ^ (p * p) * ((TopCat.of M).singularKronecker ℤ p α).hom y := by
  -- `⟨PD⁻¹ y ⌣ α, [M]_ℤ⟩ = ⟨α, [M]_ℤ ⌢ PD⁻¹ y⟩ = ⟨α, y⟩`; exchanging the factors costs the sign.
  have hy : ((TopCat.of M).singularKronecker ℤ p α).hom y =
      (TopCat.of M).singularCupPairing ℤ h (o.intFundamentalClass hn)
        ((o.poincareDualEquiv hn h).symm y) α := by
    rw [TopCat.singularCupPairing_eq_singularKronecker_singularCapLinearMap,
      ← poincareDualEquiv_apply, LinearEquiv.apply_symm_apply]
  rw [hy, TopCat.singularCupPairing_gradedComm _ ℤ h h, intersectionPairing_apply,
    LinearEquiv.symm_apply_apply, ← mul_assoc, ← pow_add, (Even.add_self _).neg_one_pow, one_mul]

/-- **The intersection number of a Poincaré dual in even degree**: `PD α · y = ⟨α, y⟩`. -/
theorem intersectionPairing_poincareDualEquiv_left_of_even (hp : Even p) (h : p + p = n)
    (α : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) p)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of M)) :
    o.intersectionPairing hn h (o.poincareDualEquiv hn h α) y =
      ((TopCat.of M).singularKronecker ℤ p α).hom y := by
  rw [intersectionPairing_poincareDualEquiv_left, (hp.mul_right p).neg_one_pow, one_mul]

/-- **Reversing the orientation negates the intersection pairing.** -/
@[simp]
theorem intersectionPairing_neg (h : p + p = n)
    (x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of M)) :
    (-o).intersectionPairing hn h x y = -o.intersectionPairing hn h x y := by
  have hy : ((-o).poincareDualEquiv hn h).symm y = -(o.poincareDualEquiv hn h).symm y := by
    simp [LinearEquiv.symm_apply_eq]
  rw [intersectionPairing_eq_singularKronecker, intersectionPairing_eq_singularKronecker, hy]
  simp

/-- In a middle degree the intersection pairing is reflexive: `x · y = 0` exactly when
`y · x = 0`. -/
theorem isRefl_intersectionPairing (h : p + p = n) : (o.intersectionPairing hn h).IsRefl :=
  fun _ _ hxy ↦ (TopCat.of M).isRefl_singularCupPairing ℤ h (o.intFundamentalClass hn) _ _ hxy

/-- In an even middle degree the intersection pairing is symmetric. -/
theorem isSymm_intersectionPairing (hp : Even p) (h : p + p = n) :
    (o.intersectionPairing hn h).IsSymm :=
  LinearMap.BilinForm.isSymm_def.2 fun x y ↦ by
    rw [intersectionPairing_apply, intersectionPairing_apply]
    exact LinearMap.isSymm_def.1 ((TopCat.of M).isSymm_singularCupPairing ℤ hp h
      (o.intFundamentalClass hn)) _ _

/-- **Torsion classes pair to zero**: if `y` has finite order then `x · y = 0`. -/
theorem intersectionPairing_eq_zero_of_isOfFinAddOrder_right (h : p + p = n)
    {x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of M)} (hy : IsOfFinAddOrder y) :
    o.intersectionPairing hn h x y = 0 :=
  ((o.intersectionPairing hn h x).toAddMonoidHom.isOfFinAddOrder hy).eq_zero'

/-- **Torsion classes pair to zero**: if `x` has finite order then `x · y = 0`. -/
theorem intersectionPairing_eq_zero_of_isOfFinAddOrder_left (h : p + p = n)
    {x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of M)} (hx : IsOfFinAddOrder x) :
    o.intersectionPairing hn h x y = 0 :=
  o.isRefl_intersectionPairing hn h y x
    (o.intersectionPairing_eq_zero_of_isOfFinAddOrder_right hn h hx)

end Pairing

/-! ### The intersection form of a four-manifold -/

section FourManifold

variable (h : 2 + 2 = n)

/-- **Poincaré duality on a four-manifold**, `H²(M; ℤ) ≃ H₂(M; ℤ)`, `e ↦ PD_M(e) = [M] ⌢ e`, with
values in `TauCeti.secondHomology M`, where the classes of embedded surfaces live: the Poincaré
duality isomorphism `TauCeti.HomologicalOrientation.poincareDualEquiv` followed by the change of
chain coefficients `ℤ ≅ ULift ℤ` (`TauCeti.uliftIntHomologyIso`). -/
def secondPoincareDualEquiv :
    (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2 ≃ₗ[ℤ]
      secondHomology M :=
  (o.poincareDualEquiv hn h).trans (uliftIntHomologyIso (TopCat.of M) 2).symm.toLinearEquiv

/-- Read with chain coefficients `ℤ`, the Poincaré dual `PD_M(e)` is the cap product
`[M]_ℤ ⌢ e`. -/
@[simp]
theorem uliftIntHomologyIso_hom_secondPoincareDualEquiv
    (e : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2) :
    (uliftIntHomologyIso (TopCat.of M) 2).hom.hom (o.secondPoincareDualEquiv hn h e) =
      o.poincareDualEquiv hn h e :=
  -- `secondHomology M` and the homology of the simplicial set of `M` are the same module only up to
  -- unfolding, so `LinearEquiv.trans_apply` cannot be rewritten with. Up to that unfolding, the
  -- left side is `(iso.symm.toLinearEquiv).symm (iso.symm.toLinearEquiv (PD e))`, since
  -- `iso.hom.hom` is the inverse of `iso.symm.toLinearEquiv` by definition.
  (uliftIntHomologyIso (TopCat.of M) 2).symm.toLinearEquiv.symm_apply_apply _

/-- Reversing the orientation negates the Poincaré duals `PD_M(e)` of a four-manifold. -/
@[simp]
theorem secondPoincareDualEquiv_neg
    (e : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2) :
    (-o).secondPoincareDualEquiv hn h e = -o.secondPoincareDualEquiv hn h e :=
  -- As in `uliftIntHomologyIso_hom_secondPoincareDualEquiv`, `LinearEquiv.trans_apply` cannot be
  -- rewritten with, so the two sides are compared through the definition of the composite.
  (congrArg (uliftIntHomologyIso (TopCat.of M) 2).symm.toLinearEquiv
    (o.poincareDualEquiv_neg hn h e)).trans (map_neg _ _)

/-- **The intersection form** of a closed oriented four-manifold `M` on
`H₂(M; ℤ) = TauCeti.secondHomology M`: the intersection pairing
`TauCeti.HomologicalOrientation.intersectionPairing` of the classes read with chain coefficients
`ℤ`, `x · y = ⟨PD⁻¹ x ⌣ PD⁻¹ y, [M]_ℤ⟩`. -/
def intersectionForm : IntersectionForm M :=
  letI := AddCommGroup.toIntModule (secondHomology M)
  -- The obligations are closed in term mode: `secondHomology M` and the source of
  -- `uliftIntHomologyIso` are the same module only up to unfolding, which `rw` does not see.
  LinearMap.mk₂ ℤ
    (fun x y ↦ o.intersectionPairing hn h ((uliftIntHomologyIso (TopCat.of M) 2).hom.hom x)
      ((uliftIntHomologyIso (TopCat.of M) 2).hom.hom y))
    (fun x x' _ ↦ (congrArg (fun z ↦ o.intersectionPairing hn h z _) (map_add _ x x')).trans
      (LinearMap.map_add₂ _ _ _ _))
    (fun c x _ ↦ (congrArg (fun z ↦ o.intersectionPairing hn h z _) (map_zsmul _ c x)).trans
      (map_zsmul ((o.intersectionPairing hn h).flip _) c _))
    (fun _ y y' ↦ (congrArg (o.intersectionPairing hn h _) (map_add _ y y')).trans
      (LinearMap.map_add _ _ _))
    (fun c _ y ↦ (congrArg (o.intersectionPairing hn h _) (map_zsmul _ c y)).trans
      (map_zsmul (o.intersectionPairing hn h _) c _))

/-- The intersection number of two classes of `H₂(M; ℤ)` is that of the classes read with chain
coefficients `ℤ`. -/
theorem intersectionForm_apply (x y : secondHomology M) :
    o.intersectionForm hn h x y =
      o.intersectionPairing hn h ((uliftIntHomologyIso (TopCat.of M) 2).hom.hom x)
        ((uliftIntHomologyIso (TopCat.of M) 2).hom.hom y) :=
  (rfl)

/-- **Reversing the orientation negates the intersection form.** -/
@[simp]
theorem intersectionForm_neg (x y : secondHomology M) :
    (-o).intersectionForm hn h x y = -o.intersectionForm hn h x y :=
  o.intersectionPairing_neg hn h _ _

/-- On a connected four-manifold, the absolute values of the intersection numbers do not depend on
the orientation. -/
theorem abs_intersectionForm_eq [ConnectedSpace M] (o' : HomologicalOrientation M E n)
    (x y : secondHomology M) : |o'.intersectionForm hn h x y| = |o.intersectionForm hn h x y| := by
  rcases eq_or_eq_neg hn o o' with rfl | rfl
  · rfl
  · rw [intersectionForm_neg, abs_neg]

/-- The intersection form of a four-manifold is symmetric. -/
theorem isSymm_intersectionForm : (o.intersectionForm hn h).IsSymm :=
  letI := AddCommGroup.toIntModule (secondHomology M)
  ⟨fun _ _ ↦ (o.isSymm_intersectionPairing hn even_two h).eq _ _⟩

/-- **Intersection numbers of Poincaré duals on a four-manifold**:
`PD_M(e) · PD_M(e') = ⟨e ⌣ e', [M]_ℤ⟩`. -/
@[simp]
theorem intersectionForm_secondPoincareDualEquiv
    (e e' : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2) :
    o.intersectionForm hn h (o.secondPoincareDualEquiv hn h e) (o.secondPoincareDualEquiv hn h e') =
      (TopCat.of M).singularCupPairing ℤ h (o.intFundamentalClass hn) e e' := by
  rw [intersectionForm_apply, uliftIntHomologyIso_hom_secondPoincareDualEquiv,
    uliftIntHomologyIso_hom_secondPoincareDualEquiv, intersectionPairing_poincareDualEquiv]

/-- **The intersection number of `PD_M(e)` is the evaluation of `e`**: on a closed oriented
four-manifold, `PD_M(e) · y = ⟨e, y⟩` for every class `y ∈ H₂(M; ℤ)`, read with chain
coefficients `ℤ`. -/
theorem intersectionForm_secondPoincareDualEquiv_left
    (e : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2)
    (y : secondHomology M) :
    o.intersectionForm hn h (o.secondPoincareDualEquiv hn h e) y =
      ((TopCat.of M).singularKronecker ℤ 2 e).hom
        ((uliftIntHomologyIso (TopCat.of M) 2).hom.hom y) := by
  rw [intersectionForm_apply, uliftIntHomologyIso_hom_secondPoincareDualEquiv]
  exact o.intersectionPairing_poincareDualEquiv_left_of_even hn even_two h e _

/-- **Torsion classes pair to zero** under the intersection form of a four-manifold. -/
theorem intersectionForm_eq_zero_of_isOfFinAddOrder_right {x y : secondHomology M}
    (hy : IsOfFinAddOrder y) : o.intersectionForm hn h x y = 0 :=
  o.intersectionPairing_eq_zero_of_isOfFinAddOrder_right hn h
    ((uliftIntHomologyIso (TopCat.of M) 2).hom.hom.toAddMonoidHom.isOfFinAddOrder hy)

/-- **Torsion classes pair to zero** under the intersection form of a four-manifold. -/
theorem intersectionForm_eq_zero_of_isOfFinAddOrder_left {x y : secondHomology M}
    (hx : IsOfFinAddOrder x) : o.intersectionForm hn h x y = 0 :=
  o.intersectionPairing_eq_zero_of_isOfFinAddOrder_left hn h
    ((uliftIntHomologyIso (TopCat.of M) 2).hom.hom.toAddMonoidHom.isOfFinAddOrder hx)

/-- **The intersection form is natural under homeomorphisms.** Let `e : M ≃ₜ N` be a homeomorphism
of closed oriented four-manifolds which carries the fundamental class of `M` to that of `N`. Then
`e_* x · e_* y = x · y` for all classes `x, y ∈ H₂(M; ℤ)`. -/
theorem intersectionForm_map_of_homeomorph {N F : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F N] (o' : HomologicalOrientation N F n) (hn' : finrank ℝ F = n) (e : M ≃ₜ N)
    (he : o.mapFundamentalClass hn e.toContinuousMap = o'.fundamentalClass hn')
    (x y : secondHomology M) :
    o'.intersectionForm hn' h
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom e.toContinuousMap)).hom x)
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom e.toContinuousMap)).hom y) =
      o.intersectionForm hn h x y := by
  set f : TopCat.of M ⟶ TopCat.of N := TopCat.ofHom e.toContinuousMap
  have hint : (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).map
      f).hom (o.intFundamentalClass hn) = o'.intFundamentalClass hn' := by
    rw [intFundamentalClass_def o', ← he]
    exact (o.map_uliftIntIso_mapFundamentalClass hn e.toContinuousMap).symm
  -- `e_* PD_M(e^* α) = PD_N(α)`, by the projection formula.
  have hPD (α) : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map f).hom
        (o.secondPoincareDualEquiv hn h ((TopCat.singularCohomologyMap f 2).hom α)) =
      o'.secondPoincareDualEquiv hn' h α := by
    refine (uliftIntHomologyIso (TopCat.of N) 2).toLinearEquiv.injective ?_
    -- `homologyMap_comp_uliftIntHomologyIso_hom` and the descriptions of `PD` through
    -- `uliftIntHomologyIso` are stated on `SSet.homology` and `SSet.homologyMap`, which are
    -- `secondHomology` and `singularHomologyFunctor.map` only up to unfolding, so these steps are
    -- composed as terms rather than rewritten.
    refine (congr(($(homologyMap_comp_uliftIntHomologyIso_hom f 2)).hom
      (o.secondPoincareDualEquiv hn h ((TopCat.singularCohomologyMap f 2).hom α)))).trans ?_
    refine Eq.trans ?_ (o'.uliftIntHomologyIso_hom_secondPoincareDualEquiv hn' h α).symm
    refine (congrArg _ (o.uliftIntHomologyIso_hom_secondPoincareDualEquiv hn h _)).trans ?_
    rw [poincareDualEquiv_apply, poincareDualEquiv_apply, ← hint]
    exact TopCat.singularCapLinearMap_naturality ℤ f h _ α
  -- Every class of `M` is the dual of a class pulled back along `e`.
  have hsurj (x : secondHomology M) : ∃ α,
      o.secondPoincareDualEquiv hn h ((TopCat.singularCohomologyMap f 2).hom α) = x := by
    obtain ⟨β, rfl⟩ := (o.secondPoincareDualEquiv hn h).surjective x
    have hid : f ≫ TopCat.ofHom e.symm.toContinuousMap = 𝟙 _ :=
      (TopCat.isoOfHomeo (X := .of M) (Y := .of N) e).hom_inv_id
    refine ⟨(TopCat.singularCohomologyMap (TopCat.ofHom e.symm.toContinuousMap) 2).hom β, ?_⟩
    rw [TopCat.singularCohomologyMap_singularCohomologyMap_apply_of_comp_eq_id hid]
  obtain ⟨α, rfl⟩ := hsurj x
  obtain ⟨β, rfl⟩ := hsurj y
  rw [hPD, hPD, intersectionForm_secondPoincareDualEquiv, intersectionForm_secondPoincareDualEquiv,
    TopCat.singularCupPairing_naturality, hint]

end FourManifold

end TauCeti.HomologicalOrientation
