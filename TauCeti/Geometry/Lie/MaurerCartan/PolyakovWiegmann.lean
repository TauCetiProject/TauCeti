/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Cohomology.CartanThreeForm
public import TauCeti.Algebra.Lie.InvariantForm.Basic
public import TauCeti.Geometry.Lie.LeftInvariantForm
public import TauCeti.Geometry.Lie.MaurerCartan.CartanForm
public import TauCeti.Geometry.Lie.MaurerCartan.Equation
public import TauCeti.Geometry.Lie.Adjoint.InvariantForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.TwoForm
public import TauCeti.Geometry.Lie.Tangent.Bracket

/-!
# The Cartan three-form of a Lie group and the Polyakov–Wiegmann formula

Let `G` be a Lie group with Lie algebra `𝔤`, and let `B` be an `Ad`-invariant bilinear form on `𝔤`.
The **Cartan three-form** `χ` of `B` (`TauCeti.Lie.cartanThreeForm`) is the left-invariant
three-form on `G` with the value `B(ξ, [η, ζ])` at the identity. In terms of the left and right
Maurer–Cartan forms `θ` and `θ_R`,

`χ(v₀, v₁, v₂) = B(θ v₀, [θ v₁, θ v₂]) = B(θ_R v₀, [θ_R v₁, θ_R v₂])`,

and `χ` is closed. For symmetric `B` it is the Cartan form `TauCeti.Lie.cartanForm` of the invariant
polynomial `B` (`TauCeti.Lie.cartanForm_eq_cartanThreeForm`).

The form `χ` is not primitive for the multiplication of `G`, but for symmetric `B` its failure to be
so is exact. For smooth maps `u`, `h` from a manifold `M` to `G` let

`P(u, h) = B(u^* θ ∧ h^* θ_R)`

(`TauCeti.Lie.polyakovWiegmannForm`), a smooth two-form on `M`. Then

`d P(u, h) = u^* χ + h^* χ - (u h)^* χ`

(`TauCeti.Lie.mextDerivₗ_polyakovWiegmannForm`), where `u h` is the pointwise product. On
`M = G × G`, with the two projections, this is the formula for `m^* χ` along the multiplication `m`.
The proof evaluates both sides with the Maurer–Cartan equations `dθ = -[θ, θ]` and
`dθ_R = [θ_R, θ_R]`, and the rule `θ(d(u h)) = Ad(h⁻¹) (θ(du) + θ_R(dh))`.

The form `P(u, h)` is unchanged when `u` and `h` are conjugated by one element of `G`
(`TauCeti.Lie.polyakovWiegmannForm_conj`).

## Main definitions

* `TauCeti.Lie.cartanThreeForm B hB`: the Cartan three-form of an `Ad`-invariant form.
* `TauCeti.Lie.polyakovWiegmannForm B hu hh`: the two-form `B(u^* θ ∧ h^* θ_R)`.

## Main results

* `TauCeti.Lie.isClosed_cartanThreeForm`: the Cartan three-form is closed.
* `TauCeti.Lie.cartanForm_eq_cartanThreeForm`: it is the Cartan form of an invariant polynomial of
  degree two.
* `TauCeti.Lie.mextDerivₗ_polyakovWiegmannForm`: the Polyakov–Wiegmann formula.
* `TauCeti.Lie.polyakovWiegmannForm_apply_eq_mulRightInvariantVectorFieldEquiv_symm`: the value of
  `P(u, h)` in terms of the derivatives of `u` and `h` translated to the identity from the right.
* `TauCeti.Lie.mpullback_polyakovWiegmannForm`: naturality in the manifold `M`.

## References

* A. M. Polyakov and P. B. Wiegmann, *Theory of nonabelian Goldstone bosons in two dimensions*,
  Physics Letters B 131 (1983), 121–126.
* A. Alekseev, A. Malkin, E. Meinrenken, *Lie group valued moment maps*, J. Differential Geom. 48
  (1998), 445–495 (the Cartan three-form and its pullback along the multiplication).
-/

public section

noncomputable section

open GroupLieAlgebra (bracketCLM bracketCLM_apply)
open scoped ContDiff Manifold

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [FiniteDimensional ℝ E] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}

/-! ### The Cartan three-form -/

/-- The **Cartan three-form** of an `Ad`-invariant bilinear form `B` on the Lie algebra of `G`: the
left-invariant three-form with the value `B(ξ, [η, ζ])` at the identity
(`LinearMap.BilinMap.cartanThreeForm`). It is bi-invariant, see
`TauCeti.Lie.cartanThreeForm_apply` and `TauCeti.Lie.cartanThreeForm_apply_right`. -/
def cartanThreeForm (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B) :
    SmoothForm I G ℝ 3 :=
  leftInvariantSmoothForm I G ℝ 3 (AlternatingMap.toContinuousAlternatingMap
    (B.cartanThreeForm (lieInvariant_of_isInvariantForm_adjointRepresentation hB)))

variable (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)

/-- The Cartan three-form in terms of the left Maurer–Cartan form `θ`:
`χ(v₀, v₁, v₂) = B(θ v₀, [θ v₁, θ v₂])`. -/
theorem cartanThreeForm_apply (g : G) (v : Fin 3 → TangentSpace I g) :
    (cartanThreeForm B hB).val g v =
      B ((leftMaurerCartanForm I G).val g ![v 0])
        (bracketCLM I G ((leftMaurerCartanForm I G).val g ![v 1])
          ((leftMaurerCartanForm I G).val g ![v 2])) := by
  rw [cartanThreeForm, leftInvariantSmoothForm_val, leftInvariantForm_apply,
    leftMaurerCartanForm_apply, leftMaurerCartanForm_apply, leftMaurerCartanForm_apply,
    AlternatingMap.coe_toContinuousAlternatingMap]
  -- The translates of the vectors lie in the tangent space at `g⁻¹ * g`, which is the Lie algebra
  -- only by definition, so the steps are composed as terms.
  exact (LinearMap.BilinMap.cartanThreeForm_apply (B := B)
    (hB := lieInvariant_of_isInvariantForm_adjointRepresentation hB)
      fun i ↦ mfderiv I I (g⁻¹ * ·) g (v i)).trans
      (congrArg (B (mfderiv I I (g⁻¹ * ·) g (v 0))) (bracketCLM_apply I G
        (mfderiv I I (g⁻¹ * ·) g (v 1)) (mfderiv I I (g⁻¹ * ·) g (v 2))).symm)

/-- **The Cartan three-form is closed.** -/
theorem isClosed_cartanThreeForm : (cartanThreeForm B hB).IsClosed := by
  rw [cartanThreeForm, isClosed_leftInvariantSmoothForm_iff]
  exact LinearMap.BilinMap.trivialD_cartanThreeForm

/-- The Cartan three-form in terms of the right Maurer–Cartan form `θ_R`:
`χ(v₀, v₁, v₂) = B(θ_R v₀, [θ_R v₁, θ_R v₂])`. -/
theorem cartanThreeForm_apply_right (g : G) (v : Fin 3 → TangentSpace I g) :
    (cartanThreeForm B hB).val g v =
      B ((rightMaurerCartanForm I G).val g ![v 0])
        (bracketCLM I G ((rightMaurerCartanForm I G).val g ![v 1])
          ((rightMaurerCartanForm I G).val g ![v 2])) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  simp only [rightMaurerCartanForm_apply_eq_adjointContinuousLinearMap]
  rw [cartanThreeForm_apply, ← adjointContinuousLinearMap_apply_of_eq_lie
    (bracketCLM_apply I G)]
  simpa only [adjointRepresentation_apply] using (hB.apply g _ _).symm

/-- **The Cartan three-form of a symmetric form `B` is the Cartan form of the invariant polynomial
`B`** of degree two: the transgression form `TauCeti.Lie.cartanForm`, for the Lie bracket `β`. -/
theorem cartanForm_eq_cartanThreeForm {β : E →L[ℝ] E →L[ℝ] E}
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    (f : invariantPolynomials I G ℝ 2) (hf : ∀ v, f.val v = B (v 0) (v 1)) :
    cartanForm (k := 1) β f = cartanThreeForm B hB := by
  let μ : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousBilinearMap B
  have hμ (a b : GroupLieAlgebra I G) : μ a b = B a b := LinearMap.toContinuousBilinearMap_apply ..
  rw [cartanForm_eq_of_bilinear hβ f (B := μ) fun v ↦ (hf v).trans (hμ _ _).symm]
  refine Subtype.ext (funext fun g ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  let r (i : Fin 3) : GroupLieAlgebra I G := (rightMaurerCartanForm I G).val g ![v i]
  let A := -rightMaurerCartanForm I G
  have hA (i : Fin 3) : A.val g ![v i] = -r i := rfl
  have hAA (i j : Fin 3) : (SmoothForm.wedgeWith β A A).val g ![v i, v j] =
      ((2 : ℝ) • ⁅r i, r j⁆ :) := by
    rw [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply_one_one, hA, hA]
    refine (congrArg₂ (fun a b : GroupLieAlgebra I G ↦ a - b) (hβ (-r i) (-r j))
      (hβ (-r j) (-r i))).trans ?_
    rw [neg_lie, lie_neg, neg_neg, neg_lie, lie_neg, neg_neg, ← lie_skew (r j) (r i),
      sub_neg_eq_add, two_smul]
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  have e₁ := SmoothForm.wedgeWith_apply_two_one μ (SmoothForm.wedgeWith β A A) A g (v 0) (v 1) (v 2)
  rw [← hv, hAA, hAA, hAA, hA, hA, hA, hμ, hμ, hμ] at e₁
  have hχ : (cartanThreeForm B hB).val g v = B (r 0) ⁅r 1, r 2⁆ :=
    (cartanThreeForm_apply_right hB g v).trans
      (congrArg (B (r 0)) (bracketCLM_apply I G (r 1) (r 2)))
  have hinv := lieInvariant_of_isInvariantForm_adjointRepresentation hB
  rw [hχ]
  refine (congrArg (-(6 : ℝ)⁻¹ • ·) e₁).trans ?_
  -- The polarization of an invariant polynomial is symmetric.
  have hs (x y : GroupLieAlgebra I G) : B x y = B y x := by
    have h := ContinuousMultilinearMap.mem_symmetric.1 (mem_invariantPolynomials_iff.1 f.property).1
      ![y, x] (Equiv.swap 0 1)
    exact (hf _).symm.trans (h.trans (hf _))
  simp only [map_smul, map_neg, LinearMap.smul_apply, smul_eq_mul]
  rw [hinv.apply_lie_assoc, hinv.apply_lie_assoc, hs ⁅r 1, r 2⁆,
    ← lie_skew (r 2) (r 1), map_neg]
  ring

/-! ### The two-form of a pair of maps -/

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM 1 M]

/-- **The Polyakov–Wiegmann two-form** `P(u, h) = B(u^* θ ∧ h^* θ_R)` of two smooth maps `u`, `h`
from a manifold `M` to `G`, for the left and right Maurer–Cartan forms `θ` and `θ_R` of `G`. -/
def polyakovWiegmannForm (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) {u h : M → G}
    (hu : ContMDiff IM I ∞ u) (hh : ContMDiff IM I ∞ h) : SmoothForm IM M ℝ 2 :=
  SmoothForm.wedgeWith (F₁ := E) (F₂ := E) (LinearMap.toContinuousBilinearMap B)
    (SmoothForm.mpullback u hu (leftMaurerCartanForm I G))
    (SmoothForm.mpullback h hh (rightMaurerCartanForm I G))

/-- The value of the Polyakov–Wiegmann two-form:
`P(u, h)(v, w) = B(θ(du v), θ_R(dh w)) - B(θ(du w), θ_R(dh v))`. -/
theorem polyakovWiegmannForm_apply {u h : M → G}
    (hu : ContMDiff IM I ∞ u) (hh : ContMDiff IM I ∞ h) (x : M) (v w : TangentSpace IM x) :
    (polyakovWiegmannForm B hu hh).val x ![v, w] =
      B ((leftMaurerCartanForm I G).val (u x) ![mfderiv IM I u x v])
          ((rightMaurerCartanForm I G).val (h x) ![mfderiv IM I h x w]) -
        B ((leftMaurerCartanForm I G).val (u x) ![mfderiv IM I u x w])
          ((rightMaurerCartanForm I G).val (h x) ![mfderiv IM I h x v]) := by
  rw [polyakovWiegmannForm, SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply_one_one]
  simp only [SmoothForm.mpullback_apply_one]
  exact congrArg₂ (· - ·) (LinearMap.toContinuousBilinearMap_apply B _ _)
    (LinearMap.toContinuousBilinearMap_apply B _ _)

include hB in
/-- The value of the Polyakov–Wiegmann two-form in terms of the derivatives `δu = du · u⁻¹` and
`δh = dh · h⁻¹` translated to the identity from the right:
`P(u, h)(v, w) = B(δu(v), Ad(u) δh(w)) - B(δu(w), Ad(u) δh(v))`. -/
theorem polyakovWiegmannForm_apply_eq_mulRightInvariantVectorFieldEquiv_symm {u h : M → G}
    (hu : ContMDiff IM I ∞ u) (hh : ContMDiff IM I ∞ h) (x : M) (v w : TangentSpace IM x) :
    (polyakovWiegmannForm B hu hh).val x ![v, w] =
      B ((mulRightInvariantVectorFieldEquiv I (u x)).symm (mfderiv IM I u x v))
          (adjointContinuousLinearMap (I := I) (u x)
            ((mulRightInvariantVectorFieldEquiv I (h x)).symm (mfderiv IM I h x w))) -
        B ((mulRightInvariantVectorFieldEquiv I (u x)).symm (mfderiv IM I u x w))
          (adjointContinuousLinearMap (I := I) (u x)
            ((mulRightInvariantVectorFieldEquiv I (h x)).symm (mfderiv IM I h x v))) := by
  have key (v w : TangentSpace IM x) :
      B ((leftMaurerCartanForm I G).val (u x) ![mfderiv IM I u x v])
          ((rightMaurerCartanForm I G).val (h x) ![mfderiv IM I h x w]) =
        B ((mulRightInvariantVectorFieldEquiv I (u x)).symm (mfderiv IM I u x v))
          (adjointContinuousLinearMap (I := I) (u x)
            ((mulRightInvariantVectorFieldEquiv I (h x)).symm (mfderiv IM I h x w))) := by
    rw [← rightMaurerCartanForm_apply_eq_mulRightInvariantVectorFieldEquiv_symm,
      ← rightMaurerCartanForm_apply_eq_mulRightInvariantVectorFieldEquiv_symm,
      rightMaurerCartanForm_apply_eq_adjointContinuousLinearMap (u x)]
    simpa only [adjointRepresentation_apply] using (hB.apply (u x) _ _).symm
  rw [polyakovWiegmannForm_apply, key, key]

/-- **Naturality of the Polyakov–Wiegmann two-form**: `f^* P(u, h) = P(u ∘ f, h ∘ f)`. -/
theorem mpullback_polyakovWiegmannForm {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N] {u h : M → G}
    (hu : ContMDiff IM I ∞ u) (hh : ContMDiff IM I ∞ h) {f : N → M} (hf : ContMDiff IN IM ∞ f) :
    SmoothForm.mpullback f hf (polyakovWiegmannForm B hu hh) =
      polyakovWiegmannForm B (hu.comp hf) (hh.comp hf) := by
  refine (SmoothForm.mpullback_wedgeWith (k := 1) (l := 1) _ f hf _ _).trans ?_
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback, polyakovWiegmannForm]

include hB in
/-- **The Polyakov–Wiegmann two-form is conjugation invariant**: it is the same for `u`, `h` and for
`k u k⁻¹`, `k h k⁻¹`. -/
theorem polyakovWiegmannForm_conj {u h : M → G} (hu : ContMDiff IM I ∞ u)
    (hh : ContMDiff IM I ∞ h) (k : G) (hu' : ContMDiff IM I ∞ fun x ↦ k * u x * k⁻¹)
    (hh' : ContMDiff IM I ∞ fun x ↦ k * h x * k⁻¹) :
    polyakovWiegmannForm B hu' hh' = polyakovWiegmannForm B hu hh := by
  have hc (y : G) : MDifferentiableAt I I (fun x ↦ k * x * k⁻¹) y :=
    ((contMDiff_const.mul contMDiff_id).mul contMDiff_const : ContMDiff I I ∞ _).mdifferentiableAt
      (by simp)
  have hcomp {f : M → G} (hf : ContMDiff IM I ∞ f) (x : M) (v : TangentSpace IM x) :
      mfderiv IM I (fun x ↦ k * f x * k⁻¹) x v =
        mfderiv I I (fun x ↦ k * x * k⁻¹) (f x) (mfderiv IM I f x v) :=
    mfderiv_comp_apply x (g := fun x : G ↦ k * x * k⁻¹) (hc _) (hf.mdifferentiableAt (by simp)) v
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  simp only [SmoothBundleForm.eval₂_apply, polyakovWiegmannForm_apply, hcomp hu, hcomp hh,
    leftMaurerCartanForm_apply_mfderiv_conj, rightMaurerCartanForm_apply_mfderiv_conj]
  simpa only [adjointRepresentation_apply] using
    congrArg₂ (· - ·) (hB.apply k _ _) (hB.apply k _ _)

/-! ### The Polyakov–Wiegmann formula -/

/-- The algebraic identity behind the Polyakov–Wiegmann formula, for the values `l i` of `u^* θ` and
`r i` of `h^* θ_R` on three vectors. -/
private theorem polyakovWiegmann_algebra {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {B : LinearMap.BilinForm ℝ L} (hB : B.lieInvariant L) (hBs : B.IsSymm) (l r : Fin 3 → L) :
    (-B ⁅l 0, l 1⁆ (r 2) + B ⁅l 0, l 2⁆ (r 1) - B ⁅l 1, l 2⁆ (r 0)) -
        (B (l 0) ⁅r 1, r 2⁆ - B (l 1) ⁅r 0, r 2⁆ + B (l 2) ⁅r 0, r 1⁆) =
      B (l 0) ⁅l 1, l 2⁆ + B (r 0) ⁅r 1, r 2⁆ - B (l 0 + r 0) ⁅l 1 + r 1, l 2 + r 2⁆ := by
  have hs (x y : L) : B x y = B y x := hBs.eq x y
  rw [hB.apply_lie_assoc, hB.apply_lie_assoc, hs ⁅l 1, l 2⁆, hs (l 1), hs (l 2),
    hB.apply_lie_assoc, hB.apply_lie_assoc, ← lie_skew (l 2) (r 1), ← lie_skew (r 2) (l 1)]
  simp only [lie_add, add_lie, map_add, map_neg, LinearMap.add_apply]
  ring

/-- The pullback of the Cartan three-form along a pointwise product, in terms of the values `l i` of
`u^* θ` and `r i` of `h^* θ_R`. -/
private theorem mpullback_mul_cartanThreeForm_apply {u h : M → G} (hu : ContMDiff IM I ∞ u)
    (hh : ContMDiff IM I ∞ h) (x : M) (v : Fin 3 → TangentSpace IM x)
    (l r : Fin 3 → GroupLieAlgebra I G)
    (hl : ∀ i, l i = (leftMaurerCartanForm I G).val (u x) ![mfderiv IM I u x (v i)])
    (hr : ∀ i, r i = (rightMaurerCartanForm I G).val (h x) ![mfderiv IM I h x (v i)]) :
    (SmoothForm.mpullback (fun x ↦ u x * h x) (hu.mul hh) (cartanThreeForm B hB)).val x v =
      B (l 0 + r 0) ⁅l 1 + r 1, l 2 + r 2⁆ := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hv (i : Fin 3) := leftMaurerCartanForm_apply_mfderiv_fun_mul
    ((hu.mdifferentiable (by simp)) x) ((hh.mdifferentiable (by simp)) x) (v i)
  rw [SmoothForm.mpullback_apply, cartanThreeForm_apply, hv, hv, hv, ← hl, ← hl, ← hl, ← hr,
    ← hr, ← hr, ← adjointContinuousLinearMap_apply_of_eq_lie (bracketCLM_apply I G)]
  refine Eq.trans ?_ ((hB.apply (h x)⁻¹ (l 0 + r 0) ⁅l 1 + r 1, l 2 + r 2⁆))
  rw [adjointRepresentation_apply, adjointRepresentation_apply]
  exact congrArg (fun y ↦ B (adjointContinuousLinearMap (I := I) (h x)⁻¹ (l 0 + r 0))
    (adjointContinuousLinearMap (I := I) (h x)⁻¹ y)) (bracketCLM_apply I G _ _)

/-- The exterior derivative of `P(u, h)`, in terms of the values `l i` of `u^* θ` and `r i` of
`h^* θ_R`: the Leibniz rule and the Maurer–Cartan equations. -/
private theorem mextDerivₗ_polyakovWiegmannForm_apply [IsManifold IM 2 M] {u h : M → G}
    (hu : ContMDiff IM I ∞ u) (hh : ContMDiff IM I ∞ h) (x : M) (v : Fin 3 → TangentSpace IM x)
    (l r : Fin 3 → GroupLieAlgebra I G)
    (hl : ∀ i, l i = (leftMaurerCartanForm I G).val (u x) ![mfderiv IM I u x (v i)])
    (hr : ∀ i, r i = (rightMaurerCartanForm I G).val (h x) ![mfderiv IM I h x (v i)]) :
    (mextDerivₗ IM 2 (polyakovWiegmannForm B hu hh)).val x v =
      (-B ⁅l 0, l 1⁆ (r 2) + B ⁅l 0, l 2⁆ (r 1) - B ⁅l 1, l 2⁆ (r 0)) -
        (B (l 0) ⁅r 1, r 2⁆ - B (l 1) ⁅r 0, r 2⁆ + B (l 2) ⁅r 0, r 1⁆) := by
  let μ : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousBilinearMap B
  have hμ (a b : GroupLieAlgebra I G) : μ a b = B a b := LinearMap.toContinuousBilinearMap_apply ..
  let L := SmoothForm.mpullback u hu (leftMaurerCartanForm I G)
  let R := SmoothForm.mpullback h hh (rightMaurerCartanForm I G)
  have hL (i : Fin 3) : L.val x ![v i] = l i :=
    (SmoothForm.mpullback_apply_one ..).trans (hl i).symm
  have hR (i : Fin 3) : R.val x ![v i] = r i :=
    (SmoothForm.mpullback_apply_one ..).trans (hr i).symm
  have hdL (i j : Fin 3) : (mextDerivₗ IM 1 L).val x ![v i, v j] = (-⁅l i, l j⁆ :) := by
    rw [SmoothForm.mextDerivₗ_mpullback, SmoothForm.coe_mpullback, mpullback_apply_pair,
      mextDerivₗ_apply, mextDeriv_leftMaurerCartanForm_apply (bracketCLM_apply I G), ← hl, ← hl]
    exact congrArg (Neg.neg (α := E)) (bracketCLM_apply I G _ _)
  have hdR (i j : Fin 3) : (mextDerivₗ IM 1 R).val x ![v i, v j] = ⁅r i, r j⁆ := by
    rw [SmoothForm.mextDerivₗ_mpullback, SmoothForm.coe_mpullback, mpullback_apply_pair,
      mextDerivₗ_apply, mextDeriv_rightMaurerCartanForm_apply (bracketCLM_apply I G), ← hr, ← hr]
    exact bracketCLM_apply I G _ _
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  have e₁ := SmoothForm.wedgeWith_apply_two_one μ (mextDerivₗ IM 1 L) R x (v 0) (v 1) (v 2)
  have e₂ := SmoothForm.wedgeWith_apply_one_two μ L (mextDerivₗ IM 1 R) x (v 0) (v 1) (v 2)
  rw [← hv, hdL, hdL, hdL, hR, hR, hR, hμ, hμ, hμ] at e₁
  rw [← hv, hdR, hdR, hdR, hL, hL, hL, hμ, hμ, hμ] at e₂
  have hd := congrArg (fun φ : SmoothForm IM M ℝ 3 ↦ φ.val x v)
    (SmoothForm.mextDerivₗ_wedgeWith μ L R)
  simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, _root_.add_apply,
    _root_.smul_apply, SmoothForm.cast_apply] at hd
  refine hd.trans ((congrArg₂ (fun a b : ℝ ↦ a + (-1) ^ 1 • b) e₁ e₂).trans ?_)
  simp only [map_neg, LinearMap.neg_apply, smul_eq_mul]
  ring

/-- **The Polyakov–Wiegmann formula.** For the Cartan three-form `χ` of a symmetric `Ad`-invariant
form `B` and smooth maps `u`, `h` from a manifold to `G`,
`d B(u^* θ ∧ h^* θ_R) = u^* χ + h^* χ - (u h)^* χ`. -/
theorem mextDerivₗ_polyakovWiegmannForm [IsManifold IM 2 M] (hBs : B.IsSymm) {u h : M → G}
    (hu : ContMDiff IM I ∞ u) (hh : ContMDiff IM I ∞ h) :
    mextDerivₗ IM 2 (polyakovWiegmannForm B hu hh) =
      SmoothForm.mpullback u hu (cartanThreeForm B hB) +
        SmoothForm.mpullback h hh (cartanThreeForm B hB) -
          SmoothForm.mpullback (fun x ↦ u x * h x) (hu.mul hh) (cartanThreeForm B hB) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  let l (i : Fin 3) : GroupLieAlgebra I G :=
    (leftMaurerCartanForm I G).val (u x) ![mfderiv IM I u x (v i)]
  let r (i : Fin 3) : GroupLieAlgebra I G :=
    (rightMaurerCartanForm I G).val (h x) ![mfderiv IM I h x (v i)]
  have h₁ : (SmoothForm.mpullback u hu (cartanThreeForm B hB)).val x v =
      B (l 0) ⁅l 1, l 2⁆ := by
    rw [SmoothForm.mpullback_apply, cartanThreeForm_apply]
    exact congrArg (B (l 0)) (bracketCLM_apply I G (l 1) (l 2))
  have h₂ : (SmoothForm.mpullback h hh (cartanThreeForm B hB)).val x v =
      B (r 0) ⁅r 1, r 2⁆ := by
    rw [SmoothForm.mpullback_apply, cartanThreeForm_apply_right]
    exact congrArg (B (r 0)) (bracketCLM_apply I G (r 1) (r 2))
  simp only [Submodule.coe_add, Submodule.coe_sub, Pi.add_apply, Pi.sub_apply, _root_.add_apply,
    _root_.sub_apply]
  rw [mextDerivₗ_polyakovWiegmannForm_apply hu hh x v l r (fun _ ↦ rfl) fun _ ↦ rfl, h₁, h₂,
    mpullback_mul_cartanThreeForm_apply hB hu hh x v l r (fun _ ↦ rfl) fun _ ↦ rfl]
  exact polyakovWiegmann_algebra
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hBs l r

end TauCeti.Lie
