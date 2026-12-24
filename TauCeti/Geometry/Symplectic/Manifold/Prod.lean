/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Manifold.VectorField.Prod
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Geometry.Symplectic.Manifold.Volume
public import TauCeti.Geometry.Symplectic.Prod.Basic
import TauCeti.Geometry.Symplectic.MixedWedge
import TauCeti.Geometry.Symplectic.Volume

/-!
# Products of smooth symplectic forms

The product of two manifolds `(M, σ)` and `(N, τ)` carrying two-forms carries the product form
`pr₁*σ + pr₂*τ` (`TauCeti.SmoothTwoForm.prod σ τ`). On the tangent space at `p = (x, y)`, which
is `T_x M × T_y N`, it pairs `(v, w)` with `(v', w')` to `σ(v, v') + τ(w, w')`, so its value on
each tangent space is the linear direct-sum form `TauCeti.SymplecticForm.prod`. Nondegeneracy and
closedness are inherited from the factors, so the product of two symplectic manifolds is a
symplectic manifold. This is the symplectic structure in which products of isotropic,
coisotropic and Lagrangian submanifolds of the factors are again of the same kind
(`TauCeti.Geometry.Symplectic.Lagrangian.Prod`).

The symplectic volume form of the product is the product of the volume forms of the factors:
`(σ ⊕ τ)^(n + m) / (n + m)!` takes the value `(σⁿ / n!)(u) · (τᵐ / m!)(w)` on the tangent
vectors `(uᵢ, 0)` followed by `(0, wⱼ)` (`TauCeti.SmoothTwoForm.volumeForm_prod_apply_append`).
Neither nondegeneracy nor finite dimensionality is needed.

## Main declarations

* `TauCeti.SmoothTwoForm.prod`: the product form `pr₁*σ + pr₂*τ` on `M × N`.
* `TauCeti.SmoothTwoForm.smul_prod_smul`: scaling both factors scales the product form.
* `TauCeti.SmoothTwoForm.prod_apply`, `TauCeti.SmoothTwoForm.eval₂_prod`,
  `TauCeti.SmoothTwoForm.eval₂_prod_mk`: its evaluation on the components of tangent vectors.
* `TauCeti.SmoothTwoForm.prod_apply_inl_inr`, `TauCeti.SmoothTwoForm.prod_apply_inl_inl`,
  `TauCeti.SmoothTwoForm.prod_apply_inr_inr`: its value on pairs of tangent vectors of the factors.
* `TauCeti.SmoothTwoForm.prod_inj`: on nonempty factors, the product form determines its two
  factors.
* `TauCeti.SmoothTwoForm.prod_toRoughForm_apply`: its value at `p` is the direct sum
  `σ_{p.1} ∘ pr₁ + τ_{p.2} ∘ pr₂` of the values of the factors.
* `TauCeti.SmoothTwoForm.IsNondegenerate.prod`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.symplecticFormAt_prod`: nondegenerate factors give a
  nondegenerate product, whose tangent-space forms are the linear direct sums.
* `TauCeti.SmoothTwoForm.isClosed_prod`, `TauCeti.SmoothTwoForm.IsSymplectic.prod`: closed,
  respectively symplectic, factors give a closed, respectively symplectic, product.
* `TauCeti.SmoothTwoForm.mextDeriv_mpullback_fst_add_mpullback_snd`: primitives `α` of `σ` and `β`
  of `τ` give the primitive `pr₁*α + pr₂*β` of the product form.
* `TauCeti.SmoothTwoForm.interior_prodVectorField_prod`,
  `TauCeti.SmoothTwoForm.interior_prodVectorField_prod_of_interior_eq`: the interior product of the
  product form with a product vector field `(X, Y)` is `pr₁*(ι_X σ) + pr₂*(ι_Y τ)`.
* `TauCeti.SmoothTwoForm.isClosed_prod_of_finrank_le`: on a product of two surfaces every
  product form is closed.
* `TauCeti.SmoothTwoForm.mpullback_prodMap_prod`: the pullback of the product form along a product
  map is the product of the pullbacks.
* `TauCeti.SmoothTwoForm.mpullback_prod`: the pullback of the product form along a map into the
  product is the sum of the pullbacks of the factors along its components.
* `TauCeti.SmoothTwoForm.mpullback_prodComm_prod`: the pullback of the product form along the swap
  of the factors is the product form in the other order.
* `TauCeti.SmoothTwoForm.volumeForm_prod_apply_append`: the volume form of the product form is the
  product of the volume forms of the factors.
* `TauCeti.SmoothTwoForm.wedgePow_two_apply_mpullback_prod_pos`: the pullback of the product form
  of two surfaces along a diffeomorphism fixing it at one point of a connected product has positive
  square on the product orientation.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 3.
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.1.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- The product form `pr₁*σ + pr₂*τ` on `M × N` of two-forms `σ` on `M` and `τ` on `N`. -/
def prod (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) : SmoothTwoForm (I.prod J) (M × N) :=
  SmoothForm.mpullback Prod.fst contMDiff_fst σ + SmoothForm.mpullback Prod.snd contMDiff_snd τ

/-- The product form is the sum of the pullbacks from its factors. -/
theorem prod_def (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) :
    prod σ τ =
      SmoothForm.mpullback Prod.fst contMDiff_fst σ +
        SmoothForm.mpullback Prod.snd contMDiff_snd τ := (rfl)

/-- Scaling both factors of a product form by `c` scales the product form by `c`. -/
theorem smul_prod_smul (c : ℝ) (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) :
    prod (c • σ) (c • τ) = c • prod σ τ := by
  rw [prod_def, prod_def, map_smul, map_smul, smul_add]

/-- Evaluation of the product form on a family of two tangent vectors. -/
@[simp]
theorem prod_apply (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) (p : M × N)
    (v : Fin 2 → TangentSpace (I.prod J) p) :
    (prod σ τ).val p v =
      σ.val p.1 (fun i ↦ (Manifold.tangentSpaceProdEquiv p (v i)).1) +
        τ.val p.2 (fun i ↦ (Manifold.tangentSpaceProdEquiv p (v i)).2) := by
  simp only [Manifold.tangentSpaceProdEquiv_apply, prod_def, SmoothForm.add_toRoughForm,
    Pi.add_apply, _root_.add_apply, SmoothForm.mpullback_apply, mfderiv_fst,
    mfderiv_snd]
  -- The projections act on product tangent vectors through the identity identification.
  rfl

/-- The value of the product form at `p` is the direct sum `σ_{p.1} ∘ pr₁ + τ_{p.2} ∘ pr₂` of the
values of the factors, read through the identification `Manifold.tangentSpaceProdEquiv` of the
tangent space at `p` with the product of the tangent spaces. -/
theorem prod_toRoughForm_apply (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) (p : M × N) :
    (prod σ τ).val p =
      ((σ.val p.1).compContinuousLinearMap (.fst ℝ (TangentSpace I p.1) (TangentSpace J p.2)) +
        (τ.val p.2).compContinuousLinearMap
          (.snd ℝ (TangentSpace I p.1) (TangentSpace J p.2))).compContinuousLinearMap
        (Manifold.tangentSpaceProdEquiv p).toContinuousLinearMap := by
  ext v
  rw [prod_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    _root_.add_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  -- The projections act on product tangent vectors through the identity identification.
  congr 1

/-- The product form evaluates on two tangent vectors of `M × N` as the sum of the factor forms
on their components. -/
theorem eval₂_prod (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) (p : M × N)
    (v w : TangentSpace (I.prod J) p) :
    (prod σ τ).eval₂ p v w =
      σ.eval₂ p.1 (Manifold.tangentSpaceProdEquiv p v).1 (Manifold.tangentSpaceProdEquiv p w).1 +
        τ.eval₂ p.2 (Manifold.tangentSpaceProdEquiv p v).2
          (Manifold.tangentSpaceProdEquiv p w).2 := by
  rw [prod_def, SmoothBundleForm.eval₂_add, SmoothForm.eval₂_mpullback_fst,
    SmoothForm.eval₂_mpullback_snd]

/-- The product form on pairs of tangent vectors: `ω((a, c), (b, d)) = σ(a, b) + τ(c, d)`. -/
theorem eval₂_prod_mk (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) (p : M × N)
    (a b : TangentSpace I p.1) (c d : TangentSpace J p.2) :
    (prod σ τ).eval₂ p (a, c) (b, d) = σ.eval₂ p.1 a b + τ.eval₂ p.2 c d :=
  -- The pairs are elaborated in the model space `E × F`, which is the tangent space only after
  -- unfolding `TangentSpace`, so `rw` cannot match them; `tangentSpaceProdEquiv_apply` is
  -- applied under `congrArg` instead.
  have e := Manifold.tangentSpaceProdEquiv_apply (I := I) (J := J) p
  (eval₂_prod σ τ p (a, c) (b, d)).trans <| congrArg₂ (· + ·)
    (congrArg₂ (σ.eval₂ p.1) (congrArg Prod.fst (e (a, c))) (congrArg Prod.fst (e (b, d))))
    (congrArg₂ (τ.eval₂ p.2) (congrArg Prod.snd (e (a, c))) (congrArg Prod.snd (e (b, d))))

/-- The product form `pr₁*σ + pr₂*τ` evaluated on two tangent vectors of the first factor at
`(x, y)` is `σ` evaluated on them. -/
theorem eval₂_prod_inl (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) (x : M) (y : N)
    (v w : TangentSpace I x) :
    (prod σ τ).eval₂ (x, y) ((Manifold.tangentSpaceProdEquiv (x, y)).symm (v, 0))
        ((Manifold.tangentSpaceProdEquiv (x, y)).symm (w, 0)) =
      σ.eval₂ x v w := by
  rw [eval₂_prod, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    SmoothBundleForm.eval₂_self, add_zero]

/-- The product form `pr₁*σ + pr₂*τ` evaluated on two tangent vectors of the second factor at
`(x, y)` is `τ` evaluated on them. -/
theorem eval₂_prod_inr (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) (x : M) (y : N)
    (v w : TangentSpace J y) :
    (prod σ τ).eval₂ (x, y) ((Manifold.tangentSpaceProdEquiv (x, y)).symm (0, v))
        ((Manifold.tangentSpaceProdEquiv (x, y)).symm (0, w)) =
      τ.eval₂ y v w := by
  rw [eval₂_prod, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    SmoothBundleForm.eval₂_self, zero_add]

/-- The product form pairs a tangent vector `(a, 0)` of the first factor trivially with a tangent
vector `(0, d)` of the second: `ω((a, 0), (0, d)) = 0`. -/
theorem prod_apply_inl_inr (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) (p : M × N)
    (a : TangentSpace I p.1) (d : TangentSpace J p.2) :
    (prod σ τ).val p (![(a, 0), (0, d)] : Fin 2 → TangentSpace (I.prod J) p) = 0 := by
  -- `eval₂ φ p a b = φ_p ![a, b]`, and the product form is evaluated by `eval₂_prod_mk`.
  refine (SmoothBundleForm.eval₂_apply _ p _ _).symm.trans ((eval₂_prod_mk σ τ p a 0 0 d).trans ?_)
  rw [SmoothBundleForm.eval₂_zero_right, SmoothBundleForm.eval₂_zero_left, add_zero]

/-- The product form on two tangent vectors `(a, 0)`, `(b, 0)` of the first factor is `σ(a, b)`. -/
theorem prod_apply_inl_inl (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) (p : M × N)
    (a b : TangentSpace I p.1) :
    (prod σ τ).val p (![(a, 0), (b, 0)] : Fin 2 → TangentSpace (I.prod J) p) =
      σ.eval₂ p.1 a b := by
  refine (SmoothBundleForm.eval₂_apply _ p _ _).symm.trans ((eval₂_prod_mk σ τ p a b 0 0).trans ?_)
  rw [SmoothBundleForm.eval₂_zero_right, add_zero]

/-- The product form on two tangent vectors `(0, c)`, `(0, d)` of the second factor is
`τ(c, d)`. -/
theorem prod_apply_inr_inr (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) (p : M × N)
    (c d : TangentSpace J p.2) :
    (prod σ τ).val p (![(0, c), (0, d)] : Fin 2 → TangentSpace (I.prod J) p) =
      τ.eval₂ p.2 c d := by
  refine (SmoothBundleForm.eval₂_apply _ p _ _).symm.trans ((eval₂_prod_mk σ τ p 0 0 c d).trans ?_)
  rw [SmoothBundleForm.eval₂_zero_left, zero_add]

/-- **The product form determines its factors.** On a product of nonempty manifolds,
`pr₁*σ + pr₂*τ = pr₁*σ' + pr₂*τ'` exactly when `σ = σ'` and `τ = τ'`: restricted to the tangent
vectors of one factor, the product form is the form of that factor. -/
@[simp]
theorem prod_inj [Nonempty M] [Nonempty N] {σ σ' : SmoothTwoForm I M}
    {τ τ' : SmoothTwoForm J N} : prod σ τ = prod σ' τ' ↔ σ = σ' ∧ τ = τ' := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ h.1 ▸ h.2 ▸ rfl⟩
  · obtain ⟨y⟩ := ‹Nonempty N›
    refine SmoothBundleForm.ext fun x v ↦ ?_
    rw [SmoothBundleForm.apply_eq_of_eval₂_eq fun v w ↦ ?_]
    rw [← eval₂_prod_inl σ τ x y, ← eval₂_prod_inl σ' τ' x y, h]
  · obtain ⟨x⟩ := ‹Nonempty M›
    refine SmoothBundleForm.ext fun y v ↦ ?_
    rw [SmoothBundleForm.apply_eq_of_eval₂_eq fun v w ↦ ?_]
    rw [← eval₂_prod_inr σ τ x y, ← eval₂_prod_inr σ' τ' x y, h]

variable {σ : SmoothTwoForm I M} {τ : SmoothTwoForm J N}

/-- Nondegenerate factors give a nondegenerate product form. -/
theorem IsNondegenerate.prod (hσ : σ.IsNondegenerate) (hτ : τ.IsNondegenerate) :
    (prod σ τ).IsNondegenerate := by
  rw [isNondegenerate_iff_separatingLeft]
  intro p v hv
  let e := Manifold.tangentSpaceProdEquiv (I := I) (J := J) p
  -- `e v` pairs to zero with everything under the linear direct sum of the fibre forms.
  have h : e v = 0 :=
    ((hσ.symplecticFormAt p.1).prod (hτ.symplecticFormAt p.2)).separatingLeft (e v) fun w ↦ by
      have hw := hv (e.symm w)
      rw [eval₂_prod, ContinuousLinearEquiv.apply_symm_apply] at hw
      refine (SymplecticForm.prod_apply _ _ (e v) w).trans ?_
      rwa [IsNondegenerate.symplecticFormAt_apply, IsNondegenerate.symplecticFormAt_apply]
  simpa using congrArg e.symm h

/-- The tangent-space form of a product of nondegenerate forms is, under the identification
`T_(x, y) (M × N) = T_x M × T_y N`, the linear direct sum of the tangent-space forms of the
factors. -/
@[simp]
theorem IsNondegenerate.symplecticFormAt_prod (hσ : σ.IsNondegenerate) (hτ : τ.IsNondegenerate)
    (p : M × N) :
    ((hσ.prod hτ).symplecticFormAt p).transport (Manifold.tangentSpaceProdEquiv p).toLinearEquiv =
      (hσ.symplecticFormAt p.1).prod (hτ.symplecticFormAt p.2) := by
  rw [← SymplecticForm.isSymplectomorphism_iff_transport_eq, SymplecticForm.isSymplectomorphism_iff]
  intro v w
  rw [SymplecticForm.prod_apply, IsNondegenerate.symplecticFormAt_apply,
    IsNondegenerate.symplecticFormAt_apply, IsNondegenerate.symplecticFormAt_apply, eval₂_prod]
  simp only [ContinuousLinearEquiv.coe_toLinearEquiv]

/-- Closed factors give a closed product form. -/
theorem isClosed_prod (hσ : σ.IsClosed) (hτ : τ.IsClosed) : (prod σ τ).IsClosed :=
  (hσ.mpullback Prod.fst contMDiff_fst).add (hτ.mpullback Prod.snd contMDiff_snd)

/-- **Primitives of a product form.** If `dα = σ` and `dβ = τ`, then `pr₁*α + pr₂*β` is a primitive
of the product form `pr₁*σ + pr₂*τ`. -/
theorem mextDeriv_mpullback_fst_add_mpullback_snd {α : SmoothForm I M ℝ 1} {β : SmoothForm J N ℝ 1}
    (hα : mextDeriv α.val = σ.val) (hβ : mextDeriv β.val = τ.val) :
    mextDeriv (SmoothForm.mpullback Prod.fst contMDiff_fst α +
      SmoothForm.mpullback Prod.snd contMDiff_snd β).val = (prod σ τ).val := by
  have hα' : mextDerivₗ I 1 α = σ := Subtype.ext (by rw [mextDerivₗ_apply, hα])
  have hβ' : mextDerivₗ J 1 β = τ := Subtype.ext (by rw [mextDerivₗ_apply, hβ])
  rw [← mextDerivₗ_apply, map_add, SmoothForm.mextDerivₗ_mpullback,
    SmoothForm.mextDerivₗ_mpullback, hα', hβ', prod_def]

/-- **The interior product of a product form with a product field** is the sum of the pullbacks of
the interior products of the factors: `ι_(X, Y) (pr₁*σ + pr₂*τ) = pr₁*(ι_X σ) + pr₂*(ι_Y τ)`, for
arbitrary vector fields `X` and `Y`. -/
theorem interior_prodVectorField_prod (X : (x : M) → TangentSpace I x)
    (Y : (y : N) → TangentSpace J y) (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) :
    RoughForm.interior (Manifold.prodVectorField X Y) (prod σ τ).val =
      mpullback (I.prod J) I Prod.fst (RoughForm.interior X σ.val) +
        mpullback (I.prod J) J Prod.snd (RoughForm.interior Y τ.val) := by
  simp only [prod_def, SmoothForm.add_toRoughForm, RoughForm.interior_add, SmoothForm.coe_mpullback]
  rw [mpullback_interior Prod.fst (Manifold.prodVectorField X Y) X σ.val fun p ↦ by
      rw [mfderiv_fst]; exact Manifold.prodVectorField_fst X Y p,
    mpullback_interior Prod.snd (Manifold.prodVectorField X Y) Y τ.val fun p ↦ by
      rw [mfderiv_snd]; exact Manifold.prodVectorField_snd X Y p]

/-- If `ι_X σ = α` and `ι_Y τ = β` for smooth one-forms `α` and `β`, then
`ι_(X, Y) (pr₁*σ + pr₂*τ) = pr₁*α + pr₂*β`. So the Liouville field of `pr₁*α + pr₂*β` is the
product of the Liouville fields of `α` and `β`. -/
theorem interior_prodVectorField_prod_of_interior_eq {X : (x : M) → TangentSpace I x}
    {Y : (y : N) → TangentSpace J y} {α : SmoothForm I M ℝ 1} {β : SmoothForm J N ℝ 1}
    (hX : RoughForm.interior X σ.val = α.val) (hY : RoughForm.interior Y τ.val = β.val) :
    RoughForm.interior (Manifold.prodVectorField X Y) (prod σ τ).val =
      (SmoothForm.mpullback Prod.fst contMDiff_fst α +
        SmoothForm.mpullback Prod.snd contMDiff_snd β).val := by
  rw [interior_prodVectorField_prod, hX, hY, SmoothForm.add_toRoughForm, SmoothForm.coe_mpullback,
    SmoothForm.coe_mpullback]

/-- On a product of two surfaces, every product form `pr₁*σ + pr₂*τ` is closed, since every
two-form on a manifold of dimension at most two is closed, being of top degree. -/
theorem isClosed_prod_of_finrank_le [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hE : Module.finrank ℝ E ≤ 2) (hF : Module.finrank ℝ F ≤ 2) (σ : SmoothTwoForm I M)
    (τ : SmoothTwoForm J N) : (prod σ τ).IsClosed :=
  isClosed_prod (SmoothForm.isClosed_of_finrank_le hE σ) (SmoothForm.isClosed_of_finrank_le hF τ)

/-- **The product of symplectic manifolds is symplectic.** -/
theorem IsSymplectic.prod (hσ : σ.IsSymplectic) (hτ : τ.IsSymplectic) :
    (prod σ τ).IsSymplectic :=
  ⟨isClosed_prod hσ.isClosed hτ.isClosed, hσ.isNondegenerate.prod hτ.isNondegenerate⟩

/-- **Naturality of the product form.** Pulling `pr₁*σ + pr₂*τ` back along a product map
`f × g` gives the product of the pullbacks `f*σ` and `g*τ`. -/
theorem mpullback_prodMap_prod {E₀ H₀ M₀ F₀ H₀' N₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [TopologicalSpace H₀']
    {J₀ : ModelWithCorners ℝ F₀ H₀'} [TopologicalSpace N₀] [ChartedSpace H₀' N₀]
    [IsManifold J₀ ∞ N₀] {f : M₀ → M} {g : N₀ → N} (hf : ContMDiff I₀ I ∞ f)
    (hg : ContMDiff J₀ J ∞ g) (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) :
    SmoothForm.mpullback (Prod.map f g) (hf.prodMap hg) (prod σ τ) =
      prod (SmoothForm.mpullback f hf σ) (SmoothForm.mpullback g hg τ) := by
  rw [prod_def, prod_def, map_add, SmoothForm.mpullback_prodMap_mpullback_fst hf hg,
    SmoothForm.mpullback_prodMap_mpullback_snd hf hg]

/-- **Pulling back a product form along a map into the product.** The pullback of `pr₁*σ + pr₂*τ`
along `f : P → M × N` is `(pr₁ ∘ f)*σ + (pr₂ ∘ f)*τ`. -/
theorem mpullback_prod {E₀ H₀ P : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace P]
    [ChartedSpace H₀ P] [IsManifold I₀ 1 P] {f : P → M × N} (hf : ContMDiff I₀ (I.prod J) ∞ f)
    (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) :
    SmoothForm.mpullback f hf (prod σ τ) =
      SmoothForm.mpullback (Prod.fst ∘ f) (contMDiff_fst.comp hf) σ +
        SmoothForm.mpullback (Prod.snd ∘ f) (contMDiff_snd.comp hf) τ := by
  rw [prod_def, map_add, SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]

/-- **Exchanging the factors of a product form.** The swap `M × N → N × M` pulls the product form
`pr₁*τ + pr₂*σ` on `N × M` back to the product form `pr₁*σ + pr₂*τ` on `M × N`. -/
theorem mpullback_prodComm_prod (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) :
    SmoothForm.mpullback (Diffeomorph.prodComm I J M N ∞)
        (Diffeomorph.prodComm I J M N ∞).contMDiff (prod τ σ) =
      prod σ τ := by
  simp only [prod_def, map_add, ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp,
    Diffeomorph.coe_prodComm, Function.comp_def, Prod.fst_swap, Prod.snd_swap]
  exact add_comm _ _

/-- **The volume form of a product.** For two-forms `σ` on `M` and `τ` on `N`, the volume form
`(σ ⊕ τ)^(n + m) / (n + m)!` of the product form takes the value `(σⁿ / n!)(u) · (τᵐ / m!)(w)` on
the tangent vectors `(u₁, 0), …, (u₂ₙ, 0), (0, w₁), …, (0, w₂ₘ)`. Neither form needs to be
nondegenerate, and the model spaces need not be finite dimensional. -/
theorem volumeForm_prod_apply_append {n m : ℕ} (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N)
    (p : M × N) (u : Fin (2 * n) → TangentSpace I p.1) (w : Fin (2 * m) → TangentSpace J p.2) :
    ((prod σ τ).volumeForm (n + m)).val p (fun r ↦ (Manifold.tangentSpaceProdEquiv p).symm
        (Fin.append (fun i ↦ (u i, 0)) (fun j ↦ (0, w j)) (Fin.cast (Nat.mul_add 2 n m) r))) =
      (σ.volumeForm n).val p.1 u * (τ.volumeForm m).val p.2 w := by
  have hfam : ⇑(Manifold.tangentSpaceProdEquiv (I := I) (J := J) p).toContinuousLinearMap ∘
      (fun r ↦ (Manifold.tangentSpaceProdEquiv p).symm
        (Fin.append (fun i ↦ (u i, 0)) (fun j ↦ (0, w j)) (Fin.cast (Nat.mul_add 2 n m) r))) =
      fun r ↦ Fin.append (fun i ↦ (u i, 0)) (fun j ↦ (0, w j))
        (Fin.cast (Nat.mul_add 2 n m) r) := by
    funext r
    exact (Manifold.tangentSpaceProdEquiv p).apply_symm_apply _
  rw [volumeForm_apply, volumeForm_apply, volumeForm_apply, _root_.smul_apply,
    _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, prod_toRoughForm_apply,
    ← ContinuousAlternatingMap.wedgePow_compContinuousLinearMap,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, hfam]
  exact ContinuousAlternatingMap.wedgePow_fst_add_snd_apply_append (σ.val p.1) (τ.val p.2) u w


/-- **A diffeomorphism fixing the product form at one point pulls back a form of positive square.**
Let `σ` and `τ` be nondegenerate two-forms on connected surfaces `M` and `N`, with product form
`ω = pr₁^*σ + pr₂^*τ`, and let `F'` be a diffeomorphism of `M × N` with `F'^* ω = ω` at one point.
Then `(F'^* ω)²` is positive on the quadruples `((v, 0), (v', 0), (0, w), (0, w'))` of the product
orientation at every point: `F'` preserves the symplectic orientation of `ω` at that point, hence
everywhere, so `(F'^* ω)²` is a positive multiple of `ω²`. -/
theorem wedgePow_two_apply_mpullback_prod_pos [PreconnectedSpace M] [PreconnectedSpace N]
    (hE : Module.finrank ℝ E = 2) (hF : Module.finrank ℝ F = 2) (hσ : σ.IsNondegenerate)
    (hτ : τ.IsNondegenerate) (F' : (M × N) ≃ₘ⟮I.prod J, I.prod J⟯ (M × N)) {p₀ : M × N}
    (hp₀ : (SmoothForm.mpullback F' F'.contMDiff (prod σ τ)).val p₀ = (prod σ τ).val p₀)
    (p : M × N) {v v' : TangentSpace I p.1} {w w' : TangentSpace J p.2}
    (hv : 0 < σ.eval₂ p.1 v v') (hw : 0 < τ.eval₂ p.2 w w') :
    0 < ((SmoothForm.mpullback F' F'.contMDiff (prod σ τ)).val p).wedgePow 2
      (![(v, 0), (v', 0), (0, w), (0, w')] : Fin 4 → TangentSpace (I.prod J) p) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_eq_succ hF
  have h4 : Module.finrank ℝ (E × F) = 2 * 2 :=
    (Module.finrank_prod (R := ℝ) (M := E) (M' := F)).trans (by rw [hE, hF])
  -- `(F'^* ω)²` is a positive multiple of `ω²`.
  obtain ⟨c, hc, hsq⟩ := (hσ.prod hτ).exists_pos_wedgePow_mpullback_eq_smul h4 F' hp₀ p
  -- The square of `ω` is `2 σ(v, v') τ(w, w')` on the quadruple.
  rw [hsq, _root_.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.wedgePow_two_apply_of_cross_eq_zero (prod_apply_inl_inr σ τ p v w)
      (prod_apply_inl_inr σ τ p v w') (prod_apply_inl_inr σ τ p v' w)
      (prod_apply_inl_inr σ τ p v' w'), prod_apply_inl_inl, prod_apply_inr_inr]
  positivity

end TauCeti.SmoothTwoForm
