/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import TauCeti.Geometry.Convex.FullSimplex
import Mathlib.Data.Fin.Parity
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.Algebra.Module.Injective.Hom
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
public import TauCeti.Analysis.Calculus.DifferentialForm.Simplex
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Data.Fin.FaceSwap
import TauCeti.MeasureTheory.Integral.FullSimplex

/-!
# Integrals of wedge products over the standard simplex

Let `a` be a closed `p`-form and `b` a closed `q`-form on the standard simplex `Δᵖ⁺𐞥 ⊆ ℝᵖ⁺𐞥`, both
smooth up to the boundary. The integral of `a ∧ b` over `Δᵖ⁺𐞥` is in general not the product of the
integral of `a` over the front face `[0, …, p]` and the integral of `b` over the back face
`[p, …, p + q]`. This file shows that the difference is a coboundary: there is a functional `R` on
pairs of forms on `Δᵖ⁺𐞥⁻¹`, depending only on `p` and `q`, with

`∫ a ∧ b - (∫_{[0, …, p]} a) (∫_{[p, …, p + q]} b) = ∑ᵢ (-1)ⁱ R (δᵢ^* a, δᵢ^* b)`,

the sum being over the codimension-one faces `δᵢ` of `Δᵖ⁺𐞥`. The product of integrals is the
Alexander–Whitney cup product of the integration cochains of `a` and `b`. As `R` is the same for all
forms, the formula applies to the pullbacks of two closed forms on a manifold along its smooth
singular simplices, and shows there that integration carries the wedge product to the cup product
on cohomology.

## The proof

Write `D(a, b)` for the left-hand side. Stokes' theorem and the Leibniz rule give, for `a` closed
and `c` any `(q - 1)`-form,

`D(a, dc) = (-1)ᵖ ∑ᵢ (-1)ⁱ D(δᵢ^* a, δᵢ^* c)`,

where the terms with `i ≤ p` contribute the boundary of the front `(p + 1)`-face to the product
of integrals, and the others the boundary of the back face. The functionals `R` are now constructed
by induction on `q`. If a functional of `c` vanishes on closed forms then it factors through `dc`,
so the vanishing of `D(a, c)` for closed functions `c` gives `R` for `q = 1`, and for larger `q` the
induction hypothesis says that `D(a, c) - ∑ᵢ (-1)ⁱ R (δᵢ^* a, δᵢ^* c)` vanishes on closed forms `c`,
which gives the next `R`: the double sum over faces of faces cancels. By the Poincaré lemma on the
convex set `Δᵖ⁺𐞥` every closed `b` of positive degree is of the form `dc`. This is the method of
acyclic models, carried out by hand in the one case needed.

## Main results

* `TauCeti.setIntegral_wedge_eq_mul_of_degree_zero`: for `q = 0` the difference vanishes.
* `TauCeti.exists_setIntegral_wedge_sub_mul_eq_sum`: the formula above, for `q = k + 1`.

## References

* S. Eilenberg and S. MacLane, *Acyclic models*, Amer. J. Math. 75 (1953).
* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 18 (integration over smooth simplices).
-/

public section

noncomputable section

open MeasureTheory Set
open ContinuousAlternatingMap (compContinuousLinearMapCLM wedge_def wedge_add_right
  wedge_smul_right wedge_zero_left wedge_compContinuousLinearMap)
open scoped ContDiff

namespace TauCeti

variable {n m l p k : ℕ}

/-! ### Closed functions -/

/-- A closed `0`-form on `Δⁿ` is constant. -/
private theorem eq_of_extDerivWithin_eq_zero
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ}
    (hb : DifferentiableOn ℝ b (fullSimplex n))
    (hdb : ∀ x ∈ fullSimplex n, extDerivWithin b (fullSimplex n) x = 0)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ fullSimplex n) (hy : y ∈ fullSimplex n) :
    b x = b y := by
  -- The function `f` underlying the `0`-form `b`.
  let f (z : EuclideanSpace ℝ (Fin n)) : ℝ := b z 0
  have hf : DifferentiableOn ℝ f (fullSimplex n) := fun z hz ↦
    (ContinuousAlternatingMap.apply ℝ _ ℝ 0).differentiableAt.comp_differentiableWithinAt z
      (hb z hz)
  have hbf : b = fun z ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (f z) := by
    funext z
    ext v
    rw [Subsingleton.elim v 0]
    rfl
  have h (z) (hz : z ∈ fullSimplex n) : fderivWithin ℝ f (fullSimplex n) z = 0 := by
    have h := hdb z hz
    rw [hbf, extDerivWithin_constOfIsEmpty f (uniqueDiffOn_fullSimplex n z hz)] at h
    ext v
    exact congr($h fun _ ↦ v)
  simp only [hbf, (convex_fullSimplex n).is_const_of_fderivWithin_eq_zero hf h hx hy]

/-- **Integration over `Δᵖ` is multiplicative against closed functions.** For a `p`-form `a` and a
differentiable closed `0`-form `b` on `Δᵖ`, the integral of `a ∧ b` is the product of the integral
of `a` over the front `p`-face, which is `Δᵖ` itself, and the value of `b` at the last vertex,
written as the integral of `b` over the back `0`-face. -/
theorem setIntegral_wedge_eq_mul_of_degree_zero (p : ℕ)
    (a : EuclideanSpace ℝ (Fin (p + 0)) → EuclideanSpace ℝ (Fin (p + 0)) [⋀^Fin p]→L[ℝ] ℝ)
    {b : EuclideanSpace ℝ (Fin (p + 0)) → EuclideanSpace ℝ (Fin (p + 0)) [⋀^Fin 0]→L[ℝ] ℝ}
    (hb : DifferentiableOn ℝ b (fullSimplex (p + 0)))
    (hdb : ∀ x ∈ fullSimplex (p + 0), extDerivWithin b (fullSimplex (p + 0)) x = 0) :
    ∫ x in fullSimplex (p + 0), (a x).wedge (b x) (fun i ↦ EuclideanSpace.single i 1) =
      (∫ x in fullSimplex p,
        a (simplexMapAmbient (Fin.castLE (by omega) : Fin (p + 1) → Fin (p + 0 + 1)) x)
          fun i ↦ (simplexMapAmbient (Fin.castLE (by omega))).contLinear
            (EuclideanSpace.single i 1)) *
      ∫ x in fullSimplex 0, b (simplexMapAmbient (Fin.natAdd p : Fin (0 + 1) → Fin (p + 0 + 1)) x)
        fun i ↦ (simplexMapAmbient (Fin.natAdd p)).contLinear (EuclideanSpace.single i 1) := by
  have h₀ := zero_mem_fullSimplex (p + 0)
  have hb₀ : ∫ x in fullSimplex 0,
      b (simplexMapAmbient (Fin.natAdd p : Fin (0 + 1) → Fin (p + 0 + 1)) x)
        (fun i ↦ (simplexMapAmbient (Fin.natAdd p)).contLinear (EuclideanSpace.single i 1)) =
      b 0 0 := by
    refine (setIntegral_congr_fun (isClosed_fullSimplex _).measurableSet
      (g := fun _ ↦ b 0 0) fun x hx ↦ ?_).trans
        (by rw [setIntegral_const, volume_real_fullSimplex_zero, one_smul])
    simp only [eq_of_extDerivWithin_eq_zero hb hdb (mapsTo_simplexMapAmbient _ hx) h₀]
    exact congrArg (b 0) (Subsingleton.elim _ _)
  have hid : simplexMapAmbient (Fin.castLE (by omega) : Fin (p + 1) → Fin (p + 0 + 1)) =
      ContinuousAffineMap.id ℝ _ := simplexMapAmbient_id p
  rw [hb₀, hid, ← integral_mul_const]
  refine setIntegral_congr_fun (isClosed_fullSimplex _).measurableSet fun x hx ↦ ?_
  simp only [eq_of_extDerivWithin_eq_zero hb hdb hx h₀, wedge_def]
  exact ContinuousAlternatingMap.pairedWedge_apply_zero_right _ _ _ _ _

/-! ### Smooth forms on the standard simplex -/

/-- The space of smooth `m`-forms on the standard simplex `Δⁿ`, each extended by zero to `ℝⁿ`, so
that two of them are equal as soon as they agree on `Δⁿ`. -/
private def simplexForms (n m : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin m]→L[ℝ] ℝ) where
  carrier := {φ | ContDiffOn ℝ ∞ φ (fullSimplex n) ∧ ∀ x ∉ fullSimplex n, φ x = 0}
  add_mem' h h' := ⟨h.1.add h'.1, fun x hx ↦ by simp [h.2 x hx, h'.2 x hx]⟩
  zero_mem' := ⟨contDiffOn_const, fun _ _ ↦ rfl⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, fun x hx ↦ by simp [h.2 x hx]⟩

private theorem simplexForms_contDiffOn (φ : simplexForms n m) :
    ContDiffOn ℝ ∞ φ.val (fullSimplex n) := φ.property.1

private theorem simplexForms_ext {φ η : simplexForms n m}
    (h : ∀ x ∈ fullSimplex n, φ.val x = η.val x) : φ = η := by
  refine Subtype.ext (funext fun x ↦ ?_)
  by_cases hx : x ∈ fullSimplex n
  · exact h x hx
  · rw [φ.property.2 x hx, η.property.2 x hx]

/-- The smooth form on `Δⁿ` given by a form that is smooth within `Δⁿ`. -/
private def simplexForm (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin m]→L[ℝ] ℝ)
    (hφ : ContDiffOn ℝ ∞ φ (fullSimplex n)) : simplexForms n m :=
  ⟨(fullSimplex n).indicator φ, hφ.congr fun _ hx ↦ indicator_of_mem hx _,
    fun _ hx ↦ indicator_of_notMem hx _⟩

private theorem simplexForm_apply
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin m]→L[ℝ] ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (fullSimplex n)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ fullSimplex n) : (simplexForm φ hφ).val x = φ x :=
  indicator_of_mem hx _

private theorem simplexForm_val
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin m]→L[ℝ] ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (fullSimplex n)) :
    (simplexForm φ hφ).val = (fullSimplex n).indicator φ := rfl

private theorem differentiableWithinAt (φ : simplexForms n m) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ fullSimplex n) : DifferentiableWithinAt ℝ φ.val (fullSimplex n) x :=
  (φ.property.1 x hx).differentiableWithinAt (by simp)

/-- The exterior derivative on `Δⁿ`. -/
private def simplexD : simplexForms n m →ₗ[ℝ] simplexForms n (m + 1) where
  toFun φ := simplexForm (extDerivWithin φ.val (fullSimplex n))
    (contDiffOn_extDerivWithin (simplexForms_contDiffOn φ) (uniqueDiffOn_fullSimplex n) (by simp))
  map_add' φ η := simplexForms_ext fun x hx ↦ by
    simp only [simplexForm_val, indicator_of_mem hx, Submodule.coe_add, Pi.add_apply]
    exact extDerivWithin_add (uniqueDiffOn_fullSimplex n x hx) (differentiableWithinAt φ hx)
      (differentiableWithinAt η hx)
  map_smul' c φ := simplexForms_ext fun x hx ↦ by
    simp only [simplexForm_val, indicator_of_mem hx, SetLike.val_smul, Pi.smul_apply,
      RingHom.id_apply]
    exact extDerivWithin_smul c _ (uniqueDiffOn_fullSimplex n x hx)

private theorem simplexD_apply (φ : simplexForms n m) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ fullSimplex n) :
    (simplexD φ).val x = extDerivWithin φ.val (fullSimplex n) x :=
  indicator_of_mem hx _

private theorem contDiffOn_simplexPullback (f : Fin (l + 1) → Fin (n + 1))
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin m]→L[ℝ] ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (fullSimplex n)) :
    ContDiffOn ℝ ∞ (fun x ↦ (φ (simplexMapAmbient f x)).compContinuousLinearMap
      (simplexMapAmbient f).contLinear) (fullSimplex l) :=
  (compContinuousLinearMapCLM (ι := Fin m) (F := ℝ)
    (simplexMapAmbient f).contLinear).contDiff.comp_contDiffOn
      (hφ.comp (simplexMapAmbient f).contDiff.contDiffOn (mapsTo_simplexMapAmbient f))

/-- Pullback of forms along the affine map `Δˡ → Δⁿ` induced by a map of vertices. -/
private def simplexPullback (f : Fin (l + 1) → Fin (n + 1)) :
    simplexForms n m →ₗ[ℝ] simplexForms l m where
  toFun φ := simplexForm (fun x ↦ (φ.val (simplexMapAmbient f x)).compContinuousLinearMap
      (simplexMapAmbient f).contLinear)
    (contDiffOn_simplexPullback f (simplexForms_contDiffOn φ))
  map_add' φ η := simplexForms_ext fun x hx ↦ by
    simp only [simplexForm_apply _ hx, Submodule.coe_add, Pi.add_apply]
    rfl
  map_smul' c φ := simplexForms_ext fun x hx ↦ by
    simp only [simplexForm_apply _ hx, SetLike.val_smul, Pi.smul_apply, RingHom.id_apply]
    rfl

private theorem simplexPullback_apply (f : Fin (l + 1) → Fin (n + 1)) (φ : simplexForms n m)
    {x : EuclideanSpace ℝ (Fin l)} (hx : x ∈ fullSimplex l) :
    (simplexPullback f φ).val x = (φ.val (simplexMapAmbient f x)).compContinuousLinearMap
      (simplexMapAmbient f).contLinear :=
  simplexForm_apply (contDiffOn_simplexPullback f (simplexForms_contDiffOn φ)) hx

private theorem simplexPullback_simplexPullback {j : ℕ} (f : Fin (l + 1) → Fin (n + 1))
    (g : Fin (j + 1) → Fin (l + 1)) (φ : simplexForms n m) :
    simplexPullback g (simplexPullback f φ) = simplexPullback (f ∘ g) φ :=
  simplexForms_ext fun x hx ↦ by
    rw [simplexPullback_apply _ _ hx, simplexPullback_apply _ _ (mapsTo_simplexMapAmbient g hx),
      simplexPullback_apply _ _ hx, simplexMapAmbient_comp, ContinuousAffineMap.comp_contLinear]
    rfl

private theorem simplexD_simplexPullback (f : Fin (l + 1) → Fin (n + 1)) (φ : simplexForms n m) :
    simplexD (simplexPullback f φ) = simplexPullback f (simplexD φ) := by
  refine simplexForms_ext fun x hx ↦ ?_
  have hu := uniqueDiffOn_fullSimplex l
  have hf : ∀ y ∈ fullSimplex l, fderivWithin ℝ (simplexMapAmbient f) (fullSimplex l) y =
      (simplexMapAmbient f).contLinear := fun y hy ↦
    (simplexMapAmbient f).hasFDerivWithinAt.fderivWithin (hu y hy)
  rw [simplexD_apply _ hx, simplexPullback_apply _ _ hx,
    simplexD_apply _ (mapsTo_simplexMapAmbient f hx), ← hf x hx,
    ← extDerivWithin_pullback (r := 2) (differentiableWithinAt φ (mapsTo_simplexMapAmbient f hx))
      (simplexMapAmbient f).contDiff.contDiffWithinAt (by simp) hu
      (by rw [closure_interior_fullSimplex]; exact hx) hx (mapsTo_simplexMapAmbient f)]
  refine extDerivWithin_congr' (fun y hy ↦ ?_) hx
  rw [simplexPullback_apply _ _ hy, hf y hy]

private theorem contDiffOn_simplexWedge (a : simplexForms n p) (φ : simplexForms n m) :
    ContDiffOn ℝ ∞ (fun x ↦ (a.val x).wedge (φ.val x)) (fullSimplex n) := by
  simp only [wedge_def]
  exact contDiffOn_const.pairedWedge (simplexForms_contDiffOn a) (simplexForms_contDiffOn φ)

/-- The wedge product with a fixed form on `Δⁿ`. -/
private def simplexWedge (a : simplexForms n p) :
    simplexForms n m →ₗ[ℝ] simplexForms n (p + m) where
  toFun φ := simplexForm (fun x ↦ (a.val x).wedge (φ.val x))
    (contDiffOn_simplexWedge a φ)
  map_add' φ η := simplexForms_ext fun x hx ↦ by
    simp only [simplexForm_val, indicator_of_mem hx, Submodule.coe_add, Pi.add_apply,
      wedge_add_right]
  map_smul' c φ := simplexForms_ext fun x hx ↦ by
    simp only [simplexForm_val, indicator_of_mem hx, SetLike.val_smul, Pi.smul_apply,
      RingHom.id_apply, wedge_smul_right]

private theorem simplexWedge_apply (a : simplexForms n p) (φ : simplexForms n m)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ fullSimplex n) :
    (simplexWedge a φ).val x = (a.val x).wedge (φ.val x) :=
  simplexForm_apply (contDiffOn_simplexWedge a φ) hx

private theorem simplexPullback_simplexWedge (f : Fin (l + 1) → Fin (n + 1))
    (a : simplexForms n p) (φ : simplexForms n m) :
    simplexPullback f (simplexWedge a φ) =
      simplexWedge (simplexPullback f a) (simplexPullback f φ) :=
  simplexForms_ext fun x hx ↦ by
    rw [simplexPullback_apply _ _ hx, simplexWedge_apply _ _ (mapsTo_simplexMapAmbient f hx),
      simplexWedge_apply _ _ hx, simplexPullback_apply _ _ hx, simplexPullback_apply _ _ hx,
      wedge_compContinuousLinearMap]

private theorem simplexD_simplexWedge {a : simplexForms n p} (ha : simplexD a = 0)
    (φ : simplexForms n m) :
    simplexD (simplexWedge a φ) = (-1 : ℝ) ^ p • simplexWedge a (simplexD φ) := by
  refine simplexForms_ext fun x hx ↦ ?_
  have ha' : extDerivWithin a.val (fullSimplex n) x = 0 := by
    rw [← simplexD_apply _ hx, ha]; rfl
  have h := extDerivWithin_pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
    (uniqueDiffOn_fullSimplex n x hx) (differentiableWithinAt a hx) (differentiableWithinAt φ hx)
  rw [simplexD_apply _ hx, SetLike.val_smul, Pi.smul_apply, simplexWedge_apply _ _ hx,
    simplexD_apply _ hx]
  ext v
  rw [extDerivWithin_congr' (ω₂ := fun y ↦ (a.val y).wedge (φ.val y))
    (fun y hy ↦ simplexWedge_apply a φ hy) hx]
  simp only [wedge_def]
  rw [h, ha', ← wedge_def, wedge_zero_left]
  simp

/-- The integral of a top-degree form over `Δⁿ`. -/
private def simplexIntegral : simplexForms n n →ₗ[ℝ] ℝ where
  toFun φ := ∫ x in fullSimplex n, φ.val x fun i ↦ EuclideanSpace.single i 1
  map_add' φ η := by
    have hi (φ : simplexForms n n) : IntegrableOn
        (fun x ↦ φ.val x fun i ↦ EuclideanSpace.single i 1) (fullSimplex n) :=
      ((ContinuousAlternatingMap.apply ℝ _ ℝ _).continuous.comp_continuousOn
        (simplexForms_contDiffOn φ).continuousOn).integrableOn_compact (isCompact_fullSimplex n)
    exact integral_add (hi φ) (hi η)
  map_smul' c φ := integral_const_mul c _

/-- The integral of a form over `Δⁿ`, evaluated on the standard basis. -/
private theorem simplexIntegral_apply (φ : simplexForms n n) : simplexIntegral φ =
    ∫ x in fullSimplex n, φ.val x fun i ↦ EuclideanSpace.single i 1 := rfl

private theorem simplexIntegral_simplexPullback (f : Fin (l + 1) → Fin (n + 1))
    (φ : simplexForms n l) :
    simplexIntegral (simplexPullback f φ) = ∫ x in fullSimplex l, φ.val (simplexMapAmbient f x)
      fun i ↦ (simplexMapAmbient f).contLinear (EuclideanSpace.single i 1) :=
  setIntegral_congr_fun (isClosed_fullSimplex _).measurableSet fun x hx ↦ by
    simp only [simplexPullback_apply _ _ hx]
    rfl

private theorem simplexIntegral_simplexWedge (a : simplexForms (p + k) p)
    (b : simplexForms (p + k) k) :
    simplexIntegral (simplexWedge a b) = ∫ x in fullSimplex (p + k),
      (a.val x).wedge (b.val x) fun i ↦ EuclideanSpace.single i 1 :=
  setIntegral_congr_fun (isClosed_fullSimplex _).measurableSet fun x hx ↦ by
    simp only [simplexWedge_apply _ _ hx]

/-- Stokes' theorem on `Δⁿ⁺¹`. -/
private theorem simplexIntegral_simplexD (φ : simplexForms (n + 1) n) :
    simplexIntegral (simplexD φ) = ∑ i : Fin (n + 2),
      (-1 : ℝ) ^ (i : ℕ) * simplexIntegral (simplexPullback i.succAbove φ) := by
  rw [simplexIntegral_apply, setIntegral_congr_fun (isClosed_fullSimplex _).measurableSet
    fun x hx ↦ by rw [simplexD_apply _ hx],
    ((simplexForms_contDiffOn φ).of_le (by simp)).integral_extDerivWithin_fullSimplex]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [simplexIntegral_simplexPullback, smul_eq_mul]

/-- The Poincaré lemma on `Δⁿ`. -/
private theorem exists_simplexD_eq {φ : simplexForms n (m + 1)} (hφ : simplexD φ = 0) :
    ∃ η : simplexForms n m, simplexD η = φ := by
  obtain ⟨α, hα, -, h⟩ := (convex_fullSimplex n).exists_contDiffOn_forall_extDerivWithin_eq
    (uniqueDiffOn_fullSimplex n) (zero_mem_fullSimplex n) (r := ⊤) le_top
    (simplexForms_contDiffOn φ) fun y hy ↦ by rw [← simplexD_apply _ hy, hφ]; rfl
  refine ⟨simplexForm α hα, simplexForms_ext fun x hx ↦ ?_⟩
  rw [simplexD_apply _ hx, ← h x hx]
  exact extDerivWithin_congr' (fun y hy ↦ simplexForm_apply hα hy) hx

/-! ### The defect of multiplicativity -/

/-- The defect `∫ a ∧ ψ - (∫ front a) (∫ back ψ)` of multiplicativity of integration over `Δᵖ⁺ᵏ`,
where the last two integrals are over the front `p`-face and the back `k`-face. -/
private def wedgeDefect (a : simplexForms (p + k) p) : simplexForms (p + k) k →ₗ[ℝ] ℝ :=
  simplexIntegral ∘ₗ simplexWedge a -
    simplexIntegral (simplexPullback (Fin.castLE (by omega)) a) •
      (simplexIntegral ∘ₗ simplexPullback (l := k) (Fin.natAdd p))

private theorem wedgeDefect_apply (a : simplexForms (p + k) p) (ψ : simplexForms (p + k) k) :
    wedgeDefect a ψ = simplexIntegral (simplexWedge a ψ) -
      simplexIntegral (simplexPullback (Fin.castLE (by omega)) a) *
        simplexIntegral (simplexPullback (l := k) (Fin.natAdd p) ψ) := rfl

section Faces

/-! The faces of `Δᵖ⁺ᵏ⁺¹` opposite the vertices `0, …, p` contain its back `k`-face, and meet its
front `(p + 1)`-face in a face; for the faces opposite the vertices `p + 1, …, p + k + 1` the roles
are exchanged. -/

private theorem succAbove_castAdd_comp_castLE (i : Fin (p + 1)) :
    (Fin.cast (by omega : p + 1 + (k + 1) = p + k + 2) (Fin.castAdd (k + 1) i)).succAbove ∘
        (Fin.castLE (by omega) : Fin (p + 1) → Fin (p + k + 1)) =
      (Fin.castLE (by omega) : Fin (p + 1 + 1) → Fin (p + (k + 1) + 1)) ∘
        i.castSucc.succAbove := by
  ext x
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_cast,
    Fin.val_castAdd, Fin.val_castSucc, Fin.val_castLE]
  split_ifs <;> simp

private theorem succAbove_castAdd_comp_natAdd (i : Fin (p + 1)) :
    (Fin.cast (by omega : p + 1 + (k + 1) = p + k + 2) (Fin.castAdd (k + 1) i)).succAbove ∘
        (Fin.natAdd p : Fin (k + 1) → Fin (p + k + 1)) =
      (Fin.natAdd p : Fin (k + 1 + 1) → Fin (p + (k + 1) + 1)) ∘ (0 : Fin (k + 2)).succAbove := by
  ext x
  have hi := i.isLt
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_cast,
    Fin.val_castAdd, Fin.val_castSucc, Fin.val_natAdd]
  rw [ite_eq_right (by omega)]
  simp [add_assoc]

private theorem succAbove_natAdd_comp_castLE (j : Fin (k + 1)) :
    (Fin.cast (by omega : p + 1 + (k + 1) = p + k + 2) (Fin.natAdd (p + 1) j)).succAbove ∘
        (Fin.castLE (by omega) : Fin (p + 1) → Fin (p + k + 1)) =
      (Fin.castLE (by omega) : Fin (p + 1) → Fin (p + (k + 1) + 1)) := by
  ext x
  have hx := x.isLt
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_cast,
    Fin.val_castLE, Fin.val_castSucc, Fin.val_natAdd]
  rw [ite_eq_left (by omega)]
  simp

private theorem succAbove_natAdd_comp_natAdd (j : Fin (k + 1)) :
    (Fin.cast (by omega : p + 1 + (k + 1) = p + k + 2) (Fin.natAdd (p + 1) j)).succAbove ∘
        (Fin.natAdd p : Fin (k + 1) → Fin (p + k + 1)) =
      (Fin.natAdd p : Fin (k + 1 + 1) → Fin (p + (k + 1) + 1)) ∘ j.succ.succAbove := by
  ext x
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_cast,
    Fin.val_succ, Fin.val_castSucc, Fin.val_natAdd]
  split_ifs <;> simp <;> omega

private theorem sum_faces (f : Fin (p + k + 2) → ℝ) :
    ∑ i, f i = ∑ i : Fin (p + 1), f (Fin.cast (by omega : p + 1 + (k + 1) = p + k + 2)
        (Fin.castAdd (k + 1) i)) +
      ∑ j : Fin (k + 1), f (Fin.cast (by omega : p + 1 + (k + 1) = p + k + 2)
        (Fin.natAdd (p + 1) j)) := by
  rw [← (finCongr (by omega : p + 1 + (k + 1) = p + k + 2)).sum_comp, Fin.sum_univ_add]
  rfl

end Faces

/-- For a closed form `a`, the alternating sum of the integrals of `a` over the faces of the front
`(p + 1)`-face, other than the last one, is a sign times its integral over the front `p`-face. -/
private theorem sum_simplexIntegral_front (a : simplexForms (p + (k + 1)) p)
    (ha : simplexD a = 0) :
    ∑ i : Fin (p + 1), (-1 : ℝ) ^ (i : ℕ) * simplexIntegral (simplexPullback
      ((Fin.castLE (by omega) : Fin (p + 1 + 1) → Fin (p + (k + 1) + 1)) ∘
        i.castSucc.succAbove) a) =
    (-1) ^ p * simplexIntegral (simplexPullback (l := p) (Fin.castLE (by omega)) a) := by
  have h := simplexIntegral_simplexD (simplexPullback
    (Fin.castLE (by omega) : Fin (p + 1 + 1) → Fin (p + (k + 1) + 1)) a)
  rw [simplexD_simplexPullback, ha, map_zero, map_zero, Fin.sum_univ_castSucc] at h
  simp only [simplexPullback_simplexPullback, Fin.val_castSucc, Fin.val_last,
    Fin.succAbove_last] at h
  have h' : (Fin.castLE (by omega) : Fin (p + 1 + 1) → Fin (p + (k + 1) + 1)) ∘ Fin.castSucc =
      Fin.castLE (by omega) := rfl
  rw [h', pow_succ] at h
  linarith

/-- The defect of a closed form against an exact one is the alternating sum of the defects on the
faces. -/
private theorem wedgeDefect_simplexD (a : simplexForms (p + (k + 1)) p) (ha : simplexD a = 0)
    (η : simplexForms (p + (k + 1)) k) :
    wedgeDefect a (simplexD η) = (-1) ^ p * ∑ i : Fin (p + k + 2), (-1 : ℝ) ^ (i : ℕ) *
      wedgeDefect (simplexPullback (l := p + k) i.succAbove a)
        (simplexPullback i.succAbove η) := by
  have hsq : ((-1 : ℝ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; simp
  have hw : simplexIntegral (simplexWedge a (simplexD η)) = (-1) ^ p * ∑ i : Fin (p + k + 2),
      (-1 : ℝ) ^ (i : ℕ) * simplexIntegral (simplexWedge
        (simplexPullback (l := p + k) i.succAbove a) (simplexPullback i.succAbove η)) := by
    have h := simplexIntegral_simplexD (n := p + k) (simplexWedge a η)
    rw [simplexD_simplexWedge ha, map_smul, smul_eq_mul] at h
    simp only [simplexPullback_simplexWedge] at h
    rw [← h, ← mul_assoc, hsq, one_mul]
  have hb : simplexIntegral (simplexPullback (l := k + 1) (Fin.natAdd p) (simplexD η)) =
      ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * simplexIntegral (simplexPullback
        ((Fin.natAdd p : Fin (k + 1 + 1) → Fin (p + (k + 1) + 1)) ∘ j.succAbove) η) := by
    rw [← simplexD_simplexPullback, simplexIntegral_simplexD]
    simp only [simplexPullback_simplexPullback]
  simp only [wedgeDefect_apply, mul_sub, Finset.sum_sub_distrib, ← hw,
    simplexPullback_simplexPullback]
  rw [sub_right_inj, hb, sum_faces (p := p) (k := k), Fin.sum_univ_succ]
  simp only [succAbove_castAdd_comp_castLE, succAbove_castAdd_comp_natAdd,
    succAbove_natAdd_comp_castLE, succAbove_natAdd_comp_natAdd, Fin.val_cast,
    Fin.val_castAdd, Fin.val_natAdd, ← mul_assoc]
  rw [← Finset.sum_mul, sum_simplexIntegral_front a ha, mul_add, mul_add, Finset.mul_sum,
    Finset.mul_sum, ← mul_assoc, ← mul_assoc, ← mul_assoc, hsq]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.val_succ, pow_add, pow_add, pow_add]
    linear_combination ((-1) ^ (j : ℕ) *
      simplexIntegral (simplexPullback (Fin.castLE (by omega)) a) *
      simplexIntegral (simplexPullback (l := k)
        ((Fin.natAdd p : Fin (k + 1 + 1) → Fin (p + (k + 1) + 1)) ∘ j.succ.succAbove) η)) * hsq

/-- The alternating sum over the codimension-two faces of a simplex vanishes, because every such
face occurs twice, with opposite signs. -/
private theorem sum_sum_succAbove_comp_succAbove (g : (Fin (n + 1) → Fin (n + 3)) → ℝ) :
    ∑ i : Fin (n + 3), ∑ j : Fin (n + 2),
      (-1 : ℝ) ^ (i : ℕ) * ((-1) ^ (j : ℕ) * g (i.succAbove ∘ j.succAbove)) = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun q _ ↦ Fin.faceSwap q) (fun ⟨i, j⟩ _ ↦ ?_)
    (fun q _ _ ↦ Fin.faceSwap_ne q) (fun _ _ ↦ Finset.mem_univ _) fun q _ ↦ Fin.faceSwap_faceSwap q
  have hf : (i.succAbove j).succAbove ∘ (j.predAbove i).succAbove = i.succAbove ∘ j.succAbove :=
    funext fun x ↦ Fin.succAbove_succAbove_succAbove_predAbove i j x
  simp only [Fin.faceSwap_def, hf]
  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, Fin.neg_one_pow_succAbove_add_predAbove]
  ring

/-- Integration is multiplicative against closed functions. -/
private theorem wedgeDefect_zero (a : simplexForms (p + 0) p) {ψ : simplexForms (p + 0) 0}
    (hψ : simplexD ψ = 0) : wedgeDefect a ψ = 0 := by
  rw [wedgeDefect_apply, sub_eq_zero, simplexIntegral_simplexWedge,
    simplexIntegral_simplexPullback, simplexIntegral_simplexPullback]
  exact setIntegral_wedge_eq_mul_of_degree_zero p a.val (fun _ ↦ differentiableWithinAt ψ)
    fun x hx ↦ by rw [← simplexD_apply _ hx, hψ]; rfl

/-- If a family of functionals `S` vanishes on closed forms, then it is, up to the sign `(-1)ᵖ`,
the composite of a family of functionals with the exterior derivative. -/
private theorem exists_factor (S : simplexForms n p → simplexForms n m →ₗ[ℝ] ℝ)
    (hS : ∀ a, simplexD a = 0 → ∀ ψ, simplexD ψ = 0 → S a ψ = 0) :
    ∃ R : simplexForms n p → simplexForms n (m + 1) →ₗ[ℝ] ℝ,
      ∀ a, simplexD a = 0 → ∀ ψ, R a (simplexD ψ) = (-1) ^ p * S a ψ := by
  have (a : simplexForms n p) : ∃ R : simplexForms n (m + 1) →ₗ[ℝ] ℝ,
      simplexD a = 0 → ∀ ψ, R (simplexD ψ) = (-1) ^ p * S a ψ := by
    by_cases ha : simplexD a = 0
    · have := Module.injective_of_isSemisimpleRing ℝ ℝ
      obtain ⟨R, hR⟩ := (LinearMap.exists_comp_eq_iff_ker_le (P := simplexForms n m)
        (Q := simplexForms n (m + 1)) simplexD ((-1 : ℝ) ^ p • S a)).mpr fun φ hφ ↦ by
          rw [LinearMap.mem_ker, LinearMap.smul_apply, hS a ha φ hφ, smul_zero]
      exact ⟨R, fun _ ψ ↦ LinearMap.congr_fun hR ψ⟩
    · exact ⟨0, fun h ↦ absurd h ha⟩
  choose R hR using this
  exact ⟨R, hR⟩

private theorem simplexD_simplexPullback_eq_zero (f : Fin (l + 1) → Fin (n + 1))
    {φ : simplexForms n m} (hφ : simplexD φ = 0) : simplexD (simplexPullback f φ) = 0 := by
  rw [simplexD_simplexPullback, hφ, map_zero]

/-- On closed forms the defect is the coboundary of a family of functionals. -/
private theorem exists_wedgeDefect_eq_sum (p k : ℕ) :
    ∃ R : simplexForms (p + k) p → simplexForms (p + k) (k + 1) →ₗ[ℝ] ℝ,
      ∀ a : simplexForms (p + (k + 1)) p, simplexD a = 0 →
      ∀ ψ : simplexForms (p + (k + 1)) (k + 1), simplexD ψ = 0 →
        wedgeDefect a ψ = ∑ i : Fin (p + k + 2), (-1 : ℝ) ^ (i : ℕ) *
          R (simplexPullback i.succAbove a) (simplexPullback i.succAbove ψ) := by
  induction k with
  | zero =>
    obtain ⟨R, hR⟩ := exists_factor (wedgeDefect (p := p) (k := 0))
      fun a _ ψ hψ ↦ wedgeDefect_zero a hψ
    refine ⟨R, fun a ha ψ hψ ↦ ?_⟩
    obtain ⟨η, rfl⟩ := exists_simplexD_eq hψ
    rw [wedgeDefect_simplexD a ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← simplexD_simplexPullback, hR _ (simplexD_simplexPullback_eq_zero _ ha)]
    ring
  | succ k ih =>
    obtain ⟨R, hR⟩ := ih
    obtain ⟨R', hR'⟩ := exists_factor (n := p + (k + 1)) (fun a ↦ wedgeDefect (k := k + 1) a -
        ∑ i : Fin (p + k + 2), (-1 : ℝ) ^ (i : ℕ) •
          (R (simplexPullback i.succAbove a) ∘ₗ simplexPullback i.succAbove)) fun a ha ψ hψ ↦ by
      simp [hR a ha ψ hψ]
    refine ⟨R', fun a ha ψ hψ ↦ ?_⟩
    obtain ⟨η, rfl⟩ := exists_simplexD_eq hψ
    have h₀ := sum_sum_succAbove_comp_succAbove (n := p + k) fun f ↦
      R (simplexPullback f a) (simplexPullback f η)
    rw [wedgeDefect_simplexD a ha, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp only [← simplexD_simplexPullback, hR' _ (simplexD_simplexPullback_eq_zero _ ha)]
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, simplexPullback_simplexPullback, smul_eq_mul]
    rw [← mul_zero ((-1 : ℝ) ^ p), ← h₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]
    ring

/-! ### The statements for functions -/

section Functions

variable {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin m]→L[ℝ] ℝ}

private theorem simplexD_simplexForm_eq_zero (hφ : ContDiffOn ℝ ∞ φ (fullSimplex n))
    (hd : ∀ x ∈ fullSimplex n, extDerivWithin φ (fullSimplex n) x = 0) :
    simplexD (simplexForm φ hφ) = 0 :=
  simplexForms_ext fun x hx ↦ by
    rw [simplexD_apply _ hx,
      extDerivWithin_congr' (fun y hy ↦ simplexForm_apply hφ hy) hx, hd x hx]
    rfl

private theorem simplexPullback_simplexForm (f : Fin (l + 1) → Fin (n + 1))
    (hφ : ContDiffOn ℝ ∞ φ (fullSimplex n)) :
    simplexPullback f (simplexForm φ hφ) =
      simplexForm _ (contDiffOn_simplexPullback f hφ) :=
  simplexForms_ext fun x hx ↦ by
    rw [simplexPullback_apply _ _ hx, simplexForm_apply hφ (mapsTo_simplexMapAmbient f hx),
      simplexForm_apply _ hx]

private theorem simplexIntegral_simplexPullback_simplexForm (f : Fin (l + 1) → Fin (n + 1))
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin l]→L[ℝ] ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (fullSimplex n)) :
    simplexIntegral (simplexPullback f (simplexForm φ hφ)) =
      ∫ x in fullSimplex l, φ (simplexMapAmbient f x)
        fun i ↦ (simplexMapAmbient f).contLinear (EuclideanSpace.single i 1) :=
  setIntegral_congr_fun (isClosed_fullSimplex _).measurableSet fun x hx ↦ by
    simp only [simplexPullback_apply _ _ hx, simplexForm_apply hφ (mapsTo_simplexMapAmbient f hx)]
    rfl

private theorem simplexIntegral_simplexWedge_simplexForm
    {a : EuclideanSpace ℝ (Fin (p + k)) → EuclideanSpace ℝ (Fin (p + k)) [⋀^Fin p]→L[ℝ] ℝ}
    {b : EuclideanSpace ℝ (Fin (p + k)) → EuclideanSpace ℝ (Fin (p + k)) [⋀^Fin k]→L[ℝ] ℝ}
    (ha : ContDiffOn ℝ ∞ a (fullSimplex (p + k))) (hb : ContDiffOn ℝ ∞ b (fullSimplex (p + k))) :
    simplexIntegral (simplexWedge (simplexForm a ha) (simplexForm b hb)) =
      ∫ x in fullSimplex (p + k), (a x).wedge (b x) fun i ↦ EuclideanSpace.single i 1 :=
  setIntegral_congr_fun (isClosed_fullSimplex _).measurableSet fun x hx ↦ by
    simp only [simplexWedge_apply _ _ hx, simplexForm_apply ha hx, simplexForm_apply hb hx]

end Functions

/-- **The integral of a wedge product over a simplex, up to a coboundary.** For all `p` and `k`
there is a real function `R` of a `p`-form and a `(k + 1)`-form on `Δᵖ⁺ᵏ`, depending only on the
values of the forms on `Δᵖ⁺ᵏ`, such that for all smooth closed forms `a` and `b` of degrees `p` and
`k + 1` on `Δᵖ⁺ᵏ⁺¹` the difference between the integral of `a ∧ b` and the product of the integrals
of `a` over the front `p`-face and of `b` over the back `(k + 1)`-face is the alternating sum of the
values of `R` on the restrictions of `a` and `b` to the codimension-one faces. -/
theorem exists_setIntegral_wedge_sub_mul_eq_sum (p k : ℕ) :
    ∃ R : (EuclideanSpace ℝ (Fin (p + k)) → EuclideanSpace ℝ (Fin (p + k)) [⋀^Fin p]→L[ℝ] ℝ) →
        (EuclideanSpace ℝ (Fin (p + k)) →
          EuclideanSpace ℝ (Fin (p + k)) [⋀^Fin (k + 1)]→L[ℝ] ℝ) → ℝ,
      (∀ ⦃a a' b b'⦄, EqOn a a' (fullSimplex (p + k)) → EqOn b b' (fullSimplex (p + k)) →
        R a b = R a' b') ∧
      ∀ ⦃a : EuclideanSpace ℝ (Fin (p + (k + 1))) →
          EuclideanSpace ℝ (Fin (p + (k + 1))) [⋀^Fin p]→L[ℝ] ℝ⦄
        ⦃b : EuclideanSpace ℝ (Fin (p + (k + 1))) →
          EuclideanSpace ℝ (Fin (p + (k + 1))) [⋀^Fin (k + 1)]→L[ℝ] ℝ⦄,
        ContDiffOn ℝ ∞ a (fullSimplex (p + (k + 1))) →
        ContDiffOn ℝ ∞ b (fullSimplex (p + (k + 1))) →
        (∀ x ∈ fullSimplex (p + (k + 1)), extDerivWithin a (fullSimplex (p + (k + 1))) x = 0) →
        (∀ x ∈ fullSimplex (p + (k + 1)), extDerivWithin b (fullSimplex (p + (k + 1))) x = 0) →
        (∫ x in fullSimplex (p + (k + 1)),
            (a x).wedge (b x) fun i ↦ EuclideanSpace.single i 1) -
          (∫ x in fullSimplex p,
            a (simplexMapAmbient (Fin.castLE (by omega) : Fin (p + 1) → Fin (p + (k + 1) + 1)) x)
              fun i ↦ (simplexMapAmbient (Fin.castLE (by omega))).contLinear
                (EuclideanSpace.single i 1)) *
          (∫ x in fullSimplex (k + 1),
            b (simplexMapAmbient (Fin.natAdd p : Fin (k + 1 + 1) → Fin (p + (k + 1) + 1)) x)
              fun i ↦ (simplexMapAmbient
                (Fin.natAdd p : Fin (k + 1 + 1) → Fin (p + (k + 1) + 1))).contLinear
                  (EuclideanSpace.single i 1)) =
          ∑ i : Fin (p + k + 2), (-1 : ℝ) ^ (i : ℕ) *
            R (fun x ↦ (a (simplexMapAmbient i.succAbove x)).compContinuousLinearMap
                (simplexMapAmbient i.succAbove).contLinear)
              (fun x ↦ (b (simplexMapAmbient i.succAbove x)).compContinuousLinearMap
                (simplexMapAmbient i.succAbove).contLinear) := by
  classical
  obtain ⟨R, hR⟩ := exists_wedgeDefect_eq_sum p k
  refine ⟨fun a b ↦ if h : ContDiffOn ℝ ∞ a (fullSimplex (p + k)) ∧
    ContDiffOn ℝ ∞ b (fullSimplex (p + k)) then R (simplexForm a h.1) (simplexForm b h.2) else 0,
    fun a a' b b' haa' hbb' ↦ ?_, fun a b ha hb hda hdb ↦ ?_⟩
  · have h {m : ℕ} {φ φ' : EuclideanSpace ℝ (Fin (p + k)) →
        EuclideanSpace ℝ (Fin (p + k)) [⋀^Fin m]→L[ℝ] ℝ} (hφ : EqOn φ φ' (fullSimplex (p + k)))
        (h₁ : ContDiffOn ℝ ∞ φ (fullSimplex (p + k)))
        (h₂ : ContDiffOn ℝ ∞ φ' (fullSimplex (p + k))) : simplexForm φ h₁ = simplexForm φ' h₂ :=
      simplexForms_ext fun x hx ↦ by
        rw [simplexForm_apply h₁ hx, simplexForm_apply h₂ hx, hφ hx]
    simp only [contDiffOn_congr haa', contDiffOn_congr hbb']
    split_ifs with hs
    · rw [h haa' _ hs.1, h hbb' _ hs.2]
    · rfl
  · have h := hR (simplexForm a ha) (simplexD_simplexForm_eq_zero ha hda) (simplexForm b hb)
      (simplexD_simplexForm_eq_zero hb hdb)
    rw [wedgeDefect_apply, simplexIntegral_simplexWedge_simplexForm,
      simplexIntegral_simplexPullback_simplexForm,
      simplexIntegral_simplexPullback_simplexForm] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
    refine Eq.symm ((dite_eq_left
      ⟨contDiffOn_simplexPullback _ ha, contDiffOn_simplexPullback _ hb⟩).trans ?_)
    rw [simplexPullback_simplexForm, simplexPullback_simplexForm]

end TauCeti
