/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.AlmostComplexType

/-!
# The `(p,q)` type of wedge products of smooth forms on an almost complex manifold

Let `J` be a smooth almost complex structure on a manifold `M`. This file shows that the type
decomposition of complex-valued smooth forms is compatible with the paired wedge
`TauCeti.SmoothForm.wedgeWith μ` for every complex-bilinear pairing `μ` of the coefficients, by
applying the fibrewise statements of
`TauCeti.Topology.Algebra.Module.Alternating.Wedge.AlmostComplexType` in every tangent space.

The derivation of smooth forms along a smooth endomorphism field `A` of the tangent bundle is a
derivation of the paired wedge, for every continuous real-bilinear pairing. For `A = J` and a
complex-bilinear pairing, it follows that the wedge of smooth forms of types `(p,q)` and
`(p',q')` has type `(p + p', q + q')`, and that the type-`(P,Q)` component of a wedge is the sum
of the wedges of the type components of the factors whose types add up to `(P,Q)`.

## Main declarations

* `ContMDiffSection.alternatingDerivation_wedgeWith`: the Leibniz rule for the derivation along a
  smooth endomorphism field.
* `TauCeti.SmoothForm.IsOfType.wedgeWith`: types add under the wedge of smooth forms.
* `TauCeti.SmoothForm.isOfType_mapCoeff_ofRealCLM_one_one`,
  `TauCeti.SmoothForm.IsOfType.mapCoeff_ofRealCLM_wedgePow`: a real two-form invariant under `J`
  has type `(1,1)`, and its wedge powers have type `(m,m)`.
* `TauCeti.SmoothAlmostComplexStructure.wedgeWithType`: the complex-bilinear paired wedge
  on the submodules of type forms, with the total degree regrouped into type degrees.
* `TauCeti.SmoothAlmostComplexStructure.typeProjection_wedgeWith`: the type components of a
  wedge of smooth forms.
* `TauCeti.SmoothAlmostComplexStructure.covectorComplexStructure_wedge_zero_right`: right
  `C^∞(M)`-linearity of `covectorComplexStructure`.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Sections 1.2 and 2.6.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

variable {E H M F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℂ F₃] {k l : ℕ} (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)

namespace ContMDiffSection

open TauCeti

variable [IsManifold I 1 M]

/-- The derivation of smooth forms along a smooth endomorphism field `A` of the tangent bundle is
a derivation of the paired wedge: `D_A (φ ∧ ψ) = D_A φ ∧ ψ + φ ∧ D_A ψ`. -/
theorem alternatingDerivation_wedgeWith
    (A : ContMDiffSection I (E →L[ℝ] E) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
    (φ : SmoothForm I M F₁ k) (ψ : SmoothForm I M F₂ l) :
    A.alternatingDerivation (SmoothForm.wedgeWith μ φ ψ) =
      SmoothForm.wedgeWith μ (A.alternatingDerivation φ) ψ +
        SmoothForm.wedgeWith μ φ (A.alternatingDerivation ψ) :=
  Subtype.ext <| funext fun x ↦ by
    simp only [coe_alternatingDerivation, Submodule.coe_add, Pi.add_apply,
      SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply']
    exact (A x).alternatingDerivation_pairedWedge μ μ.continuous₂ (φ.val x) (ψ.val x)

end ContMDiffSection

namespace TauCeti

variable [IsManifold I ∞ M] {μ} {J : SmoothAlmostComplexStructure I M}

namespace SmoothForm

variable {φ : SmoothForm I M F₁ k} {ψ : SmoothForm I M F₂ l} {p q p' q' : ℕ}

/-- For a complex-bilinear pairing, the wedge of smooth forms of types `(p,q)` and `(p',q')` has
type `(p + p', q + q')`. -/
theorem IsOfType.wedgeWith (hμ₁ : ∀ (c : ℂ) a b, μ (c • a) b = c • μ a b)
    (hμ₂ : ∀ (c : ℂ) a b, μ a (c • b) = c • μ a b) (hφ : φ.IsOfType J p q)
    (hψ : ψ.IsOfType J p' q') : (wedgeWith μ φ ψ).IsOfType J (p + p') (q + q') :=
  isOfType_iff_forall.2 ⟨by rw [← hφ.add_eq, ← hψ.add_eq]; ring, fun x ↦ by
    simp only [coe_wedgeWith, RoughForm.wedgeWith_apply']
    exact (hφ.apply x).pairedWedge hμ₁ hμ₂ (hψ.apply x)⟩

/-- A real two-form invariant under `J` has type `(1,1)`. -/
theorem isOfType_mapCoeff_ofRealCLM_one_one {α : SmoothForm I M ℝ 2}
    (hα : ∀ x (v w : TangentSpace I x), α.val x ![J x v, J x w] = α.val x ![v, w]) :
    (SmoothForm.mapCoeff Complex.ofRealCLM α).IsOfType J 1 1 := by
  refine isOfType_iff_forall.2 ⟨rfl, fun x ↦
    ContinuousAlternatingMap.isOfType_iff.2 ⟨rfl, ?_⟩⟩
  ext v
  have hJ (w : TangentSpace I x) : J x (J x w) = -w := DFunLike.congr_fun (J.square_neg x) w
  have h := hα x (v 0) (J x (v 1))
  have hneg : α.val x ![J x (v 0), -v 1] = -α.val x ![J x (v 0), v 1] := by
    have e (b c : TangentSpace I x) :
        Function.update ![J x (v 0), b] 1 c = ![J x (v 0), c] := by
      funext i
      fin_cases i <;> rfl
    have h := (α.val x).toAlternatingMap.map_update_neg ![J x (v 0), v 1] 1 (v 1)
    rw [e, e] at h
    exact h
  rw [hJ, hneg] at h
  have h₀ : Function.update v 0 (J x (v 0)) = ![J x (v 0), v 1] := by
    funext i
    fin_cases i <;> rfl
  have h₁ : Function.update v 1 (J x (v 1)) = ![v 0, J x (v 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [ContinuousLinearMap.alternatingDerivation_apply, Fin.sum_univ_two, h₀, h₁]
  simp only [mapCoeff_val_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Function.comp_apply, Complex.ofRealCLM_apply, ← h]
  simp

/-- The powers of a real two-form of type `(1,1)` have type `(m,m)`. -/
theorem IsOfType.mapCoeff_ofRealCLM_wedgePow {α : SmoothForm I M ℝ 2}
    (hα : (SmoothForm.mapCoeff Complex.ofRealCLM α).IsOfType J 1 1) :
    ∀ m, (SmoothForm.mapCoeff Complex.ofRealCLM (α.wedgePow m)).IsOfType J m m
  | 0 => isOfType_zero_zero _ J
  | m + 1 => by
    have h := (IsOfType.mapCoeff_ofRealCLM_wedgePow hα m).wedgeWith
      (μ := ContinuousLinearMap.mul ℝ ℂ) (fun c a b ↦ by simp [mul_assoc])
      (fun c a b ↦ by simp [mul_left_comm]) hα
    rw [mapCoeff_wedgeWith_mapCoeff] at h
    rw [wedgePow_succ, wedge_def, mapCoeff_wedgeWith_eq_postcomp]
    have hμ :
        (ContinuousLinearMap.postcomp ℝ Complex.ofRealCLM).comp (ContinuousLinearMap.mul ℝ ℝ) =
          (ContinuousLinearMap.mul ℝ ℂ).bilinearComp Complex.ofRealCLM Complex.ofRealCLM := by
      ext
      simp
    rw [hμ]
    exact h

/-- If the right factor has pure type, projecting the wedge shifts the type projection of
its left factor by that type. -/
theorem IsOfType.typeProjection_wedgeWith_left
    (hψ : ψ.IsOfType J p' q')
    (hμ₁ : ∀ (c : ℂ) a b, μ (c • a) b = c • μ a b)
    (hμ₂ : ∀ (c : ℂ) a b, μ a (c • b) = c • μ a b)
    (hpq : p + q = k) (φ : SmoothForm I M F₁ k) :
    J.typeProjection (p + p') (q + q') (SmoothForm.wedgeWith μ φ ψ) =
      SmoothForm.wedgeWith μ (J.typeProjection p q φ) ψ := by
  conv_lhs => rw [← J.sum_typeProjection φ]
  simp only [map_sum, LinearMap.sum_apply]
  rw [Finset.sum_eq_single (p, q)]
  · exact ((J.isOfType_typeProjection hpq φ).wedgeWith hμ₁ hμ₂ hψ).typeProjection_self
  · intro pq hpq' hne
    exact ((J.isOfType_typeProjection (Finset.mem_antidiagonal.1 hpq') φ).wedgeWith
      hμ₁ hμ₂ hψ).typeProjection_of_ne (by
        intro h
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
        exact hne (Prod.ext (by omega) (by omega)))
  · exact fun h ↦ absurd (Finset.mem_antidiagonal.2 hpq) h

/-- If the left factor has pure type, projecting the wedge shifts the type projection of
its right factor by that type. -/
theorem IsOfType.typeProjection_wedgeWith_right
    (hφ : φ.IsOfType J p q)
    (hμ₁ : ∀ (c : ℂ) a b, μ (c • a) b = c • μ a b)
    (hμ₂ : ∀ (c : ℂ) a b, μ a (c • b) = c • μ a b)
    (hpq : p' + q' = l) (ψ : SmoothForm I M F₂ l) :
    J.typeProjection (p + p') (q + q') (SmoothForm.wedgeWith μ φ ψ) =
      SmoothForm.wedgeWith μ φ (J.typeProjection p' q' ψ) := by
  conv_lhs => rw [← J.sum_typeProjection ψ]
  simp only [map_sum]
  rw [Finset.sum_eq_single (p', q')]
  · exact (hφ.wedgeWith hμ₁ hμ₂ (J.isOfType_typeProjection hpq ψ)).typeProjection_self
  · intro pq hpq' hne
    exact (hφ.wedgeWith hμ₁ hμ₂
      (J.isOfType_typeProjection (Finset.mem_antidiagonal.1 hpq') ψ)).typeProjection_of_ne (by
        intro h
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
        exact hne (Prod.ext (by omega) (by omega)))
  · exact fun h ↦ absurd (Finset.mem_antidiagonal.2 hpq) h

end SmoothForm

namespace SmoothAlmostComplexStructure

variable (J)

/-- For a complex-bilinear pairing, the type-`(P,Q)` component of the wedge of smooth forms is
the sum of the wedges of the type-`(p,q)` component of the first factor with the type-`(p',q')`
component of the second, over the types with `(p + p', q + q') = (P,Q)`. -/
theorem typeProjection_wedgeWith (hμ₁ : ∀ (c : ℂ) a b, μ (c • a) b = c • μ a b)
    (hμ₂ : ∀ (c : ℂ) a b, μ a (c • b) = c • μ a b) (φ : SmoothForm I M F₁ k)
    (ψ : SmoothForm I M F₂ l) (P Q : ℕ) :
    J.typeProjection P Q (SmoothForm.wedgeWith μ φ ψ) =
      ∑ x ∈ Finset.antidiagonal k ×ˢ Finset.antidiagonal l with x.1 + x.2 = (P, Q),
        SmoothForm.wedgeWith μ (J.typeProjection x.1.1 x.1.2 φ) (J.typeProjection x.2.1 x.2.2 ψ) :=
  Subtype.ext <| funext fun x ↦ by
    simp only [coe_typeProjection, Submodule.coe_sum, Finset.sum_apply, SmoothForm.coe_wedgeWith,
      RoughForm.wedgeWith_apply']
    exact ContinuousLinearMap.typeProjection_pairedWedge (J.apply_apply x) hμ₁ hμ₂ _ _ P Q

/-- `covectorComplexStructure J` commutes with right multiplication by smooth functions. -/
theorem covectorComplexStructure_wedge_zero_right (a : SmoothForm I M ℝ 1)
    (f : SmoothForm I M ℝ 0) :
    J.covectorComplexStructure (SmoothForm.wedge a f) =
      SmoothForm.wedge (J.covectorComplexStructure a) f := by
  apply Subtype.ext
  funext x
  ext w
  have hw : ![w 0] = w := funext fun i ↦ by fin_cases i; rfl
  rw [← hw, covectorComplexStructure_apply_vec, SmoothForm.wedge_apply_zero_right,
    SmoothForm.wedge_apply_zero_right, covectorComplexStructure_apply_vec, neg_mul]

/-- The paired wedge on type forms, with total degree regrouped into the sum of types. -/
def wedgeWithType (μ : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (p q r s : ℕ) :
    J.typeForms (F := F₁) p q →ₗ[ℂ]
      J.typeForms (F := F₂) r s →ₗ[ℂ]
        J.typeForms (F := F₃) (p + r) (q + s) :=
  LinearMap.mk₂ ℂ (fun φ ψ ↦
    ⟨LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm I M F₃ n)
        (by omega : (p + q) + (r + s) = (p + r) + (q + s))
        (SmoothForm.wedgeWith (μ.bilinearRestrictScalars ℝ ℝ) φ.val ψ.val),
      (mem_typeForms _ _ _ _).mpr
        ((((mem_typeForms _ _ _ _).mp φ.property).wedgeWith
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
          ((mem_typeForms _ _ _ _).mp ψ.property)).cast _)⟩)
    (fun _ _ _ ↦ Subtype.ext <| by simp [map_add])
    (fun c φ ψ ↦ Subtype.ext <| by
      simp only [Submodule.coe_smul, SmoothForm.wedgeWith_bilinearRestrictScalars_smul_left]
      -- Degree transport is independent of the scalar ring used to bundle it.
      exact (LinearEquiv.cast (R := ℂ) (M := fun n ↦ SmoothForm I M F₃ n)
        (by omega : (p + q) + (r + s) = (p + r) + (q + s))).map_smul c _)
    (fun _ _ _ ↦ Subtype.ext <| by simp [map_add])
    (fun c φ ψ ↦ Subtype.ext <| by
      simp only [Submodule.coe_smul, SmoothForm.wedgeWith_bilinearRestrictScalars_smul_right]
      -- Degree transport is independent of the scalar ring used to bundle it.
      exact (LinearEquiv.cast (R := ℂ) (M := fun n ↦ SmoothForm I M F₃ n)
        (by omega : (p + q) + (r + s) = (p + r) + (q + s))).map_smul c _)

/-- The type-form product is the usual paired wedge, transported across the total-degree
regrouping. -/
@[simp]
theorem coe_wedgeWithType (μ : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (p q r s : ℕ)
    (φ : J.typeForms (F := F₁) p q)
    (ψ : J.typeForms (F := F₂) r s) :
    (J.wedgeWithType μ p q r s φ ψ).val =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm I M F₃ n)
        (by omega : (p + q) + (r + s) = (p + r) + (q + s))
        (SmoothForm.wedgeWith (μ.bilinearRestrictScalars ℝ ℝ) φ.val ψ.val) := (rfl)

end SmoothAlmostComplexStructure

end TauCeti
