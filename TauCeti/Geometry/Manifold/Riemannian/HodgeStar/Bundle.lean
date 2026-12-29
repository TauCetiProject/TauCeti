/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.VectorValued
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Complex
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousAlternatingMap
import TauCeti.Topology.VectorBundle.ContinuousAlternatingMap

/-!
# The Hodge star of differential forms with values in a vector bundle

Let `M` be an oriented Riemannian manifold of dimension `m = k + l` and let `V → M` be a real
vector bundle. A `V`-valued `k`-form assigns to every point `x` a continuous alternating map
`T_x M [⋀^Fin k]→L[ℝ] V x`. Applying at every point the Hodge star of forms with values in a
topological vector space, `Orientation.valuedFormHodgeStar` of the tangent space, gives the
**Hodge star of `V`-valued forms** (`TauCeti.RoughBundleForm.hodgeStar`). It only acts on the
tangent arguments of a form: it is linear over functions, `⋆(f α) = f ⋆α`, and it commutes
with every fibrewise linear map of the coefficient bundles
(`TauCeti.RoughBundleForm.hodgeStar_compContinuousLinearMap`). No metric on `V` is needed.

For a `C^n` metric on a `C^(n+1)` manifold and a value bundle of finite rank, the star preserves
`C^n` regularity at each point (`TauCeti.RoughBundleForm.contMDiffAt_hodgeStar`), so it restricts
to a linear map of smooth `V`-valued forms (`TauCeti.SmoothBundleForm.hodgeStar`). The proof reads
a form in a trivialization of `V`: each coordinate of the trivialized values is a real form, whose
Hodge star is `C^n` (`TauCeti.RoughForm.contMDiffAt_hodgeStar`), and these coordinates commute
with the star.

The star squares to `(-1) ^ (k l)`, changes sign with the orientation, commutes with scalars acting
on the fibres, such as complex functions on a complex vector bundle, and is the Hodge star of real
forms for the trivial real line bundle and the complex-linear Hodge star of complex-valued forms
for the trivial complex line bundle. When `V` carries a fibre metric, it has the **wedge
characterization** `α ∧ ⋆β = ⟨α, β⟩ vol` for the wedge of `V`-valued forms paired by the metric of
`V`, where `⟨·, ·⟩` is the pointwise inner product `TauCeti.valuedFormInner` of `V`-valued forms
and `vol` the Riemannian volume form (`TauCeti.RoughBundleForm.pairedWedge_hodgeStar_apply`).

These are the bundle-valued counterparts of the Hodge star of real and complex-valued forms
(`TauCeti.SmoothForm.hodgeStar`, `TauCeti.SmoothForm.complexHodgeStar`). Composed with the
fibrewise Riesz map of a Hermitian bundle `W` onto its dual `W*`, they give the conjugate Hodge
star `Ω^k(W) → Ω^l(W*)` of the Hodge theory of `W`-valued Dolbeault forms, whose value at a point
is `Orientation.dualBarHodgeStar`.

## Main definitions

* `TauCeti.RoughBundleForm.hodgeStar o hkl`: the Hodge star of rough `V`-valued `k`-forms.
* `TauCeti.SmoothBundleForm.hodgeStar o hkl`: the Hodge star of smooth `V`-valued `k`-forms.

## Main results

* `TauCeti.RoughBundleForm.contMDiffAt_hodgeStar`, `TauCeti.IsSmoothBundleForm.hodgeStar`: the
  Hodge star preserves `C^n` regularity of forms with values in a bundle of finite rank.
* `TauCeti.RoughBundleForm.hodgeStar_hodgeStar`, `TauCeti.SmoothBundleForm.hodgeStar_hodgeStar`:
  `⋆⋆α = (-1) ^ (k l) α`.
* `TauCeti.RoughBundleForm.hodgeStar_compContinuousLinearMap`: `⋆(L ∘ α) = L ∘ ⋆α` for a fibrewise
  linear map `L` of the coefficients.
* `TauCeti.RoughBundleForm.hodgeStar_fun_smul`: `⋆(f α) = f ⋆α` for functions with values in
  scalars acting on the fibres.
* `TauCeti.RoughBundleForm.hodgeStar_eq_roughFormHodgeStar`,
  `TauCeti.SmoothBundleForm.hodgeStar_eq_smoothFormHodgeStar`,
  `TauCeti.SmoothBundleForm.hodgeStar_eq_complexHodgeStar`: for the trivial real and complex line
  bundles it is the Hodge star of real and of complex-valued forms.
* `TauCeti.RoughBundleForm.pairedWedge_hodgeStar_apply`: `α ∧ ⋆β = ⟨α, β⟩ vol` for the wedge
  paired by a fibre metric.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI (Hodge theory, the
  Hodge star of forms with values in a Hermitian vector bundle).
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), Chapter 6.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  {m k l : ℕ}

namespace RoughBundleForm

/-! ### The Hodge star of rough bundle-valued forms -/

variable (V) in
/-- The **Hodge star of rough `V`-valued forms** on an oriented Riemannian manifold of dimension
`m = k + l`: at each point, the Hodge star `Orientation.valuedFormHodgeStar` of the tangent space,
for the metric and the orientation, applied to forms with values in the fibre of `V`. -/
def hodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    RoughBundleForm I M V k →ₗ[ℝ] RoughBundleForm I M V l :=
  LinearMap.pi fun x ↦
    letI := o.fact_finrank_tangentSpace x
    ((o.orientationAt x).valuedFormHodgeStar
      (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)).toLinearMap ∘ₗ LinearMap.proj x

/-- The Hodge star of a bundle-valued form at a point is the Hodge star of the tangent space. -/
@[simp]
theorem hodgeStar_apply (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (φ : RoughBundleForm I M V k) (x : M) :
    hodgeStar V o hkl φ x =
      (letI := o.fact_finrank_tangentSpace x
       (o.orientationAt x).valuedFormHodgeStar
         (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) (φ x)) :=
  (rfl)

/-- **The square of the Hodge star of bundle-valued forms**: `⋆⋆α = (-1) ^ (k l) α`. -/
theorem hodgeStar_hodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) (α : RoughBundleForm I M V k) :
    hodgeStar V o hlk (hodgeStar V o hkl α) = (-1 : ℝ) ^ (k * l) • α := by
  funext x
  let := o.fact_finrank_tangentSpace x
  rw [hodgeStar_apply, hodgeStar_apply, Orientation.valuedFormHodgeStar_valuedFormHodgeStar,
    Pi.smul_apply]

/-- Reversing the orientation negates the Hodge star of bundle-valued forms. -/
@[simp]
theorem hodgeStar_neg_orientation (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α : RoughBundleForm I M V k) : hodgeStar V (-o) hkl α = -hodgeStar V o hkl α := by
  funext x
  let := o.fact_finrank_tangentSpace x
  -- Both sides are compared through the linear maps they induce on `⋀ˡ T_x M`.
  apply (exteriorPower.continuousAlternatingMapLinearEquiv ℝ (TangentSpace I x) l (V x)).injective
  simp [Manifold.Orientation.orientationAt_neg]

/-- **The Hodge star commutes with fibrewise linear maps of the coefficients**: for continuous
linear maps `L x : V x →L[ℝ] W x`, `⋆(L ∘ α) = L ∘ ⋆α`. -/
theorem hodgeStar_compContinuousLinearMap {W : M → Type*} [∀ x, AddCommGroup (W x)]
    [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
    [∀ x, ContinuousSMul ℝ (W x)] (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (L : ∀ x, V x →L[ℝ] W x) (α : RoughBundleForm I M V k) :
    hodgeStar W o hkl (fun x ↦ (L x).compContinuousAlternatingMap (α x)) =
      fun x ↦ (L x).compContinuousAlternatingMap (hodgeStar V o hkl α x) := by
  funext x
  let := o.fact_finrank_tangentSpace x
  rw [hodgeStar_apply, hodgeStar_apply,
    Orientation.valuedFormHodgeStar_compContinuousAlternatingMap]

/-- **The Hodge star of bundle-valued forms is linear over functions**: `⋆(f α) = f ⋆α` for a
function `f` with values in scalars acting on the fibres, such as real functions, or complex
functions on a complex vector bundle. -/
theorem hodgeStar_fun_smul {S : Type*} [Monoid S] [∀ x, DistribMulAction S (V x)]
    [∀ x, ContinuousConstSMul S (V x)] [∀ x, SMulCommClass ℝ S (V x)]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (f : M → S)
    (α : RoughBundleForm I M V k) :
    hodgeStar V o hkl (fun y ↦ f y • α y) = fun y ↦ f y • hodgeStar V o hkl α y := by
  funext x
  let := o.fact_finrank_tangentSpace x
  rw [hodgeStar_apply, hodgeStar_apply, Orientation.valuedFormHodgeStar_smul]

/-- For the trivial line bundle, the Hodge star of bundle-valued forms is the Hodge star of real
forms. -/
@[simp]
theorem hodgeStar_eq_roughFormHodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α : RoughForm I M ℝ k) :
    hodgeStar (Bundle.Trivial M ℝ) o hkl α = RoughForm.hodgeStar o hkl α := by
  funext x
  let := o.fact_finrank_tangentSpace x
  rw [hodgeStar_apply, RoughForm.hodgeStar_apply]
  exact (o.orientationAt x).valuedFormHodgeStar_eq_formHodgeStar _ (α x)

/-! ### Regularity -/

section Smooth

variable [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [FiniteDimensional ℝ F] {n : WithTop ℕ∞} [IsManifold I (n + 1) M]
  [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ F]
  [IsManifold I (n + 1) M] in
/-- A real rough form is `C^n` at `x` as an alternating-bundle section exactly when its values on
the frames `e.symmL y ∘ w` of the tangent trivialization `e` at `x` are `C^n` at `x`. -/
private theorem contMDiffAt_roughForm_iff {j : ℕ} {ψ : RoughForm I M ℝ j} {x : M} :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin j]→L[ℝ] ℝ)) n
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin j]→L[ℝ] ℝ) y (ψ y)) x ↔
      ∀ w : Fin j → E, ContMDiffAt I 𝓘(ℝ) n
        (fun y ↦ ψ y ((trivializationAt E (TangentSpace I) x).symmL ℝ y ∘ w)) x := by
  simp only [contMDiffAt_section_iff,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd,
    contMDiffAt_continuousAlternatingMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]

/-- **Local regularity of the Hodge star of bundle-valued forms**: if a rough `V`-valued `k`-form
is `C^n` as an alternating-bundle section at `x`, then so is its Hodge star, for a `C^n` metric
on a `C^(n+1)` manifold and a value bundle of finite rank. -/
theorem contMDiffAt_hodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    {φ : RoughBundleForm I M V k} {x : M}
    (hφ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin l]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin l]→L[ℝ] F) y (hodgeStar V o hkl φ y)) x := by
  simp only [contMDiffAt_section_iff, FiberBundle.trivializationAt_continuousAlternatingMap_apply,
    ContinuousAlternatingMap.inCoordinates, contMDiffAt_continuousAlternatingMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply] at hφ ⊢
  intro v
  set eV := trivializationAt F V x
  set eT := trivializationAt E (TangentSpace I) x
  -- The coordinates of the values of `φ`, in a basis of `F`, are real forms `ψ j`.
  let b := Module.finBasis ℝ F
  let ℓ (j : Fin (finrank ℝ F)) : F →L[ℝ] ℝ :=
    ContinuousLinearMap.proj j ∘L b.equivFunL.toContinuousLinearMap
  let L (j : Fin (finrank ℝ F)) (y : M) : V y →L[ℝ] ℝ := ℓ j ∘L eV.continuousLinearMapAt ℝ y
  let ψ (j : Fin (finrank ℝ F)) : RoughForm I M ℝ k :=
    fun y ↦ (L j y).compContinuousAlternatingMap (φ y)
  have hψ (j : Fin (finrank ℝ F)) : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) y (ψ j y)) x :=
    contMDiffAt_roughForm_iff.2 fun w ↦ (ℓ j).contMDiff.contMDiffAt.comp x (hφ w)
  -- The Hodge stars of these real forms are `C^n`, and they are the coordinates of `⋆φ`.
  have hstar (j : Fin (finrank ℝ F)) :=
    contMDiffAt_roughForm_iff.1 (RoughForm.contMDiffAt_hodgeStar o hkl (hψ j))
  have hcoord (j : Fin (finrank ℝ F)) (y : M) : RoughForm.hodgeStar o hkl (ψ j) y =
      (L j y).compContinuousAlternatingMap (hodgeStar V o hkl φ y) := by
    rw [← hodgeStar_eq_roughFormHodgeStar]
    exact congr_fun (hodgeStar_compContinuousLinearMap (W := Bundle.Trivial M ℝ) o hkl (L j) φ) y
  have hg : (fun y ↦ eV.continuousLinearMapAt ℝ y (hodgeStar V o hkl φ y (eT.symmL ℝ y ∘ v))) =
      fun y ↦ b.equivFunL.symm fun j ↦ RoughForm.hodgeStar o hkl (ψ j) y (eT.symmL ℝ y ∘ v) := by
    funext y
    simp [hcoord, L, ℓ]
  rw [hg]
  exact b.equivFunL.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp x
    (contMDiffAt_pi_module_iff.2 fun j ↦ hstar j v)

end Smooth

/-! ### The wedge characterization for a fibre metric -/

section Metric

variable {W : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]

/-- **The wedge characterization of the Hodge star of bundle-valued forms**: for a fibre metric on
`W`, `α ∧ ⋆β = ⟨α, β⟩ vol` at every point, where the wedge pairs the coefficients by the metric,
`⟨·, ·⟩` is the pointwise inner product `TauCeti.valuedFormInner` of `W`-valued forms, and `vol`
is the Riemannian volume form, read in degree `k + l = m`. -/
theorem pairedWedge_hodgeStar_apply (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α β : RoughBundleForm I M W k) (x : M) (v : Fin (k + l) → TangentSpace I x) :
    ContinuousAlternatingMap.pairedWedge (innerSL ℝ) (innerSL ℝ).continuous₂ (α x)
        (hodgeStar W o hkl β x) v =
      valuedFormInner (TangentSpace I x) (W x) k (α x) (β x) *
        riemannianVolumeForm o x (v ∘ finCongr hkl.symm) := by
  let := o.fact_finrank_tangentSpace x
  let c := stdOrthonormalBasis ℝ (⋀[ℝ]^k (TangentSpace I x))
  rw [hodgeStar_apply, Orientation.pairedWedge_valuedFormHodgeStar_apply _ _ _ _ c,
    valuedFormInner_apply, LinearMap.BilinForm.vectorFormInner_eq_sum c,
    riemannianVolumeForm_apply, smul_eq_mul, mul_comm]
  rfl

end Metric

end RoughBundleForm

section Smooth

variable [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [FiniteDimensional ℝ F]

/-- **The Hodge star of a `C^n` bundle-valued form is `C^n`**, for a `C^n` metric on a `C^(n+1)`
manifold and a value bundle of finite rank. -/
theorem IsSmoothBundleForm.hodgeStar {n : WithTop ℕ∞} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) {φ : RoughBundleForm I M V k}
    (hφ : IsSmoothBundleForm I F V n φ) :
    IsSmoothBundleForm I F V n (RoughBundleForm.hodgeStar V o hkl φ) :=
  (isSmoothBundleForm_def n _).2 fun x ↦
    RoughBundleForm.contMDiffAt_hodgeStar o hkl ((isSmoothBundleForm_def n φ).1 hφ x)

namespace SmoothBundleForm

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **Hodge star of smooth `V`-valued forms** on an oriented manifold of dimension `m = k + l`
with a smooth Riemannian metric, for a value bundle `V` of finite rank. -/
def hodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    SmoothBundleForm I F V k →ₗ[ℝ] SmoothBundleForm I F V l :=
  haveI : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  (RoughBundleForm.hodgeStar V o hkl).restrict fun _ hφ ↦
    mem_smoothBundleForms.2 ((mem_smoothBundleForms.1 hφ).hodgeStar o hkl)

/-- The rough form underlying the Hodge star of a smooth bundle-valued form. -/
@[simp]
theorem coe_hodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (φ : SmoothBundleForm I F V k) :
    (hodgeStar o hkl φ : RoughBundleForm I M V l) = RoughBundleForm.hodgeStar V o hkl φ :=
  (rfl)

/-- **The square of the Hodge star of smooth bundle-valued forms**: `⋆⋆α = (-1) ^ (k l) α`. -/
theorem hodgeStar_hodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) (φ : SmoothBundleForm I F V k) :
    hodgeStar o hlk (hodgeStar o hkl φ) = (-1 : ℝ) ^ (k * l) • φ :=
  Subtype.ext (RoughBundleForm.hodgeStar_hodgeStar o hkl hlk φ.val)

/-- Reversing the orientation negates the Hodge star of smooth bundle-valued forms. -/
@[simp]
theorem hodgeStar_neg_orientation (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (φ : SmoothBundleForm I F V k) : hodgeStar (-o) hkl φ = -hodgeStar o hkl φ :=
  Subtype.ext (RoughBundleForm.hodgeStar_neg_orientation o hkl φ.val)

/-- For the trivial line bundle, the Hodge star of smooth bundle-valued forms is the Hodge star of
smooth real forms. -/
@[simp]
theorem hodgeStar_eq_smoothFormHodgeStar (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (φ : SmoothForm I M ℝ k) :
    hodgeStar (F := ℝ) (V := Bundle.Trivial M ℝ) o hkl φ = SmoothForm.hodgeStar o hkl φ :=
  Subtype.ext ((RoughBundleForm.hodgeStar_eq_roughFormHodgeStar o hkl φ.val).trans
    (SmoothForm.coe_hodgeStar o hkl φ).symm)

/-- For the trivial complex line bundle, the Hodge star of smooth bundle-valued forms is the
complex-linear Hodge star of complex-valued forms. -/
theorem hodgeStar_eq_complexHodgeStar (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (φ : SmoothForm I M ℂ k) :
    hodgeStar (F := ℂ) (V := Bundle.Trivial M ℂ) o hkl φ = SmoothForm.complexHodgeStar o hkl φ := by
  refine Subtype.ext (funext fun x ↦ ?_)
  let := o.fact_finrank_tangentSpace x
  rw [coe_hodgeStar, RoughBundleForm.hodgeStar_apply, SmoothForm.complexHodgeStar_val_apply,
    Orientation.valuedFormHodgeStar_eq_complexFormHodgeStar]

end SmoothBundleForm

end Smooth

end TauCeti
