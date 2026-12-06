/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Composition.Clean
public import TauCeti.Geometry.Symplectic.Lagrangian.Composition.Transverse
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.ModelSpace
public import TauCeti.Geometry.Manifold.Instances.PUnit
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Examples: excess and transverse composition through `T*ℝ`

A Lagrangian correspondence from the point to `T*ℝ` is a Lagrangian embedding into
`pt × T*ℝ`, and one from `T*ℝ` to the point is a Lagrangian embedding into `T*ℝ × pt`. This file
composes two such pairs and compares them with the two composition theorems of Tau Ceti, the
transverse one
(`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianImmersion.relComp_transverseFiberProduct`) and
the clean one (`TauCeti.IsCleanComposite.isLagrangianEmbedding`). In the coordinates `(q, p)`
of `T*ℝ` given by `TauCeti.CotangentBundle.lineDiffeomorph`, the curves are the zero section
`{p = 0}` (`zeroSectionLine`, the bundle zero section by `zeroSectionLine_eq_zeroSection`) and the
cotangent fibre `{q = 0}` (`fibreLine`). Unqualified names
below are in `TauCeti.Examples.CotangentExcess`.

* **Both curves are Lagrangian correspondences.** Every embedded curve in the two-dimensional
  symplectic manifold `pt × T*ℝ`, or `T*ℝ × pt`, is Lagrangian, so `{p = 0}` read from the point
  (`zeroSectionIn`), and `{p = 0}` and `{q = 0}` read to the point (`zeroSectionOut`, `fibreOut`)
  are Lagrangian embeddings for the twisted product forms
  (`isLagrangianEmbedding_zeroSectionIn`, `isLagrangianEmbedding_zeroSectionOut`,
  `isLagrangianEmbedding_fibreOut`).
* **Excess.** The composite of `{p = 0}` with itself has the fibre product
  `{(x, y) | (x, 0) = (y, 0)}`, the diagonal of `ℝ × ℝ`
  (`setOf_zeroSectionIn_zeroSectionOut_eq_range`), which is one-dimensional instead of the
  expected dimension `1 + 1 - 2 = 0`. The two curves are not transverse: their tangent lines in
  `T*ℝ` agree, so they do not span the tangent plane (`range_mfderiv_zeroSectionLine_sup_ne_top`),
  and the transverse composition theorem does not apply. The composition is clean: the diagonal,
  parametrized by `ℝ`, maps onto the linear fibre products, and every tangent vector of it is an
  excess direction, killed by the differential of the composite map to `pt × pt`. Its quotient by
  the excess directions is the point, so these data form a clean composite whose reduced composite
  is the point (`isCleanComposite_zeroSectionIn_zeroSectionOut`), and the clean composition
  theorem makes the reduced composite a Lagrangian embedding of the point into `pt × pt`
  (`isLagrangianEmbedding_const_punit`).
* **Transversality.** The composite of `{p = 0}` with `{q = 0}` has the fibre product
  `{(0, 0)}` (`setOf_zeroSectionIn_fibreOut_eq_singleton`), and the tangent lines of the two curves
  span the tangent plane of `T*ℝ` (`range_mfderiv_zeroSectionLine_sup_range_mfderiv_fibreLine`), so
  the transverse composition theorem applies: on the zero-dimensional transverse fibre product the
  composite is a Lagrangian immersion (`isLagrangianImmersion_relComp_zeroSectionIn_fibreOut`).

The point carries the zero two-form, which is nondegenerate because its tangent spaces are zero
(`isNondegenerate_zero_punit`).

## References

* A. Weinstein, *Symplectic categories*, Portugaliae Mathematica 67 (2010), 261–278
  (clean composition of canonical relations).
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.4.
-/

public section

noncomputable section

open Bundle Function Module TauCeti TauCeti.CotangentBundle
open scoped Manifold ContDiff

namespace TauCeti.Examples.CotangentExcess

/-! ### The point and the cotangent line -/

/-- The zero two-form on the point is nondegenerate, since its tangent spaces are zero. -/
theorem isNondegenerate_zero_punit :
    (0 : SmoothTwoForm 𝓘(ℝ, PUnit.{1}) PUnit.{1}).IsNondegenerate :=
  SmoothTwoForm.isNondegenerate_iff_separatingLeft.2 fun _ v _ ↦
    Subsingleton.elim (α := PUnit.{1}) v 0

/-- The canonical symplectic form of `T*ℝ` is nondegenerate. -/
theorem isNondegenerate_symplecticForm_line : (symplecticForm 𝓘(ℝ) ℝ).IsNondegenerate :=
  isSymplectic_symplecticForm.isNondegenerate

/-- The zero section `{p = 0}` of `T*ℝ`, parametrized by `q ↦ (q, 0)`. -/
def zeroSectionLine (q : ℝ) : CotangentBundle 𝓘(ℝ) ℝ :=
  (lineDiffeomorph ℝ).symm (q, 0)

/-- The cotangent fibre `{q = 0}` of `T*ℝ` over `0`, parametrized by `p ↦ (0, p)`. -/
def fibreLine (p : ℝ) : CotangentBundle 𝓘(ℝ) ℝ :=
  (lineDiffeomorph ℝ).symm (0, p)

/-- The zero section has coordinates `(q, 0)`. -/
theorem lineDiffeomorph_zeroSectionLine (q : ℝ) :
    lineDiffeomorph ℝ (zeroSectionLine q) = (q, 0) :=
  (lineDiffeomorph ℝ).apply_symm_apply _

/-- The cotangent fibre has coordinates `(0, p)`. -/
theorem lineDiffeomorph_fibreLine (p : ℝ) : lineDiffeomorph ℝ (fibreLine p) = (0, p) :=
  (lineDiffeomorph ℝ).apply_symm_apply _

/-- The curve `zeroSectionLine` is the zero section of the cotangent bundle of `ℝ`, written in the
coordinates `(q, p)`. -/
theorem zeroSectionLine_eq_zeroSection :
    zeroSectionLine = zeroSection (ℝ →L[ℝ] ℝ) (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x →L[ℝ] ℝ) :=
  funext fun q ↦ by
    simp only [zeroSectionLine, lineDiffeomorph_symm_apply,
      ContinuousLinearMap.toSpanSingleton_zero, zeroSection]
    -- The two zeros are the zero covector, read in `ℝ*` and in `T_q ℝ →L[ℝ] ℝ`, which is `ℝ*`.
    rfl

theorem contMDiff_zeroSectionLine :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞ zeroSectionLine :=
  (lineDiffeomorph ℝ).symm.contMDiff.comp
    (ContinuousLinearMap.inl ℝ ℝ ℝ).contDiff.contMDiff

theorem contMDiff_fibreLine : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞ fibreLine :=
  (lineDiffeomorph ℝ).symm.contMDiff.comp
    (ContinuousLinearMap.inr ℝ ℝ ℝ).contDiff.contMDiff

/-- The differential of a curve in `T*ℝ`, read through `lineDiffeomorph`, is the derivative of the
curve of coordinates. -/
private theorem mfderiv_lineDiffeomorph_comp {γ : ℝ → CotangentBundle 𝓘(ℝ) ℝ}
    (hγ : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞ γ) (t u : ℝ) :
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ × ℝ) (lineDiffeomorph ℝ) (γ t)
        (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) γ t u) =
      mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (lineDiffeomorph ℝ ∘ γ) t u :=
  (mfderiv_comp_apply t ((lineDiffeomorph ℝ).mdifferentiable (by simp) _)
    (hγ.mdifferentiable (by simp) t) u).symm

/-- In the coordinates `T_z(T*ℝ) = ℝ × ℝ*`, the zero section has velocity `(u, 0)`. -/
theorem mfderiv_zeroSectionLine_apply (q u : ℝ) :
    mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) zeroSectionLine q u =
      ((u, 0) : ℝ × (ℝ →L[ℝ] ℝ)) := by
  have h := (mfderiv_lineDiffeomorph_apply ℝ (zeroSectionLine q)
    (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) zeroSectionLine q u)).symm.trans
      (mfderiv_lineDiffeomorph_comp contMDiff_zeroSectionLine q u)
  have hc : (lineDiffeomorph ℝ ∘ zeroSectionLine) = ContinuousLinearMap.inl ℝ ℝ ℝ :=
    funext lineDiffeomorph_zeroSectionLine
  rw [hc, ContinuousLinearMap.mfderiv_eq] at h
  obtain ⟨h₁, h₂⟩ :=
    Prod.mk.inj (h.trans (by simp : ContinuousLinearMap.inl ℝ ℝ ℝ u = (u, 0)))
  exact Prod.ext h₁ (ContinuousLinearMap.ext_ring (by simpa using h₂))

/-- In the coordinates `(q, p)` of `T*ℝ`, the cotangent fibre has velocity `(0, u)`: the base
component of its velocity vanishes and the fibre component takes the value `u` on `1`. -/
theorem mfderiv_fibreLine_apply (p u : ℝ) :
    (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) fibreLine p u).1 = 0 ∧
      (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) fibreLine p u).2 1 = u := by
  have h := (mfderiv_lineDiffeomorph_apply ℝ (fibreLine p)
    (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) fibreLine p u)).symm.trans
      (mfderiv_lineDiffeomorph_comp contMDiff_fibreLine p u)
  have hc : (lineDiffeomorph ℝ ∘ fibreLine) = ContinuousLinearMap.inr ℝ ℝ ℝ :=
    funext lineDiffeomorph_fibreLine
  rw [hc, ContinuousLinearMap.mfderiv_eq] at h
  exact Prod.mk.inj (h.trans (by simp : ContinuousLinearMap.inr ℝ ℝ ℝ u = (0, u)))

/-- The zero section is parametrized injectively. -/
theorem injective_zeroSectionLine : Injective zeroSectionLine := fun _ _ h ↦
  (Prod.mk.inj ((lineDiffeomorph ℝ).symm.injective h)).1

/-- The cotangent fibre is parametrized injectively. -/
theorem injective_fibreLine : Injective fibreLine := fun _ _ h ↦
  (Prod.mk.inj ((lineDiffeomorph ℝ).symm.injective h)).2

theorem isEmbedding_zeroSectionLine : Topology.IsEmbedding zeroSectionLine :=
  (lineDiffeomorph ℝ).symm.toHomeomorph.isEmbedding.comp
    (isEmbedding_prodMkLeft (0 : ℝ))

theorem isEmbedding_fibreLine : Topology.IsEmbedding fibreLine :=
  (lineDiffeomorph ℝ).symm.toHomeomorph.isEmbedding.comp
    (isEmbedding_prodMkRight (0 : ℝ))

/-! ### The correspondences -/

/-- The zero section `{p = 0}` as a correspondence from the point to `T*ℝ`. -/
def zeroSectionIn (q : ℝ) : PUnit.{1} × CotangentBundle 𝓘(ℝ) ℝ :=
  (PUnit.unit, zeroSectionLine q)

/-- The zero section `{p = 0}` as a correspondence from `T*ℝ` to the point. -/
def zeroSectionOut (q : ℝ) : CotangentBundle 𝓘(ℝ) ℝ × PUnit.{1} :=
  (zeroSectionLine q, PUnit.unit)

/-- The cotangent fibre `{q = 0}` as a correspondence from `T*ℝ` to the point. -/
def fibreOut (p : ℝ) : CotangentBundle 𝓘(ℝ) ℝ × PUnit.{1} :=
  (fibreLine p, PUnit.unit)

theorem contMDiff_zeroSectionIn :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ, PUnit.{1}).prod (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))) ∞ zeroSectionIn :=
  contMDiff_const.prodMk contMDiff_zeroSectionLine

theorem contMDiff_zeroSectionOut :
    ContMDiff 𝓘(ℝ) ((𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)).prod 𝓘(ℝ, PUnit.{1})) ∞ zeroSectionOut :=
  contMDiff_zeroSectionLine.prodMk contMDiff_const

theorem contMDiff_fibreOut :
    ContMDiff 𝓘(ℝ) ((𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)).prod 𝓘(ℝ, PUnit.{1})) ∞ fibreOut :=
  contMDiff_fibreLine.prodMk contMDiff_const

/-- The model space of `pt × T*ℝ` is two-dimensional. -/
private theorem finrank_punit_prod : finrank ℝ (PUnit.{1} × (ℝ × (ℝ →L[ℝ] ℝ))) = 2 := by
  rw [finrank_prod, finrank_prod,
    ← (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toLinearEquiv.finrank_eq]
  simp [finrank_zero_of_subsingleton (M := PUnit.{1})]

/-- The model space of `T*ℝ × pt` is two-dimensional. -/
private theorem finrank_prod_punit : finrank ℝ ((ℝ × (ℝ →L[ℝ] ℝ)) × PUnit.{1}) = 2 := by
  rw [finrank_prod, finrank_prod,
    ← (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toLinearEquiv.finrank_eq]
  simp [finrank_zero_of_subsingleton (M := PUnit.{1})]

/-- An embedded curve in `pt × T*ℝ` with injective velocity is a Lagrangian embedding for the
twisted product form. -/
private theorem isLagrangianEmbedding_in {γ : ℝ → CotangentBundle 𝓘(ℝ) ℝ}
    (hγ : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞ γ)
    (hinj : ∀ t, Injective (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) γ t))
    (hemb : Topology.IsEmbedding γ) :
    (isNondegenerate_zero_punit.twistedProd
      isNondegenerate_symplecticForm_line).IsLagrangianEmbedding
        𝓘(ℝ) (fun t ↦ ((PUnit.unit : PUnit.{1}), γ t)) := by
  have hf : ContMDiff 𝓘(ℝ) (𝓘(ℝ, PUnit.{1}).prod (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))) ∞
      (fun t ↦ ((PUnit.unit : PUnit.{1}), γ t)) :=
    contMDiff_const.prodMk hγ
  have hdf : ∀ t, Injective (mfderiv 𝓘(ℝ) (𝓘(ℝ, PUnit.{1}).prod (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)))
      (fun t ↦ ((PUnit.unit : PUnit.{1}), γ t)) t) := fun t u v huv ↦ by
    apply hinj t
    exact ((hf.mdifferentiable (by simp) t).mfderiv_snd_apply u).trans
      ((congrArg Prod.snd huv).trans ((hf.mdifferentiable (by simp) t).mfderiv_snd_apply v).symm)
  refine ⟨hf.isImmersion_of_injective_mfderiv (by simp) hdf,
    (Topology.IsEmbedding.of_comp (continuous_const.prodMk hemb.continuous) continuous_snd
      hemb), ?_⟩
  -- Every curve is isotropic, and a curve is half-dimensional in the plane `pt × T*ℝ`.
  refine (SmoothTwoForm.IsNondegenerate.isIsotropicMap_of_finrank_le_one
    (by simp)).isLagrangianMap_of_finrank hdf ?_
  rw [finrank_punit_prod]
  simp

/-- An embedded curve in `T*ℝ × pt` with injective velocity is a Lagrangian embedding for the
twisted product form. -/
private theorem isLagrangianEmbedding_out {γ : ℝ → CotangentBundle 𝓘(ℝ) ℝ}
    (hγ : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞ γ)
    (hinj : ∀ t, Injective (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) γ t))
    (hemb : Topology.IsEmbedding γ) :
    (isNondegenerate_symplecticForm_line.twistedProd
      isNondegenerate_zero_punit).IsLagrangianEmbedding
        𝓘(ℝ) (fun t ↦ (γ t, (PUnit.unit : PUnit.{1}))) := by
  have hf : ContMDiff 𝓘(ℝ) ((𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)).prod 𝓘(ℝ, PUnit.{1})) ∞
      (fun t ↦ (γ t, (PUnit.unit : PUnit.{1}))) :=
    hγ.prodMk contMDiff_const
  have hdf : ∀ t, Injective (mfderiv 𝓘(ℝ) ((𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)).prod 𝓘(ℝ, PUnit.{1}))
      (fun t ↦ (γ t, (PUnit.unit : PUnit.{1}))) t) := fun t u v huv ↦ by
    apply hinj t
    exact ((hf.mdifferentiable (by simp) t).mfderiv_fst_apply u).trans
      ((congrArg Prod.fst huv).trans ((hf.mdifferentiable (by simp) t).mfderiv_fst_apply v).symm)
  refine ⟨hf.isImmersion_of_injective_mfderiv (by simp) hdf,
    (Topology.IsEmbedding.of_comp (hemb.continuous.prodMk continuous_const) continuous_fst
      hemb), ?_⟩
  -- Every curve is isotropic, and a curve is half-dimensional in the plane `T*ℝ × pt`.
  refine (SmoothTwoForm.IsNondegenerate.isIsotropicMap_of_finrank_le_one
    (by simp)).isLagrangianMap_of_finrank hdf ?_
  rw [finrank_prod_punit]
  simp

/-- The zero section has injective differential. -/
theorem injective_mfderiv_zeroSectionLine (q : ℝ) :
    Injective (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) zeroSectionLine q) := fun u v h ↦
  congrArg Prod.fst ((mfderiv_zeroSectionLine_apply q u).symm.trans
    (h.trans (mfderiv_zeroSectionLine_apply q v)))

/-- The cotangent fibre has injective differential. -/
theorem injective_mfderiv_fibreLine (p : ℝ) :
    Injective (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) fibreLine p) := fun u v h ↦ by
  rw [← (mfderiv_fibreLine_apply p u).2, ← (mfderiv_fibreLine_apply p v).2, h]

/-- **The zero section is a correspondence from the point to `T*ℝ`.** -/
theorem isLagrangianEmbedding_zeroSectionIn :
    (isNondegenerate_zero_punit.twistedProd
      isNondegenerate_symplecticForm_line).IsLagrangianEmbedding 𝓘(ℝ) zeroSectionIn :=
  isLagrangianEmbedding_in contMDiff_zeroSectionLine injective_mfderiv_zeroSectionLine
    isEmbedding_zeroSectionLine

/-- **The zero section is a correspondence from `T*ℝ` to the point.** -/
theorem isLagrangianEmbedding_zeroSectionOut :
    (isNondegenerate_symplecticForm_line.twistedProd
      isNondegenerate_zero_punit).IsLagrangianEmbedding 𝓘(ℝ) zeroSectionOut :=
  isLagrangianEmbedding_out contMDiff_zeroSectionLine injective_mfderiv_zeroSectionLine
    isEmbedding_zeroSectionLine

/-- **The cotangent fibre is a correspondence from `T*ℝ` to the point.** -/
theorem isLagrangianEmbedding_fibreOut :
    (isNondegenerate_symplecticForm_line.twistedProd
      isNondegenerate_zero_punit).IsLagrangianEmbedding 𝓘(ℝ) fibreOut :=
  isLagrangianEmbedding_out contMDiff_fibreLine injective_mfderiv_fibreLine isEmbedding_fibreLine

/-! ### Excess: the zero section composed with itself -/

/-- The fibre product of `{p = 0}` with itself is the diagonal of `ℝ × ℝ`, one-dimensional
instead of the expected dimension `1 + 1 - 2 = 0`. -/
theorem setOf_zeroSectionIn_zeroSectionOut_eq_range :
    {p : ℝ × ℝ | (zeroSectionIn p.1).2 = (zeroSectionOut p.2).1} = Set.range fun x ↦ (x, x) := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.mk.injEq, zeroSectionIn, zeroSectionOut]
  exact ⟨fun h ↦ ⟨x, rfl, injective_zeroSectionLine h⟩, fun ⟨z, hx, hy⟩ ↦ by rw [← hx, ← hy]⟩

/-- **The zero section is not transverse to itself.** At every point, the tangent lines of the two
copies of `{p = 0}` coincide, so they do not span the tangent plane of `T*ℝ`: the transverse
composition theorem does not apply. -/
theorem range_mfderiv_zeroSectionLine_sup_ne_top (q : ℝ) :
    (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) zeroSectionLine q).range ⊔
      (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) zeroSectionLine q).range ≠ ⊤ := by
  rw [sup_idem]
  intro h
  -- The vertical vector `(0, 1)` of the model space `ℝ × ℝ*` of `T_z(T*ℝ)`, written there as a
  -- tangent vector at the point of the zero section, is not a velocity of the zero section.
  obtain ⟨u, hu⟩ : (show TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (zeroSectionLine q) from
      (0, ContinuousLinearMap.toSpanSingleton ℝ 1)) ∈
      (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) zeroSectionLine q).range := h ▸ Submodule.mem_top
  simpa [ContinuousLinearMap.toSpanSingleton_apply] using
    congrArg (fun φ : ℝ × (ℝ →L[ℝ] ℝ) ↦ φ.2 1) ((mfderiv_zeroSectionLine_apply q u).symm.trans hu)

/-- **The excess composite of `{p = 0}` with itself is clean.** The diagonal, parametrized by
`ℝ`, maps onto the linear fibre products of the tangent lines, every one of its tangent vectors is
an excess direction, and its quotient by the excess directions is the point. So the composite
`pt ⇝ pt` is the point, reached through the excess quotient `ℝ → pt`. -/
theorem isCleanComposite_zeroSectionIn_zeroSectionOut :
    IsCleanComposite 𝓘(ℝ, PUnit.{1}) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, PUnit.{1}) 𝓘(ℝ) 𝓘(ℝ)
      𝓘(ℝ) 𝓘(ℝ, PUnit.{1}) zeroSectionIn zeroSectionOut id id (fun _ ↦ PUnit.unit)
      (fun _ ↦ (PUnit.unit, PUnit.unit)) where
  contMDiff_left := contMDiff_id
  contMDiff_right := contMDiff_id
  snd_eq_fst _ := rfl
  exists_mfderiv_eq c u w huw := by
    refine ⟨u, by rw [mfderiv_id]; rfl, ?_⟩
    rw [mfderiv_id, ContinuousLinearMap.id_apply]
    refine injective_mfderiv_zeroSectionLine c ?_
    exact ((contMDiff_zeroSectionIn.mdifferentiable (by simp) c).mfderiv_snd_apply u).trans
      (huw.trans ((contMDiff_zeroSectionOut.mdifferentiable (by simp) c).mfderiv_fst_apply w).symm)
  isSubmersion := Manifold.isSubmersion_punit _
  surjective _ := ⟨0, rfl⟩
  comp_eq := funext fun _ ↦ rfl
  mfderiv_eq_zero_iff _ _ := iff_of_true (Subsingleton.elim (α := PUnit.{1}) _ _)
    ⟨Subsingleton.elim (α := PUnit.{1}) _ _, Subsingleton.elim (α := PUnit.{1}) _ _⟩

/-- **The reduced excess composite is a correspondence.** By the clean composition theorem, the
composite of `{p = 0}` with itself, reduced by its excess directions, is a Lagrangian embedding of
the point into `pt × pt`. -/
theorem isLagrangianEmbedding_const_punit :
    (isNondegenerate_zero_punit.twistedProd isNondegenerate_zero_punit).IsLagrangianEmbedding
      𝓘(ℝ, PUnit.{1}) (fun _ : PUnit.{1} ↦ ((PUnit.unit : PUnit.{1}), (PUnit.unit : PUnit.{1}))) :=
  isCleanComposite_zeroSectionIn_zeroSectionOut.isLagrangianEmbedding
    (hσ₁ := isNondegenerate_zero_punit) (hσ₂ := isNondegenerate_symplecticForm_line)
    (hσ₃ := isNondegenerate_zero_punit) isLagrangianEmbedding_zeroSectionIn.isLagrangianMap
    isLagrangianEmbedding_zeroSectionOut.isLagrangianMap contMDiff_zeroSectionIn
    contMDiff_zeroSectionOut (Topology.IsEmbedding.of_subsingleton _)

/-! ### Transversality: the zero section composed with a fibre -/

/-- The fibre product of `{p = 0}` with `{q = 0}` is the single point `(0, 0)`, of the expected
dimension `1 + 1 - 2 = 0`. -/
theorem setOf_zeroSectionIn_fibreOut_eq_singleton :
    {p : ℝ × ℝ | (zeroSectionIn p.1).2 = (fibreOut p.2).1} = {(0, 0)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, zeroSectionIn, fibreOut]
  constructor
  · intro h
    have h' := Prod.mk.inj ((lineDiffeomorph ℝ).symm.injective h)
    exact ⟨h'.1, h'.2.symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **The zero section and the cotangent fibre are transverse.** Their tangent lines span the
tangent plane of `T*ℝ` at every point. -/
theorem range_mfderiv_zeroSectionLine_sup_range_mfderiv_fibreLine (q p : ℝ) :
    (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) zeroSectionLine q).range ⊔
      (((tangentSpaceCast (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (fibreLine p)
        (zeroSectionLine q)).toContinuousLinearMap).comp
          (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) fibreLine p)).range = ⊤ := by
  -- `tangentSpaceCast` is the identity of the model space `ℝ × ℝ*` of the tangent spaces of
  -- `T*ℝ`, by definition, so the velocity of the fibre lies in the second range as it stands.
  refine eq_top_iff.2 fun v _ ↦ Submodule.mem_sup.2
    ⟨_, ⟨v.1, rfl⟩, (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) fibreLine p (v.2 1) :
      TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (zeroSectionLine q)), ⟨v.2 1, rfl⟩, ?_⟩
  have h₁ := mfderiv_zeroSectionLine_apply q v.1
  have h₂ := mfderiv_fibreLine_apply p (v.2 1)
  -- The sum of tangent vectors is computed componentwise in the model space.
  refine Prod.ext ?_ (ContinuousLinearMap.ext_ring ?_)
  · exact (congrArg₂ (· + ·) (congrArg Prod.fst h₁) h₂.1).trans (add_zero _)
  · exact (congrArg₂ (· + ·) (congrArg (fun φ : ℝ × (ℝ →L[ℝ] ℝ) ↦ φ.2 1) h₁) h₂.2).trans
      (by simp)

/-- The transversality of `{p = 0}` and `{q = 0}`, in the form of the transverse composition
theorem. -/
theorem transverse_zeroSectionIn_fibreOut (p : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (fun x ↦ (zeroSectionIn x).2) p.1).range ⊔
      (((tangentSpaceCast (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (fibreOut p.2).1
        (zeroSectionIn p.1).2).toContinuousLinearMap).comp
          (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (fun y ↦ (fibreOut y).1) p.2)).range = ⊤ :=
  range_mfderiv_zeroSectionLine_sup_range_mfderiv_fibreLine p.1 p.2

/-- **The transverse composite is a Lagrangian immersion.** On the transverse fibre product of
`{p = 0}` and `{q = 0}`, a zero-dimensional manifold, the composite map to `pt × pt` is a
Lagrangian immersion, by the transverse composition theorem. -/
theorem isLagrangianImmersion_relComp_zeroSectionIn_fibreOut :
    letI := transverseFiberProductChartedSpace (by simp)
      contMDiff_zeroSectionIn.snd contMDiff_fibreOut.fst fun p _ ↦
        transverse_zeroSectionIn_fibreOut p
    (isNondegenerate_zero_punit.twistedProd isNondegenerate_zero_punit).IsLagrangianImmersion
      𝓘(ℝ, Fin (finrank ℝ ℝ + finrank ℝ ℝ - finrank ℝ (ℝ × (ℝ →L[ℝ] ℝ))) → ℝ)
      (fun p : {p : ℝ × ℝ // (zeroSectionIn p.1).2 = (fibreOut p.2).1} ↦
        ((zeroSectionIn p.val.1).1, (fibreOut p.val.2).2)) :=
  SmoothTwoForm.IsNondegenerate.IsLagrangianImmersion.relComp_transverseFiberProduct
    (hσ₁ := isNondegenerate_zero_punit) (hσ₂ := isNondegenerate_symplecticForm_line)
    (hσ₃ := isNondegenerate_zero_punit) (fun p _ ↦ transverse_zeroSectionIn_fibreOut p)
    isLagrangianEmbedding_zeroSectionIn.isLagrangianImmersion
    isLagrangianEmbedding_fibreOut.isLagrangianImmersion

end TauCeti.Examples.CotangentExcess
