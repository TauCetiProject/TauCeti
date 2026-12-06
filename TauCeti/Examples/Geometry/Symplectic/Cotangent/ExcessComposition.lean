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
cotangent fibre `{q = 0}` (`fiberLine`). Unqualified names
below are in `TauCeti.Examples.CotangentExcess`.

* **Both curves are Lagrangian correspondences.** Every embedded curve in the two-dimensional
  symplectic manifold `pt × T*ℝ`, or `T*ℝ × pt`, is Lagrangian, so `{p = 0}` read from the point
  (`zeroSectionIn`), and `{p = 0}` and `{q = 0}` read to the point (`zeroSectionOut`, `fiberOut`)
  are Lagrangian embeddings for the twisted product forms
  (`isLagrangianEmbedding_zeroSectionIn`, `isLagrangianEmbedding_zeroSectionOut`,
  `isLagrangianEmbedding_fiberOut`).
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
  `{(0, 0)}` (`setOf_zeroSectionIn_fiberOut_eq_singleton`), and the tangent lines of the two curves
  span the tangent plane of `T*ℝ`
  (`range_mfderiv_zeroSectionLine_sup_range_mfderiv_fiberLine_eq_top`), so the transverse
  composition theorem applies: on the zero-dimensional transverse fibre product the composite is a
  Lagrangian immersion (`isLagrangianImmersion_relComp_zeroSectionIn_fiberOut`).

The point carries the zero two-form, which is nondegenerate because its tangent spaces are zero
(`TauCeti.SmoothTwoForm.isNondegenerate_of_subsingleton`). Each curve is a smooth embedding, so it
is a Lagrangian embedding by
`TauCeti.SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_of_finrank_eq_one`.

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

/-- The zero two-form on the point is nondegenerate, since its tangent spaces are zero. This is the
form on both copies of the point in the correspondences below. -/
theorem isNondegenerate_zero_punit :
    (0 : SmoothTwoForm 𝓘(ℝ, PUnit.{1}) PUnit.{1}).IsNondegenerate :=
  SmoothTwoForm.isNondegenerate_of_subsingleton 0

/-- The canonical symplectic form of `T*ℝ` is nondegenerate. -/
theorem isNondegenerate_symplecticForm_line : (symplecticForm 𝓘(ℝ) ℝ).IsNondegenerate :=
  isSymplectic_symplecticForm.isNondegenerate

/-- The zero section `{p = 0}` of `T*ℝ`, parametrized by `q ↦ (q, 0)`. -/
def zeroSectionLine (q : ℝ) : CotangentBundle 𝓘(ℝ) ℝ :=
  (lineDiffeomorph ℝ).symm (q, 0)

/-- The cotangent fibre `{q = 0}` of `T*ℝ` over `0`, parametrized by `p ↦ (0, p)`. -/
def fiberLine (p : ℝ) : CotangentBundle 𝓘(ℝ) ℝ :=
  (lineDiffeomorph ℝ).symm (0, p)

/-- The zero section has coordinates `(q, 0)`. -/
theorem lineDiffeomorph_zeroSectionLine (q : ℝ) :
    lineDiffeomorph ℝ (zeroSectionLine q) = (q, 0) :=
  (lineDiffeomorph ℝ).apply_symm_apply _

/-- The cotangent fibre has coordinates `(0, p)`. -/
theorem lineDiffeomorph_fiberLine (p : ℝ) : lineDiffeomorph ℝ (fiberLine p) = (0, p) :=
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

theorem contMDiff_fiberLine : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞ fiberLine :=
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
@[simp]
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

/-- In the coordinates `T_z(T*ℝ) = ℝ × ℝ*`, the cotangent fibre has velocity `(0, u)`, where the
covector `u` is multiplication by `u`. -/
@[simp]
theorem mfderiv_fiberLine_apply (p u : ℝ) :
    mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) fiberLine p u =
      ((0, ContinuousLinearMap.toSpanSingleton ℝ u) : ℝ × (ℝ →L[ℝ] ℝ)) := by
  have h := (mfderiv_lineDiffeomorph_apply ℝ (fiberLine p)
    (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) fiberLine p u)).symm.trans
      (mfderiv_lineDiffeomorph_comp contMDiff_fiberLine p u)
  have hc : (lineDiffeomorph ℝ ∘ fiberLine) = ContinuousLinearMap.inr ℝ ℝ ℝ :=
    funext lineDiffeomorph_fiberLine
  rw [hc, ContinuousLinearMap.mfderiv_eq] at h
  obtain ⟨h₁, h₂⟩ :=
    Prod.mk.inj (h.trans (by simp : ContinuousLinearMap.inr ℝ ℝ ℝ u = (0, u)))
  exact Prod.ext h₁ (ContinuousLinearMap.ext_ring (by simpa using h₂))

/-- The zero section is parametrized injectively. -/
theorem injective_zeroSectionLine : Injective zeroSectionLine := fun _ _ h ↦
  (Prod.mk.inj ((lineDiffeomorph ℝ).symm.injective h)).1

/-- The cotangent fibre is parametrized injectively. -/
theorem injective_fiberLine : Injective fiberLine := fun _ _ h ↦
  (Prod.mk.inj ((lineDiffeomorph ℝ).symm.injective h)).2

theorem isEmbedding_zeroSectionLine : Topology.IsEmbedding zeroSectionLine :=
  (lineDiffeomorph ℝ).symm.toHomeomorph.isEmbedding.comp
    (isEmbedding_prodMkLeft (0 : ℝ))

theorem isEmbedding_fiberLine : Topology.IsEmbedding fiberLine :=
  (lineDiffeomorph ℝ).symm.toHomeomorph.isEmbedding.comp
    (isEmbedding_prodMkRight (0 : ℝ))

/-- The zero section has injective differential. -/
theorem injective_mfderiv_zeroSectionLine (q : ℝ) :
    Injective (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) zeroSectionLine q) := fun u v h ↦
  congrArg Prod.fst ((mfderiv_zeroSectionLine_apply q u).symm.trans
    (h.trans (mfderiv_zeroSectionLine_apply q v)))

/-- The cotangent fibre has injective differential. -/
theorem injective_mfderiv_fiberLine (p : ℝ) :
    Injective (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) fiberLine p) := fun u v h ↦
  (ContinuousLinearMap.toSpanSingleton_apply_one ℝ u).symm.trans
    ((congrArg (fun φ : ℝ × (ℝ →L[ℝ] ℝ) ↦ φ.2 1) ((mfderiv_fiberLine_apply p u).symm.trans
      (h.trans (mfderiv_fiberLine_apply p v)))).trans
        (ContinuousLinearMap.toSpanSingleton_apply_one ℝ v))

/-- The zero section is a smooth embedding of `ℝ` into `T*ℝ`. -/
theorem isSmoothEmbedding_zeroSectionLine :
    Manifold.IsSmoothEmbedding 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞ zeroSectionLine :=
  ⟨contMDiff_zeroSectionLine.isImmersion_of_injective_mfderiv (by simp)
    injective_mfderiv_zeroSectionLine, isEmbedding_zeroSectionLine⟩

/-- The cotangent fibre is a smooth embedding of `ℝ` into `T*ℝ`. -/
theorem isSmoothEmbedding_fiberLine :
    Manifold.IsSmoothEmbedding 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞ fiberLine :=
  ⟨contMDiff_fiberLine.isImmersion_of_injective_mfderiv (by simp) injective_mfderiv_fiberLine,
    isEmbedding_fiberLine⟩

/-! ### The correspondences -/

/-- The zero section `{p = 0}` as a correspondence from the point to `T*ℝ`. -/
def zeroSectionIn (q : ℝ) : PUnit.{1} × CotangentBundle 𝓘(ℝ) ℝ :=
  (PUnit.unit, zeroSectionLine q)

/-- The zero section `{p = 0}` as a correspondence from `T*ℝ` to the point. -/
def zeroSectionOut (q : ℝ) : CotangentBundle 𝓘(ℝ) ℝ × PUnit.{1} :=
  (zeroSectionLine q, PUnit.unit)

/-- The cotangent fibre `{q = 0}` as a correspondence from `T*ℝ` to the point. -/
def fiberOut (p : ℝ) : CotangentBundle 𝓘(ℝ) ℝ × PUnit.{1} :=
  (fiberLine p, PUnit.unit)

theorem contMDiff_zeroSectionIn :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ, PUnit.{1}).prod (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))) ∞ zeroSectionIn :=
  contMDiff_const.prodMk contMDiff_zeroSectionLine

theorem contMDiff_zeroSectionOut :
    ContMDiff 𝓘(ℝ) ((𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)).prod 𝓘(ℝ, PUnit.{1})) ∞ zeroSectionOut :=
  contMDiff_zeroSectionLine.prodMk contMDiff_const

theorem contMDiff_fiberOut :
    ContMDiff 𝓘(ℝ) ((𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)).prod 𝓘(ℝ, PUnit.{1})) ∞ fiberOut :=
  contMDiff_fiberLine.prodMk contMDiff_const

/-- The zero section `{p = 0}`, read to the point, is a smooth embedding into `T*ℝ × pt`. -/
theorem isSmoothEmbedding_zeroSectionOut :
    Manifold.IsSmoothEmbedding 𝓘(ℝ) ((𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)).prod 𝓘(ℝ, PUnit.{1})) ∞
      zeroSectionOut :=
  ⟨isSmoothEmbedding_zeroSectionLine.isImmersion.prodMk contMDiff_const (by simp),
    (isEmbedding_prodMkLeft _).comp isEmbedding_zeroSectionLine⟩

/-- The cotangent fibre `{q = 0}`, read to the point, is a smooth embedding into `T*ℝ × pt`. -/
theorem isSmoothEmbedding_fiberOut :
    Manifold.IsSmoothEmbedding 𝓘(ℝ) ((𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)).prod 𝓘(ℝ, PUnit.{1})) ∞
      fiberOut :=
  ⟨isSmoothEmbedding_fiberLine.isImmersion.prodMk contMDiff_const (by simp),
    (isEmbedding_prodMkLeft _).comp isEmbedding_fiberLine⟩

/-- The zero section `{p = 0}`, read from the point, is a smooth embedding into `pt × T*ℝ`. -/
theorem isSmoothEmbedding_zeroSectionIn :
    Manifold.IsSmoothEmbedding 𝓘(ℝ) (𝓘(ℝ, PUnit.{1}).prod (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))) ∞
      zeroSectionIn :=
  ⟨(Diffeomorph.prodComm _ _ _ _ ∞).isImmersion_comp (by simp)
      isSmoothEmbedding_zeroSectionOut.isImmersion,
    (isEmbedding_prodMkRight _).comp isEmbedding_zeroSectionLine⟩

/-- The covectors `ℝ* = ℝ →L[ℝ] ℝ` on the line form a line. -/
private theorem finrank_dual_line : finrank ℝ (ℝ →L[ℝ] ℝ) = 1 := by
  rw [← (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toLinearEquiv.finrank_eq]
  simp

/-- **The zero section is a correspondence from the point to `T*ℝ`.** -/
theorem isLagrangianEmbedding_zeroSectionIn :
    (isNondegenerate_zero_punit.twistedProd
      isNondegenerate_symplecticForm_line).IsLagrangianEmbedding 𝓘(ℝ) zeroSectionIn :=
  SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_of_finrank_eq_one
    isSmoothEmbedding_zeroSectionIn (by simp)
    (by simp [finrank_dual_line, finrank_zero_of_subsingleton (M := PUnit.{1})])

/-- **The zero section is a correspondence from `T*ℝ` to the point.** -/
theorem isLagrangianEmbedding_zeroSectionOut :
    (isNondegenerate_symplecticForm_line.twistedProd
      isNondegenerate_zero_punit).IsLagrangianEmbedding 𝓘(ℝ) zeroSectionOut :=
  SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_of_finrank_eq_one
    isSmoothEmbedding_zeroSectionOut (by simp)
    (by simp [finrank_dual_line, finrank_zero_of_subsingleton (M := PUnit.{1})])

/-- **The cotangent fibre is a correspondence from `T*ℝ` to the point.** -/
theorem isLagrangianEmbedding_fiberOut :
    (isNondegenerate_symplecticForm_line.twistedProd
      isNondegenerate_zero_punit).IsLagrangianEmbedding 𝓘(ℝ) fiberOut :=
  SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_of_finrank_eq_one
    isSmoothEmbedding_fiberOut (by simp)
    (by simp [finrank_dual_line, finrank_zero_of_subsingleton (M := PUnit.{1})])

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
theorem setOf_zeroSectionIn_fiberOut_eq_singleton :
    {p : ℝ × ℝ | (zeroSectionIn p.1).2 = (fiberOut p.2).1} = {(0, 0)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, zeroSectionIn, fiberOut]
  constructor
  · intro h
    have h' := Prod.mk.inj ((lineDiffeomorph ℝ).symm.injective h)
    exact ⟨h'.1, h'.2.symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **The zero section and the cotangent fibre are transverse.** Their tangent lines span the
tangent plane of `T*ℝ` at every point. -/
theorem range_mfderiv_zeroSectionLine_sup_range_mfderiv_fiberLine_eq_top (q p : ℝ) :
    (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) zeroSectionLine q).range ⊔
      (((tangentSpaceCast (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (fiberLine p)
        (zeroSectionLine q)).toContinuousLinearMap).comp
          (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) fiberLine p)).range = ⊤ := by
  -- `tangentSpaceCast` is the identity of the model space `ℝ × ℝ*` of the tangent spaces of
  -- `T*ℝ`, by definition, so the velocity of the fibre lies in the second range as it stands.
  refine eq_top_iff.2 fun v _ ↦ Submodule.mem_sup.2
    ⟨_, ⟨v.1, rfl⟩, (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) fiberLine p (v.2 1) :
      TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (zeroSectionLine q)), ⟨v.2 1, rfl⟩, ?_⟩
  -- The sum of tangent vectors is computed componentwise in the model space.
  refine (congrArg₂ (fun a b : ℝ × (ℝ →L[ℝ] ℝ) ↦ a + b) (mfderiv_zeroSectionLine_apply q v.1)
    (mfderiv_fiberLine_apply p (v.2 1))).trans
      (Prod.ext (add_zero _) (ContinuousLinearMap.ext_ring (by simp)))

/-- The transversality of `{p = 0}` and `{q = 0}`, in the form of the transverse composition
theorem. -/
theorem transverse_zeroSectionIn_fiberOut (p : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (fun x ↦ (zeroSectionIn x).2) p.1).range ⊔
      (((tangentSpaceCast (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (fiberOut p.2).1
        (zeroSectionIn p.1).2).toContinuousLinearMap).comp
          (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (fun y ↦ (fiberOut y).1) p.2)).range = ⊤ :=
  range_mfderiv_zeroSectionLine_sup_range_mfderiv_fiberLine_eq_top p.1 p.2

/-- **The transverse composite is a Lagrangian immersion.** On the transverse fibre product of
`{p = 0}` and `{q = 0}`, a zero-dimensional manifold, the composite map to `pt × pt` is a
Lagrangian immersion, by the transverse composition theorem. -/
theorem isLagrangianImmersion_relComp_zeroSectionIn_fiberOut :
    letI := transverseFiberProductChartedSpace (by simp)
      contMDiff_zeroSectionIn.snd contMDiff_fiberOut.fst fun p _ ↦
        transverse_zeroSectionIn_fiberOut p
    (isNondegenerate_zero_punit.twistedProd isNondegenerate_zero_punit).IsLagrangianImmersion
      𝓘(ℝ, Fin (finrank ℝ ℝ + finrank ℝ ℝ - finrank ℝ (ℝ × (ℝ →L[ℝ] ℝ))) → ℝ)
      (fun p : {p : ℝ × ℝ // (zeroSectionIn p.1).2 = (fiberOut p.2).1} ↦
        ((zeroSectionIn p.val.1).1, (fiberOut p.val.2).2)) :=
  SmoothTwoForm.IsNondegenerate.IsLagrangianImmersion.relComp_transverseFiberProduct
    (hσ₁ := isNondegenerate_zero_punit) (hσ₂ := isNondegenerate_symplecticForm_line)
    (hσ₃ := isNondegenerate_zero_punit) (fun p _ ↦ transverse_zeroSectionIn_fiberOut p)
    isLagrangianEmbedding_zeroSectionIn.isLagrangianImmersion
    isLagrangianEmbedding_fiberOut.isLagrangianImmersion

end TauCeti.Examples.CotangentExcess
