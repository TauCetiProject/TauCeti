/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Index
public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.Elliptic
public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.BundleMap
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Eigenbundle
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Prod
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The Atiyah–Hitchin–Singer operator and the abelian deformation operator are elliptic

On an oriented Riemannian four-manifold `(M, g, o)`, Taubes's deformation operator
`δ₀(a) = (-d*a, √2 (da)⁺)` (`TauCeti.SeibergWitten.asdDeformationOperator`) maps smooth one-forms
to pairs of a smooth function and a smooth self-dual two-form. This file places it, and every
operator `L` with the same commutator with functions, in the theory of differential operators
between sections of vector bundles (`TauCeti.differentialOperators`), as a map

`Γ(Λ¹ T*M) → Γ(Λ⁰ T*M ⊕ Λ⁺)`,

and proves that it is a first-order elliptic operator (`TauCeti.IsSectionElliptic`) differing from
`δ₀` by a bundle map. The operators `δ_t = (1 - t) δ₀ + t δ_ω` of the linear homotopy to the
complex-linear part of `δ₀` are of this kind; they are treated in
`TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Section`.

**The bundles.** The self-dual two-forms are the sections of the rank-three subbundle `Λ⁺` of
`Λ² T*M` (`TauCeti.selfDualSubspace`), whose bundle structures `TauCeti.selfDualFiberBundleTwo`,
`TauCeti.selfDualVectorBundleTwo` and `TauCeti.selfDualContMDiffVectorBundleTwo` are used here as
local instances. The target bundle is the direct sum
`Λ⁰ T*M ×ᵇ Λ⁺`, whose smooth sections `TauCeti.SeibergWitten.DeformationTargetSection o` are
identified with `Ω⁰(M) × Ω⁺(M)` by `TauCeti.SeibergWitten.deformationTargetSectionEquiv`. Its fibre
at `x` is read in `ℝ × ⋀² T_x M`, the target of `deformationSymbol`, by the injective map
`TauCeti.SeibergWitten.deformationTargetFiberEval`.

**The operators.** An operator `L : Ω¹(M) → Ω⁰(M) × Ω⁺(M)` on smooth forms is read on sections as
`TauCeti.SeibergWitten.deformationOperatorSection o L`. Suppose that `L - δ₀` commutes with
multiplication by smooth functions, that is, `L` has the commutator of `δ₀`
(`TauCeti.SeibergWitten.HasAsdDeformationCommutator`). Then

* the commutator `[L, g]` at a point `x` is the pointwise symbol
  `deformationSymbol (dg_x)♯ (a_x)♯` of `δ₀`
  (`TauCeti.SeibergWitten.deformationOperatorSection_commutator_eq_deformationSymbol`),
  computed from `TauCeti.SeibergWitten.asdDeformationOperator_commutator_eq_deformationSymbol`;
* so `L` is a differential operator of order at most one
  (`TauCeti.SeibergWitten.deformationOperatorSection_mem_differentialOperators_one`), with
  principal symbol `ξ ↦ deformationSymbol ξ♯` in the geometric convention
  (`TauCeti.SeibergWitten.sectionPrincipalSymbol_deformationOperatorSection`);
* this symbol is injective at every nonzero covector
  (`TauCeti.SeibergWitten.deformationSymbol_injective`), between fibres of the same rank
  `4 = 1 + 3`, so `L` is elliptic
  (`TauCeti.SeibergWitten.isSectionElliptic_deformationOperatorSection`).

`δ₀` itself qualifies (`TauCeti.SeibergWitten.hasAsdDeformationCommutator_asdDeformationOperator`);
on sections it is `TauCeti.SeibergWitten.asdDeformationSection`. For every such `L`, `L - δ₀` is an
operator of order zero
(`deformationOperatorSection_sub_asdDeformationSection_mem_differentialOperators_zero`).

The Seiberg–Witten abelian deformation operator `T(a) = (-2 d*a, (da)⁺)` does not have the
commutator of `δ₀`, but on sections it is `R ∘ δ₀`
(`TauCeti.SeibergWitten.abelianDeformationSection_eq`) for the target rescaling
`R (g, η) = (2 g, (√2 / 2) η)` read on sections
(`TauCeti.SeibergWitten.deformationTargetRescaleSection`), an operator of order zero acting on each
fibre through a bijection. So `T` is a first-order elliptic operator as well
(`TauCeti.SeibergWitten.isSectionElliptic_abelianDeformationSection`).

## Main definitions

* `TauCeti.SeibergWitten.DeformationTargetSection o`: the smooth sections of `Λ⁰ T*M ⊕ Λ⁺`.
* `TauCeti.SeibergWitten.deformationTargetSectionEquiv`: their identification with
  `Ω⁰(M) × Ω⁺(M)`.
* `TauCeti.SeibergWitten.deformationTargetFiberEval`: the fibre of `Λ⁰ ⊕ Λ⁺` at `x`, read in
  `ℝ × ⋀² T_x M`.
* `TauCeti.SeibergWitten.HasAsdDeformationCommutator L`: `L - δ₀` commutes with multiplication
  by functions.
* `TauCeti.SeibergWitten.deformationOperatorSection o L`: an operator `Ω¹ → Ω⁰ × Ω⁺` on smooth
  forms, read on sections.
* `TauCeti.SeibergWitten.asdDeformationSection`: `δ₀` on sections.
* `TauCeti.SeibergWitten.deformationTargetRescaleSection`: the target rescaling `R` on sections.
* `TauCeti.SeibergWitten.abelianDeformationSection`: `T` on sections.

## Main results

* `TauCeti.SeibergWitten.index_deformationOperatorSection`: an operator `Ω¹ → Ω⁰ × Ω⁺` read on
  sections has the same index.
* `TauCeti.SeibergWitten.ker_deformationOperatorSection`,
  `TauCeti.SeibergWitten.range_deformationOperatorSection`: its kernel and range are those of the
  operator on forms, carried to sections.
* `TauCeti.SeibergWitten.isSectionElliptic_deformationOperatorSection`: an operator with the
  commutator of `δ₀` is a first-order elliptic operator.
* `TauCeti.SeibergWitten.sectionPrincipalSymbol_asdDeformationSection`: the principal symbol of
  `δ₀` at `ξ` is `deformationSymbol ξ♯`.
* `TauCeti.SeibergWitten.isSectionElliptic_asdDeformationSection`: `δ₀` is elliptic.
* `deformationOperatorSection_sub_asdDeformationSection_mem_differentialOperators_zero`:
  for an operator `L` with the commutator of `δ₀`, `L - δ₀` has order zero.
* `TauCeti.SeibergWitten.isSectionElliptic_abelianDeformationSection`: `T` is elliptic.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
* M. F. Atiyah, N. J. Hitchin and I. M. Singer, *Self-duality in four-dimensional Riemannian
  geometry*, Proc. R. Soc. Lond. A 362 (1978), 425–461, §6.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.
-/

public section

noncomputable section

open Bundle Module exteriorPower
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (o : Manifold.Orientation I M (Fin (2 + 2)))

attribute [local instance] selfDualFiberBundleTwo selfDualVectorBundleTwo
  selfDualContMDiffVectorBundleTwo

namespace SeibergWitten

/-! ### The target bundle `Λ⁰ ⊕ Λ⁺` -/

/-- The smooth sections of the target bundle `Λ⁰ T*M ⊕ Λ⁺` of the deformation operator `δ₀` of an
oriented Riemannian four-manifold. -/
abbrev DeformationTargetSection :=
  Cₛ^∞⟮I; (E [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ),
    (fun x : M ↦ TangentSpace I x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x) ×ᵇ
      (fun x ↦ selfDualSubspace o x)⟯

/-- The identification of `Ω⁰(M) × Ω⁺(M)`, the target of `δ₀` on smooth forms, with the smooth
sections of `Λ⁰ T*M ⊕ Λ⁺`. -/
def deformationTargetSectionEquiv :
    (SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) ≃ₗ[ℝ]
      DeformationTargetSection o :=
  ((SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 0).prodCongr
    (selfDualContMDiffSectionEquivTwo o).symm).trans
    (ContMDiffSection.prodLinearEquiv ℝ I _ _ ∞ _ _).symm

/-- The section of a pair of forms takes the values of the two forms. -/
@[simp]
theorem deformationTargetSectionEquiv_apply
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) (x : M) :
    deformationTargetSectionEquiv o p x =
      (p.1.val x, ⟨(p.2 : SmoothForm I M ℝ 2).val x,
        RoughForm.mem_selfDualForms_iff_forall_mem_selfDualSubspace.1
          (SmoothForm.coe_mem_selfDualForms_iff.2 p.2.property) x⟩) := by
  simp only [deformationTargetSectionEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    ContMDiffSection.prodLinearEquiv_symm_apply, ContMDiffSection.coe_add, Pi.add_apply,
    ContMDiffSection.inlLinearMap_apply, ContMDiffSection.inrLinearMap_apply, Prod.mk_add_mk,
    add_zero, zero_add, SmoothBundleForm.toContMDiffSectionEquiv_apply,
    SmoothBundleForm.toContMDiffSection_apply]
  exact Prod.ext rfl (Subtype.ext (selfDualContMDiffSectionEquivTwo_symm_apply_coe o p.2 x))

/-- The `0`-form of a section of `Λ⁰ ⊕ Λ⁺` takes the values of its first component. -/
@[simp]
theorem deformationTargetSectionEquiv_symm_apply_fst (s : DeformationTargetSection o) (x : M) :
    ((deformationTargetSectionEquiv o).symm s).1.val x = (s x).1 := by
  obtain ⟨p, rfl⟩ := (deformationTargetSectionEquiv o).surjective s
  simp

/-- The self-dual two-form of a section of `Λ⁰ ⊕ Λ⁺` takes the values of its second component. -/
@[simp]
theorem deformationTargetSectionEquiv_symm_apply_snd (s : DeformationTargetSection o) (x : M) :
    (((deformationTargetSectionEquiv o).symm s).2 : SmoothForm I M ℝ 2).val x = (s x).2 := by
  obtain ⟨p, rfl⟩ := (deformationTargetSectionEquiv o).surjective s
  simp

/-- Right multiplication by the `0`-form of a smooth function `g` on `Ω⁰(M) × Ω⁺(M)`
(`TauCeti.SeibergWitten.deformationTargetMulRight`) is multiplication by `g` on sections. -/
theorem deformationTargetSectionEquiv_deformationTargetMulRight (g : C^∞⟮I, M; ℝ⟯)
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    deformationTargetSectionEquiv o (deformationTargetMulRight o (SmoothForm.ofFunction g) p) =
      g • deformationTargetSectionEquiv o p := by
  ext x : 1
  rw [ContMDiffSection.smul_apply, deformationTargetSectionEquiv_apply,
    deformationTargetSectionEquiv_apply]
  refine Prod.ext ?_ (Subtype.ext ?_) <;> simp

/-- The fibre of `Λ⁰ ⊕ Λ⁺` at `x`, read in `ℝ × ⋀² T_x M`, the target of `deformationSymbol`: a
pair `(f, ω)` goes to the value of the `0`-form `f` and the bivector of the self-dual two-form
`ω`. -/
def deformationTargetFiberEval (x : M) :
    ((fun x : M ↦ TangentSpace I x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x) ×ᵇ
      (fun x ↦ selfDualSubspace o x)) x →ₗ[ℝ] ℝ × ⋀[ℝ]^2 (TangentSpace I x) where
  toFun p := (p.1 0, (alternatingFormEquiv (TangentSpace I x) 2).symm p.2)
  map_add' p q := by simp
  map_smul' c p := by simp

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The fibre evaluation takes the value of the `0`-form and the bivector of the two-form. -/
@[simp]
theorem deformationTargetFiberEval_apply (x : M)
    (p : ((fun x : M ↦ TangentSpace I x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x) ×ᵇ
      (fun x ↦ selfDualSubspace o x)) x) :
    deformationTargetFiberEval o x p =
      (p.1 0, (alternatingFormEquiv (TangentSpace I x) 2).symm p.2) := by
  simp [deformationTargetFiberEval]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The fibre evaluation is injective: a `0`-form is determined by its value, and a two-form by
its bivector. -/
theorem deformationTargetFiberEval_injective (x : M) :
    Function.Injective (deformationTargetFiberEval o x) := by
  intro p q h
  simp only [deformationTargetFiberEval_apply, Prod.mk.injEq] at h
  refine Prod.ext (ContinuousAlternatingMap.ext fun v ↦ ?_)
    (Subtype.ext ((alternatingFormEquiv (TangentSpace I x) 2).symm.injective h.2))
  rw [Subsingleton.elim v 0]
  exact h.1

/-! ### Operators `Ω¹ → Ω⁰ × Ω⁺` on sections -/

/-- An operator `L : Ω¹(M) → Ω⁰(M) × Ω⁺(M)` on the smooth forms of an oriented Riemannian
four-manifold, read as an operator `Γ(Λ¹ T*M) → Γ(Λ⁰ T*M ⊕ Λ⁺)` on smooth sections. -/
def deformationOperatorSection
    (L : SmoothForm I M ℝ 1 →ₗ[ℝ]
      SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      DeformationTargetSection o :=
  (deformationTargetSectionEquiv o).toLinearMap ∘ₗ L ∘ₗ
    (SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 1).symm.toLinearMap

/-- The operator `L` read on sections applies `L` to the corresponding smooth form. -/
@[simp]
theorem deformationOperatorSection_apply
    (L : SmoothForm I M ℝ 1 →ₗ[ℝ]
      SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o)
    (s : Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯) :
    deformationOperatorSection o L s =
      deformationTargetSectionEquiv o (L (SmoothBundleForm.ofContMDiffSection s)) := by
  simp [deformationOperatorSection]

/-- An operator `L : Ω¹(M) → Ω⁰(M) × Ω⁺(M)` read on smooth sections of `Λ¹ T*M` and
`Λ⁰ T*M ⊕ Λ⁺` has the index of `L`: the two are identified by linear isomorphisms of their domains
and targets. -/
@[simp]
theorem index_deformationOperatorSection
    (L : SmoothForm I M ℝ 1 →ₗ[ℝ]
      SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    (deformationOperatorSection o L).index = L.index := by
  rw [deformationOperatorSection, LinearMap.index_equiv_comp, LinearMap.index_comp_equiv]

/-- The kernel of an operator `L : Ω¹(M) → Ω⁰(M) × Ω⁺(M)` read on sections consists of the
sections of the one-forms in the kernel of `L`. -/
theorem ker_deformationOperatorSection
    (L : SmoothForm I M ℝ 1 →ₗ[ℝ]
      SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    LinearMap.ker (deformationOperatorSection o L) =
      (LinearMap.ker L).map
        (SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 1).toLinearMap := by
  rw [deformationOperatorSection, LinearEquiv.ker_comp, LinearMap.ker_comp,
    Submodule.map_equiv_eq_comap_symm]

/-- The range of an operator `L : Ω¹(M) → Ω⁰(M) × Ω⁺(M)` read on sections consists of the
sections of the pairs of forms in the range of `L`. -/
theorem range_deformationOperatorSection
    (L : SmoothForm I M ℝ 1 →ₗ[ℝ]
      SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    LinearMap.range (deformationOperatorSection o L) =
      (LinearMap.range L).map (deformationTargetSectionEquiv o).toLinearMap := by
  rw [deformationOperatorSection, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
    (LinearEquiv.range _)]

variable {o}

/-- An operator `L : Ω¹(M) → Ω⁰(M) × Ω⁺(M)` *has the commutator of `δ₀`* when `L - δ₀` commutes
with right multiplication by `0`-forms: `L(a ∧ f) - L(a) ∧ f = δ₀(a ∧ f) - δ₀(a) ∧ f` for every
one-form `a` and `0`-form `f`. -/
@[expose] def HasAsdDeformationCommutator
    (L : SmoothForm I M ℝ 1 →ₗ[ℝ]
      SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) : Prop :=
  ∀ a f, L (SmoothForm.wedge a f) - deformationTargetMulRight o f (L a) =
    asdDeformationOperator o (SmoothForm.wedge a f) -
      deformationTargetMulRight o f (asdDeformationOperator o a)

variable (o) in
/-- `δ₀` has its own commutator. -/
theorem hasAsdDeformationCommutator_asdDeformationOperator :
    HasAsdDeformationCommutator (asdDeformationOperator o) :=
  fun _ _ ↦ rfl

variable {L : SmoothForm I M ℝ 1 →ₗ[ℝ]
  SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o}

/-- **The commutator of an operator with the commutator of `δ₀` is the symbol of `δ₀`.** If `L - δ₀`
commutes with multiplication by smooth functions, then for a smooth function `g` and a smooth
one-form `s`, the commutator `L(g s) - g L(s)` evaluates at `x` to
`deformationSymbol (dg_x)♯ (s_x)♯`, reading two-forms as bivectors. -/
theorem deformationOperatorSection_commutator_eq_deformationSymbol
    (hL : HasAsdDeformationCommutator L)
    (g : C^∞⟮I, M; ℝ⟯)
    (s : Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯)
    (x : M) :
    deformationTargetFiberEval o x
        ((deformationOperatorSection o L (g • s) - g • deformationOperatorSection o L s) x) =
      (letI := o.fact_finrank_tangentSpace x
       deformationSymbol (o.orientationAt x) (o.fact_finrank_tangentSpace x).out.symm
         (Riemannian.Tensor.rieszDual (I := I) x (mvfderiv I g x))
         (Riemannian.Tensor.rieszDual (I := I) x
           ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ)
             (0 : Fin 1)).symm
             (s x)))) := by
  have h := asdDeformationOperator_commutator_eq_deformationSymbol o
    (SmoothBundleForm.ofContMDiffSection s) (SmoothForm.ofFunction g) x
  rw [← hL _ _, SmoothForm.degreeOneEquiv_mextDerivₗ, SmoothForm.ofFunction_apply_zero] at h
  have key : deformationOperatorSection o L (g • s) - g • deformationOperatorSection o L s =
      deformationTargetSectionEquiv o
        (L (SmoothForm.wedge (SmoothBundleForm.ofContMDiffSection s) (SmoothForm.ofFunction g)) -
          deformationTargetMulRight o (SmoothForm.ofFunction g)
            (L (SmoothBundleForm.ofContMDiffSection s))) := by
    rw [deformationOperatorSection_apply, deformationOperatorSection_apply,
      SmoothBundleForm.ofContMDiffSection_smul_eq_funSMulₗ, ← SmoothForm.wedge_ofFunction,
      ← deformationTargetSectionEquiv_deformationTargetMulRight]
    exact (map_sub (deformationTargetSectionEquiv o) _ _).symm
  rw [key, deformationTargetFiberEval_apply, deformationTargetSectionEquiv_apply]
  convert h using 4
  ext v
  rw [SmoothForm.degreeOneEquiv_apply_apply, SmoothBundleForm.coe_ofContMDiffSection,
    ContinuousAlternatingMap.ofSubsingletonLIE_symm_apply,
    ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply]

/-- **An operator with the commutator of `δ₀` has order at most one**: its commutator with
multiplication by a smooth function is the pointwise symbol of `δ₀`, which is linear over the
smooth functions. -/
theorem deformationOperatorSection_mem_differentialOperators_one
    (hL : HasAsdDeformationCommutator L) :
    deformationOperatorSection o L ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯
      (DeformationTargetSection o) 1 := by
  refine mem_differentialOperators_succ_iff.2 fun g ↦
    mem_differentialOperators_zero_iff.2 fun h s ↦ ContMDiffSection.ext fun x ↦ ?_
  apply deformationTargetFiberEval_injective o x
  have h₁ := deformationOperatorSection_commutator_eq_deformationSymbol hL g (h • s) x
  have h₂ := deformationOperatorSection_commutator_eq_deformationSymbol hL g s x
  rw [smulCommutator_apply_apply, smulCommutator_apply_apply, ContMDiffSection.smul_apply,
    (deformationTargetFiberEval o x).map_smul, h₁, h₂]
  simp

variable [T2Space M]

/-- **The principal symbol of an operator with the commutator of `δ₀`** at a covector `ξ ∈ T_x*M`
is the pointwise symbol `deformationSymbol ξ♯` of `δ₀`, in the geometric convention: it sends a
covector `β` to `(⟨ξ, β⟩, √2 (ξ ∧ β)⁺)`, read in `ℝ × ⋀² T_x M`. -/
theorem sectionPrincipalSymbol_deformationOperatorSection
    (hL : HasAsdDeformationCommutator L)
    {x : M} (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ)
    (β : TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x) :
    deformationTargetFiberEval o x
        (sectionPrincipalSymbol I hx
          ⟨deformationOperatorSection o L,
            deformationOperatorSection_mem_differentialOperators_one hL⟩ ξ β) =
      (letI := o.fact_finrank_tangentSpace x
       deformationSymbol (o.orientationAt x) (o.fact_finrank_tangentSpace x).out.symm
         (Riemannian.Tensor.rieszDual (I := I) x ξ)
         (Riemannian.Tensor.rieszDual (I := I) x
           ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ)
             (0 : Fin 1)).symm
             β))) := by
  obtain ⟨g, rfl⟩ : ∃ g : C^∞⟮I, M; ℝ⟯, mvfderiv I g x = ξ := ⟨_, mvfderiv_covectorLift hx ξ⟩
  obtain ⟨s, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I)
    (F := E [⋀^Fin 1]→L[ℝ] ℝ)
    (V := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Trivial M ℝ y) ∞ x β
  have h := deformationOperatorSection_commutator_eq_deformationSymbol hL g s x
  rw [ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.smul_apply] at h
  rw [ContMDiffSection.evalLinearMap_apply, sectionPrincipalSymbol_mvfderiv_of_order_one]
  exact h

/-- **An operator with the commutator of `δ₀` is elliptic**: its principal symbol
`deformationSymbol ξ♯` is injective at every nonzero covector, between the fibres
`Λ¹_x` and `Λ⁰_x ⊕ Λ⁺_x`, both of dimension four. -/
theorem isSectionElliptic_deformationOperatorSection
    (hL : HasAsdDeformationCommutator L) :
    IsSectionElliptic
      ⟨deformationOperatorSection o L,
        deformationOperatorSection_mem_differentialOperators_one hL⟩ := by
  refine isSectionElliptic_iff.2 fun x ↦ isSectionEllipticAt_iff.2 fun hx ξ hξ ↦ ?_
  let _ := o.fact_finrank_tangentSpace x
  refine sectionPrincipalSymbol_bijective_of_injective ?_ hx
    ((injective_iff_map_eq_zero _).2 fun β hβ ↦ ?_)
  · -- The fibres are modelled on `E`, the type underlying `TangentSpace I x`, so the Riesz
    -- isomorphism `T_x M ≃ T_x* M` at `x` computes the rank of `E →L[ℝ] ℝ`.
    have h4 : finrank ℝ (E →L[ℝ] ℝ) = 2 + 2 :=
      (Riemannian.Tensor.rieszDual (I := I) x).toLinearEquiv.finrank_eq.trans
        (o.fact_finrank_tangentSpace x).out
    simp [← (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
        (0 : Fin 1)).toLinearEquiv.finrank_eq,
      ← (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).toLinearEquiv.finrank_eq, h4]
  · have h := sectionPrincipalSymbol_deformationOperatorSection hL hx ξ β
    rw [hβ, map_zero, eq_comm, ← map_zero (deformationSymbol (o.orientationAt x)
      (o.fact_finrank_tangentSpace x).out.symm (Riemannian.Tensor.rieszDual (I := I) x ξ))] at h
    exact (LinearIsometryEquiv.map_eq_zero_iff _).1 ((LinearIsometryEquiv.map_eq_zero_iff _).1
      (deformationSymbol_injective _ _
        (fun h ↦ hξ ((LinearIsometryEquiv.map_eq_zero_iff _).1 h)) h))

/-! ### `δ₀` on sections -/

variable (o)

/-- **Taubes's Atiyah–Hitchin–Singer operator on sections**,
`δ₀ : Γ(Λ¹ T*M) → Γ(Λ⁰ T*M ⊕ Λ⁺)`, `δ₀(a) = (-d*a, √2 (da)⁺)`. -/
def asdDeformationSection :
    Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      DeformationTargetSection o :=
  deformationOperatorSection o (asdDeformationOperator o)

omit [T2Space M] in
/-- `δ₀` on sections is `δ₀` of the corresponding smooth forms. -/
@[simp]
theorem asdDeformationSection_apply
    (s : Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯) :
    asdDeformationSection o s =
      deformationTargetSectionEquiv o
        (asdDeformationOperator o (SmoothBundleForm.ofContMDiffSection s)) :=
  deformationOperatorSection_apply o _ s

omit [T2Space M] in
/-- `δ₀` is a differential operator of order at most one. -/
theorem asdDeformationSection_mem_differentialOperators_one :
    asdDeformationSection o ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯
      (DeformationTargetSection o) 1 :=
  deformationOperatorSection_mem_differentialOperators_one
    (hasAsdDeformationCommutator_asdDeformationOperator o)

variable {o} in
omit [T2Space M] in
/-- **An operator with the commutator of `δ₀` differs from `δ₀` by an operator of order zero**:
`L - δ₀` commutes with multiplication by smooth functions, so `L` is `δ₀` perturbed by a bundle
map. -/
theorem deformationOperatorSection_sub_asdDeformationSection_mem_differentialOperators_zero
    (hL : HasAsdDeformationCommutator L) :
    deformationOperatorSection o L - asdDeformationSection o ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯
        Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯
        (DeformationTargetSection o) 0 := by
  refine mem_differentialOperators_zero_iff.2 fun g s ↦ ?_
  rw [LinearMap.sub_apply, LinearMap.sub_apply, deformationOperatorSection_apply,
    deformationOperatorSection_apply, asdDeformationSection_apply, asdDeformationSection_apply,
    ← map_sub (deformationTargetSectionEquiv o), ← map_sub (deformationTargetSectionEquiv o),
    SmoothBundleForm.ofContMDiffSection_smul_eq_funSMulₗ, ← SmoothForm.wedge_ofFunction,
    sub_eq_sub_iff_sub_eq_sub.1 (hL _ _), ← map_sub (deformationTargetMulRight o _),
    deformationTargetSectionEquiv_deformationTargetMulRight]

/-- **The principal symbol of `δ₀`** at a covector `ξ ∈ T_x*M` is `deformationSymbol ξ♯`,
`β ↦ (⟨ξ, β⟩, √2 (ξ ∧ β)⁺)`, read in `ℝ × ⋀² T_x M`. -/
theorem sectionPrincipalSymbol_asdDeformationSection {x : M} (hx : I.IsInteriorPoint x)
    (ξ : TangentSpace I x →L[ℝ] ℝ) (β : TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x) :
    deformationTargetFiberEval o x
        (sectionPrincipalSymbol I hx
          ⟨asdDeformationSection o, asdDeformationSection_mem_differentialOperators_one o⟩ ξ β) =
      (letI := o.fact_finrank_tangentSpace x
       deformationSymbol (o.orientationAt x) (o.fact_finrank_tangentSpace x).out.symm
         (Riemannian.Tensor.rieszDual (I := I) x ξ)
         (Riemannian.Tensor.rieszDual (I := I) x
           ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ)
             (0 : Fin 1)).symm
             β))) :=
  sectionPrincipalSymbol_deformationOperatorSection
    (hasAsdDeformationCommutator_asdDeformationOperator o) hx ξ β

/-- **`δ₀` is elliptic.** -/
theorem isSectionElliptic_asdDeformationSection :
    IsSectionElliptic
      ⟨asdDeformationSection o, asdDeformationSection_mem_differentialOperators_one o⟩ :=
  isSectionElliptic_deformationOperatorSection
    (hasAsdDeformationCommutator_asdDeformationOperator o)

/-! ### The target rescaling on sections -/

/-- **The target rescaling on sections**: the rescaling `(g, η) ↦ (2 g, (√2 / 2) η)` of
`Ω⁰(M) × Ω⁺(M)` (`TauCeti.SeibergWitten.deformationTargetRescale`), which carries `δ₀` to the
abelian deformation operator `T`, read on the smooth sections of `Λ⁰ T*M ⊕ Λ⁺`. -/
def deformationTargetRescaleSection :
    DeformationTargetSection o ≃ₗ[ℝ] DeformationTargetSection o :=
  (deformationTargetSectionEquiv o).symm.trans
    ((deformationTargetRescale o).trans (deformationTargetSectionEquiv o))

omit [T2Space M] in
/-- The target rescaling acts on each fibre by `(g, η) ↦ (2 g, (√2 / 2) η)`. -/
@[simp]
theorem deformationTargetRescaleSection_apply (s : DeformationTargetSection o) (x : M) :
    deformationTargetRescaleSection o s x = ((2 : ℝ) • (s x).1, (√2 / 2 : ℝ) • (s x).2) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · simp [deformationTargetRescaleSection]
  · simp [deformationTargetRescaleSection]

omit [T2Space M] in
/-- The inverse of the target rescaling acts on each fibre by `(g, η) ↦ (2⁻¹ g, √2 η)`. -/
@[simp]
theorem deformationTargetRescaleSection_symm_apply (s : DeformationTargetSection o) (x : M) :
    (deformationTargetRescaleSection o).symm s x = ((2⁻¹ : ℝ) • (s x).1, √2 • (s x).2) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · simp [deformationTargetRescaleSection]
  · simp [deformationTargetRescaleSection]

omit [T2Space M] in
/-- The target rescaling commutes with multiplication by smooth functions: it is a differential
operator of order zero, a bundle map. -/
theorem deformationTargetRescaleSection_mem_differentialOperators_zero :
    (deformationTargetRescaleSection o).toLinearMap ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      (DeformationTargetSection o) (DeformationTargetSection o) 0 := by
  refine mem_differentialOperators_zero_iff.2 fun g s ↦ ContMDiffSection.ext fun x ↦ ?_
  refine Prod.ext ?_ (Subtype.ext ?_) <;> simp [smul_comm (g x)]

/-! ### The abelian deformation operator on sections -/

/-- **The abelian deformation operator on sections**, `T : Γ(Λ¹ T*M) → Γ(Λ⁰ T*M ⊕ Λ⁺)`,
`T(a) = (-2 d*a, (da)⁺)`. -/
def abelianDeformationSection :
    Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      DeformationTargetSection o :=
  deformationOperatorSection o (abelianDeformationOperator o)

omit [T2Space M] in
/-- `T` on sections is the operator `T` on smooth forms, read on sections. -/
theorem abelianDeformationSection_def :
    abelianDeformationSection o = deformationOperatorSection o (abelianDeformationOperator o) :=
  (rfl)

omit [T2Space M] in
/-- `T` on sections is `T` of the corresponding smooth forms. -/
@[simp]
theorem abelianDeformationSection_apply
    (s : Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯) :
    abelianDeformationSection o s =
      deformationTargetSectionEquiv o
        (abelianDeformationOperator o (SmoothBundleForm.ofContMDiffSection s)) :=
  deformationOperatorSection_apply o _ s

omit [T2Space M] in
/-- On sections, `T = R ∘ δ₀` for the target rescaling `R`. -/
theorem abelianDeformationSection_eq :
    abelianDeformationSection o =
      (deformationTargetRescaleSection o).toLinearMap ∘ₗ asdDeformationSection o := by
  ext s : 1
  simp [deformationTargetRescaleSection, ← deformationTargetRescale_comp_asdDeformationOperator]

omit [T2Space M] in
/-- `T` on sections is a differential operator of order at most one. -/
theorem abelianDeformationSection_mem_differentialOperators_one :
    abelianDeformationSection o ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯
      (DeformationTargetSection o) 1 := by
  rw [abelianDeformationSection_eq]
  exact comp_mem_differentialOperators
    (deformationTargetRescaleSection_mem_differentialOperators_zero o)
    (asdDeformationSection_mem_differentialOperators_one o)

omit [T2Space M] in
/-- The abelian deformation operator on sections has the index of `T` on smooth forms. -/
@[simp]
theorem index_abelianDeformationSection :
    (abelianDeformationSection o).index = (abelianDeformationOperator o).index :=
  index_deformationOperatorSection o _

/-- **The target rescaling is elliptic**: an operator of order zero acting on each fibre through
the bijection `(g, η) ↦ (2 g, (√2 / 2) η)`. -/
theorem isSectionElliptic_deformationTargetRescaleSection :
    IsSectionElliptic
      ⟨(deformationTargetRescaleSection o).toLinearMap,
        deformationTargetRescaleSection_mem_differentialOperators_zero o⟩ :=
  isSectionElliptic_iff.2 fun x ↦ isSectionEllipticAt_of_apply_eq
    ((LinearEquiv.smulOfNeZero ℝ _ (2 : ℝ) two_ne_zero).prodCongr
      (LinearEquiv.smulOfNeZero ℝ _ (√2 / 2 : ℝ) (by positivity))).bijective fun s ↦ by simp

/-- **The abelian deformation operator is elliptic**: it is `δ₀` followed by the target rescaling,
an elliptic operator of order zero. -/
theorem isSectionElliptic_abelianDeformationSection :
    IsSectionElliptic
      ⟨abelianDeformationSection o, abelianDeformationSection_mem_differentialOperators_one o⟩ := by
  have h := (isSectionElliptic_deformationTargetRescaleSection o).comp
    (isSectionElliptic_asdDeformationSection o)
  convert h using 2
  exact abelianDeformationSection_eq o

end SeibergWitten

end TauCeti
