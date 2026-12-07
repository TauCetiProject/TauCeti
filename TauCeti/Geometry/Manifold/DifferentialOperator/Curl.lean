/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Codifferential
public import TauCeti.Geometry.Manifold.DifferentialOperator.Elliptic
public import TauCeti.Geometry.Manifold.DifferentialOperator.ExteriorDerivative
public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Section
public import TauCeti.Geometry.Manifold.DifferentialOperator.Section
public import TauCeti.Geometry.Manifold.Riemannian.Curl
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Dual

/-!
# The curl as a differential operator on one-forms

On an oriented Riemannian manifold `M` of dimension `3`, the curl `curl α = ⋆dα` of smooth real
one-forms (`TauCeti.SmoothForm.curl`) acts on the smooth sections of the bundle `T*M = Λ¹ T*M`
(`TauCeti.curlSection`). This file places it in the theory of differential operators between
sections of vector bundles, in Grothendieck's sense of iterated commutators with multiplication by
smooth functions (`TauCeti.differentialOperators`), and computes its principal symbol, as is done
for the exterior derivative and the codifferential in
`TauCeti.Geometry.Manifold.DifferentialOperator.ExteriorDerivative` and
`TauCeti.Geometry.Manifold.DifferentialOperator.Codifferential`.

By the Leibniz rule `curl (f α) = f curl α + ⋆(df ∧ α)` (`TauCeti.curlSection_smul_apply`), the
commutator `[curl, f]` is the fibrewise map `⋆(df ∧ ·)`, so the curl is a differential operator of
order at most one (`TauCeti.curlSection_mem_differentialOperators_one`). Its principal symbol at a
covector `ξ ∈ T_x*M`, in the geometric convention, is

`σ_geom(curl)(ξ) α = ⋆(ξ ∧ α)`

(`TauCeti.sectionPrincipalSymbol_curlSection_apply`), the cross product with `ξ` on `ℝ³`; in the
Fourier convention it is `i ⋆(ξ ∧ ·)`. Since `ξ ∧ ξ = 0`, this symbol kills `ξ` itself
(`TauCeti.sectionPrincipalSymbol_curlSection_apply_self`), so **the curl is not elliptic** at any
interior point (`TauCeti.not_isSectionEllipticAt_curlSection`).

The curl is nevertheless a square root of part of the Hodge Laplacian. On sections,
`curl ∘ curl = d* ∘ d` (`TauCeti.curlSection_comp_curlSection`), so the Hodge Laplacian of one-forms
splits as `curl ∘ curl + d ∘ d* = Δ`
(`TauCeti.curlSection_comp_curlSection_add_mextDerivSection_comp_codifferentialSection`). On
symbols this is the identity `ξ × (ξ × α) = ⟪ξ, α⟫ ξ - ‖ξ‖² α` of the cross product:

`σ_geom(curl)(ξ)² α = α(ξ♯) ξ - ‖ξ‖² α`,

where `ξ♯` is the vector dual to `ξ` for the metric
(`TauCeti.sectionPrincipalSymbol_curlSection_sectionPrincipalSymbol_curlSection_apply`). So at a
nonzero covector `ξ` the kernel of the symbol is exactly the line spanned by `ξ`
(`TauCeti.ker_sectionPrincipalSymbol_curlSection`): the curl fails to be elliptic only in the
direction of `ξ`.

## Main definitions

* `TauCeti.curlSection`: the curl `Γ(T*M) → Γ(T*M)` of an oriented Riemannian three-manifold.

## Main results

* `TauCeti.ofContMDiffSection_curlSection`: the curl on sections is the curl of the
  corresponding smooth one-forms.
* `TauCeti.curlSection_comp_mextDerivSection`: gradients are curl-free, `curl ∘ d = 0`.
* `TauCeti.curlSection_smul_apply`: the Leibniz rule `curl (f α) = f curl α + ⋆(df ∧ α)`.
* `TauCeti.curlSection_mem_differentialOperators_one`: the curl has order at most one.
* `TauCeti.tsupport_curlSection_apply_subset`: the curl does not enlarge supports.
* `TauCeti.sectionPrincipalSymbol_curlSection_apply`: its principal symbol at `ξ` is `⋆(ξ ∧ ·)`.
* `TauCeti.sectionPrincipalSymbol_curlSection_apply_self`: the symbol at `ξ` kills `ξ`.
* `TauCeti.not_isSectionEllipticAt_curlSection`, `TauCeti.not_isSectionElliptic_curlSection`: the
  curl is not elliptic.
* `TauCeti.curlSection_comp_curlSection`, `TauCeti.curlSection_curlSection`: `curl ∘ curl = d* ∘ d`
  on sections.
* `TauCeti.curlSection_comp_curlSection_add_mextDerivSection_comp_codifferentialSection`: the
  Hodge Laplacian of one-forms is `curl ∘ curl + d ∘ d* = Δ`.
* `TauCeti.sectionPrincipalSymbol_curlSection_sectionPrincipalSymbol_curlSection_apply`: the
  square of the symbol is `α ↦ α(ξ♯) ξ - ‖ξ‖² α`.
* `TauCeti.ker_sectionPrincipalSymbol_curlSection`: at a nonzero covector `ξ` the kernel of the
  symbol is the line spanned by `ξ`.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1 and Exercise 6.2.
* I. Kolář, P. W. Michor, J. Slovák, *Natural operations in differential geometry*, Springer,
  1993, §19 (local operators and their symbols).
-/

public section

noncomputable section

open Bundle Riemannian.Tensor
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (o : Manifold.Orientation I M (Fin 3))

/-- **The curl** `Γ(T*M) → Γ(T*M)` on the smooth sections of the bundle of real one-forms of an
oriented Riemannian three-manifold, whose fibre at `x` is `T_x M [⋀^Fin 1]→L[ℝ] ℝ`: the curl
`TauCeti.SmoothForm.curl` of the corresponding smooth one-forms. -/
def curlSection :
    Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯ where
  toFun s := (SmoothForm.curl o (SmoothBundleForm.ofContMDiffSection s)).toContMDiffSection
  map_add' s t := by
    ext x : 1
    simp
  map_smul' c s := by
    ext x : 1
    simp

/-- The value of `curl s` at `x` is the value of the curl of the smooth one-form `s`. -/
@[simp]
theorem curlSection_apply
    (s : Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯)
    (x : M) :
    curlSection o s x = (SmoothForm.curl o (SmoothBundleForm.ofContMDiffSection s)).val x :=
  SmoothForm.toContMDiffSection_apply _ x

/-- The section `curl s` is the curl of the smooth one-form `s`. -/
@[simp]
theorem ofContMDiffSection_curlSection
    (s : Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯) :
    SmoothBundleForm.ofContMDiffSection (curlSection o s) =
      SmoothForm.curl o (SmoothBundleForm.ofContMDiffSection s) :=
  Subtype.ext (funext fun x ↦ by
    rw [SmoothBundleForm.coe_ofContMDiffSection, curlSection_apply])

/-- **Gradients are curl-free**: `curl ∘ d = 0` on the smooth sections of the form bundles. -/
@[simp]
theorem curlSection_comp_mextDerivSection : curlSection o ∘ₗ mextDerivSection I M 0 = 0 := by
  ext s x : 2
  simp [SmoothForm.curl_mextDerivₗ]

/-- `curl (d s) = 0` for every smooth section `s` of `Λ⁰ T*M`. -/
@[simp]
theorem curlSection_mextDerivSection
    (s : Cₛ^∞⟮I; E [⋀^Fin 0]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x⟯) :
    curlSection o (mextDerivSection I M 0 s) = 0 :=
  LinearMap.congr_fun (curlSection_comp_mextDerivSection o) s

/-- **The Leibniz rule for the curl** `curl (f α) = f curl α + ⋆(df ∧ α)` for a smooth function `f`
and a smooth section `α` of `T*M`, where `df` at `x` is the one-form `mvfderiv I f x`. -/
theorem curlSection_smul_apply (f : C^∞⟮I, M; ℝ⟯)
    (s : Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯)
    (x : M) :
    curlSection o (f • s) x =
      f x • curlSection o s x + formHodgeStarCLM o (k := 2) (l := 1) rfl x
        ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
          (mvfderiv I f x)).wedge (s x)) := by
  rw [curlSection_apply, curlSection_apply, SmoothBundleForm.ofContMDiffSection_smul_eq_funSMulₗ,
    ← mextDeriv_ofFunction]
  simpa only [SmoothBundleForm.coe_ofContMDiffSection] using
    congrFun (SmoothForm.coe_curl_funSMulₗ o f (SmoothBundleForm.ofContMDiffSection s)) x

/-- **The curl is a differential operator of order at most one**: by the Leibniz rule, its
commutator with multiplication by a smooth function `f` is `⋆(df ∧ ·)`, which is linear over the
smooth functions. -/
theorem curlSection_mem_differentialOperators_one :
    curlSection o ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯
      Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯ 1 := by
  refine mem_differentialOperators_succ_iff.2 fun a ↦
    mem_differentialOperators_zero_iff.2 fun b s ↦ ContMDiffSection.ext fun x ↦ ?_
  simp only [smulCommutator_apply_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    ContMDiffSection.smul_apply, curlSection_smul_apply,
    ContinuousAlternatingMap.wedge_smul_right, map_smul]
  module

/-- The curl does not enlarge supports. -/
theorem tsupport_curlSection_apply_subset [T2Space M]
    (s : Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯) :
    (curlSection o s).tsupport ⊆ s.tsupport :=
  tsupport_differentialOperators_section_apply_subset
    (curlSection_mem_differentialOperators_one o) s

/-- **The principal symbol of the curl** at a covector `ξ ∈ T_x*M` is
`σ_geom(curl)(ξ) α = ⋆(ξ ∧ α)`, the Hodge star of the wedge of the one-form `ξ` with `α`: the cross
product with `ξ`. -/
@[simp]
theorem sectionPrincipalSymbol_curlSection_apply [T2Space M] {x : M} (hx : I.IsInteriorPoint x)
    (ξ : TangentSpace I x →L[ℝ] ℝ) (α : TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x) :
    sectionPrincipalSymbol I hx ⟨curlSection o, curlSection_mem_differentialOperators_one o⟩ ξ α =
      formHodgeStarCLM o (k := 2) (l := 1) rfl x
        ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) ξ).wedge
          α) := by
  obtain ⟨f, rfl⟩ : ∃ f : C^∞⟮I, M; ℝ⟯, mvfderiv I f x = ξ := ⟨_, mvfderiv_covectorLift hx ξ⟩
  obtain ⟨s, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I)
    (F := E [⋀^Fin 1]→L[ℝ] ℝ)
    (V := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Trivial M ℝ y) ∞ x α
  rw [ContMDiffSection.evalLinearMap_apply, sectionPrincipalSymbol_mvfderiv_of_order_one,
    curlSection_smul_apply, add_sub_cancel_left]

/-- **The principal symbol of the curl at `ξ` kills `ξ`**: `σ_geom(curl)(ξ) ξ = ⋆(ξ ∧ ξ) = 0`,
since `ξ ∧ ξ = 0`. At a nonzero covector `ξ` the one-form `ξ` is nonzero, so the symbol is not
injective there (`TauCeti.not_isSectionEllipticAt_curlSection`). -/
theorem sectionPrincipalSymbol_curlSection_apply_self [T2Space M] {x : M} (hx : I.IsInteriorPoint x)
    (ξ : TangentSpace I x →L[ℝ] ℝ) :
    sectionPrincipalSymbol I hx ⟨curlSection o, curlSection_mem_differentialOperators_one o⟩ ξ
      (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) ξ) = 0 := by
  rw [sectionPrincipalSymbol_curlSection_apply, ContinuousAlternatingMap.wedge_self_of_odd odd_one,
    map_zero]

/-! ### Non-ellipticity -/

/-- **The curl is not elliptic** at any interior point `x`: at every nonzero covector `ξ` its
principal symbol `⋆(ξ ∧ ·)` kills the nonzero one-form `ξ`, so it is not injective. -/
theorem not_isSectionEllipticAt_curlSection [T2Space M] {x : M} (hx : I.IsInteriorPoint x) :
    ¬IsSectionEllipticAt ⟨curlSection o, curlSection_mem_differentialOperators_one o⟩ x := by
  -- The tangent spaces have dimension `3`, so there is a nonzero covector `ξ`.
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_eq_succ (n := 2) (by simpa using o.card_eq.symm)
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : TangentSpace I x →L[ℝ] ℝ)
  have hne : ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) ξ ≠ 0 :=
    fun h0 ↦ hξ (ContinuousLinearMap.ext fun v ↦ by simpa using congr($h0 fun _ ↦ v))
  exact fun h ↦ hne ((h.sectionPrincipalSymbol_bijective hx hξ).injective (by
    rw [sectionPrincipalSymbol_curlSection_apply_self, map_zero]))

/-- **The curl is not elliptic** on a nonempty oriented Riemannian three-manifold without
boundary. -/
theorem not_isSectionElliptic_curlSection [T2Space M] [BoundarylessManifold I M] [Nonempty M] :
    ¬IsSectionElliptic ⟨curlSection o, curlSection_mem_differentialOperators_one o⟩ := fun h ↦
  not_isSectionEllipticAt_curlSection o BoundarylessManifold.isInteriorPoint
    (isSectionElliptic_iff.1 h (Classical.arbitrary M))

/-! ### The curl and the Hodge Laplacian -/

/-- **The curl of the curl** is `curl ∘ curl = d* ∘ d` on the smooth sections of `T*M`. -/
theorem curlSection_comp_curlSection :
    curlSection o ∘ₗ curlSection o =
      codifferentialSection o (k := 1) (l := 1) rfl ∘ₗ mextDerivSection I M 1 := by
  refine LinearMap.ext fun s ↦ SmoothBundleForm.ofContMDiffSection_injective ?_
  simp [SmoothForm.curl_curl]

/-- `curl (curl s) = d* (d s)` for every smooth section `s` of `T*M`. -/
theorem curlSection_curlSection
    (s : Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯) :
    curlSection o (curlSection o s) =
      codifferentialSection o (k := 1) (l := 1) rfl (mextDerivSection I M 1 s) :=
  LinearMap.congr_fun (curlSection_comp_curlSection o) s

/-- **The Hodge Laplacian of one-forms through the curl**: `curl ∘ curl + d ∘ d* = Δ` on the smooth
sections of `T*M`, the form version of `∇ × ∇ × X - ∇(∇ · X) = -∇²X`. -/
theorem curlSection_comp_curlSection_add_mextDerivSection_comp_codifferentialSection :
    curlSection o ∘ₗ curlSection o +
        mextDerivSection I M 0 ∘ₗ codifferentialSection o (k := 0) (l := 2) rfl =
      hodgeLaplacianSection o (k := 1) (l := 2) rfl := by
  refine LinearMap.ext fun s ↦ SmoothBundleForm.ofContMDiffSection_injective ?_
  simp [← SmoothForm.curl_curl_add_mextDerivₗ_codifferential]

/-- **The square of the principal symbol of the curl** at a covector `ξ ∈ T_x*M` is
`σ_geom(curl)(ξ)² α = α(ξ♯) ξ - ‖ξ‖² α`, where `ξ♯` is the vector dual to `ξ` for the metric: the
identity `ξ × (ξ × α) = ⟪ξ, α⟫ ξ - ‖ξ‖² α` of the cross product. -/
theorem sectionPrincipalSymbol_curlSection_sectionPrincipalSymbol_curlSection_apply [T2Space M]
    {x : M} (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ)
    (α : TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x) :
    sectionPrincipalSymbol I hx ⟨curlSection o, curlSection_mem_differentialOperators_one o⟩ ξ
        (sectionPrincipalSymbol I hx ⟨curlSection o, curlSection_mem_differentialOperators_one o⟩
          ξ α) =
      α ![rieszDual x ξ] •
          ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) ξ -
        ‖ξ‖ ^ 2 • α := by
  -- Principal symbols multiply, so `curl ∘ curl = d* ∘ d` gives `σ(curl)² = σ(d*) σ(d)`.
  have h := sectionPrincipalSymbol_comp hx
    ⟨curlSection o, curlSection_mem_differentialOperators_one o⟩
    ⟨curlSection o, curlSection_mem_differentialOperators_one o⟩ ξ
  have h' := sectionPrincipalSymbol_comp hx
    ⟨codifferentialSection o (k := 1) (l := 1) rfl,
      codifferentialSection_mem_differentialOperators_one o rfl⟩
    ⟨mextDerivSection I M 1, mextDerivSection_mem_differentialOperators_one I M 1⟩ ξ
  simp only [curlSection_comp_curlSection] at h
  rw [← LinearMap.comp_apply, ← h, h']
  -- `σ(d*)(ξ) (ξ ∧ α) = -ι_(ξ♯) (ξ ∧ α)`, evaluated on a single vector `w`.
  ext v
  obtain ⟨w, rfl⟩ : ∃ w, v = ![w] := ⟨v 0, by ext i; fin_cases i; rfl⟩
  simp [sectionPrincipalSymbol_mextDerivSection_apply, norm_sq_eq_apply_rieszDual]
  ring

/-- **The kernel of the principal symbol of the curl** at a nonzero covector `ξ` is the line
spanned by the one-form `ξ`. -/
theorem ker_sectionPrincipalSymbol_curlSection [T2Space M] {x : M} (hx : I.IsInteriorPoint x)
    {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    LinearMap.ker
        (sectionPrincipalSymbol I hx ⟨curlSection o, curlSection_mem_differentialOperators_one o⟩
          ξ) =
      ℝ ∙ (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) ξ :
        TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x) := by
  refine le_antisymm (fun α hα ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
    (sectionPrincipalSymbol_curlSection_apply_self o hx ξ))
  -- If `σ(curl)(ξ) α = 0`, the square identity gives `‖ξ‖² α = α(ξ♯) ξ`.
  have h := sectionPrincipalSymbol_curlSection_sectionPrincipalSymbol_curlSection_apply o hx ξ α
  rw [LinearMap.mem_ker.1 hα, map_zero, eq_comm, sub_eq_zero] at h
  have hn : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 fun h0 ↦ hξ ((ContinuousLinearMap.opNorm_zero_iff ξ).1 h0)
  refine Submodule.mem_span_singleton.2 ⟨(‖ξ‖ ^ 2)⁻¹ * α ![rieszDual x ξ], ?_⟩
  rw [mul_smul, h, inv_smul_smul₀ hn]

end TauCeti
