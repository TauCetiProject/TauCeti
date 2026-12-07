/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Codifferential
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The de Rham operator `d + d*` as a differential operator between form bundles

Let `M` be an oriented Riemannian manifold of dimension `m`. The de Rham operator `d + d*` acts on
forms of all degrees (`TauCeti.SmoothForm.deRhamOperator`). On a `(k + 1)`-form `β` its value has
the two components `d*β` and `dβ`, of degrees `k` and `k + 2`; conversely the degree `k + 1`
component of `(d + d*)(α + γ)`, for forms `α` and `γ` of degrees `k` and `k + 2`, is `dα + d*γ`.
This file studies these two pieces as differential operators between the smooth sections of the
form bundles `Λʲ T*M`, in Grothendieck's sense of iterated commutators with multiplication by
smooth functions (`TauCeti.differentialOperators`), with the sections of `Λᵏ T*M ⊕ Λᵏ⁺² T*M` those
of the direct-sum bundle `Λᵏ T*M ×ᵇ Λᵏ⁺² T*M`:

* `d + d* : Γ(Λᵏ T*M ⊕ Λᵏ⁺² T*M) → Γ(Λᵏ⁺¹ T*M)`, `(α, γ) ↦ dα + d*γ`
  (`TauCeti.mextDerivCoprodCodifferentialSection`);
* `d* + d : Γ(Λᵏ⁺¹ T*M) → Γ(Λᵏ T*M ⊕ Λᵏ⁺² T*M)`, `β ↦ (d*β, dβ)`
  (`TauCeti.codifferentialProdMextDerivSection`).

Both are differential operators of order at most one, and their geometric principal symbols at a
covector `ξ ∈ T_x*M` are assembled from those of `d` and `d*`
(`TauCeti.sectionPrincipalSymbol_mextDerivSection_apply`,
`TauCeti.sectionPrincipalSymbol_codifferentialSection_apply`):

`σ(d + d*)(ξ) (α, γ) = ξ ∧ α - ι_(ξ♯) γ`,  `σ(d* + d)(ξ) β = (-ι_(ξ♯) β, ξ ∧ β)`.

Since `d d = 0` and `d* d* = 0`, the two composites are

* `(d + d*) ∘ (d* + d) = d d* + d* d = Δ`, the Hodge Laplacian of `(k + 1)`-forms, in every degree;
  it is of Laplace type, so the symbol of `d + d*` is surjective and that of `d* + d` is injective
  at every nonzero covector;
* `(d* + d) ∘ (d + d*) = d* d ⊕ d d*`, block diagonal.

The second composite is the Hodge Laplacian only when `d* d` and `d d*` are, that is when `k = 0`
and `k + 2` is the top degree. So on an oriented Riemannian **surface**, where `Λ⁰ ⊕ Λ²` and `Λ¹`
are the even and odd forms and these two operators are the de Rham operator on even and on odd
forms, both composites are of Laplace type, and both operators are **elliptic**
(`TauCeti.isSectionElliptic_mextDerivCoprodCodifferentialSection`,
`TauCeti.isSectionElliptic_codifferentialProdMextDerivSection`). In higher dimensions the ranks
of `Λᵏ ⊕ Λᵏ⁺²` and `Λᵏ⁺¹` differ in general, and the folded operator of the whole de Rham complex
needs all even degrees at once.

## Main definitions

* `TauCeti.mextDerivCoprodCodifferentialSection`: `(α, γ) ↦ dα + d*γ`.
* `TauCeti.codifferentialProdMextDerivSection`: `β ↦ (d*β, dβ)`.

## Main results

* `TauCeti.mextDerivCoprodCodifferentialSection_mem_differentialOperators_one`,
  `TauCeti.codifferentialProdMextDerivSection_mem_differentialOperators_one`: both have order at
  most one.
* `TauCeti.sectionPrincipalSymbol_mextDerivCoprodCodifferentialSection_apply`,
  `TauCeti.sectionPrincipalSymbol_codifferentialProdMextDerivSection_apply`: their principal
  symbols.
* `TauCeti.mextDerivCoprodCodifferentialSection_comp_codifferentialProdMextDerivSection`,
  `TauCeti.codifferentialProdMextDerivSection_comp_mextDerivCoprodCodifferentialSection`: the two
  composites.
* `TauCeti.isSectionLaplaceType_mextDerivCoprodCodifferentialSection_comp`,
  `TauCeti.surjective_sectionPrincipalSymbol_mextDerivCoprodCodifferentialSection`,
  `TauCeti.injective_sectionPrincipalSymbol_codifferentialProdMextDerivSection`: the first
  composite is of Laplace type, in every degree.
* `TauCeti.isSectionLaplaceType_codifferentialProdMextDerivSection_comp`,
  `TauCeti.isSectionElliptic_mextDerivCoprodCodifferentialSection`,
  `TauCeti.isSectionElliptic_codifferentialProdMextDerivSection`: on an oriented Riemannian
  surface the second composite is of Laplace type too, and both operators are elliptic.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Springer GTM 94,
  §§6.1–6.2 (the operator `d + d*`, its symbol and the Hodge Laplacian).
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press (1989),
  Chapter II, §5 (the operator `d + d*` on forms of even and odd degree).
-/

public section

noncomputable section

open Bundle ContMDiffSection
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section General

variable {m k l : ℕ} (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + 1 + l = m)

/-- **The operator `d + d*` into `(k + 1)`-forms**, `Γ(Λᵏ T*M ⊕ Λᵏ⁺² T*M) → Γ(Λᵏ⁺¹ T*M)`,
`(α, γ) ↦ dα + d*γ`, on an oriented Riemannian manifold of dimension `m = k + 2 + l`. The
sections of `Λᵏ T*M ⊕ Λᵏ⁺² T*M` are those of the direct-sum bundle `Λᵏ T*M ×ᵇ Λᵏ⁺² T*M`. -/
def mextDerivCoprodCodifferentialSection :
    Cₛ^∞⟮I; (E [⋀^Fin k]→L[ℝ] ℝ) × (E [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ),
        (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) ×ᵇ
          (fun x : M ↦ TangentSpace I x [⋀^Fin (k + 1 + 1)]→L[ℝ] Trivial M ℝ x)⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; E [⋀^Fin (k + 1)]→L[ℝ] ℝ,
        fun x : M ↦ TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯ :=
  mextDerivSection I M k ∘ₗ fstLinearMap ℝ I _ _ ∞ _ _ +
    codifferentialSection o hkl ∘ₗ sndLinearMap ℝ I _ _ ∞ _ _

/-- The value of `d + d*` on a section `(α, γ)` is `dα + d*γ`. -/
@[simp]
theorem mextDerivCoprodCodifferentialSection_apply
    (s : Cₛ^∞⟮I; (E [⋀^Fin k]→L[ℝ] ℝ) × (E [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ),
        (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) ×ᵇ
          (fun x : M ↦ TangentSpace I x [⋀^Fin (k + 1 + 1)]→L[ℝ] Trivial M ℝ x)⟯) :
    mextDerivCoprodCodifferentialSection o hkl s =
      mextDerivSection I M k (fstLinearMap ℝ I _ _ ∞ _ _ s) +
        codifferentialSection o hkl (sndLinearMap ℝ I _ _ ∞ _ _ s) :=
  (rfl)

/-- `d + d*` is a differential operator of order at most one, since `d` and `d*` are and the
projections onto `α` and `γ` are linear over the smooth functions. -/
theorem mextDerivCoprodCodifferentialSection_mem_differentialOperators_one :
    mextDerivCoprodCodifferentialSection o hkl ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ 1 :=
  add_mem
    (comp_mem_differentialOperators (mextDerivSection_mem_differentialOperators_one I M k)
      (mem_differentialOperators_zero_iff.2 fun a s ↦ by ext x; simp))
    (comp_mem_differentialOperators (codifferentialSection_mem_differentialOperators_one o hkl)
      (mem_differentialOperators_zero_iff.2 fun a s ↦ by ext x; simp))

/-- **The operator `d* + d` on `(k + 1)`-forms**, `Γ(Λᵏ⁺¹ T*M) → Γ(Λᵏ T*M ⊕ Λᵏ⁺² T*M)`,
`β ↦ (d*β, dβ)`, on an oriented Riemannian manifold of dimension `m = k + 2 + l`: the de Rham
operator on `(k + 1)`-forms, with its components of degrees `k` and `k + 2`. -/
def codifferentialProdMextDerivSection :
    Cₛ^∞⟮I; E [⋀^Fin (k + 1)]→L[ℝ] ℝ,
        fun x : M ↦ TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; (E [⋀^Fin k]→L[ℝ] ℝ) × (E [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ),
        (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) ×ᵇ
          (fun x : M ↦ TangentSpace I x [⋀^Fin (k + 1 + 1)]→L[ℝ] Trivial M ℝ x)⟯ :=
  inlLinearMap ℝ I _ _ ∞ _ _ ∘ₗ codifferentialSection o (l := l + 1) (by omega) +
    inrLinearMap ℝ I _ _ ∞ _ _ ∘ₗ mextDerivSection I M (k + 1)

/-- The `Λᵏ T*M` component of `(d* + d) β` is `d*β`. -/
@[simp]
theorem fstLinearMap_codifferentialProdMextDerivSection
    (s : Cₛ^∞⟮I; E [⋀^Fin (k + 1)]→L[ℝ] ℝ,
        fun x : M ↦ TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯) :
    fstLinearMap ℝ I _ _ ∞ _ _ (codifferentialProdMextDerivSection o hkl s) =
      codifferentialSection o (l := l + 1) (by omega) s := by
  ext x
  simp [codifferentialProdMextDerivSection]

/-- The `Λᵏ⁺² T*M` component of `(d* + d) β` is `dβ`. -/
@[simp]
theorem sndLinearMap_codifferentialProdMextDerivSection
    (s : Cₛ^∞⟮I; E [⋀^Fin (k + 1)]→L[ℝ] ℝ,
        fun x : M ↦ TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯) :
    sndLinearMap ℝ I _ _ ∞ _ _ (codifferentialProdMextDerivSection o hkl s) =
      mextDerivSection I M (k + 1) s := by
  ext x
  simp [codifferentialProdMextDerivSection]

/-- `d* + d` is a differential operator of order at most one. -/
theorem codifferentialProdMextDerivSection_mem_differentialOperators_one :
    codifferentialProdMextDerivSection o hkl ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ _ _ 1 :=
  add_mem
    (comp_mem_differentialOperators (m := 0)
      (mem_differentialOperators_zero_iff.2 fun a s ↦ by ext x <;> simp)
      (codifferentialSection_mem_differentialOperators_one o _))
    (comp_mem_differentialOperators (m := 0)
      (mem_differentialOperators_zero_iff.2 fun a s ↦ by ext x <;> simp)
      (mextDerivSection_mem_differentialOperators_one I M (k + 1)))

/-- `(d + d*) ∘ (d* + d) = d d* + d* d` is the Hodge Laplacian of `(k + 1)`-forms. -/
theorem mextDerivCoprodCodifferentialSection_comp_codifferentialProdMextDerivSection :
    mextDerivCoprodCodifferentialSection o hkl ∘ₗ codifferentialProdMextDerivSection o hkl =
      hodgeLaplacianSection o (k := k + 1) (l := l + 1) (by omega) := by
  rw [hodgeLaplacianSection_add_one_add_one_eq_comp_add_comp o (by omega) hkl]
  ext s : 1
  simp [add_comm]

/-- `(d* + d) ∘ (d + d*)` is the block diagonal operator `d* d ⊕ d d*`: the cross terms `d d` and
`d* d*` vanish. -/
theorem codifferentialProdMextDerivSection_comp_mextDerivCoprodCodifferentialSection :
    codifferentialProdMextDerivSection o hkl ∘ₗ mextDerivCoprodCodifferentialSection o hkl =
      blockLinearMap (codifferentialSection o (l := l + 1) (by omega) ∘ₗ mextDerivSection I M k) 0
        0 (mextDerivSection I M (k + 1) ∘ₗ codifferentialSection o hkl) := by
  refine LinearMap.ext fun s ↦ prod_ext (𝕜' := ℝ) ?_ ?_
  · simp
  · simp

section PrincipalSymbol

variable [T2Space M] {x : M}

/-- **The principal symbol of `d + d*`** is the sum of those of `d` and `d*`:
`σ(d + d*)(ξ) (α, γ) = ξ ∧ α - ι_(ξ♯) γ`. -/
@[simp]
theorem sectionPrincipalSymbol_mextDerivCoprodCodifferentialSection_apply
    (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ)
    (p : (TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) ×
      (TangentSpace I x [⋀^Fin (k + 1 + 1)]→L[ℝ] Trivial M ℝ x)) :
    sectionPrincipalSymbol I hx ⟨mextDerivCoprodCodifferentialSection o hkl,
        mextDerivCoprodCodifferentialSection_mem_differentialOperators_one o hkl⟩ ξ p =
      sectionPrincipalSymbol I hx
          ⟨mextDerivSection I M k, mextDerivSection_mem_differentialOperators_one I M k⟩ ξ p.1 +
        sectionPrincipalSymbol I hx ⟨codifferentialSection o hkl,
          codifferentialSection_mem_differentialOperators_one o hkl⟩ ξ p.2 := by
  obtain ⟨f, rfl⟩ : ∃ f : C^∞⟮I, M; ℝ⟯, mvfderiv I f x = ξ := ⟨_, mvfderiv_covectorLift hx ξ⟩
  obtain ⟨s, rfl⟩ := evalLinearMap_surjective (I := I)
    (F := (E [⋀^Fin k]→L[ℝ] ℝ) × (E [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ))
    (V := (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M ℝ y) ×ᵇ
      (fun y : M ↦ TangentSpace I y [⋀^Fin (k + 1 + 1)]→L[ℝ] Trivial M ℝ y)) ∞ x p
  rw [evalLinearMap_apply, ← fstLinearMap_apply (𝕜' := ℝ), ← sndLinearMap_apply (𝕜' := ℝ),
    sectionPrincipalSymbol_mvfderiv_of_order_one, sectionPrincipalSymbol_mvfderiv_of_order_one,
    sectionPrincipalSymbol_mvfderiv_of_order_one]
  have h₁ : fstLinearMap ℝ I _ _ ∞ _ _ (f • s) = f • fstLinearMap ℝ I _ _ ∞ _ _ s := by
    ext y
    simp
  have h₂ : sndLinearMap ℝ I _ _ ∞ _ _ (f • s) = f • sndLinearMap ℝ I _ _ ∞ _ _ s := by
    ext y
    simp
  rw [mextDerivCoprodCodifferentialSection_apply, mextDerivCoprodCodifferentialSection_apply, h₁,
    h₂, ContMDiffSection.coe_add, ContMDiffSection.coe_add, Pi.add_apply, Pi.add_apply, smul_add]
  abel

/-- **The principal symbol of `d* + d`** is `σ(d* + d)(ξ) β = (-ι_(ξ♯) β, ξ ∧ β)`. -/
@[simp]
theorem sectionPrincipalSymbol_codifferentialProdMextDerivSection_apply
    (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ)
    (β : TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x) :
    sectionPrincipalSymbol I hx ⟨codifferentialProdMextDerivSection o hkl,
        codifferentialProdMextDerivSection_mem_differentialOperators_one o hkl⟩ ξ β =
      (sectionPrincipalSymbol I hx ⟨codifferentialSection o (l := l + 1) (by omega),
          codifferentialSection_mem_differentialOperators_one o _⟩ ξ β,
        sectionPrincipalSymbol I hx ⟨mextDerivSection I M (k + 1),
          mextDerivSection_mem_differentialOperators_one I M (k + 1)⟩ ξ β) := by
  obtain ⟨f, rfl⟩ : ∃ f : C^∞⟮I, M; ℝ⟯, mvfderiv I f x = ξ := ⟨_, mvfderiv_covectorLift hx ξ⟩
  obtain ⟨s, rfl⟩ := evalLinearMap_surjective (I := I)
    (F := E [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (V := fun y : M ↦ TangentSpace I y [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ y) ∞ x β
  rw [evalLinearMap_apply, sectionPrincipalSymbol_mvfderiv_of_order_one,
    sectionPrincipalSymbol_mvfderiv_of_order_one, sectionPrincipalSymbol_mvfderiv_of_order_one]
  ext <;> simp [codifferentialProdMextDerivSection]

/-- **`(d + d*) ∘ (d* + d)` is of Laplace type** with constant `1`: it is the Hodge Laplacian of
`(k + 1)`-forms. -/
theorem isSectionLaplaceType_mextDerivCoprodCodifferentialSection_comp :
    IsSectionLaplaceType ⟨mextDerivCoprodCodifferentialSection o hkl ∘ₗ
        codifferentialProdMextDerivSection o hkl,
      comp_mem_differentialOperators
        (mextDerivCoprodCodifferentialSection_mem_differentialOperators_one o hkl)
        (codifferentialProdMextDerivSection_mem_differentialOperators_one o hkl)⟩ 1 := by
  convert isSectionLaplaceType_hodgeLaplacianSection o (k := k + 1) (l := l + 1) (by omega)
    using 2
  exact mextDerivCoprodCodifferentialSection_comp_codifferentialProdMextDerivSection o hkl

/-- The principal symbol `(α, γ) ↦ ξ ∧ α - ι_(ξ♯) γ` of `d + d*` is surjective at every nonzero
covector, since composing it with that of `d* + d` gives `-‖ξ‖² Id`. -/
theorem surjective_sectionPrincipalSymbol_mextDerivCoprodCodifferentialSection
    (hx : I.IsInteriorPoint x) {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Surjective (sectionPrincipalSymbol I hx ⟨mextDerivCoprodCodifferentialSection o hkl,
      mextDerivCoprodCodifferentialSection_mem_differentialOperators_one o hkl⟩ ξ) := by
  have h := (isSectionLaplaceType_mextDerivCoprodCodifferentialSection_comp o hkl
    ).sectionPrincipalSymbol_bijective hx hξ
  rw [sectionPrincipalSymbol_comp hx
    ⟨_, mextDerivCoprodCodifferentialSection_mem_differentialOperators_one o hkl⟩
    ⟨_, codifferentialProdMextDerivSection_mem_differentialOperators_one o hkl⟩,
    LinearMap.coe_comp] at h
  exact h.surjective.of_comp

/-- The principal symbol `β ↦ (-ι_(ξ♯) β, ξ ∧ β)` of `d* + d` is injective at every nonzero
covector. -/
theorem injective_sectionPrincipalSymbol_codifferentialProdMextDerivSection
    (hx : I.IsInteriorPoint x) {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Injective (sectionPrincipalSymbol I hx ⟨codifferentialProdMextDerivSection o hkl,
      codifferentialProdMextDerivSection_mem_differentialOperators_one o hkl⟩ ξ) := by
  have h := (isSectionLaplaceType_mextDerivCoprodCodifferentialSection_comp o hkl
    ).sectionPrincipalSymbol_bijective hx hξ
  rw [sectionPrincipalSymbol_comp hx
    ⟨_, mextDerivCoprodCodifferentialSection_mem_differentialOperators_one o hkl⟩
    ⟨_, codifferentialProdMextDerivSection_mem_differentialOperators_one o hkl⟩,
    LinearMap.coe_comp] at h
  exact h.injective.of_comp

end PrincipalSymbol

end General

/-! ### Surfaces -/

section Surface

variable [T2Space M] (o : Manifold.Orientation I M (Fin 2))

/-- On an oriented Riemannian surface, `(d* + d) ∘ (d + d*)` on `Λ⁰ T*M ⊕ Λ² T*M` is the Hodge
Laplacian `Δ ⊕ Δ`, of Laplace type with constant `1`. -/
theorem isSectionLaplaceType_codifferentialProdMextDerivSection_comp :
    IsSectionLaplaceType ⟨codifferentialProdMextDerivSection (k := 0) (l := 0) o rfl ∘ₗ
        mextDerivCoprodCodifferentialSection o rfl,
      comp_mem_differentialOperators
        (codifferentialProdMextDerivSection_mem_differentialOperators_one (k := 0) (l := 0) o rfl)
        (mextDerivCoprodCodifferentialSection_mem_differentialOperators_one (k := 0) (l := 0) o
          rfl)⟩ 1 := by
  have h₀ : IsSectionLaplaceType ⟨codifferentialSection o (k := 0) (l := 1) rfl ∘ₗ
      mextDerivSection I M 0, comp_mem_differentialOperators
        (codifferentialSection_mem_differentialOperators_one o rfl)
        (mextDerivSection_mem_differentialOperators_one I M 0)⟩ 1 := by
    convert isSectionLaplaceType_hodgeLaplacianSection o (k := 0) (l := 2) rfl using 2
    exact (hodgeLaplacianSection_zero_add_one_eq_comp o rfl rfl).symm
  have h₂ : IsSectionLaplaceType ⟨mextDerivSection I M 1 ∘ₗ
      codifferentialSection o (k := 1) (l := 0) rfl, comp_mem_differentialOperators
        (mextDerivSection_mem_differentialOperators_one I M 1)
        (codifferentialSection_mem_differentialOperators_one o rfl)⟩ 1 := by
    convert isSectionLaplaceType_hodgeLaplacianSection o (k := 2) (l := 0) rfl using 2
    exact (hodgeLaplacianSection_add_one_zero_eq_comp o rfl).symm
  refine isSectionLaplaceType_iff.2 ⟨one_pos, fun x hx ξ ↦ LinearMap.ext fun p ↦ ?_⟩
  have hdd := LinearMap.congr_fun (sectionPrincipalSymbol_comp_sectionPrincipalSymbol_eq_zero hx
    (P := ⟨mextDerivSection I M 1, mextDerivSection_mem_differentialOperators_one I M 1⟩)
    (Q := ⟨mextDerivSection I M 0, mextDerivSection_mem_differentialOperators_one I M 0⟩)
    mextDerivSection_comp_mextDerivSection ξ) p.1
  have hcc := LinearMap.congr_fun (sectionPrincipalSymbol_comp_sectionPrincipalSymbol_eq_zero hx
    (P := ⟨codifferentialSection o (k := 0) (l := 1) rfl,
      codifferentialSection_mem_differentialOperators_one o rfl⟩)
    (Q := ⟨codifferentialSection o (k := 1) (l := 0) rfl,
      codifferentialSection_mem_differentialOperators_one o rfl⟩)
    (codifferentialSection_comp_codifferentialSection o rfl rfl) ξ) p.2
  have h₀p := h₀.sectionPrincipalSymbol_apply hx ξ p.1
  have h₂p := h₂.sectionPrincipalSymbol_apply hx ξ p.2
  rw [sectionPrincipalSymbol_comp hx ⟨_, codifferentialSection_mem_differentialOperators_one o rfl⟩
    ⟨_, mextDerivSection_mem_differentialOperators_one I M 0⟩, LinearMap.comp_apply] at h₀p
  rw [sectionPrincipalSymbol_comp hx ⟨_, mextDerivSection_mem_differentialOperators_one I M 1⟩
    ⟨_, codifferentialSection_mem_differentialOperators_one o rfl⟩, LinearMap.comp_apply] at h₂p
  rw [sectionPrincipalSymbol_comp hx
      ⟨_, codifferentialProdMextDerivSection_mem_differentialOperators_one (k := 0) (l := 0) o rfl⟩
      ⟨_, mextDerivCoprodCodifferentialSection_mem_differentialOperators_one (k := 0) (l := 0) o
        rfl⟩,
    LinearMap.comp_apply,
    sectionPrincipalSymbol_mextDerivCoprodCodifferentialSection_apply,
    sectionPrincipalSymbol_codifferentialProdMextDerivSection_apply]
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdd hcc
  ext
  · simp [h₀p, hcc]
  · simp [h₂p, hdd]

/-- **The de Rham operator of a surface is elliptic.** On an oriented Riemannian surface,
`d + d* : Γ(Λ⁰ T*M ⊕ Λ² T*M) → Γ(Λ¹ T*M)` is elliptic. -/
theorem isSectionElliptic_mextDerivCoprodCodifferentialSection :
    IsSectionElliptic ⟨mextDerivCoprodCodifferentialSection (k := 0) (l := 0) o rfl,
      mextDerivCoprodCodifferentialSection_mem_differentialOperators_one o rfl⟩ := by
  refine isSectionElliptic_iff.2 fun x ↦ isSectionEllipticAt_iff.2 fun hx ξ hξ ↦ ?_
  have h := (isSectionLaplaceType_codifferentialProdMextDerivSection_comp o
    ).sectionPrincipalSymbol_bijective hx hξ
  rw [sectionPrincipalSymbol_comp hx
    ⟨_, codifferentialProdMextDerivSection_mem_differentialOperators_one (k := 0) (l := 0) o rfl⟩
    ⟨_, mextDerivCoprodCodifferentialSection_mem_differentialOperators_one (k := 0) (l := 0) o
      rfl⟩, LinearMap.coe_comp] at h
  exact ⟨h.injective.of_comp, surjective_sectionPrincipalSymbol_mextDerivCoprodCodifferentialSection
    o rfl hx hξ⟩

/-- On an oriented Riemannian surface, `d* + d : Γ(Λ¹ T*M) → Γ(Λ⁰ T*M ⊕ Λ² T*M)` is elliptic. -/
theorem isSectionElliptic_codifferentialProdMextDerivSection :
    IsSectionElliptic ⟨codifferentialProdMextDerivSection (k := 0) (l := 0) o rfl,
      codifferentialProdMextDerivSection_mem_differentialOperators_one o rfl⟩ := by
  refine isSectionElliptic_iff.2 fun x ↦ isSectionEllipticAt_iff.2 fun hx ξ hξ ↦ ?_
  have h := (isSectionLaplaceType_codifferentialProdMextDerivSection_comp o
    ).sectionPrincipalSymbol_bijective hx hξ
  rw [sectionPrincipalSymbol_comp hx
    ⟨_, codifferentialProdMextDerivSection_mem_differentialOperators_one (k := 0) (l := 0) o rfl⟩
    ⟨_, mextDerivCoprodCodifferentialSection_mem_differentialOperators_one (k := 0) (l := 0) o
      rfl⟩, LinearMap.coe_comp] at h
  exact ⟨injective_sectionPrincipalSymbol_codifferentialProdMextDerivSection o rfl hx hξ,
    h.surjective.of_comp⟩

end Surface

end TauCeti
