/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Equivariant
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.PrincipalSymbol
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Quantization
import TauCeti.MeasureTheory.Measure.Haar.Basic

/-!
# Equivariant operators with a prescribed invariant principal symbol

Let a compact group `G` which is a manifold, for instance a compact Lie group, act on a
manifold `M` of positive dimension by diffeomorphisms `ρ g`, and on smooth complex vector bundles
`E` and `F` of finite rank over `M` by linear isometries of the fibres covering this action
(`TauCeti.IsometricBundleAction`). A `Hom(E, F)`-valued function `s` on the cotangent bundle is
*invariant* when moving it by the action of `g` on the cotangent bundle and on the fibres does not
change it:

`Φ_g(x) ∘ s((ρ g)⁻¹ x, ξ ∘ dρ_g) ∘ Ψ_g(x) = s(x, ξ)`,

where `Φ_g(x) : F_{(ρ g)⁻¹ x} → F_x` and `Ψ_g(y) : E_y → E_{(ρ g)⁻¹ y}` read the actions on `F` and
on `E` as in `TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Equivariant`.

This file shows that, for `σ`-compact `M`, every invariant smooth positively homogeneous symbol of
degree `m` is the principal symbol of a `G`-equivariant classical pseudodifferential operator of
order `m` (`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq`). More precisely, on any
`M`, a classical operator `P` with invariant principal symbol differs only in order `m - 1` from an
equivariant classical operator
(`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_sub_mem_and_apply_eq`): its
average over the normalized Haar measure of `G` is equivariant
(`exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral_and_apply_eq` in
`TauCeti`), and averaging fixes an invariant principal symbol
(`TauCeti.sub_smul_mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral`).
Applied to any quantization of `s`, which exists for `σ`-compact `M`
(`TauCeti.sectionClassicalPrincipalSymbolLinearMap_surjective`), this gives the equivariant
operator with principal symbol `s`. Ellipticity only depends on the principal symbol, so the
operator is elliptic when `s` is, and the equivariant operator agreeing with `P` in principal order
is elliptic exactly when `P` is (`TauCeti.isSectionClassicalElliptic_add_iff`).

This is how an invariant elliptic symbol is quantized to an equivariant elliptic operator, which,
on a compact `M`, has an equivariant index (`TauCeti.sectionChartSobolevEquivariantIndex`). The
product index uses it for the cut-off external product `A_χ` of two equivariant elliptic symbols,
which is invariant for the product group
(`TauCeti.prodMap_sectionExternalProductCotangentSymbol_adjoint_prodMap_prodCongrProdEuclidean`,
and `TauCeti.Analysis.Pseudodifferential.ExternalProduct.Equivariant` in Euclidean space). For
finite groups the existence statement, together with its converse, is
`TauCeti.exists_isIntertwiningMap_sectionClassicalPrincipalSymbol_eq_iff`, where the average is a
finite sum.

## Main results

* `TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_sub_mem_and_apply_eq`: a
  classical operator with invariant principal symbol is an equivariant classical operator up to an
  operator of order `m - 1`.
* `TauCeti.exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq`: for `σ`-compact `M`, an
  invariant homogeneous symbol is the principal symbol of an equivariant classical operator.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging pseudodifferential operators over a compact group).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [NeZero n]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℂ V E] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, NormedSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℂ W F] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace HG G]
  [T2Space G] [IsManifold IG ∞ G] [CompactSpace G] [MulAction G M]
  {ρ : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  {Φ : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x}
  {Ψ : ∀ (g : G) (y : M), E y →L[ℂ] E ((ρ g).symm y)}
  {σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {Φa : IsometricBundleAction ℂ V E G} {Ψa : IsometricBundleAction ℂ W F G} {m : ℝ}

/-- **Equivariant operators agreeing with a given operator in principal order.** Let a compact
group `G` which is a boundaryless manifold, for instance a compact Lie group, act on a
manifold `M` of positive dimension by diffeomorphisms `ρ g`, with `(g, x) ↦ (ρ g)⁻¹ x` smooth, and
on the bundles `E` and `F` by linear isometries `Φa` and `Ψa` of the fibres. Read this action
through fibre maps `Φ_g(x) : F_{(ρ g)⁻¹ x} → F_x` and `Ψ_g(y) : E_y → E_{(ρ g)⁻¹ y}`, smooth in
trivializations jointly in `g` and the point, with `Φ_g(x) (t ((ρ g)⁻¹ x)) = Ψa g x (t (g⁻¹ • x))`
for smooth sections `t` of `F`, and let `σ g` move smooth sections of `E` by `g⁻¹`. If the
principal symbol of a classical pseudodifferential operator `P` of order `m` is invariant,
`Φ_g(x) ∘ σ_m(P)((ρ g)⁻¹ x, ξ ∘ dρ_g) ∘ Ψ_g(x) = σ_m(P)(x, ξ)`, then there is a classical
pseudodifferential operator `Q` of order `m` which commutes with the actions, so that
`v y = Φa h y (u (h⁻¹ • y))` for all `y` implies `Q v y = Ψa h y (Q u (h⁻¹ • y))`, and differs
from `P` by an operator of order `m - 1`. It is the average of `P` over the normalized Haar measure
of `G`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_sub_mem_and_apply_eq
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hΦ : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet})
    (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
            (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y))
    (hΦa : ∀ g (t : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) x,
      Φ g x (t ((ρ g).symm x)) = Ψa g x (t (g⁻¹ • x)))
    (hσa : ∀ g s y, σ g s y = Φa g⁻¹ y (s (g⁻¹⁻¹ • y)))
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hinv : ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (w : E x),
      Φ g x (sectionClassicalPrincipalSymbol m P ((ρ g).symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) ((ρ g).symm x)))
        (Ψ g x w)) = sectionClassicalPrincipalSymbol m P x ξ w) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      Q ∈ sectionClassicalPseudodifferentialOperators m ∧
      Q - P ∈ sectionClassicalPseudodifferentialOperators (m - 1) ∧
      ∀ (h : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ y, v y = Φa h y (u (h⁻¹ • y))) → ∀ y, Q v y = Ψa h y (Q u (h⁻¹ • y)) := by
  -- Average `P` over the normalized Haar measure `ν` of `G`.
  borelize G
  set ν : Measure G := Measure.haarMeasure ⊤
  obtain ⟨Q, hQ, hQν, hQG⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral_and_apply_eq ν
      hρ hΦ hΨ σ hσ Φa Ψa hΦa hσa hP
  -- Read the average through the fibre maps `Φ`, as the averaging theorems state it.
  have hQΦ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) (φ : F x →L[ℂ] ℂ) :
      φ (Q s x) = ∫ g, φ (Φ g x (P (σ g s) ((ρ g).symm x))) ∂ν := by
    simp only [hΦa, (hQν s x φ).2]
  have h := sub_smul_mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral ν
    hρ hΦ hΨ hσ hP hQΦ hinv
  rw [probReal_univ, Complex.ofReal_one, one_smul] at h
  exact ⟨Q, hQ, h, hQG⟩

/-- **Equivariant quantization of invariant symbols.** In the setting of
`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_sub_mem_and_apply_eq`, for a
`σ`-compact `M`, so that every homogeneous symbol has a quantization, every
invariant smooth positively homogeneous `Hom(E, F)`-valued symbol `s` of degree `m`,
`Φ_g(x) ∘ s((ρ g)⁻¹ x, ξ ∘ dρ_g) ∘ Ψ_g(x) = s(x, ξ)`, is the principal symbol of a classical
pseudodifferential operator `Q` of order `m` which commutes with the actions: if
`v y = Φa h y (u (h⁻¹ • y))` for all `y`, then `Q v y = Ψa h y (Q u (h⁻¹ • y))`. It is the Haar
average of any quantization of `s`. -/
theorem exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq [SigmaCompactSpace M]
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hΦ : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet})
    (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
            (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y))
    (hΦa : ∀ g (t : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) x,
      Φ g x (t ((ρ g).symm x)) = Ψa g x (t (g⁻¹ • x)))
    (hσa : ∀ g s y, σ g s y = Φa g⁻¹ y (s (g⁻¹⁻¹ • y)))
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m)
    (hinv : ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (w : E x),
      Φ g x (s ((ρ g).symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) ((ρ g).symm x)))
        (Ψ g x w)) = s x ξ w) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      Q ∈ sectionClassicalPseudodifferentialOperators m ∧
      sectionClassicalPrincipalSymbol m Q = s ∧
      ∀ (h : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ y, v y = Φa h y (u (h⁻¹ • y))) → ∀ y, Q v y = Ψa h y (Q u (h⁻¹ • y)) := by
  -- Quantize `s`, then average the quantization.
  obtain ⟨⟨P, hP⟩, hPs⟩ := sectionClassicalPrincipalSymbolLinearMap_surjective ⟨s, hs⟩
  have hPs : sectionClassicalPrincipalSymbol m P = s := by simpa using congrArg Subtype.val hPs
  subst hPs
  obtain ⟨Q, hQ, hQP, hQG⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_sub_mem_and_apply_eq hρ hΦ hΨ hσ hΦa
      hσa hP hinv
  exact ⟨Q, hQ, funext fun x ↦ funext fun ξ ↦ by
    simpa using sectionClassicalPrincipalSymbol_add_of_mem_sub_one (P := P) hQP x ξ, hQG⟩

end TauCeti
