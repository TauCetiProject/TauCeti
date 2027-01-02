/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
public import TauCeti.Topology.VectorBundle.IsometricAction
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Diffeomorph
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The principal symbol of an equivariant operator

Let a group `G` act on a manifold `M` modelled on `ℝⁿ` by smooth maps, and on smooth complex
vector bundles `E` and `F` over `M` by linear isometries of the fibres covering this action
(`TauCeti.IsometricBundleAction`), with fibre maps `Φ_g(x) : E_{g⁻¹x} → E_x` and
`Ψ_g(x) : F_{g⁻¹x} → F_x`. An element `g` moves a section `u` of `E` to
`(g · u)(x) = Φ_g(x) (u(g⁻¹x))`. Let `P` be a classical pseudodifferential operator of order `m`
from the sections of `E` to those of `F` that commutes with `g`, `P (g · u) = g · P u`. Then its
principal symbol commutes with the action of `g` on the cotangent bundle and on the fibres:

`Ψ_g(x) ∘ σ_m(P)(g⁻¹x, ξ ∘ dg) = σ_m(P)(x, ξ) ∘ Φ_g(x)`

(`TauCeti.apply_sectionClassicalPrincipalSymbol_eq_of_equivariant`), where `dg` is the differential
at `g⁻¹x` of the translation by `g`. More generally, the right-hand side is the principal symbol of
the translate `P' = g ∘ P ∘ g⁻¹` when `P` need not commute with `g`
(`TauCeti.apply_sectionClassicalPrincipalSymbol_eq_of_translate`).

This is the input for constructions on symbols of equivariant elliptic operators, such as the
external product of the symbols of two of them, which is again equivariant. In the other
direction, an equivariant homogeneous symbol is the principal symbol of an equivariant operator
when `G` is compact (`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq`).

The proof is the transformation law of principal symbols of intertwined operators
(`TauCeti.sectionClassicalPrincipalSymbol_comp_eq_comp_of_intertwining`) for the translation by
`g`, evaluated on a smooth section with a given value at `g⁻¹x`. The law is stated for fibre maps
`E_y → E_{gy}`, which are the maps `Φ_g(gy) : E_{g⁻¹(gy)} → E_{gy}` once the fibres over the equal
points `y` and `g⁻¹(gy)` are identified.

## Main results

* `TauCeti.apply_sectionClassicalPrincipalSymbol_eq_of_translate`: the principal symbol of the
  translate of an operator by `g` is the translate of its principal symbol.
* `TauCeti.apply_sectionClassicalPrincipalSymbol_eq_of_equivariant`: the principal symbol of an
  equivariant operator is equivariant.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §5 (equivariant pseudodifferential operators and their symbols).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (invariance of
  the principal symbol under diffeomorphisms).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℂ V E] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, NormedSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℂ W F] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [Group G] [MulAction G M]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- Let `g` move every smooth section of `E` to a smooth section, and let `f` be the translation by
`g`. The moves form a linear map of smooth sections, and over `f` they act through linear maps
`E y → E (f y)`. -/
private theorem exists_linearMap_apply_eq (Φ : IsometricBundleAction ℂ V E G) (g : G)
    {f : M → M} (hf : ∀ y, g⁻¹ • f y = y)
    (hΦ : ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y))) :
    ∃ (A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (α : ∀ y, E y →ₗ[ℂ] E (f y)),
      (∀ u y, A u y = Φ g y (u (g⁻¹ • y))) ∧
        ∀ (s : ∀ y, E y) y, α y (s y) = Φ g (f y) (s (g⁻¹ • f y)) := by
  choose A hA using hΦ
  -- `Φ g (f y)` starts at the fibre over `g⁻¹ • f y`, which is identified with the one over `y`.
  have hcast {a b : M} (h : a = b) (s : ∀ y, E y) : LinearEquiv.cast (R := ℂ) h (s a) = s b := by
    subst h
    simp
  refine ⟨⟨⟨A, fun u v ↦ ?_⟩, fun c u ↦ ?_⟩,
    fun y ↦ (Φ g (f y)).toLinearMap ∘ₗ (LinearEquiv.cast (R := ℂ) (hf y).symm).toLinearMap, hA,
    fun s y ↦ congrArg (Φ g (f y)) (hcast (hf y).symm s)⟩
  · ext y
    simp [hA]
  · ext y
    simp [hA]

/-- **The principal symbols of an operator and of its translate.** Let a group `G` act on `M` by
smooth maps, and on the bundles `E` and `F` by linear isometries `Φ` and `Ψ` of the fibres. Let
`g ∈ G` move smooth sections of `E` and of `F` to smooth sections, and let `P'` be the translate of
`P` by `g`: if `v y = Φ g y (u (g⁻¹ • y))` for all `y`, then `P' v y = Ψ g y (P u (g⁻¹ • y))`. If
both are classical pseudodifferential operators of order `m`, then for every covector `ξ` at `x`,
`Ψ_g(x) ∘ σ_m(P)(g⁻¹x, ξ ∘ dg) = σ_m(P')(x, ξ) ∘ Φ_g(x)`. -/
theorem apply_sectionClassicalPrincipalSymbol_eq_of_translate
    [ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n) ∞ G M]
    (Φ : IsometricBundleAction ℂ V E G) (Ψ : IsometricBundleAction ℂ W F G) (g : G)
    (hΦ : ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hΨ : ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯, ∀ y, v y = Ψ g y (u (g⁻¹ • y)))
    {m : ℝ} {P P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hPm : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPm' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hP : ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, (∀ y, v y = Φ g y (u (g⁻¹ • y))) →
      ∀ y, P' v y = Ψ g y (P u (g⁻¹ • y)))
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (w : E (g⁻¹ • x)) :
    Ψ g x (sectionClassicalPrincipalSymbol m P (g⁻¹ • x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
        (g • · : M → M) (g⁻¹ • x))) w) =
      sectionClassicalPrincipalSymbol m P' x ξ (Φ g x w) := by
  -- The transformation law for the translation by `g`, written as a diffeomorphism `D` with
  -- underlying map `f`, at a point `y` with `f y = z` and on the value at `y` of a section `s`.
  have key {f : M → M} (D : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)
      (hD : ⇑D = f) (hf : ∀ y, g⁻¹ • f y = y) {y z : M} (hyz : f y = z)
      (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) z →L[ℝ] ℝ)
      (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (t : ∀ x, F x)
      (ht : t y = sectionClassicalPrincipalSymbol m P y
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) f y)) (s y)) :
      Ψ g z (t (g⁻¹ • z)) = sectionClassicalPrincipalSymbol m P' z ξ (Φ g z (s (g⁻¹ • z))) := by
    subst hD hyz
    obtain ⟨A, α, hA, hα⟩ := exists_linearMap_apply_eq Φ g hf hΦ
    obtain ⟨B, β, hB, hβ⟩ := exists_linearMap_apply_eq Ψ g hf hΨ
    have hPA : P' ∘ₗ A = B ∘ₗ P := by
      ext u y
      simp [hB, hP u (A u) (hA u) y]
    have h := sectionClassicalPrincipalSymbol_comp_eq_comp_of_intertwining D hPm hPm'
      (fun u y ↦ (hA u (D y)).trans (hα u y).symm) (fun u y ↦ (hB u (D y)).trans (hβ u y).symm)
      hPA y ξ
    have h := LinearMap.congr_fun h (s y)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← ht, hα s, hβ t] at h
    exact h.symm
  obtain ⟨s, rfl, -⟩ := ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset
    (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (n := ∞) (g⁻¹ • x) w Filter.univ_mem
  classical
  have h := key (Diffeomorph.constSmul 𝓘(ℝ, CoordinateSpace n) ∞ g) (Diffeomorph.coe_constSmul g)
    (inv_smul_smul g) (smul_inv_smul g x) ξ s (Function.update 0 (g⁻¹ • x) _)
    (Function.update_self ..)
  rwa [Function.update_self] at h

/-- **The principal symbol of an equivariant operator is equivariant.** Let a group `G` act on `M`
by smooth maps, and on the bundles `E` and `F` by linear isometries `Φ` and `Ψ` of the fibres.
Let `g ∈ G` move smooth sections of `E` and of `F` to smooth sections, and let `P` commute with
`g`: if `v y = Φ g y (u (g⁻¹ • y))` for all `y`, then `P v y = Ψ g y (P u (g⁻¹ • y))`. Then for
every covector `ξ` at `x`,
`Ψ_g(x) ∘ σ_m(P)(g⁻¹x, ξ ∘ dg) = σ_m(P)(x, ξ) ∘ Φ_g(x)`.
No membership of `P` in the classical operators of order `m` is needed, since otherwise its
principal symbol is `0` by convention. -/
theorem apply_sectionClassicalPrincipalSymbol_eq_of_equivariant
    [ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n) ∞ G M]
    (Φ : IsometricBundleAction ℂ V E G) (Ψ : IsometricBundleAction ℂ W F G) (g : G)
    (hΦ : ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hΨ : ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯, ∀ y, v y = Ψ g y (u (g⁻¹ • y)))
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, (∀ y, v y = Φ g y (u (g⁻¹ • y))) →
      ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (m : ℝ) (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (w : E (g⁻¹ • x)) :
    Ψ g x (sectionClassicalPrincipalSymbol m P (g⁻¹ • x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
        (g • · : M → M) (g⁻¹ • x))) w) =
      sectionClassicalPrincipalSymbol m P x ξ (Φ g x w) := by
  by_cases hPm : P ∈ sectionClassicalPseudodifferentialOperators m
  · exact apply_sectionClassicalPrincipalSymbol_eq_of_translate Φ Ψ g hΦ hΨ hPm hPm hP x ξ w
  · simp [sectionClassicalPrincipalSymbol_of_notMem hPm]

end TauCeti
