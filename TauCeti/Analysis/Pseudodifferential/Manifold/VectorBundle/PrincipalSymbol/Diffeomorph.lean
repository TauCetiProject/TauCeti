/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Diffeomorph
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
import TauCeti.Analysis.Pseudodifferential.Manifold.Diffeomorph
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The principal symbol of an operator between bundles under diffeomorphisms

Let `Φ : M → N` be a diffeomorphism of manifolds modelled on `ℝⁿ`, let `E`, `F` be smooth
complex vector bundles of finite rank over `M` and `E'`, `F'` smooth complex vector bundles over
`N`. A smooth bundle map `F → F'` covering `Φ`, with fibre maps `β_x : F_x → F'_{Φ x}`, acts on
sections by `B h (Φ x) = β_x (h x)`, and a smooth bundle map `E' → E` covering `Φ⁻¹`, with fibre
maps `α_x : E'_{Φ x} → E_x`, acts by `A s x = α_x (s (Φ x))`. If `P : Γ(E) → Γ(F)` is a classical
pseudodifferential operator of order `m`, so is `B ∘ P ∘ A`
(`TauCeti.comp_comp_mem_sectionClassicalPseudodifferentialOperators_of_map_smul`). This file
proves the **transformation law** of its principal symbol: for every covector `ξ ∈ T*_{Φ x} N`,

`σ_m(B ∘ P ∘ A)(Φ x, ξ) = β_x ∘ σ_m(P)(x, ξ ∘ dΦ_x) ∘ α_x`

(`TauCeti.sectionClassicalPrincipalSymbol_comp_comp_of_apply_eq`). So the principal symbol is
carried along `Φ` by the cotangent map in the covector and by the fibre maps in the bundles. This
is the bundle form of the scalar law `TauCeti.classicalPrincipalSymbol_pushforwardOperator`, and
for `Φ` the identity it is the frame-change law for operators of order `0` on either side.

The same argument gives the law for operators intertwined by bundle maps covering `Φ` in the same
direction. If `P' : Γ(E') → Γ(F')` is classical of order `m` and `P' ∘ A = B ∘ P` for the action
`A s (Φ x) = α_x (s x)` of a bundle map `E → E'` with fibre maps `α_x : E_x → E'_{Φ x}`, then

`σ_m(P')(Φ x, ξ) ∘ α_x = β_x ∘ σ_m(P)(x, ξ ∘ dΦ_x)`

(`TauCeti.sectionClassicalPrincipalSymbol_comp_eq_comp_of_intertwining`). For `M = N`, `P' = P`
and a group acting on `M` and on the bundles, this says that an equivariant operator has an
equivariant principal symbol. When the fibre maps at `x` are bijective, both laws transport
ellipticity at `x` to ellipticity at `Φ x` and back
(`TauCeti.isSectionClassicalEllipticAt_comp_comp_iff`,
`TauCeti.isSectionClassicalEllipticAt_iff_of_intertwining`).

## The argument

Fix a covector `ξ` at `Φ x` and a functional `ℓ` on `F'_{Φ x}`. Read the output of an operator on
`N` through a field of functionals `φ_z = ρ(z) ℓ (t'_{Φ x})⁻¹ t'_z` on the fibres of `F'`, for the
preferred trivialization `t'` of `F'` at `Φ x` and a compactly supported cutoff `ρ` equal to `1`
at `Φ x`, so that `φ_{Φ x} = ℓ`. For sections `s` of `E` and `s'` of `E'` such that `P'` read
along `s'` is `B ∘ P` read along `s` and pulled back by `Φ`, that is
`P' (f s') = B (P ((f ∘ Φ) s))`, the scalar operator `f ↦ φ (P' (f s'))` on `N` is the
pushforward along `Φ` of the scalar operator `g ↦ φ' (P (g s))` on `M`, for the field
`φ'_y = φ_{Φ y} ∘ β_y` on the fibres of `F`. The principal symbols of both are read off from
those of `P'` and `P` (`TauCeti.classicalPrincipalSymbol_comp_comp_toSpanSingleton_of_apply_eq`),
and the scalar law for the pushforward relates them, so
`ℓ (σ_m(P')(Φ x, ξ) (s' (Φ x))) = ℓ (β_x (σ_m(P)(x, ξ ∘ dΦ_x) (s x)))`. Every fibre vector is
the value of a smooth section (`ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset`):
for `B ∘ P ∘ A` take `s = A s'`, and for intertwined operators `s' = A s`.

## Main results

* `TauCeti.map_smul_of_forall_apply_eq`, `TauCeti.surjective_of_forall_apply_eq`: a map of
  sections acting through fibre maps covering `Φ` is semilinear over the composition with `Φ⁻¹`,
  and its fibre maps are surjective when it is.
* `TauCeti.sectionClassicalPrincipalSymbol_comp_comp_of_apply_eq`: the principal symbol of
  `B ∘ P ∘ A`.
* `TauCeti.sectionClassicalPrincipalSymbol_comp_eq_comp_of_intertwining`: the principal symbols
  of operators intertwined by bundle maps covering `Φ`.
* `TauCeti.isSectionClassicalEllipticAt_comp_comp_iff`,
  `TauCeti.isSectionClassicalElliptic_comp_comp_iff`: for bijective fibre maps, `B ∘ P ∘ A` is
  elliptic at `Φ x` (everywhere) exactly when `P` is elliptic at `x` (everywhere).
* `TauCeti.isSectionClassicalEllipticAt_iff_of_intertwining`,
  `TauCeti.isSectionClassicalElliptic_iff_of_intertwining`: the same for intertwined operators.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem
  18.1.17 and the discussion after Definition 18.1.20 (the principal symbol of an operator
  between sections of vector bundles is invariantly defined on the cotangent bundle).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8,
  (8.1)–(8.3) (the principal symbol under changes of coordinates).
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
  {E' : N → Type*} [TopologicalSpace (TotalSpace V' E')] [∀ y, AddCommGroup (E' y)]
  [∀ y, Module ℝ (E' y)] [∀ y, Module ℂ (E' y)] [∀ y, TopologicalSpace (E' y)]
  [FiberBundle V' E'] [VectorBundle ℝ V' E'] [VectorBundle ℂ V' E']
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W'] [FiniteDimensional ℂ W']
  {F' : N → Type*} [TopologicalSpace (TotalSpace W' F')] [∀ y, AddCommGroup (F' y)]
  [∀ y, Module ℝ (F' y)] [∀ y, Module ℂ (F' y)] [∀ y, TopologicalSpace (F' y)]
  [FiberBundle W' F'] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F']
  [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace n)]
  (Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ N) {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}
  {β : ∀ x, F x →ₗ[ℂ] F' (Φ x)}

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ W']
  [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace n)] in
/-- **Section maps through fibre maps are semilinear.** A map `B` from the sections of `F` over
`M` to those of `F'` over `N` acting through fibre maps `β_x : F_x → F'_{Φ x}` covering the
diffeomorphism `Φ`, by `B h (Φ x) = β_x (h x)`, is semilinear over the composition with `Φ⁻¹`:
`B (f h) = (f ∘ Φ⁻¹) B h`. -/
theorem map_smul_of_forall_apply_eq (hβ : ∀ h x, B h (Φ x) = β x (h x))
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    B (f • h) = Φ.symm.compRightComplexAlgEquiv f • B h := by
  ext z
  obtain ⟨y, rfl⟩ := Φ.surjective z
  simp [hβ]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ V'] in
/-- **Fibre maps of surjective section maps are surjective.** If a surjective map `A` from the
sections of `E` over `M` to those of `E'` over `N` acts through fibre maps
`α_x : E_x → E'_{Φ x}` covering the diffeomorphism `Φ`, by `A s (Φ x) = α_x (s x)`, then every
`α_x` is surjective: every vector of `E'_{Φ x}` is the value at `Φ x` of a smooth section. -/
theorem surjective_of_forall_apply_eq
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯}
    {α : ∀ x, E x →ₗ[ℂ] E' (Φ x)} (hA : Function.Surjective A)
    (hα : ∀ s x, A s (Φ x) = α x (s x)) (x : M) : Function.Surjective (α x) := fun w ↦ by
  obtain ⟨s', hs', -⟩ := ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset
    (I := 𝓘(ℝ, CoordinateSpace n)) (F := V') (n := ∞) (Φ x) w univ_mem
  obtain ⟨s, rfl⟩ := hA s'
  exact ⟨s x, by rw [← hα, hs']⟩

/-- The principal symbol of `P'` at `Φ x`, applied to `s' (Φ x)`, when `P'` read along the section
`s'` of `E'` is `B ∘ P` read along the section `s` of `E` and pulled back by `Φ`. -/
private theorem sectionClassicalPrincipalSymbol_apply_eq_of_smul_eq
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hβ : ∀ h x, B h (Φ x) = β x (h x)) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯)
    (hs : ∀ f, P' (f • s') = B (P (Φ.compRightComplexAlgEquiv f • s))) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (Φ x) →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m P' (Φ x) ξ (s' (Φ x)) =
      β x (sectionClassicalPrincipalSymbol m P x
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) Φ x)) (s x)) := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, sub_eq_zero]
  -- The field `φ_z = ρ(z) ℓ (t'_{Φ x})⁻¹ t'_z` of functionals on the fibres of `F'`, vanishing
  -- outside a compact set `K` and equal to `ℓ` at `Φ x`.
  set t' := trivializationAt W' F' (Φ x)
  have hx : Φ x ∈ t'.baseSet := FiberBundle.mem_baseSet_trivializationAt W' F' (Φ x)
  have := ChartedSpace.locallyCompactSpace (CoordinateSpace n) N
  obtain ⟨K, hKx, hKt, hK⟩ := local_compact_nhds (t'.open_baseSet.mem_nhds hx)
  obtain ⟨ρ, hρK, hρx⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) hKx
  have hρt : tsupport ρ ⊆ t'.baseSet := hρK.trans hKt
  set ℓ' : W' →L[ℂ] ℂ := (ℓ ∘ₗ (t'.symmL ℂ (Φ x) : W' →ₗ[ℂ] F' (Φ x))).toContinuousLinearMap
  set L := t'.cutoffFrameCoeff ρ hρt ℓ'
  set φ : ∀ z, F' z →ₗ[ℂ] ℂ :=
    fun z ↦ ρ z • ((ℓ' : W' →ₗ[ℂ] ℂ) ∘ₗ (t'.continuousLinearMapAt ℂ z : F' z →ₗ[ℂ] W'))
  have hL (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯) (z : N) : L σ z = φ z (σ z) := by
    simp [L, φ]
  have hφK (z : N) (hz : z ∉ K) : φ z = 0 := by
    simp [φ, image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hρK h))]
  have hφx : φ (Φ x) = ℓ := by
    ext v
    simp [φ, ℓ', hρx.self_of_nhds, t'.symmL_apply (R := ℂ) hx, t'.symm_linearMapAt (R := ℂ) hx]
  -- Its pullback `φ'_y = φ_{Φ y} ∘ β_y`, read through `L' h = L (B h) ∘ Φ`.
  set L' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    Φ.compRightComplexAlgEquiv.toLinearMap ∘ₗ L ∘ₗ B
  set φ' : ∀ y, F y →ₗ[ℂ] ℂ := fun y ↦ φ (Φ y) ∘ₗ β y
  have hL' (h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (y : M) : L' h y = φ' y (h y) := by
    simp [L', φ', hL, hβ]
  have hφ'K (y : M) (hy : y ∉ Φ ⁻¹' K) : φ' y = 0 := by
    simp [φ', hφK _ hy]
  -- The operator `f ↦ L (P' (f s'))` on `N` is the pushforward of `g ↦ L' (P (g s))` on `M`.
  have heq : L ∘ₗ P' ∘ₗ (LinearMap.toSpanSingleton _ _ s').restrictScalars ℂ =
      Φ.pushforwardOperator (L' ∘ₗ P ∘ₗ (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ) := by
    refine LinearMap.ext fun f ↦ ContMDiffMap.ext fun z ↦ ?_
    simp [L', hs]
  have h₁ := classicalPrincipalSymbol_comp_comp_toSpanSingleton_of_apply_eq hP' s' hL hK hφK
    (Φ x) ξ
  have h₂ := classicalPrincipalSymbol_comp_comp_toSpanSingleton_of_apply_eq hP s hL'
    (Φ.toHomeomorph.isCompact_preimage.2 hK) hφ'K x
    (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) Φ x))
  rw [heq, classicalPrincipalSymbol_pushforwardOperator, h₂, hφx] at h₁
  exact h₁.symm.trans (by simp [φ', hφx])

/-- **The principal symbol under diffeomorphisms and bundle maps.** Let `Φ : M → N` be a
diffeomorphism, `A` a map from the sections of `E'` over `N` to those of `E` over `M` acting
through fibre maps `α_x : E'_{Φ x} → E_x` by `A s x = α_x (s (Φ x))`, and `B` a map from the
sections of `F` over `M` to those of `F'` over `N` acting through fibre maps
`β_x : F_x → F'_{Φ x}` by `B h (Φ x) = β_x (h x)`; for instance the actions on sections of smooth
bundle maps `E' → E` and `F → F'` covering `Φ⁻¹` and `Φ`. If `P : Γ(E) → Γ(F)` is a classical
pseudodifferential operator of order `m`, then for every covector `ξ ∈ T*_{Φ x} N`
`σ_m(B ∘ P ∘ A)(Φ x, ξ) = β_x ∘ σ_m(P)(x, ξ ∘ dΦ_x) ∘ α_x`. -/
theorem sectionClassicalPrincipalSymbol_comp_comp_of_apply_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {α : ∀ x, E' (Φ x) →ₗ[ℂ] E x}
    (hα : ∀ s x, A s x = α x (s (Φ x))) (hβ : ∀ h x, B h (Φ x) = β x (h x)) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (Φ x) →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m (B ∘ₗ P ∘ₗ A) (Φ x) ξ =
      β x ∘ₗ sectionClassicalPrincipalSymbol m P x
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) Φ x)) ∘ₗ α x := by
  -- The fibre maps make `A` semilinear over the composition with `Φ`.
  have hA (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯)
      (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯) :
      A (g • s) = Φ.compRightComplexAlgEquiv g • A s := by
    ext y
    simp [hα]
  ext w
  obtain ⟨s', hs', -⟩ := ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset
    (I := 𝓘(ℝ, CoordinateSpace n)) (F := V') (n := ∞) (Φ x) w univ_mem
  have h := sectionClassicalPrincipalSymbol_apply_eq_of_smul_eq Φ hP
    (comp_comp_mem_sectionClassicalPseudodifferentialOperators_of_map_smul Φ hP hA
      (map_smul_of_forall_apply_eq Φ hβ)) hβ
    (A s') s' (fun f ↦ by simp [hA]) x ξ
  rw [hs', hα, hs'] at h
  simpa using h

/-- **The principal symbols of intertwined operators.** Let `Φ : M → N` be a diffeomorphism, `A`
a map from the sections of `E` over `M` to those of `E'` over `N` acting through fibre maps
`α_x : E_x → E'_{Φ x}` by `A s (Φ x) = α_x (s x)`, and `B` a map from the sections of `F` to those
of `F'` acting through fibre maps `β_x : F_x → F'_{Φ x}` by `B h (Φ x) = β_x (h x)`. If
`P : Γ(E) → Γ(F)` and `P' : Γ(E') → Γ(F')` are classical pseudodifferential operators of order
`m` with `P' ∘ A = B ∘ P`, then for every covector `ξ ∈ T*_{Φ x} N`
`σ_m(P')(Φ x, ξ) ∘ α_x = β_x ∘ σ_m(P)(x, ξ ∘ dΦ_x)`. For `M = N`, `P' = P` and the actions of a
group on `M` and on the bundles, an equivariant operator has an equivariant principal symbol. -/
theorem sectionClassicalPrincipalSymbol_comp_eq_comp_of_intertwining
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯}
    {α : ∀ x, E x →ₗ[ℂ] E' (Φ x)}
    (hα : ∀ s x, A s (Φ x) = α x (s x)) (hβ : ∀ h x, B h (Φ x) = β x (h x))
    (hPA : P' ∘ₗ A = B ∘ₗ P) (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (Φ x) →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m P' (Φ x) ξ ∘ₗ α x =
      β x ∘ₗ sectionClassicalPrincipalSymbol m P x
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) Φ x)) := by
  -- The fibre maps make `A` semilinear over the composition with `Φ`.
  have hA (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯)
      (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      A (Φ.compRightComplexAlgEquiv g • s) = g • A s := by
    rw [map_smul_of_forall_apply_eq Φ hα, ← Diffeomorph.compRightComplexAlgEquiv_symm,
      AlgEquiv.symm_apply_apply]
  ext w
  obtain ⟨s, hs, -⟩ := ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset
    (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (n := ∞) x w univ_mem
  have h := sectionClassicalPrincipalSymbol_apply_eq_of_smul_eq Φ hP hP' hβ s (A s)
    (fun f ↦ by rw [← hA, ← LinearMap.comp_apply P' A, hPA, LinearMap.comp_apply]) x ξ
  rw [hα, hs] at h
  simpa using h

/-- Ellipticity of `P'` at `Φ x` and of `P` at `x` agree when the principal symbol of `P'` at each
covector `ξ` at `Φ x` is bijective exactly when that of `P` at `ξ ∘ dΦ_x` is: the cotangent map
`ξ ↦ ξ ∘ dΦ_x` of a diffeomorphism is a bijection of the nonzero covectors. -/
private theorem isSectionClassicalEllipticAt_iff_of_forall_bijective_iff
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}
    {x : M}
    (h : ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (Φ x) →L[ℝ] ℝ,
      Function.Bijective (sectionClassicalPrincipalSymbol m P' (Φ x) ξ) ↔
        Function.Bijective (sectionClassicalPrincipalSymbol m P x
          (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) Φ x)))) :
    IsSectionClassicalEllipticAt m P' (Φ x) ↔ IsSectionClassicalEllipticAt m P x := by
  rw [isSectionClassicalEllipticAt_iff, isSectionClassicalEllipticAt_iff,
    (Φ.comp_mfderiv_bijective (by simp) x).surjective.forall]
  exact forall_congr' fun ξ ↦ by rw [Ne, Ne, Φ.comp_mfderiv_eq_zero_iff (by simp) x, h]

/-- **Ellipticity under diffeomorphisms and bundle maps.** In the setting of
`TauCeti.sectionClassicalPrincipalSymbol_comp_comp_of_apply_eq`, if the fibre maps `α_x` and
`β_x` at `x` are bijective, then `B ∘ P ∘ A` is elliptic at `Φ x` exactly when `P` is elliptic at
`x`. -/
theorem isSectionClassicalEllipticAt_comp_comp_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {α : ∀ x, E' (Φ x) →ₗ[ℂ] E x}
    (hα : ∀ s x, A s x = α x (s (Φ x))) (hβ : ∀ h x, B h (Φ x) = β x (h x)) {x : M}
    (hαx : Function.Bijective (α x)) (hβx : Function.Bijective (β x)) :
    IsSectionClassicalEllipticAt m (B ∘ₗ P ∘ₗ A) (Φ x) ↔ IsSectionClassicalEllipticAt m P x := by
  refine isSectionClassicalEllipticAt_iff_of_forall_bijective_iff Φ fun ξ ↦ ?_
  rw [sectionClassicalPrincipalSymbol_comp_comp_of_apply_eq Φ hP hα hβ, LinearMap.coe_comp,
    LinearMap.coe_comp, Function.Bijective.of_comp_iff' hβx, Function.Bijective.of_comp_iff _ hαx]

/-- **Ellipticity under diffeomorphisms and bundle isomorphisms.** In the setting of
`TauCeti.sectionClassicalPrincipalSymbol_comp_comp_of_apply_eq`, if all fibre maps `α_x` and
`β_x` are bijective, then `B ∘ P ∘ A` is elliptic exactly when `P` is elliptic. -/
theorem isSectionClassicalElliptic_comp_comp_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {α : ∀ x, E' (Φ x) →ₗ[ℂ] E x}
    (hα : ∀ s x, A s x = α x (s (Φ x))) (hβ : ∀ h x, B h (Φ x) = β x (h x))
    (hαx : ∀ x, Function.Bijective (α x)) (hβx : ∀ x, Function.Bijective (β x)) :
    IsSectionClassicalElliptic m (B ∘ₗ P ∘ₗ A) ↔ IsSectionClassicalElliptic m P := by
  rw [isSectionClassicalElliptic_iff, isSectionClassicalElliptic_iff]
  exact Φ.surjective.forall.trans <| forall_congr' fun x ↦
    isSectionClassicalEllipticAt_comp_comp_iff Φ hP hα hβ (hαx x) (hβx x)

/-- **Ellipticity of intertwined operators.** In the setting of
`TauCeti.sectionClassicalPrincipalSymbol_comp_eq_comp_of_intertwining`, if the fibre maps `α_x`
and `β_x` at `x` are bijective, then `P'` is elliptic at `Φ x` exactly when `P` is elliptic at
`x`. -/
theorem isSectionClassicalEllipticAt_iff_of_intertwining
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯}
    {α : ∀ x, E x →ₗ[ℂ] E' (Φ x)}
    (hα : ∀ s x, A s (Φ x) = α x (s x)) (hβ : ∀ h x, B h (Φ x) = β x (h x))
    (hPA : P' ∘ₗ A = B ∘ₗ P) {x : M} (hαx : Function.Bijective (α x))
    (hβx : Function.Bijective (β x)) :
    IsSectionClassicalEllipticAt m P' (Φ x) ↔ IsSectionClassicalEllipticAt m P x := by
  refine isSectionClassicalEllipticAt_iff_of_forall_bijective_iff Φ fun ξ ↦ ?_
  have h := congrArg DFunLike.coe
    (sectionClassicalPrincipalSymbol_comp_eq_comp_of_intertwining Φ hP hP' hα hβ hPA x ξ)
  rw [LinearMap.coe_comp, LinearMap.coe_comp] at h
  rw [← Function.Bijective.of_comp_iff _ hαx, h, Function.Bijective.of_comp_iff' hβx]

/-- **Ellipticity of operators intertwined by bundle isomorphisms.** In the setting of
`TauCeti.sectionClassicalPrincipalSymbol_comp_eq_comp_of_intertwining`, if all fibre maps `α_x`
and `β_x` are bijective, then `P'` is elliptic exactly when `P` is elliptic. -/
theorem isSectionClassicalElliptic_iff_of_intertwining
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯}
    {α : ∀ x, E x →ₗ[ℂ] E' (Φ x)}
    (hα : ∀ s x, A s (Φ x) = α x (s x)) (hβ : ∀ h x, B h (Φ x) = β x (h x))
    (hPA : P' ∘ₗ A = B ∘ₗ P) (hαx : ∀ x, Function.Bijective (α x))
    (hβx : ∀ x, Function.Bijective (β x)) :
    IsSectionClassicalElliptic m P' ↔ IsSectionClassicalElliptic m P := by
  rw [isSectionClassicalElliptic_iff, isSectionClassicalElliptic_iff]
  exact Φ.surjective.forall.trans <| forall_congr' fun x ↦
    isSectionClassicalEllipticAt_iff_of_intertwining Φ hP hP' hα hβ hPA (hαx x) (hβx x)

end TauCeti
