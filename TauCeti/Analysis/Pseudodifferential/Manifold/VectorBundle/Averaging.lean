/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Diffeomorph
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.SymbolQuantization
public import TauCeti.Geometry.Diffeomorphism.PushforwardOperator
public import TauCeti.RepresentationTheory.Invariants
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Averaging pseudodifferential operators between bundles over a finite group

Let a finite group `G` act on a manifold `M` modelled on `ℝⁿ` by diffeomorphisms `ρ g`, and on the
sections of smooth complex vector bundles `E`, `F` of finite rank over `M` by representations
`σ_E`, `σ_F` covering this action, for instance through smooth bundle maps `E → E` and `F → F`
covering the action on `M`. Then `G` acts on the operators `Γ(E) → Γ(F)` by
`g • P = σ_F(g) ∘ P ∘ σ_E(g)⁻¹` (`Representation.linHom`), and Mathlib's
`Representation.averageMap` of this action is the average `|G|⁻¹ ∑_g σ_F(g) ∘ P ∘ σ_E(g)⁻¹`, an
operator commuting with the actions of `G`. This is how an operator between bundles is made
equivariant without changing its order or, when its principal symbol is already invariant, its
principal symbol. The scalar forms are in
`TauCeti.Analysis.Pseudodifferential.Manifold.Averaging`.

* Each translate `g • P` of a classical pseudodifferential operator of order `m` is again one,
  since `σ_F(g) ∘ P ∘ σ_E(g)⁻¹` is
  (`TauCeti.linHom_apply_mem_sectionClassicalPseudodifferentialOperators_iff`, from
  `TauCeti.comp_comp_mem_sectionClassicalPseudodifferentialOperators_of_map_smul`), and so is the
  average (`TauCeti.averageMap_linHom_mem_sectionClassicalPseudodifferentialOperators`), whose
  principal symbol is the average of those of the translates
  (`TauCeti.sectionClassicalPrincipalSymbol_averageMap_linHom`).

Now let the actions on sections be given by fibre maps `α_E(g)_x : E_x → E_{g x}` and
`α_F(g)_x : F_x → F_{g x}`, that is `(σ_E(g) s)(g x) = α_E(g)_x (s x)`, and likewise for `F`.

* The principal symbol of a translate is the principal symbol of `P` transported by the action on
  the cotangent bundle and on the fibres,
  `σ_m(g • P)(g x, ξ) ∘ α_E(g)_x = α_F(g)_x ∘ σ_m(P)(x, ξ ∘ dg_x)`
  (`TauCeti.sectionClassicalPrincipalSymbol_linHom_apply_comp`).
* Call a `Hom(E, F)`-valued function `s` on the cotangent bundle **invariant** if
  `s(g x, ξ) ∘ α_E(g)_x = α_F(g)_x ∘ s(x, ξ ∘ dg_x)` for all `g`, `x` and `ξ`. An equivariant
  operator has an invariant principal symbol
  (`TauCeti.sectionClassicalPrincipalSymbol_comp_eq_comp_of_intertwining`). Averaging keeps an
  invariant principal symbol
  (`TauCeti.sectionClassicalPrincipalSymbol_averageMap_linHom_of_forall_comp_eq`), so it changes
  such an operator only by an operator of order `m - 1`
  (`TauCeti.averageMap_linHom_sub_self_mem_sectionClassicalPseudodifferentialOperators`) and keeps
  its ellipticity (`TauCeti.isSectionClassicalElliptic_averageMap_linHom_iff`).
* On a σ-compact manifold, the principal symbols of the equivariant classical pseudodifferential
  operators of order `m` are exactly the invariant smooth homogeneous symbols of degree `m`
  (`TauCeti.exists_isIntertwiningMap_sectionClassicalPrincipalSymbol_eq_iff`): average any operator
  with the prescribed principal symbol
  (`TauCeti.sectionClassicalPrincipalSymbolLinearMap_surjective`).

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging pseudodifferential operators over a compact group).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem
  18.1.17 (invariance of the classical operators and their principal symbols under
  diffeomorphisms).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {G : Type*} [Group G] {ρ : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  {σE : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {σF : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-! ### The order of translates and averages -/

/-- **Translates of classical operators.** Let a group `G` act on `M` by diffeomorphisms `ρ g`, and
on the sections of `E` and of `F`, with finite-dimensional fibres, by representations `σ_E` and
`σ_F` covering this action: `σ_E(g) (f s) = (f ∘ (ρ g)⁻¹) σ_E(g) s`, and likewise for `σ_F`, for
instance through smooth bundle maps `E → E` and `F → F` covering `ρ g`. Then the translate
`σ_F(g) ∘ P ∘ σ_E(g)⁻¹` of `P : Γ(E) → Γ(F)` is a classical pseudodifferential operator of order
`m` exactly when `P` is. -/
theorem linHom_apply_mem_sectionClassicalPseudodifferentialOperators_iff [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W]
    (hσE : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) s,
      σE g (f • s) = (ρ g).symm.compRightComplexAlgEquiv f • σE g s)
    (hσF : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) h,
      σF g (f • h) = (ρ g).symm.compRightComplexAlgEquiv f • σF g h) (g : G) :
    Representation.linHom σE σF g P ∈ sectionClassicalPseudodifferentialOperators m ↔
      P ∈ sectionClassicalPseudodifferentialOperators m := by
  have key (g : G) {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
      (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) :
      Representation.linHom σE σF g Q ∈ sectionClassicalPseudodifferentialOperators m := by
    rw [Representation.linHom_apply]
    refine comp_comp_mem_sectionClassicalPseudodifferentialOperators_of_map_smul (ρ g) hQ
      (fun f s ↦ ?_) (hσF g)
    rw [hσE, map_inv, Diffeomorph.inv_def, Diffeomorph.symm_symm]
  refine ⟨fun h ↦ ?_, key g⟩
  simpa only [Representation.inv_self_apply] using key g⁻¹ h

/-- **Averaging over a finite group preserves the order.** Let a finite group `G` act on `M` by
diffeomorphisms `ρ g`, and on the sections of `E` and of `F`, with finite-dimensional fibres, by
representations `σ_E` and `σ_F` covering this action:
`σ_E(g) (f s) = (f ∘ (ρ g)⁻¹) σ_E(g) s`, and likewise for `σ_F`, for instance through smooth
bundle maps `E → E` and `F → F` covering `ρ g`. If `P : Γ(E) → Γ(F)` is a classical
pseudodifferential operator of order `m`, then so is its average
`|G|⁻¹ ∑_g σ_F(g) ∘ P ∘ σ_E(g)⁻¹`, an operator commuting with the actions of `G`
(`Representation.averageMap`, `Representation.linHom`). -/
theorem averageMap_linHom_mem_sectionClassicalPseudodifferentialOperators [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] [Fintype G]
    (hσE : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) s,
      σE g (f • s) = (ρ g).symm.compRightComplexAlgEquiv f • σE g s)
    (hσF : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) h,
      σF g (f • h) = (ρ g).symm.compRightComplexAlgEquiv f • σF g h)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    Representation.averageMap (Representation.linHom σE σF) P ∈
      sectionClassicalPseudodifferentialOperators m := by
  rw [Representation.averageMap_apply]
  exact Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun g _ ↦
    (linHom_apply_mem_sectionClassicalPseudodifferentialOperators_iff hσE hσF g).2 hP

/-- **The principal symbol of the average.** The principal symbol of the average
`|G|⁻¹ ∑_g g • P` of a classical pseudodifferential operator `P` of order `m` over a finite group
`G` acting on the sections as above is the average of the principal symbols of the translates
`g • P = σ_F(g) ∘ P ∘ σ_E(g)⁻¹`. For actions through fibre maps,
`TauCeti.sectionClassicalPrincipalSymbol_linHom_apply_comp` computes these from that of `P`. -/
theorem sectionClassicalPrincipalSymbol_averageMap_linHom [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] [Fintype G]
    (hσE : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) s,
      σE g (f • s) = (ρ g).symm.compRightComplexAlgEquiv f • σE g s)
    (hσF : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) h,
      σF g (f • h) = (ρ g).symm.compRightComplexAlgEquiv f • σF g h)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (y : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m (Representation.averageMap (Representation.linHom σE σF) P)
        y ξ =
      ⅟(Fintype.card G : ℂ) •
        ∑ g : G, sectionClassicalPrincipalSymbol m (Representation.linHom σE σF g P) y ξ := by
  have hmem (g : G) :=
    (linHom_apply_mem_sectionClassicalPseudodifferentialOperators_iff hσE hσF g).2 hP
  rw [Representation.averageMap_apply,
    sectionClassicalPrincipalSymbol_smul (Submodule.sum_mem _ fun g _ ↦ hmem g),
    sectionClassicalPrincipalSymbol_sum _ fun g _ ↦ hmem g]

/-! ### Actions through fibre maps -/

section FibreMap

variable {αE : ∀ (g : G) (x : M), E x →ₗ[ℂ] E (ρ g x)}
  {αF : ∀ (g : G) (x : M), F x →ₗ[ℂ] F (ρ g x)}

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- An action on sections through fibre maps `α(g)_x : E_x → E_{g x}` covering `ρ` is semilinear
over the action of `G` on functions. -/
private theorem map_smul_of_forall_apply_eq (hαE : ∀ g s x, σE g s (ρ g x) = αE g x (s x)) (g : G)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    σE g (f • s) = (ρ g).symm.compRightComplexAlgEquiv f • σE g s := by
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, ρ g x = y := ⟨_, (ρ g).apply_symm_apply y⟩
  simp [hαE]

/-- The fibre maps through which a representation acts on sections are surjective: every vector
of `E_{g x}` is the value at `g x` of a smooth section, the image under `σ_E(g)` of a section. -/
private theorem surjective_of_forall_apply_eq (hαE : ∀ g s x, σE g s (ρ g x) = αE g x (s x))
    (g : G) (x : M) : Function.Surjective (αE g x) := fun w ↦ by
  obtain ⟨s, hs, -⟩ := ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset
    (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (n := ∞) (ρ g x) w Filter.univ_mem
  exact ⟨σE g⁻¹ s x, by rw [← hαE, Representation.self_inv_apply, hs]⟩

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- **The principal symbol of a translate.** Let `G` act on `M` by diffeomorphisms `ρ g` and on the
sections of `E` and `F` through fibre maps `α_E(g)_x : E_x → E_{g x}` and
`α_F(g)_x : F_x → F_{g x}`, so that `(σ_E(g) s)(g x) = α_E(g)_x (s x)`, and likewise for `σ_F`.
Then the principal symbol of the translate `g • P = σ_F(g) ∘ P ∘ σ_E(g)⁻¹` is that of `P`
transported along `g`: for every covector `ξ ∈ T*_{g x} M`,
`σ_m(g • P)(g x, ξ) ∘ α_E(g)_x = α_F(g)_x ∘ σ_m(P)(x, ξ ∘ dg_x)`. -/
theorem sectionClassicalPrincipalSymbol_linHom_apply_comp
    (hαE : ∀ g s x, σE g s (ρ g x) = αE g x (s x))
    (hαF : ∀ g h x, σF g h (ρ g x) = αF g x (h x)) (g : G) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (ρ g x) →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m (Representation.linHom σE σF g P) (ρ g x) ξ ∘ₗ αE g x =
      αF g x ∘ₗ sectionClassicalPrincipalSymbol m P x
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) x)) := by
  have hmem := linHom_apply_mem_sectionClassicalPseudodifferentialOperators_iff (P := P) (m := m)
    (map_smul_of_forall_apply_eq hαE) (map_smul_of_forall_apply_eq hαF) g
  by_cases hP : P ∈ sectionClassicalPseudodifferentialOperators m
  · refine sectionClassicalPrincipalSymbol_comp_eq_comp_of_intertwining (ρ g) hP (hmem.2 hP)
      (hαE g) (hαF g) ?_ x ξ
    ext s : 1
    simp
  · rw [sectionClassicalPrincipalSymbol_of_notMem hP,
      sectionClassicalPrincipalSymbol_of_notMem (hmem.not.2 hP)]
    simp

variable [Fintype G]

/-- **Averaging fixes invariant principal symbols.** If the principal symbol of a classical
pseudodifferential operator `P` of order `m` is invariant under the actions of a finite group `G`
through fibre maps `α_E(g)_x : E_x → E_{g x}` and `α_F(g)_x : F_x → F_{g x}`,
`σ_m(P)(g x, ξ) ∘ α_E(g)_x = α_F(g)_x ∘ σ_m(P)(x, ξ ∘ dg_x)`, then the average
`|G|⁻¹ ∑_g σ_F(g) ∘ P ∘ σ_E(g)⁻¹` has the same principal symbol as `P`. -/
theorem sectionClassicalPrincipalSymbol_averageMap_linHom_of_forall_comp_eq
    (hαE : ∀ g s x, σE g s (ρ g x) = αE g x (s x))
    (hαF : ∀ g h x, σF g h (ρ g x) = αF g x (h x))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hσ : ∀ (g : G) (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (ρ g x) →L[ℝ] ℝ),
      sectionClassicalPrincipalSymbol m P (ρ g x) ξ ∘ₗ αE g x =
        αF g x ∘ₗ sectionClassicalPrincipalSymbol m P x
          (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) x)))
    (y : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m (Representation.averageMap (Representation.linHom σE σF) P)
        y ξ =
      sectionClassicalPrincipalSymbol m P y ξ := by
  -- Each translate has the principal symbol of `P`: compare both on the image of `α_E(g)_x`,
  -- which is all of `E_y` for `y = g x`.
  have h (g : G) : sectionClassicalPrincipalSymbol m (Representation.linHom σE σF g P) y ξ =
      sectionClassicalPrincipalSymbol m P y ξ := by
    obtain ⟨x, rfl⟩ : ∃ x, ρ g x = y := ⟨_, (ρ g).apply_symm_apply y⟩
    refine (LinearMap.cancel_right (surjective_of_forall_apply_eq hαE g x)).1 ?_
    rw [sectionClassicalPrincipalSymbol_linHom_apply_comp hαE hαF, hσ]
  rw [sectionClassicalPrincipalSymbol_averageMap_linHom (map_smul_of_forall_apply_eq hαE)
      (map_smul_of_forall_apply_eq hαF) hP, Finset.sum_congr rfl fun g _ ↦ h g, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, invOf_mul_self, one_smul]

/-- **Averaging changes an invariant principal symbol only in lower order.** If the principal
symbol of a classical pseudodifferential operator `P` of order `m` is invariant under the actions
of a finite group `G` through fibre maps, then its average `|G|⁻¹ ∑_g σ_F(g) ∘ P ∘ σ_E(g)⁻¹`
differs from `P` by a classical pseudodifferential operator of order `m - 1`. -/
theorem averageMap_linHom_sub_self_mem_sectionClassicalPseudodifferentialOperators
    (hαE : ∀ g s x, σE g s (ρ g x) = αE g x (s x))
    (hαF : ∀ g h x, σF g h (ρ g x) = αF g x (h x))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hσ : ∀ (g : G) (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (ρ g x) →L[ℝ] ℝ),
      sectionClassicalPrincipalSymbol m P (ρ g x) ξ ∘ₗ αE g x =
        αF g x ∘ₗ sectionClassicalPrincipalSymbol m P x
          (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) x))) :
    Representation.averageMap (Representation.linHom σE σF) P - P ∈
      sectionClassicalPseudodifferentialOperators (m - 1) :=
  sub_mem_sectionClassicalPseudodifferentialOperators_of_sectionClassicalPrincipalSymbol_eq
    (averageMap_linHom_mem_sectionClassicalPseudodifferentialOperators
      (map_smul_of_forall_apply_eq hαE) (map_smul_of_forall_apply_eq hαF) hP) hP
    (sectionClassicalPrincipalSymbol_averageMap_linHom_of_forall_comp_eq hαE hαF hP hσ)

/-- **Averaging keeps the ellipticity of an invariant principal symbol.** If the principal symbol
of a classical pseudodifferential operator `P` of order `m` is invariant under the actions of a
finite group `G` through fibre maps, then the average `|G|⁻¹ ∑_g σ_F(g) ∘ P ∘ σ_E(g)⁻¹` is
elliptic exactly when `P` is. -/
theorem isSectionClassicalElliptic_averageMap_linHom_iff
    (hαE : ∀ g s x, σE g s (ρ g x) = αE g x (s x))
    (hαF : ∀ g h x, σF g h (ρ g x) = αF g x (h x))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hσ : ∀ (g : G) (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (ρ g x) →L[ℝ] ℝ),
      sectionClassicalPrincipalSymbol m P (ρ g x) ξ ∘ₗ αE g x =
        αF g x ∘ₗ sectionClassicalPrincipalSymbol m P x
          (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) x))) :
    IsSectionClassicalElliptic m (Representation.averageMap (Representation.linHom σE σF) P) ↔
      IsSectionClassicalElliptic m P := by
  rw [← add_sub_cancel P (Representation.averageMap (Representation.linHom σE σF) P)]
  exact isSectionClassicalElliptic_add_iff
    (averageMap_linHom_sub_self_mem_sectionClassicalPseudodifferentialOperators hαE hαF hP hσ)

omit [Fintype G] in
/-- **Principal symbols of equivariant operators.** Let a finite group `G` act on a σ-compact
manifold `M` by diffeomorphisms and on the sections of `E` and `F` through fibre maps
`α_E(g)_x : E_x → E_{g x}` and `α_F(g)_x : F_x → F_{g x}`. A `Hom(E, F)`-valued function `s` on
the cotangent bundle is the principal symbol of a `G`-equivariant classical pseudodifferential
operator of order `m` exactly when it is a smooth positively homogeneous symbol of degree `m`
that is invariant, `s(g x, ξ) ∘ α_E(g)_x = α_F(g)_x ∘ s(x, ξ ∘ dg_x)`. For the converse, average
any classical operator with principal symbol `s`. -/
theorem exists_isIntertwiningMap_sectionClassicalPrincipalSymbol_eq_iff [Finite G]
    [SigmaCompactSpace M]
    (hαE : ∀ g s x, σE g s (ρ g x) = αE g x (s x))
    (hαF : ∀ g h x, σF g h (ρ g x) = αF g x (h x))
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x} :
    (∃ P ∈ sectionClassicalPseudodifferentialOperators (V := V) (E := E) (W := W) (F := F) m,
      σE.IsIntertwiningMap σF P ∧ sectionClassicalPrincipalSymbol m P = s) ↔
      s ∈ sectionHomogeneousCotangentSymbols n V E W F m ∧
        ∀ (g : G) (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (ρ g x) →L[ℝ] ℝ),
          s (ρ g x) ξ ∘ₗ αE g x =
            αF g x ∘ₗ s x
              (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) x)) := by
  have := Fintype.ofFinite G
  refine ⟨?_, fun ⟨hs, hsG⟩ ↦ ?_⟩
  · rintro ⟨P, hP, hPG, rfl⟩
    exact ⟨sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols,
      fun g x ξ ↦ sectionClassicalPrincipalSymbol_comp_eq_comp_of_intertwining (ρ g) hP hP (hαE g)
        (hαF g) (LinearMap.ext (hPG.isIntertwining g)) x ξ⟩
  obtain ⟨⟨P, hP⟩, hPs⟩ := sectionClassicalPrincipalSymbolLinearMap_surjective ⟨s, hs⟩
  have hPs : sectionClassicalPrincipalSymbol m P = s := by simpa using congrArg Subtype.val hPs
  subst hPs
  refine ⟨_, averageMap_linHom_mem_sectionClassicalPseudodifferentialOperators
      (map_smul_of_forall_apply_eq hαE) (map_smul_of_forall_apply_eq hαF) hP,
    (Representation.mem_linHom_invariants_iff_isIntertwining _).1 fun g ↦ ?_,
    funext fun y ↦ funext fun ξ ↦
      sectionClassicalPrincipalSymbol_averageMap_linHom_of_forall_comp_eq hαE hαF hP hsG y ξ⟩
  simpa using Representation.averageMap_invariant (Representation.linHom σE σF) P g

end FibreMap

end TauCeti
