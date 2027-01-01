/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.ComplexModule
public import TauCeti.LinearAlgebra.End.GroupInverse
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompactSupport.Complexification.Basic

/-!
# Complexification of differential operators between vector bundles

Base change of an operator on real sections acts on the real and imaginary parts of sections
of the complexified bundles. The identification of complexified real sections with sections of
the complexified bundle is the native `ContMDiffSection.complexificationEquiv`.

At every regularity level, complexification preserves the order filtration of differential
operators. The key identity is that commutators with real functions commute with
complexification. For a complex multiplier, decompose it into its real part plus `i` times its
imaginary part and use complex linearity of the commutator in the multiplier.

The inclusion `s ↦ 1 ⊗ s` of the real sections and the real part of a complexified section commute
with multiplication by real functions, so they are differential operators of order zero
(`ContMDiffSection.oneTmulLinearMap_mem_differentialOperators_zero`,
`ContMDiffSection.realPartLinearMap_mem_differentialOperators_zero`).

The complexification of an operator that does not enlarge supports does not enlarge supports
either (`ContMDiffSection.tsupport_complexifyLinearMap_apply_subset`).

If the complexified operator has a finite-dimensional kernel, so does the original one
(`ContMDiffSection.finiteDimensional_ker_of_complexifyLinearMap`), and likewise for the cokernel
(`ContMDiffSection.finiteDimensional_quotient_range_of_complexifyLinearMap`). A section lies in the
kernel of the complexified operator exactly when its real and imaginary parts lie in the kernel of
the original one (`ContMDiffSection.mem_ker_complexifyLinearMap_iff`), so the complexified operator
is injective exactly when the original one is
(`ContMDiffSection.injective_complexifyLinearMap_iff`). An operator is determined by its
complexification (`ContMDiffSection.complexifyLinearMap_injective`). Complexification preserves the
identities `D D' = D' D`, `D D' D = D` and `D' D D' = D'` that recognize `D'` as the group
inverse of `D`, so the complexification of `D'` is the group inverse of the complexification of
`D` (`ContMDiffSection.isCompl_range_ker_complexifyLinearMap_of_commute`,
`ContMDiffSection.groupInverse_complexifyLinearMap_eq_of_commute`).
-/

public noncomputable section

open Bundle
open scoped ContDiff Manifold TensorProduct

section Complexification

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {r : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, TauCeti.IsComplexificationTopology (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {W : M → Type*}
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, TauCeti.IsComplexificationTopology (W x)]

open TauCeti

local notation "Γℂ⟮" A ", " U "; " n "⟯" => Cₛ^n⟮I; Complexification A, fun x ↦ ℂ ⊗[ℝ] U x⟯

namespace ContMDiffSection

variable {r' : ℕ∞ω}

/-- Real-linear complexification of section operators by base change and the canonical
equivalences with sections of the complexified bundles. -/
def complexifyLinearMap :
    (Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯) →ₗ[ℝ]
      (Γℂ⟮F, V; r⟯ →ₗ[ℂ] Γℂ⟮G, W; r'⟯) :=
  ((complexificationEquiv I F r V).arrowCongr
    (complexificationEquiv I G r' W)).toLinearMap.restrictScalars ℝ ∘ₗ
      LinearMap.baseChangeHom ℝ ℂ _ _

/-- The complexified operator applies the original operator separately to the real and imaginary
parts of a section. -/
theorem complexifyLinearMap_apply (D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯)
    (s : Γℂ⟮F, V; r⟯) :
    complexifyLinearMap D s =
      oneTmulLinearMap I G r' W (D (realPartLinearMap I F r V s)) +
        ITmulLinearMap I G r' W (D (imaginaryPartLinearMap I F r V s)) := by
  simp [complexifyLinearMap, complexificationEquiv_tmul_eq_smul, I_smul_oneTmulLinearMap]

/-- On a section included from the real bundle, complexification evaluates to the inclusion of
the original result. -/
@[simp]
theorem complexifyLinearMap_oneTmulLinearMap (D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯)
    (s : Cₛ^r⟮I; F, V⟯) :
    complexifyLinearMap D (oneTmulLinearMap I F r V s) = oneTmulLinearMap I G r' W (D s) := by
  simp [complexifyLinearMap_apply]

/-- A complex-linear operator between complexified sections is the complexification of `D`
exactly when it agrees with `D` on the sections included from the real bundle: the real and
imaginary inclusions of the real sections span the complexified sections over `ℂ`. -/
theorem eq_complexifyLinearMap_iff {D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯}
    {Q : Γℂ⟮F, V; r⟯ →ₗ[ℂ] Γℂ⟮G, W; r'⟯} :
    Q = complexifyLinearMap D ↔
      ∀ s, Q (oneTmulLinearMap I F r V s) = oneTmulLinearMap I G r' W (D s) := by
  refine ⟨fun h s ↦ by rw [h, complexifyLinearMap_oneTmulLinearMap], fun h ↦ ?_⟩
  refine LinearMap.ext fun σ ↦ ?_
  rw [← oneTmulLinearMap_realPartLinearMap_add_ITmulLinearMap_imaginaryPartLinearMap σ,
    ← I_smul_oneTmulLinearMap, map_add, map_add, map_smul, map_smul, h, h,
    complexifyLinearMap_oneTmulLinearMap, complexifyLinearMap_oneTmulLinearMap]

/-- On a section included as an imaginary part, complexification evaluates to the imaginary
inclusion of the original result. -/
@[simp]
theorem complexifyLinearMap_ITmulLinearMap (D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯)
    (s : Cₛ^r⟮I; F, V⟯) :
    complexifyLinearMap D (ITmulLinearMap I F r V s) = ITmulLinearMap I G r' W (D s) := by
  simp [complexifyLinearMap_apply]

/-- The real part after the complexified operator is the original operator on the real part. -/
@[simp]
theorem realPartLinearMap_complexifyLinearMap (D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯)
    (s : Γℂ⟮F, V; r⟯) :
    realPartLinearMap I G r' W (complexifyLinearMap D s) = D (realPartLinearMap I F r V s) := by
  simp [complexifyLinearMap_apply]

/-- The imaginary part after the complexified operator is the original operator on the imaginary
part. -/
@[simp]
theorem imaginaryPartLinearMap_complexifyLinearMap (D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯)
    (s : Γℂ⟮F, V; r⟯) :
    imaginaryPartLinearMap I G r' W (complexifyLinearMap D s) =
      D (imaginaryPartLinearMap I F r V s) := by
  simp [complexifyLinearMap_apply]

/-- The complexification of a section operator that does not enlarge supports does not enlarge
supports either: it acts by the operator on the real and on the imaginary parts. -/
theorem tsupport_complexifyLinearMap_apply_subset {D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯}
    (hD : ∀ s, (D s).tsupport ⊆ s.tsupport) (σ : Γℂ⟮F, V; r⟯) :
    (complexifyLinearMap D σ).tsupport ⊆ σ.tsupport := by
  rw [tsupport_eq_union_complexificationEquivProd, tsupport_eq_union_complexificationEquivProd]
  simp only [complexificationEquivProd_apply, realPartLinearMap_complexifyLinearMap,
    imaginaryPartLinearMap_complexifyLinearMap]
  exact Set.union_subset_union (hD _) (hD _)

/-- **Complexified operators commute with conjugation**: the complexification of a real operator
`D` applies `D` to the real and imaginary parts, and conjugation negates the imaginary part. -/
@[simp]
theorem complexifyLinearMap_conjEquiv (D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯)
    (σ : Γℂ⟮F, V; r⟯) :
    complexifyLinearMap D (conjEquiv I F r V σ) = conjEquiv I G r' W (complexifyLinearMap D σ) := by
  apply (complexificationEquivProd I G r' W).injective
  simp

/-- If the complexification of a section operator has a finite-dimensional kernel, so does the
operator: `s ↦ 1 ⊗ s` embeds `ker D` into `ker D_ℂ`, injectively since the real part of `1 ⊗ s`
is `s`. -/
theorem finiteDimensional_ker_of_complexifyLinearMap {D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯}
    (h : FiniteDimensional ℝ ((LinearMap.ker (complexifyLinearMap D)).restrictScalars ℝ)) :
    FiniteDimensional ℝ (LinearMap.ker D) := by
  refine Module.Finite.of_injective ((oneTmulLinearMap I F r V).restrict
    (q := (LinearMap.ker (complexifyLinearMap D)).restrictScalars ℝ) fun s hs ↦ ?_) ?_
  · simp [complexifyLinearMap_oneTmulLinearMap, LinearMap.mem_ker.1 hs]
  · intro s t hst
    simpa using congrArg (realPartLinearMap I F r V ∘ Subtype.val) hst

/-- If the complexification of a section operator has a finite-dimensional cokernel, so does the
operator: `s ↦ 1 ⊗ s` induces a map from `Γ(W) ⧸ range D` to `Γ(ℂ ⊗ W) ⧸ range D_ℂ`, injective
since the real part of `D_ℂ u` is `D` applied to the real part of `u`. -/
theorem finiteDimensional_quotient_range_of_complexifyLinearMap
    {D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯}
    (h : FiniteDimensional ℝ
      (Γℂ⟮G, W; r'⟯ ⧸ (LinearMap.range (complexifyLinearMap D)).restrictScalars ℝ)) :
    FiniteDimensional ℝ (Cₛ^r'⟮I; G, W⟯ ⧸ LinearMap.range D) := by
  set P := (LinearMap.range (complexifyLinearMap D)).restrictScalars ℝ
  have hle : LinearMap.range D ≤ LinearMap.ker (P.mkQ ∘ₗ oneTmulLinearMap I G r' W) := by
    rintro _ ⟨s, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨oneTmulLinearMap I F r V s, complexifyLinearMap_oneTmulLinearMap D s⟩
  refine Module.Finite.of_injective ((LinearMap.range D).liftQ _ hle) <| LinearMap.ker_eq_bot.1 <|
    Submodule.ker_liftQ_eq_bot _ _ hle fun f hf ↦ ?_
  -- If `1 ⊗ f = D_ℂ u`, then `f` is the real part of `D_ℂ u`, that is `D` of the real part of `u`.
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at hf
  obtain ⟨u, hu⟩ := hf
  exact ⟨realPartLinearMap I F r V u, by simpa using congrArg (realPartLinearMap I G r' W) hu⟩

/-- A section of the complexified bundle lies in the kernel of the complexification of `D`
exactly when its real and imaginary parts lie in the kernel of `D`. -/
theorem mem_ker_complexifyLinearMap_iff {D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯}
    {σ : Γℂ⟮F, V; r⟯} :
    σ ∈ LinearMap.ker (complexifyLinearMap D) ↔
      realPartLinearMap I F r V σ ∈ LinearMap.ker D ∧
        imaginaryPartLinearMap I F r V σ ∈ LinearMap.ker D := by
  simp only [LinearMap.mem_ker]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ by simp [complexifyLinearMap_apply, h₁, h₂]⟩
  · simpa using congrArg (realPartLinearMap I G r' W) h
  · simpa using congrArg (imaginaryPartLinearMap I G r' W) h

/-- A real-linear section operator is determined by its complexification. -/
theorem complexifyLinearMap_injective :
    Function.Injective (complexifyLinearMap : (Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯) → _) :=
  fun D D' h ↦ LinearMap.ext fun s ↦ by
    simpa using congrArg (realPartLinearMap I G r' W)
      (LinearMap.congr_fun h (oneTmulLinearMap I F r V s))

/-- The complexification of a section operator is injective exactly when the operator is. -/
@[simp]
theorem injective_complexifyLinearMap_iff {D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯} :
    Function.Injective (complexifyLinearMap D) ↔ Function.Injective D := by
  refine ⟨fun h s t hst ↦ ?_, fun h ↦ (injective_iff_map_eq_zero _).2 fun σ hσ ↦ ?_⟩
  · have := h (a₁ := oneTmulLinearMap I F r V s) (a₂ := oneTmulLinearMap I F r V t) (by simp [hst])
    simpa using congrArg (realPartLinearMap I F r V) this
  · obtain ⟨hre, him⟩ := mem_ker_complexifyLinearMap_iff.1 (LinearMap.mem_ker.2 hσ)
    rw [← oneTmulLinearMap_realPartLinearMap_add_ITmulLinearMap_imaginaryPartLinearMap σ,
      (map_eq_zero_iff D h).1 hre, (map_eq_zero_iff D h).1 him, map_zero, map_zero, add_zero]

/-- Complexification commutes with composition of section operators. -/
theorem complexifyLinearMap_comp {r'' : ℕ∞ω} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {U : M → Type*} [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
    [∀ x, TopologicalSpace (U x)] [TopologicalSpace (TotalSpace K U)]
    [FiberBundle K U] [VectorBundle ℝ K U]
    [∀ x, TopologicalSpace (ℂ ⊗[ℝ] U x)] [∀ x, TauCeti.IsComplexificationTopology (U x)]
    (D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯) (D' : Cₛ^r'⟮I; G, W⟯ →ₗ[ℝ] Cₛ^r''⟮I; K, U⟯) :
    complexifyLinearMap (D' ∘ₗ D) = complexifyLinearMap D' ∘ₗ complexifyLinearMap D := by
  refine LinearMap.ext fun s ↦ (ContMDiffSection.complexificationEquivProd I K r'' U).injective ?_
  apply Prod.ext <;> simp

/-- The complexification of the identity is the identity. -/
@[simp]
theorem complexifyLinearMap_id :
    complexifyLinearMap (LinearMap.id : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r⟮I; F, V⟯) = LinearMap.id := by
  refine LinearMap.ext fun s ↦ (ContMDiffSection.complexificationEquivProd I F r V).injective ?_
  apply Prod.ext <;> simp

/-- Complexification preserves commutation of section endomorphisms. -/
theorem _root_.Commute.complexifyLinearMap {D D' : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r⟮I; F, V⟯}
    (h : Commute D D') : Commute (complexifyLinearMap D) (complexifyLinearMap D') := by
  rw [commute_iff_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← complexifyLinearMap_comp,
    ← complexifyLinearMap_comp]
  exact congrArg ContMDiffSection.complexifyLinearMap h.eq

/-- The range and the kernel of the complexification of a section endomorphism `D` are
complementary as soon as some `D'` commuting with `D` satisfies `D D' D = D`. -/
theorem isCompl_range_ker_complexifyLinearMap_of_commute
    {D D' : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r⟮I; F, V⟯} (hDD' : Commute D D') (hDD'D : D ∘ₗ D' ∘ₗ D = D) :
    IsCompl (LinearMap.range (complexifyLinearMap D)) (LinearMap.ker (complexifyLinearMap D)) :=
  LinearMap.isCompl_range_ker_of_commute hDD'.complexifyLinearMap
    (by rw [← complexifyLinearMap_comp, ← complexifyLinearMap_comp, hDD'D])

/-- **Complexification preserves group inverses.** If `D'` commutes with the section endomorphism
`D` and satisfies `D D' D = D` and `D' D D' = D'`, then the complexification of `D'` is the group
inverse of the complexification of `D`. -/
theorem groupInverse_complexifyLinearMap_eq_of_commute
    {D D' : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r⟮I; F, V⟯}
    (h : IsCompl (LinearMap.range (complexifyLinearMap D)) (LinearMap.ker (complexifyLinearMap D)))
    (hDD' : Commute D D') (hDD'D : D ∘ₗ D' ∘ₗ D = D) (hD'DD' : D' ∘ₗ D ∘ₗ D' = D') :
    (complexifyLinearMap D).groupInverse h = complexifyLinearMap D' :=
  LinearMap.groupInverse_eq_of_commute h hDD'.complexifyLinearMap
    (by rw [← complexifyLinearMap_comp, ← complexifyLinearMap_comp, hDD'D])
    (by rw [← complexifyLinearMap_comp, ← complexifyLinearMap_comp, hD'DD'])

/-- The commutator with multiplication by a real function commutes with complexification of a
section operator. -/
@[simp]
theorem smulCommutator_ofReal_complexifyLinearMap (f : C^r⟮I, M; ℝ⟯)
    (D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r⟮I; G, W⟯) :
    smulCommutator ℂ (ContMDiffMap.ofReal f) (complexifyLinearMap D) =
      complexifyLinearMap (smulCommutator ℝ f D) := by
  refine LinearMap.ext fun s ↦ (ContMDiffSection.complexificationEquivProd I G r W).injective ?_
  apply Prod.ext <;> simp

/-- For a complex multiplier the commutator splits into the complexifications of the
commutators of the original section operator with the real and imaginary parts. -/
theorem smulCommutator_complexifyLinearMap (f : C^r⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯)
    (D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r⟮I; G, W⟯) :
    smulCommutator ℂ f (complexifyLinearMap D) =
      complexifyLinearMap (smulCommutator ℝ f.re D) +
        Complex.I • complexifyLinearMap (smulCommutator ℝ f.im D) := by
  calc
    _ = smulCommutator ℂ (ContMDiffMap.ofReal f.re + Complex.I • ContMDiffMap.ofReal f.im)
        (complexifyLinearMap D) := by rw [ContMDiffMap.ofReal_re_add_I_smul_im]
    _ = _ := by
      simp only [smulCommutator_add, smulCommutator_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smulCommutator_ofReal_complexifyLinearMap]

/-- The inclusion `s ↦ 1 ⊗ s` of the sections of a real bundle in those of its complexification has
order zero. -/
theorem oneTmulLinearMap_mem_differentialOperators_zero :
    oneTmulLinearMap I F r V ∈ differentialOperators ℝ C^r⟮I, M; ℝ⟯ _ _ 0 :=
  mem_differentialOperators_zero_iff.2 oneTmulLinearMap_smul_function

/-- The real part of the sections of a complexified bundle has order zero. -/
theorem realPartLinearMap_mem_differentialOperators_zero :
    realPartLinearMap I F r V ∈ differentialOperators ℝ C^r⟮I, M; ℝ⟯ _ _ 0 :=
  mem_differentialOperators_zero_iff.2 realPartLinearMap_smul_function

/-- Complexification preserves differential-operator order for section operators. -/
theorem complexifyLinearMap_mem_differentialOperators {m : ℕ}
    {D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r⟮I; G, W⟯}
    (hD : D ∈ differentialOperators ℝ C^r⟮I, M; ℝ⟯ Cₛ^r⟮I; F, V⟯ Cₛ^r⟮I; G, W⟯ m) :
    complexifyLinearMap D ∈
      differentialOperators ℂ C^r⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ (Γℂ⟮F, V; r⟯) (Γℂ⟮G, W; r⟯) m := by
  induction m generalizing D with
  | zero =>
    refine mem_differentialOperators_zero_iff_smulCommutator.2 fun f ↦ ?_
    rw [smulCommutator_complexifyLinearMap,
      smulCommutator_eq_zero_of_mem_differentialOperators_zero hD f.re,
      smulCommutator_eq_zero_of_mem_differentialOperators_zero hD f.im]
    simp only [map_zero, smul_zero, add_zero]
  | succ m ih =>
    refine mem_differentialOperators_succ_iff.2 fun f ↦ ?_
    rw [smulCommutator_complexifyLinearMap]
    exact add_mem (ih (smulCommutator_mem_differentialOperators hD f.re))
      (Submodule.smul_mem _ _ (ih (smulCommutator_mem_differentialOperators hD f.im)))

end ContMDiffSection

end Complexification
