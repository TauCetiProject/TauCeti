/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.ComplexModule

/-!
# Complexification of differential operators between vector bundles

Base change of an operator on real sections acts on the real and imaginary parts of sections
of the complexified bundles. The identification of complexified real sections with sections of
the complexified bundle is the native `ContMDiffSection.complexificationEquiv`.

At every regularity level, complexification preserves the order filtration of differential
operators. The key identity is that commutators with real functions commute with
complexification. For a complex multiplier, decompose it into its real part plus `i` times its
imaginary part and use complex linearity of the commutator in the multiplier.

If the complexified operator has a finite-dimensional kernel, so does the original one
(`ContMDiffSection.finiteDimensional_ker_of_complexifyLinearMap`). More precisely, a section lies
in the kernel of the complexified operator exactly when its real and imaginary parts lie in the
kernel of the original one (`ContMDiffSection.mem_ker_complexifyLinearMap_iff`), and a complex
space of sections cut out by its real and imaginary parts in this way is the complexification of
the real space, of complex dimension its real dimension
(`ContMDiffSection.finrank_eq_finrank_of_forall_mem_iff`).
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

/-- A section of the complexified bundle is killed by the complexification of `D` exactly when
its real and imaginary parts are killed by `D`. -/
theorem mem_ker_complexifyLinearMap_iff {D : Cₛ^r⟮I; F, V⟯ →ₗ[ℝ] Cₛ^r'⟮I; G, W⟯}
    {s : Γℂ⟮F, V; r⟯} :
    s ∈ LinearMap.ker (complexifyLinearMap D) ↔
      realPartLinearMap I F r V s ∈ LinearMap.ker D ∧
        imaginaryPartLinearMap I F r V s ∈ LinearMap.ker D := by
  simp only [LinearMap.mem_ker, ← realPartLinearMap_complexifyLinearMap,
    ← imaginaryPartLinearMap_complexifyLinearMap]
  refine ⟨fun h ↦ by simp [h], fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [← oneTmulLinearMap_realPartLinearMap_add_ITmulLinearMap_imaginaryPartLinearMap
    (complexifyLinearMap D s), h₁, h₂, map_zero, map_zero, add_zero]

/-- **Dimension of a complexified space of sections.** If a complex subspace `P` of the sections
of the complexified bundle `ℂ ⊗ V` consists of the sections whose real and imaginary parts lie in
a real subspace `p` of the sections of `V`, then `P` is the complexification `ℂ ⊗ p` of `p`, so its
complex dimension is the real dimension of `p`. -/
theorem finrank_eq_finrank_of_forall_mem_iff {P : Submodule ℂ Γℂ⟮F, V; r⟯}
    {p : Submodule ℝ Cₛ^r⟮I; F, V⟯}
    (h : ∀ s, s ∈ P ↔ realPartLinearMap I F r V s ∈ p ∧ imaginaryPartLinearMap I F r V s ∈ p) :
    Module.finrank ℂ P = Module.finrank ℝ p := by
  -- `z ⊗ a ↦ z • (1 ⊗ a)` is an isomorphism from `ℂ ⊗ p` onto `P`.
  let f : ℂ ⊗[ℝ] p →ₗ[ℂ] Γℂ⟮F, V; r⟯ :=
    ((oneTmulLinearMap I F r V).restrictScalars ℝ ∘ₗ p.subtype).liftBaseChange ℂ
  have hf (a b : p) : f (1 ⊗ₜ a + Complex.I ⊗ₜ b) =
      oneTmulLinearMap I F r V a + ITmulLinearMap I F r V b := by
    simp [f, I_smul_oneTmulLinearMap]
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun u hu ↦ ?_
    obtain ⟨a, b, rfl⟩ := exists_one_tmul_add_I_tmul u
    rw [hf] at hu
    have ha := congrArg (realPartLinearMap I F r V) hu
    have hb := congrArg (imaginaryPartLinearMap I F r V) hu
    simp only [map_add, realPartLinearMap_oneTmulLinearMap, realPartLinearMap_ITmulLinearMap,
      imaginaryPartLinearMap_oneTmulLinearMap, imaginaryPartLinearMap_ITmulLinearMap, map_zero,
      add_zero, zero_add, ZeroMemClass.coe_eq_zero] at ha hb
    simp [ha, hb]
  have hrange : LinearMap.range f = P := by
    ext s
    refine ⟨?_, fun hs ↦ ?_⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨a, b, rfl⟩ := exists_one_tmul_add_I_tmul u
      simp [h, hf]
    · obtain ⟨ha, hb⟩ := (h s).1 hs
      exact ⟨1 ⊗ₜ ⟨_, ha⟩ + Complex.I ⊗ₜ ⟨_, hb⟩, by simp [hf]⟩
  rw [← hrange, ← (LinearEquiv.ofInjective f hinj).finrank_eq, Module.finrank_baseChange]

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
