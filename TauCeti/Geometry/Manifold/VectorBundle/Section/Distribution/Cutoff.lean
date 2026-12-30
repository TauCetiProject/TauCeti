/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution

/-!
# Bundle tests and smooth sections: forgetting the support and cutting off

Let `V → M` be a smooth vector bundle over a real manifold, linear over a normed field extension
`𝕜` of `ℝ`, for instance `𝕜 = ℂ`. Two `𝕜`-linear maps relate its bundle tests
`TauCeti.BundleTest I F V`, the compactly supported smooth sections, to all smooth sections:

* `TauCeti.BundleTest.toSection` regards a test as a smooth section;
* `TauCeti.BundleTest.cutoff` multiplies a smooth section by a compactly supported `𝕜`-valued
  smooth function `g`, which gives a test.

An operator `A` defined only on tests is studied through the operators `s ↦ f A (g s)`, which are
defined on all smooth sections. Composing with `TauCeti.BundleTest.cutoff` produces them, and
composing with `TauCeti.BundleTest.toSection` restricts an operator on sections to tests. Either
composite of the two maps is multiplication by `g` (`TauCeti.BundleTest.toSection_comp_cutoff` on
sections), so cutting off by a function equal to `1` on the support of a test does not change it
(`TauCeti.BundleTest.cutoff_toSection_eq_self`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §2.1 and §6.3.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti.BundleTest

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle 𝕜 F V]

variable (𝕜 I F V) in
/-- The smooth section underlying a bundle test, as a `𝕜`-linear map. -/
def toSection : BundleTest I F V →ₗ[𝕜] Cₛ^∞⟮I; F, V⟯ where
  toFun s := ((ofCompactlySupported I F V).symm s).val
  map_add' _ _ := rfl
  map_smul' c s := ContMDiffSection.ext fun x ↦ smul_apply_of_normedAlgebra c s x

@[simp]
theorem toSection_apply (s : BundleTest I F V) (x : M) : toSection 𝕜 I F V s x = s x :=
  (rfl)

theorem toSection_eq_val (s : BundleTest I F V) :
    toSection 𝕜 I F V s = ((ofCompactlySupported I F V).symm s).val :=
  (rfl)

theorem toSection_injective : Function.Injective (toSection 𝕜 I F V) := fun s t h ↦
  ext fun x ↦ by simpa using congrArg (fun u : Cₛ^∞⟮I; F, V⟯ ↦ u x) h

/-- The sections underlying bundle tests are the sections with compact support. -/
theorem mem_range_toSection {s : Cₛ^∞⟮I; F, V⟯} :
    s ∈ LinearMap.range (toSection 𝕜 I F V) ↔ IsCompact s.tsupport :=
  ⟨fun ⟨t, ht⟩ ↦ by
    simpa only [← ht, ContMDiffSection.tsupport_def, toSection_apply] using t.isCompact_tsupport,
    fun hs ↦ ⟨ofCompactlySupported I F V ⟨s, ContMDiffSection.mem_compactlySupported.2 hs⟩,
      ContMDiffSection.ext fun x ↦ by simp⟩⟩

variable (F V) in
/-- Multiplication of smooth sections by a compactly supported `𝕜`-valued smooth function `g`, as a
`𝕜`-linear map into the bundle tests. -/
def cutoff (g : C^∞⟮I, M; 𝓘(ℝ, 𝕜), 𝕜⟯) (hg : HasCompactSupport g) :
    Cₛ^∞⟮I; F, V⟯ →ₗ[𝕜] BundleTest I F V :=
  LinearMap.codRestrictOfInjective (g • (LinearMap.id : Cₛ^∞⟮I; F, V⟯ →ₗ[𝕜] Cₛ^∞⟮I; F, V⟯))
    (toSection 𝕜 I F V) toSection_injective fun s ↦ mem_range_toSection.2 <|
      ContMDiffSection.isCompact_tsupport_smul_function_of_hasCompactSupport_of_normedAlgebra hg s

variable {g : C^∞⟮I, M; 𝓘(ℝ, 𝕜), 𝕜⟯} (hg : HasCompactSupport g)

@[simp]
theorem toSection_cutoff (s : Cₛ^∞⟮I; F, V⟯) :
    toSection 𝕜 I F V (cutoff F V g hg s) = g • s :=
  LinearMap.codRestrictOfInjective_comp_apply ..

/-- Cutting off by `g` and forgetting the support is multiplication by `g`. -/
theorem toSection_comp_cutoff :
    toSection 𝕜 I F V ∘ₗ cutoff F V g hg = g • LinearMap.id :=
  LinearMap.ext (toSection_cutoff hg)

@[simp]
theorem cutoff_apply (s : Cₛ^∞⟮I; F, V⟯) (x : M) : cutoff F V g hg s x = g x • s x := by
  rw [← toSection_apply (𝕜 := 𝕜), toSection_cutoff,
    ContMDiffSection.smul_apply_of_normedAlgebra]

/-- Cutting off a bundle test by a function equal to `1` wherever the test does not vanish does
nothing. -/
theorem cutoff_toSection_eq_self {s : BundleTest I F V} (hs : ∀ x, s x ≠ 0 → g x = 1) :
    cutoff F V g hg (toSection 𝕜 I F V s) = s :=
  ext fun x ↦ by
    by_cases hx : s x = 0
    · simp [hx]
    · simp [hs x hx]

end TauCeti.BundleTest
