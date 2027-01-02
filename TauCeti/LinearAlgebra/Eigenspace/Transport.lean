/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.GroupWithZero.Action.Regular

/-!
# Transporting eigenspaces along intertwining maps

If an injective linear map `e : U →ₗ[R] W` intertwines endomorphisms `f` of `U` and `g` of `W`,
then every generalized eigenspace of `f` is the preimage under `e` of the corresponding generalized
eigenspace of `g`. Mathlib's `Module.End.map_genEigenspace_le` gives only the inclusion of the
image; this file records this preimage description, the resulting description of the image as the
generalized eigenvectors of `g` in the range of `e`, and the eigenspace form for an intertwining
linear equivalence, under which `f` and `g` have the same eigenvalues.

Over a domain, a surjective intertwining map into a torsion-free module carries each maximal
generalized eigenspace of `f` onto the corresponding one of `g`, provided `U` is the sum of the
maximal generalized eigenspaces of `f` (for instance, when `U` is finite-dimensional over an
algebraically closed field). In particular, taking maximal generalized eigenspaces commutes with
passing to quotients. The analogous result for eigenspaces holds for any injectively indexed
family of eigenvalues whose eigenspaces span the source.

## Main results

* `LinearMap.eigenspaceMapOfComp`: any linear intertwiner restricts to the corresponding
  eigenspaces.

* `TauCeti.hasEigenvalue_iff_of_ker_le_eigenspace`: a surjective intertwining map with kernel
  in the `a`-eigenspace preserves eigenvalues `μ` when `μ - a` acts injectively on both modules.
* `TauCeti.map_eigenspace_eq_of_intertwine`: a surjective intertwining map carries a spanning,
  injectively indexed family of eigenspaces onto the corresponding eigenspaces of the target.

* `TauCeti.genEigenspace_eq_comap_of_intertwine`: each generalized eigenspace of `f` is the
  preimage under an injective intertwining map of the corresponding one of `g`.
* `TauCeti.eigenspace_eq_comap_of_intertwine`: an intertwining linear equivalence identifies the
  eigenspaces of the two endomorphisms.
* `TauCeti.hasEigenvalue_iff_of_intertwine`: endomorphisms intertwined by a linear equivalence
  have the same eigenvalues.
* `Module.End.hasEigenvector_conjAlgEquiv_iff`, `Module.End.hasEigenvalue_conjAlgEquiv_iff`:
  conjugation by a linear equivalence transports eigenvectors and preserves eigenvalues.
* `TauCeti.map_genEigenspace_eq_of_intertwine`: an injective intertwining map carries the
  generalized eigenspaces of `f` onto the generalized eigenvectors of `g` in its range.
* `TauCeti.map_maxGenEigenspace_eq_of_intertwine`: a surjective intertwining map carries the
  maximal generalized eigenspaces of `f` onto those of `g`.
-/

public section

namespace LinearMap

open Module.End

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N]

/-- A linear intertwiner restricts to the corresponding eigenspaces. -/
def eigenspaceMapOfComp (g : M →ₗ[R] N) {f : Module.End R M} {k : Module.End R N}
    (h : k.comp g = g.comp f) (a : R) : eigenspace f a →ₗ[R] eigenspace k a :=
  g.restrict fun _ hx ↦ mapsTo_genEigenspace_of_comp g h a 1 hx

/-- The restricted map acts by the original intertwiner. -/
@[simp]
theorem coe_eigenspaceMapOfComp_apply (g : M →ₗ[R] N) {f : Module.End R M} {k : Module.End R N}
    (h : k.comp g = g.comp f) {a : R} (x : eigenspace f a) :
    (g.eigenspaceMapOfComp h a x : N) = g x := by
  rw [eigenspaceMapOfComp, LinearMap.restrict_apply, Subtype.coe_mk]

end LinearMap

namespace TauCeti

variable {R U W : Type*} [CommRing R] [AddCommGroup U] [Module R U] [AddCommGroup W]
  [Module R W]

/-- If an injective linear map `e` intertwines `f` and `g`, then each generalized eigenspace of
`f` is the preimage under `e` of the generalized eigenspace of `g` for the same eigenvalue and
exponent. -/
theorem genEigenspace_eq_comap_of_intertwine {e : U →ₗ[R] W} (he : Function.Injective e)
    {f : Module.End R U} {g : Module.End R W} (h : ∀ x, e (f x) = g (e x)) (μ : R) (k : ℕ∞) :
    f.genEigenspace μ k = (g.genEigenspace μ k).comap e := by
  -- `e` intertwines each power of `f - μ` with the same power of `g - μ`.
  have hμ (l : ℕ) (x : U) : e (((f - μ • 1) ^ l) x) = ((g - μ • 1) ^ l) (e x) := by
    simpa using congr($(Module.End.commute_pow_left_of_commute
      (f := e) (g := f - μ • 1) (g₂ := g - μ • 1) (by ext; simp [h]) l) x).symm
  ext x
  simp only [Module.End.mem_genEigenspace, Submodule.mem_comap, LinearMap.mem_ker, ← hμ,
    map_eq_zero_iff e he]

/-- An intertwining linear equivalence identifies the eigenspaces of the two endomorphisms. This
is the eigenspace form of `genEigenspace_eq_comap_of_intertwine` for an equivalence. -/
theorem eigenspace_eq_comap_of_intertwine {e : U ≃ₗ[R] W} {f : Module.End R U}
    {g : Module.End R W} (h : ∀ x, e (f x) = g (e x)) (μ : R) :
    f.eigenspace μ = (g.eigenspace μ).comap e.toLinearMap :=
  -- `Module.End.eigenspace f μ` is the reducible abbreviation of `f.genEigenspace μ 1`.
  genEigenspace_eq_comap_of_intertwine e.injective h μ 1

/-- Endomorphisms intertwined by a linear equivalence have the same eigenvalues. -/
theorem hasEigenvalue_iff_of_intertwine {e : U ≃ₗ[R] W} {f : Module.End R U}
    {g : Module.End R W} (h : ∀ x, e (f x) = g (e x)) (μ : R) :
    f.HasEigenvalue μ ↔ g.HasEigenvalue μ := by
  rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff,
    eigenspace_eq_comap_of_intertwine h μ, Submodule.comap_equiv_eq_map_symm, ne_eq, ne_eq,
    Submodule.map_eq_bot_iff]

/-- An injective linear map intertwining `f` and `g` carries each generalized eigenspace of `f`
onto the generalized eigenvectors of `g` for the same eigenvalue and exponent that lie in its
range. -/
theorem map_genEigenspace_eq_of_intertwine {e : U →ₗ[R] W} (he : Function.Injective e)
    {f : Module.End R U} {g : Module.End R W} (h : ∀ x, e (f x) = g (e x)) (μ : R) (k : ℕ∞) :
    (f.genEigenspace μ k).map e = LinearMap.range e ⊓ g.genEigenspace μ k := by
  rw [genEigenspace_eq_comap_of_intertwine he h, Submodule.map_comap_eq]

/-- A surjective intertwining map whose kernel lies in the `a`-eigenspace preserves and
reflects eigenvalues `μ` for which `μ - a` acts injectively on both modules. Over a field
it suffices that `μ ≠ a`. No finite-dimensionality or spanning hypothesis is needed. -/
theorem hasEigenvalue_iff_of_ker_le_eigenspace {e : U →ₗ[R] W} (he : Function.Surjective e)
    {f : Module.End R U} {g : Module.End R W} (h : ∀ x, e (f x) = g (e x))
    {a μ : R} (hk : LinearMap.ker e ≤ f.eigenspace a) (hU : IsSMulRegular U (μ - a))
    (hW : IsSMulRegular W (μ - a)) :
    f.HasEigenvalue μ ↔ g.HasEigenvalue μ := by
  constructor
  · intro hf
    obtain ⟨x, hx⟩ := hf.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := e x)
      ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h0 ↦ hx.2 (hU.right_eq_zero_of_smul ?_)⟩
    · rw [← h, hx.apply_eq_smul, map_smul]
    rw [sub_smul, ← hx.apply_eq_smul, Module.End.mem_eigenspace_iff.1 (hk h0), sub_self]
  · intro hg
    obtain ⟨y, hy⟩ := hg.exists_hasEigenvector
    obtain ⟨x, rfl⟩ := he y
    -- Applying `f - a` to a lift kills the error in the eigenvector equation.
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := f x - a • x)
      ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h0 ↦ hy.2 (hW.right_eq_zero_of_smul ?_)⟩
    · have hz : f x - μ • x ∈ LinearMap.ker e := by
        rw [LinearMap.sub_mem_ker_iff, h, hy.apply_eq_smul, map_smul]
      have heq := Module.End.mem_eigenspace_iff.1 (hk hz)
      rw [map_sub, map_smul, smul_sub] at heq
      rw [map_sub, map_smul, smul_sub, smul_comm μ a, sub_eq_sub_iff_sub_eq_sub]
      exact heq
    rw [sub_smul, ← hy.apply_eq_smul, ← h, ← map_smul, ← map_sub, h0, map_zero]

/-- A surjective intertwining map carries each eigenspace in an injectively indexed family
onto the corresponding eigenspace of the target, provided the family spans the source. -/
theorem map_eigenspace_eq_of_intertwine [IsDomain R] [Module.IsTorsionFree R W]
    {e : U →ₗ[R] W} (he : Function.Surjective e) {f : Module.End R U} {g : Module.End R W}
    (h : ∀ x, e (f x) = g (e x)) {ι : Type*} {c : ι → R} (hc : Function.Injective c)
    (hf : ⨆ j, f.eigenspace (c j) = ⊤) (j : ι) :
    (f.eigenspace (c j)).map e = g.eigenspace (c j) := by
  have hle : (fun k ↦ (f.eigenspace (c k)).map e) ≤ fun k ↦ g.eigenspace (c k) := fun k ↦
    Module.End.map_genEigenspace_le e (LinearMap.ext fun x ↦ (h x).symm) (c k) 1
  have htop : ⨆ k, (f.eigenspace (c k)).map e = ⊤ := by
    rw [← Submodule.map_iSup, hf, Submodule.map_top, LinearMap.range_eq_top.mpr he]
  exact congrFun (((g.eigenspaces_iSupIndep.comp hc).le_iff_eq_of_iSup_eq_top htop).mp hle) j

/-- A surjective linear map intertwining `f` and `g` carries each maximal generalized eigenspace
of `f` onto the maximal generalized eigenspace of `g` for the same eigenvalue, provided the
maximal generalized eigenspaces of `f` span the source. -/
theorem map_maxGenEigenspace_eq_of_intertwine [IsDomain R] [Module.IsTorsionFree R W]
    {e : U →ₗ[R] W} (he : Function.Surjective e) {f : Module.End R U} {g : Module.End R W}
    (h : ∀ x, e (f x) = g (e x)) (hf : ⨆ μ, f.maxGenEigenspace μ = ⊤) (μ : R) :
    (f.maxGenEigenspace μ).map e = g.maxGenEigenspace μ := by
  have hle : (fun ν => (f.maxGenEigenspace ν).map e) ≤ g.maxGenEigenspace := fun ν =>
    Module.End.map_genEigenspace_le e (LinearMap.ext fun x => (h x).symm) ν ⊤
  have htop : ⨆ ν, (f.maxGenEigenspace ν).map e = ⊤ := by
    rw [← Submodule.map_iSup, hf, Submodule.map_top, LinearMap.range_eq_top.mpr he]
  exact congrFun (((Module.End.independent_maxGenEigenspace g).le_iff_eq_of_iSup_eq_top
    htop).mp hle) μ

end TauCeti

namespace Module.End

variable {R U W : Type*} [CommRing R] [AddCommGroup U] [Module R U] [AddCommGroup W]
  [Module R W]

/-- **Conjugation preserves eigenvectors.** For a linear equivalence `e : U ≃ W`, a vector `x` of
`W` is an eigenvector of the conjugate `e ∘ f ∘ e⁻¹` of `f` exactly when `e⁻¹ x` is an eigenvector
of `f`, with the same eigenvalue. -/
@[simp]
theorem hasEigenvector_conjAlgEquiv_iff (e : U ≃ₗ[R] W) {f : Module.End R U} {μ : R} {x : W} :
    (e.conjAlgEquiv R f).HasEigenvector μ x ↔ f.HasEigenvector μ (e.symm x) := by
  simp only [hasEigenvector_iff, TauCeti.eigenspace_eq_comap_of_intertwine (e := e.symm)
    (f := e.conjAlgEquiv R f) (g := f) (fun x ↦ by simp) μ, Submodule.mem_comap,
    LinearEquiv.coe_toLinearMap, ne_eq, LinearEquiv.map_eq_zero_iff]

/-- **Conjugation preserves eigenvalues.** For a linear equivalence `e : U ≃ W`, the conjugate
`e ∘ f ∘ e⁻¹` of `f` has the same eigenvalues as `f`. -/
@[simp]
theorem hasEigenvalue_conjAlgEquiv_iff (e : U ≃ₗ[R] W) {f : Module.End R U} {μ : R} :
    (e.conjAlgEquiv R f).HasEigenvalue μ ↔ f.HasEigenvalue μ :=
  (TauCeti.hasEigenvalue_iff_of_intertwine (e := e) (fun x ↦ by simp) μ).symm

end Module.End
