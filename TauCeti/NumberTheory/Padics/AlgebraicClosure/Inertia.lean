/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois
import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity

/-!
# Inertia on the roots of a uniformizer and on roots of unity

Let `K` be a finite extension of `ℚ_[p]` inside `PadicAlgCl p`, with uniformizer `π`, and let
`E = K^{ur}` be its maximal unramified extension inside `PadicAlgCl p`. The automorphisms of
`PadicAlgCl p` over `E` lie in the inertia group of `K`, and they act transitively on the `m`-th
roots of `π` for every `m`, since `X ^ m - π` is irreducible over `E`. So inertia acts
transitively on the roots of `X ^ m - π`, also when `p` divides `m`. Inertia fixes every root of
unity of order prime to `p`.

## Main results

* `TauCeti.PadicAlgCl.exists_algEquiv_maximalUnramifiedExtension_apply_eq`: two `m`-th roots of
  a uniformizer `π` of `K` are conjugate over `K^{ur}`.
* `TauCeti.PadicAlgCl.restrictScalars_mem_inertiaGroup`: an automorphism over `K^{ur}` lies in
  inertia.
* `TauCeti.PadicAlgCl.exists_mem_inertiaGroup_apply_eq`: inertia is transitive on the `m`-th roots
  of `π`.
* `TauCeti.PadicAlgCl.apply_eq_self_of_mem_inertiaGroup`: inertia fixes the roots of unity of
  order prime to `p`.

## Provenance

The transitivity on the roots of `p` replaces `New.IsLocalGalois.exists_inertia_smul_eq_of_pow_eq`
(`src/Lib/ClassField/Places/TameInertia.lean`) of leanprover-community/riemann-hypothesis at commit
`bc0e48a9c6`, which descends from grh-lean (https://github.com/lsernau/grh-lean), Apache 2.0,
Copyright 2026 Anthropic, PBC. There it is proved by counting the orbit of a root under inertia;
here it follows from the irreducibility of `X ^ m - π` over `K^{ur}`.
-/

public section

open Polynomial

namespace TauCeti.PadicAlgCl

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

omit [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsScalarTower ℚ_[p] K (PadicAlgCl p)] in
/-- If `x ^ m` is a uniformizer `π` of `K`, then `m ≠ 0`. -/
theorem ne_zero_of_pow_eq_uniformizer {π : Kˣ} (hπ : IsUniformizer K π) {m : ℕ}
    {x : PadicAlgCl p} (hx : x ^ m = algebraMap K (PadicAlgCl p) π) : m ≠ 0 := by
  rintro rfl
  obtain ⟨ϖ, hϖ, hϖπ⟩ := (isUniformizer_iff_exists_irreducible K π).1 hπ
  have h1 : (π : K) = 1 :=
    (algebraMap K (PadicAlgCl p)).injective (by rw [← hx, pow_zero, map_one])
  have hϖ1 : ϖ = 1 := by
    ext
    simp [hϖπ, h1]
  rw [hϖ1] at hϖ
  exact not_irreducible_one hϖ

omit [ValuativeExtension ℚ_[p] K] in
/-- Let `π` be a uniformizer of `K`. Over the maximal unramified extension `E` of `K`, two `m`-th
roots of `π` are conjugate under `Gal(PadicAlgCl p / E)`. -/
theorem exists_algEquiv_maximalUnramifiedExtension_apply_eq {π : Kˣ} (hπ : IsUniformizer K π)
    {m : ℕ} {x y : PadicAlgCl p} (hx : x ^ m = algebraMap K (PadicAlgCl p) π)
    (hy : y ^ m = algebraMap K (PadicAlgCl p) π) :
    ∃ g : PadicAlgCl p ≃ₐ[maximalUnramifiedExtension K (PadicAlgCl p)] PadicAlgCl p,
      g x = y := by
  have hm := ne_zero_of_pow_eq_uniformizer hπ hx
  set E := maximalUnramifiedExtension K (PadicAlgCl p)
  have hirr := X_pow_sub_C_irreducible_maximalUnramifiedExtension (Ω := PadicAlgCl p) hπ hm
  have hmin (z : PadicAlgCl p) (hz : z ^ m = algebraMap K (PadicAlgCl p) π) :
      minpoly E z = X ^ m - C (algebraMap K E π) := by
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ (monic_X_pow_sub_C _ hm)).symm
    rw [map_sub, map_pow, aeval_X, aeval_C, ← IsScalarTower.algebraMap_apply, hz, sub_self]
  exact (Normal.minpoly_eq_iff_mem_orbit (F := E) (E := PadicAlgCl p)).mp
    ((hmin y hy).trans (hmin x hx).symm)

/-- An automorphism of `PadicAlgCl p` over the maximal unramified extension of `K` lies in the
inertia group of `K`. -/
theorem restrictScalars_mem_inertiaGroup
    (g : PadicAlgCl p ≃ₐ[maximalUnramifiedExtension K (PadicAlgCl p)] PadicAlgCl p) :
    g.restrictScalars K ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) := by
  refine mem_inertiaGroup_of_restrictNormalHom_maximalUnramifiedExtension_eq_one ?_
  ext x
  rw [AlgEquiv.restrictNormalHom_apply]
  simpa using g.commutes x

/-- **Inertia is transitive on the roots of a uniformizer.** For a uniformizer `π` of `K`, two
`m`-th roots of `π` in `PadicAlgCl p` are conjugate under the inertia group of `K`. -/
theorem exists_mem_inertiaGroup_apply_eq {π : Kˣ} (hπ : IsUniformizer K π) {m : ℕ}
    {x y : PadicAlgCl p} (hx : x ^ m = algebraMap K (PadicAlgCl p) π)
    (hy : y ^ m = algebraMap K (PadicAlgCl p) π) :
    ∃ σ ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p), σ x = y := by
  obtain ⟨g, hg⟩ := exists_algEquiv_maximalUnramifiedExtension_apply_eq hπ hx hy
  exact ⟨g.restrictScalars K, restrictScalars_mem_inertiaGroup g, hg⟩

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeExtension ℚ_[p] K] in
/-- An element of the inertia group of `K` fixes every root of unity in `PadicAlgCl p` of order
prime to `p`. -/
theorem apply_eq_self_of_mem_inertiaGroup {σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p}
    (hσ : σ ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p))
    {n : ℕ} (hn : ¬p ∣ n) {ζ : PadicAlgCl p} (hζ : ζ ^ n = 1) : σ ζ = ζ := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (dvd_zero p)
  have hnorm : ‖ζ‖ ≤ 1 :=
    ((pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hn0).mp (by rw [← norm_pow, hζ, norm_one])).le
  rw [ValuationSubring.mem_inertiaGroup_iff, isFrob_iff] at hσ
  refine eq_of_pow_eq_one_of_norm_sub_lt_one hn (by rw [← map_pow, hζ, map_one]) hζ ?_
  simpa [AlgEquiv.smul_def] using hσ ζ hnorm

end TauCeti.PadicAlgCl
