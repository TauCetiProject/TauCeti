/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.RingTheory.Localization.Defs
public import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule
import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-!
# Duals of lattices commute with localization

Let `R` be a commutative ring, `S ⊆ R` a submonoid and `Rₛ` the localization of `R` at `S`, both
mapping compatibly to a field `K`, and let `B` be a form on a `K`-space `V`, `σ`-semilinear in its
first variable and `K`-linear in its second, with `σ` mapping the images of `R` and `Rₛ` into
themselves. For an `R`-submodule `N` of `V` write `N^∨ = {x | B x N ⊆ R}` and `Rₛ N` for the
`Rₛ`-span of `N` (`LinearMap.dualSubmodule`). This file proves

`(Rₛ N)^∨ = Rₛ (N^∨)`

for every finitely generated `N`, provided every `s ∈ S` is `σ(s')` for some `s' ∈ S`
(`LinearMap.dualSubmodule_span_of_isLocalization`); this holds for `σ = id`, and for an involution
of `R` stabilizing `S`, such as the conjugation of a quadratic extension and the complement of a
prime ideal stable under it. With localization at a prime `𝔭` this is how statements about lattices
over a Dedekind domain `R` pass to the discrete valuation ring `R_𝔭`, as in
HermitianFormsAndLattices 4.0a(c): taking `Rₛ`-spans also commutes with intersecting with a
`K`-subspace (`Submodule.span_inf_restrictScalars_of_isLocalization`) and with `K`-linear images
(Mathlib's `Submodule.map_span`), and the `Rₛ`-span of a full lattice is a full lattice
(`Submodule.isFullLattice_span_of_isFractionRing`). Consequently a hypothesis `a (M ∩ Z) ⊆ M^∨`
on an `R`-lattice `M` passes to its localization
(`LinearMap.smul_mem_dualSubmodule_span_of_isLocalization`), which is the form in which
`LinearMap.length_quotient_dualSubmodule_map_projectionOnto_le` uses it over `R_𝔭`.

The inclusion `Rₛ (N^∨) ⊆ (Rₛ N)^∨` holds for every `N`. For the converse, a vector `x` of
`(Rₛ N)^∨` has `B x yᵢ = rᵢ / sᵢ` on generators `yᵢ` of `N`; with `s = ∏ sᵢ = σ(s')` the vector
`s' x` lies in `N^∨`, so `x = s'⁻¹ (s' x)` lies in `Rₛ (N^∨)`.

## Main statements

* `LinearMap.span_dualSubmodule_le_dualSubmodule_span`: `Rₛ (N^∨) ⊆ (Rₛ N)^∨`.
* `LinearMap.dualSubmodule_span_of_isLocalization`: `(Rₛ N)^∨ = Rₛ (N^∨)` for finitely generated
  `N`.
* `Submodule.span_inf_restrictScalars_of_isLocalization`: `Rₛ (N ∩ Z) = Rₛ N ∩ Z` for a
  `K`-subspace `Z`.
* `Submodule.isFullLattice_span_of_isFractionRing`: `Rₛ M` is a full lattice if `M` is.
* `LinearMap.smul_mem_dualSubmodule_span_of_isLocalization`: `a (M ∩ Z) ⊆ M^∨` implies
  `a (Rₛ M ∩ Z) ⊆ (Rₛ M)^∨`.
-/

public section

section Localization

variable {R Rₛ K V : Type*} [CommRing R] [CommRing Rₛ] [Field K] [Algebra R Rₛ] [Algebra R K]
  [Algebra Rₛ K] [IsScalarTower R Rₛ K] [AddCommGroup V] [Module K V] [Module R V] [Module Rₛ V]
  [IsScalarTower R K V] [IsScalarTower Rₛ K V] [IsScalarTower R Rₛ V]

/-- If `s • x ∈ N` for a unit `s` of `Rₛ` coming from `R`, then `x` lies in the `Rₛ`-span of
`N`. -/
private theorem mem_span_of_smul_mem {N : Submodule R V} {s : R}
    (hs : IsUnit (algebraMap R Rₛ s)) {x : V} (hx : s • x ∈ N) :
    x ∈ Submodule.span Rₛ (N : Set V) := by
  have h := Submodule.smul_mem (Submodule.span Rₛ (N : Set V)) ((hs.unit⁻¹ : Rₛˣ) : Rₛ)
    (Submodule.subset_span hx)
  rwa [← algebraMap_smul Rₛ s x, smul_smul, IsUnit.val_inv_mul, one_smul] at h

omit [IsScalarTower R Rₛ K] in
/-- **Spans and intersections with a subspace.** For an `R`-submodule `N` of a `K`-space `V` and a
`K`-subspace `Z`, the `Rₛ`-span of `N ∩ Z` is the intersection of the `Rₛ`-span of `N` with `Z`. -/
theorem Submodule.span_inf_restrictScalars_of_isLocalization (S : Submonoid R)
    [IsLocalization S Rₛ] (N : Submodule R V) (Z : Submodule K V) :
    Submodule.span Rₛ ((N ⊓ Z.restrictScalars R : Submodule R V) : Set V) =
      Submodule.span Rₛ (N : Set V) ⊓ Z.restrictScalars Rₛ := by
  refine le_antisymm (le_inf (Submodule.span_mono inf_le_left) ?_) fun x ⟨hxN, hxZ⟩ ↦ ?_
  · rw [Submodule.span_le]
    exact fun y hy ↦ hy.2
  obtain ⟨⟨r, hr⟩, hrx⟩ := multiple_mem_span_of_mem_localization_span S Rₛ (N : Set V) x hxN
  rw [Submonoid.mk_smul, Submodule.span_eq] at hrx
  refine mem_span_of_smul_mem (IsLocalization.map_units Rₛ ⟨r, hr⟩) ⟨hrx, ?_⟩
  change r • x ∈ Z.restrictScalars R
  rw [Submodule.restrictScalars_mem, ← algebraMap_smul K r x]
  exact Z.smul_mem _ ((Submodule.restrictScalars_mem Rₛ Z x).1 hxZ)

omit [IsScalarTower R Rₛ K] in
/-- The `Rₛ`-span of a full `R`-lattice is a full `Rₛ`-lattice, when `K` is also the fraction
field of `Rₛ`. -/
instance Submodule.isFullLattice_span_of_isFractionRing [IsFractionRing Rₛ K] (M : Submodule R V)
    [M.IsFullLattice K] : (Submodule.span Rₛ (M : Set V)).IsFullLattice K := by
  obtain ⟨s, hs⟩ := Submodule.IsLattice.fg (A := K) (M := M)
  rw [← hs, Submodule.span_span_of_tower]
  refine Submodule.isFullLattice_span s.finite_toSet ?_
  rw [← Submodule.span_span_of_tower R, hs, Submodule.IsFullLattice.span_eq_top]

namespace LinearMap

variable {σ : K →+* K} (B : V →ₛₗ[σ] V →ₗ[K] K)
  (hσ : ∀ r : R, σ (algebraMap R K r) ∈ (1 : Submodule R K))
  (hσₛ : ∀ r : Rₛ, σ (algebraMap Rₛ K r) ∈ (1 : Submodule Rₛ K))

omit [IsScalarTower R Rₛ V] in
/-- The `Rₛ`-span of the dual of an `R`-submodule `N` lies in the dual of the `Rₛ`-span of `N`. -/
theorem span_dualSubmodule_le_dualSubmodule_span (N : Submodule R V) :
    Submodule.span Rₛ (B.dualSubmodule hσ N : Set V) ≤
      B.dualSubmodule hσₛ (Submodule.span Rₛ (N : Set V)) := by
  rw [Submodule.span_le]
  intro x hx
  rw [SetLike.mem_coe, mem_dualSubmodule] at hx ⊢
  intro y hy
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp) (fun y z _ _ hy hz ↦ ?_)
    (fun a y _ hy ↦ ?_) hy
  · obtain ⟨r, hr⟩ := Submodule.mem_one.1 (hx y hy)
    exact Submodule.mem_one.2 ⟨algebraMap R Rₛ r, by rw [← IsScalarTower.algebraMap_apply, hr]⟩
  · rw [map_add]
    exact add_mem hy hz
  · rw [← algebraMap_smul K a y, map_smul, smul_eq_mul]
    obtain ⟨b, hb⟩ := Submodule.mem_one.1 hy
    exact Submodule.mem_one.2 ⟨a * b, by rw [map_mul, hb]⟩

/-- **Duals commute with localization.** For a finitely generated `R`-submodule `N`, the dual of
the `Rₛ`-span of `N` is the `Rₛ`-span of the dual of `N`, provided every `s ∈ S` is `σ(s')` for some
`s' ∈ S` (automatic for `σ = id`, and for an involution stabilizing `S`). -/
theorem dualSubmodule_span_of_isLocalization (S : Submonoid R) [IsLocalization S Rₛ]
    (hS : ∀ s ∈ S, ∃ s' ∈ S, σ (algebraMap R K s') = algebraMap R K s) {N : Submodule R V}
    (hN : N.FG) :
    B.dualSubmodule hσₛ (Submodule.span Rₛ (N : Set V)) =
      Submodule.span Rₛ (B.dualSubmodule hσ N : Set V) := by
  refine le_antisymm (fun x hx ↦ ?_) (span_dualSubmodule_le_dualSubmodule_span B hσ hσₛ N)
  rw [mem_dualSubmodule] at hx
  -- The values `B x y`, `y ∈ N`, form a finitely generated `R`-submodule of `K` inside `Rₛ`.
  have hle : ((N.map ((B x).restrictScalars R) : Submodule R K) : Set K) ⊆
      Submodule.span Rₛ ((1 : Submodule R K) : Set K) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_one.1 (hx y (Submodule.subset_span hy))
    rw [restrictScalars_apply, ← ha, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ a (Submodule.subset_span (Submodule.mem_one.2 ⟨1, map_one _⟩))
  obtain ⟨r, hr, hrN⟩ := Submodule.FG.exists_smul_mem_of_le_span S (hN.map _) hle
  obtain ⟨r', hr', hσr'⟩ := hS r hr
  refine mem_span_of_smul_mem (IsLocalization.map_units Rₛ ⟨r', hr'⟩)
    (mem_dualSubmodule.2 fun y hy ↦ ?_)
  rw [← algebraMap_smul K r' x, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, hσr',
    ← Algebra.smul_def]
  exact hrN _ ⟨y, hy, rfl⟩

/-- **Passing an integrality hypothesis to the localization.** If `a (M ∩ Z) ⊆ M^∨` for a
finitely generated `R`-submodule `M`, a `K`-subspace `Z` and `a ∈ R`, then the same holds for the
`Rₛ`-span of `M`: `a (Rₛ M ∩ Z) ⊆ (Rₛ M)^∨`. This is the hypothesis of
`LinearMap.length_quotient_dualSubmodule_map_projectionOnto_le` for the localized lattice. -/
theorem smul_mem_dualSubmodule_span_of_isLocalization (S : Submonoid R) [IsLocalization S Rₛ]
    (hS : ∀ s ∈ S, ∃ s' ∈ S, σ (algebraMap R K s') = algebraMap R K s) {M : Submodule R V}
    (hM : M.FG) {Z : Submodule K V} {a : R}
    (haM : ∀ z ∈ Z, z ∈ M → a • z ∈ B.dualSubmodule hσ M) {z : V} (hzZ : z ∈ Z)
    (hz : z ∈ Submodule.span Rₛ (M : Set V)) :
    algebraMap R Rₛ a • z ∈ B.dualSubmodule hσₛ (Submodule.span Rₛ (M : Set V)) := by
  rw [dualSubmodule_span_of_isLocalization B hσ hσₛ S hS hM]
  have hz' : z ∈ Submodule.span Rₛ ((M ⊓ Z.restrictScalars R : Submodule R V) : Set V) := by
    rw [Submodule.span_inf_restrictScalars_of_isLocalization S]
    exact ⟨hz, hzZ⟩
  have key : Submodule.span Rₛ ((M ⊓ Z.restrictScalars R : Submodule R V) : Set V) ≤
      (Submodule.span Rₛ (B.dualSubmodule hσ M : Set V)).comap
        (algebraMap R Rₛ a • LinearMap.id) := by
    rw [Submodule.span_le]
    rintro y ⟨hyM, hyZ⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply,
      algebraMap_smul]
    exact Submodule.subset_span (haM y hyZ hyM)
  exact key hz'

end LinearMap

end Localization
