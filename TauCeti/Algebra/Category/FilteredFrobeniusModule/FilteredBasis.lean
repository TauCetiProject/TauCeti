/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Algebra.Category.FilteredFrobeniusModule.Basic
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.RingTheory.WittVector.Module
import TauCeti.LinearAlgebra.Basis.Filtration

/-!
# Filtered bases and Frobenius matrices for `p`-torsion modules over `W(k)`

For a filtered Frobenius module `M` over `W(k)` (with `k` perfect of characteristic `p`) that is
killed by `p`, of finite length (`Module.Finite`), and supported in `[0, r]`, the quotient action
`TauCeti.WittVector.residueModule` turns `M` into a finite-dimensional `k`-vector space with a
filtration `M = Fil^0 M ⊇ … ⊇ Fil^(r+1) M = 0`. Such a module admits a filtered `k`-basis `(e_t)`
with weights `i_t ∈ [0, r]` (`TauCeti.FilteredFrobeniusModule.FilteredBasis`), and when `M` is
generating (`M.IsGenerating`), the associated Frobenius matrix `(λ_{st})` with
`φ^{i_t}(e_t) = ∑_s λ_{st} e_s` is invertible (`FilteredBasis.isUnit_det_frobMatrix`).

## Main definitions

* `TauCeti.FilteredFrobeniusModule.FilteredBasis`: a `k`-basis adapted to the filtration of a
  `p`-torsion object supported in `[0, r]`.
* `TauCeti.FilteredFrobeniusModule.FilteredBasis.frobMatrix`: the Frobenius matrix `(λ_{st})` with
  `φ^{weight t}(basis t) = ∑ s, λ s t • basis s`.

## Main results

* `TauCeti.FilteredFrobeniusModule.FilteredBasis.isSupportedIn`: a module admitting a filtered
  basis in `[0, r]` is supported in `[0, r]`.
* `TauCeti.FilteredFrobeniusModule.FilteredBasis.map_phi_nat_eq_sum` and
  `FilteredBasis.phi_nat_eq_sum`: basis expansion of `N.phi n ⟨g x, _⟩` and `M.phi n ⟨x, hx⟩`
  in terms of `b.basis.repr x t ^ p` and `φ^(b.weight t)`.
* `TauCeti.FilteredFrobeniusModule.FilteredBasis.hom_ext`: morphisms out of `M` into a `p`-torsion
  module are determined on `b.basis t`.
* `TauCeti.FilteredFrobeniusModule.FilteredBasis.isUnit_det_frobMatrix`: invertibility of the
  Frobenius matrix when `M` is generating.
* `TauCeti.FilteredFrobeniusModule.exists_filteredBasis`: existence of a filtered basis for any
  `p`-torsion finite `W(k)`-module supported in `[0, r]`.

## References

* J.-M. Fontaine, *Schémas propres et lisses sur Z*, Proceedings of the Indo-French Conference on
  Geometry (Bombay, 1989), Hindustan Book Agency (1993), §3.4, pp. 8–9.
-/

public section

open CategoryTheory

namespace TauCeti.FilteredFrobeniusModule

/-- A filtered `k`-basis of a `p`-torsion filtered Frobenius module `M` over `W(k)` supported in
`[0, r]`: a `k`-basis `(basis t)` of `M` equipped with weights `weight t ≤ r` such that
`x ∈ M.fil i` iff every nonzero coordinate of `x` has weight at least `i`. -/
structure FilteredBasis {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (M : FilteredFrobeniusModule (WittVector.frobenius : WittVector p k →+* WittVector p k)
      (p : WittVector p k))
    (hpM : ∀ x : M, p • x = 0) (r : ℕ) where
  /-- The dimension `dim_k M`. -/
  dim : ℕ
  /-- The underlying `k`-basis of `M` (for the residue `k`-vector space structure). -/
  basis : @Module.Basis (Fin dim) k M _ _ (TauCeti.WittVector.residueModule k hpM)
  /-- The filtration jump weight `i_t` of each basis vector `e_t`. -/
  weight : Fin dim → ℕ
  /-- All weights lie in `[0, r]`. -/
  weight_le : ∀ t, weight t ≤ r
  /-- An element lies in `Fil^i M` iff all of its nonzero basis coordinates have weight `≥ i`. -/
  mem_fil_iff : ∀ (i : ℕ) (x : M), x ∈ M.fil i ↔
    ∀ t, (@Module.Basis.repr (Fin dim) k M _ _ (TauCeti.WittVector.residueModule k hpM) basis x)
      t ≠ 0 → i ≤ weight t

namespace FilteredBasis

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  {M : FilteredFrobeniusModule (WittVector.frobenius : WittVector p k →+* WittVector p k)
    (p : WittVector p k)}
  {hpM : ∀ x : M, p • x = 0} {r : ℕ} (b : FilteredBasis M hpM r)

/-- Any filtered Frobenius module admitting a `FilteredBasis M hpM r` is supported in `[0, r]`. -/
theorem isSupportedIn (b : FilteredBasis M hpM r) : M.IsSupportedIn 0 r := by
  let _ := TauCeti.WittVector.residueModule k hpM
  rw [FilteredFrobeniusModule.isSupportedIn_iff]
  refine ⟨top_le_iff.1 fun x _ => (b.mem_fil_iff 0 x).2 fun _ _ => Nat.zero_le _, ?_⟩
  refine le_bot_iff.1 fun x hx => ?_
  have hx' : x ∈ M.fil (r + 1 : ℕ) := by simpa using hx
  refine b.basis.repr.injective (Finsupp.ext fun t => ?_)
  rw [map_zero, Finsupp.zero_apply]
  by_contra hne
  exact absurd ((b.mem_fil_iff (r + 1) x).1 hx' t hne)
    (Nat.not_le_of_lt (Nat.lt_succ_of_le (b.weight_le t)))

/-- Each basis vector `e_t` lies in `Fil^(weight t) M`. -/
theorem basis_mem_fil (t : Fin b.dim) : b.basis t ∈ M.fil (b.weight t) := by
  let _ := TauCeti.WittVector.residueModule k hpM
  exact (b.mem_fil_iff (b.weight t) (b.basis t)).2 fun s hs => by
    have : s = t := by
      by_contra hne
      simp [b.basis.repr_self, hne] at hs
    subst this
    exact le_rfl

/-- `e_t ∈ Fil^i M` whenever `i ≤ weight t`. -/
theorem basis_mem_fil_of_le {i : ℕ} {t : Fin b.dim} (hi : i ≤ b.weight t) :
    b.basis t ∈ M.fil i :=
  M.fil_antitone (Int.ofNat_le.2 hi) (b.basis_mem_fil t)

/-- The `k`-Frobenius matrix `(λ_{st})` attached to a filtered basis: its `t`-th column records
`φ^(weight t)(e_t) = ∑_s λ_{st} • e_s`. -/
noncomputable def frobMatrix : Matrix (Fin b.dim) (Fin b.dim) k :=
  letI := TauCeti.WittVector.residueModule k hpM
  fun s t => b.basis.repr (M.phi (b.weight t) ⟨b.basis t, b.basis_mem_fil t⟩) s

@[simp]
theorem frobMatrix_apply (s t : Fin b.dim) :
    let _ := TauCeti.WittVector.residueModule k hpM
    b.frobMatrix s t = b.basis.repr (M.phi (b.weight t) ⟨b.basis t, b.basis_mem_fil t⟩) s :=
  (rfl)

/-- Column expansion: `φ^(weight t)(e_t) = ∑_s λ_{st} • e_s`. -/
theorem phi_basis_eq (t : Fin b.dim) :
    let _ := TauCeti.WittVector.residueModule k hpM
    M.phi (b.weight t) ⟨b.basis t, b.basis_mem_fil t⟩ =
      ∑ s, b.frobMatrix s t • b.basis s := by
  let _ := TauCeti.WittVector.residueModule k hpM
  exact (b.basis.sum_repr _).symm

/-- A `W(k)`-linear map from `M` into a `p`-torsion module `N` is determined by its values on
`b.basis t`. -/
theorem linearMap_ext_basis {N : Type*} [AddCommGroup N] [Module (WittVector p k) N]
    (hpN : ∀ y : N, p • y = 0) {g₁ g₂ : M →ₗ[WittVector p k] N}
    (h : ∀ t, g₁ (b.basis t) = g₂ (b.basis t)) : g₁ = g₂ := by
  let _ := TauCeti.WittVector.residueModule k hpM
  let _ := TauCeti.WittVector.residueModule k hpN
  let _ : Algebra (WittVector p k) k :=
    (_root_.WittVector.constantCoeff (p := p) (R := k)).toAlgebra
  let _ : IsScalarTower (WittVector p k) k M :=
    IsScalarTower.of_algebraMap_smul (TauCeti.WittVector.smul_residueModule k hpM)
  let _ : IsScalarTower (WittVector p k) k N :=
    IsScalarTower.of_algebraMap_smul (TauCeti.WittVector.smul_residueModule k hpN)
  have hext := b.basis.ext
    (f₁ := g₁.extendScalarsOfSurjective (_root_.WittVector.constantCoeff_surjective p))
    (f₂ := g₂.extendScalarsOfSurjective (_root_.WittVector.constantCoeff_surjective p)) h
  exact LinearMap.ext fun x => LinearMap.congr_fun hext x

/-- Morphisms out of `M` into a `p`-torsion filtered Frobenius module `N` are determined by their
values on `b.basis t`. -/
theorem hom_ext {N : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
    (hpN : ∀ y : N, p • y = 0) {g₁ g₂ : M ⟶ N}
    (h : ∀ t, g₁ (b.basis t) = g₂ (b.basis t)) : g₁ = g₂ :=
  FilteredFrobeniusModule.hom_ext (b.linearMap_ext_basis hpN h)

/-- Basis expansion of `N.phi n ⟨g x, _⟩` for a filtration-preserving `W(k)`-linear map
`g : M →ₗ[W(k)] N` into a `p`-torsion target `N`: only coordinates of weight `n` contribute, with
coefficients raised to the `p`-th power. -/
theorem map_phi_nat_eq_sum
    {N : FilteredFrobeniusModule (WittVector.frobenius : WittVector p k →+* WittVector p k)
      (p : WittVector p k)}
    (hpN : ∀ y : N, p • y = 0) (g : M →ₗ[WittVector p k] N)
    (hg : ∀ (i : ℕ) {y : M}, y ∈ M.fil (i : ℤ) → g y ∈ N.fil (i : ℤ))
    (n : ℕ) {x : M} (hx : x ∈ M.fil (n : ℤ)) :
    let _ := TauCeti.WittVector.residueModule k hpM
    let _ := TauCeti.WittVector.residueModule k hpN
    N.phi n ⟨g x, hg n hx⟩ =
      ∑ t, if n = b.weight t then
        (b.basis.repr x t ^ p) •
          N.phi (b.weight t) ⟨g (b.basis t), hg (b.weight t) (b.basis_mem_fil t)⟩
      else 0 := by
  let _ := TauCeti.WittVector.residueModule k hpM
  let _ := TauCeti.WittVector.residueModule k hpN
  let v : Fin b.dim → N.fil n := fun t =>
    if h : n ≤ b.weight t then
      ⟨b.basis.repr x t • g (b.basis t), by
        rw [TauCeti.WittVector.residueModule_smul]
        exact Submodule.smul_mem _ _ (hg n (b.basis_mem_fil_of_le h))⟩
    else 0
  have hgxsum : (⟨g x, hg n hx⟩ : N.fil n) = ∑ t, v t := by
    ext1
    rw [Submodule.coe_sum, Submodule.coe_mk]
    conv_lhs => rw [← b.basis.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [TauCeti.WittVector.linearMap_residue_smul k hpM hpN g]
    by_cases h : n ≤ b.weight t
    · simp [v, h]
    · have ht0 : b.basis.repr x t = 0 := by
        by_contra hne
        exact h ((b.mem_fil_iff n x).1 hx t hne)
      simp [v, h, ht0]
  rw [hgxsum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hle : n ≤ b.weight t
  · have hv : v t = _root_.WittVector.teichmuller p (b.basis.repr x t) •
        ⟨g (b.basis t), hg n (b.basis_mem_fil_of_le hle)⟩ := by
      ext1
      have hv_coe : (v t : N) = b.basis.repr x t • g (b.basis t) := by simp [v, hle]
      rw [hv_coe, TauCeti.WittVector.residueModule_smul]
      rfl
    rw [hv, (N.phi n).map_smulₛₗ, _root_.WittVector.frobenius_teichmuller, ← map_pow,
      ← TauCeti.WittVector.residueModule_smul k hpN]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · have hne : n ≠ b.weight t := hlt.ne
      have hi0 : N.phi n ⟨g (b.basis t), hg n (b.basis_mem_fil_of_le hle)⟩ = 0 :=
        N.phi_eq_zero_of_mem_succ (fun y => by simpa [Nat.cast_smul_eq_nsmul] using hpN y) _
          (by simpa [Int.natCast_add] using hg (n + 1) (b.basis_mem_fil_of_le hlt))
      simp [hne, hi0]
  · have hv0 : v t = 0 := by simp [v, hle]
    have hne : n ≠ b.weight t := fun heq => hle heq.le
    simp [hv0, hne]

/-- Basis expansion of `M.phi n ⟨x, hx⟩` for `n : ℕ` and `x ∈ Fil^n M`: only coordinates of weight
`n` contribute, with coefficients raised to the `p`-th power. -/
theorem phi_nat_eq_sum (n : ℕ) {x : M} (hx : x ∈ M.fil (n : ℤ)) :
    let _ := TauCeti.WittVector.residueModule k hpM
    M.phi n ⟨x, hx⟩ =
      ∑ t, if n = b.weight t then
        (b.basis.repr x t ^ p) • M.phi (b.weight t) ⟨b.basis t, b.basis_mem_fil t⟩
      else 0 :=
  b.map_phi_nat_eq_sum hpM LinearMap.id (fun _ _ h => h) n hx

/-- When `M` is generating, the family `(φ^(weight t)(e_t))_{t}` spans `M` over `k`. -/
theorem span_phi_basis_eq_top (hgen : M.IsGenerating) :
    let _ := TauCeti.WittVector.residueModule k hpM
    Submodule.span k
      (Set.range fun t => M.phi (b.weight t) ⟨b.basis t, b.basis_mem_fil t⟩) = ⊤ := by
  let _ := TauCeti.WittVector.residueModule k hpM
  let _ : Algebra (WittVector p k) k :=
    (_root_.WittVector.constantCoeff (p := p) (R := k)).toAlgebra
  let _ : IsScalarTower (WittVector p k) k M :=
    IsScalarTower.of_algebraMap_smul (TauCeti.WittVector.smul_residueModule k hpM)
  set S : Submodule k M :=
    Submodule.span k (Set.range fun t => M.phi (b.weight t) ⟨b.basis t, b.basis_mem_fil t⟩)
  have him : ∀ (i : ℕ) (x : M) (hx : x ∈ M.fil i), M.phi i ⟨x, hx⟩ ∈ S := by
    intro i x hx
    rw [b.phi_nat_eq_sum i hx]
    refine Submodule.sum_mem _ fun t _ => ?_
    split_ifs with h
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    · exact zero_mem _
  refine top_le_iff.1 fun z _ => ?_
  have hz : z ∈ (⊤ : Submodule (WittVector p k) M) := Submodule.mem_top
  rw [← (isGenerating_iff_of_isSupportedIn b.isSupportedIn).1 hgen] at hz
  have hle : (⨆ i ∈ Set.Icc (0 : ℤ) r,
      Submodule.span (WittVector p k) (Set.range (M.phi i))) ≤
      S.restrictScalars (WittVector p k) := by
    refine iSup₂_le fun i hi => Submodule.span_le.2 ?_
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) :=
      ⟨i.toNat, (Int.toNat_of_nonneg (Set.mem_Icc.1 hi).1).symm⟩
    exact him n x hx
  exact hle hz

/-- When `M` is generating, the Frobenius matrix `b.frobMatrix` has unit determinant over `k`. -/
theorem isUnit_det_frobMatrix (hgen : M.IsGenerating) : IsUnit b.frobMatrix.det := by
  let _ := TauCeti.WittVector.residueModule k hpM
  let _ : FiniteDimensional k M := Module.Finite.of_basis b.basis
  let b' : Module.Basis (Fin b.dim) k M :=
    basisOfTopLeSpanOfCardEqFinrank
      (fun t => M.phi (b.weight t) ⟨b.basis t, b.basis_mem_fil t⟩)
      (b.span_phi_basis_eq_top hgen).ge
      (by simp [Module.finrank_eq_card_basis b.basis])
  have hmat : b.basis.toMatrix b' = b.frobMatrix := by
    ext s t
    rw [Module.Basis.toMatrix_apply, b.frobMatrix_apply]
    simp [b']
  have hmul : b.frobMatrix * b'.toMatrix b.basis = 1 := by
    rw [← hmat]
    exact Module.Basis.toMatrix_mul_toMatrix_flip b.basis b'
  exact isUnit_iff_exists_inv.2 ⟨(b'.toMatrix b.basis).det, by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩

end FilteredBasis

/-- Every `p`-torsion finite `W(k)`-module `M` in `FilteredFrobeniusModule` supported in `[0, r]`
admits a filtered `k`-basis. -/
theorem exists_filteredBasis {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    [PerfectRing k p]
    (M : FilteredFrobeniusModule (WittVector.frobenius : WittVector p k →+* WittVector p k)
      (p : WittVector p k))
    (hpM : ∀ x : M, p • x = 0) (r : ℕ) (hsupp : M.IsSupportedIn 0 r)
    [Module.Finite (WittVector p k) M] : Nonempty (FilteredBasis M hpM r) := by
  let _ := TauCeti.WittVector.residueModule k hpM
  let _ : FiniteDimensional k M := TauCeti.WittVector.finite_residueModule k hpM
  let _ : Algebra (WittVector p k) k :=
    (_root_.WittVector.constantCoeff (p := p) (R := k)).toAlgebra
  let _ : IsScalarTower (WittVector p k) k M :=
    IsScalarTower.of_algebraMap_smul (TauCeti.WittVector.smul_residueModule k hpM)
  let iso := Submodule.orderIsoOfAlgebraMapSurjective (M := M)
    (_root_.WittVector.constantCoeff_surjective (p := p) (R := k))
  let F : ℕ → Submodule k M := fun i => iso.symm (M.fil i)
  have hF0 : F 0 = ⊤ := by ext x; simp [F, hsupp.fil_eq_top le_rfl]
  have hFr : F (r + 1) = ⊥ := by ext x; simp [F, hsupp.fil_eq_bot (lt_add_one _)]
  have hFant : Antitone F := fun _ _ hab =>
    iso.symm.le_iff_le.2 (M.fil_antitone (Int.ofNat_le.2 hab))
  obtain ⟨b, w, hw, hmem⟩ := TauCeti.exists_basis_weight_of_antitone F hFant hF0 (r + 1) hFr
  refine ⟨⟨Module.finrank k M, b, fun t => w t - 1, fun t => by have := (hw t).2; omega,
    fun i x => (hmem i x).trans (forall_congr' fun t => ?_)⟩⟩
  have hwt := (hw t).1
  constructor
  · intro h hne
    by_contra! hlt
    exact hne (h (by omega))
  · intro h hwle
    by_contra hne
    have := h hne
    omega

end TauCeti.FilteredFrobeniusModule
