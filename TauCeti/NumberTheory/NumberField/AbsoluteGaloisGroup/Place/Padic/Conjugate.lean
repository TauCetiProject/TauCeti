/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Decomposition
public import TauCeti.RingTheory.Valuation.Ramification.Comap

import Mathlib.Topology.Algebra.Group.Basic
import TauCeti.LinearAlgebra.Matrix.Polynomial
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Topology

/-!
# Conjugation of places and retract transfer for Galois representations

Let `c : Ω ≃+* Ω` be an automorphism of an algebraically closed normal extension `Ω` of two fields
`E` and `E'`, and let `φ : (Ω ≃ₐ[E'] Ω) →* (Ω ≃ₐ[E] Ω)` be intertwined with `c` in the sense that
`φ g (c x) = c (g x)` for all `g` and `x`. When `A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` is induced by an embedding
`e : Ω →+* PadicAlgCl p`, precomposing `e` with `c` intertwines
`TauCeti.PadicAlgCl.decompositionSubgroupEquiv` with
`ValuationSubring.decompositionSubgroupComap`
(`TauCeti.PadicAlgCl.decompositionSubgroupEquiv_comp_ringEquiv`).

We also record the matrix retract transfer lemmas: if `P' * P = 1` and `B * P = P * A`, then every
polynomial annihilating `B` annihilates `A` (`TauCeti.PadicAlgCl.aeval_eq_zero_of_retract`), and
eventual triviality on an inertia subgroup near `1` passes along an open map `φ` and a matrix
retract (`TauCeti.PadicAlgCl.eventually_eq_one_on_inertiaSubgroup_of_retract`).

## Main results

* `TauCeti.PadicAlgCl.decompositionSubgroupEquiv_comp_ringEquiv`: compatibility of
  `decompositionSubgroupEquiv` with precomposition by `c : Ω ≃+* Ω`.
* `TauCeti.PadicAlgCl.aeval_eq_zero_of_retract`: annihilating polynomials pass to matrix retracts.
* `TauCeti.PadicAlgCl.eventually_eq_one_on_inertiaSubgroup_of_retract`: eventual triviality on
  inertia near `1` passes along an open map `φ` and a matrix retract.

## Provenance

Adapted and generalized from `New.GaloisRep.PadicPlaceEmbedding.inducesPlace_comp` and the
away-from-`ℓ` retract clauses of `New.GaloisRep.isFiniteTypeAt_of_retract` and
`New.GaloisRep.polyKillsAt_of_retract` in `src/Lib/GaloisRep/Main/LocalConditions.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), stated for
arbitrary fields `E`, `E'` and `RingEquiv` automorphisms `c : Ω ≃+* Ω`.
-/

public section

open Filter Topology ValuationSubring

namespace TauCeti.PadicAlgCl

section PadicComap

variable {p : ℕ} [Fact p.Prime] (E E' : Type*) {Ω : Type*} [Field E] [Field E'] [Field Ω]
  [Algebra E Ω] [Algebra E' Ω] [Normal E Ω] [Normal E' Ω] [IsAlgClosed Ω]

/-- Precomposing an embedding `e : Ω →+* PadicAlgCl p` with `c : Ω ≃+* Ω` intertwines
`decompositionSubgroupEquiv` with `ValuationSubring.decompositionSubgroupComap`: both maps from
`((integerValuationSubring p).comap (e.comp c)).decompositionSubgroup E'` to
`PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p` agree on the dense image of `e ∘ c`. -/
theorem decompositionSubgroupEquiv_comp_ringEquiv (e : Ω →+* PadicAlgCl p) (c : Ω ≃+* Ω)
    {φ : (Ω ≃ₐ[E'] Ω) →* (Ω ≃ₐ[E] Ω)} (hφ : ∀ g x, φ g (c x) = c (g x))
    (g : ((PadicAlgCl.integerValuationSubring p).comap (e.comp c.toRingHom)).decompositionSubgroup
      E') :
    (decompositionSubgroupEquiv E' (e.comp c.toRingHom) g :
        PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) =
      (decompositionSubgroupEquiv E e
        (((PadicAlgCl.integerValuationSubring p).comap e).decompositionSubgroupComap c φ hφ
          (MulEquiv.subgroupCongr (by rw [ValuationSubring.comap_comap]; rfl) g)) :
        PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) := by
  let lhs : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p :=
    decompositionSubgroupEquiv E' (e.comp c.toRingHom) g
  let rhs : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p :=
    decompositionSubgroupEquiv E e
      (((PadicAlgCl.integerValuationSubring p).comap e).decompositionSubgroupComap c φ hφ
        (MulEquiv.subgroupCongr (by rw [ValuationSubring.comap_comap]; rfl) g))
  have hcl : IsClosed {y : PadicAlgCl p | lhs y = rhs y} :=
    isClosed_eq (AlgEquiv.continuous_padicAlgCl lhs) (AlgEquiv.continuous_padicAlgCl rhs)
  refine AlgEquiv.ext fun y ↦
    isClosed_property (RingHom.denseRange_padicAlgCl (e.comp c.toRingHom)) hcl (fun x ↦ ?_) y
  have h1 := decompositionSubgroupEquiv_apply_apply E' (e.comp c.toRingHom) g x
  have h2 := decompositionSubgroupEquiv_apply_apply E e
    (((PadicAlgCl.integerValuationSubring p).comap e).decompositionSubgroupComap c φ hφ
      (MulEquiv.subgroupCongr (by rw [ValuationSubring.comap_comap]; rfl) g)) (c x)
  rw [ValuationSubring.coe_decompositionSubgroupComap] at h2
  have h3 : (e.comp c.toRingHom) (g.val x) = e (φ g.val (c x)) := by
    simp [RingHom.comp_apply, hφ]
  exact h1.trans (h3.trans h2.symm)

end PadicComap

section Retract

variable {R G G' m m' : Type*} [CommRing R] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m']

/-- If `P' * P = 1` and `B * P = P * A`, then every polynomial annihilating `B` also annihilates
`A`. -/
theorem aeval_eq_zero_of_retract {A : Matrix m m R} {B : Matrix m' m' R}
    {P : Matrix m' m R} {P' : Matrix m m' R} (hP : P' * P = 1) (hcomm : B * P = P * A)
    {Q : Polynomial R} (hQ : Polynomial.aeval B Q = 0) : Polynomial.aeval A Q = 0 := by
  have haeval := Matrix.aeval_mul_eq_mul_aeval hcomm Q
  calc
    Polynomial.aeval A Q = (P' * P) * Polynomial.aeval A Q := by rw [hP, Matrix.one_mul]
    _ = P' * (Polynomial.aeval B Q * P) := by rw [Matrix.mul_assoc, ← haeval]
    _ = 0 := by rw [hQ, Matrix.zero_mul, Matrix.mul_zero]

/-- If `φ : G' →* G` is an open map, `S ∈ 𝓝 1`, `P' * P = 1`, `r' g * P = P * r (φ g)` on `S`,
and `r'` is eventually `1` on `H'` near `1` where `φ g ∈ H → g ∈ H'`, then `r` is eventually `1`
on `H` near `1`. -/
theorem eventually_eq_one_on_inertiaSubgroup_of_retract [Group G] [Group G']
    [TopologicalSpace G] [TopologicalSpace G'] {φ : G' →* G} (hφ_open : IsOpenMap φ)
    {r : G →* GL m R} {r' : G' →* GL m' R} {P : Matrix m' m R} {P' : Matrix m m' R}
    (hP : P' * P = 1) {S : Set G'} (hS : S ∈ 𝓝 (1 : G'))
    (hcomm : ∀ g ∈ S, (r' g).val * P = P * (r (φ g)).val)
    {H : Set G} {H' : Set G'} (hH : ∀ g : G', φ g ∈ H → g ∈ H')
    (hr' : ∀ᶠ g in 𝓝 (1 : G'), g ∈ H' → r' g = 1) :
    ∀ᶠ s in 𝓝 (1 : G), s ∈ H → r s = 1 := by
  obtain ⟨U, hU_sub, hU_open, hU1⟩ := mem_nhds_iff.mp (Filter.inter_mem hS hr')
  refine Filter.mem_of_superset ((hφ_open U hU_open).mem_nhds ⟨1, hU1, map_one φ⟩) ?_
  rintro s ⟨g, hgU, rfl⟩ hsH
  obtain ⟨hgS, hrg⟩ := hU_sub hgU
  have h1 : (r' g).val = 1 := congrArg Units.val (hrg (hH g hsH))
  refine Units.ext ?_
  calc
    (r (φ g)).val = (P' * P) * (r (φ g)).val := by rw [hP, Matrix.one_mul]
    _ = P' * ((r' g).val * P) := by rw [Matrix.mul_assoc, ← hcomm g hgS]
    _ = 1 := by rw [h1, Matrix.one_mul, hP]

end Retract

end TauCeti.PadicAlgCl
