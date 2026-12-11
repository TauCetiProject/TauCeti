/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Decomposition

import Mathlib.Topology.Algebra.Group.Basic
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Topology

/-!
# Conjugation of places and retract transfer for Galois representations

Let `c : Ω ≃+* Ω` be an automorphism of an algebraically closed normal extension `Ω` of two fields
`E` and `E'`, and let `φ : (Ω ≃ₐ[E'] Ω) →* (Ω ≃ₐ[E] Ω)` be intertwined with `c` in the sense that
`φ g (c x) = c (g x)` for all `g` and `x`. For any valuation subring `A` of `Ω`, conjugation
transports decomposition and inertia groups between `A` and `A.comap c.toRingHom`
(`ValuationSubring.apply_mem_decompositionSubgroup_iff_of_ringEquiv`,
`ValuationSubring.decompositionSubgroupComap`,
`ValuationSubring.decompositionSubgroupComap_mem_inertiaSubgroup_iff`).

When `A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` is induced by an embedding `e : Ω →+* PadicAlgCl p`, the local
decomposition-group isomorphism `TauCeti.PadicAlgCl.decompositionSubgroupEquiv` for `e ∘ c`
coincides with the composition of that for `e` with `decompositionSubgroupComap`
(`TauCeti.PadicAlgCl.decompositionSubgroupEquiv_comp_ringEquiv`). Finally, for matrix
representations `r` of `Gal(Ω/E)` and `r'` of `Gal(Ω/E')` intertwined near `1` by matrices
`P' * P = 1`, polynomial annihilation and eventual triviality on inertia pass from `r'` at
`A.comap c` to `r` at `A` (`TauCeti.PadicAlgCl.aeval_eq_zero_of_retract`,
`TauCeti.PadicAlgCl.eventually_eq_one_on_inertiaSubgroup_of_retract`).

## Main definitions

* `ValuationSubring.decompositionSubgroupComap`: the monoid homomorphism
  `(A.comap c.toRingHom).decompositionSubgroup E' →* A.decompositionSubgroup E` induced by `φ`.

## Main results

* `ValuationSubring.apply_mem_decompositionSubgroup_iff_of_ringEquiv`: `φ g` lies in the
  decomposition group of `A` if and only if `g` lies in that of `A.comap c`.
* `ValuationSubring.decompositionSubgroupComap_mem_inertiaSubgroup_iff`: preserves and reflects
  inertia-group membership.
* `TauCeti.PadicAlgCl.decompositionSubgroupEquiv_comp_ringEquiv`: compatibility of
  `decompositionSubgroupEquiv` with precomposition by `c : Ω ≃+* Ω`.
* `TauCeti.PadicAlgCl.aeval_eq_zero_of_retract`: annihilating polynomials pass to matrix retracts.
* `TauCeti.PadicAlgCl.eventually_eq_one_on_inertiaSubgroup_of_retract`: eventual triviality on
  inertia near `1` passes along an open map `φ` and a matrix retract.

## Provenance

Adapted and generalized from `New.GaloisRep.apply_mem_decompGroup_iff`,
`New.GaloisRep.mem_inertiaGroup_comap_of_apply_mem_inertiaGroup`,
`New.GaloisRep.PadicPlaceEmbedding.inducesPlace_comp`, and the away-from-`ℓ` retract clauses of
`New.GaloisRep.isFiniteTypeAt_of_retract` and `New.GaloisRep.polyKillsAt_of_retract` in
`src/Lib/GaloisRep/Main/LocalConditions.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), stated for arbitrary fields `E`, `E'` and `RingEquiv`
automorphisms `c : Ω ≃+* Ω`.
-/

public section

open Filter Topology ValuationSubring

namespace ValuationSubring

variable {E E' Ω : Type*} [Field E] [Field E'] [Field Ω] [Algebra E Ω] [Algebra E' Ω]

/-- If `φ : (Ω ≃ₐ[E'] Ω) →* (Ω ≃ₐ[E] Ω)` is intertwined with `c : Ω ≃+* Ω` via
`φ g (c x) = c (g x)`, then `φ g` stabilizes `A` if and only if `g` stabilizes `A.comap c`. -/
theorem apply_mem_decompositionSubgroup_iff_of_ringEquiv (A : ValuationSubring Ω) (c : Ω ≃+* Ω)
    {φ : (Ω ≃ₐ[E'] Ω) →* (Ω ≃ₐ[E] Ω)} (hφ : ∀ g x, φ g (c x) = c (g x)) (g : Ω ≃ₐ[E'] Ω) :
    φ g ∈ A.decompositionSubgroup E ↔ g ∈ (A.comap c.toRingHom).decompositionSubgroup E' := by
  rw [mem_decompositionSubgroup_iff, mem_decompositionSubgroup_iff, c.surjective.forall]
  simp [hφ, ValuationSubring.mem_comap]

/-- The homomorphism `(A.comap c).decompositionSubgroup E' →* A.decompositionSubgroup E` induced by
`φ` when `φ g (c x) = c (g x)`. -/
def decompositionSubgroupComap (A : ValuationSubring Ω) (c : Ω ≃+* Ω)
    {φ : (Ω ≃ₐ[E'] Ω) →* (Ω ≃ₐ[E] Ω)} (hφ : ∀ g x, φ g (c x) = c (g x)) :
    (A.comap c.toRingHom).decompositionSubgroup E' →* A.decompositionSubgroup E where
  toFun g := ⟨φ g.val, (apply_mem_decompositionSubgroup_iff_of_ringEquiv A c hφ g.val).mpr
    g.property⟩
  map_one' := Subtype.ext (map_one φ)
  map_mul' g h := Subtype.ext (map_mul φ g.val h.val)

/-- `decompositionSubgroupComap` preserves and reflects membership in the inertia group. -/
theorem decompositionSubgroupComap_mem_inertiaSubgroup_iff (A : ValuationSubring Ω) (c : Ω ≃+* Ω)
    {φ : (Ω ≃ₐ[E'] Ω) →* (Ω ≃ₐ[E] Ω)} (hφ : ∀ g x, φ g (c x) = c (g x))
    (g : (A.comap c.toRingHom).decompositionSubgroup E') :
    decompositionSubgroupComap A c hφ g ∈ A.inertiaSubgroup E ↔
      g ∈ (A.comap c.toRingHom).inertiaSubgroup E' := by
  have hnu (y : Ω) : y ∈ (A.comap c.toRingHom).nonunits ↔ c y ∈ A.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff]
    by_cases hy : y = 0
    · rw [hy, map_zero, map_zero, map_zero]
      exact ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one⟩
    · have hcy : c y ≠ 0 := (map_ne_zero c).mpr hy
      have hv1 : (A.comap c.toRingHom).valuation y ≠ 0 := by rwa [Valuation.ne_zero_iff]
      have hv2 : A.valuation (c y) ≠ 0 := by rwa [Valuation.ne_zero_iff]
      have h1 : 1 ≤ (A.comap c.toRingHom).valuation y ↔ y⁻¹ ∈ A.comap c.toRingHom := by
        rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, inv_le_one_iff₀]
        exact ⟨Or.inr, fun h ↦ h.elim (fun h0 ↦ (hv1 (le_antisymm h0 zero_le)).elim) id⟩
      have h2 : 1 ≤ A.valuation (c y) ↔ (c y)⁻¹ ∈ A := by
        rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, inv_le_one_iff₀]
        exact ⟨Or.inr, fun h ↦ h.elim (fun h0 ↦ (hv2 (le_antisymm h0 zero_le)).elim) id⟩
      rw [← not_le, ← not_le, h1, h2, ValuationSubring.mem_comap, map_inv₀]
      rfl
  rw [mem_inertiaSubgroup_iff_sub_mem_maximalIdeal, mem_inertiaSubgroup_iff_sub_mem_maximalIdeal]
  simp only [← ValuationSubring.coe_mem_nonunits_iff, AddSubgroupClass.coe_sub,
    coe_decompositionSubgroup_smul]
  constructor
  · intro h x
    have hstep := h ⟨c x.val, x.property⟩
    rw [hnu, map_sub, ← hφ]
    exact hstep
  · intro h y
    obtain ⟨x, hx_eq⟩ := c.surjective y.val
    have hx : x ∈ A.comap c.toRingHom := by simp [ValuationSubring.mem_comap, hx_eq]
    have hstep : c (g.val x) - c x ∈ A.nonunits := by
      simpa [map_sub] using (hnu _).mp (h ⟨x, hx⟩)
    have hact : ((decompositionSubgroupComap A c hφ g : Ω ≃ₐ[E] Ω) (c x)) = c (g.val x) :=
      hφ g.val x
    rwa [← hx_eq, hact]

end ValuationSubring

namespace TauCeti.PadicAlgCl

section PadicComap

variable {p : ℕ} [Fact p.Prime] (E E' : Type*) {Ω : Type*} [Field E] [Field E'] [Field Ω]
  [Algebra E Ω] [Algebra E' Ω] [Normal E Ω] [Normal E' Ω] [IsAlgClosed Ω]

/-- Precomposing an embedding `e : Ω →+* PadicAlgCl p` with `c : Ω ≃+* Ω` intertwines
`decompositionSubgroupEquiv` with `decompositionSubgroupComap`: both maps from
`((integerValuationSubring p).comap (e.comp c)).decompositionSubgroup E'` to
`PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p` agree on the dense image of `e ∘ c`. -/
theorem decompositionSubgroupEquiv_comp_ringEquiv (e : Ω →+* PadicAlgCl p) (c : Ω ≃+* Ω)
    {φ : (Ω ≃ₐ[E'] Ω) →* (Ω ≃ₐ[E] Ω)} (hφ : ∀ g x, φ g (c x) = c (g x))
    (g : ((PadicAlgCl.integerValuationSubring p).comap (e.comp c.toRingHom)).decompositionSubgroup
      E') :
    (decompositionSubgroupEquiv E' (e.comp c.toRingHom) g :
        PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) =
      (decompositionSubgroupEquiv E e
        (decompositionSubgroupComap ((PadicAlgCl.integerValuationSubring p).comap e) c hφ
          (MulEquiv.subgroupCongr (by rw [ValuationSubring.comap_comap]) g)) :
        PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) := by
  let lhs : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p :=
    decompositionSubgroupEquiv E' (e.comp c.toRingHom) g
  let rhs : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p :=
    decompositionSubgroupEquiv E e
      (decompositionSubgroupComap ((PadicAlgCl.integerValuationSubring p).comap e) c hφ
        (MulEquiv.subgroupCongr (by rw [ValuationSubring.comap_comap]) g))
  have hcl : IsClosed {y : PadicAlgCl p | lhs y = rhs y} :=
    isClosed_eq (AlgEquiv.continuous_padicAlgCl lhs) (AlgEquiv.continuous_padicAlgCl rhs)
  refine AlgEquiv.ext fun y ↦
    isClosed_property (RingHom.denseRange_padicAlgCl (e.comp c.toRingHom)) hcl (fun x ↦ ?_) y
  have h1 := decompositionSubgroupEquiv_apply_apply E' (e.comp c.toRingHom) g x
  have h2 := decompositionSubgroupEquiv_apply_apply E e
    (decompositionSubgroupComap ((PadicAlgCl.integerValuationSubring p).comap e) c hφ
      (MulEquiv.subgroupCongr (by rw [ValuationSubring.comap_comap]) g)) (c x)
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
  have hpow (k : ℕ) : B ^ k * P = P * A ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc, ← pow_succ]
  have haeval : Polynomial.aeval B Q * P = P * Polynomial.aeval A Q := by
    refine Polynomial.induction_on' Q (fun p q hp hq ↦ ?_) (fun k a ↦ ?_)
    · simp only [map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
    · simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, hpow]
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
