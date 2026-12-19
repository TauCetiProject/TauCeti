/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Polynomial
public import TauCeti.LowDimTopology.Heegaard.Knot.Infinity
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# The minus, plus and hat subquotients of `CFK^∞`

Let `(Σ, α, β, w, z)` be a doubly pointed Heegaard diagram with an Alexander grading `A` of its
generators. The knot complex `CFK^∞` (`TauCeti.HeegaardRegionSystem.knotInfinityAlexanderSubmodule`)
has basis the cells `[x, i, j]` with `j - i = A(x)`, and its differential does not increase the
first index `i`, which drops by the multiplicity `n_w` at the basepoint `w` of each counted domain.
So the chains on the cells with `i ≤ 0` form a subcomplex `C{i ≤ 0}`
(`TauCeti.HeegaardRegionSystem.knotInfinityMinusSubmodule`), and the quotient by it is the
complex `C{i > 0}`. Forgetting the second index `j`
(`TauCeti.HeegaardRegionSystem.knotInfinityAlexanderEquiv`) identifies `CFK^∞` with `CF^∞` of the
diagram pointed at `w` alone, sending `[x, i, j]` to `U ^ (-i) x`. This file shows that it carries
the subquotients of `CFK^∞` cut out by `i` to the flavors of the Heegaard Floer complex of the
ambient manifold, as complexes:

* **`C{i ≤ 0}` is `CF⁻`.** A chain of `CFK^∞` lies in `C{i ≤ 0}` exactly when its image in `CF^∞`
  has polynomial coefficients (`knotInfinityForget_mem_minusLattice_iff`), so that `C{i ≤ 0}` is
  carried onto `CF⁻ = TauCeti.HeegaardRegionSystem.minusLattice`
  (`map_knotInfinityMinusSubmodule`). This gives a linear isomorphism
  `TauCeti.HeegaardRegionSystem.knotInfinityMinusEquiv` from `C{i ≤ 0}` onto the chains of `CF⁻`,
  the free `𝔽₂[U]`-module on the generators, intertwining the restricted differential with the
  minus differential of the diagram pointed at `w`
  (`knotInfinityMinusEquiv_restrict_knotInfinityDifferential`).
* **`C{i > 0}` is `CF⁺`.** Sending a chain to the class of its image defines a surjective map
  `TauCeti.HeegaardRegionSystem.knotInfinityPlusMap` from `CFK^∞` onto `CF⁺ = CF^∞ / CF⁻`
  (`knotInfinityPlusMap_surjective`) whose kernel is `C{i ≤ 0}` (`ker_knotInfinityPlusMap`), so
  that it identifies the quotient `C{i > 0} = CFK^∞ / C{i ≤ 0}` with `CF⁺`. It intertwines the
  differential of `CFK^∞` with the plus differential of the diagram pointed at `w`
  (`knotInfinityPlusMap_restrict_knotInfinityDifferential`).
* **`C{i = 0}` is `CF̂`.** Reading the cells `[x, 0, A(x)]` defines a surjective map
  `TauCeti.HeegaardRegionSystem.knotInfinityHatMap` from `C{i ≤ 0}` onto the chains of `CF̂`
  (`knotInfinityHatMap_surjective`), whose kernel is the subcomplex `C{i ≤ -1}`
  (`mem_ker_knotInfinityHatMap_iff`), so that it identifies the subquotient
  `C{i = 0} = C{i ≤ 0} / C{i ≤ -1}` with `CF̂`. It is the reduction modulo `U` of the isomorphism
  with `CF⁻`, and when the counts are finite it intertwines the differentials with the hat
  differential of the diagram pointed at `w`
  (`knotInfinityHatMap_restrict_knotInfinityDifferential`).

The identifications of `C{i > 0}` and `C{i = 0}` are stated as surjective chain maps with the
prescribed kernels rather than as isomorphisms out of quotient modules; the isomorphisms are then
`LinearMap.quotKerEquivOfSurjective`.

In each case the second index `j`, which equals `i + A(x)` on the cell `[x, i, j]`, records the
knot filtration of the subquotient; the identifications above are those obtained after forgetting
it.

Ozsváth and Szabó write `CFK⁻` for the subcomplex `C{i < 0}`, onto which the action of `U`, the
shift by `(1, 1)` (`TauCeti.HeegaardRegionSystem.knotInfinityAlexanderShift`) sending `[x, i, j]`
to `[x, i - 1, j - 1]`, carries `C{i ≤ 0}` isomorphically. The convention `i ≤ 0` used here
matches that of `TauCeti.HeegaardRegionSystem.minusLattice`, in which `CF⁻` is spanned by the
chains `U ^ k x` with `k ≥ 0`.

As for the other differentials of `TauCeti.HeegaardRegionSystem`, these are counts of domains rather
than of holomorphic disks, and `∂ ∘ ∂ = 0` is not proved here. The identifications hold for every
diagram whose Alexander grading satisfies `A(x) - A(y) = n_z(D) - n_w(D)` for the domains `D` from
`x` to `y`, the condition under which the differential preserves `CFK^∞`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.knotInfinityMinusSubmodule`: the subcomplex `C{i ≤ 0}` of `CFK^∞`.
* `TauCeti.HeegaardRegionSystem.knotInfinityMinusEquiv`: its isomorphism onto the chains of `CF⁻`.
* `TauCeti.HeegaardRegionSystem.knotInfinityPlusMap`: the map from `CFK^∞` onto `CF⁺`, with kernel
  `C{i ≤ 0}`.
* `TauCeti.HeegaardRegionSystem.knotInfinityHatMap`: the map from `C{i ≤ 0}` onto the chains of
  `CF̂` reading the cells with `i = 0`, with kernel `C{i ≤ -1}`.

## Main results

* `TauCeti.HeegaardRegionSystem.knotInfinityForget_mem_minusLattice_iff` and
  `TauCeti.HeegaardRegionSystem.map_knotInfinityMinusSubmodule`: forgetting `j` carries `C{i ≤ 0}`
  onto `CF⁻`.
* `TauCeti.HeegaardRegionSystem.knotInfinityMinusEquiv_restrict_knotInfinityDifferential`:
  `C{i ≤ 0}` and `CF⁻` are isomorphic complexes.
* `TauCeti.HeegaardRegionSystem.ker_knotInfinityPlusMap` and
  `TauCeti.HeegaardRegionSystem.knotInfinityPlusMap_restrict_knotInfinityDifferential`:
  `C{i > 0}` and `CF⁺` are isomorphic complexes.
* `TauCeti.HeegaardRegionSystem.mem_ker_knotInfinityHatMap_iff` and
  `TauCeti.HeegaardRegionSystem.knotInfinityHatMap_restrict_knotInfinityDifferential`: `C{i = 0}`
  and `CF̂` are isomorphic complexes.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and knot invariants*, Adv. Math. **186** (2004),
  [arXiv:math/0209056](https://arxiv.org/abs/math/0209056), §3 (the subcomplexes and quotients
  `C{i < 0}`, `C{i ≥ 0}` and `C{i = 0}` of `CFK^∞`, and their identification with `CF⁻`, `CF⁺` and
  `CF̂` after forgetting the filtration by `j`).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {A : H.Generator → ℤ}

section Coefficients

/-- The coefficient at the cell `[x, -k, A(x) - k]` of
`TauCeti.HeegaardRegionSystem.knotInfinityAlexanderLift` of a chain `d` of `CF^∞` is the coefficient
of `U ^ k` in the coefficient of `x` in `d`. -/
@[simp]
theorem knotInfinityAlexanderLift_apply (d : H.Generator →₀ (ZMod 2)[T;T⁻¹]) (x : H.Generator)
    (k : ℤ) : H.knotInfinityAlexanderLift A d (x, -k, A x - k) = (d x).coeff k := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp [hc, hd]
  | single y p =>
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp_all [Finsupp.single_add]
    | C_mul_T m a =>
      rw [knotInfinityAlexanderLift_single_C_mul_T]
      by_cases hy : y = x
      · subst hy
        by_cases hm : m = k
        · simp [hm]
        · rw [Finsupp.single_eq_of_ne (by simp; omega), Finsupp.single_eq_same]
          simp [Ne.symm hm]
      · simp [hy]

/-- **The coefficients of `CFK^∞` in `CF^∞`.** For a chain `c` of `CFK^∞`, the coefficient of
`U ^ k` in the coefficient of `x` of its image in `CF^∞` is the coefficient of `c` at the cell
`[x, -k, A(x) - k]`. -/
theorem coeff_knotInfinityForget_apply {c : H.Generator × ℤ × ℤ →₀ ZMod 2}
    (hc : c ∈ H.knotInfinityAlexanderSubmodule A) (x : H.Generator) (k : ℤ) :
    (H.knotInfinityForget c x).coeff k = c (x, -k, A x - k) := by
  conv_rhs => rw [← knotInfinityAlexanderLift_knotInfinityForget hc]
  rw [knotInfinityAlexanderLift_apply]

/-- **`C{i ≤ 0}` is `CF⁻`.** A chain of `CFK^∞` lies over the levels with `i ≤ 0` exactly when
its image in `CF^∞`, forgetting the second index, has polynomial coefficients, that is, lies in
`CF⁻`. -/
theorem knotInfinityForget_mem_minusLattice_iff {c : H.Generator × ℤ × ℤ →₀ ZMod 2}
    (hc : c ∈ H.knotInfinityAlexanderSubmodule A) :
    H.knotInfinityForget c ∈ H.minusLattice (ZMod 2) ↔
      c ∈ H.knotInfinityFiltration {p | p.1 ≤ 0} := by
  simp only [mem_minusLattice_iff, Set.mem_range, exists_toLaurent_eq_iff,
    coeff_knotInfinityForget_apply hc, mem_knotInfinityFiltration_iff, Set.mem_ofPred_eq]
  constructor
  · intro h g hg
    by_contra hpos
    have hc0 := h g.1 (-g.2.1) (by omega)
    rw [neg_neg, sub_neg_eq_add] at hc0
    rw [eq_of_mem_knotInfinityAlexanderSubmodule hc hg] at hg
    exact Finsupp.mem_support_iff.mp hg hc0
  · intro h x k hk
    by_contra hne
    have := h _ (Finsupp.mem_support_iff.mpr hne)
    simp only at this
    omega

end Coefficients

section Minus

variable (H) in
/-- The subcomplex `C{i ≤ 0}` of `CFK^∞` for an Alexander grading `A`: the chains of `CFK^∞`
supported on the cells `[x, i, j]` with `i ≤ 0`. Forgetting the second index identifies it with
`CF⁻` (`TauCeti.HeegaardRegionSystem.knotInfinityMinusEquiv`). -/
noncomputable def knotInfinityMinusSubmodule (A : H.Generator → ℤ) :
    Submodule (ZMod 2) (H.knotInfinityAlexanderSubmodule A) :=
  (H.knotInfinityFiltration {p | p.1 ≤ 0}).comap (H.knotInfinityAlexanderSubmodule A).subtype

/-- A chain of `CFK^∞` lies in the filtration level `C{S}` exactly when every cell `[x, i, j]` of
its support has `(i, j) ∈ S`. -/
theorem mem_comap_knotInfinityFiltration_iff {S : Set (ℤ × ℤ)}
    {c : H.knotInfinityAlexanderSubmodule A} :
    c ∈ (H.knotInfinityFiltration S).comap (H.knotInfinityAlexanderSubmodule A).subtype ↔
      ∀ g ∈ (c : H.Generator × ℤ × ℤ →₀ ZMod 2).support, g.2 ∈ S :=
  mem_knotInfinityFiltration_iff

/-- A chain of `CFK^∞` lies in `C{i ≤ 0}` exactly when it lies over the levels with `i ≤ 0`. -/
theorem mem_knotInfinityMinusSubmodule_iff {c : H.knotInfinityAlexanderSubmodule A} :
    c ∈ H.knotInfinityMinusSubmodule A ↔
      (c : H.Generator × ℤ × ℤ →₀ ZMod 2) ∈ H.knotInfinityFiltration {p | p.1 ≤ 0} :=
  Iff.rfl

/-- A chain of `CFK^∞` lies in `C{i ≤ 0}` exactly when its image in `CF^∞` lies in `CF⁻`. -/
theorem knotInfinityAlexanderEquiv_mem_minusLattice_iff {c : H.knotInfinityAlexanderSubmodule A} :
    H.knotInfinityAlexanderEquiv A c ∈ H.minusLattice (ZMod 2) ↔
      c ∈ H.knotInfinityMinusSubmodule A := by
  rw [knotInfinityAlexanderEquiv_apply]
  exact knotInfinityForget_mem_minusLattice_iff c.property

/-- **Forgetting the second index carries `C{i ≤ 0}` onto `CF⁻`.** -/
theorem map_knotInfinityMinusSubmodule :
    (H.knotInfinityMinusSubmodule A).map
        (H.knotInfinityAlexanderEquiv A :
          H.knotInfinityAlexanderSubmodule A →ₗ[ZMod 2] H.Generator →₀ (ZMod 2)[T;T⁻¹]) =
      (H.minusLattice (ZMod 2)).restrictScalars (ZMod 2) := by
  ext d
  rw [Submodule.mem_map_equiv, Submodule.restrictScalars_mem,
    ← knotInfinityAlexanderEquiv_mem_minusLattice_iff, LinearEquiv.apply_symm_apply]

variable (H) in
/-- **`C{i ≤ 0}` is `CF⁻`.** The linear isomorphism from the subcomplex `C{i ≤ 0}` of `CFK^∞` onto
the chains of `CF⁻`, the free `𝔽₂[U]`-module on the generators, forgetting the second index: the
cell `[x, i, j]` goes to `U ^ (-i) x`. It is the restriction of
`TauCeti.HeegaardRegionSystem.knotInfinityAlexanderEquiv` to `C{i ≤ 0}`, whose image is `CF⁻`
(`TauCeti.HeegaardRegionSystem.map_knotInfinityMinusSubmodule`), followed by the inverse of the
inclusion of the chains with polynomial coefficients onto `CF⁻`. -/
noncomputable def knotInfinityMinusEquiv (A : H.Generator → ℤ) :
    H.knotInfinityMinusSubmodule A ≃ₗ[ZMod 2] H.Generator →₀ (ZMod 2)[X] :=
  (H.knotInfinityAlexanderEquiv A).submoduleMap (H.knotInfinityMinusSubmodule A) ≪≫ₗ
    LinearEquiv.ofEq _ _ (map_knotInfinityMinusSubmodule.trans <| by
      ext c
      simp [mem_minusLattice_iff_exists]) ≪≫ₗ
    (LinearEquiv.ofInjective (Finsupp.mapRange.linearMap (toLaurentAlg (R := ZMod 2)).toLinearMap)
      (Finsupp.mapRange_injective _ (map_zero _) toLaurent_injective)).symm

/-- The isomorphism `TauCeti.HeegaardRegionSystem.knotInfinityMinusEquiv` is characterized by
forgetting the second index: the image of `c` in `CF^∞` is its image in `CF⁻`, viewed in `CF^∞`. -/
@[simp]
theorem mapRange_toLaurent_knotInfinityMinusEquiv (c : H.knotInfinityMinusSubmodule A) :
    Finsupp.mapRange toLaurent (map_zero _) (H.knotInfinityMinusEquiv A c) =
      H.knotInfinityForget (c : H.knotInfinityAlexanderSubmodule A) := by
  have h := LinearEquiv.ofInjective_symm_apply
    (Finsupp.mapRange.linearMap (α := H.Generator) (toLaurentAlg (R := ZMod 2)).toLinearMap)
    (h := Finsupp.mapRange_injective _ (map_zero _) toLaurent_injective)
  simp only [Finsupp.mapRange.linearMap_apply, AlgHom.coe_toLinearMap, coe_toLaurentAlg] at h
  simp only [knotInfinityMinusEquiv, LinearEquiv.trans_apply]
  rw [h, LinearEquiv.coe_ofEq_apply, LinearEquiv.submoduleMap_apply,
    knotInfinityAlexanderEquiv_apply]

/-- The inverse of `TauCeti.HeegaardRegionSystem.knotInfinityMinusEquiv` places a chain `d` of
`CF⁻` in `C{i ≤ 0}`: the image in `CF^∞` of the chain it produces is `d`, viewed in `CF^∞`. So
`U ^ k x` goes to the cell `[x, -k, A(x) - k]`. -/
@[simp]
theorem knotInfinityForget_knotInfinityMinusEquiv_symm_apply (d : H.Generator →₀ (ZMod 2)[X]) :
    H.knotInfinityForget ((H.knotInfinityMinusEquiv A).symm d :
        H.knotInfinityAlexanderSubmodule A) =
      Finsupp.mapRange toLaurent (map_zero _) d := by
  rw [← mapRange_toLaurent_knotInfinityMinusEquiv, LinearEquiv.apply_symm_apply]

/-- **The coefficients of `C{i ≤ 0}` in `CF⁻`.** The coefficient of `U ^ k` in the coefficient of
`x` of the image of `c` in `CF⁻` is the coefficient of `c` at the cell `[x, -k, A(x) - k]`. -/
@[simp]
theorem coeff_knotInfinityMinusEquiv_apply (c : H.knotInfinityMinusSubmodule A) (x : H.Generator)
    (k : ℕ) :
    (H.knotInfinityMinusEquiv A c x).coeff k =
      (c : H.Generator × ℤ × ℤ →₀ ZMod 2) (x, -k, A x - k) := by
  rw [← coeff_toLaurent_natCast, ← Finsupp.mapRange_apply (hf := map_zero toLaurent),
    mapRange_toLaurent_knotInfinityMinusEquiv, coeff_knotInfinityForget_apply
      (c : H.knotInfinityAlexanderSubmodule A).property]

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

variable {χ : Region → ℤ} {w z : Basepoint}

/-- **The filtration levels of `CFK^∞` over lower sets are subcomplexes.** For a lower set `S` of
`ℤ × ℤ`, the chains of `CFK^∞` over `S` are preserved by the differential of `CFK^∞`. -/
theorem comap_knotInfinityFiltration_le_comap_knotInfinityDifferential {S : Set (ℤ × ℤ)}
    (hS : IsLowerSet S)
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      A x - A y = D (H.basepoint z) - D (H.basepoint w)) :
    (H.knotInfinityFiltration S).comap (H.knotInfinityAlexanderSubmodule A).subtype ≤
      ((H.knotInfinityFiltration S).comap (H.knotInfinityAlexanderSubmodule A).subtype).comap
        ((H.knotInfinityDifferential χ w z).restrict
          (knotInfinityAlexanderSubmodule_le_comap_knotInfinityDifferential hA)) :=
  fun _ hc => by
    -- The restricted differential acts on the underlying chains of `CFK^∞`.
    rw [Submodule.mem_comap, Submodule.coe_subtype] at hc
    rw [Submodule.mem_comap, LinearMap.restrict_apply, Submodule.mem_comap, Submodule.coe_subtype]
    exact knotInfinityFiltration_le_comap_knotInfinityDifferential hS hc

/-- **`C{i ≤ 0}` is a subcomplex of `CFK^∞`.** -/
theorem knotInfinityMinusSubmodule_le_comap_knotInfinityDifferential
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      A x - A y = D (H.basepoint z) - D (H.basepoint w)) :
    H.knotInfinityMinusSubmodule A ≤ (H.knotInfinityMinusSubmodule A).comap
      ((H.knotInfinityDifferential χ w z).restrict
        (knotInfinityAlexanderSubmodule_le_comap_knotInfinityDifferential hA)) :=
  comap_knotInfinityFiltration_le_comap_knotInfinityDifferential
    (fun _ _ hpq hq => le_trans hpq.1 hq) hA

/-- **`C{i ≤ 0}` and `CF⁻` are isomorphic complexes.** For an Alexander grading `A` with
`A(x) - A(y) = n_z(D) - n_w(D)` for every domain `D` from `x` to `y`, the isomorphism
`TauCeti.HeegaardRegionSystem.knotInfinityMinusEquiv` intertwines the differential of `CFK^∞`
restricted to `C{i ≤ 0}` with the minus differential of the diagram pointed at `w` alone. -/
theorem knotInfinityMinusEquiv_restrict_knotInfinityDifferential
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      A x - A y = D (H.basepoint z) - D (H.basepoint w))
    (c : H.knotInfinityMinusSubmodule A) :
    H.knotInfinityMinusEquiv A
        (((H.knotInfinityDifferential χ w z).restrict
          (knotInfinityAlexanderSubmodule_le_comap_knotInfinityDifferential hA)).restrict
          (knotInfinityMinusSubmodule_le_comap_knotInfinityDifferential hA) c) =
      (H.withBasepoints fun _ : Unit => H.basepoint w).minusDifferential χ
        (H.knotInfinityMinusEquiv A c) := by
  refine Finsupp.mapRange_injective _ (map_zero _) toLaurent_injective ?_
  rw [mapRange_toLaurent_knotInfinityMinusEquiv, ← infinityDifferential_mapRange_toLaurent,
    mapRange_toLaurent_knotInfinityMinusEquiv]
  simp [LinearMap.restrict_apply]

end Minus

section Plus

variable (H) in
/-- The map from `CFK^∞` onto `CF⁺ = CF^∞ / CF⁻` of the diagram pointed at `w` alone, sending a
chain to the class of its image in `CF^∞`, forgetting the second index. It is onto
(`TauCeti.HeegaardRegionSystem.knotInfinityPlusMap_surjective`) with kernel `C{i ≤ 0}`
(`TauCeti.HeegaardRegionSystem.ker_knotInfinityPlusMap`), so it identifies the quotient
`C{i > 0} = CFK^∞ / C{i ≤ 0}` with `CF⁺`. -/
noncomputable def knotInfinityPlusMap (A : H.Generator → ℤ) (w : Basepoint) :
    H.knotInfinityAlexanderSubmodule A →ₗ[ZMod 2]
      (H.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸
        (H.withBasepoints fun _ : Unit => H.basepoint w).minusLattice (ZMod 2) :=
  ((H.withBasepoints fun _ : Unit => H.basepoint w).minusLattice (ZMod 2)).mkQ.restrictScalars
      (ZMod 2) ∘ₗ
    (H.knotInfinityAlexanderEquiv A).toLinearMap

variable {w : Basepoint}

/-- The map `TauCeti.HeegaardRegionSystem.knotInfinityPlusMap` sends a chain of `CFK^∞` to the
class of its image in `CF^∞`. -/
@[simp]
theorem knotInfinityPlusMap_apply (c : H.knotInfinityAlexanderSubmodule A) :
    H.knotInfinityPlusMap A w c = Submodule.Quotient.mk (H.knotInfinityForget c) := by
  simp [knotInfinityPlusMap]

/-- The map from `CFK^∞` to `CF⁺` is onto. -/
theorem knotInfinityPlusMap_surjective : Function.Surjective (H.knotInfinityPlusMap A w) := by
  intro d
  induction d using Submodule.Quotient.induction_on with
  | H d =>
    refine ⟨(H.knotInfinityAlexanderEquiv A).symm d, ?_⟩
    rw [knotInfinityPlusMap_apply, ← knotInfinityAlexanderEquiv_apply,
      LinearEquiv.apply_symm_apply]

/-- **The kernel of the map to `CF⁺` is `C{i ≤ 0}`.** So the map identifies
`C{i > 0} = CFK^∞ / C{i ≤ 0}` with `CF⁺`. -/
theorem ker_knotInfinityPlusMap :
    LinearMap.ker (H.knotInfinityPlusMap A w) = H.knotInfinityMinusSubmodule A := by
  ext c
  rw [LinearMap.mem_ker, knotInfinityPlusMap_apply, Submodule.Quotient.mk_eq_zero,
    minusLattice_withBasepoints, ← knotInfinityAlexanderEquiv_apply,
    knotInfinityAlexanderEquiv_mem_minusLattice_iff]

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

variable {χ : Region → ℤ} {z : Basepoint}

/-- **`C{i > 0}` and `CF⁺` are isomorphic complexes.** For an Alexander grading `A` with
`A(x) - A(y) = n_z(D) - n_w(D)` for every domain `D` from `x` to `y`, the map
`TauCeti.HeegaardRegionSystem.knotInfinityPlusMap`, whose kernel is `C{i ≤ 0}`, intertwines the
differential of `CFK^∞` with the plus differential of the diagram pointed at `w` alone. -/
theorem knotInfinityPlusMap_restrict_knotInfinityDifferential
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      A x - A y = D (H.basepoint z) - D (H.basepoint w))
    (c : H.knotInfinityAlexanderSubmodule A) :
    H.knotInfinityPlusMap A w ((H.knotInfinityDifferential χ w z).restrict
        (knotInfinityAlexanderSubmodule_le_comap_knotInfinityDifferential hA) c) =
      (H.withBasepoints fun _ : Unit => H.basepoint w).plusDifferential χ
        (H.knotInfinityPlusMap A w c) := by
  rw [knotInfinityPlusMap_apply, knotInfinityPlusMap_apply, plusDifferential_mk,
    LinearMap.restrict_apply, knotInfinityForget_knotInfinityDifferential]

end Plus

section Hat

variable (H) in
/-- The map from `C{i ≤ 0}` onto the chains of `CF̂` reading the cells with `i = 0`: a chain goes to
`∑ₓ c[x, 0, A(x)] x`. It is the reduction modulo `U` of
`TauCeti.HeegaardRegionSystem.knotInfinityMinusEquiv`; its kernel is `C{i ≤ -1}`
(`TauCeti.HeegaardRegionSystem.mem_ker_knotInfinityHatMap_iff`), so it identifies the subquotient
`C{i = 0}` of `CFK^∞` with `CF̂`. -/
noncomputable def knotInfinityHatMap (A : H.Generator → ℤ) :
    H.knotInfinityMinusSubmodule A →ₗ[ZMod 2] H.Generator →₀ ZMod 2 :=
  Finsupp.mapRange.linearMap (lcoeff (ZMod 2) 0) ∘ₗ (H.knotInfinityMinusEquiv A).toLinearMap

/-- The map `TauCeti.HeegaardRegionSystem.knotInfinityHatMap` is the reduction modulo `U`, setting
`U = 0`, of the isomorphism of `C{i ≤ 0}` with `CF⁻`. -/
theorem knotInfinityHatMap_eq_mapRange_constantCoeff (c : H.knotInfinityMinusSubmodule A) :
    H.knotInfinityHatMap A c =
      Finsupp.mapRange constantCoeff (map_zero _) (H.knotInfinityMinusEquiv A c) := by
  ext x
  simp [knotInfinityHatMap, constantCoeff_apply]

/-- The coefficient of `x` in the image of `c` in `CF̂` is the coefficient of `c` at the cell
`[x, 0, A(x)]`. -/
@[simp]
theorem knotInfinityHatMap_apply (c : H.knotInfinityMinusSubmodule A) (x : H.Generator) :
    H.knotInfinityHatMap A c x = (c : H.Generator × ℤ × ℤ →₀ ZMod 2) (x, 0, A x) := by
  simp [knotInfinityHatMap]

/-- The map from `C{i ≤ 0}` to the chains of `CF̂` is onto. -/
theorem knotInfinityHatMap_surjective : Function.Surjective (H.knotInfinityHatMap A) := by
  intro d
  refine ⟨(H.knotInfinityMinusEquiv A).symm (Finsupp.mapRange Polynomial.C (map_zero _) d), ?_⟩
  rw [knotInfinityHatMap_eq_mapRange_constantCoeff, LinearEquiv.apply_symm_apply]
  ext x
  simp

/-- **The kernel of the map to `CF̂` is `C{i ≤ -1}`.** A chain of `C{i ≤ 0}` goes to zero in `CF̂`
exactly when it lies over the levels with `i ≤ -1`. So the map identifies
`C{i = 0} = C{i ≤ 0} / C{i ≤ -1}` with `CF̂`. -/
theorem mem_ker_knotInfinityHatMap_iff {c : H.knotInfinityMinusSubmodule A} :
    c ∈ LinearMap.ker (H.knotInfinityHatMap A) ↔
      (c : H.Generator × ℤ × ℤ →₀ ZMod 2) ∈ H.knotInfinityFiltration {p | p.1 ≤ -1} := by
  have hA := (c : H.knotInfinityAlexanderSubmodule A).property
  have h0 := c.property
  rw [mem_knotInfinityMinusSubmodule_iff, mem_knotInfinityFiltration_iff] at h0
  rw [LinearMap.mem_ker, mem_knotInfinityFiltration_iff, Finsupp.ext_iff]
  simp only [knotInfinityHatMap_apply, FunLike.coe_zero, Pi.zero_apply]
  simp only [Set.mem_ofPred_eq] at h0 ⊢
  constructor
  · intro h g hg
    have hg0 : g.2.1 ≤ 0 := h0 g hg
    by_contra hne
    rw [eq_of_mem_knotInfinityAlexanderSubmodule hA hg, show g.2.1 = 0 by omega, add_zero] at hg
    exact Finsupp.mem_support_iff.mp hg (h g.1)
  · intro h x
    by_contra hne
    have := h _ (Finsupp.mem_support_iff.mpr hne)
    simp at this

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

variable {χ : Region → ℤ} {w z : Basepoint}

/-- **`C{i = 0}` and `CF̂` are isomorphic complexes.** For an Alexander grading `A` with
`A(x) - A(y) = n_z(D) - n_w(D)` for every domain `D` from `x` to `y`, and when the counts of the
diagram pointed at `w` are finite, the map `TauCeti.HeegaardRegionSystem.knotInfinityHatMap`
intertwines the differential of `CFK^∞` restricted to `C{i ≤ 0}` with the hat differential of the
diagram pointed at `w` alone. -/
theorem knotInfinityHatMap_restrict_knotInfinityDifferential
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      A x - A y = D (H.basepoint z) - D (H.basepoint w))
    (hfin : ∀ x y, ((H.withBasepoints fun _ : Unit => H.basepoint w).minusDomains χ x y).Finite)
    (c : H.knotInfinityMinusSubmodule A) :
    H.knotInfinityHatMap A
        (((H.knotInfinityDifferential χ w z).restrict
          (knotInfinityAlexanderSubmodule_le_comap_knotInfinityDifferential hA)).restrict
          (knotInfinityMinusSubmodule_le_comap_knotInfinityDifferential hA) c) =
      (H.withBasepoints fun _ : Unit => H.basepoint w).hatDifferential χ
        (H.knotInfinityHatMap A c) := by
  rw [knotInfinityHatMap_eq_mapRange_constantCoeff, knotInfinityHatMap_eq_mapRange_constantCoeff,
    knotInfinityMinusEquiv_restrict_knotInfinityDifferential hA,
    mapRange_constantCoeff_minusDifferential hfin]

end Hat

end HeegaardRegionSystem

end TauCeti
