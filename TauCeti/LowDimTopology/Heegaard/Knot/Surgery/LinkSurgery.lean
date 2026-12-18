/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import TauCeti.LowDimTopology.Heegaard.Knot.LinkSurgery
public import TauCeti.LowDimTopology.Heegaard.Knot.Surgery

/-!
# The knot complexes `A_s` as generalized Floer complexes of a one-component link

Let `(Σ, α, β, w, z)` be a doubly pointed Heegaard diagram of a knot, with an Alexander grading
`A`. The integer surgery formula of Ozsváth and Szabó uses the subcomplexes
`A_s = C{max(i, j - s) ≤ 0}` of `CFK^∞` and the vertical and horizontal maps out of them
(`TauCeti.LowDimTopology.Heegaard.Knot.Surgery`). The link surgery formula of Manolescu and Ozsváth
uses instead the generalized Floer complexes `A⁻(H, s)`: free modules on the generators over a
polynomial ring with one variable per link component, with vertical maps `x ↦ U^{a(x)} x`,
horizontal maps `x ↦ U^{b(x)} x` and inclusions between them
(`TauCeti.LowDimTopology.Heegaard.Knot.LinkSurgery`), where `a(x) = max(A(x) - s, 0)` and
`b(x) = max(s - A(x), 0)`. This file proves that the two descriptions agree for a knot, viewed as a
link with one component indexed by `Unit`, with one `w` and one `z`.

The identification (`TauCeti.HeegaardRegionSystem.knotSurgeryEquivLinkSurgery`) sends the cell
`[x, -a(x) - k, A(x) - a(x) - k]` of `A_s` to `U^k x`
(`coeff_knotSurgeryEquivLinkSurgery_apply`). Every cell `[x, i, j]` of `A_s` has this form, because
`j - i = A(x)`, `i ≤ 0` and `j ≤ s` give `i ≤ -a(x)`. Writing `ι` for the identification of
`𝔽₂[U]` with the polynomials `MvPolynomial Unit 𝔽₂` in the variable of the single component, applied
to every coefficient of a chain:

* the vertical map of `A⁻(H, s)` after the identification is the vertical map `v_s` followed by `ι`
  (`linkSurgeryVerticalMap_knotSurgeryEquivLinkSurgery`);
* the horizontal map of `A⁻(H, s)` after the identification is the horizontal map of `A_s` to the
  chains of `CF⁻` of the diagram pointed at `z`, followed by `ι`
  (`linkSurgeryVerticalMap_neg_knotSurgeryEquivLinkSurgery`);
* the identification intertwines the differential of `CFK^∞` restricted to `A_s` with the
  differential of `A⁻(H, s)` (`knotSurgeryEquivLinkSurgery_restrict_knotInfinityDifferential`);
* for `s ≤ s'` it carries the inclusion `A_s ⊆ A_{s'}` to the inclusion of `A⁻(H, s)` into
  `A⁻(H, s')` (`knotSurgeryEquivLinkSurgery_inclusion`).

The identification `ι` intertwines the minus differential of the diagram pointed at one basepoint
with the full differential evaluated at the variable of that basepoint
(`mapRange_uniqueAlgEquiv_symm_minusDifferential_withBasepoints`). So the maps `v_s` and `h_s`
of the knot surgery mapping cone, up to the homotopy equivalence of `CF⁻` that follows the
horizontal map, are the maps of the link surgery hypercube of a one-component link.

As for the other differentials of `TauCeti.HeegaardRegionSystem`, these are counts of domains rather
than of holomorphic disks, and `∂ ∘ ∂ = 0` is not proved here.

## Main definitions

* `TauCeti.HeegaardRegionSystem.knotSurgeryEquivLinkSurgery`: the identification of `A_s` with the
  chains of the generalized Floer complex `A⁻(H, s)` of the knot.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  [arXiv:1011.1317](https://arxiv.org/abs/1011.1317), §4 (the complexes `A⁻(H, s)`, and for a knot
  their description as the subcomplexes `A⁻_s = C{max(i, j - s) ≤ 0}` of `CFK^∞`).
* P. Ozsváth and Z. Szabó, *Knot Floer homology and integer surgeries*, Algebr. Geom. Topol. **8**
  (2008), [arXiv:math/0410300](https://arxiv.org/abs/math/0410300) (the complexes `A_s` and the
  maps `v_s` and `h_s`).
-/

public section

open Polynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {A : H.Generator → ℤ} {s s' : ℤ}

section Polynomial

/-- The identification of `MvPolynomial Unit 𝔽₂` with `𝔽₂[U]` sends the variable to `U`. -/
private theorem uniqueAlgEquiv_X_pow (k : ℕ) :
    MvPolynomial.uniqueAlgEquiv (ZMod 2) Unit (MvPolynomial.X () ^ k) = X ^ k := by
  simp

/-- For a single component, `U^{a(x)}` is `U ^ max(A(x) - s, 0)`. -/
private theorem linkSurgeryShift_unit (x : H.Generator) :
    H.linkSurgeryShift (fun _ : Unit => A) (fun _ => s) x =
      MvPolynomial.X () ^ (A x - s).toNat := by
  rw [linkSurgeryShift_def, Fintype.prod_unique]

/-- For a single component, the image of the vertical map of `A⁻(H, s)` corresponds to the level
`F_s` of the Alexander filtration of `CF⁻`. -/
private theorem mem_range_linkSurgeryVerticalMap_unit_iff
    {d : H.Generator →₀ MvPolynomial Unit (ZMod 2)} :
    d ∈ LinearMap.range (H.linkSurgeryVerticalMap (fun _ : Unit => A) (fun _ => s)) ↔
      Finsupp.mapRange (MvPolynomial.uniqueAlgEquiv (ZMod 2) Unit) (map_zero _) d ∈
        H.knotMinusAlexanderFiltration A s := by
  rw [mem_range_linkSurgeryVerticalMap_iff, mem_knotMinusAlexanderFiltration_iff]
  refine forall_congr' fun x => ?_
  rw [linkSurgeryShift_unit, ← map_dvd_iff (MvPolynomial.uniqueAlgEquiv (ZMod 2) Unit),
    uniqueAlgEquiv_X_pow, X_pow_dvd_iff, Finsupp.mapRange_apply]
  refine ⟨fun h k hk => ?_, fun h k hk => ?_⟩
  · by_contra hlt
    exact hk (h k (by omega))
  · by_contra hne
    have := h k hne
    omega

end Polynomial

section Equiv

/-- The vertical map `v_s` followed by the identification of `𝔽₂[U]` with `MvPolynomial Unit 𝔽₂`
and the vertical map of `A⁻(H, s)` have the same image. -/
private theorem range_mapRange_comp_knotSurgeryVerticalMap (A : H.Generator → ℤ) (s : ℤ) :
    LinearMap.range ((Finsupp.mapRange.linearEquiv
        (MvPolynomial.uniqueAlgEquiv (ZMod 2) Unit).symm.toLinearEquiv).toLinearMap ∘ₗ
        H.knotSurgeryVerticalMap A s) =
      LinearMap.range ((H.linkSurgeryVerticalMap (fun _ : Unit => A) (fun _ => s)).restrictScalars
        (ZMod 2)) := by
  ext d
  rw [LinearMap.range_comp, Submodule.mem_map_equiv, range_knotSurgeryVerticalMap,
    LinearMap.range_restrictScalars, Submodule.restrictScalars_mem, Submodule.restrictScalars_mem,
    mem_range_linkSurgeryVerticalMap_unit_iff]
  simp only [AlgEquiv.toLinearEquiv_symm, Finsupp.mapRange.linearEquiv_symm, LinearEquiv.symm_symm,
    Finsupp.mapRange.linearEquiv_apply, AlgEquiv.coe_toLinearEquiv]

variable (H) in
/-- The identification of the subcomplex `A_s = C{max(i, j - s) ≤ 0}` of `CFK^∞` with the chains of
the generalized Floer complex `A⁻(H, s)` of the knot, viewed as a link with one component: the cell
`[x, -a(x) - k, A(x) - a(x) - k]`, with `a(x) = max(A(x) - s, 0)`, goes to `U^k x`
(`TauCeti.HeegaardRegionSystem.coeff_knotSurgeryEquivLinkSurgery_apply`). It is characterized by
the vertical map of `A⁻(H, s)` after it being `v_s`
(`TauCeti.HeegaardRegionSystem.linkSurgeryVerticalMap_knotSurgeryEquivLinkSurgery`). -/
noncomputable def knotSurgeryEquivLinkSurgery (A : H.Generator → ℤ) (s : ℤ) :
    H.knotInfinitySurgerySubmodule A s ≃ₗ[ZMod 2] H.Generator →₀ MvPolynomial Unit (ZMod 2) :=
  (LinearEquiv.ofInjective ((Finsupp.mapRange.linearEquiv
      (MvPolynomial.uniqueAlgEquiv (ZMod 2) Unit).symm.toLinearEquiv).toLinearMap ∘ₗ
      H.knotSurgeryVerticalMap A s)
      (by
        rw [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
        exact (LinearEquiv.injective _).comp knotSurgeryVerticalMap_injective)).trans <|
    (LinearEquiv.ofEq _ _ (range_mapRange_comp_knotSurgeryVerticalMap A s)).trans
      (LinearEquiv.ofInjective ((H.linkSurgeryVerticalMap (fun _ : Unit => A)
        (fun _ => s)).restrictScalars (ZMod 2))
        (by
          rw [LinearMap.coe_restrictScalars]
          exact linkSurgeryVerticalMap_injective)).symm

/-- **The identification intertwines the vertical maps.** The vertical map `x ↦ U^{a(x)} x` of
`A⁻(H, s)` after the identification is the vertical map `v_s` of `A_s`, with its coefficients in
`𝔽₂[U]` read in `MvPolynomial Unit 𝔽₂`. -/
theorem linkSurgeryVerticalMap_knotSurgeryEquivLinkSurgery
    (c : H.knotInfinitySurgerySubmodule A s) :
    H.linkSurgeryVerticalMap (fun _ : Unit => A) (fun _ => s)
        (H.knotSurgeryEquivLinkSurgery A s c) =
      Finsupp.mapRange (MvPolynomial.uniqueAlgEquiv (ZMod 2) Unit).symm (map_zero _)
        (H.knotSurgeryVerticalMap A s c) := by
  rw [knotSurgeryEquivLinkSurgery, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    ← LinearMap.restrictScalars_apply (R := ZMod 2), LinearEquiv.ofInjective_symm_apply,
    LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Finsupp.mapRange.linearEquiv_apply]
  simp only [AlgEquiv.coe_toLinearEquiv]

/-- The coefficient of `x` in the identification of `c` is the polynomial whose coefficient of
`U^k` is the coefficient of `c` at the cell `[x, -a(x) - k, A(x) - a(x) - k]`, with
`a(x) = max(A(x) - s, 0)`. -/
@[simp]
theorem coeff_knotSurgeryEquivLinkSurgery_apply (c : H.knotInfinitySurgerySubmodule A s)
    (x : H.Generator) (k : ℕ) :
    (H.knotSurgeryEquivLinkSurgery A s c x).coeff (Finsupp.single () k) =
      (c : H.Generator × ℤ × ℤ →₀ ZMod 2)
        (x, -((A x - s).toNat + k : ℕ), A x - ((A x - s).toNat + k : ℕ)) := by
  have h := congr($(linkSurgeryVerticalMap_knotSurgeryEquivLinkSurgery c) x)
  rw [linkSurgeryVerticalMap_apply, linkSurgeryShift_unit, Finsupp.mapRange_apply] at h
  have h' := congr((MvPolynomial.uniqueAlgEquiv (ZMod 2) Unit $h).coeff ((A x - s).toNat + k))
  rw [AlgEquiv.apply_symm_apply, coeff_knotSurgeryVerticalMap_apply, map_mul,
    uniqueAlgEquiv_X_pow, add_comm, coeff_mul_X_pow, MvPolynomial.coeff_uniqueAlgEquiv] at h'
  rw [h', add_comm]

/-- **The identification intertwines the horizontal maps.** The horizontal map `x ↦ U^{b(x)} x` of
`A⁻(H, s)`, with `b(x) = max(s - A(x), 0)` (the vertical map for the grading `-A` and `-s`), after
the identification is the horizontal map of `A_s` to the chains of `CF⁻` of the diagram pointed at
`z`, with its coefficients read in `MvPolynomial Unit 𝔽₂`. -/
theorem linkSurgeryVerticalMap_neg_knotSurgeryEquivLinkSurgery
    (c : H.knotInfinitySurgerySubmodule A s) :
    H.linkSurgeryVerticalMap (-fun _ : Unit => A) (-fun _ => s)
        (H.knotSurgeryEquivLinkSurgery A s c) =
      Finsupp.mapRange (MvPolynomial.uniqueAlgEquiv (ZMod 2) Unit).symm (map_zero _)
        (H.knotSurgeryHorizontalMap A s c) := by
  ext x m
  rw [linkSurgeryVerticalMap_apply, linkSurgeryShift_neg, Fintype.prod_unique,
    Finsupp.mapRange_apply, MvPolynomial.coeff_uniqueAlgEquiv_symm,
    coeff_knotSurgeryHorizontalMap_apply]
  obtain ⟨k, rfl⟩ : ∃ k, m = Finsupp.single () k := ⟨_, Finsupp.unique_single m⟩
  rw [Finsupp.single_eq_same]
  -- Read the coefficient of `U^k` of `(the coefficient of x) * U^{b(x)}` through `𝔽₂[U]`.
  rw [← MvPolynomial.coeff_uniqueAlgEquiv, map_mul, uniqueAlgEquiv_X_pow, coeff_mul_X_pow']
  split_ifs with hk
  · rw [MvPolynomial.coeff_uniqueAlgEquiv, coeff_knotSurgeryEquivLinkSurgery_apply]
    congr 3 <;> omega
  · -- Below `U^{b(x)}` the cell `[x, s - k - A(x), s - k]` has positive first index.
    exact (apply_eq_zero_of_mem_knotInfinitySurgerySubmodule c.property (.inl (by omega))).symm

end Equiv

section ChainMap

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {χ : Region → ℤ} {w z : Basepoint}

/-- **The minus differential of a singly pointed diagram is a specialization of the full
differential.** Reading the coefficients of chains in `MvPolynomial Unit 𝔽₂`, the minus
differential of the diagram pointed at `w` alone is the full differential with the variable of `w`
evaluated at the variable of the single component and the other variables at `1`. -/
theorem mapRange_uniqueAlgEquiv_symm_minusDifferential_withBasepoints [Fintype Basepoint]
    [DecidableEq Basepoint] (d : H.Generator →₀ (ZMod 2)[X]) :
    Finsupp.mapRange (MvPolynomial.uniqueAlgEquiv (ZMod 2) Unit).symm (map_zero _)
        ((H.withBasepoints fun _ : Unit => H.basepoint w).minusDifferential χ d) =
      H.aevalFullDifferential χ (componentVariable fun _ : Unit => {w})
        (Finsupp.mapRange (MvPolynomial.uniqueAlgEquiv (ZMod 2) Unit).symm (map_zero _) d) := by
  -- The coefficients agree: both count the same domains, by their multiplicity at `w`.
  have hc (x y : H.Generator) : (MvPolynomial.uniqueAlgEquiv (ZMod 2) Unit).symm
      ((H.withBasepoints fun _ : Unit => H.basepoint w).minusCoefficient χ x y) =
      MvPolynomial.aeval (componentVariable fun _ : Unit => {w}) (H.fullCoefficient χ x y) := by
    rw [aeval_fullCoefficient _ (prod_componentVariable_pow_ne_zero _), minusCoefficient_def,
      minusDomains_withBasepoints]
    by_cases hfin : (H.minusDomains χ x y).Finite
    · rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
        map_sum]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [prod_componentVariable_pow, Fintype.prod_unique, Finset.sum_singleton, map_pow,
        withBasepoints_basepoint, Fintype.sum_unique]
      simp
    · rw [finsum_mem_eq_zero_of_infinite, finsum_mem_eq_zero_of_infinite, map_zero]
      · rwa [Set.inter_eq_left.mpr fun D _ =>
          Function.mem_support.mpr (prod_componentVariable_pow_ne_zero _ _)]
      · rwa [Set.inter_eq_left.mpr fun D _ => Function.mem_support.mpr (monic_X_pow _).ne_zero]
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d d' hd hd' => rw [map_add, Finsupp.mapRange_add', hd, hd', Finsupp.mapRange_add', map_add]
  | single x a =>
    ext y : 1
    rw [Finsupp.mapRange_apply, minusDifferential_single_apply, Finsupp.mapRange_single,
      aevalFullDifferential_single_apply, map_mul, hc]

omit [Fintype Point] [DecidableEq Region] [Fintype Region] in
/-- For a single component with one `w` and one `z`, a knot Alexander grading is an Alexander
multigrading. -/
private theorem sub_eq_componentAlexanderMultiplicity_unit
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      A x - A y = D (H.basepoint z) - D (H.basepoint w))
    {x y : H.Generator} {D : Region → ℤ} (hD : H.IsDomainBetween x y D) (q : Unit) :
    A x - A y = H.componentAlexanderMultiplicity (fun _ : Unit => {w}) (fun _ => {z}) D q := by
  rw [componentAlexanderMultiplicity_apply, Finset.sum_singleton, Finset.sum_singleton, hA hD]

/-- **The identification is a chain map.** For an Alexander grading `A` with
`A(x) - A(y) = n_z(D) - n_w(D)` for every domain `D` from `x` to `y`, the identification of `A_s`
with `A⁻(H, s)` intertwines the differential of `CFK^∞` restricted to `A_s` with the differential of
the generalized Floer complex of the knot. -/
theorem knotSurgeryEquivLinkSurgery_restrict_knotInfinityDifferential [Finite Basepoint]
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      A x - A y = D (H.basepoint z) - D (H.basepoint w))
    (c : H.knotInfinitySurgerySubmodule A s) :
    H.knotSurgeryEquivLinkSurgery A s
        (((H.knotInfinityDifferential χ w z).restrict
          (knotInfinityAlexanderSubmodule_le_comap_knotInfinityDifferential hA)).restrict
          (knotInfinitySurgerySubmodule_le_comap_knotInfinityDifferential hA) c) =
      H.linkSurgeryDifferential χ (fun _ : Unit => {w}) (fun _ => A) (fun _ => s)
        (H.knotSurgeryEquivLinkSurgery A s c) := by
  classical
  have := Fintype.ofFinite Basepoint
  -- Both sides agree after the injective vertical map of `A⁻(H, s)`.
  refine linkSurgeryVerticalMap_injective (A := fun _ : Unit => A) (s := fun _ => s) ?_
  rw [linkSurgeryVerticalMap_knotSurgeryEquivLinkSurgery,
    knotSurgeryVerticalMap_restrict_knotInfinityDifferential hA,
    mapRange_uniqueAlgEquiv_symm_minusDifferential_withBasepoints,
    ← linkSurgeryVerticalMap_knotSurgeryEquivLinkSurgery, ← LinearMap.comp_apply,
    aevalFullDifferential_comp_linkSurgeryVerticalMap (zs := fun _ => {z})
      (sub_eq_componentAlexanderMultiplicity_unit hA), LinearMap.comp_apply]

end ChainMap

/-- **The identification intertwines the inclusions.** For `s ≤ s'`, the identification carries
the inclusion `A_s ⊆ A_{s'}` to the inclusion of `A⁻(H, s)` into `A⁻(H, s')`. -/
theorem knotSurgeryEquivLinkSurgery_inclusion (h : s ≤ s')
    (c : H.knotInfinitySurgerySubmodule A s) :
    H.knotSurgeryEquivLinkSurgery A s'
        (Submodule.inclusion (knotInfinitySurgerySubmodule_mono h) c) =
      H.linkSurgeryInclusion (fun _ : Unit => A) (fun _ => s) (fun _ => s')
        (H.knotSurgeryEquivLinkSurgery A s c) := by
  -- Both sides agree after the injective vertical map of `A⁻(H, s')`.
  refine linkSurgeryVerticalMap_injective (A := fun _ : Unit => A) (s := fun _ => s') ?_
  rw [linkSurgeryVerticalMap_knotSurgeryEquivLinkSurgery,
    ← LinearMap.comp_apply (H.linkSurgeryVerticalMap _ _),
    linkSurgeryVerticalMap_comp_linkSurgeryInclusion fun _ => h,
    linkSurgeryVerticalMap_knotSurgeryEquivLinkSurgery, knotSurgeryVerticalMap_inclusion]

end HeegaardRegionSystem

end TauCeti
