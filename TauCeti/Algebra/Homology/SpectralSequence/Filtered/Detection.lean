/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.InducedFiltration

/-!
# Detection of cohomology classes on the pages of a filtered complex

Let `K` be an `ℕ`-indexed cochain complex of modules with a decreasing filtration `F^s K` by
subcomplexes (`CochainComplex.SubmoduleFiltration`), with pages `E_r^{s,n}`. A class `c ∈ Hⁿ(K)` is
**detected** by `e ∈ E_r^{s,n}` if some cocycle of filtration `s` represents both `c` and `e`
(`CochainComplex.SubmoduleFiltration.IsDetectedBy`). This relation between a page and the
cohomology makes sense on every page, without any condition on the filtration and without passing
to a limit page:

* the classes detected on page `r` in filtration `s` are those of `F^s Hⁿ(K)`
  (`CochainComplex.SubmoduleFiltration.exists_isDetectedBy_iff`);
* the classes detected by `0` are those of `F^{s+1} Hⁿ(K)`
  (`CochainComplex.SubmoduleFiltration.isDetectedBy_zero_iff`), so that an element of a page
  determines the classes it detects up to filtration `s + 1`;
* the differential `d_r` vanishes on an element of page `r` which detects a class
  (`CochainComplex.SubmoduleFiltration.IsDetectedBy.pageD_eq_zero`), and its class on page `r + 1`
  detects the same classes
  (`CochainComplex.SubmoduleFiltration.isDetectedBy_pageSuccEquiv_symm_mk_iff`);
* if `c` is detected by `e` and `c'` by `e'`, the product `c c'` is detected by `e e'`
  (`CochainComplex.SubmoduleFiltration.IsDetectedBy.product`).

Where page `r` maps to the graded piece `gr^s Hⁿ(K)`, `e` detects `c` exactly when it maps to the
class of `c` (`CochainComplex.SubmoduleFiltration.isDetectedBy_iff_pageToHomologyGr_eq`).

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 58, Cambridge University Press, 2001, §2.2.
* J. P. May, *A primer on spectral sequences*.
-/

public section

noncomputable section

open CategoryTheory
open TauCeti.CochainComplex (moduleCatHomologyMap₂)

universe u v

namespace CochainComplex.SubmoduleFiltration

variable {R : Type u} [CommRing R]

section Detection

variable {K : CochainComplex (ModuleCat.{v} R) ℕ} (𝓕 : SubmoduleFiltration K) {r s : ℤ} {n : ℕ}

/-- A cohomology class `c ∈ Hⁿ(K)` is **detected** by `e ∈ E_r^{s,n}` if a cocycle of filtration `s`
represents both `c` and `e`. -/
def IsDetectedBy (r s : ℤ) (n : ℕ) (c : K.homology n) (e : 𝓕.page r s n) : Prop :=
  ∃ x : 𝓕.filtrationCycles s n, 𝓕.toHomology s n x = c ∧
    Submodule.Quotient.mk (Submodule.inclusion (𝓕.filtrationCycles_le_almostCycles r s n) x) = e

variable {𝓕}

/-- A class `c` is detected by `e` exactly when some cocycle of filtration `s` represents both. -/
theorem isDetectedBy_iff {c : K.homology n} {e : 𝓕.page r s n} :
    𝓕.IsDetectedBy r s n c e ↔ ∃ x : 𝓕.filtrationCycles s n, 𝓕.toHomology s n x = c ∧
      Submodule.Quotient.mk (Submodule.inclusion (𝓕.filtrationCycles_le_almostCycles r s n) x) =
        e :=
  Iff.rfl

/-- The class of a cocycle of filtration `s` is detected by its class on every page. -/
theorem isDetectedBy_toHomology (r : ℤ) (x : 𝓕.filtrationCycles s n) :
    𝓕.IsDetectedBy r s n (𝓕.toHomology s n x) (Submodule.Quotient.mk
      (Submodule.inclusion (𝓕.filtrationCycles_le_almostCycles r s n) x)) :=
  ⟨x, rfl, rfl⟩

/-- A class detected in filtration `s` has filtration `s`. -/
theorem IsDetectedBy.mem_homologyFiltration {c : K.homology n} {e : 𝓕.page r s n}
    (h : 𝓕.IsDetectedBy r s n c e) : c ∈ 𝓕.homologyFiltration s n := by
  obtain ⟨x, rfl, -⟩ := h
  exact 𝓕.toHomology_mem_homologyFiltration s n x

/-- The classes detected on page `r` in filtration `s` are those of filtration `s`. -/
theorem exists_isDetectedBy_iff {c : K.homology n} :
    (∃ e, 𝓕.IsDetectedBy r s n c e) ↔ c ∈ 𝓕.homologyFiltration s n := by
  refine ⟨fun ⟨_, h⟩ ↦ h.mem_homologyFiltration, fun h ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (𝓕.range_toHomology s n).ge h
  exact ⟨_, isDetectedBy_toHomology r x⟩

/-- **The classes detected by zero** are those of filtration `s + 1`. -/
@[simp]
theorem isDetectedBy_zero_iff {c : K.homology n} :
    𝓕.IsDetectedBy r s n c 0 ↔ c ∈ 𝓕.homologyFiltration (s + 1) n := by
  constructor
  · rintro ⟨x, rfl, hx⟩
    rw [page_mk_eq_zero_iff, Submodule.coe_inclusion] at hx
    have h := toHomologyGr_eq_zero_of_mem_sup x hx
    rwa [toHomologyGr_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h
  · intro h
    obtain ⟨x, rfl⟩ := (𝓕.range_toHomology (s + 1) n).ge h
    refine ⟨Submodule.inclusion (𝓕.filtrationCycles_le_filtrationCycles (by omega) n) x,
      𝓕.toHomology_inclusion (by omega) n x,
      (𝓕.page_mk_eq_zero_iff _).2 (Submodule.mem_sup_left ?_)⟩
    exact 𝓕.filtrationCycles_le_almostCycles _ _ _ x.property

/-- Detection is compatible with sums. -/
theorem IsDetectedBy.add {c c' : K.homology n} {e e' : 𝓕.page r s n}
    (h : 𝓕.IsDetectedBy r s n c e) (h' : 𝓕.IsDetectedBy r s n c' e') :
    𝓕.IsDetectedBy r s n (c + c') (e + e') := by
  obtain ⟨x, rfl, rfl⟩ := h
  obtain ⟨y, rfl, rfl⟩ := h'
  exact ⟨x + y, map_add _ _ _, rfl⟩

/-- Detection is compatible with scalar multiplication. -/
theorem IsDetectedBy.smul {c : K.homology n} {e : 𝓕.page r s n} (h : 𝓕.IsDetectedBy r s n c e)
    (a : R) : 𝓕.IsDetectedBy r s n (a • c) (a • e) := by
  obtain ⟨x, rfl, rfl⟩ := h
  exact ⟨a • x, map_smul _ _ _, rfl⟩

/-- Detection is compatible with differences. -/
theorem IsDetectedBy.sub {c c' : K.homology n} {e e' : 𝓕.page r s n}
    (h : 𝓕.IsDetectedBy r s n c e) (h' : 𝓕.IsDetectedBy r s n c' e') :
    𝓕.IsDetectedBy r s n (c - c') (e - e') := by
  obtain ⟨x, rfl, rfl⟩ := h
  obtain ⟨y, rfl, rfl⟩ := h'
  exact ⟨x - y, map_sub _ _ _, rfl⟩

/-- An element of a page determines the classes it detects up to filtration `s + 1`. -/
theorem IsDetectedBy.iff_sub_mem {c c' : K.homology n} {e : 𝓕.page r s n}
    (h : 𝓕.IsDetectedBy r s n c e) :
    𝓕.IsDetectedBy r s n c' e ↔ c' - c ∈ 𝓕.homologyFiltration (s + 1) n := by
  rw [← isDetectedBy_zero_iff (r := r)]
  exact ⟨fun h' ↦ by simpa using h'.sub h, fun h' ↦ by simpa using h'.add h⟩

/-- The differential `d_r` vanishes on an element of page `r` which detects a class. -/
theorem IsDetectedBy.pageD_eq_zero {c : K.homology n} {e : 𝓕.page r s n}
    (h : 𝓕.IsDetectedBy r s n c e) {s' : ℤ} (hs : s + r = s') : 𝓕.pageD r s s' hs n e = 0 := by
  obtain ⟨x, -, rfl⟩ := h
  rw [pageD_mk, page_mk_eq_zero_iff, coe_almostCyclesD_apply, Submodule.coe_inclusion,
    (𝓕.mem_filtrationCycles_iff.1 x.property).2]
  exact zero_mem _

/-- The boundaries of `d_r` detect the class `0`. -/
theorem isDetectedBy_zero_of_mem_boundaries {e : 𝓕.page r s n}
    (he : e ∈ TauCeti.BigradedDifferential.boundaries (𝓕.pageD r) s n) :
    𝓕.IsDetectedBy r s n 0 e := by
  cases n with
  | zero =>
    rw [TauCeti.BigradedDifferential.boundaries_zero, Submodule.mem_bot] at he
    rw [he, isDetectedBy_zero_iff]
    exact zero_mem _
  | succ n =>
    obtain ⟨w, rfl⟩ := (TauCeti.BigradedDifferential.mem_boundaries_succ_iff _ _).1 he
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ w
    -- The class of an almost cycle `y` is sent by `d_r` to the class of the coboundary `d y`.
    have hy : (K.d n (n + 1)).hom y ∈ 𝓕.filtrationBoundaries s (n + 1) :=
      𝓕.almostBoundaries_le_filtrationBoundaries r s (n + 1)
        (𝓕.d_mem_almostBoundaries (by omega) y.property)
    refine ⟨⟨_, 𝓕.filtrationBoundaries_le_filtrationCycles s (n + 1) hy⟩, ?_, ?_⟩
    · rw [← map_zero (𝓕.toHomology s (n + 1)), toHomology_eq_toHomology_iff]
      simpa using (𝓕.mem_filtrationBoundaries_iff.1 hy).2
    · rw [Submodule.mkQ_apply, pageD_mk]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))

/-- **Detection on the next page**: under the isomorphism of page `r + 1` with the cohomology of
page `r`, the class of a `d_r`-cycle `z` detects `c` on page `r + 1` exactly when `z` detects `c` on
page `r`. -/
@[simp]
theorem isDetectedBy_pageSuccEquiv_symm_mk_iff {c : K.homology n}
    {z : TauCeti.BigradedDifferential.cycles (𝓕.pageD r) s n} :
    𝓕.IsDetectedBy (r + 1) s n c ((𝓕.pageSuccEquiv r s n).symm (Submodule.Quotient.mk z)) ↔
      𝓕.IsDetectedBy r s n c z := by
  constructor
  · rintro ⟨x, rfl, hx⟩
    rw [LinearEquiv.eq_symm_apply, pageSuccEquiv_mk, eq_comm, Submodule.Quotient.eq,
      Submodule.mem_comap, Submodule.coe_subtype, AddSubgroupClass.coe_sub,
      coe_toPageCycles_apply] at hx
    -- `z` differs from the class of `x` on page `r` by a boundary of `d_r`, which detects `0`.
    have h : 𝓕.IsDetectedBy r s n 0 ((z : 𝓕.page r s n) - Submodule.Quotient.mk
        (Submodule.inclusion (𝓕.filtrationCycles_le_almostCycles r s n) x)) :=
      isDetectedBy_zero_of_mem_boundaries hx
    simpa using (isDetectedBy_toHomology r x).add h
  · rintro ⟨x, rfl, hx⟩
    refine ⟨x, rfl, ?_⟩
    rw [LinearEquiv.eq_symm_apply, pageSuccEquiv_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext ((𝓕.coe_toPageCycles_apply r s n _).trans hx))

/-- **Detection on a limit page**: when page `r` maps to `gr^s Hⁿ(K)`, an element detects a class
of filtration `s` exactly when it maps to the class of the latter in `gr^s Hⁿ(K)`. -/
theorem isDetectedBy_iff_pageToHomologyGr_eq
    (hZ : 𝓕.F (s + r) (n + 1) ⊓ (𝓕.F s n).map (K.d n (n + 1)).hom = ⊥)
    (c : 𝓕.homologyFiltration s n) (e : 𝓕.page r s n) :
    𝓕.IsDetectedBy r s n c e ↔ 𝓕.pageToHomologyGr hZ e = Submodule.Quotient.mk c := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ e
  -- An almost cycle of depth `r` is a cocycle, which represents a class detected by `e`.
  have hx : 𝓕.IsDetectedBy r s n (𝓕.toHomology s n
      (Submodule.inclusion (𝓕.almostCycles_le_filtrationCycles rfl hZ) x))
      (Submodule.Quotient.mk x) := isDetectedBy_toHomology r _
  rw [Submodule.mkQ_apply, hx.iff_sub_mem, pageToHomologyGr_mk, toHomologyGr_apply, eq_comm,
    Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, AddSubgroupClass.coe_sub]

end Detection

section Product

variable {K₁ K₂ K₀ : CochainComplex (ModuleCat.{v} R) ℕ}
  {𝓕₁ : SubmoduleFiltration K₁} {𝓕₂ : SubmoduleFiltration K₂} {𝓕₀ : SubmoduleFiltration K₀}
  (μ : ∀ p q n : ℕ, p + q = n → K₁.X p →ₗ[R] K₂.X q →ₗ[R] K₀.X n)
  (hμ : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂.X q),
    (K₀.d n (n + 1)).hom (μ p q n h a b) =
      μ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₂.d q (q + 1)).hom b))
  (hμF : ∀ (s t : ℤ) (p q n : ℕ) (h : p + q = n) {a : K₁.X p} {b : K₂.X q},
    a ∈ 𝓕₁.F s p → b ∈ 𝓕₂.F t q → μ p q n h a b ∈ 𝓕₀.F (s + t) n)

/-- **Detection is multiplicative**: if `c` is detected by `e` and `c'` by `e'`, the product of `c`
and `c'` in the cohomology is detected by the product of `e` and `e'` on page `r`. -/
theorem IsDetectedBy.product {r s t u : ℤ} (hu : s + t = u) {p q n : ℕ} (h : p + q = n)
    {c : K₁.homology p} {c' : K₂.homology q} {e : 𝓕₁.page r s p} {e' : 𝓕₂.page r t q}
    (hc : 𝓕₁.IsDetectedBy r s p c e) (hc' : 𝓕₂.IsDetectedBy r t q c' e') :
    𝓕₀.IsDetectedBy r u n (moduleCatHomologyMap₂ μ hμ p q n h c c')
      (pageProduct μ hμ hμF r s t u hu p q n h e e') := by
  obtain ⟨x, rfl, rfl⟩ := hc
  obtain ⟨y, rfl, rfl⟩ := hc'
  refine ⟨_, (moduleCatHomologyMap₂_toHomology μ hμ hμF hu.ge h x y).symm, ?_⟩
  rw [pageProduct_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))

end Product

end CochainComplex.SubmoduleFiltration
