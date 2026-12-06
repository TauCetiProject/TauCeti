/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.SubmoduleFiltration

/-!
# The pages of a filtration by submodules through almost cycles

Let `K` be an `ℕ`-indexed cochain complex of modules over a commutative ring `R` with a decreasing
filtration `F^s K`, `s ∈ ℤ`, by subcomplexes (`CochainComplex.SubmoduleFiltration`). This file
constructs every page of its spectral sequence from elements of `K`, following McCleary.

The **almost cycles** of filtration `s` and depth `r` in degree `n` are the elements of `F^s Kⁿ`
that are cycles up to an error of filtration `s + r`
(`CochainComplex.SubmoduleFiltration.almostCycles`):

`Z_r^{s,n} = {x ∈ F^s Kⁿ | dx ∈ F^{s+r} K^{n+1}}`,

and the **almost boundaries** are the boundaries of the almost cycles that land in filtration `s`
(`CochainComplex.SubmoduleFiltration.almostBoundaries`):

`B_r^{s,n} = d Z_r^{s-r,n-1} = F^s Kⁿ ∩ d(F^{s-r} K^{n-1})`.

Page `r` is the quotient (`CochainComplex.SubmoduleFiltration.page`)

`E_r^{s,n} = Z_r^{s,n} / (Z_{r-1}^{s+1,n} + B_{r-1}^{s,n})`,

and `d_r : E_r^{s,n} → E_r^{s+r,n+1}` is induced by the differential of `K`
(`CochainComplex.SubmoduleFiltration.pageD`), which is well defined because `d` sends
`Z_{r-1}^{s+1}` onto `B_{r-1}^{s+r}` and kills the boundaries. Then `d_r ∘ d_r = 0`
(`CochainComplex.SubmoduleFiltration.pageD_comp_pageD`), and the main theorem is that the next
page is the cohomology of the previous one (`CochainComplex.SubmoduleFiltration.pageSuccEquiv`):

`E_{r+1}^{s,n} ≅ ker (d_r : E_r^{s,n} → E_r^{s+r,n+1}) / im (d_r : E_r^{s-r,n-1} → E_r^{s,n})`,

sending the class of an almost cycle `x ∈ Z_{r+1}^{s,n}` to the class of `x` on page `r`. For
`r = 1` the quotient `Z_1^{s,n} / (Z_0^{s+1,n} + B_0^{s,n}) = Z_1^{s,n} / (F^{s+1} + d F^s)` is
the cohomology of the graded piece `F^s/F^{s+1}`, so the pages start with the first page
`E₁^{s,n} = Hⁿ(F^s K / F^{s+1} K)` (`CochainComplex.SubmoduleFiltration.firstPage`) of
`TauCeti.Algebra.Homology.SpectralSequence.Filtered.SubmoduleFiltration`
(`CochainComplex.SubmoduleFiltration.pageOneEquiv`). Every page is a quotient of explicit
elements of `K`, so that conditions on elements, such as the multiplicativity of a product, can be
checked on representatives; the products of
`TauCeti.Algebra.Homology.SpectralSequence.Filtered.Multiplicative` use this. These pages are not
compared here with those of `CochainComplex.spectralSequence`.

The construction applies to every integer `r`; for `r ≤ 0` the almost cycles are the whole
filtration (`CochainComplex.SubmoduleFiltration.almostCycles_eq_F_of_nonpos`).

## Main definitions

In the namespace `CochainComplex.SubmoduleFiltration`:

* `almostCycles`, `almostBoundaries`: the almost cycles `Z_r^{s,n}` and almost boundaries
  `B_r^{s,n}`.
* `page`: page `r` of the spectral sequence of the filtration.
* `pageD`: its differential `d_r`.
* `pageCycles`, `pageBoundaries`, `pageHomology`: the cohomology `ker d_r / im d_r` of page `r`.
* `pageSuccEquiv`: the isomorphism of page `r + 1` with the cohomology of page `r`.
* `pageOneEquiv`: the isomorphism of page `1` with `E₁ = H(F^s/F^{s+1})`.

## Main results

* `pageD_comp_pageD`: `d_r ∘ d_r = 0`.
* `pageSuccEquiv_mk`: the isomorphism of page `r + 1` with the cohomology of page `r` on
  representatives.
* `pageOneEquiv_mk`: the isomorphism of page `1` with `E₁` on representatives.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 58, Cambridge University Press, 2001, §2.2, proof of Theorem 2.6.
* J. P. May, *A primer on spectral sequences*: the spectral sequence of a filtered complex.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe u v

namespace CochainComplex

variable {R : Type u} [CommRing R]

namespace SubmoduleFiltration

variable {K : CochainComplex (ModuleCat.{v} R) ℕ} (𝓕 : SubmoduleFiltration K)

/-! ### Almost cycles and almost boundaries -/

section AlmostCycles

/-- The **almost cycles** `Z_r^{s,n} = {x ∈ F^s Kⁿ | dx ∈ F^{s+r} K^{n+1}}` of filtration `s` and
depth `r`. -/
def almostCycles (r s : ℤ) (n : ℕ) : Submodule R (K.X n) :=
  𝓕.F s n ⊓ (𝓕.F (s + r) (n + 1)).comap (K.d n (n + 1)).hom

theorem mem_almostCycles_iff {r s : ℤ} {n : ℕ} {x : K.X n} :
    x ∈ 𝓕.almostCycles r s n ↔ x ∈ 𝓕.F s n ∧ (K.d n (n + 1)).hom x ∈ 𝓕.F (s + r) (n + 1) :=
  Iff.rfl

theorem mem_F_of_mem_almostCycles {r s : ℤ} {n : ℕ} {x : K.X n} (hx : x ∈ 𝓕.almostCycles r s n) :
    x ∈ 𝓕.F s n :=
  hx.1

theorem d_mem_F_of_mem_almostCycles {r s : ℤ} {n : ℕ} {x : K.X n}
    (hx : x ∈ 𝓕.almostCycles r s n) : (K.d n (n + 1)).hom x ∈ 𝓕.F (s + r) (n + 1) :=
  hx.2

/-- The almost cycles decrease as the filtration and the bound on the error increase:
`Z_{r'}^{s'} ⊆ Z_r^s` for `s ≤ s'` and `s + r ≤ s' + r'`. -/
theorem almostCycles_le_almostCycles {r r' s s' : ℤ} (hs : s ≤ s') (hr : s + r ≤ s' + r')
    (n : ℕ) : 𝓕.almostCycles r' s' n ≤ 𝓕.almostCycles r s n :=
  fun _ hx ↦ 𝓕.mem_almostCycles_iff.2
    ⟨𝓕.antitone n hs (𝓕.mem_F_of_mem_almostCycles hx),
      𝓕.antitone (n + 1) hr (𝓕.d_mem_F_of_mem_almostCycles hx)⟩

/-- For `r ≤ 0` every element of `F^s Kⁿ` is an almost cycle of depth `r`, since `F^s K` is a
subcomplex. -/
theorem almostCycles_eq_F_of_nonpos {r : ℤ} (hr : r ≤ 0) (s : ℤ) (n : ℕ) :
    𝓕.almostCycles r s n = 𝓕.F s n :=
  le_antisymm inf_le_left fun _ hx ↦
    𝓕.mem_almostCycles_iff.2 ⟨hx, 𝓕.antitone (n + 1) (by omega) (𝓕.d_mem s n hx)⟩

/-- The differential of an almost cycle `x ∈ Z_r^{s,n}` is an almost cycle of any depth and of
every filtration `s' ≤ s + r`, its own differential being zero. -/
theorem d_mem_almostCycles {r r' s s' : ℤ} {n : ℕ} {x : K.X n}
    (hx : x ∈ 𝓕.almostCycles r s n) (hs : s' ≤ s + r) :
    (K.d n (n + 1)).hom x ∈ 𝓕.almostCycles r' s' (n + 1) := by
  refine 𝓕.mem_almostCycles_iff.2 ⟨𝓕.antitone (n + 1) hs (𝓕.d_mem_F_of_mem_almostCycles hx), ?_⟩
  rw [K.d_comp_d_apply n (n + 1) (n + 1 + 1) x]
  exact zero_mem _

/-- The **almost boundaries** `B_r^{s,n} = d Z_r^{s-r,n-1}`: the boundaries in `F^s Kⁿ` of
elements of `F^{s-r} K^{n-1}`. There are none in degree `0`. -/
def almostBoundaries (r s : ℤ) : ∀ n : ℕ, Submodule R (K.X n)
  | 0 => ⊥
  | n + 1 => (𝓕.almostCycles r (s - r) n).map (K.d n (n + 1)).hom

@[simp]
theorem almostBoundaries_zero (r s : ℤ) : 𝓕.almostBoundaries r s 0 = ⊥ :=
  (rfl)

theorem mem_almostBoundaries_succ_iff {r s : ℤ} {n : ℕ} {y : K.X (n + 1)} :
    y ∈ 𝓕.almostBoundaries r s (n + 1) ↔
      ∃ x ∈ 𝓕.almostCycles r (s - r) n, (K.d n (n + 1)).hom x = y :=
  Iff.rfl

/-- The differential of an almost cycle of filtration `s` and depth `r` is an almost boundary of
filtration `s + r` and depth `r`. -/
theorem d_mem_almostBoundaries {r s s' : ℤ} (hs : s + r = s') {n : ℕ} {x : K.X n}
    (hx : x ∈ 𝓕.almostCycles r s n) :
    (K.d n (n + 1)).hom x ∈ 𝓕.almostBoundaries r s' (n + 1) :=
  ⟨x, by rwa [show s' - r = s by omega], rfl⟩

/-- Almost boundaries are cycles. -/
theorem d_eq_zero_of_mem_almostBoundaries {r s : ℤ} {n : ℕ} {y : K.X n}
    (hy : y ∈ 𝓕.almostBoundaries r s n) : (K.d n (n + 1)).hom y = 0 := by
  cases n with
  | zero =>
    rw [almostBoundaries_zero, Submodule.mem_bot] at hy
    rw [hy, map_zero]
  | succ n =>
    obtain ⟨x, -, rfl⟩ := (𝓕.mem_almostBoundaries_succ_iff).1 hy
    exact K.d_comp_d_apply n (n + 1) (n + 1 + 1) x

/-- An almost boundary of filtration `s` lies in `F^s`. -/
theorem mem_F_of_mem_almostBoundaries {r s : ℤ} {n : ℕ} {y : K.X n}
    (hy : y ∈ 𝓕.almostBoundaries r s n) : y ∈ 𝓕.F s n := by
  cases n with
  | zero =>
    rw [almostBoundaries_zero, Submodule.mem_bot] at hy
    rw [hy]
    exact zero_mem _
  | succ n =>
    obtain ⟨x, hx, rfl⟩ := (𝓕.mem_almostBoundaries_succ_iff).1 hy
    simpa using 𝓕.d_mem_F_of_mem_almostCycles hx

/-- An almost boundary of filtration `s` is an almost cycle of filtration `s` and any depth. -/
theorem almostBoundaries_le_almostCycles (r r' s : ℤ) (n : ℕ) :
    𝓕.almostBoundaries r s n ≤ 𝓕.almostCycles r' s n := fun _ hy ↦
  𝓕.mem_almostCycles_iff.2 ⟨𝓕.mem_F_of_mem_almostBoundaries hy, by
    rw [𝓕.d_eq_zero_of_mem_almostBoundaries hy]
    exact zero_mem _⟩

end AlmostCycles

/-! ### The pages and their differentials -/

section Pages

/-- **Page `r`** `E_r^{s,n} = Z_r^{s,n} / (Z_{r-1}^{s+1,n} + B_{r-1}^{s,n})` of the spectral
sequence of the filtration, in filtration degree `s` and total degree `n`. -/
abbrev page (r s : ℤ) (n : ℕ) : Type v :=
  𝓕.almostCycles r s n ⧸
    (𝓕.almostCycles (r - 1) (s + 1) n ⊔ 𝓕.almostBoundaries (r - 1) s n).comap
      (𝓕.almostCycles r s n).subtype

/-- An almost cycle vanishes on page `r` exactly when it is the sum of an almost cycle of
filtration `s + 1` and depth `r - 1` and an almost boundary of depth `r - 1`. -/
theorem page_mk_eq_zero_iff {r s : ℤ} {n : ℕ} (x : 𝓕.almostCycles r s n) :
    (Submodule.Quotient.mk x : 𝓕.page r s n) = 0 ↔
      (x : K.X n) ∈ 𝓕.almostCycles (r - 1) (s + 1) n ⊔ 𝓕.almostBoundaries (r - 1) s n := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]

/-- The differential of `K` from the almost cycles of filtration `s` and depth `r` to those of
filtration `s' = s + r`. -/
def almostCyclesD (r s s' : ℤ) (hs : s + r = s') (n : ℕ) :
    𝓕.almostCycles r s n →ₗ[R] 𝓕.almostCycles r s' (n + 1) :=
  (K.d n (n + 1)).hom.restrict fun _ hx ↦ 𝓕.d_mem_almostCycles hx hs.ge

@[simp]
theorem coe_almostCyclesD_apply (r s s' : ℤ) (hs : s + r = s') (n : ℕ)
    (x : 𝓕.almostCycles r s n) :
    (𝓕.almostCyclesD r s s' hs n x : K.X (n + 1)) = (K.d n (n + 1)).hom x :=
  (rfl)

/-- **The differential** `d_r : E_r^{s,n} → E_r^{s',n+1}`, `s' = s + r`, induced by the
differential of `K` on almost cycles. -/
def pageD (r s s' : ℤ) (hs : s + r = s') (n : ℕ) : 𝓕.page r s n →ₗ[R] 𝓕.page r s' (n + 1) :=
  Submodule.mapQ _ _ (𝓕.almostCyclesD r s s' hs n) fun x hx ↦ by
    rw [Submodule.mem_comap, Submodule.coe_subtype] at hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
    -- `d x = d a + d b = d a`, the boundary of an almost cycle of filtration `s + 1`.
    rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.coe_subtype, coe_almostCyclesD_apply,
      ← hab, map_add, 𝓕.d_eq_zero_of_mem_almostBoundaries hb, add_zero]
    exact Submodule.mem_sup_right (𝓕.d_mem_almostBoundaries (by omega) ha)

@[simp]
theorem pageD_mk (r s s' : ℤ) (hs : s + r = s') (n : ℕ) (x : 𝓕.almostCycles r s n) :
    𝓕.pageD r s s' hs n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (𝓕.almostCyclesD r s s' hs n x) :=
  (rfl)

/-- The differentials compose to zero: `d_r ∘ d_r = 0`. -/
@[simp]
theorem pageD_comp_pageD (r s s' s'' : ℤ) (hs : s + r = s') (hs' : s' + r = s'') (n : ℕ) :
    𝓕.pageD r s' s'' hs' (n + 1) ∘ₗ 𝓕.pageD r s s' hs n = 0 := by
  ext x
  -- The class of `d (d x) = 0`.
  have : 𝓕.almostCyclesD r s' s'' hs' (n + 1) (𝓕.almostCyclesD r s s' hs n x) = 0 :=
    Subtype.ext (K.d_comp_d_apply n (n + 1) (n + 1 + 1) x)
  simp [this]

@[simp]
theorem pageD_pageD_apply (r s s' s'' : ℤ) (hs : s + r = s') (hs' : s' + r = s'') (n : ℕ)
    (x : 𝓕.page r s n) : 𝓕.pageD r s' s'' hs' (n + 1) (𝓕.pageD r s s' hs n x) = 0 :=
  LinearMap.congr_fun (𝓕.pageD_comp_pageD r s s' s'' hs hs' n) x

/-- The `d_r`-cycles of `E_r^{s,n}`: the kernel of `d_r : E_r^{s,n} → E_r^{s+r,n+1}`. -/
def pageCycles (r s : ℤ) (n : ℕ) : Submodule R (𝓕.page r s n) :=
  LinearMap.ker (𝓕.pageD r s (s + r) rfl n)

/-- The `d_r`-boundaries of `E_r^{s,n}`: the image of `d_r : E_r^{s-r,n-1} → E_r^{s,n}`, and `0`
in total degree `0`. -/
def pageBoundaries (r s : ℤ) : ∀ n : ℕ, Submodule R (𝓕.page r s n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (𝓕.pageD r (s - r) s (by omega) n)

theorem mem_pageCycles_iff {r s : ℤ} {n : ℕ} (x : 𝓕.page r s n) :
    x ∈ 𝓕.pageCycles r s n ↔ 𝓕.pageD r s (s + r) rfl n x = 0 :=
  Iff.rfl

theorem mem_pageBoundaries_succ_iff {r s : ℤ} {n : ℕ} (x : 𝓕.page r s (n + 1)) :
    x ∈ 𝓕.pageBoundaries r s (n + 1) ↔ ∃ w, 𝓕.pageD r (s - r) s (by omega) n w = x :=
  Iff.rfl

@[simp]
theorem pageBoundaries_zero (r s : ℤ) : 𝓕.pageBoundaries r s 0 = ⊥ :=
  (rfl)

theorem pageBoundaries_le_pageCycles (r s : ℤ) (n : ℕ) :
    𝓕.pageBoundaries r s n ≤ 𝓕.pageCycles r s n := by
  cases n with
  | zero => exact bot_le
  | succ n =>
    rintro _ ⟨w, rfl⟩
    exact 𝓕.pageD_pageD_apply r (s - r) s (s + r) (by omega) rfl n w

/-- The cohomology `ker d_r / im d_r` of page `r` at `(s, n)`. -/
abbrev pageHomology (r s : ℤ) (n : ℕ) : Type v :=
  𝓕.pageCycles r s n ⧸ (𝓕.pageBoundaries r s n).comap (𝓕.pageCycles r s n).subtype

end Pages

/-! ### The next page is the cohomology of the previous one -/

section Succ

/-- An almost cycle of depth `r + 1` is an almost cycle of depth `r`. -/
theorem almostCycles_succ_le (r s : ℤ) (n : ℕ) :
    𝓕.almostCycles (r + 1) s n ≤ 𝓕.almostCycles r s n :=
  𝓕.almostCycles_le_almostCycles le_rfl (by omega) n

/-- The class on page `r` of an almost cycle of depth `r + 1`, a `d_r`-cycle. -/
def toPageCycles (r s : ℤ) (n : ℕ) : 𝓕.almostCycles (r + 1) s n →ₗ[R] 𝓕.pageCycles r s n :=
  LinearMap.codRestrict (𝓕.pageCycles r s n)
    (Submodule.mkQ ((𝓕.almostCycles (r - 1) (s + 1) n ⊔ 𝓕.almostBoundaries (r - 1) s n).comap
      (𝓕.almostCycles r s n).subtype) ∘ₗ Submodule.inclusion (𝓕.almostCycles_succ_le r s n))
    fun x ↦ by
      -- `d x` lies in `F^{s+r+1}` and is a cycle, so it vanishes on page `r`.
      rw [mem_pageCycles_iff, LinearMap.comp_apply, Submodule.mkQ_apply, pageD_mk,
        page_mk_eq_zero_iff]
      exact Submodule.mem_sup_left (𝓕.d_mem_almostCycles x.property (by omega))

@[simp]
theorem coe_toPageCycles_apply (r s : ℤ) (n : ℕ) (x : 𝓕.almostCycles (r + 1) s n) :
    (𝓕.toPageCycles r s n x : 𝓕.page r s n) =
      Submodule.Quotient.mk (Submodule.inclusion (𝓕.almostCycles_succ_le r s n) x) :=
  (rfl)

/-- The class in the cohomology of page `r` of an almost cycle of depth `r + 1`. -/
def toPageHomology (r s : ℤ) (n : ℕ) : 𝓕.almostCycles (r + 1) s n →ₗ[R] 𝓕.pageHomology r s n :=
  Submodule.mkQ _ ∘ₗ 𝓕.toPageCycles r s n

theorem toPageHomology_apply (r s : ℤ) (n : ℕ) (x : 𝓕.almostCycles (r + 1) s n) :
    𝓕.toPageHomology r s n x = Submodule.Quotient.mk (𝓕.toPageCycles r s n x) :=
  (rfl)

/-- Every class of the cohomology of page `r` is represented by an almost cycle of depth
`r + 1`. -/
theorem toPageHomology_surjective (r s : ℤ) (n : ℕ) :
    Function.Surjective (𝓕.toPageHomology r s n) := by
  intro y
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ c
  -- `d x = a + d z` with `a` of filtration `s + r + 1` and `z ∈ Z_{r-1}^{s+1}`; then `x - z` is an
  -- almost cycle of depth `r + 1` with the same class on page `r`.
  rw [Submodule.mkQ_apply, mem_pageCycles_iff, pageD_mk, page_mk_eq_zero_iff,
    coe_almostCyclesD_apply] at hc
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hc
  obtain ⟨z, hz, rfl⟩ := (𝓕.mem_almostBoundaries_succ_iff).1 hb
  rw [show s + r - (r - 1) = s + 1 by omega] at hz
  have hxz : x - z ∈ 𝓕.almostCycles (r + 1) s n := by
    refine 𝓕.mem_almostCycles_iff.2 ⟨sub_mem (𝓕.mem_F_of_mem_almostCycles hx)
      (𝓕.antitone n (by omega) (𝓕.mem_F_of_mem_almostCycles hz)), ?_⟩
    rw [map_sub, ← hab, add_sub_cancel_right]
    exact 𝓕.antitone (n + 1) (by omega) (𝓕.mem_F_of_mem_almostCycles ha)
  refine ⟨⟨x - z, hxz⟩, ?_⟩
  rw [toPageHomology_apply, Submodule.mkQ_apply]
  congr 1
  refine Subtype.ext ((Submodule.Quotient.eq _).2 ?_)
  rw [Submodule.mem_comap, Submodule.coe_subtype, AddSubgroupClass.coe_sub,
    Submodule.coe_inclusion, sub_sub_cancel_left]
  exact Submodule.mem_sup_left (neg_mem hz)

/-- If `d w - x` vanishes on page `r` for an almost cycle `w` of depth `r` and an almost cycle `x`
of depth `r + 1`, then `x` vanishes on page `r + 1`: writing `d w - x = a + d z` with
`a ∈ Z_{r-1}^{s+1}`, `x = -a + d (w - z)` with `w - z` an almost cycle of depth `r` and
`-a ∈ Z_r^{s+1}`. -/
private lemma mem_sup_of_d_sub_mem_sup {r s : ℤ} {n : ℕ} {x : K.X (n + 1)} {w : K.X n}
    (hx : x ∈ 𝓕.almostCycles (r + 1) s (n + 1)) (hw' : w ∈ 𝓕.almostCycles r (s - r) n)
    (hw : (K.d n (n + 1)).hom w - x ∈
      𝓕.almostCycles (r - 1) (s + 1) (n + 1) ⊔ 𝓕.almostBoundaries (r - 1) s (n + 1)) :
    x ∈ 𝓕.almostCycles r (s + 1) (n + 1) ⊔ 𝓕.almostBoundaries r s (n + 1) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hw
  obtain ⟨z, hz, rfl⟩ := (𝓕.mem_almostBoundaries_succ_iff).1 hb
  rw [show s - (r - 1) = s - r + 1 by omega] at hz
  have hwz : w - z ∈ 𝓕.almostCycles r (s - r) n := by
    refine 𝓕.mem_almostCycles_iff.2 ⟨sub_mem (𝓕.mem_F_of_mem_almostCycles hw')
      (𝓕.antitone n (by omega) (𝓕.mem_F_of_mem_almostCycles hz)), ?_⟩
    rw [map_sub]
    exact sub_mem (𝓕.d_mem_F_of_mem_almostCycles hw')
      (𝓕.antitone (n + 1) (by omega) (𝓕.d_mem_F_of_mem_almostCycles hz))
  have hxa : x = -a + (K.d n (n + 1)).hom (w - z) := by
    rw [eq_sub_iff_add_eq] at hab
    rw [map_sub, ← hab]
    abel
  have hda : (K.d (n + 1) (n + 1 + 1)).hom (-a) = (K.d (n + 1) (n + 1 + 1)).hom x := by
    rw [hxa, map_add, K.d_comp_d_apply n (n + 1) (n + 1 + 1), add_zero]
  refine Submodule.mem_sup.2 ⟨-a, 𝓕.mem_almostCycles_iff.2
    ⟨neg_mem (𝓕.mem_F_of_mem_almostCycles ha), ?_⟩, _, ⟨w - z, hwz, rfl⟩, hxa.symm⟩
  rw [hda]
  exact 𝓕.antitone (n + 1 + 1) (by omega) (𝓕.d_mem_F_of_mem_almostCycles hx)

/-- An almost cycle of depth `r + 1` has zero class in the cohomology of page `r` exactly when it
vanishes on page `r + 1`, that is, when it lies in `Z_r^{s+1,n} + B_r^{s,n}`. -/
theorem toPageHomology_eq_zero_iff {r s : ℤ} {n : ℕ} (x : 𝓕.almostCycles (r + 1) s n) :
    𝓕.toPageHomology r s n x = 0 ↔
      (x : K.X n) ∈ 𝓕.almostCycles r (s + 1) n ⊔ 𝓕.almostBoundaries r s n := by
  rw [toPageHomology_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.coe_subtype, coe_toPageCycles_apply]
  obtain ⟨x, hx⟩ := x
  cases n with
  | zero =>
    -- In degree `0` there are no boundaries: `x` lies in `Z_{r-1}^{s+1}` and so in `Z_r^{s+1}`.
    rw [pageBoundaries_zero, Submodule.mem_bot, page_mk_eq_zero_iff, almostBoundaries_zero,
      sup_bot_eq, almostBoundaries_zero, sup_bot_eq, Submodule.coe_inclusion]
    refine ⟨fun h ↦ 𝓕.mem_almostCycles_iff.2 ⟨𝓕.mem_F_of_mem_almostCycles h,
      𝓕.antitone 1 (by omega) (𝓕.d_mem_F_of_mem_almostCycles hx)⟩,
      fun h ↦ 𝓕.almostCycles_le_almostCycles le_rfl (by omega) 0 h⟩
  | succ n =>
    rw [mem_pageBoundaries_succ_iff]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨⟨w, hw'⟩, rfl⟩ := Submodule.mkQ_surjective _ w
      rw [Submodule.mkQ_apply, pageD_mk, Submodule.Quotient.eq, Submodule.mem_comap,
        Submodule.coe_subtype, AddSubgroupClass.coe_sub, coe_almostCyclesD_apply,
        Submodule.coe_inclusion] at hw
      exact 𝓕.mem_sup_of_d_sub_mem_sup hx hw' hw
    · -- `x = a + d w` with `a ∈ Z_r^{s+1}` has the class of `d w` on page `r`.
      intro h
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h
      obtain ⟨w, hw, rfl⟩ := (𝓕.mem_almostBoundaries_succ_iff).1 hb
      refine ⟨Submodule.Quotient.mk ⟨w, hw⟩, ?_⟩
      rw [pageD_mk, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype,
        AddSubgroupClass.coe_sub, coe_almostCyclesD_apply, Submodule.coe_inclusion]
      rw [show (K.d n (n + 1)).hom w - x = -a by rw [← show a + _ = x from hab]; abel]
      exact Submodule.mem_sup_left (neg_mem
        (𝓕.almostCycles_le_almostCycles le_rfl (by omega) (n + 1) ha))

/-- **The next page is the cohomology of the previous one**: the class of an almost cycle of depth
`r + 1` on page `r` induces an isomorphism

`E_{r+1}^{s,n} ≅ ker (d_r : E_r^{s,n} → E_r^{s+r,n+1}) / im (d_r : E_r^{s-r,n-1} → E_r^{s,n})`. -/
def pageSuccEquiv (r s : ℤ) (n : ℕ) : 𝓕.page (r + 1) s n ≃ₗ[R] 𝓕.pageHomology r s n :=
  (Submodule.quotEquivOfEq _ _ (by
      ext x
      rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_ker,
        toPageHomology_eq_zero_iff, add_sub_cancel_right])).trans
    ((𝓕.toPageHomology r s n).quotKerEquivOfSurjective (𝓕.toPageHomology_surjective r s n))

/-- The isomorphism of page `r + 1` with the cohomology of page `r` sends the class of an almost
cycle of depth `r + 1` to the cohomology class of its class on page `r`. -/
@[simp]
theorem pageSuccEquiv_mk (r s : ℤ) (n : ℕ) (x : 𝓕.almostCycles (r + 1) s n) :
    𝓕.pageSuccEquiv r s n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (𝓕.toPageCycles r s n x) :=
  (rfl)

end Succ

/-! ### The first page -/

section FirstPage

/-- The image of an almost cycle of depth `1` in the graded piece `F^s/F^{s+1}`. -/
def toGr (s : ℤ) (n : ℕ) : 𝓕.almostCycles 1 s n →ₗ[R] (𝓕.gr s).X n :=
  Submodule.mkQ _ ∘ₗ Submodule.inclusion fun _ hx ↦ 𝓕.mem_F_of_mem_almostCycles hx

theorem toGr_apply (s : ℤ) (n : ℕ) (x : 𝓕.almostCycles 1 s n) :
    𝓕.toGr s n x = (Submodule.Quotient.mk ⟨x, 𝓕.mem_F_of_mem_almostCycles x.property⟩ :
      𝓕.QuotientX s (s + 1) n) :=
  (rfl)

/-- The image of an almost cycle of depth `1` in `F^s/F^{s+1}` is a cycle. -/
theorem d_toGr (s : ℤ) (n : ℕ) (x : 𝓕.almostCycles 1 s n) :
    (𝓕.gr s).d n (n + 1) (𝓕.toGr s n x) = 0 := by
  have : ((𝓕.gr s).d n (n + 1)).hom (𝓕.toGr s n x) = 0 := by
    rw [toGr_apply, quotient_d_mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, coe_restrictD_apply]
    exact 𝓕.d_mem_F_of_mem_almostCycles x.property
  exact this

/-- The cohomology class in `Hⁿ(F^s/F^{s+1})` of the image of an almost cycle of depth `1`. -/
def toFirstPage (s : ℤ) (n : ℕ) : 𝓕.almostCycles 1 s n →ₗ[R] 𝓕.firstPage s n :=
  (𝓕.gr s).moduleCatHomologyClass (CochainComplex.next ℕ n) (𝓕.toGr s n) (𝓕.d_toGr s n)

theorem toFirstPage_apply (s : ℤ) (n : ℕ) (x : 𝓕.almostCycles 1 s n) :
    𝓕.toFirstPage s n x = (𝓕.gr s).homologyπ n
      ((𝓕.gr s).moduleCatCyclesMk (𝓕.toGr s n x) (n + 1) (CochainComplex.next ℕ n)
        (𝓕.d_toGr s n x)) :=
  (𝓕.gr s).moduleCatHomologyClass_apply _ _ _ x

theorem toFirstPage_surjective (s : ℤ) (n : ℕ) : Function.Surjective (𝓕.toFirstPage s n) := by
  refine (𝓕.gr s).moduleCatHomologyClass_surjective _ _ _ fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  -- A cycle of `F^s/F^{s+1}` is the image of `x ∈ F^s` with `dx ∈ F^{s+1}`.
  have hy : ((𝓕.gr s).d n (n + 1)).hom (Submodule.Quotient.mk x : 𝓕.QuotientX s (s + 1) n) = 0 :=
    hy
  rw [quotient_d_mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
    coe_restrictD_apply] at hy
  exact ⟨⟨x, 𝓕.mem_almostCycles_iff.2 ⟨x.property, hy⟩⟩, rfl⟩

/-- An almost cycle of depth `1` has zero class in `Hⁿ(F^s/F^{s+1})` exactly when it vanishes on
page `1`, that is, when it lies in `F^{s+1} + d F^s`. -/
theorem toFirstPage_eq_zero_iff {s : ℤ} {n : ℕ} (x : 𝓕.almostCycles 1 s n) :
    𝓕.toFirstPage s n x = 0 ↔
      (x : K.X n) ∈ 𝓕.almostCycles 0 (s + 1) n ⊔ 𝓕.almostBoundaries 0 s n := by
  have hx : 𝓕.toGr s n x = 0 ↔ (x : K.X n) ∈ 𝓕.F (s + 1) n := by
    rw [toGr_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
  rw [𝓕.almostCycles_eq_F_of_nonpos le_rfl]
  cases n with
  | zero =>
    -- No differential enters degree `0`: `x` must vanish in `F^s/F^{s+1}`.
    rw [toFirstPage, (𝓕.gr s).moduleCatHomologyClass_eq_zero_iff _ _ _ CochainComplex.prev_nat_zero,
      almostBoundaries_zero, sup_bot_eq, ← hx]
    have hd (y : (𝓕.gr s).X 0) : (𝓕.gr s).d 0 0 y = 0 := by
      rw [(𝓕.gr s).shape 0 0 (by simp)]
      rfl
    simp only [hd, exists_const]
    exact eq_comm
  | succ n =>
    rw [toFirstPage, (𝓕.gr s).moduleCatHomologyClass_eq_zero_iff _ _ _
      (CochainComplex.prev_nat_succ n)]
    constructor
    · -- `x - d w ∈ F^{s+1}` for some `w ∈ F^s`.
      rintro ⟨y, hy⟩
      obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ y
      have hy : ((𝓕.gr s).d n (n + 1)).hom (Submodule.Quotient.mk w : 𝓕.QuotientX s (s + 1) n) =
          𝓕.toGr s (n + 1) x := hy
      rw [quotient_d_mk, toGr_apply, Submodule.Quotient.eq, Submodule.mem_comap,
        Submodule.coe_subtype, AddSubgroupClass.coe_sub, coe_restrictD_apply] at hy
      refine Submodule.mem_sup.2 ⟨_, neg_mem hy, _, ⟨w, ?_, rfl⟩, by simp⟩
      rw [sub_zero, 𝓕.almostCycles_eq_F_of_nonpos le_rfl]
      exact w.property
    · intro h
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h
      obtain ⟨w, hw, rfl⟩ := (𝓕.mem_almostBoundaries_succ_iff).1 hb
      rw [sub_zero, 𝓕.almostCycles_eq_F_of_nonpos le_rfl] at hw
      refine ⟨Submodule.Quotient.mk ⟨w, hw⟩, ?_⟩
      have : ((𝓕.gr s).d n (n + 1)).hom (Submodule.Quotient.mk ⟨w, hw⟩ :
          𝓕.QuotientX s (s + 1) n) = 𝓕.toGr s (n + 1) x := by
        rw [quotient_d_mk, toGr_apply, Submodule.Quotient.eq, Submodule.mem_comap,
          Submodule.coe_subtype, AddSubgroupClass.coe_sub, coe_restrictD_apply, ← hab,
          sub_add_cancel_right]
        exact neg_mem ha
      exact this

/-- **The first page** is the cohomology of the graded pieces: the image in `F^s/F^{s+1}` of an
almost cycle of depth `1` induces an isomorphism `E₁^{s,n} ≅ Hⁿ(F^s K / F^{s+1} K)`. -/
def pageOneEquiv (s : ℤ) (n : ℕ) : 𝓕.page 1 s n ≃ₗ[R] 𝓕.firstPage s n :=
  (Submodule.quotEquivOfEq _ _ (by
      ext x
      rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_ker, toFirstPage_eq_zero_iff,
        sub_self])).trans
    ((𝓕.toFirstPage s n).quotKerEquivOfSurjective (𝓕.toFirstPage_surjective s n))

/-- The isomorphism of page `1` with `Hⁿ(F^s/F^{s+1})` sends the class of an almost cycle of
depth `1` to the cohomology class of its image in `F^s/F^{s+1}`. -/
@[simp]
theorem pageOneEquiv_mk (s : ℤ) (n : ℕ) (x : 𝓕.almostCycles 1 s n) :
    𝓕.pageOneEquiv s n (Submodule.Quotient.mk x) = 𝓕.toFirstPage s n x :=
  (rfl)

end FirstPage

end SubmoduleFiltration

end CochainComplex
