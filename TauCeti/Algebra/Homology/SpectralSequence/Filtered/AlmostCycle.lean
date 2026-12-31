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
`TauCeti.Algebra.Homology.SpectralSequence.Filtered.Multiplicative` use this. Their objects are
identified with those of the spectral sequence of the filtration in the sense of
`CochainComplex.spectralSequence` in
`TauCeti.Algebra.Homology.SpectralSequence.Filtered.AlmostCycle.Comparison`.

The construction applies to every integer `r`; for `r ≤ 0` the almost cycles are the whole
filtration (`CochainComplex.SubmoduleFiltration.almostCycles_eq_F_of_nonpos`).

The pages are functorial. A chain map `f : K ⟶ L` sending `F^s K` into the filtration `G^s L` of a
second filtered complex for every `s` sends almost cycles to almost cycles and almost boundaries to
almost boundaries, so it induces maps `E_r^{s,n}(F) → E_r^{s,n}(G)` on every page
(`CochainComplex.SubmoduleFiltration.pageMap`), compatibly with identities and composites. These
maps commute with `d_r` (`CochainComplex.SubmoduleFiltration.pageD_pageMap`); under `pageSuccEquiv`
the map of pages `r + 1` is the map induced on the cohomology of pages `r`
(`CochainComplex.SubmoduleFiltration.pageSuccEquiv_pageMap`), and under `pageOneEquiv` the map of
pages `1` is the map induced on the cohomology of the graded pieces
(`CochainComplex.SubmoduleFiltration.pageOneEquiv_pageMap`).

## Main definitions

In the namespace `CochainComplex.SubmoduleFiltration`:

* `almostCycles`, `almostBoundaries`: the almost cycles `Z_r^{s,n}` and almost boundaries
  `B_r^{s,n}`.
* `page`: page `r` of the spectral sequence of the filtration.
* `pageD`: its differential `d_r`.
* `pageHomology`: the cohomology `ker d_r / im d_r` of page `r`, an instance of
  `TauCeti.BigradedDifferential.homology`.
* `pageSuccEquiv`: the isomorphism of page `r + 1` with the cohomology of page `r`.
* `toQuotientHomology`: the class in `Hⁿ(F^a/F^b)` of an almost cycle `x ∈ Z_r^{s,n}`, for
  `a ≤ s` and `b ≤ s + r`; for `a = s - r + 1` and `b = s + 1` it vanishes exactly when `x`
  vanishes on page `r` (`toQuotientHomology_eq_zero_iff_mem_sup`).
* `pageOneEquiv`: the isomorphism of page `1` with `E₁ = H(F^s/F^{s+1})`.
* `pageMap`: the map of pages `r` induced by a filtered map.

## Main results

* `subsingleton_page_of_F_le`: every page vanishes where the associated graded piece is zero.
  In particular this holds if the current stage is zero (`subsingleton_page_of_F_eq_bot`) or
  the next stage is the whole module (`subsingleton_page_of_F_succ_eq_top`).
* `CochainComplex.SubmoduleFiltration.homologyMap_mapQuotient_toQuotientHomology`: the map
  `Hⁿ(F^a/F^b) → Hⁿ(G^a/G^b)` sends the class of an almost cycle to the class of its image.

* `pageD_comp_pageD`: `d_r ∘ d_r = 0`.
* `pageSuccEquiv_mk`: the isomorphism of page `r + 1` with the cohomology of page `r` on
  representatives.
* `pageOneEquiv_mk`: the isomorphism of page `1` with `E₁` on representatives.
* `δ_toQuotientHomology`: for `a ≤ b ≤ c`, the connecting map `Hⁿ(F^a/F^b) → Hⁿ⁺¹(F^b/F^c)`
  sends the class of an almost cycle `x` to the class of `dx`.
* `pageD_pageMap`, `pageSuccEquiv_pageMap`, `pageOneEquiv_pageMap`: the maps of pages of a
  filtered map commute with `d_r`, with `pageSuccEquiv` and with `pageOneEquiv`.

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

/-- Two almost cycles have the same class on page `r` exactly when their difference is the sum of
an almost cycle of filtration `s + 1` and depth `r - 1` and an almost boundary of depth `r - 1`. -/
theorem page_mk_eq_mk_iff {r s : ℤ} {n : ℕ} (x y : 𝓕.almostCycles r s n) :
    (Submodule.Quotient.mk x : 𝓕.page r s n) = Submodule.Quotient.mk y ↔
      (x : K.X n) - y ∈ 𝓕.almostCycles (r - 1) (s + 1) n ⊔ 𝓕.almostBoundaries (r - 1) s n := by
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype,
    AddSubgroupClass.coe_sub]

/-- Every page vanishes where the associated graded piece is zero. -/
theorem subsingleton_page_of_F_le {s : ℤ} {n : ℕ} (h : 𝓕.F s n ≤ 𝓕.F (s + 1) n) (r : ℤ) :
    Subsingleton (𝓕.page r s n) :=
  Submodule.Quotient.subsingleton_iff.2 <| top_unique fun x _ ↦
    Submodule.mem_sup_left <| 𝓕.mem_almostCycles_iff.2
      ⟨h (𝓕.mem_F_of_mem_almostCycles x.property), by
        rw [show s + 1 + (r - 1) = s + r by omega]
        exact 𝓕.d_mem_F_of_mem_almostCycles x.property⟩

/-- Every page vanishes at `(s, n)` when `F^s Kⁿ = 0`. -/
theorem subsingleton_page_of_F_eq_bot {s : ℤ} {n : ℕ} (h : 𝓕.F s n = ⊥) (r : ℤ) :
    Subsingleton (𝓕.page r s n) :=
  𝓕.subsingleton_page_of_F_le (by rw [h]; exact bot_le) r

/-- Every page vanishes at `(s, n)` when `F^{s+1} Kⁿ = Kⁿ`. -/
theorem subsingleton_page_of_F_succ_eq_top {s : ℤ} {n : ℕ} (h : 𝓕.F (s + 1) n = ⊤) (r : ℤ) :
    Subsingleton (𝓕.page r s n) :=
  𝓕.subsingleton_page_of_F_le (by rw [h]; exact le_top) r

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

/-- The cohomology `ker d_r / im d_r` of page `r` at `(s, n)`. -/
abbrev pageHomology (r s : ℤ) (n : ℕ) : Type v :=
  TauCeti.BigradedDifferential.homology (𝓕.pageD r) s n

end Pages

/-! ### The next page is the cohomology of the previous one -/

section Succ

/-- An almost cycle of depth `r + 1` is an almost cycle of depth `r`. -/
theorem almostCycles_succ_le (r s : ℤ) (n : ℕ) :
    𝓕.almostCycles (r + 1) s n ≤ 𝓕.almostCycles r s n :=
  𝓕.almostCycles_le_almostCycles le_rfl (by omega) n

/-- The class on page `r` of an almost cycle of depth `r + 1`, a `d_r`-cycle. -/
def toPageCycles (r s : ℤ) (n : ℕ) :
    𝓕.almostCycles (r + 1) s n →ₗ[R] TauCeti.BigradedDifferential.cycles (𝓕.pageD r) s n :=
  LinearMap.codRestrict (TauCeti.BigradedDifferential.cycles (𝓕.pageD r) s n)
    (Submodule.mkQ ((𝓕.almostCycles (r - 1) (s + 1) n ⊔ 𝓕.almostBoundaries (r - 1) s n).comap
      (𝓕.almostCycles r s n).subtype) ∘ₗ Submodule.inclusion (𝓕.almostCycles_succ_le r s n))
    fun x ↦ by
      -- `d x` lies in `F^{s+r+1}` and is a cycle, so it vanishes on page `r`.
      rw [TauCeti.BigradedDifferential.mem_cycles_iff, LinearMap.comp_apply, Submodule.mkQ_apply,
        pageD_mk, page_mk_eq_zero_iff]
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
  rw [Submodule.mkQ_apply, TauCeti.BigradedDifferential.mem_cycles_iff, pageD_mk,
    page_mk_eq_zero_iff, coe_almostCyclesD_apply] at hc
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
  refine Subtype.ext ((𝓕.page_mk_eq_mk_iff _ _).2 ?_)
  rw [Submodule.coe_inclusion, sub_sub_cancel_left]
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
    rw [TauCeti.BigradedDifferential.boundaries_zero, Submodule.mem_bot, page_mk_eq_zero_iff,
      almostBoundaries_zero, sup_bot_eq, almostBoundaries_zero, sup_bot_eq, Submodule.coe_inclusion]
    refine ⟨fun h ↦ 𝓕.mem_almostCycles_iff.2 ⟨𝓕.mem_F_of_mem_almostCycles h,
      𝓕.antitone 1 (by omega) (𝓕.d_mem_F_of_mem_almostCycles hx)⟩,
      fun h ↦ 𝓕.almostCycles_le_almostCycles le_rfl (by omega) 0 h⟩
  | succ n =>
    rw [TauCeti.BigradedDifferential.mem_boundaries_succ_iff]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨⟨w, hw'⟩, rfl⟩ := Submodule.mkQ_surjective _ w
      rw [Submodule.mkQ_apply, pageD_mk, page_mk_eq_mk_iff, coe_almostCyclesD_apply,
        Submodule.coe_inclusion] at hw
      exact 𝓕.mem_sup_of_d_sub_mem_sup hx hw' hw
    · -- `x = a + d w` with `a ∈ Z_r^{s+1}` has the class of `d w` on page `r`.
      intro h
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h
      obtain ⟨w, hw, rfl⟩ := (𝓕.mem_almostBoundaries_succ_iff).1 hb
      refine ⟨Submodule.Quotient.mk ⟨w, hw⟩, ?_⟩
      rw [pageD_mk, page_mk_eq_mk_iff, coe_almostCyclesD_apply, Submodule.coe_inclusion]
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

/-! ### The class of an almost cycle in the cohomology of a quotient complex -/

section QuotientHomology

variable {r s : ℤ}

/-- The class in `Hⁿ(F^a/F^b)` of an almost cycle of filtration `s` and depth `r`, for `a ≤ s` and
`b ≤ s + r`. -/
def toQuotientHomology (a b : ℤ) (ha : a ≤ s) (hb : b ≤ s + r) (n : ℕ) :
    𝓕.almostCycles r s n →ₗ[R] (𝓕.quotient a b).homology n :=
  𝓕.quotientHomologyClass (fun _ hx ↦ 𝓕.antitone n ha (𝓕.mem_F_of_mem_almostCycles hx))
    fun _ hx ↦ 𝓕.antitone (n + 1) hb (𝓕.d_mem_F_of_mem_almostCycles hx)

/-- The class of an almost cycle in `Hⁿ(F^a/F^b)` is its class as an element of `F^a` whose
differential lies in `F^b`. -/
theorem toQuotientHomology_eq_quotientHomologyClass (a b : ℤ) (ha : a ≤ s) (hb : b ≤ s + r)
    (n : ℕ) :
    𝓕.toQuotientHomology a b ha hb n =
      𝓕.quotientHomologyClass (fun _ hx ↦ 𝓕.antitone n ha (𝓕.mem_F_of_mem_almostCycles hx))
        fun _ hx ↦ 𝓕.antitone (n + 1) hb (𝓕.d_mem_F_of_mem_almostCycles hx) :=
  (rfl)

/-- Every class of `Hⁿ(F^s/F^{s+r})` is the class of an almost cycle of depth `r`. -/
theorem toQuotientHomology_surjective (a b : ℤ) (ha : a = s) (hb : b = s + r) (n : ℕ) :
    Function.Surjective (𝓕.toQuotientHomology a b ha.le hb.le n) := by
  subst a b
  rw [toQuotientHomology_eq_quotientHomologyClass]
  exact 𝓕.quotientHomologyClass_surjective _ _ fun x hx hdx ↦
    𝓕.mem_almostCycles_iff.2 ⟨hx, hdx⟩

/-- The map `Hⁿ(F^a/F^b) → Hⁿ(F^c/F^d)` induced by the inclusions sends the class of an almost
cycle to its class. -/
theorem homologyMap_quotientMap_toQuotientHomology {a b c d : ℤ} (hca : c ≤ a) (hdb : d ≤ b)
    (ha : a ≤ s) (hb : b ≤ s + r) (n : ℕ) (x : 𝓕.almostCycles r s n) :
    homologyMap (𝓕.quotientMap hca hdb) n (𝓕.toQuotientHomology a b ha hb n x) =
      𝓕.toQuotientHomology c d (hca.trans ha) (hdb.trans hb) n x := by
  rw [toQuotientHomology_eq_quotientHomologyClass, toQuotientHomology_eq_quotientHomologyClass,
    homologyMap_quotientMap_quotientHomologyClass _ _ _ _ _ _ _ le_rfl]
  exact congrArg _ (Subtype.ext (Submodule.coe_inclusion le_rfl x))

/-- The class in `Hⁿ(F^a/F^b)` of an almost cycle does not depend on the depth at which it is
considered. -/
theorem toQuotientHomology_inclusion {r' : ℤ} {n : ℕ}
    (h : 𝓕.almostCycles r' s n ≤ 𝓕.almostCycles r s n) (a b : ℤ) (ha : a ≤ s) (hb : b ≤ s + r)
    (hb' : b ≤ s + r') (x : 𝓕.almostCycles r' s n) :
    𝓕.toQuotientHomology a b ha hb n (Submodule.inclusion h x) =
      𝓕.toQuotientHomology a b ha hb' n x := by
  rw [toQuotientHomology_eq_quotientHomologyClass, toQuotientHomology_eq_quotientHomologyClass,
    quotientHomologyClass_apply, quotientHomologyClass_apply]
  congr 2
  rw [toQuotientX_apply, toQuotientX_apply]
  exact congrArg _ (Subtype.ext (Submodule.coe_inclusion h x))

/-- **The connecting map on almost cycles.** For `a ≤ b ≤ c`, the connecting map
`Hⁿ(F^a/F^b) → Hⁿ⁺¹(F^b/F^c)` of the short exact sequence `F^b/F^c ⟶ F^a/F^c ⟶ F^a/F^b` sends the
class of an almost cycle `x` of filtration `s` and depth `r` to the class of `dx`, an almost cycle
of filtration `s' = s + r`. -/
theorem δ_toQuotientHomology {s' : ℤ} (hs : s + r = s') {a b c : ℤ} (hab : a ≤ b)
    (hbc : b ≤ c) (ha : a ≤ s) (hb : b ≤ s') (hc : c ≤ s' + r) (n : ℕ)
    (x : 𝓕.almostCycles r s n) :
    ((𝓕.shortExact a b b c hab rfl hbc).δ n (n + 1) rfl).hom
        (𝓕.toQuotientHomology a b ha (hb.trans hs.ge) n x) =
      𝓕.toQuotientHomology b c hb hc (n + 1) (𝓕.almostCyclesD r s s' hs n x) := by
  rw [toQuotientHomology_eq_quotientHomologyClass, quotientHomologyClass_apply,
    toQuotientHomology_eq_quotientHomologyClass, quotientHomologyClass_apply]
  -- Lift the class of `x` in `F^a/F^b` to the class of `x` in `F^a/F^c`, whose differential is the
  -- image of the class of `dx` in `F^b/F^c`.
  refine (𝓕.shortExact a b b c hab rfl hbc).moduleCat_δ_homologyπ n (n + 1) rfl _
    (Submodule.Quotient.mk ⟨x, 𝓕.antitone n ha (𝓕.mem_F_of_mem_almostCycles x.property)⟩) ?_ _ ?_
  · rw [iCycles_moduleCatCyclesMk, toQuotientX_apply, quotientMap_f_mk]
    exact congrArg _ (Subtype.ext (Submodule.coe_inclusion _ _))
  · rw [iCycles_moduleCatCyclesMk, toQuotientX_apply, quotientMap_f_mk, quotient_d_mk]
    exact congrArg _ (Subtype.ext (by
      rw [Submodule.coe_inclusion, coe_almostCyclesD_apply, coe_restrictD_apply]))

/-- The class in `Hⁿ(F^{s-r+1}/F^{s+1})` of an almost cycle of filtration `s` and depth `r` vanishes
exactly when the almost cycle vanishes on page `r`. -/
theorem toQuotientHomology_eq_zero_iff_mem_sup (hr : 1 ≤ r) (c d : ℤ) (hc : c = s - r + 1)
    (hd : d = s + 1) {n : ℕ} (x : 𝓕.almostCycles r s n) :
    𝓕.toQuotientHomology c d (by omega) (by omega) n x = 0 ↔
      (x : K.X n) ∈ 𝓕.almostCycles (r - 1) (s + 1) n ⊔ 𝓕.almostBoundaries (r - 1) s n := by
  subst c d
  cases n with
  | zero =>
    rw [toQuotientHomology_eq_quotientHomologyClass, quotientHomologyClass_eq_zero_iff_mem_F,
      almostBoundaries_zero, sup_bot_eq]
    exact ⟨fun h ↦ 𝓕.mem_almostCycles_iff.2 ⟨h, 𝓕.antitone 1 (by omega)
      (𝓕.d_mem_F_of_mem_almostCycles x.property)⟩, 𝓕.mem_F_of_mem_almostCycles⟩
  | succ m =>
    rw [toQuotientHomology_eq_quotientHomologyClass,
      quotientHomologyClass_eq_zero_iff_exists_sub_d_mem]
    constructor
    · -- `x = (x - dw) + dw`, with `x - dw ∈ Z_{r-1}^{s+1}` and `w ∈ Z_{r-1}^{s-r+1}`.
      rintro ⟨w, hw, hxw⟩
      have hdw : (K.d m (m + 1)).hom w ∈ 𝓕.F s (m + 1) := by
        rw [← sub_sub_cancel (x : K.X (m + 1)) ((K.d m (m + 1)).hom w)]
        exact sub_mem (𝓕.mem_F_of_mem_almostCycles x.property) (𝓕.antitone (m + 1) (by omega) hxw)
      refine Submodule.mem_sup.2 ⟨_, 𝓕.mem_almostCycles_iff.2 ⟨hxw, ?_⟩, _,
        (𝓕.mem_almostBoundaries_succ_iff).2 ⟨w, 𝓕.mem_almostCycles_iff.2
          ⟨by rwa [show s - (r - 1) = s - r + 1 by omega], ?_⟩, rfl⟩, sub_add_cancel _ _⟩
      · rw [map_sub, K.d_comp_d_apply m (m + 1) (m + 1 + 1), sub_zero,
          show s + 1 + (r - 1) = s + r by omega]
        exact 𝓕.d_mem_F_of_mem_almostCycles x.property
      · rwa [show s - (r - 1) + (r - 1) = s by omega]
    · -- `x = a + dw` with `a ∈ F^{s+1}` and `w ∈ F^{s-r+1}`.
      intro h
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h
      obtain ⟨w, hw, rfl⟩ := (𝓕.mem_almostBoundaries_succ_iff).1 hb
      refine ⟨w, by simpa [show s - (r - 1) = s - r + 1 by omega] using
        𝓕.mem_F_of_mem_almostCycles hw, ?_⟩
      rw [← hab, add_sub_cancel_right]
      exact 𝓕.mem_F_of_mem_almostCycles ha

end QuotientHomology

/-! ### The first page -/

section FirstPage

/-- The image of an almost cycle of depth `1` in the graded piece `F^s/F^{s+1}`. -/
def toGr (s : ℤ) (n : ℕ) : 𝓕.almostCycles 1 s n →ₗ[R] (𝓕.gr s).X n :=
  𝓕.toQuotientX (b := s + 1) fun _ hx ↦ 𝓕.mem_F_of_mem_almostCycles hx

theorem toGr_apply (s : ℤ) (n : ℕ) (x : 𝓕.almostCycles 1 s n) :
    𝓕.toGr s n x = (Submodule.Quotient.mk ⟨x, 𝓕.mem_F_of_mem_almostCycles x.property⟩ :
      𝓕.QuotientX s (s + 1) n) :=
  𝓕.toQuotientX_apply _ x

/-- The image of an almost cycle of depth `1` in `F^s/F^{s+1}` is a cycle. -/
theorem d_toGr (s : ℤ) (n : ℕ) (x : 𝓕.almostCycles 1 s n) :
    (𝓕.gr s).d n (n + 1) (𝓕.toGr s n x) = 0 :=
  𝓕.d_toQuotientX _ (fun _ hx ↦ 𝓕.d_mem_F_of_mem_almostCycles hx) x

/-- The cohomology class in `Hⁿ(F^s/F^{s+1})` of the image of an almost cycle of depth `1`. -/
def toFirstPage (s : ℤ) (n : ℕ) : 𝓕.almostCycles 1 s n →ₗ[R] 𝓕.firstPage s n :=
  𝓕.quotientHomologyClass (fun _ hx ↦ 𝓕.mem_F_of_mem_almostCycles hx)
    fun _ hx ↦ 𝓕.d_mem_F_of_mem_almostCycles hx

theorem toFirstPage_apply (s : ℤ) (n : ℕ) (x : 𝓕.almostCycles 1 s n) :
    𝓕.toFirstPage s n x = (𝓕.gr s).homologyπ n
      ((𝓕.gr s).moduleCatCyclesMk (𝓕.toGr s n x) (n + 1) (CochainComplex.next ℕ n)
        (𝓕.d_toGr s n x)) :=
  𝓕.quotientHomologyClass_apply _ _ x

/-- The class of an almost cycle of depth `1` on the first page is its class in
`Hⁿ(F^s/F^{s+1})` as an almost cycle, the case `r = 1`, `a = s`, `b = s + 1` of
`toQuotientHomology`. -/
theorem toFirstPage_eq_toQuotientHomology (s : ℤ) (n : ℕ) :
    𝓕.toFirstPage s n = 𝓕.toQuotientHomology s (s + 1) le_rfl le_rfl n :=
  (rfl)

theorem toFirstPage_surjective (s : ℤ) (n : ℕ) : Function.Surjective (𝓕.toFirstPage s n) :=
  𝓕.quotientHomologyClass_surjective _ _ fun _ hx hdx ↦ 𝓕.mem_almostCycles_iff.2 ⟨hx, hdx⟩

/-- An almost cycle of depth `1` has zero class in `Hⁿ(F^s/F^{s+1})` exactly when it vanishes on
page `1`, that is, when it lies in `F^{s+1} + d F^s`. -/
theorem toFirstPage_eq_zero_iff {s : ℤ} {n : ℕ} (x : 𝓕.almostCycles 1 s n) :
    𝓕.toFirstPage s n x = 0 ↔
      (x : K.X n) ∈ 𝓕.almostCycles 0 (s + 1) n ⊔ 𝓕.almostBoundaries 0 s n := by
  -- The case `r = 1` of `toQuotientHomology_eq_zero_iff_mem_sup`, where `s - 1 + 1 = s`.
  rw [toFirstPage_eq_toQuotientHomology,
    𝓕.toQuotientHomology_eq_zero_iff_mem_sup le_rfl s (s + 1) (by omega) rfl x, sub_self]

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

/-! ### Maps of filtered complexes -/

section Map

variable {K L M : CochainComplex (ModuleCat.{v} R) ℕ} {𝓕 : SubmoduleFiltration K}
  {𝓖 : SubmoduleFiltration L} {𝓗 : SubmoduleFiltration M} (f : K ⟶ L)
  (hf : ∀ (s : ℤ) (n : ℕ) {x : K.X n}, x ∈ 𝓕.F s n → (f.f n).hom x ∈ 𝓖.F s n)

include hf in
/-- A filtered map sends almost cycles to almost cycles. -/
theorem map_mem_almostCycles {r s : ℤ} {n : ℕ} {x : K.X n} (hx : x ∈ 𝓕.almostCycles r s n) :
    (f.f n).hom x ∈ 𝓖.almostCycles r s n :=
  𝓖.mem_almostCycles_iff.2 ⟨hf s n (𝓕.mem_F_of_mem_almostCycles hx), by
    rw [Hom.comm_apply]
    exact hf (s + r) (n + 1) (𝓕.d_mem_F_of_mem_almostCycles hx)⟩

include hf in
/-- A filtered map sends almost boundaries to almost boundaries. -/
theorem map_mem_almostBoundaries {r s : ℤ} {n : ℕ} {y : K.X n}
    (hy : y ∈ 𝓕.almostBoundaries r s n) : (f.f n).hom y ∈ 𝓖.almostBoundaries r s n := by
  cases n with
  | zero =>
    rw [almostBoundaries_zero, Submodule.mem_bot] at hy
    rw [hy, map_zero]
    exact zero_mem _
  | succ n =>
    obtain ⟨x, hx, rfl⟩ := (𝓕.mem_almostBoundaries_succ_iff).1 hy
    exact (𝓖.mem_almostBoundaries_succ_iff).2
      ⟨(f.f n).hom x, map_mem_almostCycles f hf hx, Hom.comm_apply f n (n + 1) x⟩

/-- The map of almost cycles `Z_r^{s,n}(F) → Z_r^{s,n}(G)` of a filtered map. -/
def almostCyclesMap (r s : ℤ) (n : ℕ) : 𝓕.almostCycles r s n →ₗ[R] 𝓖.almostCycles r s n :=
  (f.f n).hom.restrict fun _ hx ↦ map_mem_almostCycles f hf hx

@[simp]
theorem coe_almostCyclesMap_apply (r s : ℤ) (n : ℕ) (x : 𝓕.almostCycles r s n) :
    (almostCyclesMap f hf r s n x : L.X n) = (f.f n).hom x :=
  (rfl)

/-- The map `Hⁿ(F^a K / F^b K) → Hⁿ(G^a L / G^b L)` induced by a filtered map `f` sends the class of
an almost cycle `x` to the class of `f x`. -/
theorem homologyMap_mapQuotient_toQuotientHomology {r s : ℤ} (a b : ℤ) (ha : a ≤ s)
    (hb : b ≤ s + r) (n : ℕ) (x : 𝓕.almostCycles r s n) :
    homologyMap (mapQuotient f hf a b) n (𝓕.toQuotientHomology a b ha hb n x) =
      𝓖.toQuotientHomology a b ha hb n (almostCyclesMap f hf r s n x) := by
  rw [toQuotientHomology_eq_quotientHomologyClass, toQuotientHomology_eq_quotientHomologyClass]
  rw [quotientHomologyClass_apply, quotientHomologyClass_apply]
  refine (homologyMap_homologyπ_moduleCatCyclesMk _ _ _ _ _).trans ?_
  -- Both sides are the class of the cycle represented by `f x`.
  congr 2
  rw [toQuotientX_apply, toQuotientX_apply, mapQuotient_f_mk]
  exact congrArg _ (Subtype.ext (coe_almostCyclesMap_apply f hf r s n _).symm)

/-- **The map of pages** `E_r^{s,n}(F) → E_r^{s,n}(G)` of a chain map `f : K ⟶ L` sending `F^s K`
into `G^s L` for every `s`, induced by `f` on almost cycles. -/
def pageMap (r s : ℤ) (n : ℕ) : 𝓕.page r s n →ₗ[R] 𝓖.page r s n :=
  Submodule.mapQ _ _ (almostCyclesMap f hf r s n) fun x hx ↦ by
    rw [Submodule.mem_comap, Submodule.coe_subtype] at hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
    rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.coe_subtype,
      coe_almostCyclesMap_apply, ← hab, map_add]
    exact Submodule.add_mem_sup (map_mem_almostCycles f hf ha) (map_mem_almostBoundaries f hf hb)

/-- The map of pages on classes: the class of the image of a representing almost cycle. -/
@[simp]
theorem pageMap_mk (r s : ℤ) (n : ℕ) (x : 𝓕.almostCycles r s n) :
    pageMap f hf r s n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (almostCyclesMap f hf r s n x) :=
  (rfl)

/-- The identity of a filtered complex induces the identity of its pages. -/
@[simp]
theorem pageMap_id (r s : ℤ) (n : ℕ) :
    pageMap (𝓕 := 𝓕) (𝓖 := 𝓕) (𝟙 K) (fun _ _ _ hx ↦ hx) r s n = LinearMap.id := by
  ext x
  rfl

/-- The map of pages of a composite of filtered maps is the composite of their maps of pages. -/
@[simp]
theorem pageMap_comp (g : L ⟶ M)
    (hg : ∀ (s : ℤ) (n : ℕ) {x : L.X n}, x ∈ 𝓖.F s n → (g.f n).hom x ∈ 𝓗.F s n) (r s : ℤ)
    (n : ℕ) :
    pageMap (f ≫ g) (fun s n _ hx ↦ hg s n (hf s n hx)) r s n =
      pageMap g hg r s n ∘ₗ pageMap f hf r s n := by
  ext x
  rfl

/-- **The differential `d_r` is natural**: the map of pages of a filtered map commutes with
`d_r`. -/
theorem pageD_pageMap (r s s' : ℤ) (hs : s + r = s') (n : ℕ) (x : 𝓕.page r s n) :
    𝓖.pageD r s s' hs n (pageMap f hf r s n x) =
      pageMap f hf r s' (n + 1) (𝓕.pageD r s s' hs n x) := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  exact congrArg Submodule.Quotient.mk (Subtype.ext (Hom.comm_apply f n (n + 1) (x : K.X n)))

/-- **The map of pages `r + 1` is induced by the map of pages `r`**: under the isomorphisms of
page `r + 1` with the cohomology of page `r` (`CochainComplex.SubmoduleFiltration.pageSuccEquiv`),
the map of pages `r + 1` of a filtered map is the map it induces on the cohomology of pages `r`. -/
theorem pageSuccEquiv_pageMap (r s : ℤ) (n : ℕ) (x : 𝓕.page (r + 1) s n) :
    𝓖.pageSuccEquiv r s n (pageMap f hf (r + 1) s n x) =
      TauCeti.BigradedDifferential.homologyMap (pageMap f hf r)
        (fun s s' hs n x ↦ pageD_pageMap f hf r s s' hs n x) s n (𝓕.pageSuccEquiv r s n x) := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  simp only [Submodule.mkQ_apply, pageMap_mk, pageSuccEquiv_mk,
    TauCeti.BigradedDifferential.homologyMap_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  rw [TauCeti.BigradedDifferential.coe_cyclesMap_apply, coe_toPageCycles_apply,
    coe_toPageCycles_apply, pageMap_mk]
  -- Both sides are the class on page `r` of `f x`, an almost cycle of depth `r + 1`.
  rfl

/-- **The map of pages `1` is the map of first pages**: under the isomorphisms of page `1` with
`E₁ = H(F^s/F^{s+1})` (`CochainComplex.SubmoduleFiltration.pageOneEquiv`), the map of pages `1` of
a filtered map is the map it induces on the cohomology of the graded pieces. -/
theorem pageOneEquiv_pageMap (s : ℤ) (n : ℕ) (x : 𝓕.page 1 s n) :
    𝓖.pageOneEquiv s n (pageMap f hf 1 s n x) =
      (homologyMap (mapQuotient f hf s (s + 1)) n).hom (𝓕.pageOneEquiv s n x) := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [Submodule.mkQ_apply, pageMap_mk, pageOneEquiv_mk, pageOneEquiv_mk,
    toFirstPage_eq_toQuotientHomology, toFirstPage_eq_toQuotientHomology]
  exact (homologyMap_mapQuotient_toQuotientHomology f hf _ _ le_rfl le_rfl n x).symm

end Map

end SubmoduleFiltration

end CochainComplex
