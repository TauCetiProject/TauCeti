/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import TauCeti.Algebra.Homology.ModuleCat.Bilinear
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.SubmoduleFiltration

/-!
# Products on the first two pages of a multiplicatively filtered complex

Let `K` be an `ℕ`-indexed cochain complex of modules over a commutative ring `R` with a decreasing
filtration `F^s K`, `s ∈ ℤ`, by subcomplexes (`CochainComplex.SubmoduleFiltration`). Its first page
`E₁^{s,n} = Hⁿ(F^s K / F^{s+1} K)` (`CochainComplex.SubmoduleFiltration.firstPage`), the first
differential `d₁ : E₁^{s,n} → E₁^{s+1,n+1}` (`CochainComplex.SubmoduleFiltration.firstPageD`) and
the second page `E₂^{s,n} = ker d₁ / im d₁` (`CochainComplex.SubmoduleFiltration.secondPage`) are
constructed in `TauCeti.Algebra.Homology.SpectralSequence.Filtered.SubmoduleFiltration`; as noted
there, they are not compared with `CochainComplex.spectralSequence`. This file constructs their
products.

Now let `K₁`, `K₂`, `K₀` be three filtered complexes and `μ : K₁ × K₂ → K₀` a family of bilinear
products obeying the Leibniz rule `d (μ a b) = μ (d a) b + (-1)ᵖ μ a (d b)`, as for the products of
`TauCeti.CochainComplex.moduleCatHomologyMap₂`, which is **multiplicative** for the filtrations:
`μ (F^s K₁) (F^t K₂) ⊆ F^{s+t} K₀`. Cup products of cochains on a filtered space, for a cellular
model of the diagonal, are the motivating example: the multiplicative structure of the Serre
spectral sequence comes from such a product. Then:

* `μ` induces products of the quotient complexes `F^s/F^{s'}`, again obeying the Leibniz rule,
  and hence a product `E₁^{s,p} × E₁^{t,q} → E₁^{s+t,p+q}` on the first page
  (`CochainComplex.SubmoduleFiltration.firstPageProduct`);
* `d₁` is a derivation for it
  (`CochainComplex.SubmoduleFiltration.firstPageD_firstPageProduct`):

  `d₁ (x y) = (d₁ x) y + (-1)ᵖ x (d₁ y)`   for `x` of total degree `p`,

  since `d₁` is a connecting map and connecting maps are derivations of compatible products
  (`TauCeti.CochainComplex.δ_moduleCatHomologyMap₂`);
* so the product of two `d₁`-cycles is a `d₁`-cycle, and the product of a `d₁`-cycle with a
  `d₁`-boundary, in either order, is a `d₁`-boundary. The product descends to the second page,
  `E₂^{s,p} × E₂^{t,q} → E₂^{s+t,p+q}`
  (`CochainComplex.SubmoduleFiltration.secondPageProduct`), computed on classes by the
  product on the first page
  (`CochainComplex.SubmoduleFiltration.secondPageProduct_mk`).

The filtration is given degreewise by submodules rather than by subobjects of `K` in the category of
complexes, as in `CochainComplex.filtrationFunctor`, because multiplicativity is a condition on
elements.

## Main definitions

In the namespace `CochainComplex.SubmoduleFiltration`:

* `quotientProduct`: the product of quotient complexes `F^s/F^{s'} × F^t/F^{t'} → F^u/F^{u'}`.
* `firstPageProduct`: the product on the first page.
* `secondPageProduct`: the product on the second page.

## Main results

* `firstPageD_firstPageProduct`: `d₁` is a derivation of the product on the first page.
* `secondPageProduct_mk`: the product on the second page on classes of `d₁`-cycles.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Chapter 2: the spectral sequence
  of a filtered differential graded module, and its products for a filtered differential graded
  algebra.
* A. Hatcher, *Spectral Sequences in Algebraic Topology*, Chapter 1, the multiplicative structure
  of the cohomological Serre spectral sequence after Theorem 1.14.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex
open TauCeti.CochainComplex (moduleCatHomologyMap₂ moduleCatCyclesMap₂
  moduleCatHomologyMap₂_homologyπ δ_moduleCatHomologyMap₂)

universe u v

namespace CochainComplex

variable {R : Type u} [CommRing R]

namespace SubmoduleFiltration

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

/-- The product `F^s K₁ × F^t K₂ → F^u K₀` of a multiplicative product, for `u ≤ s + t`. -/
def filteredProduct {s t u : ℤ} (hu : u ≤ s + t) (p q n : ℕ) (h : p + q = n) :
    𝓕₁.F s p →ₗ[R] 𝓕₂.F t q →ₗ[R] 𝓕₀.F u n :=
  LinearMap.mk₂ R
    (fun a b ↦ ⟨μ p q n h a b, 𝓕₀.antitone n hu (hμF s t p q n h a.property b.property)⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))

@[simp]
theorem coe_filteredProduct_apply {s t u : ℤ} (hu : u ≤ s + t) (p q n : ℕ) (h : p + q = n)
    (a : 𝓕₁.F s p) (b : 𝓕₂.F t q) :
    (filteredProduct μ hμF hu p q n h a b : K₀.X n) = μ p q n h a b :=
  (rfl)

/-- The product `F^s/F^{s'} × F^t/F^{t'} → F^u/F^{u'}` induced by a multiplicative product, for
`u ≤ s + t`, `u' ≤ s' + t` and `u' ≤ s + t'`. -/
def quotientProduct {s s' t t' u u' : ℤ} (hu : u ≤ s + t) (hu₁ : u' ≤ s' + t)
    (hu₂ : u' ≤ s + t') (p q n : ℕ) (h : p + q = n) :
    (𝓕₁.quotient s s').X p →ₗ[R] (𝓕₂.quotient t t').X q →ₗ[R] (𝓕₀.quotient u u').X n :=
  LinearMap.liftQ₂ _ _ ((filteredProduct μ hμF hu p q n h).compr₂ (Submodule.mkQ _))
    (fun _ ha ↦ LinearMap.ext fun b ↦ (Submodule.Quotient.mk_eq_zero _).2
      (𝓕₀.antitone n hu₁ (hμF s' t p q n h ha b.property)))
    (fun _ hb ↦ LinearMap.ext fun a ↦ (Submodule.Quotient.mk_eq_zero _).2
      (𝓕₀.antitone n hu₂ (hμF s t' p q n h a.property hb)))

@[simp]
theorem quotientProduct_mk {s s' t t' u u' : ℤ} (hu : u ≤ s + t) (hu₁ : u' ≤ s' + t)
    (hu₂ : u' ≤ s + t') (p q n : ℕ) (h : p + q = n) (a : 𝓕₁.F s p) (b : 𝓕₂.F t q) :
    quotientProduct μ hμF hu hu₁ hu₂ p q n h
        (Submodule.Quotient.mk a : 𝓕₁.QuotientX s s' p)
        (Submodule.Quotient.mk b : 𝓕₂.QuotientX t t' q) =
      (Submodule.Quotient.mk (filteredProduct μ hμF hu p q n h a b) : 𝓕₀.QuotientX u u' n) :=
  (rfl)

include hμ in
/-- The induced product of quotient complexes obeys the Leibniz rule. -/
theorem quotient_d_quotientProduct {s s' t t' u u' : ℤ} (hu : u ≤ s + t) (hu₁ : u' ≤ s' + t)
    (hu₂ : u' ≤ s + t') (p q n : ℕ) (h : p + q = n) (a : (𝓕₁.quotient s s').X p)
    (b : (𝓕₂.quotient t t').X q) :
    ((𝓕₀.quotient u u').d n (n + 1)).hom (quotientProduct μ hμF hu hu₁ hu₂ p q n h a b) =
      quotientProduct μ hμF hu hu₁ hu₂ (p + 1) q (n + 1)
          ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          (((𝓕₁.quotient s s').d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • quotientProduct μ hμF hu hu₁ hu₂ p (q + 1) (n + 1)
          ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          (((𝓕₂.quotient t t').d q (q + 1)).hom b) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  simp only [CochainComplex.of_d, ModuleCat.hom_ofHom, quotientD_mk]
  rw [quotientProduct_mk, quotientProduct_mk, quotientProduct_mk, quotientD_mk,
    ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
  congr 1
  ext
  simp [hμ]

/-- The products of quotient complexes are compatible with the maps induced by inclusions on the
target: mapping `F^u/F^{u'} ⟶ F^v/F^{v'}` after the product into `F^u/F^{u'}` is the product into
`F^v/F^{v'}`. -/
theorem quotientMap_f_quotientProduct {s s' t t' u u' v v' : ℤ} (hu : u ≤ s + t)
    (hu₁ : u' ≤ s' + t) (hu₂ : u' ≤ s + t') (hv : v ≤ u) (hv' : v' ≤ u') (p q n : ℕ)
    (h : p + q = n) (a : 𝓕₁.QuotientX s s' p) (b : 𝓕₂.QuotientX t t' q) :
    ((𝓕₀.quotientMap hv hv').f n).hom (quotientProduct μ hμF hu hu₁ hu₂ p q n h a b) =
      quotientProduct μ hμF (hv.trans hu) (hv'.trans hu₁) (hv'.trans hu₂) p q n h a b := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [quotientProduct_mk, quotientMap_f_mk, quotientProduct_mk]
  congr 1

/-- The products of quotient complexes are compatible with the maps induced by inclusions on the
left factor: the product of the image of `a` under `F^σ/F^{σ'} ⟶ F^s/F^{s'}` is the product of
`a`. -/
theorem quotientProduct_quotientMap_f_left {σ σ' s s' t t' u u' : ℤ} (hs : s ≤ σ)
    (hs' : s' ≤ σ') (hu : u ≤ s + t) (hu₁ : u' ≤ s' + t) (hu₂ : u' ≤ s + t') (p q n : ℕ)
    (h : p + q = n) (a : 𝓕₁.QuotientX σ σ' p) (b : 𝓕₂.QuotientX t t' q) :
    quotientProduct μ hμF hu hu₁ hu₂ p q n h (((𝓕₁.quotientMap hs hs').f p).hom a) b =
      quotientProduct μ hμF (by omega) (by omega) (by omega) p q n h a b := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [quotientMap_f_mk, quotientProduct_mk, quotientProduct_mk]
  congr 1

/-- The products of quotient complexes are compatible with the maps induced by inclusions on the
right factor: the product with the image of `b` under `F^τ/F^{τ'} ⟶ F^t/F^{t'}` is the product
with `b`. -/
theorem quotientProduct_quotientMap_f_right {τ τ' s s' t t' u u' : ℤ} (ht : t ≤ τ)
    (ht' : t' ≤ τ') (hu : u ≤ s + t) (hu₁ : u' ≤ s' + t) (hu₂ : u' ≤ s + t') (p q n : ℕ)
    (h : p + q = n) (a : 𝓕₁.QuotientX s s' p) (b : 𝓕₂.QuotientX τ τ' q) :
    quotientProduct μ hμF hu hu₁ hu₂ p q n h a (((𝓕₂.quotientMap ht ht').f q).hom b) =
      quotientProduct μ hμF (by omega) (by omega) (by omega) p q n h a b := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [quotientMap_f_mk, quotientProduct_mk, quotientProduct_mk]
  congr 1

/-- The product of graded pieces `F^s/F^{s+1} × F^t/F^{t+1} → F^u/F^{u+1}`, `u = s + t`. -/
abbrev grProduct (s t u : ℤ) (hu : s + t = u) (p q n : ℕ) (h : p + q = n) :
    (𝓕₁.gr s).X p →ₗ[R] (𝓕₂.gr t).X q →ₗ[R] (𝓕₀.gr u).X n :=
  quotientProduct μ hμF hu.ge (by omega) (by omega) p q n h

/-- **The product on the first page** `E₁^{s,p} × E₁^{t,q} → E₁^{u,n}`, for `u = s + t` and
`n = p + q`, induced by a multiplicative product obeying the Leibniz rule. -/
def firstPageProduct (s t u : ℤ) (hu : s + t = u) (p q n : ℕ) (h : p + q = n) :
    𝓕₁.firstPage s p →ₗ[R] 𝓕₂.firstPage t q →ₗ[R] 𝓕₀.firstPage u n :=
  moduleCatHomologyMap₂ (grProduct μ hμF s t u hu)
    (quotient_d_quotientProduct μ hμ hμF (by omega) (by omega) (by omega)) p q n h

/-- The product on the first page on classes: the class of the product of representing cycles of
the graded pieces. -/
@[simp]
theorem firstPageProduct_homologyπ (s t u : ℤ) (hu : s + t = u) (p q n : ℕ) (h : p + q = n)
    (a : (𝓕₁.gr s).cycles p) (b : (𝓕₂.gr t).cycles q) :
    firstPageProduct μ hμ hμF s t u hu p q n h ((𝓕₁.gr s).homologyπ p a)
        ((𝓕₂.gr t).homologyπ q b) =
      (𝓕₀.gr u).homologyπ n (moduleCatCyclesMap₂ (grProduct μ hμF s t u hu)
        (quotient_d_quotientProduct μ hμ hμF (by omega) (by omega) (by omega)) p q n h a b) :=
  moduleCatHomologyMap₂_homologyπ _ _ p q n h a b

/-- **The first differential is a derivation** of the product on the first page: for `x` in
`E₁^{s,p}` and `y` in `E₁^{t,q}`,

`d₁ (x y) = (d₁ x) y + (-1)ᵖ x (d₁ y)`   in `E₁^{s+t+1,p+q+1}`. -/
theorem firstPageD_firstPageProduct {s s' t t' u u' : ℤ} (hs : s + 1 = s') (ht : t + 1 = t')
    (hu : s + t = u) (hu' : u + 1 = u') {p p' q q' n n' : ℕ} (hp : p + 1 = p') (hq : q + 1 = q')
    (h : p + q = n) (hn : n + 1 = n') (x : 𝓕₁.firstPage s p) (y : 𝓕₂.firstPage t q) :
    (𝓕₀.firstPageD u u' hu' n n' hn).hom (firstPageProduct μ hμ hμF s t u hu p q n h x y) =
      firstPageProduct μ hμ hμF s' t u' (by omega) p' q n' (by omega)
          ((𝓕₁.firstPageD s s' hs p p' hp).hom x) y +
        (-1 : ℤ) ^ p • firstPageProduct μ hμ hμF s t' u' (by omega) p q' n' (by omega) x
          ((𝓕₂.firstPageD t t' ht q q' hq).hom y) := by
  subst hs ht hu hu' hp hq h hn
  simp only [firstPageD_eq]
  -- The products of `F^s/F^{s+2} × F^t/F^{t+2} → F^{s+t}/F^{s+t+2}` lift those of the graded
  -- pieces, and their products with elements of the kernels lie in the kernel: all three
  -- compatibilities are instances of the naturality of `quotientProduct` under `quotientMap`.
  refine δ_moduleCatHomologyMap₂ (𝓕₁.shortExact_gr s (s + 1) rfl)
    (𝓕₂.shortExact_gr t (t + 1) rfl) (𝓕₀.shortExact_gr (s + t) (s + t + 1) rfl)
    (quotientProduct μ hμF le_rfl (by omega) (by omega))
    (quotient_d_quotientProduct μ hμ hμF (by omega) (by omega) (by omega))
    (grProduct μ hμF s t (s + t) rfl)
    (quotient_d_quotientProduct μ hμ hμF (by omega) (by omega) (by omega))
    (grProduct μ hμF (s + 1) t (s + t + 1) (by omega))
    (quotient_d_quotientProduct μ hμ hμF (by omega) (by omega) (by omega))
    (grProduct μ hμF s (t + 1) (s + t + 1) (by omega))
    (quotient_d_quotientProduct μ hμ hμF (by omega) (by omega) (by omega))
    ?_ ?_ ?_ p q (p + q) rfl x y
  all_goals
    intros
    rw [quotientMap_f_quotientProduct, quotientProduct_quotientMap_f_left,
      quotientProduct_quotientMap_f_right]

include hμ in
/-- The product of two `d₁`-cycles is a `d₁`-cycle. -/
theorem firstPageProduct_mem_firstPageCycles {s t u : ℤ} (hu : s + t = u) {p q n : ℕ}
    (h : p + q = n) {x : 𝓕₁.firstPage s p} {y : 𝓕₂.firstPage t q}
    (hx : x ∈ 𝓕₁.firstPageCycles s p) (hy : y ∈ 𝓕₂.firstPageCycles t q) :
    firstPageProduct μ hμ hμF s t u hu p q n h x y ∈ 𝓕₀.firstPageCycles u n := by
  rw [mem_firstPageCycles_iff] at hx hy ⊢
  rw [firstPageD_firstPageProduct μ hμ hμF rfl rfl hu rfl rfl rfl h rfl, hx, hy]
  simp

include hμ in
/-- The product of a `d₁`-boundary with a `d₁`-cycle is a `d₁`-boundary. -/
theorem firstPageProduct_mem_firstPageBoundaries_left {s t u : ℤ} (hu : s + t = u) {p q n : ℕ}
    (h : p + q = n) {x : 𝓕₁.firstPage s p} {y : 𝓕₂.firstPage t q}
    (hx : x ∈ 𝓕₁.firstPageBoundaries s p) (hy : y ∈ 𝓕₂.firstPageCycles t q) :
    firstPageProduct μ hμ hμF s t u hu p q n h x y ∈ 𝓕₀.firstPageBoundaries u n := by
  cases p with
  | zero =>
    simp only [firstPageBoundaries_zero, Submodule.mem_bot] at hx
    simp [hx]
  | succ p =>
    obtain rfl : n = (p + q) + 1 := by omega
    obtain ⟨w, rfl⟩ := (𝓕₁.mem_firstPageBoundaries_succ_iff x).1 hx
    rw [mem_firstPageBoundaries_succ_iff]
    refine ⟨firstPageProduct μ hμ hμF (s - 1) t (u - 1) (by omega) p q (p + q) rfl w y, ?_⟩
    rw [firstPageD_firstPageProduct μ hμ hμF (s := s - 1) (s' := s) (t' := t + 1) (u := u - 1)
      (u' := u) (by omega) rfl (by omega) (by omega) rfl rfl rfl rfl,
      (𝓕₂.mem_firstPageCycles_iff y).1 hy]
    simp

include hμ in
/-- The product of a `d₁`-cycle with a `d₁`-boundary is a `d₁`-boundary. -/
theorem firstPageProduct_mem_firstPageBoundaries_right {s t u : ℤ} (hu : s + t = u) {p q n : ℕ}
    (h : p + q = n) {x : 𝓕₁.firstPage s p} {y : 𝓕₂.firstPage t q}
    (hx : x ∈ 𝓕₁.firstPageCycles s p) (hy : y ∈ 𝓕₂.firstPageBoundaries t q) :
    firstPageProduct μ hμ hμF s t u hu p q n h x y ∈ 𝓕₀.firstPageBoundaries u n := by
  cases q with
  | zero =>
    simp only [firstPageBoundaries_zero, Submodule.mem_bot] at hy
    simp [hy]
  | succ q =>
    obtain rfl : n = (p + q) + 1 := by omega
    obtain ⟨w, rfl⟩ := (𝓕₂.mem_firstPageBoundaries_succ_iff y).1 hy
    -- `d₁ (x w) = (d₁ x) w + (-1)ᵖ x (d₁ w) = (-1)ᵖ x (d₁ w)`.
    rw [mem_firstPageBoundaries_succ_iff]
    refine ⟨(-1 : ℤ) ^ p •
      firstPageProduct μ hμ hμF s (t - 1) (u - 1) (by omega) p q (p + q) rfl x w, ?_⟩
    rw [map_zsmul, firstPageD_firstPageProduct μ hμ hμF (s' := s + 1) (t := t - 1) (t' := t)
      (u := u - 1) (u' := u) rfl (by omega) (by omega) (by omega) rfl rfl rfl rfl,
      (𝓕₁.mem_firstPageCycles_iff x).1 hx, map_zero, LinearMap.zero_apply, zero_add,
      smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- The product of `d₁`-cycles `ker d₁ × ker d₁ → ker d₁`. -/
def firstPageCyclesProduct (s t u : ℤ) (hu : s + t = u) (p q n : ℕ) (h : p + q = n) :
    𝓕₁.firstPageCycles s p →ₗ[R] 𝓕₂.firstPageCycles t q →ₗ[R] 𝓕₀.firstPageCycles u n :=
  LinearMap.mk₂ R
    (fun x y ↦ ⟨firstPageProduct μ hμ hμF s t u hu p q n h x y,
      firstPageProduct_mem_firstPageCycles μ hμ hμF hu h x.property y.property⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))

@[simp]
theorem coe_firstPageCyclesProduct_apply (s t u : ℤ) (hu : s + t = u) (p q n : ℕ) (h : p + q = n)
    (x : 𝓕₁.firstPageCycles s p) (y : 𝓕₂.firstPageCycles t q) :
    (firstPageCyclesProduct μ hμ hμF s t u hu p q n h x y : 𝓕₀.firstPage u n) =
      firstPageProduct μ hμ hμF s t u hu p q n h x y :=
  (rfl)

/-- **The product on the second page** `E₂^{s,p} × E₂^{t,q} → E₂^{u,n}`, for `u = s + t` and
`n = p + q`, induced by the product on the first page. -/
def secondPageProduct (s t u : ℤ) (hu : s + t = u) (p q n : ℕ) (h : p + q = n) :
    𝓕₁.secondPage s p →ₗ[R] 𝓕₂.secondPage t q →ₗ[R] 𝓕₀.secondPage u n :=
  LinearMap.liftQ₂ _ _
    ((firstPageCyclesProduct μ hμ hμF s t u hu p q n h).compr₂ (Submodule.mkQ _))
    (fun _ hx ↦ LinearMap.ext fun y ↦ (Submodule.Quotient.mk_eq_zero _).2
      (firstPageProduct_mem_firstPageBoundaries_left μ hμ hμF hu h hx y.property))
    (fun _ hy ↦ LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).2
      (firstPageProduct_mem_firstPageBoundaries_right μ hμ hμF hu h x.property hy))

/-- The product on the second page on classes: the class of the product on the first page of
representing `d₁`-cycles. -/
@[simp]
theorem secondPageProduct_mk (s t u : ℤ) (hu : s + t = u) (p q n : ℕ) (h : p + q = n)
    (x : 𝓕₁.firstPageCycles s p) (y : 𝓕₂.firstPageCycles t q) :
    secondPageProduct μ hμ hμF s t u hu p q n h
        (Submodule.Quotient.mk x : 𝓕₁.secondPage s p)
        (Submodule.Quotient.mk y : 𝓕₂.secondPage t q) =
      (Submodule.Quotient.mk ⟨firstPageProduct μ hμ hμF s t u hu p q n h x y,
        firstPageProduct_mem_firstPageCycles μ hμ hμF hu h x.property y.property⟩ :
        𝓕₀.secondPage u n) :=
  (rfl)

end Product

end SubmoduleFiltration

end CochainComplex
