/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Bicomplex.ColumnSubmoduleFiltration
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Multiplicative
public import TauCeti.Algebra.Homology.TotalComplex.Pairing

/-!
# The multiplicative spectral sequence of a bicomplex of modules

Let `K₁`, `K₂` and `K₀` be bicomplexes of modules over a commutative ring, indexed by `ℕ × ℕ` and
with cohomological differentials, and filter their total complexes by columns
(`HomologicalComplex₂.totalColumnFiltration`). A pairing of bicomplexes `μ : K₁ × K₂ → K₀`
(`HomologicalComplex₂.Pairing`) induces a product of the total complexes which obeys the Leibniz
rule and adds filtration degrees (`HomologicalComplex₂.Pairing.total_mem`). It therefore induces
products on all pages (`HomologicalComplex₂.Pairing.pageProduct`), for which every differential
`d_r` is a derivation (`HomologicalComplex₂.Pairing.pageD_pageProduct`). On the first page,
identified with the vertical cohomology of the columns by
`HomologicalComplex₂.columnHomologyEquivPageOne`, this is the product of the vertical cohomology
classes up to sign: for `x ∈ Hᵗ(K₁^{s,•})` and `y ∈ H^{t'}(K₂^{s',•})`,

`x * y = (-1)^{t s'} μ(x, y)`
(`HomologicalComplex₂.Pairing.pageProduct_columnHomologyEquivPageOne`).

The product of vertical cohomology classes obeys the Leibniz rule for the horizontal differential
(`HomologicalComplex₂.Pairing.d_columnHomologyProduct`), so it induces a product of the horizontal
cohomology of the vertical cohomology
(`HomologicalComplex₂.Pairing.iteratedHomologyProduct`). The product on the second page, identified
with this iterated cohomology by `HomologicalComplex₂.columnHomologyEquivPageTwo`, is this product
up to the same sign `(-1)^{t s'}`
(`HomologicalComplex₂.Pairing.pageProduct_columnHomologyEquivPageTwo`).

## Main definitions and results

* `HomologicalComplex₂.Pairing.pageProduct`: the product on page `r`.
* `HomologicalComplex₂.Pairing.pageD_pageProduct`: `d_r` is a derivation.
* `HomologicalComplex₂.Pairing.pageProduct_columnHomologyEquivPageOne`: the product on the first
  page.
* `HomologicalComplex₂.Pairing.iteratedHomologyProduct`: the product of the horizontal cohomology of
  the vertical cohomology.
* `HomologicalComplex₂.Pairing.pageProduct_columnHomologyEquivPageTwo`: the product on the second
  page.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés*, Ann. of Math. 54 (1951), 425–505,
  Chapter II.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Section 2.4, for the spectral
  sequences of a double complex.
-/

public section

noncomputable section

open CategoryTheory Limits ComplexShape CochainComplex.SubmoduleFiltration

universe v u

namespace HomologicalComplex₂

variable {R : Type u} [CommRing R]

namespace Pairing

variable {K₁ K₂ K₀ : HomologicalComplex₂ (ModuleCat.{v} R) (up ℕ) (up ℕ)} (P : Pairing K₁ K₂ K₀)

/-- The product of total complexes is multiplicative for the column filtrations:
`Fˢ * Fᵗ ⊆ Fˢ⁺ᵗ`. -/
theorem total_mem {s t : ℤ} {p q n : ℕ} (h : p + q = n) {a : (K₁.total (up ℕ)).X p}
    {b : (K₂.total (up ℕ)).X q} (ha : a ∈ K₁.totalColumnFiltration.F s p)
    (hb : b ∈ K₂.totalColumnFiltration.F t q) :
    P.total p q n h a b ∈ K₀.totalColumnFiltration.F (s + t) n := by
  induction ha using K₁.totalColumnFiltration_induction with
  | zero => simp
  | add a a' _ _ ha ha' =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem ha ha'
  | ι s₁ t₁ hp hs a =>
    induction hb using K₂.totalColumnFiltration_induction with
    | zero => simp
    | add b b' _ _ hb hb' =>
      rw [map_add]
      exact add_mem hb hb'
    | ι s₂ t₂ hq ht b =>
      rw [P.total_ιTotal_ιTotal h hp hq rfl rfl]
      exact zsmul_mem (K₀.ιTotal_mem_totalColumnFiltration _ (by push_cast; omega) _) _

/-- **The product on page `r`** `E_r^{s,p} × E_r^{t,q} → E_r^{s+t,p+q}` of the column filtrations
induced by a pairing of bicomplexes. Here `s` and `t` are filtration degrees and `p` and `q` total
degrees. -/
abbrev pageProduct (r s t u : ℤ) (hu : s + t = u) (p q n : ℕ) (h : p + q = n) :
    K₁.totalColumnFiltration.page r s p →ₗ[R] K₂.totalColumnFiltration.page r t q →ₗ[R]
      K₀.totalColumnFiltration.page r u n :=
  CochainComplex.SubmoduleFiltration.pageProduct P.total P.d_total
    (fun _ _ _ _ _ h _ _ ↦ P.total_mem h) r s t u hu p q n h

/-- **Every differential is a derivation** of the product induced by a pairing of bicomplexes:
`d_r (x * y) = d_r x * y + (-1)ᵖ x * d_r y` for `x` of total degree `p`. -/
theorem pageD_pageProduct {r s s' t t' u u' : ℤ} (hs : s + r = s') (ht : t + r = t')
    (hu : s + t = u) (hu' : u + r = u') {p q n : ℕ} (h : p + q = n)
    (x : K₁.totalColumnFiltration.page r s p) (y : K₂.totalColumnFiltration.page r t q) :
    K₀.totalColumnFiltration.pageD r u u' hu' n (P.pageProduct r s t u hu p q n h x y) =
      P.pageProduct r s' t u' (by omega) (p + 1) q (n + 1) (by omega)
          (K₁.totalColumnFiltration.pageD r s s' hs p x) y +
        (-1 : ℤ) ^ p • P.pageProduct r s t' u' (by omega) p (q + 1) (n + 1) (by omega) x
          (K₂.totalColumnFiltration.pageD r t t' ht q y) :=
  CochainComplex.SubmoduleFiltration.pageD_pageProduct _ _ _ hs ht hu hu' h x y

/-- **The product on the first page** is the product on the vertical cohomology of the columns, up
to the sign `(-1)^{t s'}`, for `x ∈ Hᵗ(K₁^{s,•})` and `y ∈ H^{t'}(K₂^{s',•})`. -/
theorem pageProduct_columnHomologyEquivPageOne {s t s' t' s'' t'' p q n : ℕ} (h : p + q = n)
    (hp : s + t = p) (hq : s' + t' = q) (hs : s + s' = s'') (ht : t + t' = t'')
    (x : (K₁.X s).homology t) (y : (K₂.X s').homology t') :
    P.pageProduct 1 s s' s'' (by omega) p q n h (K₁.columnHomologyEquivPageOne s t p hp x)
        (K₂.columnHomologyEquivPageOne s' t' q hq y) =
      (-1 : ℤ) ^ (t * s') • K₀.columnHomologyEquivPageOne s'' t'' n (by omega)
        (P.columnHomologyProduct s s' s'' hs t t' t'' ht x y) := by
  obtain ⟨x, rfl⟩ := (K₁.X s).moduleCatKerHomologyClass_surjective (CochainComplex.next ℕ t) x
  obtain ⟨y, rfl⟩ := (K₂.X s').moduleCatKerHomologyClass_surjective (CochainComplex.next ℕ t') y
  rw [TauCeti.CochainComplex.moduleCatHomologyMap₂_moduleCatKerHomologyClass,
    columnHomologyEquivPageOne_moduleCatKerHomologyClass,
    columnHomologyEquivPageOne_moduleCatKerHomologyClass,
    columnHomologyEquivPageOne_moduleCatKerHomologyClass, pageProduct_mk,
    ← Submodule.Quotient.mk_smul]
  congr 1
  ext1
  rw [coe_almostCyclesProduct_apply]
  exact P.total_ιTotal_ιTotal h hp hq hs ht x y

/-- **The Leibniz rule for the product of vertical cohomology classes**, for the differential
induced by the horizontal differential: `d (x y) = (d x) y + (-1)ˢ x (d y)` for
`x ∈ Hᵗ(K₁^{s,•})`. -/
theorem d_columnHomologyProduct {t t' t'' : ℕ} (ht : t + t' = t'') (s s' s'' : ℕ)
    (hs : s + s' = s'') (x : (K₁.columnHomologyComplex t).X s)
    (y : (K₂.columnHomologyComplex t').X s') :
    ((K₀.columnHomologyComplex t'').d s'' (s'' + 1)).hom
        (P.columnHomologyProduct s s' s'' hs t t' t'' ht x y) =
      P.columnHomologyProduct (s + 1) s' (s'' + 1) (by omega) t t' t'' ht
          (((K₁.columnHomologyComplex t).d s (s + 1)).hom x) y +
        (-1 : ℤ) ^ s • P.columnHomologyProduct s (s' + 1) (s'' + 1) (by omega) t t' t'' ht x
          (((K₂.columnHomologyComplex t').d s' (s' + 1)).hom y) := by
  obtain ⟨x, rfl⟩ := (K₁.X s).moduleCatKerHomologyClass_surjective (CochainComplex.next ℕ t) x
  obtain ⟨y, rfl⟩ := (K₂.X s').moduleCatKerHomologyClass_surjective (CochainComplex.next ℕ t') y
  rw [columnHomologyComplex_d_moduleCatKerHomologyClass,
    columnHomologyComplex_d_moduleCatKerHomologyClass]
  simp only [TauCeti.CochainComplex.moduleCatHomologyMap₂_moduleCatKerHomologyClass]
  rw [columnHomologyComplex_d_moduleCatKerHomologyClass, ← map_zsmul, ← map_add]
  exact congrArg _ (Subtype.ext (P.d_μ s t s' t' s'' t'' hs ht x y))

/-- **The product on the horizontal cohomology of the vertical cohomology** induced by a pairing of
bicomplexes, `Hˢ(Hᵗ(K₁)) × H^{s'}(H^{t'}(K₂)) → H^{s+s'}(H^{t+t'}(K₀))`, without sign. -/
abbrev iteratedHomologyProduct (s s' s'' : ℕ) (hs : s + s' = s'') (t t' t'' : ℕ)
    (ht : t + t' = t'') :
    (K₁.columnHomologyComplex t).homology s →ₗ[R] (K₂.columnHomologyComplex t').homology s' →ₗ[R]
      (K₀.columnHomologyComplex t'').homology s'' :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂
    (fun s s' s'' hs ↦ P.columnHomologyProduct s s' s'' hs t t' t'' ht)
    (P.d_columnHomologyProduct ht) s s' s'' hs

/-- **The product on the second page** is the product on the horizontal cohomology of the vertical
cohomology, up to the sign `(-1)^{t s'}`, for `x ∈ Hˢ(Hᵗ(K₁))` and `y ∈ H^{s'}(H^{t'}(K₂))`. -/
theorem pageProduct_columnHomologyEquivPageTwo {s t s' t' s'' t'' p q n : ℕ} (h : p + q = n)
    (hp : s + t = p) (hq : s' + t' = q) (hs : s + s' = s'') (ht : t + t' = t'')
    (x : (K₁.columnHomologyComplex t).homology s)
    (y : (K₂.columnHomologyComplex t').homology s') :
    P.pageProduct 2 s s' s'' (by omega) p q n h (K₁.columnHomologyEquivPageTwo s t p hp x)
        (K₂.columnHomologyEquivPageTwo s' t' q hq y) =
      (-1 : ℤ) ^ (t * s') • K₀.columnHomologyEquivPageTwo s'' t'' n (by omega)
        (P.iteratedHomologyProduct s s' s'' hs t t' t'' ht x y) := by
  obtain ⟨x, rfl⟩ := (K₁.columnHomologyComplex t).moduleCatKerHomologyClass_surjective
    (CochainComplex.next ℕ s) x
  obtain ⟨y, rfl⟩ := (K₂.columnHomologyComplex t').moduleCatKerHomologyClass_surjective
    (CochainComplex.next ℕ s') y
  refine (K₀.totalColumnFiltration.pageSuccEquiv 1 s'' n).injective ?_
  rw [map_zsmul, TauCeti.CochainComplex.moduleCatHomologyMap₂_moduleCatKerHomologyClass,
    pageSuccEquiv_columnHomologyEquivPageTwo]
  refine (pageSuccEquiv_pageProduct P.total P.d_total (fun _ _ _ _ _ h _ _ ↦ P.total_mem h)
    1 s s' s'' (by omega) p q n h _ _).trans ?_
  rw [pageSuccEquiv_columnHomologyEquivPageTwo, pageSuccEquiv_columnHomologyEquivPageTwo,
    TauCeti.BigradedDifferential.homologyProduct_mk, ← Submodule.Quotient.mk_smul]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  rw [TauCeti.BigradedDifferential.coe_cyclesProduct_apply]
  exact P.pageProduct_columnHomologyEquivPageOne h hp hq hs ht x.val y.val

end Pairing

end HomologicalComplex₂
