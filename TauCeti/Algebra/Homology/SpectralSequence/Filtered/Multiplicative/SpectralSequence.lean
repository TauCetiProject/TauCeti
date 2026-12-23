/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.AlmostCycle.Comparison.Naturality
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Multiplicative

/-!
# Products on the spectral sequence of a filtration by submodules

A bilinear product `μ : K₁ × K₂ → K₀` of cochain complexes of `R`-modules satisfying the Leibniz
rule and carrying `F^s × F^t` into `F^{s+t}` induces products
`CochainComplex.SubmoduleFiltration.pageProduct` on the pages of almost cycles, indexed by the
filtration degree `s` and the total degree `n`. This file reads them on the objects `E_r^{s,t}`,
`n = s + t`, of the spectral sequences `CochainComplex.SubmoduleFiltration.spectralSequence`,
through the identifications `CochainComplex.SubmoduleFiltration.spectralSequencePageXIso`, and
states the Leibniz rule for the differentials `d_r : E_r^{s,t} → E_r^{s+r,t-r+1}`.

The passage from the product on page `r` to that on page `r + 1` is
`CochainComplex.SubmoduleFiltration.pageSuccEquiv_pageProduct`, on the pages of almost cycles. The
isomorphism there between page `r + 1` and the cohomology of page `r` is not compared here with the
one which is part of the structure of a spectral sequence.

## Main definitions

* `CochainComplex.SubmoduleFiltration.spectralSequenceProduct`: the product
  `E_r^{s,t} × E_r^{s',t'} → E_r^{s+s',t+t'}`.

## Main results

* `CochainComplex.SubmoduleFiltration.spectralSequencePageXIso_spectralSequenceProduct`: on the
  pages of almost cycles it is `CochainComplex.SubmoduleFiltration.pageProduct`.
* `CochainComplex.SubmoduleFiltration.spectralSequence_d_spectralSequenceProduct`: the Leibniz rule
  `d_r (x y) = d_r(x) y + (-1)^(s+t) x d_r(y)` for `x ∈ E_r^{s,t}`.
* `CochainComplex.SubmoduleFiltration.spectralSequenceMap_spectralSequenceProduct`: filtered maps
  carrying one product to another induce morphisms of spectral sequences that are multiplicative on
  every page.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Chapter 2: the spectral sequence
  of a filtered differential graded module, and its products for a filtered differential graded
  algebra.
* J. P. May, *A primer on spectral sequences*: products on the pages of the spectral sequence of
  a multiplicatively filtered complex.
-/

public section

noncomputable section

open CategoryTheory

universe u v

namespace CochainComplex

variable {R : Type u} [CommRing R]

namespace SubmoduleFiltration

section Differential

variable {K : CochainComplex (ModuleCat.{v} R) ℕ} (𝓕 : SubmoduleFiltration K) {r : ℤ} (hr : 1 ≤ r)

/-- The differential `d_r : E_r^{s,t} → E_r^{s+r,t-r+1}` on elements: it is the differential
`CochainComplex.SubmoduleFiltration.pageD` of the page of almost cycles in total degree
`n = s + t`. -/
theorem spectralSequencePageXIso_d_apply {s t : ℤ} {n : ℕ} (hn : s + t = n)
    (x : (𝓕.spectralSequence.page r).X (s, t)) :
    (𝓕.spectralSequencePageXIso hr (s + r) (n + 1) (t - r + 1) (by push_cast; omega)).hom.hom
        (((𝓕.spectralSequence.page r).d (s, t) (s + r, t - r + 1)).hom x) =
      𝓕.pageD r s (s + r) rfl n ((𝓕.spectralSequencePageXIso hr s n t hn).hom.hom x) :=
  (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (𝓕.spectralSequencePageXIso_hom_pageD hr s n rfl t (t - r + 1) hn (by push_cast; omega)))
      x).symm

/-- The identification of an entry of the spectral sequence with a page of almost cycles is
injective. -/
theorem spectralSequencePageXIso_injective {s t : ℤ} {n : ℕ} (hn : s + t = n) :
    Function.Injective (𝓕.spectralSequencePageXIso hr s n t hn).hom.hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

end Differential

section SpectralSequence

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
  {r : ℤ} (hr : 1 ≤ r)

/-- **The product on page `r` of the spectral sequences of the filtrations**,
`E_r^{s,t} × E_r^{s',t'} → E_r^{s+s',t+t'}`: the product
`CochainComplex.SubmoduleFiltration.pageProduct` of the pages of almost cycles, read on the objects
of the spectral sequences. -/
def spectralSequenceProduct {s t s' t' s'' t'' : ℤ} (hs : s + s' = s'') (ht : t + t' = t'')
    {p q : ℕ} (hp : s + t = p) (hq : s' + t' = q) :
    (𝓕₁.spectralSequence.page r).X (s, t) →ₗ[R] (𝓕₂.spectralSequence.page r).X (s', t') →ₗ[R]
      (𝓕₀.spectralSequence.page r).X (s'', t'') :=
  ((pageProduct μ hμ hμF r s s' s'' hs p q (p + q) rfl).compr₂
      (𝓕₀.spectralSequencePageXIso hr s'' (p + q) t'' (by omega)).inv.hom).compl₁₂
    (𝓕₁.spectralSequencePageXIso hr s p t hp).hom.hom
    (𝓕₂.spectralSequencePageXIso hr s' q t' hq).hom.hom

/-- Under the identifications of the objects of the spectral sequences with the pages of almost
cycles, `CochainComplex.SubmoduleFiltration.spectralSequenceProduct` is
`CochainComplex.SubmoduleFiltration.pageProduct`. -/
theorem spectralSequencePageXIso_spectralSequenceProduct {s t s' t' s'' t'' : ℤ}
    (hs : s + s' = s'') (ht : t + t' = t'') {p q n : ℕ} (hp : s + t = p) (hq : s' + t' = q)
    (h : p + q = n) (x : (𝓕₁.spectralSequence.page r).X (s, t))
    (y : (𝓕₂.spectralSequence.page r).X (s', t')) :
    (𝓕₀.spectralSequencePageXIso hr s'' n t'' (by omega)).hom.hom
        (spectralSequenceProduct μ hμ hμF hr hs ht hp hq x y) =
      pageProduct μ hμ hμF r s s' s'' hs p q n h
        ((𝓕₁.spectralSequencePageXIso hr s p t hp).hom.hom x)
        ((𝓕₂.spectralSequencePageXIso hr s' q t' hq).hom.hom y) := by
  subst h
  simp [spectralSequenceProduct]

/-- **The Leibniz rule on page `r` of the spectral sequence**: the differential
`d_r : E_r^{s,t} → E_r^{s+r,t-r+1}` satisfies `d_r (x y) = d_r(x) y + (-1)^(s+t) x d_r(y)` for
`x ∈ E_r^{s,t}`. -/
theorem spectralSequence_d_spectralSequenceProduct {s t s' t' s'' t'' : ℤ} (hs : s + s' = s'')
    (ht : t + t' = t'') {p q : ℕ} (hp : s + t = p) (hq : s' + t' = q)
    (x : (𝓕₁.spectralSequence.page r).X (s, t))
    (y : (𝓕₂.spectralSequence.page r).X (s', t')) :
    ((𝓕₀.spectralSequence.page r).d (s'', t'') (s'' + r, t'' - r + 1)).hom
        (spectralSequenceProduct μ hμ hμF hr hs ht hp hq x y) =
      spectralSequenceProduct μ hμ hμF hr (p := p + 1) (by omega) (by omega)
          (by push_cast; omega) hq
          (((𝓕₁.spectralSequence.page r).d (s, t) (s + r, t - r + 1)).hom x) y +
        (-1 : ℤ) ^ p • spectralSequenceProduct μ hμ hμF hr (q := q + 1) (by omega) (by omega) hp
          (by push_cast; omega) x
          (((𝓕₂.spectralSequence.page r).d (s', t') (s' + r, t' - r + 1)).hom y) := by
  -- Both sides agree in the almost-cycle page of total degree `p + q + 1`.
  refine 𝓕₀.spectralSequencePageXIso_injective hr (n := p + q + 1) (by push_cast; omega) ?_
  rw [map_add, map_zsmul, 𝓕₀.spectralSequencePageXIso_d_apply hr (n := p + q) (by push_cast; omega),
    spectralSequencePageXIso_spectralSequenceProduct μ hμ hμF hr hs ht hp hq rfl,
    pageD_pageProduct μ hμ hμF rfl rfl hs rfl,
    spectralSequencePageXIso_spectralSequenceProduct (h := by omega),
    spectralSequencePageXIso_spectralSequenceProduct (h := by omega),
    spectralSequencePageXIso_d_apply, spectralSequencePageXIso_d_apply]

end SpectralSequence

section Naturality

/-- On elements, the morphism of spectral sequences induced by a filtered map `f` is, under the
identifications of the objects with the pages of almost cycles, the map of pages
`CochainComplex.SubmoduleFiltration.pageMap`, which applies `f` to a representative. -/
theorem spectralSequencePageXIso_spectralSequenceMap_apply
    {K L : CochainComplex (ModuleCat.{v} R) ℕ} {𝓕 : SubmoduleFiltration K}
    {𝓖 : SubmoduleFiltration L} (f : K ⟶ L)
    (hf : ∀ (s : ℤ) (n : ℕ) {x : K.X n}, x ∈ 𝓕.F s n → (f.f n).hom x ∈ 𝓖.F s n)
    {r : ℤ} (hr : 1 ≤ r) {s t : ℤ} {n : ℕ} (hn : s + t = n)
    (x : (𝓕.spectralSequence.page r).X (s, t)) :
    (𝓖.spectralSequencePageXIso hr s n t hn).hom.hom
        ((((spectralSequenceMap f hf).hom r hr).f (s, t)).hom x) =
      pageMap f hf r s n ((𝓕.spectralSequencePageXIso hr s n t hn).hom.hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (spectralSequencePageXIso_hom_naturality f hf hr s n t hn)) x

variable {K₁ K₂ K₀ L₁ L₂ L₀ : CochainComplex (ModuleCat.{v} R) ℕ}
  {𝓕₁ : SubmoduleFiltration K₁} {𝓕₂ : SubmoduleFiltration K₂} {𝓕₀ : SubmoduleFiltration K₀}
  {𝓖₁ : SubmoduleFiltration L₁} {𝓖₂ : SubmoduleFiltration L₂} {𝓖₀ : SubmoduleFiltration L₀}
  (μ : ∀ p q n : ℕ, p + q = n → K₁.X p →ₗ[R] K₂.X q →ₗ[R] K₀.X n)
  (hμ : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂.X q),
    (K₀.d n (n + 1)).hom (μ p q n h a b) =
      μ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₂.d q (q + 1)).hom b))
  (hμF : ∀ (s t : ℤ) (p q n : ℕ) (h : p + q = n) {a : K₁.X p} {b : K₂.X q},
    a ∈ 𝓕₁.F s p → b ∈ 𝓕₂.F t q → μ p q n h a b ∈ 𝓕₀.F (s + t) n)
  (ν : ∀ p q n : ℕ, p + q = n → L₁.X p →ₗ[R] L₂.X q →ₗ[R] L₀.X n)
  (hν : ∀ (p q n : ℕ) (h : p + q = n) (a : L₁.X p) (b : L₂.X q),
    (L₀.d n (n + 1)).hom (ν p q n h a b) =
      ν (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((L₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • ν p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((L₂.d q (q + 1)).hom b))
  (hνF : ∀ (s t : ℤ) (p q n : ℕ) (h : p + q = n) {a : L₁.X p} {b : L₂.X q},
    a ∈ 𝓖₁.F s p → b ∈ 𝓖₂.F t q → ν p q n h a b ∈ 𝓖₀.F (s + t) n)
  (f₁ : K₁ ⟶ L₁) (f₂ : K₂ ⟶ L₂) (f₀ : K₀ ⟶ L₀)
  (hf₁ : ∀ (s : ℤ) (n : ℕ) {x : K₁.X n}, x ∈ 𝓕₁.F s n → (f₁.f n).hom x ∈ 𝓖₁.F s n)
  (hf₂ : ∀ (s : ℤ) (n : ℕ) {x : K₂.X n}, x ∈ 𝓕₂.F s n → (f₂.f n).hom x ∈ 𝓖₂.F s n)
  (hf₀ : ∀ (s : ℤ) (n : ℕ) {x : K₀.X n}, x ∈ 𝓕₀.F s n → (f₀.f n).hom x ∈ 𝓖₀.F s n)
  (hfμ : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂.X q),
    (f₀.f n).hom (μ p q n h a b) = ν p q n h ((f₁.f p).hom a) ((f₂.f q).hom b))
  {r : ℤ} (hr : 1 ≤ r)

include hfμ in
/-- **The products on the pages of the spectral sequence are natural**: for filtered maps `f₁`,
`f₂`, `f₀` carrying the product `μ` to the product `ν`, `f₀ (μ a b) = ν (f₁ a) (f₂ b)`, the
morphisms of spectral sequences they induce carry the product of `μ` on page `r` to that of `ν`. -/
theorem spectralSequenceMap_spectralSequenceProduct {s t s' t' s'' t'' : ℤ} (hs : s + s' = s'')
    (ht : t + t' = t'') {p q : ℕ} (hp : s + t = p) (hq : s' + t' = q)
    (x : (𝓕₁.spectralSequence.page r).X (s, t))
    (y : (𝓕₂.spectralSequence.page r).X (s', t')) :
    (((spectralSequenceMap f₀ hf₀).hom r hr).f (s'', t'')).hom
        (spectralSequenceProduct μ hμ hμF hr hs ht hp hq x y) =
      spectralSequenceProduct ν hν hνF hr hs ht hp hq
        ((((spectralSequenceMap f₁ hf₁).hom r hr).f (s, t)).hom x)
        ((((spectralSequenceMap f₂ hf₂).hom r hr).f (s', t')).hom y) := by
  -- Both sides agree in the almost-cycle page of total degree `p + q`.
  refine 𝓖₀.spectralSequencePageXIso_injective hr (n := p + q) (by push_cast; omega) ?_
  rw [spectralSequencePageXIso_spectralSequenceMap_apply,
    spectralSequencePageXIso_spectralSequenceProduct (h := rfl),
    spectralSequencePageXIso_spectralSequenceProduct (h := rfl),
    spectralSequencePageXIso_spectralSequenceMap_apply,
    spectralSequencePageXIso_spectralSequenceMap_apply]
  exact pageMap_pageProduct _ _ _ _ _ _ _ _ _ _ _ _ hfμ r s s' s'' hs p q (p + q) rfl _ _

end Naturality

end SubmoduleFiltration

end CochainComplex
