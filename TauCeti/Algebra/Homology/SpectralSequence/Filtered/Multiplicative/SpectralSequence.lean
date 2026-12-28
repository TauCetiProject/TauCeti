/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.AlmostCycle.Comparison.Naturality
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.AlmostCycle.Comparison.PageHomology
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

The product on page `r + 1` is induced by the product on page `r`: the identification of the
cohomology of page `r` with page `r + 1` which is part of the structure of the spectral sequence
carries the cohomology classes of the classes of almost cycles of depth `r + 1`, and of their
products, to their classes on page `r + 1`
(`CochainComplex.SubmoduleFiltration.spectralSequenceProduct_liftCycles_homologyπ_iso_hom`). On the
pages of almost cycles, the same passage is
`CochainComplex.SubmoduleFiltration.pageSuccEquiv_pageProduct`.

## Main definitions

* `CochainComplex.SubmoduleFiltration.spectralSequenceProduct`: the product
  `E_r^{s,t} × E_r^{s',t'} → E_r^{s+s',t+t'}`.

## Main results

* `CochainComplex.SubmoduleFiltration.spectralSequencePageXIso_hom_spectralSequenceProduct`: on the
  pages of almost cycles it is `CochainComplex.SubmoduleFiltration.pageProduct`.
* `CochainComplex.SubmoduleFiltration.spectralSequence_d_spectralSequenceProduct`: the Leibniz rule
  `d_r (x y) = d_r(x) y + (-1)^(s+t) x d_r(y)` for `x ∈ E_r^{s,t}`.
* `CochainComplex.SubmoduleFiltration.spectralSequenceProduct_liftCycles_homologyπ_iso_hom`: the
  product on page `r + 1` is induced by the product on page `r`.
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
@[simp]
theorem spectralSequencePageXIso_hom_spectralSequenceProduct {s t s' t' s'' t'' : ℤ}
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
    {s₁ t₁ s₁' t₁' s₁'' t₁'' : ℤ}
    (hs₁ : s + r = s₁) (ht₁ : t - r + 1 = t₁)
    (hs₁' : s' + r = s₁') (ht₁' : t' - r + 1 = t₁')
    (hs₁'' : s'' + r = s₁'') (ht₁'' : t'' - r + 1 = t₁'')
    (x : (𝓕₁.spectralSequence.page r).X (s, t))
    (y : (𝓕₂.spectralSequence.page r).X (s', t')) :
    ((𝓕₀.spectralSequence.page r).d (s'', t'') (s₁'', t₁'')).hom
        (spectralSequenceProduct μ hμ hμF hr hs ht hp hq x y) =
      spectralSequenceProduct μ hμ hμF hr (p := p + 1) (by omega) (by omega)
          (by push_cast; omega) hq
          (((𝓕₁.spectralSequence.page r).d (s, t) (s₁, t₁)).hom x) y +
        (-1 : ℤ) ^ p • spectralSequenceProduct μ hμ hμF hr (q := q + 1) (by omega) (by omega) hp
          (by push_cast; omega) x
          (((𝓕₂.spectralSequence.page r).d (s', t') (s₁', t₁')).hom y) := by
  -- Both sides agree in the almost-cycle page of total degree `p + q + 1`.
  refine 𝓕₀.spectralSequencePageXIso_hom_injective hr (n := p + q + 1) (by push_cast; omega) ?_
  rw [map_add, map_zsmul, 𝓕₀.spectralSequencePageXIso_hom_d_apply hr (n := p + q) hs₁''
      (by push_cast; omega) (by push_cast; omega),
    spectralSequencePageXIso_hom_spectralSequenceProduct μ hμ hμF hr hs ht hp hq rfl,
    pageD_pageProduct μ hμ hμF hs₁ hs₁' hs hs₁'',
    spectralSequencePageXIso_hom_spectralSequenceProduct (h := by omega),
    spectralSequencePageXIso_hom_spectralSequenceProduct (h := by omega),
    spectralSequencePageXIso_hom_d_apply _ _ hs₁ hp (by push_cast; omega),
    spectralSequencePageXIso_hom_d_apply _ _ hs₁' hq (by push_cast; omega)]

/-- **The product on page `r + 1` is induced by the product on page `r`.** For almost cycles `a`
and `b` of depth `r + 1`, whose classes on page `r` are `d_r`-cycles, the identification of the
cohomology of page `r` with page `r + 1` which is part of the structure of the spectral sequence
carries the cohomology class of the class of the product `a b` to the product on page `r + 1` of the
images of the cohomology classes of the classes of `a` and `b`. -/
theorem spectralSequenceProduct_liftCycles_homologyπ_iso_hom {s t s' t' s'' t'' : ℤ}
    (hs : s + s' = s'') (ht : t + t' = t'') {p q : ℕ} (hp : s + t = p) (hq : s' + t' = q)
    (a : 𝓕₁.almostCycles (r + 1) s p) (b : 𝓕₂.almostCycles (r + 1) s' q) :
    spectralSequenceProduct μ hμ hμF (r := r + 1) (by omega) hs ht hp hq
        (((𝓕₁.spectralSequence.page r).liftCycles
            (ModuleCat.ofHom (Submodule.mkQ _ ∘ₗ
                Submodule.inclusion (𝓕₁.almostCycles_succ_le r s p)) ≫
              (𝓕₁.spectralSequencePageXIso hr s p t hp).inv) _ rfl
            (𝓕₁.ofHom_mkQ_comp_inclusion_spectralSequencePageXIso_inv_d hr s p t hp _) ≫
          (𝓕₁.spectralSequence.page r).homologyπ (s, t) ≫
          (𝓕₁.spectralSequence.iso r (r + 1) (s, t) rfl hr).hom).hom a)
        (((𝓕₂.spectralSequence.page r).liftCycles
            (ModuleCat.ofHom (Submodule.mkQ _ ∘ₗ
                Submodule.inclusion (𝓕₂.almostCycles_succ_le r s' q)) ≫
              (𝓕₂.spectralSequencePageXIso hr s' q t' hq).inv) _ rfl
            (𝓕₂.ofHom_mkQ_comp_inclusion_spectralSequencePageXIso_inv_d hr s' q t' hq _) ≫
          (𝓕₂.spectralSequence.page r).homologyπ (s', t') ≫
          (𝓕₂.spectralSequence.iso r (r + 1) (s', t') rfl hr).hom).hom b) =
      ((𝓕₀.spectralSequence.page r).liftCycles
          (ModuleCat.ofHom (Submodule.mkQ _ ∘ₗ
              Submodule.inclusion (𝓕₀.almostCycles_succ_le r s'' (p + q))) ≫
            (𝓕₀.spectralSequencePageXIso hr s'' (p + q) t'' (by push_cast; omega)).inv) _ rfl
          (𝓕₀.ofHom_mkQ_comp_inclusion_spectralSequencePageXIso_inv_d hr s'' (p + q) t''
            (by push_cast; omega) _) ≫
        (𝓕₀.spectralSequence.page r).homologyπ (s'', t'') ≫
        (𝓕₀.spectralSequence.iso r (r + 1) (s'', t'') rfl hr).hom).hom
        (almostCyclesProduct μ hμ hμF (r + 1) s s' s'' hs p q (p + q) rfl a b) := by
  -- Both sides agree in the almost-cycle page of total degree `p + q`, where they are the class of
  -- the product `a b`.
  have key {K : CochainComplex (ModuleCat.{v} R) ℕ} (𝓕 : SubmoduleFiltration K) (s t : ℤ) (n : ℕ)
      (hn : s + t = n) (x : 𝓕.almostCycles (r + 1) s n) :
      (𝓕.spectralSequencePageXIso (r := r + 1) (by omega) s n t hn).hom.hom
        (((𝓕.spectralSequence.page r).liftCycles
            (ModuleCat.ofHom (Submodule.mkQ _ ∘ₗ
                Submodule.inclusion (𝓕.almostCycles_succ_le r s n)) ≫
              (𝓕.spectralSequencePageXIso hr s n t hn).inv) _ rfl
            (𝓕.ofHom_mkQ_comp_inclusion_spectralSequencePageXIso_inv_d hr s n t hn _) ≫
          (𝓕.spectralSequence.page r).homologyπ (s, t) ≫
          (𝓕.spectralSequence.iso r (r + 1) (s, t) rfl hr).hom).hom x) =
        Submodule.Quotient.mk x := by
    simpa only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      Submodule.mkQ_apply] using
      congr(($(𝓕.liftCycles_homologyπ_spectralSequence_iso_hom hr s n t hn _ rfl)).hom x)
  refine 𝓕₀.spectralSequencePageXIso_hom_injective (r := r + 1) (by omega) (n := p + q)
    (by push_cast; omega) ?_
  rw [spectralSequencePageXIso_hom_spectralSequenceProduct μ hμ hμF _ hs ht hp hq rfl, key, key,
    key, pageProduct_mk]

end SpectralSequence

section Naturality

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
  refine 𝓖₀.spectralSequencePageXIso_hom_injective hr (n := p + q) (by push_cast; omega) ?_
  rw [spectralSequencePageXIso_hom_spectralSequenceMap_apply,
    spectralSequencePageXIso_hom_spectralSequenceProduct (h := rfl),
    spectralSequencePageXIso_hom_spectralSequenceProduct (h := rfl),
    spectralSequencePageXIso_hom_spectralSequenceMap_apply,
    spectralSequencePageXIso_hom_spectralSequenceMap_apply]
  exact pageMap_pageProduct _ _ _ _ _ _ _ _ _ _ _ _ hfμ r s s' s'' hs p q (p + q) rfl _ _

end Naturality

end SubmoduleFiltration

end CochainComplex
