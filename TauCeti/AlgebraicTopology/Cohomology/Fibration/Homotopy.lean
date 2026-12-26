/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.Naturality
public import TauCeti.Topology.Homotopy.FiberHomotopyEquiv.Basic
import TauCeti.AlgebraicTopology.Cohomology.FilteredSpace.Homotopy

/-!
# Homotopy invariance of the cohomological Serre spectral sequence

Let `p : E ⟶ B` and `p' : E' ⟶ B'` be maps to spaces carrying relative CW complexes `C ⊆ B` and
`C' ⊆ B'`. A map `f : E ⟶ E'` over a cellular map `g : B ⟶ B'` induces a morphism of cohomological
Serre spectral sequences (`TauCeti.TopCat.serreCohomologySpectralSequenceMap`). This file compares
the morphisms induced by two such maps `f₀` and `f₁` that are homotopic. No fibration hypothesis is
needed.

* **Homotopies raising the skeleta.** Let `H` be a homotopy from `f₀` to `f₁` such that `p' ∘ H`
  carries the part of `E` over the `n`-skeleton of `C` into the `(n + s)`-skeleton of `C'` for every
  `n`, and the part over the base `D` of `C` into the base `D'` of `C'`. Then `f₀` and `f₁` induce
  the same map on the pages `E_r` with `r ≥ s + 1`
  (`TauCeti.TopCat.serreCohomologySpectralSequenceMap_hom_eq_of_homotopy`).
  The condition on `D` matters only for `s ≥ 2`: for `s ≤ 1` it follows from the others.
* **Cellular homotopies.** If `p' ∘ H` carries the part of `E` over the `n`-skeleton of `C` into the
  `(n + 1)`-skeleton of `C'` for every `n ≥ -1`, the maps agree from `E₂` on
  (`TauCeti.TopCat.serreCohomologySpectralSequenceMap_hom_eq_of_mapsTo_skeletonLT_succ`).
  This holds in particular when `H` covers a homotopy from `g₀` to `g₁` which carries the
  `n`-skeleton into the `(n + 1)`-skeleton for every `n ≥ -1`. The bound at `-1` sends
  the relative base `D` into the target zero-skeleton.
* **Homotopies over the base.** If `f₀` and `f₁` cover the same map `g`, and `H` covers the constant
  homotopy at `g`, the two morphisms of spectral sequences are equal on every page
  (`TauCeti.TopCat.serreCohomologySpectralSequenceMap_eq_of_homotopy`).

Consequently a homotopy equivalence `E ⟶ E'` over a cellular map, whose inverse preserves the
preimages of the skeleta and whose two homotopies preserve the preimages of the relative bases
and raise the skeleta by at most `s`, induces
isomorphisms on the pages `E_r` with `r ≥ s + 1`
(`TauCeti.TopCat.isIso_serreCohomologySpectralSequenceMap_hom_of_homotopy`), and a fibre homotopy
equivalence over `B` induces an isomorphism of spectral sequences
(`TauCeti.FiberHomotopyEquiv.isIso_serreCohomologySpectralSequenceMapOver`).

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 5.1.
-/

public section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TauCeti

namespace TopCat

variable {E B E' B' : _root_.TopCat.{u}} [T2Space B] [T2Space B'] {C D : Set B}
  [RelCWComplex C D] {C' D' : Set B'} [RelCWComplex C' D'] {p : E ⟶ B} {p' : E' ⟶ B'}
  (R : Type u) [Ring R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)

section Homotopy

variable {f₀ f₁ : E ⟶ E'} {g₀ g₁ : B ⟶ B'}

/-- **Homotopies raising the skeleta by `s` induce equal maps from page `s + 1` on.** Let
`f₀ f₁ : E ⟶ E'` lie over cellular maps `g₀ g₁ : B ⟶ B'`, and let `H` be a homotopy from `f₀` to
`f₁` such that, at every time, `p' ∘ H` carries the part of `E` over the `n`-skeleton of `C` into
the `(n + s)`-skeleton of `C'` for every `n`, and the part over the base `D` of `C` into the base
`D'` of `C'`. Then `f₀` and `f₁` induce the same map on every page `E_r` with `r ≥ s + 1` of the
cohomological Serre spectral sequences. The condition on `D` matters only for `s ≥ 2`; for `s = 1`
see `serreCohomologySpectralSequenceMap_hom_eq_of_mapsTo_skeletonLT_succ`. -/
theorem serreCohomologySpectralSequenceMap_hom_eq_of_homotopy (H : TopCat.Homotopy f₀ f₁)
    (hfg₀ : f₀ ≫ p' = p ≫ g₀) (hg₀ : ∀ n : ℕ, MapsTo g₀ (skeletonLT C n) (skeletonLT C' n))
    (hfg₁ : f₁ ≫ p' = p ≫ g₁) (hg₁ : ∀ n : ℕ, MapsTo g₁ (skeletonLT C n) (skeletonLT C' n))
    (s : ℕ) (hD : ∀ τ e, p e ∈ D → p' (H (τ, e)) ∈ D')
    (hH : ∀ (n : ℕ) τ e, p e ∈ skeletonLT C n →
      p' (H (τ, e)) ∈ skeletonLT C' ((n + s : ℕ) : ℕ∞))
    (r : ℤ) (hr : s + 1 ≤ r) :
    (serreCohomologySpectralSequenceMap C C' R k M hfg₀ hg₀).hom r (by lia) =
      (serreCohomologySpectralSequenceMap C C' R k M hfg₁ hg₁).hom r (by lia) :=
  filteredSpaceCohomologySpectralSequenceMap_hom_eq_of_homotopy _ k M _ _ H _ _ s
    (fun q τ _ he ↦ mapsTo_preimageSkeleton_add (f := fun e ↦ H (τ, e)) (hD τ)
      (fun n ↦ hH n τ) q he) r (by lia) hr

/-- **Homotopies over a map of the bases induce equal morphisms.** Let `f₀ f₁ : E ⟶ E'` lie over the
same cellular map `g : B ⟶ B'`. If they are homotopic through maps over `g`, they induce the same
morphism of cohomological Serre spectral sequences, on every page. -/
theorem serreCohomologySpectralSequenceMap_eq_of_homotopy {g : B ⟶ B'} (H : TopCat.Homotopy f₀ f₁)
    (hfg₀ : f₀ ≫ p' = p ≫ g) (hfg₁ : f₁ ≫ p' = p ≫ g)
    (hg : ∀ n : ℕ, MapsTo g (skeletonLT C n) (skeletonLT C' n))
    (hH : ∀ τ e, p' (H (τ, e)) = g (p e)) :
    serreCohomologySpectralSequenceMap C C' R k M hfg₀ hg =
      serreCohomologySpectralSequenceMap C C' R k M hfg₁ hg :=
  filteredSpaceCohomologySpectralSequenceMap_eq_of_homotopy _ k M _ _ H
    (fun q τ _ he ↦ mapsTo_preimageSkeleton_of_mapsTo_skeletonLT (f := fun e ↦ H (τ, e))
      (funext (hH τ)) hg q he) _ _

end Homotopy

section Cellular

variable {f₀ f₁ : E ⟶ E'} {g₀ g₁ : B ⟶ B'}

/-- **Cellularly homotopic maps agree from the second page on.** Let `f₀ f₁ : E ⟶ E'` lie over
cellular maps `g₀ g₁ : B ⟶ B'`, and let `H` be a homotopy from `f₀` to `f₁` such that, at every
time, `p' ∘ H` carries the part of `E` over the `n`-skeleton of `C` into the `(n + 1)`-skeleton of
`C'` for every `n ≥ -1`. In particular, the part over `D` must map into the target zero-skeleton.
Under this bound the homotopy automatically carries the part over `D` into `D'`. Then `f₀` and `f₁`
induce the same map on each page `E_r` with `r ≥ 2` of the cohomological Serre sequences. -/
theorem serreCohomologySpectralSequenceMap_hom_eq_of_mapsTo_skeletonLT_succ
    (H : TopCat.Homotopy f₀ f₁)
    (hfg₀ : f₀ ≫ p' = p ≫ g₀) (hg₀ : ∀ n : ℕ, MapsTo g₀ (skeletonLT C n) (skeletonLT C' n))
    (hfg₁ : f₁ ≫ p' = p ≫ g₁) (hg₁ : ∀ n : ℕ, MapsTo g₁ (skeletonLT C n) (skeletonLT C' n))
    (hH : ∀ (n : ℕ) τ e, p e ∈ skeletonLT C n →
      p' (H (τ, e)) ∈ skeletonLT C' ((n + 1 : ℕ) : ℕ∞))
    (r : ℤ) (hr : 2 ≤ r) :
    (serreCohomologySpectralSequenceMap C C' R k M hfg₀ hg₀).hom r (by lia) =
      (serreCohomologySpectralSequenceMap C C' R k M hfg₁ hg₁).hom r (by lia) := by
  refine serreCohomologySpectralSequenceMap_hom_eq_of_homotopy R k M H hfg₀ hg₀ hfg₁ hg₁ 1
    (fun τ e he ↦ ?_) hH r (by lia)
  -- `p' ∘ H` moves `e` along a path in the `0`-skeleton of `C'` which starts in the base.
  have hb : p e ∈ skeletonLT C ((0 : ℕ) : ℕ∞) := Subcomplex.base_subset _ he
  have h₀ : p' (H (0, e)) ∈ D' := by
    have h := hg₀ 0 hb
    rw [← TopCat.comp_app, ← hfg₀] at h
    simpa [skeletonLT_zero_eq_base] using h
  exact forall_mem_of_subset_skeletonLT_one (C := C') (skeletonLT C' 1).base_subset
    (by simpa using isClosedBase C') (by simp)
    ⟨fun t ↦ p' (H (t, e)), by fun_prop⟩ (fun t ↦ by simpa using hH 0 t e hb) h₀ τ

end Cellular

section Equivalence

/-- **A homotopy equivalence of total spaces raising the skeleta by `s` induces isomorphisms from
page `s + 1` on.** Let `f : E ⟶ E'` lie over a cellular map `g : B ⟶ B'`, and let `f' : E' ⟶ E`
carry the part of `E'` over the `n`-skeleton of `C'` into the part of `E` over the `n`-skeleton of
`C` for every `n`. If `f ≫ f'` and `f' ≫ f` are homotopic to the identities through homotopies
which, at every time, carry the part over the `n`-skeleton into the part over the
`(n + s)`-skeleton for every `n`, and the part over the base of the relative CW complex into itself,
then `f` induces an isomorphism on every page `E_r` with `r ≥ s + 1` of the cohomological Serre
spectral sequences. -/
theorem isIso_serreCohomologySpectralSequenceMap_hom_of_homotopy {f : E ⟶ E'} {g : B ⟶ B'}
    {f' : E' ⟶ E} (hfg : f ≫ p' = p ≫ g)
    (hg : ∀ n : ℕ, MapsTo g (skeletonLT C n) (skeletonLT C' n))
    (hf' : ∀ (n : ℕ) e, p' e ∈ skeletonLT C' n → p (f' e) ∈ skeletonLT C n)
    (H : TopCat.Homotopy (f ≫ f') (𝟙 E)) (H' : TopCat.Homotopy (f' ≫ f) (𝟙 E')) (s : ℕ)
    (hD : ∀ τ e, p e ∈ D → p (H (τ, e)) ∈ D)
    (hH : ∀ (n : ℕ) τ e, p e ∈ skeletonLT C n → p (H (τ, e)) ∈ skeletonLT C ((n + s : ℕ) : ℕ∞))
    (hD' : ∀ τ e, p' e ∈ D' → p' (H' (τ, e)) ∈ D')
    (hH' : ∀ (n : ℕ) τ e, p' e ∈ skeletonLT C' n →
      p' (H' (τ, e)) ∈ skeletonLT C' ((n + s : ℕ) : ℕ∞))
    (r : ℤ) (hr : s + 1 ≤ r) :
    IsIso ((serreCohomologySpectralSequenceMap C C' R k M hfg hg).hom r (by lia)) :=
  isIso_filteredSpaceCohomologySpectralSequenceMap_hom_of_homotopy _ k M _ _ f _ f'
    (fun q e he ↦ by rw [mem_preimageSkeleton_iff] at he ⊢; exact hf' _ _ he) H H' s
    (fun q τ _ he ↦ mapsTo_preimageSkeleton_add (f := fun e ↦ H (τ, e)) (hD τ)
      (fun n ↦ hH n τ) q he)
    (fun q τ _ he ↦ mapsTo_preimageSkeleton_add (f := fun e ↦ H' (τ, e)) (hD' τ)
      (fun n ↦ hH' n τ) q he) r (by lia) hr

variable (C) in
/-- **A fibre homotopy equivalence induces an isomorphism of cohomological Serre spectral
sequences.** For a fibre homotopy equivalence `Φ` over `B` between `p` and `p'`, the morphism of
cohomological Serre spectral sequences induced by its forward map is an isomorphism of spectral
sequences. No fibration hypothesis is needed. -/
theorem _root_.TauCeti.FiberHomotopyEquiv.isIso_serreCohomologySpectralSequenceMapOver
    {p' : E' ⟶ B} (Φ : FiberHomotopyEquiv p.hom p'.hom) :
    IsIso (serreCohomologySpectralSequenceMapOver C R k M (f := _root_.TopCat.ofHom Φ.toFun)
      (_root_.TopCat.hom_ext Φ.comp_toFun)) := by
  obtain ⟨H⟩ := Φ.left_inv
  obtain ⟨H'⟩ := Φ.right_inv
  exact isIso_filteredSpaceCohomologySpectralSequenceMap_of_homotopy _ k M _ _ _ _
    (_root_.TopCat.ofHom Φ.invFun)
    (mapsTo_preimageSkeleton _ (DFunLike.congr_fun Φ.comp_invFun)) H.toHomotopy H'.toHomotopy
    (fun q τ _ he ↦ mapsTo_preimageSkeleton (fun e ↦ H (τ, e)) (apply_homotopyWith H τ) q he)
    (fun q τ _ he ↦ mapsTo_preimageSkeleton (fun e ↦ H' (τ, e)) (apply_homotopyWith H' τ) q he)

end Equivalence

end TopCat

end TauCeti
