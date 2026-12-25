/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.Topology.CWComplex.Classical.CellularApproximation

/-!
# Whitehead's theorem for cellular maps

A cellular map `g : X → Y` of CW complexes which is a weak homotopy equivalence has a cellular
homotopy inverse `k`, and the homotopies from `g ∘ k` and `k ∘ g` to the identities can be chosen
to carry the `n`-skeleton into the `(n + 1)`-skeleton for every `n`
(`ContinuousMap.IsWeakHomotopyEquivalence.exists_homotopyInverse_mapsTo_skeletonLT`). This combines
Whitehead's theorem with the cellular approximation of maps and of homotopies. It is the form in
which a weak homotopy equivalence of CW complexes acts on constructions made from the skeletal
filtrations, such as spectral sequences.

In the same way, a map `γ : X → B` from a CW complex lifts, up to homotopy, through every weak
homotopy equivalence `γ' : Y → B` from a CW complex to a cellular map `X → Y`
(`ContinuousMap.IsWeakHomotopyEquivalence.exists_comp_homotopic_mapsTo_skeletonLT`).

## Main results

* `ContinuousMap.IsWeakHomotopyEquivalence.exists_homotopyInverse_mapsTo_skeletonLT`: cellular
  homotopy inverses of cellular weak homotopy equivalences.
* `ContinuousMap.IsWeakHomotopyEquivalence.exists_comp_homotopic_mapsTo_skeletonLT`: cellular lifts
  through a CW approximation.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Theorems 4.5 and 4.8 and Proposition 4.22.
-/

public section

open Set Topology Topology.RelCWComplex TauCeti

universe u v

namespace ContinuousMap.IsWeakHomotopyEquivalence

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)]

/-- **Cellular homotopy inverses.** A weak homotopy equivalence `g : X → Y` of CW complexes which
carries skeleta into skeleta of the same dimension has a homotopy inverse `k` which does so too, and
the homotopies from `g ∘ k` and from `k ∘ g` to the identities can be chosen to carry
`skeletonLT univ n` into `skeletonLT univ (n + 1)` for every `n`. -/
theorem exists_homotopyInverse_mapsTo_skeletonLT {g : C(X, Y)} (hg : g.IsWeakHomotopyEquivalence)
    (hgc : ∀ n : ℕ, MapsTo g (skeletonLT (univ : Set X) n) (skeletonLT (univ : Set Y) n)) :
    ∃ (k : C(Y, X)) (H : (g.comp k).Homotopy (ContinuousMap.id Y))
      (K : (k.comp g).Homotopy (ContinuousMap.id X)),
      (∀ n : ℕ, MapsTo k (skeletonLT (univ : Set Y) n) (skeletonLT (univ : Set X) n)) ∧
      (∀ (n : ℕ) t y, y ∈ skeletonLT (univ : Set Y) n →
        H (t, y) ∈ skeletonLT (univ : Set Y) ((n + 1 : ℕ) : ℕ∞)) ∧
      ∀ (n : ℕ) t x, x ∈ skeletonLT (univ : Set X) n →
        K (t, x) ∈ skeletonLT (univ : Set X) ((n + 1 : ℕ) : ℕ∞) := by
  have hsuccX (n : ℕ) :
      (skeletonLT (univ : Set X) n : Set X) ⊆ skeletonLT (univ : Set X) ((n + 1 : ℕ) : ℕ∞) :=
    skeletonLT_mono (by exact_mod_cast n.le_succ)
  have hsuccY (n : ℕ) :
      (skeletonLT (univ : Set Y) n : Set Y) ⊆ skeletonLT (univ : Set Y) ((n + 1 : ℕ) : ℕ∞) :=
    skeletonLT_mono (by exact_mod_cast n.le_succ)
  have hr := hg.homotopyEquiv.right_inv
  have hl := hg.homotopyEquiv.left_inv
  rw [homotopyEquiv_toFun] at hr hl
  obtain ⟨k, hk, hkk⟩ := exists_homotopic_mapsTo_skeletonLT_univ hg.homotopyEquiv.invFun
  have hgk : (g.comp k).Homotopic (ContinuousMap.id Y) :=
    ((Homotopic.refl g).comp hkk.symm).trans hr
  have hkg : (k.comp g).Homotopic (ContinuousMap.id X) :=
    (hkk.symm.comp (Homotopic.refl g)).trans hl
  obtain ⟨H, hH⟩ := exists_homotopy_mapsTo_skeletonLT_succ_univ
    (g₀ := g.comp k) (fun n _ hx ↦ hsuccY n (hgc n (hk n hx))) (fun n _ hx ↦ hsuccY n hx) hgk
  obtain ⟨K, hK⟩ := exists_homotopy_mapsTo_skeletonLT_succ_univ
    (g₀ := k.comp g) (fun n _ hx ↦ hsuccX n (hk n (hgc n hx))) (fun n _ hx ↦ hsuccX n hx) hkg
  exact ⟨k, H, K, hk, hH, hK⟩

/-- **Cellular lifts through a weak homotopy equivalence.** If `γ' : Y → B` is a weak homotopy
equivalence from a CW complex, then every map `γ : X → B` from a CW complex is homotopic to `γ' ∘ ψ`
for a map `ψ : X → Y` which carries skeleta into skeleta of the same dimension. -/
theorem exists_comp_homotopic_mapsTo_skeletonLT {B : Type v} [TopologicalSpace B]
    {γ' : C(Y, B)} (hγ' : γ'.IsWeakHomotopyEquivalence) (γ : C(X, B)) :
    ∃ ψ : C(X, Y), (γ'.comp ψ).Homotopic γ ∧
      ∀ n : ℕ, MapsTo ψ (skeletonLT (univ : Set X) n) (skeletonLT (univ : Set Y) n) := by
  obtain ⟨φ, hφ⟩ := hγ'.exists_comp_homotopic γ
  obtain ⟨ψ, hψ, hφψ⟩ := exists_homotopic_mapsTo_skeletonLT_univ φ
  exact ⟨ψ, ((Homotopic.refl γ').comp hφψ.symm).trans hφ, hψ⟩

end ContinuousMap.IsWeakHomotopyEquivalence
