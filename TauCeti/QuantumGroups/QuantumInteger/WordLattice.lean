/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Factorial
public import TauCeti.RepresentationTheory.Crystal.Basis.WordLattice
import TauCeti.QuantumGroups.QuantumInteger.Semilinear

/-!
# Lattices spanned by words in quantum divided powers

Let `V` be a vector space over a field `K` with a family of operators `bᵢ` and parameters `pᵢ ∈ K`,
and let `A` be a semiring acting on `V` through `K`. The words in the divided powers `bᵢ^(n)` for
the parameters `pᵢ`, applied to a vector `z`, span an `A`-lattice, `TauCeti.wordLattice`. The
integral forms of highest-weight modules over a quantized enveloping algebra are of this kind.

## Main results

* `TauCeti.map_iSup_wordLattice_quantumDividedPower`: a linear map that intertwines two families of
  operators carries the lattices of one family to those of the other.
-/

public section

namespace TauCeti

/-- Let the `K`-linear map `g` satisfy `g ∘ bᵢ = b'ᵢ ∘ g` for all `i`. Then `g` carries the `A`-span
of the words in the divided powers of the `bᵢ` on the `z j` with `j ∈ s` onto the `A`-span of the
words in the divided powers of the `b'ᵢ` on the `g (z j)`. -/
theorem map_iSup_wordLattice_quantumDividedPower {ι K A V W J : Type*} [Field K]
    [Semiring A] [SMul A K]
    [AddCommMonoid V] [Module K V] [Module A V] [IsScalarTower A K V]
    [AddCommMonoid W] [Module K W] [Module A W] [IsScalarTower A K W]
    (p : ι → K) {b : ι → Module.End K V} {b' : ι → Module.End K W} (g : V →ₗ[K] W)
    (hg : ∀ i v, g (b i v) = b' i (g v)) (s : Set J) (z : J → V) :
    (⨆ j ∈ s, wordLattice A (fun k : ι × ℕ => quantumDividedPower (p k.1) (b k.1) k.2) (z j)).map
        (g.restrictScalars A) =
      ⨆ j ∈ s, wordLattice A (fun k : ι × ℕ => quantumDividedPower (p k.1) (b' k.1) k.2)
        (g (z j)) := by
  refine map_iSup_wordLattice g (fun k v => ?_) s z
  simpa only [Module.End.smul_def, RingHom.id_apply] using
    g.map_quantumDividedPower_smul (x := b k.1) (x' := b' k.1)
      (fun v => by rw [Module.End.smul_def, Module.End.smul_def, hg]) (p k.1) k.2 v

end TauCeti
