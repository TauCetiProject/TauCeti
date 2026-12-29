/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full

/-!
# The part of a lattice in a subspace

Let `L` be an `R`-lattice in an `A`-module `V`, with `R` Noetherian. The part of `L` in an
`A`-submodule `W` is a lattice in `W`. It is a full lattice exactly when `W` is spanned by
vectors of `L`. When `A` is the fraction field of `R` and `L` is full, every `W` is
(`Submodule.isFullLattice_comap`); for `ℤ`-lattices in real vector spaces this is a condition
on `W`, which fails for a line of irrational slope in `ℝ²` and `L = ℤ²`.

## Main statements

* `Submodule.IsLattice.comap`: the preimage of a lattice under an injective linear map is a
  lattice.
* `Submodule.isFullLattice_comap_subtype_iff`: the part of `L` in `W` is a full lattice in `W`
  exactly when `W` lies in the `A`-span of `L ∩ W`.
-/

public section

namespace Submodule

variable {R A V : Type*} [CommRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A]
  [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]

/-- Over a Noetherian ring, the preimage of a lattice under an injective linear map is a lattice.
The lattice need not be full. -/
theorem IsLattice.comap {W : Type*} [AddCommGroup W] [Module R W] [Module A W]
    [IsScalarTower R A W] (L : Submodule R V) [L.IsLattice A] (f : W →ₗ[A] V)
    (hf : Function.Injective f) : (L.comap (f.restrictScalars R)).IsLattice A where
  fg := fg_of_fg_map_injective (f.restrictScalars R) hf
    (IsLattice.mono A (map_comap_le _ L)).fg
  linearIndepOn _ hs h :=
    (IsLattice.linearIndependent A L (fun x ↦ hs x.property)
      (h.map' (f.restrictScalars R) (LinearMap.ker_eq_bot.2 hf))).of_comp f

/-- The part of a lattice `L` in a subspace `W` is a full lattice in `W` exactly when `W` is
spanned by vectors of `L`. -/
theorem isFullLattice_comap_subtype_iff {L : Submodule R V} [L.IsLattice A] {W : Submodule A V} :
    (L.comap (W.subtype.restrictScalars R)).IsFullLattice A ↔ W ≤ span A (L ∩ W : Set V) := by
  have hspan : (span A (L.comap (W.subtype.restrictScalars R) : Set W)).map W.subtype =
      span A (L ∩ W : Set V) := by
    rw [map_span]
    congr 1
    ext x
    simp [and_comm]
  rw [← hspan]
  constructor
  · intro h
    rw [h.span_eq_top, map_subtype_top]
  · intro h
    have := IsLattice.comap (A := A) L W.subtype W.injective_subtype
    refine ⟨eq_top_iff.2 fun x _ ↦ ?_⟩
    obtain ⟨y, hy, hyx⟩ := h x.property
    rwa [← W.injective_subtype hyx]

end Submodule
