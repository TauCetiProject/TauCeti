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
  have himage : Subtype.val '' (L.comap (W.subtype.restrictScalars R) : Set W) =
      (L ∩ W : Set V) := by
    simpa using Set.image_preimage_eq_inter_range (f := W.subtype) (t := (L : Set V))
  have hspan := span_val_image_eq_iff W (L.comap (W.subtype.restrictScalars R) : Set W)
  rw [himage] at hspan
  have := IsLattice.comap (A := A) L W.subtype W.injective_subtype
  exact ⟨fun h ↦ (hspan.2 h.span_eq_top).ge,
    fun h ↦ ⟨hspan.1 ((span_le.2 Set.inter_subset_right).antisymm h)⟩⟩

end Submodule
