/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Normalizer
public import TauCeti.Algebra.Lie.Basic

/-!
# Centralizers in Lie algebras

The centralizer of a subset `s` of a Lie algebra `L` consists of the elements of `L` that commute
with every element of `s`. It is a Lie subalgebra of `L`, by the Leibniz rule. For a single element
`y` it is `TauCeti.lieAnnihilator R L y`, the annihilator of `y` for the adjoint action. The
centralizer of a Lie subalgebra `H` is contained in the normalizer of `H`, and its underlying
submodule is the space of invariants of `H` in `L`. Extension of scalars of centralizers is studied
in `TauCeti.Algebra.Lie.BaseChange.Centralizer`.

For an ideal of `L` the centralizer is again an ideal, namely the kernel of the action of `L` on it
(`LieIdeal.mem_module_ker_iff`).

## Main definitions

* `LieSubalgebra.centralizer`: the centralizer of a subset, as a Lie subalgebra.

## Main results

* `LieSubalgebra.mem_centralizer_iff`: membership in the centralizer.
* `LieSubalgebra.centralizer_singleton`, `LieSubalgebra.centralizer_insert`,
  `LieSubalgebra.centralizer_union`: the centralizer of `{y}` is the annihilator of `y`, and a union
  has the intersection of the centralizers as its centralizer.
* `LieSubalgebra.toSubmodule_centralizer_eq_iInf_ker_ad`: the centralizer of `s` is the intersection
  of the kernels of `ad y`, for `y ∈ s`.
* `LieSubalgebra.centralizer_univ`: the centralizer of `L` is the centre.
* `LieSubalgebra.subset_centralizer_comm`: `s` centralizes `t` exactly when `t` centralizes `s`.
* `LieSubalgebra.centralizer_span`, `LieSubalgebra.centralizer_lieSpan`: a subset has the same
  centralizer as the submodule and as the Lie subalgebra that it generates.
* `LieSubalgebra.centralizer_antitone`, `LieSubalgebra.centralizer_le_normalizer`: the centralizer
  reverses inclusions, and that of a Lie subalgebra is contained in the normalizer.
* `LieSubalgebra.toSubmodule_centralizer`: the centralizer of a Lie subalgebra consists of its
  invariants in `L`.
-/

public section

namespace LieSubalgebra

variable (R : Type*) {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The centralizer of a subset `s` of `L`, as a Lie subalgebra of `L`: the elements that commute
with every element of `s`. -/
def centralizer (s : Set L) : LieSubalgebra R L where
  carrier := {x | ∀ y ∈ s, ⁅y, x⁆ = 0}
  add_mem' ha hb y hy := by rw [lie_add, ha y hy, hb y hy, add_zero]
  zero_mem' y _ := lie_zero y
  smul_mem' c x hx y hy := by rw [lie_smul, hx y hy, smul_zero]
  lie_mem' ha hb y hy := by rw [leibniz_lie, ha y hy, hb y hy, zero_lie, lie_zero, add_zero]

variable {R}

@[simp]
theorem mem_centralizer_iff {s : Set L} {x : L} : x ∈ centralizer R s ↔ ∀ y ∈ s, ⁅y, x⁆ = 0 :=
  Iff.rfl

variable (R) in
/-- Every element centralizes the empty set. -/
@[simp]
theorem centralizer_empty : centralizer R (∅ : Set L) = ⊤ := by
  ext
  simp

variable (R) in
/-- The centralizer of a single element is its annihilator for the adjoint action. -/
theorem centralizer_singleton (y : L) : centralizer R {y} = TauCeti.lieAnnihilator R L y := by
  ext x
  rw [mem_centralizer_iff, Set.forall_mem_singleton, TauCeti.mem_lieAnnihilator_iff_lie_eq_zero]

variable (R) in
/-- The centralizer of a union is the intersection of the centralizers. -/
theorem centralizer_union (s t : Set L) :
    centralizer R (s ∪ t) = centralizer R s ⊓ centralizer R t := by
  ext x
  simp only [mem_centralizer_iff, LieSubalgebra.mem_inf, Set.forall_mem_union]

variable (R) in
/-- Adding an element `y` to a set intersects the centralizer with the annihilator of `y`. -/
theorem centralizer_insert (y : L) (s : Set L) :
    centralizer R (insert y s) = TauCeti.lieAnnihilator R L y ⊓ centralizer R s := by
  rw [Set.insert_eq, centralizer_union, centralizer_singleton]

variable (R) in
/-- The underlying submodule of the centralizer of `s` is the intersection of the kernels of `ad y`,
for `y ∈ s`. -/
theorem toSubmodule_centralizer_eq_iInf_ker_ad (s : Set L) :
    (centralizer R s).toSubmodule = ⨅ y : s, (LieAlgebra.ad R L (y : L)).ker := by
  ext
  simp

variable (R L) in
/-- The centralizer of the whole Lie algebra is its centre. -/
@[simp]
theorem centralizer_univ :
    centralizer R (Set.univ : Set L) = (LieAlgebra.center R L).toLieSubalgebra := by
  ext x
  simp [LieModule.mem_maxTrivSubmodule]

/-- Two subsets centralize each other as soon as one of them centralizes the other. -/
theorem subset_centralizer_comm {s t : Set L} :
    s ⊆ centralizer R t ↔ t ⊆ centralizer R s := by
  have key {s t : Set L} (h : s ⊆ centralizer R t) : t ⊆ centralizer R s :=
    fun x hx ↦ mem_centralizer_iff.mpr fun y hy ↦ by
      rw [← lie_skew, mem_centralizer_iff.mp (h hy) x hx, neg_zero]
  exact ⟨key, key⟩

variable (R) in
/-- The centralizer reverses inclusions. -/
theorem centralizer_antitone : Antitone (centralizer R : Set L → LieSubalgebra R L) :=
  fun _ _ h _ hx ↦ mem_centralizer_iff.mpr fun y hy ↦ mem_centralizer_iff.mp hx y (h hy)

variable (R) in
/-- A subset is contained in the centralizer of its centralizer. -/
theorem subset_centralizer_centralizer (s : Set L) :
    s ⊆ centralizer R (centralizer R s : Set L) :=
  subset_centralizer_comm.mp subset_rfl

variable (R) in
/-- A subset and the Lie subalgebra that it generates have the same centralizer. -/
@[simp]
theorem centralizer_lieSpan (s : Set L) :
    centralizer R (lieSpan R L s : Set L) = centralizer R s :=
  (centralizer_antitone R subset_lieSpan).antisymm <|
    subset_centralizer_comm.mp (lieSpan_le.mpr (subset_centralizer_centralizer R s))

variable (R) in
/-- A subset and the submodule that it spans have the same centralizer. -/
@[simp]
theorem centralizer_span (s : Set L) :
    centralizer R (Submodule.span R s : Set L) = centralizer R s :=
  (centralizer_antitone R Submodule.subset_span).antisymm <|
    (centralizer_lieSpan R s).ge.trans (centralizer_antitone R submodule_span_le_lieSpan)

/-- The underlying submodule of the centralizer of a Lie subalgebra `H` is the space of invariants
of `H` in `L`. -/
theorem toSubmodule_centralizer (H : LieSubalgebra R L) :
    (centralizer R (H : Set L)).toSubmodule = (LieModule.maxTrivSubmodule R H L).toSubmodule := by
  ext x
  simp [Subtype.forall]

/-- The centralizer of a Lie subalgebra is contained in its normalizer. -/
theorem centralizer_le_normalizer (H : LieSubalgebra R L) :
    centralizer R (H : Set L) ≤ H.normalizer :=
  fun x hx ↦ (H.mem_normalizer_iff' x).mpr fun y hy ↦ by
    rw [mem_centralizer_iff.mp hx y hy]
    exact H.zero_mem

end LieSubalgebra
