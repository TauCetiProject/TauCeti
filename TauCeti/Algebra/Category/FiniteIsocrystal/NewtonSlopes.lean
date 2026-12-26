/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.Dual
public import TauCeti.RingTheory.Isocrystal.DecentBasis
import TauCeti.RingTheory.Isocrystal.DecentBasis.Hom
import TauCeti.RingTheory.Isocrystal.DecentBasis.Tensor

/-!
# Newton slopes in the tensor category of finite isocrystals

This file computes the Newton slopes of a tensor product and of a dual of finite isocrystals from
the slopes of the parts. If `D` has slopes `s i` and `D'` has slopes `t j`, then `D ⊗ D'` has the
slopes `s i + t j` and the dual of `D` has the slopes `-s i`, with multiplicity.

The slopes are taken with respect to an element `π ≠ 0` of `L`, and the hypothesis is that they
exist, that is, that `D` and `D'` have decent bases. The tensor formula also requires `σ π = π`; the
dual formula does not. If `L` is the completion of the maximal unramified extension of a local
field, `σ` is its arithmetic Frobenius and `π` is a uniformizer of the local field, then the slopes
exist for every isocrystal by the Dieudonné–Manin classification. The classification is not used
here.

## Main results

* `TauCeti.FiniteIsocrystal.hasNewtonSlopes_tensorObj`: the slopes of `D ⊗ D'` are the pairwise
  sums.
* `TauCeti.FiniteIsocrystal.hasNewtonSlopes_dual`: the slopes of the dual are the negatives.

The slopes of the internal Hom are in `TauCeti.Algebra.Category.FiniteIsocrystal.InternalHom`.

## References

* K. S. Kedlaya, *Slope filtrations revisited*, Doc. Math. 10 (2005), Definition 3.1.5 and
  Lemma 4.1.2.
* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Proposition 8.2.6.
-/

public section

open CategoryTheory
open scoped MonoidalCategory

universe u

namespace TauCeti.FiniteIsocrystal

variable {E : Type*} {L : Type u} [CommRing E] [Field L] [Algebra E L] {σ : L ≃ₐ[E] L}
  {D D' : FiniteIsocrystal.{u} σ} {ι κ : Type*} {π : L} {s : ι → ℚ} {t : κ → ℚ}

/-- **Tensor slopes are pairwise sums.** Let `σ` fix `π ≠ 0`. If `D` has slopes `s` and `D'` has
slopes `t`, then `D ⊗ D'` has the slopes `s i + t j`, with multiplicity. -/
theorem hasNewtonSlopes_tensorObj (hπ : π ≠ 0) (hσπ : σ π = π)
    (hs : D.frobenius.HasNewtonSlopes π s) (ht : D'.frobenius.HasNewtonSlopes π t) :
    (D ⊗ D').frobenius.HasNewtonSlopes π (fun p : ι × κ => s p.1 + t p.2) := by
  rw [tensorObj_frobenius]
  exact hs.tensorProduct ht hπ hσπ

/-- **Dual slopes are negatives.** Let `π ≠ 0`. If `D` has slopes `s`, then the dual isocrystal
has the slopes `-s i`, with multiplicity. -/
theorem hasNewtonSlopes_dual (hπ : π ≠ 0) (hs : D.frobenius.HasNewtonSlopes π s) :
    D.dual.frobenius.HasNewtonSlopes π (fun i => -s i) := by
  obtain ⟨e, -⟩ := LinearMap.hasNewtonSlopes_iff.1 hs
  have : Finite ι := Module.Finite.finite_basis e
  exact hs.dual hπ D.dualFrobenius_apply_frobenius

end TauCeti.FiniteIsocrystal
