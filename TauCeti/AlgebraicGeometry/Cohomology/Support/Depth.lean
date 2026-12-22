/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Depth.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Support.LocalCohomology
import TauCeti.AlgebraicGeometry.Cohomology.Support.RegularSequence
import TauCeti.RingTheory.Depth.LocalCohomology
import TauCeti.RingTheory.Depth.WeaklyRegular

/-!
# Depth and cohomology with supports on an affine scheme

Let `A` be a Noetherian ring, `I` an ideal of `A`, `M` a finite `A`-module and `M~` the associated
quasi-coherent sheaf on `Spec A`. The depth `I.depth M` of `M` with respect to `I` is the first
degree in which the cohomology of `M~` with supports in `V(I)` is nonzero (Stacks, Lemma 47.11.1
(0AVZ), with Lemma 51.2.1 (0A6T) for the comparison with the native local cohomology).

* Below the depth, cohomology with supports vanishes, on every open `W` of `Spec A` and for every
  closed subset `Z ⊆ V(I)`: `H^q_Z(W, M~) = 0` for `q < I.depth M`. Indeed `I` contains a weakly
  `M`-regular sequence of length `q + 1` (`Ideal.exists_isWeaklyRegular_of_le_depth`), all of
  whose members vanish on `Z`, and such a sequence kills `H^q_Z(W, M~)`
  (`RingTheory.Sequence.IsWeaklyRegular.subsingleton_cohomologyWithSupport_tilde`).
* In the degree of the depth, the global cohomology with supports in `V(I)` is nonzero:
  `H^d_{V(I)}(Spec A, M~) ≠ 0` when `I.depth M = d`. This is the nonvanishing of the native local
  cohomology module `H^d_I(M)` (`localCohomology.not_isZero_obj_of_depth_eq`), carried across the
  comparison `H^q_{V(I)}(Spec A, M~) ≃+ H^q_I(M)`
  (`TauCeti.AlgebraicGeometry.cohomologyWithSupportTildeAddEquiv`).

## Main results

* `TauCeti.AlgebraicGeometry.subsingleton_cohomologyWithSupport_tilde_of_lt_depth`:
  `H^q_Z(W, M~) = 0` for `Z ⊆ V(I)` and `q < I.depth M`.
* `TauCeti.AlgebraicGeometry.nontrivial_cohomologyWithSupport_tilde_of_depth_eq`:
  `H^d_{V(I)}(Spec A, M~) ≠ 0` when `I.depth M = d`.
* `TauCeti.AlgebraicGeometry.depth_eq_iff_cohomologyWithSupport_tilde`: `I.depth M = d` exactly
  when `H^d_{V(I)}(Spec A, M~) ≠ 0` and `H^q_{V(I)}(Spec A, M~) = 0` for `q < d`.

## References

* [Stacks Project, Lemma 47.11.1](https://stacks.math.columbia.edu/tag/0AVZ)
* [Stacks Project, Lemma 51.2.1](https://stacks.math.columbia.edu/tag/0A6T)
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {A : CommRingCat.{u}} [IsNoetherianRing A] (I : Ideal A) (M : ModuleCat.{u} A)
  [Module.Finite A M]

/-- **Cohomology with supports vanishes below the depth.** For a finite module `M` over a
Noetherian ring `A`, an ideal `I`, a closed subset `Z ⊆ V(I)` of `Spec A` and any open `W`, the
cohomology with supports `H^q_Z(W, M~)` vanishes for every `q < I.depth M`. -/
@[stacks 0AVZ "The vanishing part, for cohomology with supports in any closed subset of `V(I)` on
any open of `Spec A`."]
theorem subsingleton_cohomologyWithSupport_tilde_of_lt_depth {Z : Closeds (Spec A)}
    (hZ : (Z : Set (Spec A)) ⊆ PrimeSpectrum.zeroLocus I) (W : (Spec A).Opens) {q : ℕ}
    (hq : (q : ℕ∞) < I.depth M) : Subsingleton ((tilde M).cohomologyWithSupport Z W q) := by
  obtain ⟨rs, hlen, hmem, hrs⟩ :=
    I.exists_isWeaklyRegular_of_le_depth M (n := q + 1) (by simpa using Order.add_one_le_of_lt hq)
  exact hrs.subsingleton_cohomologyWithSupport_tilde
    (hZ.trans (PrimeSpectrum.zeroLocus_anti_mono hmem)) W (by omega)

/-- **Cohomology with supports is nonzero in the degree of the depth.** For a finite module `M`
over a Noetherian ring `A` and an ideal `I` with `I.depth M = d` finite, the cohomology
`H^d_{V(I)}(Spec A, M~)` of `M~` with supports in `V(I)` is nonzero. -/
@[stacks 0AVZ "The nonvanishing part, for the cohomology of `M~` with supports in `V(I)`."]
theorem nontrivial_cohomologyWithSupport_tilde_of_depth_eq {Z : Closeds (Spec A)}
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) {d : ℕ} (hd : I.depth M = d) :
    Nontrivial ((tilde M).cohomologyWithSupport Z ⊤ d) := by
  rw [(cohomologyWithSupportTildeAddEquiv I Z hZ M d).nontrivial_congr,
    ← not_subsingleton_iff_nontrivial, ← ModuleCat.isZero_iff_subsingleton]
  exact localCohomology.not_isZero_obj_of_depth_eq I M hd

/-- **Depth is the first degree of nonvanishing cohomology with supports.** For a finite module
`M` over a Noetherian ring `A` and an ideal `I`, `I.depth M = d` exactly when
`H^d_{V(I)}(Spec A, M~) ≠ 0` and `H^q_{V(I)}(Spec A, M~) = 0` for every `q < d`. -/
@[stacks 0AVZ]
theorem depth_eq_iff_cohomologyWithSupport_tilde {Z : Closeds (Spec A)}
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (d : ℕ) :
    I.depth M = d ↔ Nontrivial ((tilde M).cohomologyWithSupport Z ⊤ d) ∧
      ∀ q < d, Subsingleton ((tilde M).cohomologyWithSupport Z ⊤ q) := by
  simp only [(cohomologyWithSupportTildeAddEquiv I Z hZ M _).nontrivial_congr,
    (cohomologyWithSupportTildeAddEquiv I Z hZ M _).subsingleton_congr,
    ← not_subsingleton_iff_nontrivial, ← ModuleCat.isZero_iff_subsingleton]
  exact localCohomology.depth_eq_iff I M d

end TauCeti.AlgebraicGeometry
