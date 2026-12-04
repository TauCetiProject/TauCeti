/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.SchemeOverSpf.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Artinian.Quotient

/-!
# Coherent cohomology of schemes proper over a formal spectrum

Let `A` be a noetherian adic ring and `f : W ⟶ Spf A` a morphism from a scheme whose underlying
morphism of schemes `W ⟶ Spec A` is proper. Then `f` factors through a thickening
`Spec (A ⧸ I ^ n) ⟶ Spf A` (`TauCeti.FormalScheme.exists_ofScheme_map_comp_specQuotientι_pow_eq`),
so the cohomology modules of a coherent module on `W` are finite `A`-modules killed by `I ^ n`. If
`A ⧸ I` is Artinian, for instance if `A` is a complete discrete valuation ring, they therefore have
finite length over `A`.

Over a factorization `g : W ⟶ Spec (A ⧸ I ^ n)`, the same cohomology modules are finite
`A ⧸ I ^ n`-modules by `AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper`, since `g`
is proper (`TauCeti.FormalScheme.isProper_toSpec_ofScheme_map_comp_specQuotientι_iff`), and the
`A`-module structure they induce does not depend on `n`
(`AlgebraicGeometry.Scheme.Modules.isScalarTower_cohomology_of_comp_eq`).

## Main results

* `TauCeti.FormalScheme.isFiniteLength_cohomology_of_isProper`: if `A ⧸ I` is Artinian, the
  cohomology of a coherent module on a scheme proper over `Spf A` has finite length over `A`.

## References

* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. (2) 193 (2021),
  Appendix B.1.
-/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.FormalScheme

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  {I : Ideal A} {W : Scheme.{u}}

/-- **Coherent cohomology of a scheme proper over `Spf A` has finite length.** Let `A` be a
noetherian adic ring with an ideal of definition `I` such that `A ⧸ I` is Artinian, for instance a
complete discrete valuation ring with its maximal ideal. If `W` lies over `Spec A` through the
underlying morphism of schemes of some `f : W ⟶ Spf A`, and is proper over `Spec A`, then the
cohomology of every coherent module on `W` has finite length over `A`. -/
theorem isFiniteLength_cohomology_of_isProper [IsNoetherianRing A] (hI : IsAdic I)
    [IsArtinianRing (A ⧸ I)] [W.Over (Spec (.of A))] [IsProper (W ↘ Spec (.of A))]
    (f : ofScheme.obj W ⟶ ofSpf A) (hf : toSpec f = W ↘ Spec (.of A)) (M : W.Modules)
    [M.IsFinitePresentation] (q : ℕ) : IsFiniteLength A (Cohomology M q) := by
  have := QuasiCompact.compactSpace_of_compactSpace (W ↘ Spec (.of A))
  obtain ⟨n, hn⟩ := hI.exists_pow_succ_le (isOpen_ker_sectionsHom f)
  have := finite_cohomology_of_isProper A M q
  have := I.isArtinianRing_quotient_pow (n + 1)
  -- `A` acts on cohomology through `sectionsHom f`, which kills `I ^ (n + 1)`.
  refine isFiniteLength_of_isTorsionBySet (I := I ^ (n + 1)) fun x a ↦ ?_
  rw [base_smul_cohomology, baseRingToGlobalSections_apply, ← hf, ΓSpecIso_inv_toSpec_appTop_apply,
    RingHom.mem_ker.mp (hn a.property)]
  -- The zero of the global functions of `ofScheme.obj W` is that of `Γ(W, ⊤)`.
  exact zero_smul Γ(W, ⊤) x

end TauCeti.FormalScheme
