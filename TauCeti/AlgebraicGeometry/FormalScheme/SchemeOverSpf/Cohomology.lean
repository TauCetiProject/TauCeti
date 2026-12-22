/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.SchemeOverSpf.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Length
import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Artinian.Quotient

/-!
# Coherent cohomology of schemes over a formal spectrum

Let `A` be a noetherian adic ring with an ideal of definition `I`, and `f : W ⟶ Spf A` a morphism
from a scheme whose underlying morphism of schemes `W ⟶ Spec A` is proper. The cohomology modules
of a coherent module on `W` are finite `A`-modules, as `W` is proper over the noetherian ring `A`.
They are killed by `I ^ (n + 1)` for some `n`: `A` acts on them through `sectionsHom f`, whose
kernel is open (`TauCeti.FormalScheme.isOpen_ker_sectionsHom`) and so contains a power of `I`. If
`A ⧸ I` is Artinian, for instance if `A` is a complete discrete valuation ring, they therefore have
finite length over `A`.

Since `W` is moreover quasi-compact and separated, its coherent cohomology vanishes in large
degrees, so the alternating sum of these lengths is an integer, the *Euler degree*
`χ_A(W, M) = ∑ᵢ (-1)ⁱ ℓ_A Hⁱ(W, M)` of Zhang's Appendix B.1
(`Scheme.Modules.lengthEulerChar A M`). It is additive on short exact sequences of coherent
modules, which is what is needed for it to induce a homomorphism on the Grothendieck group of
coherent modules on `W`.
It does not depend on the thickening through which `f` factors: if `f` factors through
`Spec (A ⧸ J) ⟶ Spf A`, the Euler degrees computed over `A` and over `A ⧸ J` agree. For instance,
over a discrete valuation ring `A` with maximal ideal `𝔪`, the structure sheaf of the thickening
`Spec (A ⧸ 𝔪 ^ n)` has Euler degree `n`
(`Scheme.Modules.lengthEulerChar_trivial_spec_quotient_pow_maximalIdeal`).

## Main results

* `TauCeti.FormalScheme.isFiniteLength_cohomology_of_isProper`: if `A ⧸ I` is Artinian, the
  cohomology of a coherent module on a scheme over `Spf A` whose underlying morphism to `Spec A` is
  proper has finite length over `A`.
* `TauCeti.FormalScheme.lengthEulerChar_eq_add_of_isProper`: the Euler degree of such a scheme is
  additive on short exact sequences of coherent modules.
* `TauCeti.FormalScheme.lengthEulerChar_quotient_eq`: the Euler degree computed over `A ⧸ J`, for a
  thickening `Spec (A ⧸ J) ⟶ Spf A` through which `f` factors, is the one computed over `A`.

## References

* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. (2) 193 (2021),
  Appendix B.1.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
  TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.FormalScheme

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  {I J : Ideal A} {W : Scheme.{u}}

/-- **Coherent cohomology of a scheme over `Spf A` whose underlying morphism to `Spec A` is proper
has finite length.** Let `A` be a noetherian adic ring with an ideal of definition `I` such that
`A ⧸ I` is Artinian, for instance a complete discrete valuation ring with its maximal ideal. If `W`
lies over `Spec A` through the underlying morphism of schemes of some `f : W ⟶ Spf A`, and is proper
over `Spec A`, then the cohomology of every coherent module on `W` has finite length over `A`. -/
theorem isFiniteLength_cohomology_of_isProper [IsNoetherianRing A] (hI : IsAdic I)
    [IsArtinianRing (A ⧸ I)] [W.Over (Spec (.of A))] [IsProper (W ↘ Spec (.of A))]
    (f : ofScheme.obj W ⟶ ofSpf A) (hf : toSpec f = W ↘ Spec (.of A)) (M : W.Modules)
    [M.IsFinitePresentation] (q : ℕ) : IsFiniteLength A (Cohomology M q) := by
  have := QuasiCompact.compactSpace_of_compactSpace (W ↘ Spec (.of A))
  obtain ⟨n, hn⟩ := hI.exists_pow_succ_le (isOpen_ker_sectionsHom f)
  have := finite_cohomology_of_isProper A M q
  -- `A` acts on cohomology through `sectionsHom f`, which kills `I ^ (n + 1)`.
  refine isFiniteLength_of_isTorsionBySet (I := I ^ (n + 1)) fun x a ↦ ?_
  rw [base_smul_cohomology, baseRingToGlobalSections_apply, ← hf, ΓSpecIso_inv_toSpec_appTop_apply,
    RingHom.mem_ker.mp (hn a.property)]
  -- The zero of the global functions of `ofScheme.obj W` is that of `Γ(W, ⊤)`.
  exact zero_smul Γ(W, ⊤) x

/-- **Additivity of the Euler degree.** Let `A` be a noetherian adic ring with an ideal of
definition `I` such that `A ⧸ I` is Artinian, for instance a complete discrete valuation ring, and
let `W` be a scheme over `Spf A` whose underlying morphism to `Spec A` is proper. For a short exact
sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of sheaves of modules on `W` with `M₁` and `M₂` coherent, the
Euler degrees `χ_A(W, M) = ∑ᵢ (-1)ⁱ ℓ_A Hⁱ(W, M)` satisfy
`χ_A(W, M₂) = χ_A(W, M₁) + χ_A(W, M₃)`. -/
theorem lengthEulerChar_eq_add_of_isProper [IsNoetherianRing A] (hI : IsAdic I)
    [IsArtinianRing (A ⧸ I)] [W.Over (Spec (.of A))] [IsProper (W ↘ Spec (.of A))]
    (f : ofScheme.obj W ⟶ ofSpf A) (hf : toSpec f = W ↘ Spec (.of A))
    {S : ShortComplex W.Modules} (hS : S.ShortExact) [S.X₁.IsFinitePresentation]
    [S.X₂.IsFinitePresentation] :
    lengthEulerChar A S.X₂ = lengthEulerChar A S.X₁ + lengthEulerChar A S.X₃ := by
  -- `W` is quasi-compact and quasi-separated, so its coherent cohomology vanishes in large degrees
  have := QuasiCompact.compactSpace_of_compactSpace (W ↘ Spec (.of A))
  have := quasiSeparatedSpace_of_quasiSeparated (W ↘ Spec (.of A))
  obtain ⟨N, hN⟩ := exists_subsingleton_cohomology W
  exact lengthEulerChar_eq_add A hS (isFiniteLength_cohomology_of_isProper hI f hf S.X₁)
    (isFiniteLength_cohomology_of_isProper hI f hf S.X₂) (hN S.X₁) (hN S.X₂)

/-- **The Euler degree does not depend on the thickening.** If a morphism `f : W ⟶ Spf A` from a
scheme factors through the thickening `Spec (A ⧸ J) ⟶ Spf A` of an ideal of definition `J`, then
the Euler degree of a sheaf of modules on `W`, computed with lengths over `A ⧸ J`, is the one
computed with lengths over `A`. In particular it is the same for all the thickenings
`Spec (A ⧸ I ^ n)` through which `f` factors. -/
theorem lengthEulerChar_quotient_eq (hJ : IsAdic J) [W.Over (Spec (.of A))]
    [W.Over (Spec (.of (A ⧸ J)))] (f : ofScheme.obj W ⟶ ofSpf A)
    (hf : toSpec f = W ↘ Spec (.of A))
    (hg : ofScheme.map (W ↘ Spec (.of (A ⧸ J))) ≫ specQuotientι hJ = f) (M : W.Modules) :
    lengthEulerChar (A ⧸ J) M = lengthEulerChar A M :=
  (lengthEulerChar_eq_of_surjective A (((ofScheme_map_comp_specQuotientι_eq_iff hJ _ f).mp
    hg).trans hf) Ideal.Quotient.mk_surjective M).symm

end TauCeti.FormalScheme
