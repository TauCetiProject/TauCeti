/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.GrothendieckGroup
public import TauCeti.AlgebraicGeometry.FormalScheme.Coherent.Pushforward
public import TauCeti.AlgebraicGeometry.FormalScheme.SchemeOverSpf.Cohomology
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct

/-!
# The Euler degree on the Grothendieck group of coherent modules

Let `A` be a noetherian adic ring with an ideal of definition `I` such that `A ⧸ I` is Artinian, for
instance a complete discrete valuation ring, and let `f : W ⟶ Spf A` be a morphism from a scheme
whose underlying morphism `W ⟶ Spec A` is proper. The cohomology of a coherent module `F` on `W` has
finite length over `A`, and the alternating sum `∑ᵢ (-1)ⁱ ℓ_A Hⁱ(W, F)` is additive in `F`. So it
defines a homomorphism

`deg_W : K′₀(W) → ℤ`, `[F] ↦ ∑ᵢ (-1)ⁱ ℓ_A Hⁱ(W, F)`,

the *Euler degree* of Zhang's Appendix B.1, through which intersection numbers on formal schemes
over `Spf A` are defined. Lengths are taken over `A`: if `W = Spec B` for a finite `A`-algebra `B`,
then `deg_W [𝒪_W]` is the length of `B` over `A`. For example, it is `n` for `B = A ⧸ 𝔪ⁿ`, if `A` is
a complete discrete valuation ring with maximal ideal `𝔪`, and it is the residue degree if `B` is a
finite extension of the residue field.

This is the Euler characteristic itself. On a curve over a field it differs from the degree
`AlgebraicGeometry.Scheme.Modules.eulerDegree` of a coherent sheaf, which is
`χ(F) - rk F · χ(𝒪)`.

The Euler degree is only defined for a scheme `W`: the cohomology `A = H⁰(Spf A, 𝒪)` of the formal
scheme `Spf A` has infinite length if `A` is a discrete valuation ring.

## Main definitions

* `TauCeti.FormalScheme.eulerDegree`: the Euler degree `K′₀(W) →+ ℤ`.

## Main results

* `TauCeti.FormalScheme.eulerDegree_of`: the Euler degree of the class of a coherent module.
* `TauCeti.FormalScheme.exists_eulerDegree_of_eq_sum_range`: the Euler degree as a finite sum, over
  the same range of degrees for all coherent modules on `W`.
* `TauCeti.FormalScheme.lengthEulerCharHom_quotient_cohK0ToFormalSchemeEquiv`: the Euler degree can
  be computed with lengths over `A ⧸ J` if `f` factors through the thickening `Spec (A ⧸ J)`.
* `TauCeti.FormalScheme.eulerDegree_cohK0Pushforward`: direct image along a closed immersion over
  `A` preserves the Euler degree.
* `TauCeti.FormalScheme.eulerDegree_tensorUnit_spec`: the Euler degree of the structure sheaf of
  `Spec B`, with the case `B = A ⧸ 𝔪ⁿ` in
  `TauCeti.FormalScheme.eulerDegree_tensorUnit_spec_quotient_pow_maximalIdeal`.

## References

* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B.1.
-/

public section

universe w w' u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
  TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (FinitelyPresentedSheaf InvertibleSheaf)

namespace TauCeti.FormalScheme

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  [IsNoetherianRing A] {I : Ideal A} (hI : IsAdic I) [IsArtinianRing (A ⧸ I)]

section

variable {W W' : Scheme.{u}} [W.Over (Spec (.of A))] [IsProper (W ↘ Spec (.of A))]
  [AlgebraicGeometry.IsLocallyNoetherian W] [EssentiallySmall.{w} W.toFormalScheme.Coh]
  (f : ofScheme.obj W ⟶ ofSpf A) (hf : toSpec f = W ↘ Spec (.of A))

/-- **The Euler degree** `deg_W : K′₀(W) → ℤ`, `[F] ↦ ∑ᵢ (-1)ⁱ ℓ_A Hⁱ(W, F)`, of a scheme `W` over
`Spf A` whose underlying morphism to `Spec A` is proper. Here `A` is a noetherian adic ring with an
ideal of definition `I` such that `A ⧸ I` is Artinian, for instance a complete discrete valuation
ring with its maximal ideal. The morphism `f` is determined by `W ⟶ Spec A`
(`TauCeti.FormalScheme.toSpec_injective`). -/
noncomputable def eulerDegree : CohK0 W.toFormalScheme →+ ℤ :=
  have := QuasiCompact.compactSpace_of_compactSpace (W ↘ Spec (.of A))
  have := quasiSeparatedSpace_of_quasiSeparated (W ↘ Spec (.of A))
  (FinitelyPresentedSheaf.lengthEulerCharHom.{u + 1} A
    fun F _ i ↦ isFiniteLength_cohomology_of_isProper hI f hf F i).comp
      (cohK0ToFormalSchemeEquiv W).toAddMonoidHom

/-- The Euler degree of the class of a coherent module `F` is `∑ᵢ (-1)ⁱ ℓ_A Hⁱ(W, F)`. -/
@[simp]
theorem eulerDegree_of (F : W.toFormalScheme.Coh) :
    eulerDegree hI f hf (.of F) =
      lengthEulerChar A (W.toFormalSchemeModulesEquiv.functor.obj F.obj) := by
  rw [eulerDegree, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    cohK0ToFormalSchemeEquiv_of, FinitelyPresentedSheaf.lengthEulerCharHom_of,
    FinitelyPresentedSheaf.toModules_obj, Scheme.toFormalSchemeCohEquiv_functor_obj,
    Scheme.toFormalSchemeModulesEquiv_functor_obj]

/-- There is a degree `N`, the same for all coherent modules `F` on `W`, such that the Euler degree
of `F` is the finite alternating sum `∑_{i < N} (-1)ⁱ ℓ_A Hⁱ(W, F)`. -/
theorem exists_eulerDegree_of_eq_sum_range : ∃ N : ℕ, ∀ F : W.toFormalScheme.Coh,
    eulerDegree hI f hf (.of F) = ∑ i ∈ Finset.range N, (-1) ^ i *
      ((Module.length A (Cohomology (W.toFormalSchemeModulesEquiv.functor.obj F.obj) i)).toNat :
        ℤ) := by
  have := QuasiCompact.compactSpace_of_compactSpace (W ↘ Spec (.of A))
  have := quasiSeparatedSpace_of_quasiSeparated (W ↘ Spec (.of A))
  obtain ⟨N, hN⟩ := exists_lengthEulerChar_eq_sum_range A W
  refine ⟨N, fun F ↦ ?_⟩
  -- `toFormalSchemeModulesEquiv` is by definition the identity equivalence
  have : (W.toFormalSchemeModulesEquiv.functor.obj F.obj).IsFinitePresentation := F.property
  rw [eulerDegree_of, hN]

/-- **The Euler degree does not depend on the thickening.** If `f : W ⟶ Spf A` factors through the
thickening `Spec (A ⧸ J) ⟶ Spf A` of an ideal of definition `J`, then the Euler degree is the Euler
characteristic homomorphism of `W` over `A ⧸ J`. -/
theorem lengthEulerCharHom_quotient_cohK0ToFormalSchemeEquiv {J : Ideal A} (hJ : IsAdic J)
    [W.Over (Spec (.of (A ⧸ J)))] [CompactSpace W] [QuasiSeparatedSpace W]
    (hg : ofScheme.map (W ↘ Spec (.of (A ⧸ J))) ≫ specQuotientι hJ = f)
    (h : ∀ (F : W.Modules) [F.IsFinitePresentation] (i : ℕ),
      IsFiniteLength (A ⧸ J) (Cohomology F i)) (x : CohK0 W.toFormalScheme) :
    FinitelyPresentedSheaf.lengthEulerCharHom.{u + 1} (A ⧸ J) h (cohK0ToFormalSchemeEquiv W x) =
      eulerDegree hI f hf x := by
  suffices (FinitelyPresentedSheaf.lengthEulerCharHom.{u + 1} (A ⧸ J) h).comp
      (cohK0ToFormalSchemeEquiv W).toAddMonoidHom = eulerDegree hI f hf from
    DFunLike.congr_fun this x
  refine AbelianK0.hom_ext fun F ↦ ?_
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, cohK0ToFormalSchemeEquiv_of,
    FinitelyPresentedSheaf.lengthEulerCharHom_of, eulerDegree_of,
    FinitelyPresentedSheaf.toModules_obj, Scheme.toFormalSchemeCohEquiv_functor_obj,
    Scheme.toFormalSchemeModulesEquiv_functor_obj]
  exact lengthEulerChar_quotient_eq hJ f hf hg _

/-- **Direct image along a closed immersion preserves the Euler degree**: `deg_{W'} (g_* x) =
deg_W x` for a closed immersion `g : W ⟶ W'` over `A`. -/
theorem eulerDegree_cohK0Pushforward [W'.Over (Spec (.of A))] [IsProper (W' ↘ Spec (.of A))]
    [AlgebraicGeometry.IsLocallyNoetherian W'] [EssentiallySmall.{w'} W'.toFormalScheme.Coh]
    (g : W ⟶ W') [g.IsOver (Spec (.of A))] [AlgebraicGeometry.IsClosedImmersion g]
    (f' : ofScheme.obj W' ⟶ ofSpf A) (hf' : toSpec f' = W' ↘ Spec (.of A))
    (x : CohK0 W.toFormalScheme) :
    eulerDegree hI f' hf' (cohK0Pushforward (X := W.toFormalScheme) (Y := W'.toFormalScheme)
      (ofScheme.map g) x : CohK0 W'.toFormalScheme) = eulerDegree hI f hf x := by
  suffices (eulerDegree hI f' hf').comp (cohK0Pushforward (X := W.toFormalScheme)
      (Y := W'.toFormalScheme) (ofScheme.map g) :
        CohK0 W.toFormalScheme →+ CohK0 W'.toFormalScheme) = eulerDegree hI f hf from
    DFunLike.congr_fun this x
  refine AbelianK0.hom_ext fun F ↦ ?_
  -- Rewriting with `cohK0Pushforward_of` is blocked because `ofScheme.obj W` and `W.toFormalScheme`
  -- agree only after unfolding `ofScheme`. Direct images of modules along `ofScheme.map g` and
  -- along `g` are the same functor (`Modules.pushforward_ofScheme_map`).
  exact (congrArg (eulerDegree hI f' hf') (cohK0Pushforward_of _ F)).trans <|
    (eulerDegree_of hI f' hf' _).trans <|
      (g.lengthEulerChar_pushforward A (W.toFormalSchemeModulesEquiv.functor.obj F.obj)).trans
        (eulerDegree_of hI f hf F).symm

end

/-! ### Affine schemes -/

/-- **The Euler degree of the structure sheaf of `Spec B`** is the length of the finite `A`-algebra
`B` over `A`. -/
theorem eulerDegree_tensorUnit_spec {B : CommRingCat.{u}} [Algebra A B]
    [IsProper (Spec B ↘ Spec (.of A))] [AlgebraicGeometry.IsLocallyNoetherian (Spec B)]
    [EssentiallySmall.{w} (Spec B).toFormalScheme.Coh] (f : ofScheme.obj (Spec B) ⟶ ofSpf A)
    (hf : toSpec f = Spec B ↘ Spec (.of A)) :
    eulerDegree hI f hf (.of (𝟙_ (Spec B).toFormalScheme.Coh)) = (Module.length A B).toNat := by
  rw [eulerDegree_of, ← lengthEulerChar_trivial_spec]
  -- the unit of the coherent modules on `(Spec B).toFormalScheme` is the structure sheaf
  exact lengthEulerChar_congr A (InvertibleSheaf.trivialObjIsoUnit (Spec B)).symm

/-- Over a complete discrete valuation ring `A` with maximal ideal `𝔪`, the structure sheaf of the
thickening `Spec (A ⧸ 𝔪 ^ n)` has Euler degree `n`. -/
theorem eulerDegree_tensorUnit_spec_quotient_pow_maximalIdeal [IsDomain A]
    [IsDiscreteValuationRing A] (n : ℕ)
    [IsProper (Spec (.of (A ⧸ IsLocalRing.maximalIdeal A ^ n)) ↘ Spec (.of A))]
    [AlgebraicGeometry.IsLocallyNoetherian (Spec (.of (A ⧸ IsLocalRing.maximalIdeal A ^ n)))]
    [EssentiallySmall.{w} (Spec (.of (A ⧸ IsLocalRing.maximalIdeal A ^ n))).toFormalScheme.Coh]
    (f : ofScheme.obj (Spec (.of (A ⧸ IsLocalRing.maximalIdeal A ^ n))) ⟶ ofSpf A)
    (hf : toSpec f = Spec (.of (A ⧸ IsLocalRing.maximalIdeal A ^ n)) ↘ Spec (.of A)) :
    eulerDegree hI f hf
      (.of (𝟙_ (Spec (.of (A ⧸ IsLocalRing.maximalIdeal A ^ n))).toFormalScheme.Coh)) = n := by
  rw [eulerDegree_tensorUnit_spec, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,
    ENat.toNat_natCast]

end TauCeti.FormalScheme
