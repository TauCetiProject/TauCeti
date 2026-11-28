/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import TauCeti.Algebra.Homology.Monoidal.TorAmplitude

/-!
# Flat representatives for complexes of module sheaves

On a small ringed site satisfying the sheafification and local-bijectivity hypotheses below,
an object of the derived category of module sheaves has Tor-amplitude
in `[a, b]` if and only if it has a representative by flat module sheaves whose terms vanish
outside `[a, b]`.
The required site instances are `J.HasSheafCompose (forget₂ CommRingCat RingCat)`,
`HasSheafify J AddCommGrpCat`, and `J.WEqualsLocallyBijective AddCommGrpCat`; the derived category
of module sheaves is assumed to exist.
The lower truncation of a bounded-above flat resolution works because the Tor-amplitude
hypothesis makes the quotient in its new lowest degree flat.
For a scheme `X`, specialize to `R := X.sheaf` with the `HasDerivedCategory` instance written
on `SheafOfModules X.ringCatSheaf`.

## References

* [The Stacks Project, Lemma 20.48.2](https://stacks.math.columbia.edu/tag/08CH)
* [The Stacks Project, Lemma 20.48.3](https://stacks.math.columbia.edu/tag/08CI)
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.SheafOfModules

universe u v

namespace DerivedCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R : Sheaf J CommRingCat.{u}} [HasDerivedCategory.{v} (SheafOfModules.{u} (ringCatSheaf R))]

/-- Under the sheafification and local-bijectivity hypotheses of this section, an object of the
unbounded derived category of module sheaves on a small ringed site has
Tor-amplitude in `[a, b]` if and only if it is represented by flat module sheaves in degrees
`a` through `b`. -/
theorem hasTorAmplitude_iff_exists_flat_model
    {K : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))} {a b : ℤ} :
    K.HasTorAmplitude a b ↔
      ∃ P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ,
        P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
          (∀ i, PreservesFiniteLimits (tensorLeft (P.X i))) ∧ Nonempty (Q.obj P ≅ K) :=
  hasTorAmplitude_iff_exists_flat_model_of_has_boundedAbove_flat_resolutions fun L _ ↦
    CochainComplex.exists_quasiIso_isKFlat_sheafOfModules_of_isStrictlyLE (R := R) L b

/-- Under the sheafification and local-bijectivity hypotheses of this section, a module sheaf
placed in degree `n` has Tor-amplitude `[n, n]` exactly when it is flat. -/
lemma hasTorAmplitude_singleFunctor_obj_iff
    (M : SheafOfModules.{u} (ringCatSheaf R)) (n : ℤ) :
    ((singleFunctor _ n).obj M).HasTorAmplitude n n ↔ PreservesFiniteLimits (tensorLeft M) :=
  hasTorAmplitude_singleFunctor_obj_iff_of_has_boundedAbove_flat_resolutions M n fun L _ ↦
    CochainComplex.exists_quasiIso_isKFlat_sheafOfModules_of_isStrictlyLE (R := R) L n

end DerivedCategory
