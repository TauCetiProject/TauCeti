/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
public import TauCeti.AlgebraicGeometry.GoodReduction.Subscheme
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Closure
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Smooth
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Good reduction of hypersurfaces

Let `S` be a Dedekind scheme, `p : X ⟶ S` a morphism smooth of relative dimension `n + 1`, for
instance an abelian scheme, and `H = V(J)` a hypersurface of its generic fibre `X_η`, that is, an
effective Cartier divisor. The base is taken here to be any integral locally Noetherian scheme
whose stalks are valuation rings.

The closure of `H` in `X` is always an effective Cartier divisor of `X` relative to `S`, because
the local rings of `X` are factorial
(`AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.isRelativeEffectiveCartier_map`).
If `H` has good reduction over `S`, its closure is moreover smooth over `S` of relative dimension
`n`, and it is proper over `S` when `p` is, being a closed subscheme of `X`. So good reduction of a
hypersurface is its extension to a smooth relative divisor of `X` over `S`. At a single point `s`,
good reduction means that the closure of `H` cuts out in the fibre `X_s` a hypersurface smooth of
dimension `n` over `κ(s)`.

## Main results

In the namespace `AlgebraicGeometry.Scheme.IdealSheafData`:

* `IsEffectiveCartier.isRelativeEffectiveCartier_map_of_smooth`: the closure of a hypersurface is a
  relative effective Cartier divisor.
* `HasGoodReduction.smoothOfRelativeDimension`: the closure of a hypersurface with good reduction is
  smooth of relative dimension one less.
* `IsEffectiveCartier.hasGoodReduction_iff_exists`: good reduction of a hypersurface is its
  extension to a smooth relative effective Cartier divisor.
* `IsEffectiveCartier.hasGoodReductionAt_iff_fiber`: good reduction at `s` means that the closure
  meets the fibre over `s` in a smooth hypersurface.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §2.5, pp. 55–56 (schematic closures over a Dedekind base).
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X S Xη : Scheme.{u}} {p : X ⟶ S} {ι : Xη ⟶ X} [IsIntegral S] [IsLocallyNoetherian S]
  {q : Xη ⟶ Spec S.functionField} {J : Xη.IdealSheafData}

/-- **The closure of a hypersurface of the generic fibre of a smooth scheme.** Let `ι : X_η ⟶ X` be
the generic fibre of a smooth `p : X ⟶ S` over an integral locally Noetherian scheme whose stalks
are valuation rings, for instance a Dedekind scheme. The closure in `X` of an effective Cartier
divisor of `X_η` is an effective Cartier divisor of `X` relative to `S`. No good reduction is
assumed. -/
theorem IsEffectiveCartier.isRelativeEffectiveCartier_map_of_smooth (hJ : J.IsEffectiveCartier)
    (hS : ∀ s : S, ValuationRing (S.presheaf.stalk s))
    (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S))) [Smooth p] :
    (J.map ι).IsRelativeEffectiveCartier p := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  -- A Noetherian valuation ring is a principal ideal domain, hence regular.
  have (s : S) : IsRegularLocalRing (S.presheaf.stalk s) := by
    have := hS s
    have hiff : IsNoetherianRing (S.presheaf.stalk s) ↔ IsPrincipalIdealRing (S.presheaf.stalk s) :=
      IsBezout.tfae.out 1 2
    have := hiff.mp inferInstance
    infer_instance
  have hX (x : X) := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth p x
  exact hJ.isRelativeEffectiveCartier_map hS h

/-- **Smooth closures of hypersurfaces have relative dimension one less.** Let `p : X ⟶ S` be
smooth of relative dimension `n + 1`, for instance an abelian scheme, over an integral locally
Noetherian scheme whose stalks are valuation rings. If an effective Cartier divisor of the generic
fibre has good reduction over `S`, then its closure is smooth over `S` of relative dimension `n`. -/
theorem HasGoodReduction.smoothOfRelativeDimension (hgood : J.HasGoodReduction p ι)
    (hJ : J.IsEffectiveCartier) (hS : ∀ s : S, ValuationRing (S.presheaf.stalk s))
    (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S))) {n : ℕ}
    [SmoothOfRelativeDimension (n + 1) p] :
    SmoothOfRelativeDimension n ((J.map ι).subschemeι ≫ p) := by
  have : Smooth p := SmoothOfRelativeDimension.smooth (n + 1) p
  have : Smooth ((J.map ι).subschemeι ≫ p) := hasGoodReduction_iff.mp hgood
  exact (hJ.isRelativeEffectiveCartier_map_of_smooth hS h).smoothOfRelativeDimension_subschemeι_comp

/-- **Good reduction of a hypersurface is a smooth relative divisor extending it.** Let
`p : X ⟶ S` be smooth of relative dimension `n + 1`, for instance an abelian scheme, over an
integral locally Noetherian scheme whose stalks are valuation rings. An effective Cartier divisor
`V(J)` of the generic fibre has good reduction over `S` exactly when it is the generic fibre of a
relative effective Cartier divisor of `X` over `S` that is smooth over `S` of relative dimension
`n`. Such an extension is the closure of `V(J)`, by `eq_map_iff_comap_eq_of_isPullback`. -/
theorem IsEffectiveCartier.hasGoodReduction_iff_exists (hJ : J.IsEffectiveCartier)
    (hS : ∀ s : S, ValuationRing (S.presheaf.stalk s))
    (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S))) (n : ℕ)
    [SmoothOfRelativeDimension (n + 1) p] :
    J.HasGoodReduction p ι ↔ ∃ D : X.IdealSheafData, D.IsRelativeEffectiveCartier p ∧
      SmoothOfRelativeDimension n (D.subschemeι ≫ p) ∧ D.comap ι = J := by
  have : Smooth p := SmoothOfRelativeDimension.smooth (n + 1) p
  have : IsSchemeTheoreticallyDominant (S.fromSpecStalk (genericPoint S)) := .of_isDominant _
  have hD := hJ.isRelativeEffectiveCartier_map_of_smooth hS h
  constructor
  · intro hgood
    have := hD.flat
    exact ⟨J.map ι, hD, hgood.smoothOfRelativeDimension hJ hS h,
      (eq_map_iff_comap_eq_of_isPullback h).mp rfl⟩
  · rintro ⟨D, -, hD, hDJ⟩
    exact (hasGoodReduction_iff_exists_smooth h).mpr ⟨D, hD.smooth, hDJ⟩

/-- **Good reduction of a hypersurface at a point is a smooth hypersurface in the fibre.** Let
`p : X ⟶ S` be smooth of relative dimension `n + 1`, for instance an abelian scheme, over an
integral locally Noetherian scheme whose stalks are valuation rings. An effective Cartier divisor
`V(J)` of the generic fibre has good reduction at `s` exactly when its closure cuts out in the
fibre `X_s` an effective Cartier divisor smooth of relative dimension `n` over `κ(s)`. -/
theorem IsEffectiveCartier.hasGoodReductionAt_iff_fiber (hJ : J.IsEffectiveCartier)
    (hS : ∀ s : S, ValuationRing (S.presheaf.stalk s))
    (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S))) (n : ℕ)
    [SmoothOfRelativeDimension (n + 1) p]
    [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ p)] {s : S} :
    J.HasGoodReductionAt p ι s ↔ ((J.map ι).comap (p.fiberι s)).IsEffectiveCartier ∧
      SmoothOfRelativeDimension n
        (((J.map ι).comap (p.fiberι s)).subschemeι ≫ p.fiberToSpecResidueField s) := by
  have : Smooth p := SmoothOfRelativeDimension.smooth (n + 1) p
  have hD : ((J.map ι).comap (p.fiberι s)).IsEffectiveCartier :=
    (hJ.isRelativeEffectiveCartier_map_of_smooth hS h).isEffectiveCartier_comap_of_field
      (S.fromSpecResidueField s)
  -- The fibre over `s` of the closure is the divisor that the closure cuts out in `X_s`.
  have e : ((J.map ι).comapPullbackFstIso p (S.fromSpecResidueField s)).hom ≫
      ((J.map ι).subschemeι ≫ p).fiberToSpecResidueField s =
        ((J.map ι).comap (p.fiberι s)).subschemeι ≫ p.fiberToSpecResidueField s :=
    (J.map ι).comapPullbackFstIso_hom_snd p (S.fromSpecResidueField s)
  -- Instance search does not find this instance, which `cancel_left_of_respectsIso` needs.
  have : MorphismProperty.RespectsIso @Smooth :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hiff := MorphismProperty.cancel_left_of_respectsIso @Smooth
    ((J.map ι).comapPullbackFstIso p (S.fromSpecResidueField s)).hom
    (((J.map ι).subschemeι ≫ p).fiberToSpecResidueField s)
  rw [e] at hiff
  rw [hasGoodReductionAt_iff_smooth_fiberToSpecResidueField hS h, and_iff_right hD]
  refine hiff.symm.trans ⟨fun hs ↦ ?_, fun hs ↦ hs.smooth⟩
  -- Read the structure morphism of `X_s` as a morphism to the spectrum of the field `κ(s)`.
  let f : p.fiber s ⟶ Spec (.of (S.residueField s)) := p.fiberToSpecResidueField s
  have : SmoothOfRelativeDimension (n + 1) f :=
    p.smoothOfRelativeDimension_fiberToSpecResidueField (n + 1) s
  have : Smooth (((J.map ι).comap (p.fiberι s)).subschemeι ≫ f) := hs
  exact hD.smoothOfRelativeDimension_subschemeι_comp f

end AlgebraicGeometry.Scheme.IdealSheafData
