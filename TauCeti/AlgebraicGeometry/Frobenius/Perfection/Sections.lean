/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Limit
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Limit.Sections
import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback

/-!
# Sections of quasi-coherent modules on the perfection

Let `X` be a quasi-compact quasi-separated scheme over `𝔽_p`, with absolute Frobenius `F`, let
`π n : X^perf ⟶ X` be the projection of its perfection to the `n`-th stage of the Frobenius tower,
and let `K` be a quasi-coherent module on `X`. Then
`Γ(X^perf, (π n)^* K) = colim_k Γ(X, (F^k)^* K)`: the sections on the perfection are the filtered
colimit of the sections on the stages `n + k`. For a line bundle on `X^perf`, which is `(π n)^* M`
for some `n` and some line bundle `M` on `X`
(`AlgebraicGeometry.Scheme.exists_pullback_fromPerfectionStage_iso`), this computes its sections
from those of the Frobenius pullbacks of `M`.

The transition maps pull a section back along a power of `F`. They are written with
`AlgebraicGeometry.Scheme.Modules.bigSectionsRestrict`, for the `k`-th stage regarded as a scheme
over `X` through `F^k` (`AlgebraicGeometry.Scheme.frobeniusTowerOver`).

## Main results

* `AlgebraicGeometry.Scheme.isColimitBigPresheafPerfectionConeOver`: the colimit formula for the
  sections of a quasi-coherent module on the perfection.
* `AlgebraicGeometry.Scheme.exists_bigSectionsRestrict_perfectionConeOver_eq` and
  `AlgebraicGeometry.Scheme.bigSectionsRestrict_perfectionConeOver_eq_iff`: its elementwise forms.
* `AlgebraicGeometry.Scheme.Hom.surjective_pullbackSections_perfection_of_frequently`: for
  a morphism `j : Z ⟶ X`, such as the inclusion of a closed subscheme, with `Z` quasi-compact and
  quasi-separated, and a module `K` on `X` with `j^* K` quasi-coherent, sections over the perfection
  of `Z` extend to the perfection of `X`, if sections over `Z` of the Frobenius pullbacks
  `(F^m)^* K` extend to `X` for arbitrarily large `m`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 3.
* The Stacks Project, Lemma 32.4.7, [Tag 01Z0](https://stacks.math.columbia.edu/tag/01Z0).
-/

public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

noncomputable section

variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
  [CompactSpace X] (K : X.Modules) [K.IsQuasicoherent]

/-- **Sections on the perfection are the colimit of the sections on the stages.** For a
quasi-coherent module `K` on `X`, the group `Γ(X^perf, (π n)^* K)`, where `π n` is the projection to
the `n`-th stage, is the colimit over `k` of the groups `Γ(X, (F^k)^* K)`. -/
def isColimitBigPresheafPerfectionConeOver [QuasiSeparatedSpace X] (n : ℕ) :
    IsColimit (K.bigPresheaf.presheaf.mapCocone (X.perfectionConeOver p hX n).op) :=
  Modules.isColimitBigPresheafMapCocone K (X.isLimitForgetMapConePerfectionConeOver p hX n)

variable {X p hX K}

/-- Every section of `(π n)^* K` over the perfection comes from a section of `(F^k)^* K` over `X`,
for some `k`. -/
theorem exists_bigSectionsRestrict_perfectionConeOver_eq [QuasiSeparatedSpace X] {n : ℕ}
    (x : Γ((Modules.pullback (X.fromPerfectionStage p hX n)).obj K, ⊤)) :
    ∃ (k : ℕ) (y : Γ((Modules.pullback (X.iterateFrobenius p hX k)).obj K, ⊤)),
      Modules.bigSectionsRestrict K ((X.perfectionConeOver p hX n).π.app (op k)) y = x :=
  Modules.exists_bigSectionsRestrict_π_eq_of_isLimit K
    (X.isLimitForgetMapConePerfectionConeOver p hX n) x

/-- Two sections of `(F^k)^* K` over `X` agree on the perfection exactly when they agree after
pullback along a further power of the Frobenius. -/
theorem bigSectionsRestrict_perfectionConeOver_eq_iff {n k : ℕ}
    {x y : Γ((Modules.pullback (X.iterateFrobenius p hX k)).obj K, ⊤)} :
    Modules.bigSectionsRestrict K ((X.perfectionConeOver p hX n).π.app (op k)) x =
        Modules.bigSectionsRestrict K ((X.perfectionConeOver p hX n).π.app (op k)) y ↔
      ∃ (l : ℕ) (h : k ≤ l),
        Modules.bigSectionsRestrict K ((X.frobeniusTowerOver p hX).map (homOfLE h).op) x =
          Modules.bigSectionsRestrict K ((X.frobeniusTowerOver p hX).map (homOfLE h).op) y := by
  refine ⟨fun h ↦ ?_, fun ⟨l, hl, h⟩ ↦ ?_⟩
  · obtain ⟨l, f, hf⟩ := Modules.exists_bigSectionsRestrict_map_eq_of_isLimit K
      (X.isLimitForgetMapConePerfectionConeOver p hX n) h
    exact ⟨l, leOfHom f, hf⟩
  · have w := Modules.bigSectionsRestrict_cone_w K (X.perfectionConeOver p hX n) (homOfLE hl).op
    exact (w x).symm.trans ((congrArg _ h).trans (w y))

omit [CompactSpace X] in
/-- **Extending sections over the perfection of a morphism.** Let `j : Z ⟶ X` be a morphism of
schemes over `𝔽_p`, such as a closed immersion, with `Z` quasi-compact and quasi-separated, and let
`K` be a module on `X` such that `j^* K` is quasi-coherent. Suppose that for arbitrarily large `m`
every section of `j^* (F^m)^* K` over `Z` is pulled back from a section of `(F^m)^* K` over `X`.
Then every section of `(j^perf)^* (π n)^* K` over the perfection of `Z` is pulled back from a
section of `(π n)^* K` over the perfection of `X`. -/
theorem Hom.surjective_pullbackSections_perfection_of_frequently {Z : Scheme.{u}} [CompactSpace Z]
    [QuasiSeparatedSpace Z] (j : Z ⟶ X) (K : X.Modules)
    [((Modules.pullback j).obj K).IsQuasicoherent] (n : ℕ)
    (hK : ∃ᶠ m in Filter.atTop, Function.Surjective
      (j.pullbackSections ((Modules.pullback (X.iterateFrobenius p hX m)).obj K) ⊤)) :
    Function.Surjective ((j.perfection p (natCast_eq_zero_of_hom j hX) hX).pullbackSections
      ((Modules.pullback (X.fromPerfectionStage p hX n)).obj K) ⊤) := by
  have hZ := natCast_eq_zero_of_hom j hX
  -- All schemes are regarded as schemes over the `n`-th stage `X`. The perfection of `Z` is the
  -- point of the cone `c` over its Frobenius tower, and `u` is the perfection of `j`.
  let c := (Over.map j).mapCone (Z.perfectionConeOver p hZ n)
  let u : c.pt ⟶ (X.perfectionConeOver p hX n).pt :=
    Over.homMk (j.perfection p hZ hX) (j.perfection_fromPerfectionStage p hZ hX n)
  refine (Modules.surjective_bigSectionsRestrict_iff K u).mp fun t ↦ ?_
  -- The section `t` comes from a section `y` at the `k`-th stage of the tower of `Z`.
  obtain ⟨k, y, hy⟩ : ∃ (k : ℕ) (y : Γ((Modules.pullback
      ((Over.map j).obj ((Z.frobeniusTowerOver p hZ).obj (op k))).hom).obj K, ⊤)),
        Modules.bigSectionsRestrict K (c.π.app (op k)) y = t := by
    obtain ⟨k, y, hy⟩ := exists_bigSectionsRestrict_perfectionConeOver_eq (hX := hZ)
      (Modules.bigSectionsPullbackEquiv j K (Z.perfectionConeOver p hZ n).pt t)
    refine ⟨k, (Modules.bigSectionsPullbackEquiv j K _).symm y,
      (Modules.bigSectionsPullbackEquiv j K _).injective ?_⟩
    exact (Modules.bigSectionsPullbackEquiv_bigSectionsRestrict j K _ _).trans
      ((congrArg _ (LinearEquiv.apply_symm_apply _ y)).trans hy)
  obtain ⟨m, hm, hkm⟩ := (hK.and_eventually (Filter.eventually_ge_atTop k)).exists
  -- At a later stage `m` it extends to `X`.
  let v : (Over.map j).obj ((Z.frobeniusTowerOver p hZ).obj (op m)) ⟶
      (X.frobeniusTowerOver p hX).obj (op m) :=
    Over.homMk j (iterateFrobenius_naturality hZ hX j m).symm
  obtain ⟨s, hs⟩ := (Modules.surjective_bigSectionsRestrict_iff K v).mpr hm
    (Modules.bigSectionsRestrict K
      ((Z.frobeniusTowerOver p hZ ⋙ Over.map j).map (homOfLE hkm).op) y)
  have huv : u ≫ (X.perfectionConeOver p hX n).π.app (op m) = c.π.app (op m) ≫ v :=
    -- By definition (`perfectionConeOver_π_app`), the projection of `perfectionConeOver p _ n` to
    -- its `m`-th stage is `fromPerfectionStage p _ (n + m)`, on both sides.
    Over.OverMorphism.ext (j.perfection_fromPerfectionStage p hZ hX (n + m))
  refine ⟨Modules.bigSectionsRestrict K ((X.perfectionConeOver p hX n).π.app (op m)) s,
    (Modules.bigSectionsRestrict_comp K u _ s).symm.trans ?_⟩
  rw [huv, Modules.bigSectionsRestrict_comp, hs, Modules.bigSectionsRestrict_cone_w K c, hy]

end

end AlgebraicGeometry.Scheme
