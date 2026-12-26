/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Limit
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Limit.Sections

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

end

end AlgebraicGeometry.Scheme
