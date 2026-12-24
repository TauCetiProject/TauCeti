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
over `X` through `F^k`.

## Main definitions

* `AlgebraicGeometry.Scheme.frobeniusTowerOver`: the Frobenius tower as a diagram over its zeroth
  stage.
* `AlgebraicGeometry.Scheme.perfectionConeOver`: the perfection, over `X` through `π n`, as a cone
  on that diagram; `AlgebraicGeometry.Scheme.isLimitPerfectionConeOver` shows that it is a limit.

## Main results

* `AlgebraicGeometry.Scheme.isColimitBigPresheafPerfectionConeOver`: the colimit formula for the
  sections of a quasi-coherent module on the perfection.
* `AlgebraicGeometry.Scheme.exists_bigSectionsRestrict_perfectionConeOver_eq` and
  `AlgebraicGeometry.Scheme.bigSectionsRestrict_perfectionConeOver_eq_iff`: its elementwise forms.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 3.
-/

public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

noncomputable section

variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)

/-- The Frobenius tower of `X` as a diagram of schemes over its zeroth stage: the `k`-th stage is
`X`, with structure morphism the `k`-fold absolute Frobenius `X ⟶ X`. -/
-- Exposed, so that the `k`-th stage is `X` over `F^k` by definition.
@[expose, simps]
def frobeniusTowerOver : ℕᵒᵖ ⥤ Over X where
  obj k := Over.mk (X.iterateFrobenius p hX k.unop)
  map {k l} f := Over.homMk ((X.frobeniusTower p hX).map f) <| by
    have := leOfHom f.unop
    simp [← iterateFrobenius_add, Nat.sub_add_cancel this]
  map_id k := by ext1; exact (X.frobeniusTower p hX).map_id k
  map_comp f g := by ext1; exact (X.frobeniusTower p hX).map_comp f g

/-- The perfection of `X`, regarded as a scheme over `X` through its projection to the `n`-th stage
of the Frobenius tower, with its projections to the stages `n + k`. -/
-- Exposed, so that its point is the perfection over `X` by definition.
@[expose, simps]
def perfectionConeOver (n : ℕ) : Cone (X.frobeniusTowerOver p hX) where
  pt := Over.mk (X.fromPerfectionStage p hX n)
  π :=
    { app k := Over.homMk (X.fromPerfectionStage p hX (n + k.unop))
        (X.fromPerfectionStage_comp_iterateFrobenius p hX n k.unop)
      naturality k l f := by
        ext1
        have h := X.fromPerfectionStage_comp_iterateFrobenius p hX (n + l.unop) (k.unop - l.unop)
        rw [Nat.add_assoc, Nat.add_sub_cancel' (leOfHom f.unop)] at h
        exact (Category.id_comp _).trans h.symm }

/-- The underlying cone of schemes of `perfectionConeOver` is a limit cone. -/
def isLimitPerfectionConeOver (n : ℕ) :
    IsLimit ((Over.forget X).mapCone (X.perfectionConeOver p hX n)) :=
  -- The `n`-fold Frobenius of the perfection identifies it with the cone `perfectionCone`.
  let φ : X.perfection p hX ≅ X.perfection p hX :=
    asIso ((X.perfection p hX).iterateFrobenius p (X.natCast_perfection_eq_zero p hX) n)
  (X.isLimitPerfectionCone p hX).ofIsoLimit <| Cone.ext φ fun k ↦
    (X.iterateFrobenius_comp_fromPerfectionStage_add p hX n k.unop).symm

/-- The stages of the Frobenius tower are affine over the zeroth stage. -/
instance isAffineHom_frobeniusTowerOver_obj_hom (k : ℕᵒᵖ) :
    IsAffineHom ((X.frobeniusTowerOver p hX).obj k).hom :=
  inferInstanceAs (IsAffineHom (X.iterateFrobenius p hX k.unop))

variable [CompactSpace X] (K : X.Modules) [K.IsQuasicoherent]

/-- **Sections on the perfection are the colimit of the sections on the stages.** For a
quasi-coherent module `K` on `X`, the group `Γ(X^perf, (π n)^* K)`, where `π n` is the projection to
the `n`-th stage, is the colimit over `k` of the groups `Γ(X, (F^k)^* K)`. -/
def isColimitBigPresheafPerfectionConeOver [QuasiSeparatedSpace X] (n : ℕ) :
    IsColimit (K.bigPresheaf.presheaf.mapCocone (X.perfectionConeOver p hX n).op) :=
  Modules.isColimitBigPresheafMapCocone K (X.isLimitPerfectionConeOver p hX n)

variable {X p hX K}

/-- Every section of `(π n)^* K` over the perfection comes from a section of `(F^k)^* K` over `X`,
for some `k`. -/
theorem exists_bigSectionsRestrict_perfectionConeOver_eq [QuasiSeparatedSpace X] {n : ℕ}
    (x : Γ((Modules.pullback (X.fromPerfectionStage p hX n)).obj K, ⊤)) :
    ∃ (k : ℕ) (y : Γ((Modules.pullback (X.iterateFrobenius p hX k)).obj K, ⊤)),
      Modules.bigSectionsRestrict K ((X.perfectionConeOver p hX n).π.app (op k)) y = x :=
  Modules.exists_bigSectionsRestrict_π_eq_of_isLimit K (X.isLimitPerfectionConeOver p hX n) x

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
      (X.isLimitPerfectionConeOver p hX n) h
    exact ⟨l, leOfHom f, hf⟩
  · have w := Modules.bigSectionsRestrict_cone_w K (X.perfectionConeOver p hX n) (homOfLE hl).op
    exact (w x).symm.trans ((congrArg _ h).trans (w y))

end

end AlgebraicGeometry.Scheme
