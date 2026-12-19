/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Transfer.Diagonal
public import TauCeti.Geometry.Manifold.Orientation.Cover.LivesOver

/-!
# The fundamental class of the orientation cover with pulled-back orientation coefficients

Let `M` be a compact boundaryless smooth manifold of dimension `n + 1`, orientable or not, with
orientation double cover `π : M' → M`, deck involution `τ` and orientation local system `o(TM)`,
the sign local system of `τ`. The cover is a fibration over `M` whose fibres are two points, and
its total space carries the fundamental class `[M'] ∈ Hₙ₊₁(M'; ℤ)`
(`TauCeti.Manifold.OrientationCover.coverFundamentalClass`). Over a base that need not be
orientable, Barraud, Damian, Humilière and Oancea read the classes of a total space with the
coefficients `π*o(TM)` pulled back from the base, and ask whether they live over the twisted
fundamental class `[M]_or ∈ Hₙ₊₁(M; o(TM))`
(`TauCeti.Manifold.OrientationCover.twistedFundamentalClass`).

On the cover, `π*o(TM)` has a tautological flat section: a point `x` of `M'` is an orientation of
`T_{π x} M`, and the function on the fibre over `π x` taking the value `1` at `x` and `-1` at
`τ x` is an element of the fibre of `o(TM)` there
(`IsCoveringMap.signLocalSystemDiagonal`). Through it `[M']` becomes a class
`[M']_π ∈ Hₙ₊₁(M'; π*o(TM))`
(`TauCeti.Manifold.OrientationCover.pullbackCoverFundamentalClass`). Pushed forward to the base it
is twice the twisted fundamental class (`π_*[M']_π = 2 • [M]_or`,
`TauCeti.Manifold.OrientationCover.twistedHomologyMap_projHom_pullbackCoverFundamentalClass`):
pushing forward along the section is the identification of the homology of the cover with the
homology of `M` twisted by the permutation local system, followed by antisymmetrization
(`IsCoveringMap.sectionHomologyMap_signLocalSystemDiagonal_apply`), which carries `[M']` to
`2 • [M]_or` (`OrientationCover.permutationLocalSystemToSign_coverFundamentalClass`).

Hence `[M']_π` lives over the fundamental class of `M` at every point `b`
(`TauCeti.Manifold.OrientationCover.livesOverFundamentalClass_pullbackCoverFundamentalClass`):
its localization `Hₙ₊₁(M'; π*o(TM)) → Hₙ₊₁(M', M' ∖ π⁻¹(b); π*o(TM))` at the fibre is nonzero.
Carried to the twisted local homology of `M` at `b` and contracted to `ℤ` by
`TauCeti.Manifold.OrientationCover.twistedLocalContraction`, that localization is `2`
(`twistedLocalContraction_twistedHomologyMap_fiberLocalization_pullbackCoverFundamentalClass`
in the namespace `TauCeti.Manifold.OrientationCover`). This is the sum of the readings of the two
sheets over `b`, which this file does not separate. Untwisted, the push-forward of `[M']` vanishes,
`π_*[M'] = 0` in `Hₙ₊₁(M; ℤ)`
(`TauCeti.Manifold.OrientationCover.homologyMap_projHom_coverFundamentalClass`): through a local
orientation at `b` the two sheets read `ε` and `-ε` for a unit `ε`, as
`TauCeti.RealProjectiveSpace.exists_unit_localHomologyIsoOfIsLocalHomeomorph_hom_antipode_of_even`
shows for the even-dimensional real projective spaces. For `M = ℝP²`, whose orientation cover is
the double cover `S² → ℝP²`, `[S²]` with `π*o` coefficients lives over `[ℝP²]_or`, although
`ℝP²` has no integral fundamental class.

## Main definitions

* `TauCeti.Manifold.OrientationCover.pullbackCoverFundamentalClass`: the class
  `[M']_π ∈ Hₙ₊₁(M'; π*o(TM))`.

## Main results

* `TauCeti.Manifold.OrientationCover.twistedHomologyMap_projHom_pullbackCoverFundamentalClass`:
  `π_*[M']_π = 2 • [M]_or`.
* `TauCeti.Manifold.OrientationCover.livesOverFundamentalClass_pullbackCoverFundamentalClass`:
  `[M']_π` lives over the fundamental class of `M` at every point.
* `twistedLocalContraction_twistedHomologyMap_fiberLocalization_pullbackCoverFundamentalClass`
  in the namespace `TauCeti.Manifold.OrientationCover`: its localization at the fibre over `b`,
  read in the twisted local homology of `M` at `b`, contracts to `2`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Definition 2.3 and Example 2.4).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H, the orientation
  local system and the fundamental class of a nonorientable manifold with twisted coefficients.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Module TauCeti.LocalCoefficientSystem
open scoped Manifold

namespace TauCeti.Manifold.OrientationCover

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {n : ℕ}
  (hE : finrank ℝ E = n + 1) [CompactSpace M]

variable (M) in
/-- **The fundamental class of the orientation cover with pulled-back orientation coefficients**:
the class `[M']_π ∈ Hₙ₊₁(M'; π*o(TM))` given by `[M']` and the tautological flat section of
`π*o(TM)`, whose value at an orientation `x` of `T_{π x} M` is the function on the fibre taking the
value `1` at `x` and `-1` at the opposite orientation. -/
def pullbackCoverFundamentalClass :
    twistedHomology ((pullback (projHom (E := E) M).hom).obj
      ((isCoveringMap_projHom E M).signLocalSystem ℤ _
        VectorBundleOrientationCover.proj_comp_deck)) (n + 1) :=
  (twistedHomologyCoefficientMap ((isCoveringMap_projHom E M).signLocalSystemDiagonal ℤ
      VectorBundleOrientationCover.proj_comp_deck VectorBundleOrientationCover.deck_deck)
        (n + 1)).hom
    ((twistedHomologyConstantIso _ (ModuleCat.of ℤ ℤ) (n + 1)).inv.hom (coverFundamentalClass M hE))

/-- `[M']_π` is the image of `[M']` under the change of coefficients along the tautological flat
section of `π*o(TM)`. -/
theorem pullbackCoverFundamentalClass_def :
    pullbackCoverFundamentalClass M hE =
      (twistedHomologyCoefficientMap ((isCoveringMap_projHom E M).signLocalSystemDiagonal ℤ
          VectorBundleOrientationCover.proj_comp_deck VectorBundleOrientationCover.deck_deck)
            (n + 1)).hom
        ((twistedHomologyConstantIso _ (ModuleCat.of ℤ ℤ) (n + 1)).inv.hom
          (coverFundamentalClass M hE)) :=
  (rfl)

/-- **The projection of the orientation cover carries `[M']_π` to twice the twisted fundamental
class**: `π_*[M']_π = 2 • [M]_or` in `Hₙ₊₁(M; o(TM))`. Pushing forward along the tautological
section is the identification of the homology of the cover with the homology of `M` twisted by the
permutation local system, followed by antisymmetrization, and antisymmetrization carries `[M']` to
`2 • [M]_or`. -/
theorem twistedHomologyMap_projHom_pullbackCoverFundamentalClass :
    (twistedHomologyMap (projHom M) ((isCoveringMap_projHom E M).signLocalSystem ℤ _
        VectorBundleOrientationCover.proj_comp_deck) (n + 1)).hom
          (pullbackCoverFundamentalClass M hE) =
      (2 : ℤ) • twistedFundamentalClass M hE := by
  have h := (isCoveringMap_projHom E M).sectionHomologyMap_signLocalSystemDiagonal_apply ℤ
    VectorBundleOrientationCover.proj_comp_deck VectorBundleOrientationCover.deck_deck
    (coverFundamentalClass M hE)
  rw [sectionHomologyMap_def] at h
  simp only [ModuleCat.hom_comp] at h
  rw [pullbackCoverFundamentalClass_def, ← permutationLocalSystemToSign_coverFundamentalClass hE]
  -- `[M']` lies in the singular homology of the cover, which is only definitionally the source of
  -- `twistedHomologyConstantIso`, so `LinearMap.comp_apply` cannot rewrite `h`; the composite in
  -- `h` is matched against the goal as a term instead.
  exact h

/-- **The localization of `[M']_π` at the fibre over `b`, read at `b`, contracts to `2`.** The
localization of `[M']_π` at the fibre `π⁻¹(b)`, a class of `Hₙ₊₁(M', M' ∖ π⁻¹(b); π*o(TM))`, is
carried by `π` to the twisted local homology `Hₙ₊₁(M, M ∖ {b}; o(TM))`, where the contraction of
the two orientation factors (`TauCeti.Manifold.OrientationCover.twistedLocalContraction`) reads it
as `2`, the sum of the readings of the two sheets over `b`. Untwisted, the push-forward of `[M']`
vanishes, `π_*[M'] = 0`
(`TauCeti.Manifold.OrientationCover.homologyMap_projHom_coverFundamentalClass`). -/
theorem twistedLocalContraction_twistedHomologyMap_fiberLocalization_pullbackCoverFundamentalClass
    (b : M) :
    twistedLocalContraction M hE b
        ((TopPair.twistedHomologyMap
            (fiberComplPairMap (projHom M) (Function.id_comp (projHom (E := E) M)) b)
            ((isCoveringMap_projHom E M).signLocalSystem ℤ _
              VectorBundleOrientationCover.proj_comp_deck) (n + 1)).hom
          ((((pullback (projHom (E := E) M).hom).obj ((isCoveringMap_projHom E M).signLocalSystem ℤ
              _ VectorBundleOrientationCover.proj_comp_deck)).fiberLocalization (projHom M) b
                (n + 1)).hom (pullbackCoverFundamentalClass M hE))) =
      2 := by
  -- Localization at the fibre commutes with the push-forward along `π`.
  have hloc := congrArg (fun φ ↦ φ.hom (pullbackCoverFundamentalClass M hE))
    (twistedHomologyMap_comp_fiberLocalization (projHom M)
      (Function.id_comp (projHom (E := E) M)) b ((isCoveringMap_projHom E M).signLocalSystem ℤ _
        VectorBundleOrientationCover.proj_comp_deck) (n + 1))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hloc
  -- The relative group of `M` is stated on the ambient space of a pair, which is `M` only up to
  -- unfolding, so the naturality square is applied as a term rather than by rewriting.
  refine (congrArg (twistedLocalContraction M hE b) hloc.symm).trans ?_
  rw [twistedHomologyMap_projHom_pullbackCoverFundamentalClass, map_zsmul, map_zsmul,
    twistedLocalContraction_fiberLocalization_twistedFundamentalClass, smul_eq_mul, mul_one]

/-- **`[M']_π` lives over the fundamental class of `M`** at every point `b`: its localization at
the fibre `π⁻¹(b)` is nonzero, since its push-forward to the twisted local homology of `M` at `b`
contracts to `2`. This holds whether or not `M` is orientable; for `M = ℝP²` the cover is the double
cover `S² → ℝP²`, and `[S²]` with coefficients pulled back from the orientation local system of
`ℝP²` lives over `[ℝP²]_or`. -/
theorem livesOverFundamentalClass_pullbackCoverFundamentalClass (b : M) :
    ((pullback (projHom (E := E) M).hom).obj ((isCoveringMap_projHom E M).signLocalSystem ℤ _
      VectorBundleOrientationCover.proj_comp_deck)).LivesOverFundamentalClass (projHom M) b
        (pullbackCoverFundamentalClass M hE) := by
  refine (LocalCoefficientSystem.livesOverFundamentalClass_iff _ _ _ _).2 fun h ↦
    (two_ne_zero : (2 : ℤ) ≠ 0) ?_
  have h2 :=
    twistedLocalContraction_twistedHomologyMap_fiberLocalization_pullbackCoverFundamentalClass hE b
  rw [h] at h2
  exact h2.symm.trans ((congrArg (twistedLocalContraction M hE b) (map_zero _)).trans (map_zero _))

end TauCeti.Manifold.OrientationCover
