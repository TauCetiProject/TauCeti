/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Transfer.Diagonal
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.TwoSheets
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
in the namespace `TauCeti.Manifold.OrientationCover`). Untwisted, the push-forward of `[M']`
vanishes, `π_*[M'] = 0` in `Hₙ₊₁(M; ℤ)`
(`TauCeti.Manifold.OrientationCover.homologyMap_projHom_coverFundamentalClass`): through a local
orientation at `b` the two sheets read `ε` and `-ε` for a unit `ε`, as
`TauCeti.RealProjectiveSpace.exists_unit_localHomologyIsoOfIsLocalHomeomorph_hom_antipode_of_even`
shows for the even-dimensional real projective spaces. For `M = ℝP²`, whose orientation cover is
the double cover `S² → ℝP²`, `[S²]` with `π*o` coefficients lives over `[ℝP²]_or`, although
`ℝP²` has no integral fundamental class.

The twisted reading `2` is the sum of the readings of the two sheets over `b`. The reading of a
class on the sheet through a point `x` of the cover
(`TauCeti.Manifold.OrientationCover.sheetReading`) localizes it at `x`, carries it to the twisted
local homology of `M` at `π x` by the sheet through `x`
(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyIsoOfIsLocalHomeomorph`), and contracts.
The readings at `x` and at `τ x` add up to the reading of the fibre
(`TauCeti.Manifold.OrientationCover.sheetReading_add_sheetReading_deck`), by the decomposition of
local homology along a fibre of two points
(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyMap_eq_add_of_preimage_subset_pair`). Each
reading of `[M']_π` is a unit of `ℤ`
(`TauCeti.Manifold.OrientationCover.isUnit_sheetReading_pullbackCoverFundamentalClass`): the
tautological section identifies `π*o(TM)` with the constant system `ℤ`
(`IsCoveringMap.isIso_signLocalSystemDiagonal`), under which the localization of `[M']_π` at `x` is
the local orientation of the cover. Two units of `ℤ` with sum `2` are both `1`, so `[M']_π` reads
`1` on every sheet (`TauCeti.Manifold.OrientationCover.sheetReading_pullbackCoverFundamentalClass`):
read sheet by sheet, its localization at the fibre over `b` is `(1, 1)`.

## Main definitions

* `TauCeti.Manifold.OrientationCover.pullbackCoverFundamentalClass`: the class
  `[M']_π ∈ Hₙ₊₁(M'; π*o(TM))`.
* `TauCeti.Manifold.OrientationCover.sheetReading`: the reading of a class of `Hₙ₊₁(M'; π*o(TM))`
  on the sheet through a point of the cover.

## Main results

* `TauCeti.Manifold.OrientationCover.twistedHomologyMap_projHom_pullbackCoverFundamentalClass`:
  `π_*[M']_π = 2 • [M]_or`.
* `TauCeti.Manifold.OrientationCover.livesOverFundamentalClass_pullbackCoverFundamentalClass`:
  `[M']_π` lives over the fundamental class of `M` at every point.
* `twistedLocalContraction_twistedHomologyMap_fiberLocalization_pullbackCoverFundamentalClass`
  in the namespace `TauCeti.Manifold.OrientationCover`: its localization at the fibre over `b`,
  read in the twisted local homology of `M` at `b`, contracts to `2`.
* `TauCeti.Manifold.OrientationCover.sheetReading_add_sheetReading_deck`: the readings of the two
  sheets over a point add up to the reading of the fibre.
* `TauCeti.Manifold.OrientationCover.sheetReading_pullbackCoverFundamentalClass`: `[M']_π` reads
  `1` on every sheet.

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

/-! ### The readings of the two sheets -/

include hE in
/-- Restricting from `{b'}` to `{b}` for `b = b'` does not change the contraction. -/
private theorem twistedLocalContraction_twistedHomologyComplRestriction {b b' : M} (h : b = b')
    (α : (TopPair.ofSubset (({b'} : Set (TopCat.of M))ᶜ)).twistedHomology
      ((isCoveringMap_projHom E M).signLocalSystem ℤ _
        VectorBundleOrientationCover.proj_comp_deck) (n + 1)) :
    twistedLocalContraction M hE b
        ((((isCoveringMap_projHom E M).signLocalSystem ℤ _
          VectorBundleOrientationCover.proj_comp_deck).twistedHomologyComplRestriction
            (Set.singleton_subset_singleton.2 h) (n + 1)).hom α) =
      twistedLocalContraction M hE b' α := by
  subst h
  rw [twistedHomologyComplRestriction_refl]
  -- The contraction is stated on the pair along `id ⁻¹' {b}`, which is `{b}` by definition.
  rfl

variable (M) in
/-- **The reading of a class of the orientation cover on the sheet through `x`.** A class of
`Hₙ₊₁(M'; π*o(TM))` is localized at the point `x` of the cover, carried to the twisted local
homology `Hₙ₊₁(M, M ∖ {π x}; o(TM))` of `M` by the sheet of the cover through `x`
(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyIsoOfIsLocalHomeomorph`), and contracted to
`ℤ` (`TauCeti.Manifold.OrientationCover.twistedLocalContraction`). The readings of the two sheets
over a point add up to the contraction of the localization at the fibre
(`TauCeti.Manifold.OrientationCover.sheetReading_add_sheetReading_deck`). -/
def sheetReading (x : OrientationCover 𝓘(ℝ, E) M) :
    twistedHomology ((pullback (projHom (E := E) M).hom).obj
      ((isCoveringMap_projHom E M).signLocalSystem ℤ _
        VectorBundleOrientationCover.proj_comp_deck)) (n + 1) →ₗ[ℤ] ℤ :=
  twistedLocalContraction M hE (projHom M x) ∘ₗ
    (((isCoveringMap_projHom E M).signLocalSystem ℤ _
      VectorBundleOrientationCover.proj_comp_deck).twistedLocalHomologyIsoOfIsLocalHomeomorph
        (isCoveringMap_projHom E M).isLocalHomeomorph x (n + 1)).hom.hom ∘ₗ
      ((TopPair.ofSubset (({x} : Set (TopCat.of (OrientationCover 𝓘(ℝ, E) M))))ᶜ).twistedHomologyπ
        _ (n + 1)).hom

/-- The reading on the sheet through `x` is localization at `x`, followed by the identification of
the sheet and the contraction. -/
theorem sheetReading_apply (x : OrientationCover 𝓘(ℝ, E) M)
    (α : twistedHomology ((pullback (projHom (E := E) M).hom).obj
      ((isCoveringMap_projHom E M).signLocalSystem ℤ _
        VectorBundleOrientationCover.proj_comp_deck)) (n + 1)) :
    sheetReading M hE x α =
      twistedLocalContraction M hE (projHom M x)
        ((((isCoveringMap_projHom E M).signLocalSystem ℤ _
          VectorBundleOrientationCover.proj_comp_deck).twistedLocalHomologyIsoOfIsLocalHomeomorph
            (isCoveringMap_projHom E M).isLocalHomeomorph x (n + 1)).hom.hom
          (((TopPair.ofSubset
            (({x} : Set (TopCat.of (OrientationCover 𝓘(ℝ, E) M))))ᶜ).twistedHomologyπ
              _ (n + 1)).hom α)) :=
  (rfl)

/-- **The readings of the two sheets over a point add up to the reading of the fibre.** For a
point `x` of the orientation cover and a class `α` of `Hₙ₊₁(M'; π*o(TM))`, the readings of `α` on
the sheets through `x` and through `τ x` add up to the contraction of the localization of `α` at
the fibre `π⁻¹(π x) = {x, τ x}`, carried to `M` by `π`. -/
theorem sheetReading_add_sheetReading_deck (x : OrientationCover 𝓘(ℝ, E) M)
    (α : twistedHomology ((pullback (projHom (E := E) M).hom).obj
      ((isCoveringMap_projHom E M).signLocalSystem ℤ _
        VectorBundleOrientationCover.proj_comp_deck)) (n + 1)) :
    sheetReading M hE x α + sheetReading M hE (VectorBundleOrientationCover.deck x) α =
      twistedLocalContraction M hE (projHom M x)
        ((TopPair.twistedHomologyMap
            (fiberComplPairMap (projHom M) (Function.id_comp (projHom (E := E) M)) (projHom M x))
            ((isCoveringMap_projHom E M).signLocalSystem ℤ _
              VectorBundleOrientationCover.proj_comp_deck) (n + 1)).hom
          ((((pullback (projHom (E := E) M).hom).obj ((isCoveringMap_projHom E M).signLocalSystem ℤ
              _ VectorBundleOrientationCover.proj_comp_deck)).fiberLocalization (projHom M)
                (projHom M x) (n + 1)).hom α)) := by
  have hπ := (isCoveringMap_projHom E M).isLocalHomeomorph
  have hx' : projHom M (VectorBundleOrientationCover.deck x) = projHom M x :=
    congrFun VectorBundleOrientationCover.proj_comp_deck x
  have hxx' : x ≠ VectorBundleOrientationCover.deck x :=
    fun h ↦ VectorBundleOrientationCover.deck_ne_self x h.symm
  have hfib : projHom M ⁻¹' {projHom M x} ⊆ {x, VectorBundleOrientationCover.deck x} :=
    fun _ hy ↦ VectorBundleOrientationCover.eq_or_eq_deck (Fintype.card_fin _) hy
  have hS : ({x, VectorBundleOrientationCover.deck x} : Set (OrientationCover 𝓘(ℝ, E) M)) ⊆
      projHom M ⁻¹' (id ⁻¹' {projHom M x}) := by
    rintro y (rfl | rfl)
    · rfl
    · exact hx'
  -- The map from the fibre is the restriction to `{x, τ x}` followed by the map of `π`, which is
  -- the sum over the two sheets.
  have hmap : TopPair.twistedHomologyMap
      (fiberComplPairMap (projHom M) (Function.id_comp (projHom (E := E) M)) (projHom M x))
        ((isCoveringMap_projHom E M).signLocalSystem ℤ _
          VectorBundleOrientationCover.proj_comp_deck) (n + 1) =
      ((pullback (projHom (E := E) M).hom).obj ((isCoveringMap_projHom E M).signLocalSystem ℤ _
        VectorBundleOrientationCover.proj_comp_deck)).twistedHomologyComplRestriction hS (n + 1) ≫
        ((isCoveringMap_projHom E M).signLocalSystem ℤ _
          VectorBundleOrientationCover.proj_comp_deck).twistedLocalHomologyMap (projHom M) hfib
            (n + 1) :=
    (twistedLocalHomologyMap_def _ (projHom M) (hfib.trans hS) (n + 1)).symm.trans
      (twistedHomologyComplRestriction_comp_twistedLocalHomologyMap _ (projHom M) hS hfib
        (n + 1)).symm
  rw [twistedLocalHomologyMap_eq_add_of_preimage_subset_pair _ hπ hxx' hx' hfib,
    Preadditive.comp_add] at hmap
  have h := congrArg (fun φ ↦ twistedLocalContraction M hE (projHom M x)
    ((((pullback (projHom (E := E) M).hom).obj ((isCoveringMap_projHom E M).signLocalSystem ℤ _
      VectorBundleOrientationCover.proj_comp_deck)).fiberLocalization (projHom M) (projHom M x)
        (n + 1) ≫ φ).hom α)) hmap
  simp only [ModuleCat.hom_comp, ModuleCat.hom_add, LinearMap.add_apply, LinearMap.comp_apply,
    map_add] at h
  refine Eq.trans ?_ (h.symm.trans rfl)
  rw [sheetReading_apply, sheetReading_apply]
  congr 1
  -- Localizing at the fibre and restricting to a point of it is localizing at that point; the
  -- pairs along `{y}` and along its image in the fibre agree only up to unfolding, so `erw`.
  · erw [twistedHomologyπ_comp_twistedHomologyComplRestriction_apply,
      twistedHomologyπ_comp_twistedHomologyComplRestriction_apply]
  · erw [twistedHomologyπ_comp_twistedHomologyComplRestriction_apply,
      twistedHomologyπ_comp_twistedHomologyComplRestriction_apply,
      twistedLocalContraction_twistedHomologyComplRestriction hE hx'.symm]

/-- **`[M']_π` reads a unit on every sheet.** The localization of `[M']_π` at a point `x` of the
cover generates the twisted local homology there: the tautological section identifies `π*o(TM)`
with the constant system `ℤ` on `M'`, under which the localization of `[M']_π` is the local
orientation of the cover at `x`. Identifying the sheet through `x` and contracting are
isomorphisms onto `ℤ`, so the reading is a unit. -/
theorem isUnit_sheetReading_pullbackCoverFundamentalClass (x : OrientationCover 𝓘(ℝ, E) M) :
    IsUnit (sheetReading M hE x (pullbackCoverFundamentalClass M hE)) := by
  -- The tautological section is an isomorphism of local systems on the cover.
  have : IsIso ((isCoveringMap_projHom E M).signLocalSystemDiagonal ℤ
      VectorBundleOrientationCover.proj_comp_deck VectorBundleOrientationCover.deck_deck) :=
    (isCoveringMap_projHom E M).isIso_signLocalSystemDiagonal ℤ
      VectorBundleOrientationCover.proj_comp_deck VectorBundleOrientationCover.deck_deck
      VectorBundleOrientationCover.deck_ne_self
      (fun _ _ h ↦ VectorBundleOrientationCover.eq_or_eq_deck (Fintype.card_fin _) h)
  set P := TopPair.ofSubset (({x} : Set (TopCat.of (OrientationCover 𝓘(ℝ, E) M))))ᶜ
  set s := (isCoveringMap_projHom E M).signLocalSystemDiagonal ℤ
    VectorBundleOrientationCover.proj_comp_deck VectorBundleOrientationCover.deck_deck
  -- The reading of `[M']_π` at `x` is the image of the local orientation of the cover at `x`
  -- under a bijective linear map to `ℤ`.
  let e := ((P.twistedHomologyConstantIso (ModuleCat.of ℤ ℤ) (n + 1)).symm ≪≫
    P.twistedHomologyCoefficientIso (asIso s) (n + 1) ≪≫
      ((isCoveringMap_projHom E M).signLocalSystem ℤ _
        VectorBundleOrientationCover.proj_comp_deck).twistedLocalHomologyIsoOfIsLocalHomeomorph
          (isCoveringMap_projHom E M).isLocalHomeomorph x (n + 1)).toLinearEquiv
  let f := twistedLocalContraction M hE (projHom M x) ∘ₗ e.toLinearMap
  have hf : Function.Bijective f := (bijective_twistedLocalContraction hE _).comp e.bijective
  have hread : sheetReading M hE x (pullbackCoverFundamentalClass M hE) =
      f (singularHomologyToLocalHomology (ModuleCat.of ℤ ℤ) x (n + 1)
        (coverFundamentalClass M hE)) := by
    set c := (twistedHomologyConstantIso _ (ModuleCat.of ℤ ℤ) (n + 1)).inv.hom
      (coverFundamentalClass M hE)
    -- Localization at `x` commutes with the change of coefficients along `s` and with the
    -- comparison of constant coefficients with singular homology.
    have h₁ := congrArg (fun φ ↦ φ.hom c) (P.twistedHomologyπ_comp_twistedHomologyCoefficientMap s
      (n + 1))
    have h₂ := congrArg (fun φ ↦ φ.hom c)
      (P.twistedHomologyπ_comp_twistedHomologyConstantIso_hom (ModuleCat.of ℤ ℤ) (n + 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₁ h₂
    have hc : (twistedHomologyConstantIso _ (ModuleCat.of ℤ ℤ) (n + 1)).hom.hom c =
        coverFundamentalClass M hE :=
      congrArg (fun φ ↦ φ.hom (coverFundamentalClass M hE))
        (twistedHomologyConstantIso _ (ModuleCat.of ℤ ℤ) (n + 1)).inv_hom_id
    have h₃ : (P.twistedHomologyπ _ (n + 1)).hom c =
        (P.twistedHomologyConstantIso (ModuleCat.of ℤ ℤ) (n + 1)).inv.hom
          (singularHomologyToLocalHomology (ModuleCat.of ℤ ℤ) x (n + 1)
            (coverFundamentalClass M hE)) := by
      rw [singularHomologyToLocalHomology_eq_singularHomologyπ]
      -- `h₂` is stated with the constant system on the ambient space of `P`, so `erw`.
      erw [← hc, ← h₂]
      exact (congrArg (fun φ ↦ φ.hom ((P.twistedHomologyπ _ (n + 1)).hom c))
        (P.twistedHomologyConstantIso (ModuleCat.of ℤ ℤ) (n + 1)).hom_inv_id).symm
    rw [sheetReading_apply, pullbackCoverFundamentalClass_def]
    -- The coefficient system of the pair `P` is the constant system on `M'` only up to unfolding,
    -- so `h₁` and `h₃` are rewritten with `erw`.
    erw [← h₁, h₃]
    simp only [f, e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Iso.toLinearEquiv_apply,
      Iso.trans_hom, Iso.symm_hom, ModuleCat.hom_comp, TopPair.twistedHomologyCoefficientIso_hom,
      asIso_hom]
  have hspan := (isFundamentalClass_iff _).1 (isFundamentalClass_coverFundamentalClass hE) x
  refine Ideal.span_singleton_eq_top.1 ?_
  -- An ideal of `ℤ` is a submodule of `ℤ`, and `Ideal.span` is `Submodule.span` by definition.
  change Submodule.span ℤ {sheetReading M hE x (pullbackCoverFundamentalClass M hE)} = ⊤
  rw [hread, ← Set.image_singleton, ← Submodule.map_span, hspan, Submodule.map_top,
    LinearMap.range_eq_top.2 hf.2]

/-- **`[M']_π` reads `1` on every sheet.** For every point `x` of the orientation cover, the
localization of `[M']_π` at `x`, carried to `M` by the sheet through `x` and contracted, is `1`.
The two sheets over `b` read `1` each, so read sheet by sheet the localization of `[M']_π` at the
fibre over `b` is `(1, 1)`: the sum of the readings is the reading `2` of the whole fibre
(`twistedLocalContraction_twistedHomologyMap_fiberLocalization_pullbackCoverFundamentalClass` in the
namespace `TauCeti.Manifold.OrientationCover`), and each is a unit of `ℤ`. For `M = ℝP²` this is the
class `[S²]` with `π*o` coefficients, which lives over `[ℝP²]_or` and reads `(1, 1)` on the two
sheets. -/
theorem sheetReading_pullbackCoverFundamentalClass (x : OrientationCover 𝓘(ℝ, E) M) :
    sheetReading M hE x (pullbackCoverFundamentalClass M hE) = 1 := by
  have h := (sheetReading_add_sheetReading_deck hE x (pullbackCoverFundamentalClass M hE)).trans
    (twistedLocalContraction_twistedHomologyMap_fiberLocalization_pullbackCoverFundamentalClass hE
      (projHom M x))
  rcases Int.isUnit_iff.1 (isUnit_sheetReading_pullbackCoverFundamentalClass hE x) with h₁ | h₁ <;>
  rcases Int.isUnit_iff.1 (isUnit_sheetReading_pullbackCoverFundamentalClass hE
    (VectorBundleOrientationCover.deck x)) with h₂ | h₂ <;> omega

end TauCeti.Manifold.OrientationCover
