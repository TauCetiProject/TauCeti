/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Continuous
public import TauCeti.Geometry.Manifold.Orientation.Cover.Lift
import TauCeti.Geometry.Manifold.Degree.Continuous.RegularValue
import TauCeti.Geometry.Manifold.Sard.EqualDimension
import TauCeti.Geometry.Manifold.Topology

/-!
# The degree of an orientation-true map

Let `φ : M → N` be a continuous map between boundaryless manifolds of the same dimension, with `M`
compact and `N` connected, neither of them assumed orientable, and let `Φ` be an orientation-true
lift of `φ` (`TauCeti.Manifold.OrientationTrueLift`): a map of orientation double covers over `φ`
which commutes with the deck involutions. The covers are canonically oriented, and the **degree** of
`Φ` is its mapping degree as a map between them (`TauCeti.Manifold.OrientationTrueLift.degree`).

It is the twisted degree of `φ`: for a regular value `y` of `φ` it is the sum over the points `x` of
the fibre `φ⁻¹(y)` of the local signs `Φ.sign hdim x`, which compare the derivative of `φ` at `x`
with the bijection of orientations given by `Φ`
(`TauCeti.Manifold.OrientationTrueLift.degree_eq_finsum_sign`). In particular the sum is the same
for all regular values. If `M` and `N` are oriented and `Φ` matches the two orientations, it is the
usual mapping degree of `φ` (`TauCeti.Manifold.OrientationTrueLift.degree_eq_continuousDegree`);
every continuous map between oriented manifolds has such a lift
(`TauCeti.Manifold.OrientationTrueLift.degree_ofOrientation`).

The orientation double cover of `N` may be disconnected, so that the signed count of a map into it
could depend on the component of the regular value. For `Φ` it does not: the deck involutions
reverse the canonical orientations of both covers, so the count of `Φ` over `z` agrees with the
count over the other point of the same fibre, and one of these two points can be joined by a path to
any given point of the cover.

## Main definitions

* `TauCeti.Manifold.OrientationTrueLift.degree`: the degree of an orientation-true lift.

## Main results

* `TauCeti.Manifold.OrientationTrueLift.degree_eq_degreeAtRegularValue`: the degree of `Φ` is the
  signed count of the fibre over a regular value of any map homotopic to `Φ`.
* `TauCeti.Manifold.OrientationTrueLift.degree_eq_of_homotopic`: homotopy invariance.
* `TauCeti.Manifold.OrientationTrueLift.degree_eq_finsum_sign`: the degree of `Φ` is the sum of its
  local signs over the fibre of `φ` over a regular value.
* `TauCeti.Manifold.OrientationTrueLift.degree_eq_continuousDegree`,
  `TauCeti.Manifold.OrientationTrueLift.degree_ofOrientation`: between oriented manifolds the degree
  of a lift matching the orientations is the mapping degree.

## References

* P. Olum, *Mappings of manifolds and the notion of degree*, Annals of Mathematics 58 (1953),
  458-480.
* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5.
* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapters 15 and 17.
-/

public section

noncomputable section

open Module Set
open TauCeti.Manifold.Orientation
open TauCeti.VectorBundleOrientationCover (proj deck proj_deck deck_deck)
open scoped ContDiff Manifold

namespace TauCeti.Manifold.OrientationTrueLift

variable {E E' M N : Type} {H H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  {φ : C(M, N)}

/-- The **degree of an orientation-true lift** `Φ` of a map `φ : M → N` between manifolds of the
same dimension: the mapping degree of `Φ` as a map between the orientation double covers, with their
canonical orientations. For a regular value `y` of `φ` it is the sum of the local signs of `Φ` over
the fibre `φ⁻¹(y)`, when `N` is connected
(`TauCeti.Manifold.OrientationTrueLift.degree_eq_finsum_sign`). -/
def degree (Φ : OrientationTrueLift I J φ) (hdim : finrank ℝ E = finrank ℝ E') : ℤ :=
  continuousDegree (OrientationCover.canonicalOrientation.reindex (finCongr hdim))
    OrientationCover.canonicalOrientation Φ.toContinuousMap

variable (Φ : OrientationTrueLift I J φ) (hdim : finrank ℝ E = finrank ℝ E')

/-- The degree of an orientation-true lift is its mapping degree for the canonical orientations of
the two orientation double covers. -/
theorem degree_def : Φ.degree hdim =
    continuousDegree (OrientationCover.canonicalOrientation.reindex (finCongr hdim))
      OrientationCover.canonicalOrientation Φ.toContinuousMap :=
  (rfl)

omit [T2Space M] [CompactSpace M] [J.Boundaryless] [T2Space N] in
/-- Composing a map into the orientation double cover of `N` with the deck involution moves the
signed count over a regular value `z` to the other point of the same fibre and changes its sign. -/
private theorem degreeAtRegularValue_deck_comp
    {g : C(OrientationCover I M, OrientationCover J N)} {z : OrientationCover J N}
    (hz : IsRegularValue I J g z) :
    IsRegularValue I J (deck ∘ g) (deck z) ∧
      degreeAtRegularValue (OrientationCover.canonicalOrientation.reindex (finCongr hdim))
        OrientationCover.canonicalOrientation (deck ∘ g) (deck z) =
      -degreeAtRegularValue (OrientationCover.canonicalOrientation.reindex (finCongr hdim))
        OrientationCover.canonicalOrientation g z := by
  have hdeck (q : OrientationCover J N) :=
    OrientationCover.isOrientationReversingAt_deck (I := J) q
  refine ⟨isRegularValue_iff.2 fun p hp ↦ IsRegularPoint.comp
    (isRegularPoint_iff.2 (hdeck _).isInvertible_mfderiv.surjective)
    (hz.isRegularPoint (deck.injective hp)), ?_⟩
  rw [degreeAtRegularValue_comp_left (o' := -OrientationCover.canonicalOrientation)
    (fun w hw ↦ deck.injective hw) ((isOrientationPreservingAt_neg_left _ _ _ _).2 (hdeck z))
    fun x hx ↦ mdifferentiableAt_of_isInvertible_mfderiv
      ((isRegularPoint_iff_isInvertible_mfderiv hdim).1 (hz.isRegularPoint hx)),
    degreeAtRegularValue_neg_right]

omit [T2Space M] [CompactSpace M] [J.Boundaryless] [T2Space N] in
/-- Conjugating a map of orientation double covers by the deck involutions moves the signed count
over a regular value `z` to the other point of the same fibre. -/
private theorem degreeAtRegularValue_deck_comp_comp_deck
    {g : C(OrientationCover I M, OrientationCover J N)} {z : OrientationCover J N}
    (hz : IsRegularValue I J g z) :
    IsRegularValue I J ((deck ∘ g) ∘ deck) (deck z) ∧
      degreeAtRegularValue (OrientationCover.canonicalOrientation.reindex (finCongr hdim))
        OrientationCover.canonicalOrientation ((deck ∘ g) ∘ deck) (deck z) =
      degreeAtRegularValue (OrientationCover.canonicalOrientation.reindex (finCongr hdim))
        OrientationCover.canonicalOrientation g z := by
  obtain ⟨hreg, hcount⟩ := degreeAtRegularValue_deck_comp hdim hz
  refine ⟨hreg.comp fun p _ ↦ isRegularPoint_iff.2
    (OrientationCover.isOrientationReversingAt_deck p).isInvertible_mfderiv.surjective, ?_⟩
  have hδ : ⇑(OrientationCover.deckDiffeomorph (I := I) (M := M) 1) = deck :=
    funext (OrientationCover.deckDiffeomorph_apply 1)
  rw [← neg_neg (degreeAtRegularValue _ _ g z), ← hcount, ← hδ]
  exact (OrientationCover.deckDiffeomorph 1
    ).degreeAtRegularValue_comp_diffeomorph_of_isOrientationReversingAt one_ne_zero _
      (fun p ↦ hδ ▸ (OrientationCover.isOrientationReversingAt_deck p).reindex (finCongr hdim)) _ _

variable [I.Boundaryless] [ConnectedSpace N]

omit [I.Boundaryless] in
include hdim in
/-- An orientation-true lift is homotopic to a map of orientation double covers with a regular
value. -/
private theorem exists_homotopic_isRegularValue :
    ∃ g : C(OrientationCover I M, OrientationCover J N), ∃ z,
      Φ.toContinuousMap.Homotopic g ∧ IsRegularValue I J g z := by
  obtain ⟨g, hg, hΦg, -⟩ := exists_contMDiff_homotopic_and_continuousDegree_eq_degree
    (OrientationCover.canonicalOrientation.reindex (finCongr hdim))
    OrientationCover.canonicalOrientation Φ.toContinuousMap
  have : Nonempty (OrientationCover J N) :=
    (VectorBundleOrientationCover.surjective_proj (F := E')
      (E := (TangentSpace J : N → Type _)) (Fintype.card_fin _)).nonempty
  obtain ⟨z, hz⟩ := (dense_isRegularValue hdim (hg.mdifferentiable (by simp))).nonempty
  exact ⟨g, z, hΦg, hz⟩

/-- **The degree of an orientation-true lift is a signed count of preimages.** Let `g` be a map of
orientation double covers homotopic to `Φ`, not necessarily commuting with the deck involutions.
Over every regular value `z` of `g`, in any component of the cover of `N`, the signed count of the
fibre of `g` is the degree of `Φ`. -/
theorem degree_eq_degreeAtRegularValue {g : C(OrientationCover I M, OrientationCover J N)}
    (hg : Φ.toContinuousMap.Homotopic g) {z : OrientationCover J N} (hz : IsRegularValue I J g z) :
    Φ.degree hdim =
      degreeAtRegularValue (OrientationCover.canonicalOrientation.reindex (finCongr hdim))
        OrientationCover.canonicalOrientation g z := by
  obtain ⟨g₀, hg₀, hΦg₀, hdeg⟩ := exists_contMDiff_homotopic_and_continuousDegree_eq_degree
    (OrientationCover.canonicalOrientation.reindex (finCongr hdim))
    OrientationCover.canonicalOrientation Φ.toContinuousMap
  have : Nonempty (OrientationCover J N) := ⟨z⟩
  have hz₀ : ∃ z₀, IsRegularValue I J g₀ z₀ :=
    (dense_isRegularValue hdim (hg₀.mdifferentiable (by simp))).nonempty
  have := J.pathConnectedSpace N
  rw [degree_def, hdeg, degree_eq_degreeAtRegularValue_choose hz₀]
  rcases VectorBundleOrientationCover.joined_or_joined_deck (Fintype.card_fin _) hz₀.choose z
    with h | h
  · exact degreeAtRegularValue_eq_of_homotopic_of_joined _ _ (hΦg₀.symm.trans hg) h
      hz₀.choose_spec hz
  · -- Conjugate `g` by the deck involutions; the lift `Φ` commutes with them.
    let δ : C(OrientationCover I M, OrientationCover I M) := deck.toContinuousMap
    let δ' : C(OrientationCover J N, OrientationCover J N) := deck.toContinuousMap
    have hΦ : (δ'.comp Φ.toContinuousMap).comp δ = Φ.toContinuousMap :=
      ContinuousMap.ext fun p ↦ by simp [δ, δ']
    have hh : Φ.toContinuousMap.Homotopic ((δ'.comp g).comp δ) := by
      conv_lhs => rw [← hΦ]
      exact ((ContinuousMap.Homotopic.refl δ').comp hg).comp (.refl δ)
    obtain ⟨hreg, hcount⟩ := degreeAtRegularValue_deck_comp_comp_deck hdim hz
    exact (degreeAtRegularValue_eq_of_homotopic_of_joined _ _ (hΦg₀.symm.trans hh) h
      hz₀.choose_spec hreg).trans hcount

/-- **Homotopy invariance of the degree.** Orientation-true lifts, possibly of different maps, which
are homotopic as maps of orientation double covers have the same degree. -/
theorem degree_eq_of_homotopic {ψ : C(M, N)} (Φ : OrientationTrueLift I J φ)
    (Ψ : OrientationTrueLift I J ψ) (h : Φ.toContinuousMap.Homotopic Ψ.toContinuousMap) :
    Φ.degree hdim = Ψ.degree hdim := by
  obtain ⟨g, z, hΨg, hz⟩ := Ψ.exists_homotopic_isRegularValue hdim
  rw [Φ.degree_eq_degreeAtRegularValue hdim (h.trans hΨg) hz,
    Ψ.degree_eq_degreeAtRegularValue hdim hΨg hz]

/-- **The twisted degree formula at a regular value.** Let `φ : M → N` be a continuous map from a
compact manifold to a connected manifold of the same dimension, both boundaryless and neither
assumed orientable, let `Φ` be an orientation-true lift of `φ`, and let `y` be a regular value of
`φ`. Then the degree of `Φ` is the sum of the local signs of `Φ` over the fibre `φ⁻¹(y)`. -/
theorem degree_eq_finsum_sign {y : N} (hy : IsRegularValue I J φ y) :
    Φ.degree hdim = ∑ᶠ x ∈ φ ⁻¹' {y}, Φ.sign hdim x := by
  obtain ⟨z, rfl⟩ := VectorBundleOrientationCover.surjective_proj (F := E')
    (E := (TangentSpace J : N → Type _)) (ι := Fin (finrank ℝ E')) (Fintype.card_fin _) y
  rw [Φ.degree_eq_degreeAtRegularValue hdim (.refl _) (Φ.isRegularValue hy),
    degreeAtRegularValue_def]
  exact finsum_mem_eq_of_bijOn proj (Φ.bijOn_proj z) fun p _ ↦ Φ.orientationSign_eq_sign hdim p

/-- Reversing an orientation-true lift negates its degree. -/
@[simp]
theorem degree_neg : (-Φ).degree hdim = -Φ.degree hdim := by
  obtain ⟨g, z, hΦg, hz⟩ := Φ.exists_homotopic_isRegularValue hdim
  obtain ⟨hreg, hcount⟩ := degreeAtRegularValue_deck_comp hdim hz
  let δ : C(OrientationCover J N, OrientationCover J N) := deck.toContinuousMap
  have hneg : (-Φ).toContinuousMap.Homotopic (δ.comp g) :=
    (ContinuousMap.Homotopic.refl δ).comp hΦg
  rw [Φ.degree_eq_degreeAtRegularValue hdim hΦg hz, ← hcount]
  exact (-Φ).degree_eq_degreeAtRegularValue hdim hneg hreg

/-- **The degree of the lift matching two orientations** `o` of `M` and `o'` of `N` is the mapping
degree of `φ` for these orientations. -/
theorem degree_ofOrientation (o : Orientation I M (Fin (finrank ℝ E)))
    (o' : Orientation J N (Fin (finrank ℝ E'))) :
    (ofOrientation o o' φ).degree hdim = continuousDegree (o.reindex (finCongr hdim)) o' φ := by
  -- Replace `φ` by a homotopic smooth map, which has a regular value.
  obtain ⟨ψ, hψ, hφψ, hdeg⟩ :=
    exists_contMDiff_homotopic_and_continuousDegree_eq_degree (o.reindex (finCongr hdim)) o' φ
  have hy : ∃ y, IsRegularValue I J ψ y :=
    (dense_isRegularValue hdim (hψ.mdifferentiable (by simp))).nonempty
  rw [degree_eq_of_homotopic hdim _ _ (homotopic_ofOrientation o o' hφψ), hdeg,
    degree_eq_degreeAtRegularValue_choose hy, degree_eq_finsum_sign _ hdim hy.choose_spec,
    degreeAtRegularValue_def]
  exact finsum_mem_congr rfl fun x _ ↦ sign_ofOrientation hdim o o' x

/-- **The degree in the oriented case.** If an orientation-true lift of `φ : M → N` carries an
orientation `o` of `M` to an orientation `o'` of `N`, then its degree is the mapping degree of `φ`
for these orientations. -/
theorem degree_eq_continuousDegree (o : Orientation I M (Fin (finrank ℝ E)))
    (o' : Orientation J N (Fin (finrank ℝ E')))
    (h : ∀ x, Φ.mapOrientation x (o.orientationAt x) = o'.orientationAt (φ x)) :
    Φ.degree hdim = continuousDegree (o.reindex (finCongr hdim)) o' φ := by
  rw [Φ.eq_ofOrientation o o' h]
  exact degree_ofOrientation hdim o o'

/-- The identity lift of the identity of a connected compact manifold has degree `1`, whether or not
the manifold is orientable. -/
@[simp]
theorem degree_id [ConnectedSpace M] :
    (OrientationTrueLift.id : OrientationTrueLift I I (.id M)).degree rfl = 1 := by
  obtain ⟨x⟩ : Nonempty M := inferInstance
  rw [degree_eq_finsum_sign _ rfl (y := x) (isRegularValue_id x)]
  simp

end TauCeti.Manifold.OrientationTrueLift
