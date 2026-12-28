/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Cover.Smooth
public import TauCeti.Geometry.Manifold.Orientation.Sign
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Topology.VectorBundle.Orientation.Cover.Transport
import TauCeti.Geometry.Manifold.Instances.Comap.MDifferentiable
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Orientation-true maps and their local signs

A continuous map `φ : M → N` between manifolds is **orientation-true** when it is covered by a map
of orientation double covers commuting with the deck involutions. Such a lift `Φ` selects,
continuously in `x`, a bijection between the orientations of `T_x M` and those of `T_{φ x} N`. It
is `TauCeti.Manifold.OrientationTrueLift I J φ`. Neither manifold needs to be orientable, and `φ`
need not be differentiable: if `φ` is a local diffeomorphism its derivative gives a lift, and if `M`
and `N` are oriented then every continuous map has the lift matching the two orientations
(`TauCeti.Manifold.OrientationTrueLift.ofOrientation`), but in general the lift is a choice, which
can be reversed on each component of `M`.

The lift sends an orientation `o` of `T_x M` to the orientation `Φ.mapOrientation x o` of
`T_{φ x} N`, and this commutes with the transport of orientations along paths
(`TauCeti.Manifold.OrientationTrueLift.orientationTransport_map_mapOrientation`).

Let `M` and `N` have the same dimension. The **sign** `Φ.sign hdim x` compares `Φ` with the
derivative of `φ` at `x`: it is the sign of the derivative for any orientation `o` of `T_x M` and
its image under `Φ` (`TauCeti.Manifold.OrientationTrueLift.sign_eq_linearMapSign`), hence `0` where
the derivative is singular. Equivalently, it is the orientation sign of `Φ` at either point over
`x`, for the canonical orientations of the two covers
(`TauCeti.Manifold.OrientationTrueLift.orientationSign_eq_sign`). If `Φ` matches orientations of `M`
and `N`, it is the orientation sign of `φ`
(`TauCeti.Manifold.OrientationTrueLift.sign_eq_orientationSign_of_mapOrientation_eq`).

## Main definitions

* `TauCeti.Manifold.OrientationTrueLift I J φ`: the lifts of `φ` to the orientation double covers
  which commute with the deck involutions.
* `TauCeti.Manifold.OrientationTrueLift.id`: the identity lift of the identity map.
* `TauCeti.Manifold.OrientationTrueLift.ofOrientation`: the lift matching orientations of `M` and
  `N`.
* `TauCeti.Manifold.OrientationTrueLift.mapOrientation`: the map on orientations of tangent spaces.
* `TauCeti.Manifold.OrientationTrueLift.sign`: the local sign of a lift at a point of `M`.

## Main results

* `TauCeti.Manifold.OrientationTrueLift.orientationTransport_map_mapOrientation`: a lift commutes
  with the transport of orientations.
* `TauCeti.Manifold.OrientationTrueLift.orientationSign_eq_sign`: the sign is read at either point
  of the fibre of the cover.
* `TauCeti.Manifold.OrientationTrueLift.sign_eq_linearMapSign`,
  `TauCeti.Manifold.OrientationTrueLift.sign_eq_ite_mul_linearMapSign`: the sign compares the lift
  with the derivative.
* `TauCeti.Manifold.OrientationTrueLift.eq_ofOrientation`: a lift matching orientations of `M` and
  `N` is the lift `ofOrientation`.
* `TauCeti.Manifold.OrientationTrueLift.homotopic_ofOrientation`: homotopic maps have homotopic
  lifts matching orientations.
* `TauCeti.Manifold.OrientationTrueLift.sign_ofOrientation`: the sign of the lift matching
  orientations is the orientation sign.
* `TauCeti.Manifold.OrientationTrueLift.isRegularValue`: regular values of `φ` lift to regular
  values of `Φ`.

## References

* P. Olum, *Mappings of manifolds and the notion of degree*, Annals of Mathematics 58 (1953),
  458-480 (orientation-true maps).
* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 15, The Orientation Covering.
-/

public section

noncomputable section

open Module Set
open TauCeti.Manifold.Orientation
open TauCeti.VectorBundleOrientationCover (proj deck proj_deck deck_deck)
open scoped Manifold

namespace TauCeti.Manifold

variable {E E' H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I 1 M] [IsManifold J 1 N] {φ : C(M, N)}

variable (I J) in
/-- An **orientation-true lift** of a continuous map `φ : M → N`: a continuous map of orientation
double covers which lies over `φ` and commutes with the deck involutions. It assigns to every
orientation of `T_x M` an orientation of `T_{φ x} N`, continuously in `x`, and opposite
orientations to opposite orientations. -/
structure OrientationTrueLift (φ : C(M, N)) extends
    C(OrientationCover I M, OrientationCover J N) where
  /-- The lift lies over `φ`. -/
  proj_apply' (p : OrientationCover I M) : (toFun p).proj = φ p.proj
  /-- The lift commutes with the deck involutions. -/
  map_deck' (p : OrientationCover I M) : toFun (deck p) = deck (toFun p)

namespace OrientationTrueLift

instance : FunLike (OrientationTrueLift I J φ) (OrientationCover I M) (OrientationCover J N) where
  coe Φ := Φ.toFun
  coe_injective Φ Ψ h := by
    obtain ⟨⟨_, _⟩, _, _⟩ := Φ
    obtain ⟨⟨_, _⟩, _, _⟩ := Ψ
    congr

instance : ContinuousMapClass (OrientationTrueLift I J φ) (OrientationCover I M)
    (OrientationCover J N) where
  map_continuous Φ := Φ.continuous_toFun

@[ext]
theorem ext {Φ Ψ : OrientationTrueLift I J φ} (h : ∀ p, Φ p = Ψ p) : Φ = Ψ :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_toContinuousMap (Φ : OrientationTrueLift I J φ) : ⇑Φ.toContinuousMap = Φ :=
  (rfl)

variable (Φ : OrientationTrueLift I J φ)

/-- An orientation-true lift of `φ` lies over `φ`. -/
@[simp]
theorem proj_apply (p : OrientationCover I M) : (Φ p).proj = φ p.proj :=
  Φ.proj_apply' p

/-- An orientation-true lift commutes with the deck involutions. -/
@[simp]
theorem map_deck (p : OrientationCover I M) : Φ (deck p) = deck (Φ p) :=
  Φ.map_deck' p

theorem proj_comp : proj ∘ Φ = φ ∘ proj :=
  funext Φ.proj_apply

/-- The identity of the orientation double cover, as an orientation-true lift of the identity. -/
protected def id : OrientationTrueLift I I (ContinuousMap.id M) where
  __ := ContinuousMap.id (OrientationCover I M)
  proj_apply' _ := rfl
  map_deck' _ := rfl

@[simp]
theorem id_apply (p : OrientationCover I M) :
    (OrientationTrueLift.id : OrientationTrueLift I I (.id M)) p = p :=
  (rfl)

/-- Reversing an orientation-true lift: the composite of `Φ` with the deck involution of the
target. -/
instance : Neg (OrientationTrueLift I J φ) where
  neg Φ :=
    { toFun p := deck (Φ p)
      continuous_toFun := deck.continuous.comp (map_continuous Φ)
      proj_apply' p := by simp
      map_deck' p := by simp }

@[simp]
theorem neg_apply (p : OrientationCover I M) : (-Φ) p = deck (Φ p) :=
  (rfl)

/-- Reversing an orientation-true lift twice gives back the lift, since the deck involution is an
involution; Mathlib's `neg_neg` then simplifies double negations. -/
instance : InvolutiveNeg (OrientationTrueLift I J φ) where
  neg_neg Φ := ext fun p ↦ by simp [deck_deck]

/-- The fibre of an orientation-true lift over a point `z` projects bijectively onto the fibre of
`φ` over the base point of `z`. -/
theorem bijOn_proj [FiniteDimensional ℝ E] (z : OrientationCover J N) :
    BijOn proj (Φ ⁻¹' {z}) (φ ⁻¹' {z.proj}) := by
  refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mem_preimage, mem_singleton_iff, ← Φ.proj_apply, hp]
  · refine (VectorBundleOrientationCover.eq_or_eq_deck (Fintype.card_fin _) hpq).resolve_right
      fun h ↦ VectorBundleOrientationCover.deck_ne_self z ?_
    rw [mem_preimage, mem_singleton_iff] at hp hq
    rw [← hq, ← map_deck, ← h, hp, hq]
  · obtain ⟨p, rfl⟩ := VectorBundleOrientationCover.surjective_proj (F := E)
      (E := (TangentSpace I : M → Type _)) (ι := Fin (finrank ℝ E)) (Fintype.card_fin _) x
    rcases VectorBundleOrientationCover.eq_or_eq_deck (Fintype.card_fin _)
      ((Φ.proj_apply p).trans hx) with h | h
    · exact ⟨p, h, rfl⟩
    · exact ⟨deck p, by simp [h], proj_deck p⟩

/-- An orientation-true lift is differentiable at `p` exactly when `φ` is differentiable at the
base point of `p`. -/
theorem mdifferentiableAt_iff {p : OrientationCover I M} :
    MDifferentiableAt I J Φ p ↔ MDifferentiableAt I J φ p.proj := by
  rw [← (OrientationCover.isLocalDiffeomorph_proj (I := I) (M := M) (n := 1) p
    ).mdifferentiableAt_comp_iff one_ne_zero, ← Φ.proj_comp]
  exact ((OrientationCover.isCoveringMap_proj J N).isLocalHomeomorph
    ).mdifferentiableAt_chartedSpaceComap_iff.trans
      (and_iff_right (map_continuous Φ).continuousAt)

/-- The derivative of an orientation-true lift at `p` is the derivative of `φ` at the base point of
`p`, read through the derivatives of the two covering projections. -/
theorem mfderiv_proj_mfderiv_apply (p : OrientationCover I M) (v : TangentSpace I p) :
    (mfderiv J J (proj : OrientationCover J N → N) (Φ p) (mfderiv I J Φ p v) : E') =
      mfderiv I J φ p.proj (mfderiv I I (proj : OrientationCover I M → M) p v) := by
  by_cases hφ : MDifferentiableAt I J φ p.proj
  · have h : mfderiv I J (proj ∘ Φ) p = mfderiv I J (φ ∘ proj) p := by rw [Φ.proj_comp]
    rw [mfderiv_comp p (OrientationCover.contMDiff_proj.mdifferentiableAt one_ne_zero)
      (Φ.mdifferentiableAt_iff.2 hφ), mfderiv_comp p hφ
      (OrientationCover.contMDiff_proj.mdifferentiableAt one_ne_zero)] at h
    exact DFunLike.congr_fun h v
  · rw [mfderiv_zero_of_not_mdifferentiableAt hφ,
      mfderiv_zero_of_not_mdifferentiableAt (mt Φ.mdifferentiableAt_iff.1 hφ)]
    exact map_zero _

/-- A point of the cover is a regular point of an
orientation-true lift of `φ` when its base point is a regular point of `φ`. -/
theorem isRegularPoint {p : OrientationCover I M}
    (hp : IsRegularPoint I J φ p.proj) : IsRegularPoint I J Φ p := by
  obtain ⟨D, hD⟩ := OrientationCover.isLocalDiffeomorph_proj (I := I) (M := M) (n := 1)
    |>.isInvertible_mfderiv one_ne_zero p
  obtain ⟨D', hD'⟩ := OrientationCover.isLocalDiffeomorph_proj (I := J) (M := N) (n := 1)
    |>.isInvertible_mfderiv one_ne_zero (Φ p)
  have h := Φ.mfderiv_proj_mfderiv_apply p
  rw [← hD, ← hD'] at h
  rw [isRegularPoint_iff] at hp ⊢
  have h' : D' ∘ mfderiv I J Φ p = mfderiv I J φ p.proj ∘ D := funext h
  exact (EquivLike.comp_surjective _ D').1 (h' ▸ hp.comp D.surjective)

/-- A point of the cover whose base point is a regular value
of `φ` is a regular value of every orientation-true lift of `φ`. -/
theorem isRegularValue {z : OrientationCover J N}
    (hz : IsRegularValue I J φ z.proj) : IsRegularValue I J Φ z := by
  refine isRegularValue_iff.2 ?_
  rintro p rfl
  exact Φ.isRegularPoint (hz.isRegularPoint (Φ.proj_apply p).symm)

/-! ### The induced map on orientations -/

/-- The map from the orientations of `T_x M` to those of `T_{φ x} N` given by an orientation-true
lift of `φ`. -/
def mapOrientation (x : M) (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) :
    _root_.Orientation ℝ (TangentSpace J (φ x)) (Fin (finrank ℝ E')) :=
  VectorBundleOrientationCover.fiberEquiv E' (TangentSpace J : N → Type _) _ (φ x)
    ⟨Φ ⟨x, o⟩, Φ.proj_apply _⟩

/-- An orientation-true lift sends the point `(x, o)` of the cover to `(φ x, Φ o)`. -/
theorem apply_mk (x : M) (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) :
    Φ ⟨x, o⟩ = ⟨φ x, Φ.mapOrientation x o⟩ := by
  have h := (VectorBundleOrientationCover.fiberEquiv E' (TangentSpace J : N → Type _)
    (Fin (finrank ℝ E')) (φ x)).symm_apply_apply ⟨Φ ⟨x, o⟩, Φ.proj_apply _⟩
  rw [VectorBundleOrientationCover.fiberEquiv_symm_apply] at h
  exact (congrArg Subtype.val h).symm

/-- An orientation-true lift sends an orientation `o` of `T_x M` to `o'` exactly when it sends the
point `(x, o)` of the cover to `(φ x, o')`. -/
theorem mapOrientation_eq_iff {x : M}
    {o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    {o' : _root_.Orientation ℝ (TangentSpace J (φ x)) (Fin (finrank ℝ E'))} :
    Φ.mapOrientation x o = o' ↔ Φ ⟨x, o⟩ = ⟨φ x, o'⟩ := by
  rw [apply_mk, VectorBundleOrientationCover.mk_eq_mk_iff]

/-- An orientation-true lift sends opposite orientations to opposite orientations. -/
@[simp]
theorem mapOrientation_neg (x : M)
    (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) :
    Φ.mapOrientation x (-o) = -Φ.mapOrientation x o := by
  rw [mapOrientation_eq_iff]
  have h := (Φ.map_deck ⟨x, o⟩).trans (congrArg deck (Φ.apply_mk x o))
  rwa [VectorBundleOrientationCover.deck_apply,
    VectorBundleOrientationCover.deck_apply] at h

/-- An orientation-true lift sends different orientations of a tangent space to different ones. -/
theorem mapOrientation_injective (x : M) : Function.Injective (Φ.mapOrientation x) := by
  intro o o' h
  rcases VectorBundleOrientationCover.eq_or_eq_deck (F := E)
    (p := (⟨x, o'⟩ : OrientationCover I M)) (q := ⟨x, o⟩) (Fintype.card_fin _) rfl with hq | hq
  · exact VectorBundleOrientationCover.mk_eq_mk_iff.1 hq
  · rw [VectorBundleOrientationCover.mk_eq_mk_iff.1
      (hq.trans (VectorBundleOrientationCover.deck_apply _)), mapOrientation_neg] at h
    exact (Module.Ray.ne_neg_self _ h.symm).elim

/-- The reversed lift sends an orientation to the opposite one. -/
@[simp]
theorem neg_mapOrientation (x : M)
    (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) :
    (-Φ).mapOrientation x o = -Φ.mapOrientation x o := by
  rw [mapOrientation_eq_iff, neg_apply, apply_mk, VectorBundleOrientationCover.deck_apply]

/-- The identity lift is the identity on orientations. -/
@[simp]
theorem id_mapOrientation (x : M)
    (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) :
    (OrientationTrueLift.id : OrientationTrueLift I I (.id M)).mapOrientation x o = o :=
  (mapOrientation_eq_iff _).2 (id_apply _)

/-- **An orientation-true lift commutes with the transport of orientations**: transport along the
image under `φ` of a path `γ` corresponds to transport along `γ`. -/
theorem orientationTransport_map_mapOrientation {x y : M} (γ : Path x y)
    (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) :
    VectorBundleOrientationCover.orientationTransport (TangentSpace J : N → Type _)
        (Fintype.card_fin _) (γ.map φ.continuous) (Φ.mapOrientation x o) =
      Φ.mapOrientation y (VectorBundleOrientationCover.orientationTransport
        (TangentSpace I : M → Type _) (Fintype.card_fin _) γ o) := by
  have covM := OrientationCover.isCoveringMap_proj I M
  have covN := OrientationCover.isCoveringMap_proj J N
  have h := covM.coe_monodromy_map covN (g := Φ.toContinuousMap)
    (f := φ) Φ.proj_comp (.mk γ) ⟨⟨x, o⟩, rfl⟩ ⟨⟨φ x, Φ.mapOrientation x o⟩, rfl⟩ (Φ.apply_mk x o)
  rw [← Path.Homotopic.Quotient.mk_map] at h
  rw [VectorBundleOrientationCover.orientationTransport_apply,
    VectorBundleOrientationCover.orientationTransport_apply]
  obtain ⟨o', ho'⟩ := (VectorBundleOrientationCover.fiberEquiv E (TangentSpace I : M → Type _)
    (Fin (finrank ℝ E)) y).symm.surjective (covM.monodromy (.mk γ) ⟨⟨x, o⟩, rfl⟩)
  rw [← ho', VectorBundleOrientationCover.fiberEquiv_symm_apply] at h
  rw [← ho', Equiv.apply_symm_apply, ← Equiv.eq_symm_apply,
    VectorBundleOrientationCover.fiberEquiv_symm_apply]
  exact Subtype.ext (h.trans (Φ.apply_mk y o'))

section OfOrientation

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- The **orientation-true lift matching two orientations**: for orientations `o` of `M` and `o'` of
`N`, the lift of `φ` which sends the orientation of `M` at every point `x` to the orientation of `N`
at `φ x`, and the opposite orientation to the opposite one. It reads `φ` in the trivializations of
the two orientation double covers given by `o` and `o'`. -/
def ofOrientation (o : Orientation I M (Fin (finrank ℝ E)))
    (o' : Orientation J N (Fin (finrank ℝ E'))) (φ : C(M, N)) : OrientationTrueLift I J φ where
  toFun p := o'.toVectorBundleOrientation.coverHomeomorph (Fintype.card_fin _)
    (Prod.map φ id ((o.toVectorBundleOrientation.coverHomeomorph (Fintype.card_fin _)).symm p))
  continuous_toFun := (Homeomorph.continuous _).comp
    ((φ.continuous.prodMap continuous_id).comp (Homeomorph.continuous _))
  proj_apply' p := by simp
  map_deck' p := by
    obtain ⟨q, rfl⟩ :=
      (o.toVectorBundleOrientation.coverHomeomorph (Fintype.card_fin _)).surjective p
    simp only [VectorBundleOrientation.deck_coverHomeomorph, Homeomorph.symm_apply_apply,
      Prod.map_fst, Prod.map_snd, Prod.map_apply, id_eq]

/-- The lift matching orientations `o` and `o'` reads `φ` in the trivializations of the orientation
double covers given by `o` and `o'`. -/
theorem ofOrientation_apply (o : Orientation I M (Fin (finrank ℝ E)))
    (o' : Orientation J N (Fin (finrank ℝ E'))) (φ : C(M, N)) (p : OrientationCover I M) :
    ofOrientation o o' φ p = o'.toVectorBundleOrientation.coverHomeomorph (Fintype.card_fin _)
      (Prod.map φ id ((o.toVectorBundleOrientation.coverHomeomorph (Fintype.card_fin _)).symm p)) :=
  (rfl)

/-- The lift matching orientations `o` of `M` and `o'` of `N` sends the orientation of `M` at `x` to
the orientation of `N` at `φ x`. -/
@[simp]
theorem mapOrientation_ofOrientation (o : Orientation I M (Fin (finrank ℝ E)))
    (o' : Orientation J N (Fin (finrank ℝ E'))) (φ : C(M, N)) (x : M) :
    (ofOrientation o o' φ).mapOrientation x (o.orientationAt x) = o'.orientationAt (φ x) := by
  rw [mapOrientation_eq_iff, ofOrientation_apply, ← toVectorBundleOrientation_apply o x,
    VectorBundleOrientation.coverHomeomorph_symm_apply_mk, Prod.map_apply, id_eq,
    VectorBundleOrientation.coverHomeomorph_apply_zero, toVectorBundleOrientation_apply]

/-- **A lift matching orientations is the lift `ofOrientation`.** An orientation-true lift of `φ`
which sends the orientation `o` of `M` at every point `x` to the orientation `o'` of `N` at `φ x` is
`TauCeti.Manifold.OrientationTrueLift.ofOrientation o o' φ`. -/
theorem eq_ofOrientation (o : Orientation I M (Fin (finrank ℝ E)))
    (o' : Orientation J N (Fin (finrank ℝ E')))
    (h : ∀ x, Φ.mapOrientation x (o.orientationAt x) = o'.orientationAt (φ x)) :
    Φ = ofOrientation o o' φ := by
  ext1 ⟨x, o₀⟩
  have hcard : Fintype.card (Fin (finrank ℝ E)) = finrank ℝ (TangentSpace I x) :=
    Fintype.card_fin _
  rw [Φ.apply_mk, (ofOrientation o o' φ).apply_mk, VectorBundleOrientationCover.mk_eq_mk_iff]
  rcases _root_.Orientation.eq_or_eq_neg_of_card_eq_finrank o₀ (o.orientationAt x) hcard
    with rfl | rfl
  · rw [h, mapOrientation_ofOrientation]
  · rw [mapOrientation_neg, mapOrientation_neg, h, mapOrientation_ofOrientation]

/-- **Homotopic maps have homotopic matching lifts.** A homotopy from `φ` to `ψ` lifts to a homotopy
between the lifts matching orientations `o` of `M` and `o'` of `N`: in the trivializations of the
two orientation double covers given by `o` and `o'`, it is the product of the homotopy with the
identity of the two orientations. -/
theorem homotopic_ofOrientation (o : Orientation I M (Fin (finrank ℝ E)))
    (o' : Orientation J N (Fin (finrank ℝ E'))) {φ ψ : C(M, N)} (h : φ.Homotopic ψ) :
    (ofOrientation o o' φ).toContinuousMap.Homotopic (ofOrientation o o' ψ).toContinuousMap := by
  have hcomp (χ : C(M, N)) : (ofOrientation o o' χ).toContinuousMap =
      (o'.toVectorBundleOrientation.coverHomeomorph (Fintype.card_fin _)).toContinuousMap.comp
        ((χ.prodMap (.id (Fin 2))).comp (o.toVectorBundleOrientation.coverHomeomorph
          (Fintype.card_fin _)).symm.toContinuousMap) :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [hcomp, hcomp]
  exact (ContinuousMap.Homotopic.refl _).comp ((h.prodMap (.refl _)).comp (.refl _))

end OfOrientation

section Sign

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- The **local sign** of an orientation-true lift `Φ` of `φ : M → N` at a point `x`, for manifolds
of the same dimension: the orientation sign of `Φ` at a point of the orientation double cover over
`x`, for the canonical orientations of the covers. It does not depend on that point
(`TauCeti.Manifold.OrientationTrueLift.orientationSign_eq_sign`), and it compares `Φ` with the
derivative of `φ` at `x` (`TauCeti.Manifold.OrientationTrueLift.sign_eq_linearMapSign`). -/
def sign (hdim : finrank ℝ E = finrank ℝ E') (x : M) : ℤ :=
  orientationSign (OrientationCover.canonicalOrientation.reindex (finCongr hdim))
    OrientationCover.canonicalOrientation Φ
    (VectorBundleOrientationCover.surjective_proj (F := E)
      (E := (TangentSpace I : M → Type _)) (ι := Fin (finrank ℝ E)) (Fintype.card_fin _) x).choose

variable (hdim : finrank ℝ E = finrank ℝ E')

/-- Let `A : T_p M' → T_q N'` be a linear map between tangent spaces of the orientation covers `M'`
and `N'` which lies over `L : T_x M → T_y N`. Its sign for the canonical orientations at
`p = (x, o)` and `q = (y, o')` is the sign of `L` for `o` and `o'`. -/
private theorem linearMapSign_orientationAt_canonicalOrientation (x : M) {y : N}
    (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) (q : OrientationCover J N)
    (hq : q.proj = y) (L : TangentSpace I x →L[ℝ] TangentSpace J y)
    (A : TangentSpace I (⟨x, o⟩ : OrientationCover I M) →L[ℝ] TangentSpace J q)
    (hA : ∀ v, (mfderiv J J (proj : OrientationCover J N → N) q (A v) : E') =
      L (mfderiv I I (proj : OrientationCover I M → M) ⟨x, o⟩ v)) :
    _root_.Orientation.linearMapSign
        ((OrientationCover.canonicalOrientation.reindex (finCongr hdim)).orientationAt
          (⟨x, o⟩ : OrientationCover I M))
        (OrientationCover.canonicalOrientation.orientationAt q) A.toLinearMap =
      _root_.Orientation.linearMapSign (o.reindex ℝ _ (finCongr hdim))
        (VectorBundleOrientationCover.fiberEquiv E' (TangentSpace J : N → Type _) _ y ⟨q, hq⟩)
        L.toLinearMap := by
  subst hq
  obtain ⟨y, o'⟩ := q
  obtain ⟨D, hD⟩ := OrientationCover.isLocalDiffeomorph_proj (I := I) (M := M) (n := 1)
    |>.isInvertible_mfderiv one_ne_zero ⟨x, o⟩
  obtain ⟨D', hD'⟩ := OrientationCover.isLocalDiffeomorph_proj (I := J) (M := N) (n := 1)
    |>.isInvertible_mfderiv one_ne_zero ⟨y, o'⟩
  rw [← _root_.Orientation.linearMapSign_map_map (L' := L.toLinearMap) D.toLinearEquiv
    D'.toLinearEquiv fun v ↦ ?_, OrientationCover.map_orientationAt_canonicalOrientation _ D' hD',
    orientationAt_reindex, _root_.Orientation.map_reindex,
    OrientationCover.map_orientationAt_canonicalOrientation _ D hD,
    VectorBundleOrientationCover.fiberEquiv_mk]
  have h := hA v
  rw [← hD, ← hD'] at h
  exact h.symm

/-- The orientation sign of a lift at the point `(x, o)` of the cover is the sign of the derivative
of `φ` at `x` for the orientations `o` and `Φ o`. -/
private theorem orientationSign_mk (x : M)
    (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) :
    orientationSign (OrientationCover.canonicalOrientation.reindex (finCongr hdim))
      OrientationCover.canonicalOrientation Φ (⟨x, o⟩ : OrientationCover I M) =
        _root_.Orientation.linearMapSign (o.reindex ℝ _ (finCongr hdim)) (Φ.mapOrientation x o)
          (mfderiv I J φ x).toLinearMap := by
  rw [orientationSign_eq_linearMapSign]
  exact linearMapSign_orientationAt_canonicalOrientation hdim x o _ (Φ.proj_apply _) _ _
    (Φ.mfderiv_proj_mfderiv_apply ⟨x, o⟩)

/-- **The sign is read at either point of the cover.** The local sign of an orientation-true lift at
the base point of `p` is its orientation sign at `p`, for the canonical orientations of the two
orientation covers. -/
theorem orientationSign_eq_sign (p : OrientationCover I M) :
    orientationSign (OrientationCover.canonicalOrientation.reindex (finCongr hdim))
      OrientationCover.canonicalOrientation Φ p = Φ.sign hdim p.proj := by
  obtain ⟨x, o⟩ := p
  rw [sign]
  rcases VectorBundleOrientationCover.eq_or_eq_deck (p := (⟨x, o⟩ : OrientationCover I M))
    (Fintype.card_fin _) (VectorBundleOrientationCover.surjective_proj (F := E)
      (E := (TangentSpace I : M → Type _)) (Fintype.card_fin _) x).choose_spec with h | h
  · rw [h]
  · -- Reversing the orientation at `x` reverses its image, and the two changes of sign cancel.
    have hcard : Fintype.card (Fin (finrank ℝ E')) = finrank ℝ (TangentSpace J (φ x)) :=
      Fintype.card_fin _
    have hneg : _root_.Orientation.linearMapSign (-(o.reindex ℝ _ (finCongr hdim)))
        (-Φ.mapOrientation x o) (mfderiv I J φ x).toLinearMap = _root_.Orientation.linearMapSign
          (o.reindex ℝ _ (finCongr hdim)) (Φ.mapOrientation x o) (mfderiv I J φ x).toLinearMap := by
      rw [_root_.Orientation.linearMapSign_neg_left hcard,
        _root_.Orientation.linearMapSign_neg_right hcard, neg_neg]
    rw [h, VectorBundleOrientationCover.deck_apply, orientationSign_mk, orientationSign_mk,
      mapOrientation_neg, _root_.Orientation.reindex_neg]
    exact hneg.symm

/-- **The sign compares the lift with the derivative.** The local sign at `x` of an orientation-true
lift `Φ` of `φ` is the sign of the derivative of `φ` at `x` for any orientation `o` of `T_x M` and
its image under `Φ`: it is `1` if the derivative carries `o` to `Φ o`, `-1` if it carries `o` to the
opposite orientation, and `0` if it is singular. -/
theorem sign_eq_linearMapSign {x : M}
    (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) :
    Φ.sign hdim x = _root_.Orientation.linearMapSign (o.reindex ℝ _ (finCongr hdim))
      (Φ.mapOrientation x o) (mfderiv I J φ x).toLinearMap :=
  (Φ.orientationSign_eq_sign hdim ⟨x, o⟩).symm.trans (Φ.orientationSign_mk hdim x o)

/-- **The sign through arbitrary orientations.** For orientations `o` of `T_x M` and `o'` of
`T_{φ x} N`, the local sign of `Φ` at `x` is the sign of the derivative of `φ` at `x` for `o` and
`o'`, times `1` if `Φ` carries `o` to `o'` and `-1` otherwise. -/
theorem sign_eq_ite_mul_linearMapSign {x : M}
    (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)))
    (o' : _root_.Orientation ℝ (TangentSpace J (φ x)) (Fin (finrank ℝ E')))
    [Decidable (Φ.mapOrientation x o = o')] :
    Φ.sign hdim x = (if Φ.mapOrientation x o = o' then 1 else -1) *
      _root_.Orientation.linearMapSign (o.reindex ℝ _ (finCongr hdim)) o'
        (mfderiv I J φ x).toLinearMap := by
  have hcard : Fintype.card (Fin (finrank ℝ E')) = finrank ℝ (TangentSpace J (φ x)) :=
    Fintype.card_fin _
  rw [Φ.sign_eq_linearMapSign hdim o]
  split_ifs with h
  · rw [h, one_mul]
  · rw [(_root_.Orientation.eq_or_eq_neg_of_card_eq_finrank _ o' hcard).resolve_left h,
      _root_.Orientation.linearMapSign_neg_right hcard, neg_one_mul]

/-- Reversing an orientation-true lift negates its local signs. -/
@[simp]
theorem sign_neg (x : M) : (-Φ).sign hdim x = -Φ.sign hdim x := by
  let o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)) :=
    (finBasis ℝ E).orientation
  rw [Φ.sign_eq_linearMapSign hdim o, (-Φ).sign_eq_linearMapSign hdim o, neg_mapOrientation]
  exact _root_.Orientation.linearMapSign_neg_right (W := TangentSpace J (φ x)) (Fintype.card_fin _)

/-- The local signs of the identity lift are all `1`. -/
@[simp]
theorem sign_id (x : M) :
    (OrientationTrueLift.id : OrientationTrueLift I I (.id M)).sign rfl x = 1 := by
  let o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)) :=
    (finBasis ℝ E).orientation
  rw [sign_eq_linearMapSign _ _ o, id_mapOrientation, ContinuousMap.coe_id, mfderiv_id,
    finCongr_refl, _root_.Orientation.reindex_refl]
  exact _root_.Orientation.linearMapSign_id

/-- **The sign in the oriented case.** If an orientation-true lift of `φ : M → N` carries the
orientation `o` of `M` to the orientation `o'` of `N` at the point `x`, its local sign at `x` is the
orientation sign of `φ`. -/
theorem sign_eq_orientationSign_of_mapOrientation_eq (o : Orientation I M (Fin (finrank ℝ E)))
    (o' : Orientation J N (Fin (finrank ℝ E'))) {x : M}
    (h : Φ.mapOrientation x (o.orientationAt x) = o'.orientationAt (φ x)) :
    Φ.sign hdim x = orientationSign (o.reindex (finCongr hdim)) o' φ x := by
  rw [Φ.sign_eq_linearMapSign hdim (o.orientationAt x), h, orientationSign_eq_linearMapSign,
    orientationAt_reindex]

/-- The local sign of the lift matching orientations `o` of `M` and `o'` of `N` is the orientation
sign of `φ`. -/
theorem sign_ofOrientation (o : Orientation I M (Fin (finrank ℝ E)))
    (o' : Orientation J N (Fin (finrank ℝ E'))) (x : M) :
    (ofOrientation o o' φ).sign hdim x = orientationSign (o.reindex (finCongr hdim)) o' φ x :=
  (ofOrientation o o' φ).sign_eq_orientationSign_of_mapOrientation_eq hdim o o'
    (mapOrientation_ofOrientation o o' φ x)

end Sign

end OrientationTrueLift

end TauCeti.Manifold
