/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import TauCeti.Algebra.Lie.Graded.RestrictScalars
public import TauCeti.Analysis.Convex.Polyhedron.Rational.Map
public import TauCeti.Analysis.Convex.Recession.Basic
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Group
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.RestrictScalars
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import TauCeti.Analysis.Convex.Polyhedron.Rational.Equalizer
import TauCeti.LinearAlgebra.AffineSpace.Span

/-!
# Directed affine walls

A directed wall couples a rational-normal polyhedral support to a supported degree ray
and an integral conormal. Its label lies in the completed BCH wall group of the ray and
normal, formed after restricting scalars from the coefficient ring to the rationals.

The degree and tangent lattices are independent. Incomingness is a recession condition
on the support in the positive projected degree direction. Consequently it is insensitive
to translating the wall, and a wall with zero projected degree is incoming.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedWall/Basic.lean` and
`DirectedWall/Hyperplane.lean` in [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Copyright (c) 2026 Mei contributors. All rights reserved.
Codex authored the original development.
The direction and label conventions follow T. Mandel, *Scattering diagrams, theta functions,
and refined tropical curve counts*, [arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5),
Definition 2.2 and Remark 2.3.
-/

public section

noncomputable section

open Set
open scoped Pointwise

namespace TauCeti

universe u

variable {Γ : Type} {Λ R V : Type*} {L : Type u}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} (h : Toric.IsIntegralLattice i) (H : DirectedWallSpaces ρ ℒ)

/-- A directed affine wall with an integral conormal and a completed BCH label. -/
@[ext]
structure DirectedWall where
  /-- The integral conormal specifying the positive side of crossings. -/
  normal : Λ →+ ℤ
  /-- The conormal is nonzero. -/
  normal_ne_zero : normal ≠ 0
  /-- The supported primitive degree ray. -/
  ray : SupportedRay d
  /-- The integral conormal vanishes on the projected primitive degree. -/
  normal_direction : normal (ρ ray.generator) = 0
  /-- The polyhedral support as a subset of the ambient real vector space. -/
  support : Set V
  /-- The support is nonempty. -/
  support_nonempty : support.Nonempty
  /-- The support admits a presentation with rational normals and real offsets. -/
  rational_support : IsRationalNormalPolyhedron h support
  /-- The support spans a hyperplane with the specified conormal. -/
  direction_affineSpan : (affineSpan ℝ support).direction = (h.realCharacter normal).ker
  /-- The completed wall label. -/
  label : d.completedBCHGroup (fun n => (ℒ n).restrictScalars ℚ)
  /-- The label lies in the completed group of the ray and normal. -/
  label_mem : label ∈ (H.restrictScalars ℚ).wallGroup d ray normal

namespace DirectedWall

variable {h H} (W : DirectedWall (d := d) h H)

/-- The support is a closed convex polyhedron. -/
theorem isConvexPolyhedron : IsConvexPolyhedron W.support :=
  W.rational_support.isConvexPolyhedron

/-- The extension of a wall's integral normal to the ambient vector space is nonzero. -/
theorem realCharacter_normal_ne_zero : h.realCharacter W.normal ≠ 0 :=
  (map_ne_zero_iff (h.realCharacter) h.realCharacter_injective).2 W.normal_ne_zero

/-- The support has codimension one. -/
theorem finrank_direction_affineSpan_add_one :
    Module.finrank ℝ (affineSpan ℝ W.support).direction + 1 = Module.finrank ℝ V := by
  let := h.finiteDimensional
  rw [W.direction_affineSpan]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero W.realCharacter_normal_ne_zero

/-- The velocity of the wall is the negative of the projected primitive degree. -/
def direction : V := -i (ρ W.ray.generator)

/-- The signed velocity in terms of the primitive generator. -/
theorem direction_def : W.direction = -i (ρ W.ray.generator) := (rfl)

/-- A wall is incoming if its positive projected degree lies in the recession cone. -/
def Incoming : Prop := i (ρ W.ray.generator) ∈ recessionCone ℝ W.support

/-- A wall is outgoing if its positive projected degree is outside the recession cone. -/
def Outgoing : Prop := ¬ W.Incoming

/-- A wall is incoming when the negative of its velocity lies in the recession cone. -/
theorem incoming_iff_neg_direction_mem_recessionCone :
    W.Incoming ↔ -W.direction ∈ recessionCone ℝ W.support := by
  simp only [Incoming, direction_def, neg_neg]

/-- Outgoing walls are precisely those that are not incoming. -/
@[simp]
theorem outgoing_iff_not_incoming : W.Outgoing ↔ ¬ W.Incoming := Iff.rfl

/-- An incoming wall contains the positive ray from every point of the support. -/
theorem incoming_iff :
    W.Incoming ↔ ∀ x ∈ W.support, ∀ t : ℝ, 0 ≤ t → x + t • i (ρ W.ray.generator) ∈ W.support :=
  mem_recessionCone

/-- An outgoing wall has a support point that leaves the support along the positive ray. -/
theorem outgoing_iff :
    W.Outgoing ↔ ∃ x ∈ W.support, ∃ t : ℝ, 0 ≤ t ∧ x + t • i (ρ W.ray.generator) ∉ W.support := by
  simp only [Outgoing, incoming_iff, not_forall, exists_prop]

/-- The positive projected degree lies in the direction of the support's affine span. -/
theorem geometricDirection_mem_direction_affineSpan :
    i (ρ W.ray.generator) ∈ (affineSpan ℝ W.support).direction := by
  simp [W.direction_affineSpan, h.realCharacter_apply, W.normal_direction]

/-- The wall velocity lies in the direction of the support's affine span. -/
theorem direction_mem : W.direction ∈ (affineSpan ℝ W.support).direction := by
  rw [W.direction_def]
  exact Submodule.neg_mem _ W.geometricDirection_mem_direction_affineSpan

/-- Incomingness can be tested using any positive integral multiple of the primitive degree. -/
theorem incoming_iff_of_pos_zsmul {n : Γ} (hn : ∃ a : ℤ, 0 < a ∧ n = a • W.ray.generator) :
    W.Incoming ↔ i (ρ n) ∈ recessionCone ℝ W.support := by
  obtain ⟨a, ha, rfl⟩ := hn
  rw [map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ,
    (recessionCone ℝ W.support).smul_mem_iff (by exact_mod_cast ha)]
  rfl

/-- Incomingness can be tested using any allowed degree on the supported ray. -/
theorem incoming_iff_of_mem_rayDegrees {n : Γ} (hn : n ∈ W.ray.rayDegrees) :
    W.Incoming ↔ i (ρ n) ∈ recessionCone ℝ W.support :=
  W.incoming_iff_of_pos_zsmul (SupportedRay.mem_rayDegrees.mp hn).2

/-- A zero projected degree gives an incoming wall. -/
theorem incoming_of_geometricDirection_eq_zero (hz : i (ρ W.ray.generator) = 0) :
    W.Incoming := by
  rw [Incoming, hz]
  exact (recessionCone ℝ W.support).zero_mem

/-- A wall whose support fills its affine span is incoming. -/
theorem incoming_of_support_eq_affineSpan
    (hs : W.support = (affineSpan ℝ W.support : Set V)) : W.Incoming := by
  rw [incoming_iff]
  intro x hx t _
  apply hs.symm.subset
  change x + t • i (ρ W.ray.generator) ∈ affineSpan ℝ W.support
  simpa only [vadd_eq_add, add_comm x] using AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem _ t W.geometricDirection_mem_direction_affineSpan)
    (subset_affineSpan ℝ W.support hx)

/-- The extended normal takes a constant value along the support. -/
theorem realCharacter_normal_apply_eq {x y : V} (hx : x ∈ W.support) (hy : y ∈ W.support) :
    h.realCharacter W.normal x = h.realCharacter W.normal y :=
  (h.realCharacter W.normal).apply_eq_of_direction_le_ker W.direction_affineSpan.le hx hy

/-- Walls whose affine spans have the same direction have commuting labels. -/
theorem commute_label_of_direction_affineSpan_eq (W' : DirectedWall (d := d) h H)
    (he : (affineSpan ℝ W.support).direction = (affineSpan ℝ W'.support).direction) :
    Commute W.label W'.label := by
  have hn := W'.geometricDirection_mem_direction_affineSpan
  have hn' := W.geometricDirection_mem_direction_affineSpan
  rw [← he, W.direction_affineSpan] at hn
  rw [he, W'.direction_affineSpan] at hn'
  refine DirectedWallSpaces.commute_of_mem_wallGroup_of_apply_eq_zero ?_ ?_ W.label_mem W'.label_mem
  · simpa only [LinearMap.mem_ker, h.realCharacter_apply, Int.cast_eq_zero] using hn
  · simpa only [LinearMap.mem_ker, h.realCharacter_apply, Int.cast_eq_zero] using hn'

/-- Translate a wall in the ambient space, carrying its coorientation and label along. -/
def translate (a : V) : DirectedWall (d := d) h H where
  normal := W.normal
  normal_ne_zero := W.normal_ne_zero
  ray := W.ray
  normal_direction := W.normal_direction
  support := a +ᵥ W.support
  support_nonempty := W.support_nonempty.image (a +ᵥ ·)
  rational_support := by
    rw [← Set.image_vadd]
    simpa only [Toric.IntegralAffineEquiv.constVAdd_apply, vadd_eq_add] using
      W.rational_support.image (Toric.IntegralAffineEquiv.constVAdd h a)
  direction_affineSpan := by
    rw [← AffineSubspace.pointwise_vadd_span, AffineSubspace.pointwise_vadd_direction]
    exact W.direction_affineSpan
  label := W.label
  label_mem := W.label_mem

/-- Translation moves the support by the given vector. -/
@[simp]
theorem translate_support (a : V) : (W.translate a).support = a +ᵥ W.support := (rfl)

/-- Translation preserves the integral conormal. -/
@[simp]
theorem translate_normal (a : V) : (W.translate a).normal = W.normal := (rfl)

/-- Translation preserves the degree ray. -/
@[simp]
theorem translate_ray (a : V) : (W.translate a).ray = W.ray := (rfl)

/-- Translation preserves the completed label. -/
@[simp]
theorem translate_label (a : V) : (W.translate a).label = W.label := (rfl)

/-- Translating by zero leaves a wall unchanged. -/
@[simp]
theorem translate_zero : W.translate 0 = W := by
  apply DirectedWall.ext <;> simp

/-- Successive translations add their translation vectors. -/
theorem translate_translate (a b : V) : (W.translate a).translate b = W.translate (b + a) := by
  apply DirectedWall.ext <;> simp [add_vadd]

/-- Incomingness is invariant under translation. -/
@[simp]
theorem incoming_translate_iff (a : V) : (W.translate a).Incoming ↔ W.Incoming := by
  simp [Incoming]

/-- Outgoingness is invariant under translation. -/
theorem outgoing_translate_iff (a : V) : (W.translate a).Outgoing ↔ W.Outgoing := by
  simp [Outgoing]

variable (h H) in
/-- The full hyperplane at the specified real offset, with a tangent degree and wall-group label. -/
def ofAffineHyperplane (m : Λ →+ ℤ) (hm : m ≠ 0) (c : ℝ) (w : SupportedRay d)
    (hw : m (ρ w.generator) = 0) (g : (H.restrictScalars ℚ).wallGroup d w m) :
    DirectedWall (d := d) h H := by
  have hsurj : Function.Surjective (h.realCharacter m) :=
    LinearMap.surjective_iff_ne_zero.mpr
      ((map_ne_zero_iff (h.realCharacter) h.realCharacter_injective).2 hm)
  refine {
    normal := m
    normal_ne_zero := hm
    ray := w
    normal_direction := hw
    support := {x | h.realCharacter m x = c}
    support_nonempty := hsurj c
    rational_support := ?_
    direction_affineSpan := ?_
    label := g
    label_mem := g.property }
  · let hℝ := Toric.isIntegralLattice_castAddHom
    exact AffineMap.isRationalNormalPolyhedron_setOf_eq
      (h.realCharacter m).toAffineMap (AffineMap.const ℝ V c)
      (Toric.IsRationalLinearMap.of_integral_compatible h hℝ m _ (h.realCharacter_apply m))
      (Toric.IsRationalLinearMap.zero h hℝ)
  · rw [← Set.preimage_singleton, LinearMap.direction_affineSpan_preimage _ hsurj
      (singleton_nonempty c), ← AffineSubspace.coe_singleton (k := ℝ) c,
      AffineSubspace.affineSpan_coe, AffineSubspace.direction_singleton, Submodule.comap_bot]

variable {m : Λ →+ ℤ} {c : ℝ} {w : SupportedRay d}

/-- A full affine hyperplane wall has the specified real level set as support. -/
@[simp]
theorem ofAffineHyperplane_support (hm : m ≠ 0) (hw : m (ρ w.generator) = 0)
    (g : (H.restrictScalars ℚ).wallGroup d w m) :
    (ofAffineHyperplane h H m hm c w hw g).support = {x | h.realCharacter m x = c} := (rfl)

/-- A full affine hyperplane wall has the specified integral conormal. -/
@[simp]
theorem ofAffineHyperplane_normal (hm : m ≠ 0) (hw : m (ρ w.generator) = 0)
    (g : (H.restrictScalars ℚ).wallGroup d w m) :
    (ofAffineHyperplane h H m hm c w hw g).normal = m := (rfl)

/-- A full affine hyperplane wall has the specified supported ray. -/
@[simp]
theorem ofAffineHyperplane_ray (hm : m ≠ 0) (hw : m (ρ w.generator) = 0)
    (g : (H.restrictScalars ℚ).wallGroup d w m) :
    (ofAffineHyperplane h H m hm c w hw g).ray = w := (rfl)

/-- A full affine hyperplane wall carries the specified completed label. -/
@[simp]
theorem ofAffineHyperplane_label (hm : m ≠ 0) (hw : m (ρ w.generator) = 0)
    (g : (H.restrictScalars ℚ).wallGroup d w m) :
    (ofAffineHyperplane h H m hm c w hw g).label = g := (rfl)

/-- Translating a full hyperplane shifts its offset by the conormal of the translation. -/
@[simp]
theorem translate_ofAffineHyperplane (hm : m ≠ 0) (hw : m (ρ w.generator) = 0)
    (g : (H.restrictScalars ℚ).wallGroup d w m) (a : V) :
    (ofAffineHyperplane h H m hm c w hw g).translate a =
      ofAffineHyperplane h H m hm (c + h.realCharacter m a) w hw g := by
  apply DirectedWall.ext
  · rfl
  · rfl
  · rw [translate_support, ofAffineHyperplane_support, ofAffineHyperplane_support]
    ext x
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    simp only [vadd_eq_add, Set.mem_ofPred_eq, map_add, map_neg, neg_add_eq_iff_eq_add,
      add_comm (h.realCharacter m a)]
  · rfl

/-- A full affine hyperplane with a tangent degree is incoming. -/
@[simp]
theorem incoming_ofAffineHyperplane (m : Λ →+ ℤ) (hm : m ≠ 0) (c : ℝ) (w : SupportedRay d)
    (hw : m (ρ w.generator) = 0) (g : (H.restrictScalars ℚ).wallGroup d w m) :
    (ofAffineHyperplane h H m hm c w hw g).Incoming := by
  apply incoming_of_support_eq_affineSpan
  rw [ofAffineHyperplane_support]
  let P := ({c} : AffineSubspace ℝ ℝ).comap (h.realCharacter m).toAffineMap
  change (P : Set V) = (affineSpan ℝ (P : Set V) : Set V)
  rw [AffineSubspace.affineSpan_coe]

end DirectedWall

end TauCeti
