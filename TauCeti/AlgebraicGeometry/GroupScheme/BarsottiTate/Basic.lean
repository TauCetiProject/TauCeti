/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Tower
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Iterated
import TauCeti.CategoryTheory.Functor.InverseSystem
import TauCeti.CategoryTheory.Functor.OfSequence
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.Zpow

/-!
# Barsotti–Tate groups

A *Barsotti–Tate group* (or `p`-divisible group) of height `h` over a scheme `S` is a sequence
`G₀ ⟶ G₁ ⟶ G₂ ⟶ ⋯` of finite locally free commutative group schemes over `S` such that `Gᵥ` has
constant rank `p ^ (h * v)` and each transition `Gᵥ ⟶ Gᵥ₊₁` identifies `Gᵥ` with the
scheme-theoretic kernel of multiplication by `p ^ v` on `Gᵥ₊₁`, i.e. the sequence
`0 ⟶ Gᵥ ⟶ Gᵥ₊₁ ⟶ Gᵥ₊₁` (the last map multiplication by `p ^ v`) is exact. This is Tate's
definition.

## Main definitions

* `TauCeti.AlgebraicGeometry.BarsottiTate S p h`: Barsotti–Tate groups of height `h` over `S`.
* `TauCeti.AlgebraicGeometry.BarsottiTate.diagram`: the inductive system `ℕ ⥤ _` of levels.
* `TauCeti.AlgebraicGeometry.BarsottiTate.mulP`: multiplication by `p` from `Gᵥ₊₁` to `Gᵥ`.
* `TauCeti.AlgebraicGeometry.BarsottiTate.mulPDiagram`: the projective system `ℕᵒᵖ ⥤ _` of levels,
  with these multiplications by `p` as transitions.
* `TauCeti.AlgebraicGeometry.BarsottiTate.baseChange`: base change along a morphism of schemes.
* `TauCeti.AlgebraicGeometry.BarsottiTate.ofTorsion`: the Barsotti–Tate group `G[p^∞]` of a
  commutative group scheme `G` whose `p ^ v`-torsion is finite locally free of rank `p ^ (h * v)`
  for every `v`.

## Main statements

* `TauCeti.AlgebraicGeometry.BarsottiTate.exists_comp_transition_iff`: a point of `Gᵥ₊₁` comes
  from `Gᵥ` exactly when it is killed by `p ^ v`.
* `TauCeti.AlgebraicGeometry.BarsottiTate.exists_comp_diagram_map_iff`,
  `TauCeti.AlgebraicGeometry.BarsottiTate.isPullback_diagram_map`: more generally, for `v ≤ w`, a
  point of `G_w` comes from `Gᵥ` exactly when it is killed by `p ^ v`, that is, `Gᵥ` is the
  scheme-theoretic kernel of multiplication by `p ^ v` on `G_w`.
* `TauCeti.AlgebraicGeometry.BarsottiTate.isPullback_mulP`: the multiplications by `p` from `Gᵥ₊₁`
  to `Gᵥ` are base changes of one another along the inclusions of the levels.
* `TauCeti.AlgebraicGeometry.BarsottiTate.isClosedImmersion_transition_hom_hom_hom_left`: the
  transitions are closed immersions.
* `TauCeti.AlgebraicGeometry.BarsottiTate.zpow_eq_one`: the level `Gᵥ` is killed by `p ^ v`.
* `TauCeti.AlgebraicGeometry.BarsottiTate.isIso_level_zero_structureMap`: the level `G₀` is the
  trivial group scheme.
* `TauCeti.AlgebraicGeometry.BarsottiTate.baseChange_diagram_map`,
  `TauCeti.AlgebraicGeometry.BarsottiTate.baseChange_mulPDiagram_map`: formation of the inductive
  and of the projective system of levels commutes with base change.

## Implementation notes

Nothing is assumed about `p`: the definition makes sense for every natural number, and the
primality of `p` only enters the theory of Barsotti–Tate groups through its applications.

## References

* J. Tate, *`p`-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen,
  1966), Springer, 1967, §2.1.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, Lecture Notes in Mathematics
  264, Springer, 1972, Chapter I, Definition 2.1.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj CartesianMonoidalCategory
open TauCeti.GroupScheme
open scoped Obj

universe u

namespace TauCeti.AlgebraicGeometry

/-- **A Barsotti–Tate group of height `h`** over `S`, also called a `p`-divisible group: a
sequence of finite locally free commutative group schemes `Gᵥ` over `S` of constant rank
`p ^ (h * v)`, with homomorphisms `Gᵥ ⟶ Gᵥ₊₁` identifying `Gᵥ` with the scheme-theoretic kernel
of multiplication by `p ^ v` on `Gᵥ₊₁`. -/
structure BarsottiTate (S : Scheme.{u}) (p h : ℕ) where
  /-- The level `Gᵥ`. -/
  level : ℕ → FiniteFlatCommGroupScheme S
  /-- The transition homomorphism `Gᵥ ⟶ Gᵥ₊₁`. -/
  transition (v : ℕ) : level v ⟶ level (v + 1)
  /-- The level `Gᵥ` has constant rank `p ^ (h * v)` over `S`. -/
  finrank_level (v : ℕ) (s : S) : (level v).structureMap.finrank s = p ^ (h * v)
  /-- The transition `Gᵥ ⟶ Gᵥ₊₁` is the fibre of multiplication by `p ^ v` on `Gᵥ₊₁` over the
  unit section. -/
  isPullback_transition (v : ℕ) : IsPullback (transition v).hom.hom.hom
    (toUnit (level v).toOver) (𝟙 (level (v + 1)).toOver ^ ((p : ℤ) ^ v)) η[(level (v + 1)).toOver]

namespace BarsottiTate

variable {S : Scheme.{u}} {p h : ℕ} (G : BarsottiTate S p h)

/-! ### The levels and their transitions -/

/-- The underlying morphism of schemes over `S` of a transition is a monomorphism. -/
instance mono_transition_hom_hom_hom (v : ℕ) : Mono (G.transition v).hom.hom.hom :=
  (G.isPullback_transition v).mono_fst_of_mono

/-- The transitions of a Barsotti–Tate group are monomorphisms. -/
instance mono_transition (v : ℕ) : Mono (G.transition v) :=
  (FiniteFlatCommGroupScheme.toGrp S ⋙ Grp.forget (Over S)).mono_of_mono_map
    (G.mono_transition_hom_hom_hom v)

/-- **The points of a level of a Barsotti–Tate group.** A point of `Gᵥ₊₁` factors through the
transition `Gᵥ ⟶ Gᵥ₊₁` if and only if it is killed by `p ^ v`. -/
theorem exists_comp_transition_iff {v : ℕ} {Z : Over S} (x : Z ⟶ (G.level (v + 1)).toOver) :
    (∃ y, y ≫ (G.transition v).hom.hom.hom = x) ↔ x ^ ((p : ℤ) ^ v) = 1 := by
  have hx : x ^ ((p : ℤ) ^ v) = x ≫ 𝟙 _ ^ ((p : ℤ) ^ v) := by
    rw [GrpObj.comp_zpow, Category.comp_id]
  rw [hx, Hom.one_def]
  refine ⟨?_, fun h ↦ ⟨(G.isPullback_transition v).lift x (toUnit Z) h,
    (G.isPullback_transition v).lift_fst _ _ _⟩⟩
  rintro ⟨y, rfl⟩
  rw [Category.assoc, (G.isPullback_transition v).w, ← Category.assoc, comp_toUnit]

/-- **The level `Gᵥ` of a Barsotti–Tate group is killed by `p ^ v`.** -/
@[simp]
theorem zpow_eq_one {v : ℕ} {Z : Over S} (y : Z ⟶ (G.level v).toOver) :
    y ^ ((p : ℤ) ^ v) = 1 := by
  rw [← cancel_mono (G.transition v).hom.hom.hom, GrpObj.zpow_comp, MonObj.one_comp]
  exact (G.exists_comp_transition_iff _).1 ⟨y, rfl⟩

/-- Multiplication by `p ^ v` on the level `Gᵥ` of a Barsotti–Tate group is trivial. -/
theorem id_zpow_eq_one (v : ℕ) : 𝟙 (G.level v).toOver ^ ((p : ℤ) ^ v) = 1 :=
  G.zpow_eq_one _

/-- **The level `G₀` of a Barsotti–Tate group is trivial**: its structure morphism is an
isomorphism. -/
instance isIso_level_zero_structureMap : IsIso (G.level 0).structureMap := by
  rw [Scheme.Hom.isIso_iff_finrank_eq]
  funext s
  rw [G.finrank_level, Nat.mul_zero, pow_zero, Pi.one_apply]

/-- **The inductive system of levels** `G₀ ⟶ G₁ ⟶ G₂ ⟶ ⋯` of a Barsotti–Tate group. -/
@[expose, implicit_reducible]
noncomputable def diagram : ℕ ⥤ FiniteFlatCommGroupScheme S :=
  Functor.ofSequence G.transition

/-- The inductive system of levels has the levels as its values. -/
@[simp]
theorem diagram_obj (v : ℕ) : G.diagram.obj v = G.level v :=
  (rfl)

/-- The arrow `v ⟶ v + 1` of the inductive system of levels is the transition. -/
@[simp]
theorem diagram_map_homOfLE_succ (v : ℕ) :
    G.diagram.map (homOfLE (Nat.le_succ v)) = G.transition v :=
  Functor.ofSequence_map_homOfLE_succ _ v

/-- For `v ≤ w`, the arrow `v ⟶ w + 1` of the inductive system of levels is the arrow `v ⟶ w`
followed by the transition from `G_w` to `G_{w+1}`. -/
theorem diagram_map_homOfLE_le_succ {v w : ℕ} (hvw : v ≤ w) :
    G.diagram.map (homOfLE (hvw.trans w.le_succ)) = G.diagram.map (homOfLE hvw) ≫ G.transition w :=
  Functor.ofSequence_map_homOfLE_le_succ G.transition hvw

/-- The underlying morphism of schemes over `S` of every arrow of the inductive system of levels is
a monomorphism. -/
instance mono_diagram_map_hom_hom_hom {v w : ℕ} (f : v ⟶ w) :
    Mono (G.diagram.map f).hom.hom.hom :=
  MorphismProperty.ofSequence_map_mem ((MorphismProperty.monomorphisms (Over S)).inverseImage
    (FiniteFlatCommGroupScheme.toGrp S ⋙ Grp.forget (Over S))) G.mono_transition_hom_hom_hom f

/-- Every arrow of the inductive system of levels is a monomorphism. -/
instance mono_diagram_map {v w : ℕ} (f : v ⟶ w) : Mono (G.diagram.map f) :=
  (FiniteFlatCommGroupScheme.toGrp S ⋙ Grp.forget (Over S)).mono_of_mono_map
    (G.mono_diagram_map_hom_hom_hom f)

/-- **The points of a level of a Barsotti–Tate group, in every later level.** For `v ≤ w`, a point
of `G_w` factors through the arrow `Gᵥ ⟶ G_w` of the inductive system if and only if it is killed by
`p ^ v`. -/
theorem exists_comp_diagram_map_iff {v w : ℕ} (f : v ⟶ w) {Z : Over S}
    (x : Z ⟶ (G.level w).toOver) :
    (∃ y : Z ⟶ (G.level v).toOver, y ≫ (G.diagram.map f).hom.hom.hom = x) ↔
      x ^ ((p : ℤ) ^ v) = 1 := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    have hy : y ^ ((p : ℤ) ^ v) = 1 := G.zpow_eq_one (v := v) y
    rw [← GrpObj.zpow_comp, hy, MonObj.one_comp]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
  obtain rfl := Subsingleton.elim f (homOfLE (Nat.le_add_right v k))
  induction k with
  | zero =>
    refine ⟨x, ?_⟩
    rw [Subsingleton.elim (homOfLE (Nat.le_add_right v 0)) (𝟙 v),
      CategoryTheory.Functor.map_id]
    -- the identity of a level is the identity of its underlying scheme by definition
    exact Category.comp_id x
  | succ k ih =>
    have hx' : x ^ ((p : ℤ) ^ (v + k)) = 1 := by
      obtain ⟨c, hc⟩ := pow_dvd_pow (p : ℤ) (Nat.le_add_right v k)
      rw [hc, zpow_mul, hx, one_zpow]
    obtain ⟨y, rfl⟩ := (G.exists_comp_transition_iff (v := v + k) x).2 hx'
    have hy : y ^ ((p : ℤ) ^ v) = 1 := by
      rw [← cancel_mono (G.transition (v + k)).hom.hom.hom, GrpObj.zpow_comp, MonObj.one_comp]
      exact hx
    obtain ⟨z, rfl⟩ := ih y hy
    refine ⟨z, ?_⟩
    rw [G.diagram_map_homOfLE_le_succ (Nat.le_add_right v k)]
    -- the forgetful functor to `Over S` sends a homomorphism `φ` to `φ.hom.hom.hom`, and the
    -- objects `G.diagram.obj w` and `G.level w` agree (`diagram_obj`)
    exact (congrArg (z ≫ ·) ((FiniteFlatCommGroupScheme.toGrp S ⋙ Grp.forget (Over S)).map_comp
      (G.diagram.map (homOfLE (Nat.le_add_right v k))) (G.transition (v + k)))).trans
        (Category.assoc _ _ _).symm

/-- **The level `Gᵥ` is the `p ^ v`-torsion of every later level**: for `v ≤ w`, the arrow
`Gᵥ ⟶ G_w` of the inductive system is the fibre of multiplication by `p ^ v` on `G_w` over the unit
section. -/
theorem isPullback_diagram_map {v w : ℕ} (f : v ⟶ w) :
    IsPullback (G.diagram.map f).hom.hom.hom (toUnit (G.level v).toOver)
      (𝟙 (G.level w).toOver ^ ((p : ℤ) ^ v)) η[(G.level w).toOver] := by
  have key {Z : Over S} (x : Z ⟶ (G.level w).toOver) :
      x ≫ 𝟙 _ ^ ((p : ℤ) ^ v) = toUnit Z ≫ η ↔
        ∃ y : Z ⟶ (G.level v).toOver, y ≫ (G.diagram.map f).hom.hom.hom = x := by
    rw [GrpObj.comp_zpow, Category.comp_id, ← Hom.one_def, exists_comp_diagram_map_iff]
  refine .mk' (((key _).2 ⟨𝟙 _, Category.id_comp _⟩).trans (toUnit_unique _ _ =≫ _))
    (fun _ _ _ h _ ↦ (cancel_mono _).1 h) fun Z x u hx ↦ ?_
  obtain ⟨y, hy⟩ := (key x).1 (hx.trans (toUnit_unique _ _ =≫ _))
  exact ⟨y, hy, toUnit_unique _ _⟩

/-- **The arrows of the inductive system of levels are closed immersions** on underlying schemes,
being finite monomorphisms. -/
instance isClosedImmersion_diagram_map_hom_hom_hom_left {v w : ℕ} (f : v ⟶ w) :
    IsClosedImmersion (G.diagram.map f).hom.hom.hom.left :=
  (IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨inferInstance, inferInstance⟩

/-- **The transitions of a Barsotti–Tate group are closed immersions** on underlying schemes. -/
instance isClosedImmersion_transition_hom_hom_hom_left (v : ℕ) :
    IsClosedImmersion (G.transition v).hom.hom.hom.left := by
  rw [← diagram_map_homOfLE_succ]
  infer_instance

/-! ### Multiplication by `p` -/

/-- **Multiplication by `p` from `Gᵥ₊₁` to `Gᵥ`**: the factorization of multiplication by `p` on
`Gᵥ₊₁` through the transition `Gᵥ ⟶ Gᵥ₊₁` (`mulP_hom_hom_hom_transition`). -/
noncomputable def mulP (v : ℕ) : G.level (v + 1) ⟶ G.level v :=
  let m := (G.isPullback_transition v).lift (𝟙 (G.level (v + 1)).toOver ^ (p : ℤ)) (toUnit _)
    (by rw [GrpObj.comp_zpow, Category.comp_id, ← zpow_mul, ← pow_succ', G.id_zpow_eq_one,
      Hom.one_def])
  have hm : m ≫ (G.transition v).hom.hom.hom = 𝟙 _ ^ (p : ℤ) :=
    (G.isPullback_transition v).lift_fst _ _ _
  have : IsMonHom m :=
    { one_hom := by
        rw [← cancel_mono (G.transition v).hom.hom.hom, Category.assoc, hm, IsMonHom.one_hom,
          IsMonHom.one_hom]
      mul_hom := by
        rw [← cancel_mono (G.transition v).hom.hom.hom, Category.assoc, hm, IsMonHom.mul_hom,
          Category.assoc, IsMonHom.mul_hom, MonoidalCategory.tensorHom_comp_tensorHom_assoc, hm] }
  FiniteFlatCommGroupScheme.homMk (Grp.homMk m)

/-- Multiplication by `p` from `Gᵥ₊₁` to `Gᵥ`, followed by the transition, is multiplication by
`p` on `Gᵥ₊₁`. -/
@[reassoc (attr := simp)]
theorem mulP_hom_hom_hom_transition (v : ℕ) :
    (G.mulP v).hom.hom.hom ≫ (G.transition v).hom.hom.hom =
      𝟙 (G.level (v + 1)).toOver ^ (p : ℤ) :=
  (G.isPullback_transition v).lift_fst _ _ _

/-- The transition from `Gᵥ` to `Gᵥ₊₁`, followed by multiplication by `p` from `Gᵥ₊₁` to `Gᵥ`, is
multiplication by `p` on `Gᵥ`. -/
@[reassoc (attr := simp)]
theorem transition_hom_hom_hom_mulP (v : ℕ) :
    (G.transition v).hom.hom.hom ≫ (G.mulP v).hom.hom.hom = 𝟙 (G.level v).toOver ^ (p : ℤ) :=
  GrpObj.comp_eq_id_zpow_of_comp_eq_id_zpow (G.mulP_hom_hom_hom_transition v)

/-- **The projective system of levels** `⋯ ⟶ G₂ ⟶ G₁ ⟶ G₀` of a Barsotti–Tate group, with
transitions the multiplications by `p` from `Gᵥ₊₁` to `Gᵥ`. The arrow `G_w ⟶ G_t`, for `t ≤ w`, is
induced by multiplication by `p ^ (w - t)` on `G_w`. -/
@[expose, implicit_reducible]
noncomputable def mulPDiagram : ℕᵒᵖ ⥤ FiniteFlatCommGroupScheme S :=
  -- `Functor.ofOpSequence` is not reducible: `delta%` unfolds it, so that the values of the functor
  -- are recognized as the levels.
  delta% Functor.ofOpSequence G.mulP

/-- The projective system of levels has the levels as its values. -/
@[simp]
theorem mulPDiagram_obj (v : ℕᵒᵖ) : G.mulPDiagram.obj v = G.level v.unop :=
  (rfl)

/-- The arrow `v + 1 ⟶ v` of the projective system of levels is multiplication by `p` from `Gᵥ₊₁`
to `Gᵥ`. -/
@[simp]
theorem mulPDiagram_map_homOfLE_succ (v : ℕ) :
    G.mulPDiagram.map (homOfLE (Nat.le_succ v)).op = G.mulP v :=
  Functor.ofOpSequence_map_homOfLE_succ _ v

/-- For `t ≤ w`, the arrow `w + 1 ⟶ t` of the projective system of levels is multiplication by `p`
from `G_{w+1}` to `G_w` followed by the arrow `w ⟶ t`. -/
theorem mulPDiagram_map_homOfLE_le_succ {t w : ℕ} (htw : t ≤ w) :
    G.mulPDiagram.map (homOfLE (htw.trans w.le_succ)).op =
      G.mulP w ≫ G.mulPDiagram.map (homOfLE htw).op := by
  rw [← mulPDiagram_map_homOfLE_succ, G.mulPDiagram.map_homOfLE_op_comp_map_homOfLE_op]

/-- For `t ≤ w`, the arrow `G_w ⟶ G_t` of the projective system of levels, followed by the arrow
`G_t ⟶ G_w` of the inductive system, is multiplication by `p ^ (w - t)` on `G_w`. -/
@[reassoc (attr := simp)]
theorem mulPDiagram_map_hom_hom_hom_diagram_map {t w : ℕ} (f : t ⟶ w) :
    (G.mulPDiagram.map f.op).hom.hom.hom ≫ (G.diagram.map f).hom.hom.hom =
      𝟙 (G.level w).toOver ^ ((p : ℤ) ^ (w - t)) := by
  suffices H : ∀ (w : ℕ) (hw : t ≤ w), (G.mulPDiagram.map (homOfLE hw).op).hom.hom.hom ≫
      (G.diagram.map (homOfLE hw)).hom.hom.hom = 𝟙 (G.level w).toOver ^ ((p : ℤ) ^ (w - t)) from
    H w (leOfHom f)
  intro w hw
  induction w, hw using Nat.le_induction with
  | base =>
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, Nat.sub_self, pow_zero, zpow_one]
    -- the identity of a level is the identity of its underlying scheme by definition
    exact Category.id_comp _
  | succ n hn ih =>
    rw [G.mulPDiagram_map_homOfLE_le_succ hn, G.diagram_map_homOfLE_le_succ hn]
    simp only [FiniteFlatCommGroupScheme.comp_hom, Grp.comp_hom_hom, Category.assoc]
    rw [reassoc_of% ih, GrpObj.zpow_comp, Category.id_comp (G.transition n).hom.hom.hom,
      GrpObj.comp_zpow, mulP_hom_hom_hom_transition, ← zpow_mul, Nat.succ_sub hn, pow_succ']

/-- For `t ≤ w`, the arrow `G_t ⟶ G_w` of the inductive system of levels, followed by the arrow
`G_w ⟶ G_t` of the projective system, is multiplication by `p ^ (w - t)` on `G_t`. -/
@[reassoc (attr := simp)]
theorem diagram_map_hom_hom_hom_mulPDiagram_map {t w : ℕ} (f : t ⟶ w) :
    (G.diagram.map f).hom.hom.hom ≫ (G.mulPDiagram.map f.op).hom.hom.hom =
      𝟙 (G.level t).toOver ^ ((p : ℤ) ^ (w - t)) :=
  GrpObj.comp_eq_id_zpow_of_comp_eq_id_zpow (G.mulPDiagram_map_hom_hom_hom_diagram_map f)

/-- For `v ≤ w`, the arrow `Gᵥ₊ₖ ⟶ Gᵥ` induced by multiplication by `p ^ k` is the base change of
the arrow `G_{w+k} ⟶ G_w` along the inclusion `Gᵥ ⟶ G_w`. Thus multiplication by `p ^ k` on the
union of the levels restricts to the arrow `Gᵥ₊ₖ ⟶ Gᵥ` over the level `Gᵥ`. -/
theorem isPullback_mulPDiagram_map {v w v' w' k : ℕ} (hv : v + k = v') (hw : w + k = w')
    (f : v ⟶ w) (f' : v' ⟶ w') (a : v ⟶ v') (b : w ⟶ w') :
    IsPullback (G.diagram.map f').hom.hom.hom (G.mulPDiagram.map a.op).hom.hom.hom
      (G.mulPDiagram.map b.op).hom.hom.hom (G.diagram.map f).hom.hom.hom := by
  -- `Gᵥ` and `Gᵥ₊ₖ` are kernels of powers of `p` on `G_{w+k}`, where the claim is formal
  refine .of_comp_mono (G.diagram.map b).hom.hom.hom ?_
  have hfb : (G.diagram.map f).hom.hom.hom ≫ (G.diagram.map b).hom.hom.hom =
      (G.diagram.map (f ≫ b)).hom.hom.hom := by
    rw [Functor.map_comp, FiniteFlatCommGroupScheme.comp_hom, Grp.comp_hom_hom]
  have haf : (G.diagram.map a).hom.hom.hom ≫ (G.diagram.map f').hom.hom.hom =
      (G.diagram.map (f ≫ b)).hom.hom.hom := by
    rw [Subsingleton.elim (f ≫ b) (a ≫ f'), Functor.map_comp, FiniteFlatCommGroupScheme.comp_hom,
      Grp.comp_hom_hom]
  have hα : (G.mulPDiagram.map a.op).hom.hom.hom ≫ (G.diagram.map (f ≫ b)).hom.hom.hom =
      (G.diagram.map f').hom.hom.hom ^ ((p : ℤ) ^ k) := by
    rw [← haf, mulPDiagram_map_hom_hom_hom_diagram_map_assoc, GrpObj.zpow_comp,
      show v' - v = k by lia]
    -- `G.diagram.obj v'` and `G.level v'` agree (`diagram_obj`)
    exact congrArg (· ^ _) (Category.id_comp _)
  have hA' := G.isPullback_diagram_map f'
  rw [show (p : ℤ) ^ v' = p ^ k * p ^ v by rw [← hv, Nat.add_comm, pow_add]] at hA'
  rw [mulPDiagram_map_hom_hom_hom_diagram_map, hfb, show w' - w = k by lia]
  exact GrpObj.isPullback_id_zpow hα (G.isPullback_diagram_map (f ≫ b)) hA'

/-- For `v ≤ w`, multiplication by `p` from `Gᵥ₊₁` to `Gᵥ` is the base change of multiplication by
`p` from `G_{w+1}` to `G_w` along the inclusion `Gᵥ ⟶ G_w`. -/
theorem isPullback_mulP {v w : ℕ} (f : v ⟶ w) (f' : v + 1 ⟶ w + 1) :
    IsPullback (G.diagram.map f').hom.hom.hom (G.mulP v).hom.hom.hom
      (G.mulP w).hom.hom.hom (G.diagram.map f).hom.hom.hom := by
  rw [← mulPDiagram_map_homOfLE_succ, ← mulPDiagram_map_homOfLE_succ]
  exact G.isPullback_mulPDiagram_map rfl rfl f f' _ _

/-! ### Base change -/

section BaseChange

variable {T : Scheme.{u}} (f : T ⟶ S)

/-- **Base change of a Barsotti–Tate group** along a morphism of schemes `f : T ⟶ S`: its levels
are the base changes of the levels, with the base-changed transitions. -/
@[expose, implicit_reducible]
noncomputable def baseChange : BarsottiTate T p h where
  level v := (G.level v).baseChange f
  transition v := (FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.transition v)
  finrank_level v t := by
    rw [FiniteFlatCommGroupScheme.finrank_structureMap_baseChange, G.finrank_level]
  isPullback_transition v := by
    -- the base-changed levels are the images of the levels under `Over.pullback f`
    -- (`grpMk_baseChange`), and the base-changed transition is the image of the transition
    -- (`baseChangeFunctor_map_hom`)
    have key : ∀ (A B : Grp (Over T))
        (hA : (Over.pullback f).mapGrp.obj (Grp.mk (G.level v).toOver) = A)
        (hB : (Over.pullback f).mapGrp.obj (Grp.mk (G.level (v + 1)).toOver) = B) (φ : A ⟶ B),
        φ = eqToHom hA.symm ≫ (Over.pullback f).mapGrp.map (G.transition v).hom ≫ eqToHom hB →
        IsPullback φ.hom.hom (toUnit A.X) (𝟙 B.X ^ ((p : ℤ) ^ v)) η[B.X] := by
      rintro _ _ rfl rfl _ rfl
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      -- `(Over.pullback f).mapGrp` is `Over.pullback f` on underlying objects and morphisms
      exact GroupScheme.isPullback_pullback_map_zpow f (G.isPullback_transition v)
    exact key _ _ ((G.level v).grpMk_baseChange f).symm ((G.level (v + 1)).grpMk_baseChange f).symm
      _ (FiniteFlatCommGroupScheme.baseChangeFunctor_map_hom f (G.transition v))

/-- The levels of the base change are the base changes of the levels. -/
@[simp]
theorem baseChange_level (v : ℕ) : (G.baseChange f).level v = (G.level v).baseChange f :=
  (rfl)

/-- The transitions of the base change are the base changes of the transitions. -/
@[simp]
theorem baseChange_transition (v : ℕ) :
    (G.baseChange f).transition v =
      (FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.transition v) :=
  (rfl)

-- The next three lemmas are not simp lemmas: `simp` would go on to unfold the base-changed arrow
-- (`FiniteFlatCommGroupScheme.baseChangeFunctor_map_hom`), and the simp lemmas about the arrows of
-- the systems of levels would no longer apply to `G.baseChange f`.

/-- The arrows of the inductive system of levels of the base change are the base changes of the
arrows of the inductive system of levels. -/
theorem baseChange_diagram_map {v w : ℕ} (i : v ⟶ w) :
    (G.baseChange f).diagram.map i =
      (FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.diagram.map i) :=
  (Functor.map_ofSequence_map (FiniteFlatCommGroupScheme.baseChangeFunctor f) G.transition i).symm

/-- Multiplication by `p` between consecutive levels of the base change is the base change of
multiplication by `p` between the levels. -/
theorem baseChange_mulP (v : ℕ) :
    (G.baseChange f).mulP v = (FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.mulP v) := by
  -- on group objects, base change is `Over.pullback f`, which preserves multiplication by `p`
  have key : ∀ (A : Grp (Over T))
      (hA : (Over.pullback f).mapGrp.obj (Grp.mk (G.level (v + 1)).toOver) = A) (φ : A ⟶ A),
      φ = eqToHom hA.symm ≫ (Over.pullback f).mapGrp.map (G.mulP v ≫ G.transition v).hom ≫
        eqToHom hA → φ.hom.hom = 𝟙 A.X ^ (p : ℤ) := by
    rintro _ rfl _ rfl
    rw [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.mapGrp_map_hom_hom,
      FiniteFlatCommGroupScheme.comp_hom, Grp.comp_hom_hom, mulP_hom_hom_hom_transition]
    exact (Over.pullback f).map_id_zpow _ _
  rw [← cancel_mono ((G.baseChange f).transition v), baseChange_transition, ← Functor.map_comp]
  refine FiniteFlatCommGroupScheme.hom_ext _ _ (Grp.hom_ext _ _ ?_)
  exact ((G.baseChange f).mulP_hom_hom_hom_transition v).trans
    (key _ ((G.level (v + 1)).grpMk_baseChange f).symm _
      (FiniteFlatCommGroupScheme.baseChangeFunctor_map_hom f _)).symm

/-- The arrows of the projective system of levels of the base change are the base changes of the
arrows of the projective system of levels. -/
theorem baseChange_mulPDiagram_map {a b : ℕᵒᵖ} (i : a ⟶ b) :
    (G.baseChange f).mulPDiagram.map i =
      (FiniteFlatCommGroupScheme.baseChangeFunctor f).map (G.mulPDiagram.map i) :=
  -- `mulPDiagram` is `Functor.ofOpSequence` of the maps `mulP` by definition
  (congrArg (β := (G.baseChange f).level a.unop ⟶ (G.baseChange f).level b.unop)
    (fun m ↦ (Functor.ofOpSequence m).map i) (funext (G.baseChange_mulP f))).trans
    (Functor.map_ofOpSequence_map (FiniteFlatCommGroupScheme.baseChangeFunctor f) G.mulP i).symm

end BaseChange

/-! ### The Barsotti–Tate group of `p`-power torsion -/

section OfTorsion

variable (A : CommGrp (Over S)) (p h : ℕ)

variable [∀ v, IsFinite ((A.torsionTower p).obj v).X.hom]
  [∀ v, Flat ((A.torsionTower p).obj v).X.hom]
  [∀ v, LocallyOfFinitePresentation ((A.torsionTower p).obj v).X.hom]

/-- **The Barsotti–Tate group `A[p^∞]`** of a commutative group scheme `A` over `S` whose
`p ^ v`-torsion is finite locally free of constant rank `p ^ (h * v)` for every `v`: its levels
are the torsion subgroups `A[p ^ v]`, with the inclusions as transitions. -/
@[expose]
noncomputable def ofTorsion
    (hrank : ∀ v s, ((A.torsionTower p).obj v).X.hom.finrank s = p ^ (h * v)) :
    BarsottiTate S p h where
  level v :=
    have : IsCommMonObj ((A.torsionTower p).obj v).X := by
      rw [CommGrp.torsionTower_obj]
      infer_instance
    FiniteFlatCommGroupScheme.ofGrp ((A.torsionTower p).obj v)
  transition v := FiniteFlatCommGroupScheme.homMk
    ((A.torsionTower p).map (homOfLE (Nat.le_succ v)))
  finrank_level := hrank
  isPullback_transition v := by
    -- identify `A[p ^ (v + 1)]` with `A[p ^ v * p]`, where the kernel square is known
    have key : ∀ {b : ℤ}, (p : ℤ) ^ v * p = b → ∀ (hx : torsionι A ((p : ℤ) ^ v) ^ b = 1),
        IsPullback (torsionLift (torsionι A ((p : ℤ) ^ v)) hx) (toUnit _)
          (𝟙 (torsion A b).X ^ ((p : ℤ) ^ v)) η[(torsion A b).X] := by
      rintro b rfl hx
      rw [show torsionLift _ hx = torsionInclusion A ((p : ℤ) ^ v) p from
        torsion_hom_ext A (by simp)]
      exact isPullback_torsionInclusion_zpow A _ _
    -- by definition (`ofTorsion_transition_hom`, `grpMk_ofTorsion_level`), the transition is the
    -- arrow `torsionLift (torsionι A (p ^ v)) _` of the torsion tower and the level `v + 1` is
    -- `A[p ^ (v + 1)]`, so the square is `key` for `b = p ^ (v + 1)`
    exact key (pow_succ (p : ℤ) v).symm _

variable {A p h}
variable (hrank : ∀ v s, ((A.torsionTower p).obj v).X.hom.finrank s = p ^ (h * v))

/-- The levels of `A[p^∞]` have the torsion subgroups `A[p ^ v]` as underlying group objects. -/
@[simp]
theorem grpMk_ofTorsion_level (v : ℕ) :
    Grp.mk ((ofTorsion A p h hrank).level v).toOver = torsion A ((p : ℤ) ^ v) :=
  (rfl)

/-- The transitions of `A[p^∞]` are the arrows of the torsion tower. -/
theorem ofTorsion_transition_hom (v : ℕ) :
    ((ofTorsion A p h hrank).transition v).hom =
      (A.torsionTower p).map (homOfLE (Nat.le_succ v)) :=
  (rfl)

/-- The transitions of `A[p^∞]` are compatible with the inclusions of the torsion subgroups
into `A`. -/
@[reassoc, simp]
theorem ofTorsion_transition_hom_hom_hom_torsionι (v : ℕ) :
    ((ofTorsion A p h hrank).transition v).hom.hom.hom ≫ torsionι A ((p : ℤ) ^ (v + 1)) =
      torsionι A ((p : ℤ) ^ v) :=
  A.torsionTower_map_ι p (homOfLE (Nat.le_succ v))

end OfTorsion

end BarsottiTate

end TauCeti.AlgebraicGeometry
