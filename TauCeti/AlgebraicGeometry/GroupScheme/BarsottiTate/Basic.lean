/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Tower
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Iterated
import TauCeti.CategoryTheory.Functor.InverseSystem
import TauCeti.CategoryTheory.Functor.OfSequence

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
* `TauCeti.AlgebraicGeometry.BarsottiTate.baseChange`: base change along a morphism of schemes.
* `TauCeti.AlgebraicGeometry.BarsottiTate.ofTorsion`: the Barsotti–Tate group `G[p^∞]` of a
  commutative group scheme `G` whose `p ^ v`-torsion is finite locally free of rank `p ^ (h * v)`
  for every `v`.

## Main statements

* `TauCeti.AlgebraicGeometry.BarsottiTate.exists_comp_transition_iff`: a point of `Gᵥ₊₁` comes
  from `Gᵥ` exactly when it is killed by `p ^ v`.
* `TauCeti.AlgebraicGeometry.BarsottiTate.exists_comp_diagram_map_iff`: more generally, a point
  of `Gᵥ₊ₖ` comes from `Gᵥ` exactly when it is killed by `p ^ v`.
* `TauCeti.AlgebraicGeometry.BarsottiTate.isClosedImmersion_transition_hom_hom_hom_left`: the
  transitions are closed immersions.
* `TauCeti.AlgebraicGeometry.BarsottiTate.zpow_eq_one`: the level `Gᵥ` is killed by `p ^ v`.
* `TauCeti.AlgebraicGeometry.BarsottiTate.isIso_level_zero_structureMap`: the level `G₀` is the
  trivial group scheme.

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

/-- **The transitions of a Barsotti–Tate group are closed immersions** on underlying schemes:
each is the fibre over the unit section of the finite, hence separated, group scheme `Gᵥ₊₁`. -/
instance isClosedImmersion_transition_hom_hom_hom_left (v : ℕ) :
    IsClosedImmersion (G.transition v).hom.hom.hom.left :=
  have : IsSeparated (G.level (v + 1)).toOver.hom := .of_isAffineHom (G.level (v + 1)).structureMap
  MorphismProperty.of_isPullback ((G.isPullback_transition v).map (Over.forget S)).flip
    (isClosedImmersion_one_of_isSeparated _)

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
@[expose]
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

/-- The arrow `v ⟶ v + (k + 1)` of the inductive system of levels is the arrow `v ⟶ v + k`
followed by the transition `Gᵥ₊ₖ ⟶ Gᵥ₊ₖ₊₁`. -/
theorem diagram_map_homOfLE_add_succ (v k : ℕ) :
    G.diagram.map (homOfLE (Nat.le_add_right v (k + 1))) =
      G.diagram.map (homOfLE (Nat.le_add_right v k)) ≫ G.transition (v + k) :=
  Functor.ofSequence_map_homOfLE_le_succ G.transition (Nat.le_add_right v k)

/-- Every arrow of the inductive system of levels is a monomorphism. -/
instance mono_diagram_map {v w : ℕ} (f : v ⟶ w) : Mono (G.diagram.map f) := by
  -- dually, the opposite tower `G.diagram.op` has epimorphic transitions
  rw [← op_epi_iff]
  refine Functor.epi_map_homOfLE_op (F := G.diagram.op) (fun n ↦ (op_epi_iff _).2 ?_) (leOfHom f)
  rw [Quiver.Hom.unop_op, diagram_map_homOfLE_succ]
  exact G.mono_transition n

/-- **The points of a level of a Barsotti–Tate group, in every later level.** A point of `Gᵥ₊ₖ`
factors through the arrow `Gᵥ ⟶ Gᵥ₊ₖ` of the inductive system if and only if it is killed by
`p ^ v`. -/
theorem exists_comp_diagram_map_iff {v k : ℕ} {Z : Over S}
    (x : Z ⟶ (G.diagram.obj (v + k)).toOver) :
    (∃ y : Z ⟶ (G.diagram.obj v).toOver,
      y ≫ (G.diagram.map (homOfLE (Nat.le_add_right v k))).hom.hom.hom = x) ↔
      x ^ ((p : ℤ) ^ v) = 1 := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    have hy : y ^ ((p : ℤ) ^ v) = 1 := G.zpow_eq_one (v := v) y
    rw [← GrpObj.zpow_comp, hy, MonObj.one_comp]
  induction k with
  | zero =>
    refine ⟨x, ?_⟩
    rw [Subsingleton.elim (homOfLE (Nat.le_add_right v 0)) (𝟙 v),
      CategoryTheory.Functor.map_id]
    simp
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
    rw [diagram_map_homOfLE_add_succ]
    -- the forgetful functor to `Over S` sends a homomorphism `φ` to `φ.hom.hom.hom`, and the
    -- targets `G.diagram.obj (v + (k + 1))` and `G.level (v + k + 1)` agree (`diagram_obj`)
    exact (congrArg (z ≫ ·) ((FiniteFlatCommGroupScheme.toGrp S ⋙ Grp.forget (Over S)).map_comp
      (G.diagram.map (homOfLE (Nat.le_add_right v k))) (G.transition (v + k)))).trans
        (Category.assoc _ _ _).symm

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
    (G.transition v).hom.hom.hom ≫ (G.mulP v).hom.hom.hom = 𝟙 (G.level v).toOver ^ (p : ℤ) := by
  rw [← cancel_mono (G.transition v).hom.hom.hom, Category.assoc, mulP_hom_hom_hom_transition,
    GrpObj.comp_zpow, GrpObj.zpow_comp, Category.comp_id, Category.id_comp]

/-! ### Base change -/

section BaseChange

variable {T : Scheme.{u}} (f : T ⟶ S)

/-- **Base change of a Barsotti–Tate group** along a morphism of schemes `f : T ⟶ S`: its levels
are the base changes of the levels, with the base-changed transitions. -/
@[expose]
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
