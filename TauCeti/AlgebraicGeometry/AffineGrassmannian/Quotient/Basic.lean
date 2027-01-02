/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.ConstantPoint
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
public import TauCeti.CategoryTheory.Sites.CosetSheaf.Action
public import TauCeti.CategoryTheory.Sites.CosetSheaf.Pullback
import TauCeti.Algebra.AlgebraicGroup.Trivial
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# The loop Grassmannian as the fpqc quotient of loops by positive loops

Let `H` be a Hopf algebra over a commutative ring `k`, and let `G` be the group functor sending a
commutative `k`-algebra `A` to the group `G(A)` of algebra maps `H → A` under convolution. If `H`
is commutative, `G` is the affine group with coordinate ring `H`; commutativity is needed only for
the maps induced by homomorphisms. The loop group is `LG(R) = G(R⸨t⸩)` and the positive loop group
is `L⁺G(R) = G(R⟦t⟧)`, on commutative `k`-algebras `R` (`TauCeti.HopfAlgebra.loopGroup`,
`TauCeti.HopfAlgebra.positiveLoopGroup`). The **loop Grassmannian** `Gr_G` is the sheafification
of the presheaf of left cosets `R ↦ LG(R)/L⁺G(R)` for the fpqc topology
`TauCeti.CommAlgCat.fpqcTopology k` on the affine site `(CommAlgCat k)ᵒᵖ`, whose objects are all
commutative `k`-algebras, nonreduced ones included. By
`TauCeti.CommAlgCat.fpqcTopology_eq_inducedTopology`, this topology is the one induced along the
relative spectrum by Mathlib's `AlgebraicGeometry.Scheme.fpqcTopology` over `Spec k`.

The quotient is the coset sheaf `TauCeti.CategoryTheory.cosetSheaf` of the inclusion
`positiveLoopToLoop` of positive loops into loops, so it inherits the general API: the projection
`LG ⟶ Gr_G` is fpqc locally surjective, maps out of `Gr_G` to fpqc sheaves are the natural maps
out of `LG` invariant under right multiplication by `L⁺G` (`cosetSheaf.homEquiv`), and `LG` acts
on `Gr_G` on the left (`cosetSheaf.instMulAction`).

The fact special to loops is that being a positive loop is an fpqc local property: a loop whose
values have no poles after a faithfully flat change of coefficients has no poles, because a
faithfully flat ring map is injective. Hence the presheaf of cosets is separated, two loops have
the same class in `Gr_G(R)` exactly when they differ by a positive loop over `R` itself, and the
action gives `LG × L⁺G ≅ LG ×_{Gr_G} LG`: `L⁺G` acts freely on `LG` on the right, and its orbits
are the fibres of the projection `LG ⟶ Gr_G`.

No smoothness, reductivity or finiteness of `G` is used, `k` is any commutative ring, and `H` may
live in a different universe from `k`. Laurent series carry their coefficientwise `k`-algebra
structure `HahnSeries.instAlgebra`, as in `TauCeti.HopfAlgebra.loopGroup`; it agrees with Mathlib's
localization instance only propositionally.

## Main declarations

* `TauCeti.HopfAlgebra.loopGrassmannian k H`: the fpqc quotient `Gr_G = LG/L⁺G`, with the
  projection `loopGrassmannianProjection` and the base point `loopGrassmannianBasePoint`.
* `CommHopfAlgCat.Hom.loopGrassmannianMap`: the map `Gr_G ⟶ Gr_G'` induced by a homomorphism
  of affine groups `G ⟶ G'`, that is, by a morphism of Hopf algebras `H' ⟶ H`, with the
  equivariance for the actions of loops and its functoriality.
* `TauCeti.HopfAlgebra.positiveLoopPerm`: the action of `L⁺G(R)` on `Gr_G(R)`.
* `TauCeti.HopfAlgebra.positiveLoopAut`: the action of `L⁺G(k)` on `Gr_G` by automorphisms.
* `TauCeti.HopfAlgebra.loopGrassmannianClass x`: the point of `Gr_G` over `R` defined by
  `x ∈ LG(R)`.

## Main results

* `TauCeti.HopfAlgebra.mem_range_positiveLoopToLoop_app_of_mem_fpqcTopology`: being a positive
  loop is fpqc local.
* `TauCeti.HopfAlgebra.loopGrassmannianProjection_app_eq_iff`: two loops have the same class
  exactly when they differ on the right by a positive loop.
* `TauCeti.HopfAlgebra.isPullback_loopGrassmannianProjection`: `LG × L⁺G ≅ LG ×_{Gr_G} LG`.
* `CommHopfAlgCat.Hom.mono_loopGrassmannianMap_iff`: a homomorphism of affine groups induces a
  monomorphism of loop Grassmannians exactly when it detects positive loops.
* `TauCeti.HopfAlgebra.loopGrassmannianClass_eq_iff`: two loops over `R` have the same class exactly
  when they differ on the right by a positive loop.
* `TauCeti.HopfAlgebra.isTerminalLoopGrassmannianSelf`: for the trivial group the quotient is
  terminal.

The nonreduced points of the loop Grassmannian of `𝔾ₘ` are in
`TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.MultiplicativeGroup`, and the maps induced by
isogenies in `TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Isogeny`. The compatibility with
products of groups and with extension of the base ring is in
`TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Product` and
`TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.BaseChange`.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.3,
  Proposition 1.3.6, the identification of `Gr_G` with the fpqc quotient `LG/L⁺G`.
-/

public section

open CategoryTheory Opposite Limits

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

open TauCeti.CategoryTheory TauCeti.FunctorOfPoints

universe u v

noncomputable section

variable (k : Type u) [CommRing k] (H : Type v) [Semiring H] [_root_.HopfAlgebra k H]

/-- **Being a positive loop is fpqc local.** If the restrictions of a loop along every arrow of an
fpqc covering sieve are positive loops, then so is the loop. A faithfully flat ring map is
injective, so a pole of a value of the loop survives in one of the finitely many covering
algebras. -/
theorem mem_range_positiveLoopToLoop_app_of_mem_fpqcTopology {X : (CommAlgCat.{u} k)ᵒᵖ}
    (S : Sieve X) (hS : S ∈ CommAlgCat.fpqcTopology k X) (g : (loopGroup k H).obj X.unop)
    (hg : ∀ ⦃Y : (CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X), S f →
      (loopGroup k H).map f.unop g ∈ ((positiveLoopToLoop k H).app Y.unop).hom.range) :
    g ∈ ((positiveLoopToLoop k H).app X.unop).hom.range := by
  obtain ⟨A⟩ := X
  obtain ⟨n, B, f, hff, hSf⟩ := CommAlgCat.mem_fpqcTopology_iff.mp hS
  exact mem_range_positiveLoopToLoop_app_of_forall_map f
    (fun r hr ↦ hff.injective ((funext hr).trans (map_zero _).symm)) fun i ↦ hg (f i).op (hSf i)

/-- The presheaf of left cosets `LG(R)/L⁺G(R)` is separated for the fpqc topology. -/
theorem isSeparated_cosetPresheaf_positiveLoopToLoopPresheaf :
    Presieve.IsSeparated (CommAlgCat.fpqcTopology k)
      (cosetPresheaf.{u + 1} (positiveLoopToLoopPresheaf k H)) :=
  (cosetPresheaf.isSeparated_iff (CommAlgCat.fpqcTopology k) _).mpr fun _ S hS g hg ↦
    mem_range_positiveLoopToLoop_app_of_mem_fpqcTopology k H S hS g hg

/-- **The loop Grassmannian** `Gr_G = LG/L⁺G`: the fpqc sheafification of the presheaf of left
cosets `R ↦ LG(R)/L⁺G(R)` on commutative `k`-algebras. -/
abbrev loopGrassmannian : Sheaf (CommAlgCat.fpqcTopology k) (Type (max (u + 1) v)) :=
  cosetSheaf.{u + 1} (CommAlgCat.fpqcTopology k) (positiveLoopToLoopPresheaf k H)

/-- The projection `LG ⟶ Gr_G` sending a loop to its class. -/
abbrev loopGrassmannianProjection :
    ((unopUnop (CommAlgCat.{u} k) ⋙ loopGroup k H) ⋙ forget GrpCat) ⋙ uliftFunctor.{u + 1} ⟶
      (loopGrassmannian k H).obj :=
  cosetSheaf.π.{u + 1, max u v} (CommAlgCat.fpqcTopology k) (positiveLoopToLoopPresheaf k H)

/-- Every section of the loop Grassmannian is fpqc locally the class of a loop. This fixes the
universe of the general coset-sheaf instance, which instance search cannot infer. -/
instance isLocallySurjective_loopGrassmannianProjection :
    Presheaf.IsLocallySurjective (CommAlgCat.fpqcTopology k) (loopGrassmannianProjection k H) :=
  cosetSheaf.isLocallySurjective_π.{u + 1, max u v} (CommAlgCat.fpqcTopology k)
    (positiveLoopToLoopPresheaf k H)

/-- **Fibres of the projection.** Two loops over `R` have the same class in `Gr_G(R)` exactly
when they differ on the right by a positive loop over `R`. -/
theorem loopGrassmannianProjection_app_eq_iff (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ)
    (g g' : (loopGroup k H).obj A.unop.unop) :
    (loopGrassmannianProjection k H).app A (ULift.up g) =
        (loopGrassmannianProjection k H).app A (ULift.up g') ↔
      g⁻¹ * g' ∈ ((positiveLoopToLoop k H).app A.unop.unop).hom.range :=
  cosetSheaf.π_app_eq_iff.{u + 1, max u v} (CommAlgCat.fpqcTopology k)
    (positiveLoopToLoopPresheaf k H)
    (isSeparated_cosetPresheaf_positiveLoopToLoopPresheaf k H) A g g'

/-- **`Gr_G` is the quotient of `LG` by the free action of `L⁺G`.** The square of
`(g, n) ↦ g`, `(g, n) ↦ gn` and the two projections `LG ⟶ Gr_G` is a pullback:
`LG × L⁺G ≅ LG ×_{Gr_G} LG`. -/
theorem isPullback_loopGrassmannianProjection :
    IsPullback (CartesianMonoidalCategory.fst _ _)
      (cosetPresheaf.mulRight.{u + 1} (positiveLoopToLoopPresheaf k H))
      (loopGrassmannianProjection k H) (loopGrassmannianProjection k H) :=
  cosetSheaf.isPullback_π.{u + 1, max u v} (CommAlgCat.fpqcTopology k)
    (positiveLoopToLoopPresheaf k H) (isSeparated_cosetPresheaf_positiveLoopToLoopPresheaf k H)
    fun A ↦ positiveLoopToLoop_app_injective k H A.unop.unop

/-- The base point of the loop Grassmannian over `R`: the class of the identity loop, that is,
the coset `L⁺G(R)` itself. -/
def loopGrassmannianBasePoint (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) :
    (loopGrassmannian k H).obj.obj A :=
  (loopGrassmannianProjection k H).app A (ULift.up 1)

/-- The class of the identity loop is the base point. -/
@[simp]
theorem loopGrassmannianProjection_app_one (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) :
    dsimp% (loopGrassmannianProjection k H).app A (ULift.up 1) = loopGrassmannianBasePoint k H A :=
  (rfl)

/-- The class of a loop is the base point exactly when the loop is a positive loop. -/
theorem loopGrassmannianProjection_app_eq_basePoint_iff (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ)
    (g : (loopGroup k H).obj A.unop.unop) :
    (loopGrassmannianProjection k H).app A (ULift.up g) = loopGrassmannianBasePoint k H A ↔
      g ∈ ((positiveLoopToLoop k H).app A.unop.unop).hom.range := by
  rw [← loopGrassmannianProjection_app_one, eq_comm, loopGrassmannianProjection_app_eq_iff,
    inv_one, one_mul]

/-- Restricting the class of a loop along a map of coefficient algebras restricts the loop.
`simp` already proves this from `cosetSheaf.map_π_app`. -/
theorem loopGrassmannian_map_projection_app {A B : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} (f : A ⟶ B)
    (g : (loopGroup k H).obj A.unop.unop) :
    dsimp% (loopGrassmannian k H).obj.map f
        ((loopGrassmannianProjection k H).app A (ULift.up g)) =
      (loopGrassmannianProjection k H).app B (ULift.up ((loopGroup k H).map f.unop.unop g)) :=
  cosetSheaf.map_π_app.{u + 1} (CommAlgCat.fpqcTopology k) (positiveLoopToLoopPresheaf k H) f g

/-- The base point is natural in the coefficient algebra. -/
@[simp]
theorem loopGrassmannian_map_basePoint {A B : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} (f : A ⟶ B) :
    (loopGrassmannian k H).obj.map f (loopGrassmannianBasePoint k H A) =
      loopGrassmannianBasePoint k H B := by
  rw [loopGrassmannianBasePoint, loopGrassmannian_map_projection_app, map_one,
    loopGrassmannianBasePoint]

/-- **The left action of loops.** `LG(R)` acts on `Gr_G(R)`, extending left multiplication on
cosets (`cosetSheaf.instMulAction`). -/
instance instMulActionLoopGrassmannian (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) :
    MulAction ((loopGroup k H).obj A.unop.unop) ((loopGrassmannian k H).obj.obj A) :=
  cosetSheaf.instMulAction.{u + 1} (CommAlgCat.fpqcTopology k) (positiveLoopToLoopPresheaf k H) A

/-- A loop `x` sends the class of `g` to the class of `xg`. This is a separate simp lemma because
neither `simp` nor `rw` can apply the general `cosetSheaf.smul_π_app` to loops unless its
arguments are given explicitly. -/
@[simp]
theorem smul_loopGrassmannianProjection_app (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ)
    (x g : (loopGroup k H).obj A.unop.unop) :
    dsimp% x • (loopGrassmannianProjection k H).app A (ULift.up g) =
      (loopGrassmannianProjection k H).app A (ULift.up (x * g)) :=
  cosetSheaf.smul_π_app.{u + 1} (CommAlgCat.fpqcTopology k) (positiveLoopToLoopPresheaf k H) A x g

/-- The class of a loop is its translate of the base point. -/
@[simp]
theorem smul_loopGrassmannianBasePoint (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ)
    (g : (loopGroup k H).obj A.unop.unop) :
    g • loopGrassmannianBasePoint k H A = (loopGrassmannianProjection k H).app A (ULift.up g) := by
  rw [loopGrassmannianBasePoint, smul_loopGrassmannianProjection_app, mul_one]

/-- The action of loops is natural in the coefficient algebra. `simp` already proves this from
`cosetSheaf.map_smul`. -/
theorem loopGrassmannian_map_smul {A B : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} (f : A ⟶ B)
    (x : (loopGroup k H).obj A.unop.unop) (z : (loopGrassmannian k H).obj.obj A) :
    (loopGrassmannian k H).obj.map f (x • z) =
      (loopGroup k H).map f.unop.unop x • (loopGrassmannian k H).obj.map f z :=
  cosetSheaf.map_smul.{u + 1} (CommAlgCat.fpqcTopology k) (positiveLoopToLoopPresheaf k H) f x z

section PositiveLoops

open scoped LaurentSeries PowerSeries

/-- **The action of positive loops on the loop Grassmannian.** The action of `L⁺G(R)` on `Gr_G(R)`,
the restriction of the action of `LG(R)` by left translation, as a homomorphism to the
permutations of `Gr_G(R)`. -/
def positiveLoopPerm (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) :
    WithConv (H →ₐ[k] A.unop.unop⟦X⟧) →* Equiv.Perm ((loopGrassmannian k H).obj.obj A) :=
  (MulAction.toPermHom ((loopGroup k H).obj A.unop.unop) _).comp
    ((positiveLoopToLoop k H).app A.unop.unop).hom

variable {k H}

/-- A positive loop acts through the loop it defines. -/
theorem positiveLoopPerm_apply {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    (g : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)) (z : (loopGrassmannian k H).obj.obj A) :
    positiveLoopPerm k H A g z = (positiveLoopToLoop k H).app A.unop.unop g • z :=
  (rfl)

/-- A positive loop `g` sends the class of a loop `x` to the class of `g x`. -/
@[simp]
theorem positiveLoopPerm_loopGrassmannianProjection_app {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    (g : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)) (x : WithConv (H →ₐ[k] A.unop.unop⸨X⸩)) :
    dsimp% positiveLoopPerm k H A g ((loopGrassmannianProjection k H).app A (ULift.up x)) =
      (loopGrassmannianProjection k H).app A
        (ULift.up (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) g * x)) := by
  rw [← positiveLoopToLoop_app_apply k H A.unop.unop g, positiveLoopPerm_apply]
  -- `exact`, not `rw`: the group `(loopGroup k H).obj R` is `WithConv (H →ₐ[k] R⸨X⸩)` only after
  -- unfolding.
  exact smul_loopGrassmannianProjection_app k H A _ x

/-- Positive loops fix the base point. -/
@[simp]
theorem positiveLoopPerm_loopGrassmannianBasePoint {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    (g : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)) :
    positiveLoopPerm k H A g (loopGrassmannianBasePoint k H A) =
      loopGrassmannianBasePoint k H A := by
  rw [positiveLoopPerm_apply, smul_loopGrassmannianBasePoint,
    loopGrassmannianProjection_app_eq_basePoint_iff]
  exact ⟨g, rfl⟩

/-- The action of positive loops is natural in the coefficient algebra. -/
@[simp]
theorem loopGrassmannian_map_positiveLoopPerm {A B : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} (f : A ⟶ B)
    (g : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)) (z : (loopGrassmannian k H).obj.obj A) :
    (loopGrassmannian k H).obj.map f (positiveLoopPerm k H A g z) =
      positiveLoopPerm k H B (AlgHom.mapValue (PowerSeries.mapAlgHom f.unop.unop.hom) g)
        ((loopGrassmannian k H).obj.map f z) := by
  have h : (loopGroup k H).map f.unop.unop ((positiveLoopToLoop k H).app A.unop.unop g) =
      (positiveLoopToLoop k H).app B.unop.unop
        (AlgHom.mapValue (PowerSeries.mapAlgHom f.unop.unop.hom) g) :=
    -- A term, not `rw`: the group `(positiveLoopGroup k H).obj R` is `WithConv (H →ₐ[k] R⟦X⟧)`
    -- only after unfolding.
    (NatTrans.naturality_apply (positiveLoopToLoop k H) f.unop.unop g).symm.trans
      (congrArg _ (positiveLoopGroup_map_apply k H f.unop.unop g))
  rw [positiveLoopPerm_apply, positiveLoopPerm_apply, loopGrassmannian_map_smul, h]

/-- Extension of points from the base ring is equivariant for positive loops. -/
@[simp]
theorem constPt_positiveLoopPerm (A : CommAlgCat.{u} k) (g : WithConv (H →ₐ[k] k⟦X⟧))
    (z : (loopGrassmannian k H).obj.obj (op (op (.of k k)))) :
    constPt (positiveLoopPerm k H (op (op (.of k k))) g z) A =
      positiveLoopPerm k H (op (op A))
        (AlgHom.mapValue (PowerSeries.mapAlgHom (Algebra.ofId k A)) g) (constPt z A) := by
  let φ : .of k k ⟶ A := CommAlgCat.ofHom (Algebra.ofId k A)
  rw [constPt_eq_map _ φ, loopGrassmannian_map_positiveLoopPerm, ← constPt_eq_map,
    Quiver.Hom.unop_op, Quiver.Hom.unop_op, CommAlgCat.hom_ofHom]

variable (k H) in
/-- **The automorphisms of `Gr_G` defined by the positive loops over the base ring.** A positive
loop `g ∈ L⁺G(k)` acts on `Gr_G(R)`, for every `k`-algebra `R`, through its image in `L⁺G(R)`. -/
def positiveLoopAut : WithConv (H →ₐ[k] k⟦X⟧) →* Aut (loopGrassmannian k H).obj where
  toFun g := .of <| NatIso.ofComponents (fun A ↦ (positiveLoopPerm k H A
      (AlgHom.mapValue (PowerSeries.mapAlgHom (Algebra.ofId k A.unop.unop)) g)).toIso) fun f ↦ by
    ext z
    simp [-AlgHom.mapValue_apply, AlgHom.mapValue_mapValue, ← PowerSeries.mapAlgHom_comp]
  map_one' := by
    ext A z
    simp [-AlgHom.mapValue_apply]
  map_mul' g g' := by
    ext A z
    simp [-AlgHom.mapValue_apply]

/-- A positive loop over `k` acts on `Gr_G(R)` through its image in `L⁺G(R)`. -/
@[simp]
theorem positiveLoopAut_hom_app_apply (g : WithConv (H →ₐ[k] k⟦X⟧)) (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ)
    (z : (loopGrassmannian k H).obj.obj A) :
    dsimp% (positiveLoopAut k H g).asIso.hom.app A z = positiveLoopPerm k H A
      (AlgHom.mapValue (PowerSeries.mapAlgHom (Algebra.ofId k A.unop.unop)) g) z :=
  (rfl)

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The point of the loop Grassmannian over a commutative `k`-algebra `R` given by a loop
`x ∈ LG(R)`, the class of `x`. -/
def loopGrassmannianClass (x : WithConv (H →ₐ[k] R⸨X⸩)) :
    (loopGrassmannian k H).obj.obj (op (op (.of k R))) :=
  (loopGrassmannianProjection k H).app (op (op (.of k R))) (ULift.up x)

/-- The class of a loop is its image under the projection `LG ⟶ Gr_G`. -/
theorem loopGrassmannianClass_def (x : WithConv (H →ₐ[k] R⸨X⸩)) :
    loopGrassmannianClass x =
      (loopGrassmannianProjection k H).app (op (op (.of k R))) (ULift.up x) :=
  (rfl)

/-- Two loops `x`, `y` over `R` have the same class exactly when `x⁻¹ y` is a positive loop, that
is, its values have no polar part. -/
theorem loopGrassmannianClass_eq_iff {x y : WithConv (H →ₐ[k] R⸨X⸩)} :
    loopGrassmannianClass x = loopGrassmannianClass y ↔
      ∀ h, ∀ n < 0, ((x⁻¹ * y).ofConv h).coeff n = 0 := by
  rw [loopGrassmannianClass_def, loopGrassmannianClass_def]
  -- `exact`, not `rw`: the group `(loopGroup k H).obj R` is `WithConv (H →ₐ[k] R⸨X⸩)` only after
  -- unfolding.
  exact (loopGrassmannianProjection_app_eq_iff k H (op (op (.of k R))) x y).trans
    mem_range_positiveLoopToLoop_app_iff

/-- A positive loop `g` over `R` sends the class of a loop `x` to the class of `g x`. -/
@[simp]
theorem positiveLoopPerm_loopGrassmannianClass (g : WithConv (H →ₐ[k] R⟦X⟧))
    (x : WithConv (H →ₐ[k] R⸨X⸩)) :
    positiveLoopPerm k H (op (op (.of k R))) g (loopGrassmannianClass x) =
      loopGrassmannianClass (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) g * x) := by
  rw [loopGrassmannianClass_def, positiveLoopPerm_loopGrassmannianProjection_app,
    loopGrassmannianClass_def]

/-- The class of the trivial loop is the base point. -/
@[simp]
theorem loopGrassmannianClass_one :
    loopGrassmannianClass (1 : WithConv (H →ₐ[k] R⸨X⸩)) = loopGrassmannianBasePoint k H _ :=
  -- A term, not `rw`: the group `(loopGroup k H).obj R` is `WithConv (H →ₐ[k] R⸨X⸩)` only after
  -- unfolding.
  (loopGrassmannianClass_def 1).trans (loopGrassmannianProjection_app_one k H _)

/-- The class of a loop over `R` is the base point exactly when the loop is positive. -/
theorem loopGrassmannianClass_eq_basePoint_iff {g : WithConv (H →ₐ[k] R⸨X⸩)} :
    loopGrassmannianClass g = loopGrassmannianBasePoint k H (op (op (.of k R))) ↔
      g ∈ ((positiveLoopToLoop k H).app (.of k R)).hom.range := by
  rw [loopGrassmannianClass_def]
  -- `exact`, not `rw`: the group `(loopGroup k H).obj R` is `WithConv (H →ₐ[k] R⸨X⸩)` only after
  -- unfolding.
  exact loopGrassmannianProjection_app_eq_basePoint_iff k H (op (op (.of k R))) g

/-- The extension of the base point is the base point. -/
@[simp]
theorem constPt_loopGrassmannianBasePoint (A : CommAlgCat.{u} k) :
    constPt (loopGrassmannianBasePoint k H (op (op (.of k k)))) A =
      loopGrassmannianBasePoint k H (op (op A)) := by
  let φ : .of k k ⟶ A := CommAlgCat.ofHom (Algebra.ofId k A)
  rw [constPt_eq_map _ φ, loopGrassmannian_map_basePoint]

/-- The extension of a loop `x` over `k` to `A` is the constant point of the loop group given by
`x`. -/
theorem up_extendLoop (A : CommAlgCat.{u} k) (x : WithConv (H →ₐ[k] k⸨X⸩)) :
    ULift.up (extendLoop A x) = constPt (F := ((unopUnop (CommAlgCat.{u} k) ⋙ loopGroup k H) ⋙
      forget GrpCat) ⋙ uliftFunctor.{u + 1}) (ULift.up x) A := by
  rw [constPt_def, extendLoop_apply]
  -- The presheaf of loops acts on an arrow by `(loopGroup k H).map`, by definition.
  exact congrArg ULift.up (loopGroup_map_apply k H (CommAlgCat.ofHom (Algebra.ofId k A)) x).symm

/-- The extension of the class of a loop `x` is the class of the extension of `x`. -/
theorem constPt_loopGrassmannianClass (A : CommAlgCat.{u} k) (x : WithConv (H →ₐ[k] k⸨X⸩)) :
    constPt (loopGrassmannianClass x) A =
      loopGrassmannianClass (extendLoop A x) := by
  rw [loopGrassmannianClass_def, ← app_constPt, ← up_extendLoop]
  -- `exact`, not `rw`: the algebra `A` is `.of k A` only after unfolding.
  exact (loopGrassmannianClass_def _).symm

end PositiveLoops

/-- **The loop Grassmannian of the trivial group is a point.** Every section of `Gr_G` for the
trivial group, with coordinate Hopf algebra `k`, is the base point. -/
theorem eq_loopGrassmannianBasePoint_self (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ)
    (z : (loopGrassmannian k k).obj.obj A) : z = loopGrassmannianBasePoint k k A := by
  have : (CommAlgCat.fpqcTopology k).WEqualsLocallyBijective (Type (u + 1)) :=
    CommAlgCat.wEqualsLocallyBijective_fpqcTopology.{u, 0} k
  refine cosetSheaf.eq_of_forall_map_eq_π.{u + 1, u} (CommAlgCat.fpqcTopology k)
    (positiveLoopToLoopPresheaf k k) (loopGrassmannian k k) z fun B f g hg ↦ ?_
  rw [hg, loopGrassmannian_map_basePoint, WithConv.convPoint_eq_one g]
  exact loopGrassmannianProjection_app_one k k B

/-- **The loop Grassmannian of the trivial group is the terminal sheaf.** -/
def isTerminalLoopGrassmannianSelf : IsTerminal (loopGrassmannian k k) :=
  IsTerminal.isTerminalOfObj (sheafToPresheaf _ _) _ <| Functor.isTerminal fun A ↦
    (Types.isTerminalEquivUnique _).symm
      { default := loopGrassmannianBasePoint k k A
        uniq := eq_loopGrassmannianBasePoint_self k A }

end

end TauCeti.HopfAlgebra

namespace CommHopfAlgCat.Hom

open TauCeti TauCeti.HopfAlgebra TauCeti.CategoryTheory WithConv
open scoped LaurentSeries

universe u v

noncomputable section

variable {k : Type u} [CommRing k] {H K L : CommHopfAlgCat.{v} k}

/-- **Functoriality of the loop Grassmannian.** A homomorphism of affine groups `G ⟶ G'`, given
by a morphism `φ : H ⟶ K` of their coordinate Hopf algebras (`H` the coordinates of `G'`, `K`
those of `G`), induces `Gr_G ⟶ Gr_G'`, sending the class of a loop to the class of its image. -/
def loopGrassmannianMap (φ : H ⟶ K) : loopGrassmannian k K ⟶ loopGrassmannian k H :=
  cosetSheaf.map.{u + 1, max u v} (CommAlgCat.fpqcTopology k)
    (Functor.whiskerLeft (unopUnop (CommAlgCat.{u} k))
      ((TauCeti.CommHopfAlgCat.loopGroupFunctor k).map φ.op))
    fun A ↦ loopGroupFunctor_map_app_mem_range_positiveLoopToLoop_app φ A.unop.unop

/-- The induced map is the map of coset sheaves induced by composing loops with `φ`. -/
theorem loopGrassmannianMap_def (φ : H ⟶ K) :
    loopGrassmannianMap φ =
      cosetSheaf.map.{u + 1, max u v} (CommAlgCat.fpqcTopology k)
        (i := positiveLoopToLoopPresheaf k K) (i' := positiveLoopToLoopPresheaf k H)
        (Functor.whiskerLeft (unopUnop (CommAlgCat.{u} k))
          ((TauCeti.CommHopfAlgCat.loopGroupFunctor k).map φ.op))
        fun A ↦ loopGroupFunctor_map_app_mem_range_positiveLoopToLoop_app φ A.unop.unop :=
  (rfl)

/-- The induced map commutes with the projections from the loop groups. -/
@[reassoc (attr := simp)]
theorem loopGrassmannianProjection_loopGrassmannianMap (φ : H ⟶ K) :
    loopGrassmannianProjection k K ≫ (loopGrassmannianMap φ).hom =
      Functor.whiskerRight (Functor.whiskerRight
        (Functor.whiskerLeft (unopUnop (CommAlgCat.{u} k))
          ((TauCeti.CommHopfAlgCat.loopGroupFunctor k).map φ.op)) (forget GrpCat)) uliftFunctor ≫
        loopGrassmannianProjection k H :=
  cosetSheaf.π_map.{u + 1, max u v} (CommAlgCat.fpqcTopology k)
    (i := positiveLoopToLoopPresheaf k K) (i' := positiveLoopToLoopPresheaf k H) _ _

/-- The induced map sends the class of a loop `g` to the class of `g ∘ φ`. -/
@[simp]
theorem loopGrassmannianMap_app_projection_app (φ : H ⟶ K) (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ)
    (g : (loopGroup k K).obj A.unop.unop) :
    dsimp% (loopGrassmannianMap φ).hom.app A ((loopGrassmannianProjection k K).app A (ULift.up g)) =
      (loopGrassmannianProjection k H).app A
        (ULift.up (((TauCeti.CommHopfAlgCat.loopGroupFunctor k).map φ.op).app A.unop.unop g)) :=
  cosetSheaf.map_app_π_app.{u + 1, max u v} (CommAlgCat.fpqcTopology k)
    (i := positiveLoopToLoopPresheaf k K) (i' := positiveLoopToLoopPresheaf k H) _ _ A g

/-- The induced map sends the class of a loop `g`, given as a point `K → A⸨t⸩`, to the class of
`g ∘ φ`. This is `loopGrassmannianMap_app_projection_app` with the image of `g` as a point. -/
theorem loopGrassmannianMap_app_projection_app_eq_mapDomain (φ : H ⟶ K)
    (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) (g : WithConv (K →ₐ[k] A.unop.unop⸨X⸩)) :
    (loopGrassmannianMap φ).hom.app A ((loopGrassmannianProjection k K).app A (ULift.up g)) =
      (loopGrassmannianProjection k H).app A (ULift.up (BialgHom.mapDomain φ.hom g)) :=
  -- A term, not `rw`: the group `(loopGroup k H).obj R` is `WithConv (H →ₐ[k] R⸨X⸩)` only after
  -- unfolding.
  (loopGrassmannianMap_app_projection_app φ A g).trans
    (congrArg (fun x ↦ (loopGrassmannianProjection k H).app A (ULift.up x))
      (TauCeti.CommHopfAlgCat.loopGroupFunctor_map_app_apply k φ.op A.unop.unop g))

/-- The induced map sends the class of a loop `g : K → R⸨t⸩` to the class of `g ∘ φ`. -/
@[simp]
theorem loopGrassmannianMap_app_loopGrassmannianClass (φ : H ⟶ K) {R : Type u} [CommRing R]
    [Algebra k R] (g : WithConv (K →ₐ[k] R⸨X⸩)) :
    (loopGrassmannianMap φ).hom.app (op (op (.of k R))) (loopGrassmannianClass g) =
      loopGrassmannianClass (BialgHom.mapDomain φ.hom g) := by
  rw [loopGrassmannianClass_def, loopGrassmannianClass_def]
  exact loopGrassmannianMap_app_projection_app_eq_mapDomain φ (op (op (.of k R))) g

/-- The induced map preserves base points. -/
@[simp]
theorem loopGrassmannianMap_app_basePoint (φ : H ⟶ K) (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) :
    (loopGrassmannianMap φ).hom.app A (loopGrassmannianBasePoint k K A) =
      loopGrassmannianBasePoint k H A := by
  rw [loopGrassmannianBasePoint, loopGrassmannianMap_app_projection_app]
  exact congrArg (fun x ↦ (loopGrassmannianProjection k H).app A (ULift.up x)) (map_one _)

/-- The induced map is equivariant: it intertwines the action of a loop `x` of `G` with the action
of its image in `G'`. -/
@[simp]
theorem loopGrassmannianMap_app_smul (φ : H ⟶ K) (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ)
    (x : (loopGroup k K).obj A.unop.unop) (z : (loopGrassmannian k K).obj.obj A) :
    (loopGrassmannianMap φ).hom.app A (x • z) =
      HSMul.hSMul (α := (loopGroup k H).obj A.unop.unop)
        (((TauCeti.CommHopfAlgCat.loopGroupFunctor k).map φ.op).app A.unop.unop x)
        ((loopGrassmannianMap φ).hom.app A z) :=
  cosetSheaf.map_app_smul.{u + 1} (CommAlgCat.fpqcTopology k) (i := positiveLoopToLoopPresheaf k K)
    (i' := positiveLoopToLoopPresheaf k H) _ _ A x z

/-- The induced map is a monomorphism exactly when the homomorphism of affine groups detects
positive loops, over every coefficient algebra. -/
theorem mono_loopGrassmannianMap_iff (φ : H ⟶ K) :
    Mono (loopGrassmannianMap φ) ↔ ∀ (R : CommAlgCat.{u} k) (g : (loopGroup k K).obj R),
      ((TauCeti.CommHopfAlgCat.loopGroupFunctor k).map φ.op).app R g ∈
          ((positiveLoopToLoop k H).app R).hom.range →
        g ∈ ((positiveLoopToLoop k K).app R).hom.range := by
  have : (CommAlgCat.fpqcTopology k).WEqualsLocallyBijective (Type (max (u + 1) v)) :=
    CommAlgCat.wEqualsLocallyBijective_fpqcTopology.{u, v} k
  exact (cosetSheaf.mono_map_iff.{u + 1, max u v} (CommAlgCat.fpqcTopology k)
    (i := positiveLoopToLoopPresheaf k K) (i' := positiveLoopToLoopPresheaf k H)
    (isSeparated_cosetPresheaf_positiveLoopToLoopPresheaf k K) _ _).trans
      ⟨fun h R ↦ h (op (op R)), fun h X ↦ h X.unop.unop⟩

/-- The identity homomorphism induces the identity. -/
@[simp]
theorem loopGrassmannianMap_id : loopGrassmannianMap (𝟙 H) = 𝟙 (loopGrassmannian k H) := by
  rw [← cosetSheaf.map_id.{u + 1, max u v} (CommAlgCat.fpqcTopology k)
    (i := positiveLoopToLoopPresheaf k H) fun _ _ ↦ id, loopGrassmannianMap]
  congr 1
  rw [op_id, CategoryTheory.Functor.map_id]
  exact Functor.whiskerLeft_id' _

/-- The induced maps compose, contravariantly in the coordinate Hopf algebras. -/
@[simp]
theorem loopGrassmannianMap_comp (φ : H ⟶ K) (ψ : K ⟶ L) :
    loopGrassmannianMap (φ ≫ ψ) = loopGrassmannianMap ψ ≫ loopGrassmannianMap φ := by
  rw [loopGrassmannianMap, loopGrassmannianMap, loopGrassmannianMap, cosetSheaf.map_comp_map]
  congr 1
  rw [op_comp, CategoryTheory.Functor.map_comp]
  exact Functor.whiskerLeft_comp _ _ _

/-- The trivial homomorphism of affine groups sends every point of the loop Grassmannian to the base
point. Here `H` and `K` live in the universe of `k`, so that the homomorphism factors through the
trivial group with coordinate Hopf algebra `k`. -/
theorem loopGrassmannianMap_unit_comp_counit_app {H K : CommHopfAlgCat.{u} k}
    (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) (z : (loopGrassmannian k K).obj.obj A) :
    (loopGrassmannianMap (H := H) (K := K) (CommHopfAlgCat.ofHom
      ((Bialgebra.unitBialgHom k K).comp (Bialgebra.counitBialgHom k H)))).hom.app A z =
        loopGrassmannianBasePoint k H A := by
  let η : CommHopfAlgCat.of k k ⟶ K := CommHopfAlgCat.ofHom (Bialgebra.unitBialgHom k K)
  let ε : H ⟶ CommHopfAlgCat.of k k := CommHopfAlgCat.ofHom (Bialgebra.counitBialgHom k H)
  rw [CommHopfAlgCat.ofHom_comp, loopGrassmannianMap_comp,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app_apply]
  exact (congrArg _ (eq_loopGrassmannianBasePoint_self k A
    (η.loopGrassmannianMap.hom.app A z))).trans (ε.loopGrassmannianMap_app_basePoint A)

end

end CommHopfAlgCat.Hom
