/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.Localization.Defs
public import TauCeti.Algebra.Category.CommAlgCat.TrivSqZeroExt
public import TauCeti.Algebra.Category.ModuleCat.Basic
public import TauCeti.Algebra.TrivSqZeroExt.Semilinear
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basic
import Mathlib.RingTheory.Localization.Basic
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basis

/-!
# The category of Hodge pairs over a commutative ring

A *Hodge pair* over a commutative ring `k` is a commutative `k`-algebra `A` equipped with a finite
linearly ordered index set `ι`, representing the pair `(A, A^ι)` of an algebra together with a
finite free module modeling a module of differentials. A morphism `(A, A^ι) ⟶ (B, B^κ)` consists
of a `k`-algebra homomorphism `alg : A → B` and an `alg`-semilinear map `mod : A^ι → B^κ`.

Hodge pairs are the test objects for defining Hodge cohomology of functors on test rings; this
file provides the square-zero extension functor `sqZeroExt : (A, A^ι) ↦ A ⊕ A^ι` and the exterior
algebra functor `exteriorAlg : (A, A^ι) ↦ ⋀_A A^ι` that such a definition evaluates on. The
localization lifting results (`existsUnique_lift_iff` and its principal-localization
specialization `existsUnique_lift_away_iff`) establish the universal property of morphisms out of
Hodge pairs along submonoid and principal localizations.

## Main definitions and results

* `TauCeti.CommAlgCat.HodgePair`: the category of pairs `(A, A^ι)` over `k`, with morphisms
  `TauCeti.CommAlgCat.HodgePair.Hom`, projection lemmas (`id_alg`, `id_mod`, `id_mod_apply`,
  `comp_alg`, `comp_mod_apply`), and extensionality (`hom_ext`).
* `TauCeti.CommAlgCat.HodgePair.withIndex`: the functor `A ↦ (A, A^ι)` from `CommAlgCat k` to
  `HodgePair k`, with characterizing lemmas (`withIndex_obj_baseAlg`, `withIndex_obj_Index`,
  `withIndex_map_alg`, `withIndex_map_mod_apply`, `withIndex_map_mod_single`).
* `TauCeti.CommAlgCat.HodgePair.sqZeroExt`: the square-zero extension functor `(A, A^ι) ↦ A ⊕ A^ι`,
  with `sqZeroExt_obj`, `sqZeroExt_map_hom_apply`, its components
  (`fst_sqZeroExt_map_hom_apply`, `snd_sqZeroExt_map_hom_apply`) and `sqZeroExt_map_hom_inl`.
* `TauCeti.CommAlgCat.HodgePair.exteriorAlg`: the exterior algebra functor `(A, A^ι) ↦ ⋀_A A^ι`,
  with `exteriorAlg_obj` and `exteriorAlg_map_hom_apply`.
* `TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp` (`exteriorAddCommGrp_map_apply`,
  `exteriorAddCommGrp_map_apply_eq_self`, `exteriorAddCommGrp_map_det_smul_ιMulti`,
  `exteriorAddCommGrp_map_scaleEnd_app`) and
  `TauCeti.CommAlgCat.HodgePair.scaleEnd` (`scaleEnd_app_alg`, `scaleEnd_app_mod_apply`):
  the `AddCommGrpCat`-valued exterior-algebra coefficient functor (an abbreviation for
  `Functor.moduleCoeff`) and the module-scaling endomorphism `(A, A^ι) ↦ (id_A, m ↦ t • m)` on
  `HodgePair k`.
* `TauCeti.CommAlgCat.HodgePair.scaleEnd_one` and `TauCeti.CommAlgCat.HodgePair.scaleEnd_mul`:
  the scalings form an action of the multiplicative monoid of `k`.
* `TauCeti.CommAlgCat.HodgePair.exteriorAction`: the action of `k` on `exteriorAddCommGrp`.
* `TauCeti.CommAlgCat.HodgePair.semilinearMap_mod_basis` and
  `TauCeti.CommAlgCat.HodgePair.repr_withIndex_map`: compatibility of the exterior algebra map
  with the standard wedge-product basis.
* `TauCeti.CommAlgCat.HodgePair.existsUnique_lift_iff` and
  `TauCeti.CommAlgCat.HodgePair.existsUnique_lift_away_iff`: universal property of localization on
  Hodge pairs—morphisms out of `(B, B^ι)` for a localization `A → B` at a submonoid `M` (or at the
  powers of `g`) correspond uniquely to morphisms out of `(A, A^ι)` whose algebra map sends `M`
  (respectively `g`) to units.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), files `src/Lib/General/Geometry/EtaleCharts.lean`
(`New.Variety.HodgeTest`) and `src/Lib/Cohomology/Hodge/Site.lean`
(`New.Variety.HodgeTest.withIndex`, `New.Variety.HodgeTest.sqZeroExt`, `New.Variety.exteriorAlg`,
`New.Variety.exteriorMap_formBasis`, `New.Variety.HodgeTest.repr_withIndex_map`,
`New.Variety.HodgeTest.existsUnique_lift_away`).
-/

public section

open CategoryTheory ExteriorAlgebra TrivSqZeroExt

universe u

namespace TauCeti.CommAlgCat

/-- A Hodge pair over `k`: a commutative `k`-algebra `A` together with a finite linearly ordered
index set `ι`, standing for the pair `(A, A^ι)`. -/
structure HodgePair (k : Type u) [CommRing k] where
  /-- The underlying commutative `k`-algebra. -/
  baseAlg : _root_.CommAlgCat.{u} k
  /-- The finite ordered index set of the free module `baseAlg^Index`. -/
  Index : Type u
  [fintypeIndex : Fintype Index]
  [linearOrderIndex : LinearOrder Index]

attribute [instance] HodgePair.fintypeIndex HodgePair.linearOrderIndex

namespace HodgePair

variable {k : Type u} [CommRing k]

/-- A morphism of Hodge pairs `(A, A^ι) ⟶ (B, B^κ)` consists of a `k`-algebra map `alg : A ⟶ B`
and an `alg`-semilinear map `mod : A^ι → B^κ`. -/
structure Hom (X Y : HodgePair k) where
  /-- The morphism on underlying `k`-algebras. -/
  alg : X.baseAlg ⟶ Y.baseAlg
  /-- The `alg`-semilinear map on free modules. -/
  mod : (X.Index → X.baseAlg) →ₛₗ[(alg.hom : X.baseAlg →+* Y.baseAlg)] (Y.Index → Y.baseAlg)

/-- The algebra components of composable Hodge-pair morphisms satisfy `RingHomCompTriple`. -/
instance instRingHomCompTripleComp {X Y Z : HodgePair k} (f : Hom X Y) (g : Hom Y Z) :
    RingHomCompTriple (f.alg.hom : X.baseAlg →+* Y.baseAlg)
      (g.alg.hom : Y.baseAlg →+* Z.baseAlg)
      ((f.alg ≫ g.alg).hom : X.baseAlg →+* Z.baseAlg) := ⟨rfl⟩

instance : Category (HodgePair k) where
  Hom := Hom
  id _ := ⟨𝟙 _, LinearMap.id⟩
  comp f g := ⟨f.alg ≫ g.alg, g.mod ∘ₛₗ f.mod⟩

/-- The algebra component of the identity morphism is the identity. -/
@[simp]
theorem id_alg (X : HodgePair k) : (𝟙 X : X ⟶ X).alg = 𝟙 X.baseAlg := rfl

/-- The semilinear component of the identity morphism is the identity. -/
@[simp]
theorem id_mod (X : HodgePair k) : (𝟙 X : X ⟶ X).mod = LinearMap.id := rfl

/-- The semilinear component of the identity morphism acts as the identity. -/
theorem id_mod_apply (X : HodgePair k) (x : X.Index → X.baseAlg) :
    (𝟙 X : X ⟶ X).mod x = x := rfl

/-- The algebra component of a composition is the composition of algebra components. -/
@[simp]
theorem comp_alg {X Y Z : HodgePair k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).alg = f.alg ≫ g.alg := rfl

/-- The semilinear component of a composition acts as the composition of semilinear components. -/
@[simp]
theorem comp_mod_apply {X Y Z : HodgePair k} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X.Index → X.baseAlg) : (f ≫ g).mod x = g.mod (f.mod x) := rfl

/-- Two morphisms of Hodge pairs agree if their algebra maps agree and their semilinear maps agree
on the standard basis vectors. -/
@[ext]
theorem hom_ext {P Q : HodgePair k} {f g : P ⟶ Q} (h_ring : f.alg = g.alg)
    (h_basis : ∀ i : P.Index, f.mod (Pi.single i 1) = g.mod (Pi.single i 1)) : f = g := by
  cases f with
  | mk a m =>
    cases g with
    | mk a' m' =>
      dsimp at h_ring h_basis
      subst h_ring
      congr 1
      exact (Pi.basisFun P.baseAlg P.Index).ext fun i ↦ by simpa using h_basis i

/-- The functor `A ↦ (A, A^ι)` from `CommAlgCat k` to `HodgePair k`, acting coordinatewise on
`A^ι`. -/
@[expose] def withIndex (ι : Type u) [Fintype ι] [LinearOrder ι] :
    _root_.CommAlgCat.{u} k ⥤ HodgePair k where
  obj A := ⟨A, ι⟩
  map a :=
    ⟨a,
      { toFun x := a ∘ x
        map_add' x y := by ext i; simp
        map_smul' r x := by ext i; simp }⟩

/-- The underlying algebra of `(withIndex ι).obj A` is `A`. -/
@[simp]
theorem withIndex_obj_baseAlg (ι : Type u) [Fintype ι] [LinearOrder ι]
    (A : _root_.CommAlgCat.{u} k) : ((withIndex ι).obj A).baseAlg = A := (rfl)

/-- The index set of `(withIndex ι).obj A` is `ι`. -/
@[simp]
theorem withIndex_obj_Index (ι : Type u) [Fintype ι] [LinearOrder ι]
    (A : _root_.CommAlgCat.{u} k) : ((withIndex ι).obj A).Index = ι := (rfl)

/-- The algebra component of `(withIndex ι).map f` is `f`. -/
@[simp]
theorem withIndex_map_alg {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B : _root_.CommAlgCat.{u} k} (f : A ⟶ B) :
    ((withIndex ι).map f).alg = f := (rfl)

/-- The semilinear component of `(withIndex ι).map f` acts by postcomposition with `f`. -/
@[simp]
theorem withIndex_map_mod_apply {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B : _root_.CommAlgCat.{u} k} (f : A ⟶ B) (x : ι → A) :
    ((withIndex ι).map f).mod x = f ∘ x := (rfl)

/-- The semilinear component of `(withIndex ι).map f` fixes the standard basis vectors. -/
@[simp]
theorem withIndex_map_mod_single {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B : _root_.CommAlgCat.{u} k} (f : A ⟶ B) (i : ι) :
    ((withIndex ι).map f).mod (Pi.single i 1) = Pi.single i 1 :=
  (Pi.single_op (fun _ ↦ f) (fun _ ↦ map_zero f.hom) i 1).symm.trans
    (congrArg (Pi.single i) (map_one f.hom))

/-- The functor `(A, A^ι) ↦ A ⊕ A^ι` taking a Hodge pair to its trivial square-zero extension. -/
@[expose] def sqZeroExt : HodgePair k ⥤ _root_.CommAlgCat.{u} k where
  obj X := _root_.CommAlgCat.sqZeroExt X.baseAlg (X.Index → X.baseAlg)
  map f := _root_.CommAlgCat.ofHom (f.alg.hom.trivSqZeroExtMapAlgHom f.mod)
  -- Intended definitional equalities: `(𝟙 X).alg.hom = AlgHom.id`, `(𝟙 X).mod = LinearMap.id`,
  -- `(f ≫ g).alg.hom = g.alg.hom.comp f.alg.hom`, and `(f ≫ g).mod = g.mod.comp f.mod`.
  map_id _ := _root_.CommAlgCat.hom_ext (AlgHom.trivSqZeroExtMapAlgHom_id (k := k))
  map_comp f g := _root_.CommAlgCat.hom_ext
    (AlgHom.trivSqZeroExtMapAlgHom_comp f.alg.hom g.alg.hom g.mod f.mod)

/-- On objects, `sqZeroExt` sends `(A, A^ι)` to `CommAlgCat.sqZeroExt A (ι → A)`. -/
@[simp]
theorem sqZeroExt_obj (X : HodgePair k) :
    sqZeroExt.obj X = _root_.CommAlgCat.sqZeroExt X.baseAlg (X.Index → X.baseAlg) := (rfl)

/-- On morphisms, `sqZeroExt.map f` acts by `f.alg` on the base component and `f.mod` on the
module component. -/
@[simp]
theorem sqZeroExt_map_hom_apply {X Y : HodgePair k} (f : X ⟶ Y)
    (x : TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg)) :
    (sqZeroExt.map f).hom x = inl (f.alg x.fst) + inr (f.mod x.snd) :=
  AlgHom.trivSqZeroExtMapAlgHom_apply f.alg.hom f.mod x

/-- The component in `B` of the image of `z ∈ A ⊕ A^ι` under a map of Hodge pairs. -/
theorem fst_sqZeroExt_map_hom_apply {X Y : HodgePair k} (g : X ⟶ Y)
    (z : TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg)) :
    ((sqZeroExt.map g).hom z).fst = g.alg z.fst :=
  AlgHom.fst_trivSqZeroExtMapAlgHom g.alg.hom g.mod z

/-- The component in `B^κ` of the image of `z ∈ A ⊕ A^ι` under a map of Hodge pairs. -/
theorem snd_sqZeroExt_map_hom_apply {X Y : HodgePair k} (g : X ⟶ Y)
    (z : TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg)) :
    ((sqZeroExt.map g).hom z).snd = g.mod z.snd :=
  AlgHom.snd_trivSqZeroExtMapAlgHom g.alg.hom g.mod z

/-- A map of Hodge pairs sends `inl a ∈ A ⊕ A^ι` to `inl (g a)`. -/
theorem sqZeroExt_map_hom_inl {X Y : HodgePair k} (g : X ⟶ Y) (a : X.baseAlg) :
    (sqZeroExt.map g).hom (inl a) = inl (g.alg a) :=
  -- `(sqZeroExt.map g).hom` is `g.alg.hom.trivSqZeroExtMapAlgHom g.mod`, and `inlAlgHom` is `inl`.
  AlgHom.congr_fun (AlgHom.trivSqZeroExtMapAlgHom_comp_inlAlgHom g.alg.hom g.mod) a

/-- The functor `(A, A^ι) ↦ ⋀_A A^ι` taking a Hodge pair to its exterior algebra as a `k`-algebra.
-/
@[expose] noncomputable def exteriorAlg : HodgePair k ⥤ AlgCat.{u} k where
  obj X := AlgCat.of k (ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))
  map f := AlgCat.ofHom <|
    AlgHom.mk' (ExteriorAlgebra.semilinearMap f.mod) fun r x ↦ by
      simpa only [algebraMap_smul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] using
        ExteriorAlgebra.semilinearMap_smul f.mod (algebraMap k _ r) x
  map_id _ := by
    ext x
    exact DFunLike.congr_fun ExteriorAlgebra.semilinearMap_id x
  map_comp f g := by
    have := instRingHomCompTripleComp f g
    ext x
    exact ExteriorAlgebra.semilinearMap_comp_apply g.mod f.mod x

/-- On objects, `exteriorAlg` sends `(A, A^ι)` to the exterior algebra `⋀_A A^ι`. -/
@[simp]
theorem exteriorAlg_obj (X : HodgePair k) :
    exteriorAlg.obj X = AlgCat.of k (ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) := (rfl)

/-- On morphisms, `exteriorAlg.map f` acts as `ExteriorAlgebra.semilinearMap f.mod`. -/
@[simp]
theorem exteriorAlg_map_hom_apply {X Y : HodgePair k} (f : X ⟶ Y)
    (x : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) :
    (exteriorAlg.map f).hom x = ExteriorAlgebra.semilinearMap f.mod x := (rfl)

/-- The exterior-algebra coefficient functor on `HodgePair k`, valued in `AddCommGrpCat`. -/
noncomputable abbrev exteriorAddCommGrp : HodgePair.{u} k ⥤ AddCommGrpCat.{u} :=
  Functor.moduleCoeff (exteriorAlg ⋙ forget₂ (AlgCat.{u} k) (ModuleCat.{u} k))

/-- The action of `k` on the exterior-algebra coefficients `(A, A^ι) ↦ ⋀_A A^ι` by scalar
multiplication. -/
noncomputable abbrev exteriorAction : k →+* End (exteriorAddCommGrp (k := k)) :=
  Functor.moduleScalarAction (exteriorAlg ⋙ forget₂ (AlgCat.{u} k) (ModuleCat.{u} k))

/-- On morphisms, `exteriorAddCommGrp.map f` acts as `ExteriorAlgebra.semilinearMap f.mod`. -/
theorem exteriorAddCommGrp_map_apply {X Y : HodgePair.{u} k} (f : X ⟶ Y)
    (x : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) :
    exteriorAddCommGrp.map f x = ExteriorAlgebra.semilinearMap f.mod x :=
  (rfl)

/-- If a morphism of Hodge pairs on the same underlying ring and index set acts as the identity on
both components, then `exteriorAddCommGrp.map` acts as the identity. -/
theorem exteriorAddCommGrp_map_apply_eq_self {R : Type u} [CommRing R]
    {alg₁ alg₂ : Algebra k R} {ι : Type u} [Fintype ι] [LinearOrder ι]
    (φ : ({ baseAlg := @_root_.CommAlgCat.of k _ R _ alg₁, Index := ι } : HodgePair.{u} k) ⟶
      { baseAlg := @_root_.CommAlgCat.of k _ R _ alg₂, Index := ι })
    (halg : ∀ a : R, φ.alg.hom a = a) (hmod : ∀ v : ι → R, φ.mod v = v)
    (x : ExteriorAlgebra R (ι → R)) :
    exteriorAddCommGrp.map φ x = x := by
  rw [exteriorAddCommGrp_map_apply]
  have h : ExteriorAlgebra.semilinearMap φ.mod = RingHom.id _ :=
    ExteriorAlgebra.ringHom_ext
      (fun r ↦ (ExteriorAlgebra.semilinearMap_algebraMap _ r).trans (congrArg _ (halg r)))
      (fun v ↦ (ExteriorAlgebra.semilinearMap_ι _ v).trans (congrArg _ (hmod v)))
  exact RingHom.congr_fun h x

/-- A map `f` of Hodge pairs carries `det(l) · (v_1)_ι ∧ ⋯ ∧ (v_d)_ι`, the determinant taken on
the components in `A` of the matrix `l` and the exterior product on the components in `A^ι` of the
tuple `v`, to the same expression in the images of `l` and `v` under `f`. -/
lemma exteriorAddCommGrp_map_det_smul_ιMulti {X Y : HodgePair.{u} k} (f : X ⟶ Y) {d : ℕ}
    (l : Fin d → Fin d → TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg))
    (v : Fin d → TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg)) :
    exteriorAddCommGrp.map f (Matrix.det (fun i j ↦ (l i j).fst) •
        ExteriorAlgebra.ιMulti X.baseAlg d (fun j ↦ (v j).snd) :
          ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) =
      (Matrix.det (fun i j ↦ ((sqZeroExt.map f).hom (l i j)).fst) •
        ExteriorAlgebra.ιMulti Y.baseAlg d (fun j ↦ ((sqZeroExt.map f).hom (v j)).snd) :
          ExteriorAlgebra Y.baseAlg (Y.Index → Y.baseAlg)) := by
  rw [exteriorAddCommGrp_map_apply, ExteriorAlgebra.semilinearMap_smul,
    ExteriorAlgebra.semilinearMap_ιMulti]
  refine congrArg₂ (· • ·) ((AlgHom.map_det _ _).trans (congrArg Matrix.det ?_))
    (congrArg _ (funext fun j ↦ (snd_sqZeroExt_map_hom_apply f _).symm))
  ext i j
  exact (fst_sqZeroExt_map_hom_apply f _).symm

/-- Module scaling `(A, M) ↦ (id_A, m ↦ t • m)` as an endomorphism of the identity functor on
`HodgePair k`. -/
noncomputable def scaleEnd (t : k) : 𝟭 (HodgePair.{u} k) ⟶ 𝟭 (HodgePair.{u} k) where
  app X :=
    { alg := 𝟙 X.baseAlg
      mod := algebraMap k X.baseAlg t •
        (LinearMap.id : (X.Index → X.baseAlg) →ₗ[X.baseAlg] (X.Index → X.baseAlg)) }
  naturality {X Y} f := by
    apply hom_ext
    · simp
    · intro i
      rw [comp_mod_apply, comp_mod_apply]
      calc
        algebraMap k Y.baseAlg t • f.mod (Pi.single i 1)
          = f.alg.hom (algebraMap k X.baseAlg t) • f.mod (Pi.single i 1) := by
              rw [AlgHom.commutes]
        _ = f.mod (algebraMap k X.baseAlg t • Pi.single i 1) :=
              (f.mod.map_smulₛₗ (algebraMap k X.baseAlg t) (Pi.single i 1)).symm

/-- The algebra component of `(scaleEnd t).app X` is the identity. -/
@[simp]
theorem scaleEnd_app_alg (t : k) (X : HodgePair.{u} k) :
    ((scaleEnd t).app X).alg = 𝟙 X.baseAlg :=
  (rfl)

/-- The module component of `(scaleEnd t).app X` scales by `algebraMap k X.baseAlg t`. -/
theorem scaleEnd_app_mod_apply (t : k) (X : HodgePair.{u} k) (x : X.Index → X.baseAlg) :
    ((scaleEnd t).app X).mod x = algebraMap k X.baseAlg t • x :=
  (rfl)

/-- On `exteriorAddCommGrp`, `(scaleEnd t).app X` acts as `ExteriorAlgebra.map` of scalar
multiplication by `algebraMap k X.baseAlg t`. -/
theorem exteriorAddCommGrp_map_scaleEnd_app (t : k) (X : HodgePair.{u} k)
    (x : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) :
    exteriorAddCommGrp.map ((scaleEnd t).app X) x =
      ExteriorAlgebra.map
        (algebraMap k X.baseAlg t •
          (LinearMap.id : (X.Index → X.baseAlg) →ₗ[X.baseAlg] (X.Index → X.baseAlg))) x := by
  rw [exteriorAddCommGrp_map_apply]
  -- `((scaleEnd t).app X).mod` is, by definition of `scaleEnd`, the `X.baseAlg`-linear map
  -- `algebraMap k X.baseAlg t • LinearMap.id`, semilinear over `𝟙 X.baseAlg = RingHom.id`; it
  -- cannot be rewritten to that form because the two sides have different semilinear types.
  exact DFunLike.congr_fun
    (ExteriorAlgebra.semilinearMap_linearMap
      (algebraMap k X.baseAlg t •
        (LinearMap.id : (X.Index → X.baseAlg) →ₗ[X.baseAlg] (X.Index → X.baseAlg)))) x

/-- Scaling by `1` is the identity. -/
@[simp]
theorem scaleEnd_one : scaleEnd (1 : k) = 𝟙 (𝟭 (HodgePair.{u} k)) := by
  ext X : 2
  refine hom_ext rfl fun i ↦ ?_
  -- `simp` does not see through `(𝟭 _).obj X`, so the module component is rewritten directly.
  rw [scaleEnd_app_mod_apply, map_one, one_smul, NatTrans.id_app, id_mod_apply]

/-- Scaling by `s * t` is scaling by `t`, then by `s`. -/
theorem scaleEnd_mul (s t : k) :
    scaleEnd (s * t) = scaleEnd t ≫ (scaleEnd s : 𝟭 (HodgePair.{u} k) ⟶ _) := by
  ext X : 2
  refine hom_ext (by simp) fun i ↦ ?_
  -- `simp` does not see through `(𝟭 _).obj X`, so the module component is rewritten directly.
  rw [NatTrans.comp_app, comp_mod_apply, scaleEnd_app_mod_apply, scaleEnd_app_mod_apply,
    scaleEnd_app_mod_apply, map_mul, mul_smul]

/-- A morphism of Hodge pairs sending standard basis vectors along an order embedding `j` maps the
basis wedge form of `s` to the basis wedge form of `s.map j`. -/
theorem semilinearMap_mod_basis {P Q : HodgePair k} (f : P ⟶ Q) (j : P.Index ↪o Q.Index)
    (h_basis : ∀ i : P.Index, f.mod (Pi.single i 1) = Pi.single (j i) 1) (s : Finset P.Index) :
    ExteriorAlgebra.semilinearMap f.mod ((Pi.basisFun P.baseAlg P.Index).ExteriorAlgebra s) =
      (Pi.basisFun Q.baseAlg Q.Index).ExteriorAlgebra (s.map j.toEmbedding) :=
  ExteriorAlgebra.semilinearMap_basis f.mod (Pi.basisFun P.baseAlg P.Index)
    (Pi.basisFun Q.baseAlg Q.Index) j (by simpa only [Pi.basisFun_apply] using h_basis) s

/-- Under `(withIndex ι).map f`, the coordinate of a form in the exterior algebra basis transforms
by applying `f`. -/
@[simp]
theorem repr_withIndex_map {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B : _root_.CommAlgCat.{u} k} (f : A ⟶ B)
    (x : ExteriorAlgebra A (ι → A)) (s : Finset ι) :
    (Pi.basisFun B ι).ExteriorAlgebra.repr
        (ExteriorAlgebra.semilinearMap ((withIndex ι).map f).mod x) s =
      f ((Pi.basisFun A ι).ExteriorAlgebra.repr x s) :=
  ExteriorAlgebra.repr_semilinearMap_apply ((withIndex ι).map f).mod
    (Pi.basisFun A ι) (Pi.basisFun B ι)
    (fun i ↦ (congrArg ((withIndex ι).map f).mod (Pi.basisFun_apply A ι i)).trans
      ((withIndex_map_mod_single f i).trans (Pi.basisFun_apply B ι i).symm)) x s

/-- For a localization `f : A ⟶ B` at a submonoid `M : Submonoid A`, a morphism `(A, A^ι) ⟶ Z`
factors (necessarily uniquely) through `(withIndex ι).map f` iff its algebra map sends every
element of `M` to a unit. -/
theorem existsUnique_lift_iff {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B : _root_.CommAlgCat.{u} k} (f : A ⟶ B) {M : Submonoid A}
    (h_loc : M.IsLocalizationMap f.hom.toRingHom)
    {Z : HodgePair k} (φ : (withIndex ι).obj A ⟶ Z) :
    (∃! y : (withIndex ι).obj B ⟶ Z, (withIndex ι).map f ≫ y = φ) ↔
      ∀ m : M, IsUnit (φ.alg (m : A)) := by
  let : Algebra A B := f.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun r ↦ (f.hom.commutes r).symm
  have : IsLocalization M B := ⟨h_loc⟩
  constructor
  · rintro ⟨y, rfl, -⟩ m
    exact (IsLocalization.map_units B m).map y.alg.hom
  · intro hm
    let liftAlg : B ⟶ Z.baseAlg :=
      _root_.CommAlgCat.ofHom
        (IsLocalization.liftAlgHom (A := k) (M := M) (S := B)
          (f := (φ.alg.hom : A →ₐ[k] Z.baseAlg)) hm)
    let liftMod : (ι → B) →ₛₗ[(liftAlg.hom : B →+* Z.baseAlg)] (Z.Index → Z.baseAlg) :=
      ((Pi.basisFun B ι).semilinearMapEquivFun Z.baseAlg liftAlg.hom.toRingHom).symm
        (fun i ↦ φ.mod (Pi.single i 1))
    have h_liftMod (i : ι) : liftMod (Pi.single i 1) = φ.mod (Pi.single i 1) := by
      rw [← Pi.basisFun_apply B ι i]
      exact (Pi.basisFun B ι).semilinearMapEquivFun_symm_apply_basis Z.baseAlg
        liftAlg.hom.toRingHom (fun j ↦ φ.mod (Pi.single j 1)) i
    have h_liftEq (x : A) : (f ≫ liftAlg) x = φ.alg x :=
      IsLocalization.lift_eq (M := M) (S := B) (g := (φ.alg.hom.toRingHom : A →+* Z.baseAlg)) hm x
    refine ⟨⟨liftAlg, liftMod⟩, hom_ext (_root_.CommAlgCat.hom_ext (AlgHom.ext h_liftEq))
      fun i ↦ ?_, fun y hy ↦ hom_ext ?_ fun i ↦ ?_⟩
    · exact (comp_mod_apply ((withIndex ι).map f) ⟨liftAlg, liftMod⟩ (Pi.single i 1)).trans <|
        (congrArg liftMod (withIndex_map_mod_single f i)).trans (h_liftMod i)
    · have h_fst : f ≫ y.alg = φ.alg := congrArg Hom.alg hy
      have h_alg : (y.alg.hom : B →ₐ[k] Z.baseAlg) = liftAlg.hom :=
        IsLocalization.algHom_ext (R := k) (L := B) M
          (AlgHom.ext fun x ↦
            (congrArg (fun u : A ⟶ Z.baseAlg ↦ u x) h_fst).trans (h_liftEq x).symm)
      exact _root_.CommAlgCat.hom_ext h_alg
    · have h_snd := congrArg (fun h : (withIndex ι).obj A ⟶ Z ↦ h.mod (Pi.single i 1)) hy
      exact (congrArg y.mod (withIndex_map_mod_single f i)).symm.trans <|
        (comp_mod_apply ((withIndex ι).map f) y (Pi.single i 1)).symm.trans <|
        h_snd.trans (h_liftMod i).symm

/-- For a localization `f : A ⟶ B` at the powers of `g : A`, a morphism `(A, A^ι) ⟶ Z` factors
(necessarily uniquely) through `(withIndex ι).map f` iff its algebra map sends `g` to a unit. -/
theorem existsUnique_lift_away_iff {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B : _root_.CommAlgCat.{u} k} (f : A ⟶ B) (g : A)
    (h_loc : (Submonoid.powers g).IsLocalizationMap f.hom.toRingHom)
    {Z : HodgePair k} (φ : (withIndex ι).obj A ⟶ Z) :
    (∃! y : (withIndex ι).obj B ⟶ Z, (withIndex ι).map f ≫ y = φ) ↔ IsUnit (φ.alg g) := by
  rw [existsUnique_lift_iff f h_loc φ]
  constructor
  · intro h
    exact h ⟨g, Submonoid.mem_powers g⟩
  · rintro hg ⟨x, n, rfl⟩
    exact (map_pow (φ.alg.hom : A →ₐ[k] Z.baseAlg) g n).symm ▸ hg.pow n

end HodgePair

end TauCeti.CommAlgCat
