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
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basic
import Mathlib.RingTheory.Localization.Basic

/-!
# The category of Hodge pairs over a commutative ring

A *Hodge pair* over a commutative ring `k` is a commutative `k`-algebra `A` equipped with a finite
linearly ordered index set `ι`, representing the pair `(A, A^ι)` of an algebra together with a
finite free module modeling a module of differentials. A morphism `(A, A^ι) ⟶ (B, B^κ)` consists
of a `k`-algebra homomorphism `alg : A → B` and an `alg`-semilinear map `mod : A^ι → B^κ`.

Together with the square-zero extension functor `sqZeroExt : (A, A^ι) ↦ A ⊕ A^ι` and the exterior
algebra functor `exteriorAlg : (A, A^ι) ↦ ⋀_A A^ι`, Hodge pairs serve as the test objects through
which Hodge cohomology of functors on test rings is defined. The localization lifting results
(`existsUnique_lift_iff` and its principal-localization specialization `existsUnique_lift_away_iff`)
supply the Zariski and étale localization compatibility for morphisms out of Hodge pairs.

## Main definitions and results

* `TauCeti.CommAlgCat.HodgePair`: the category of pairs `(A, A^ι)` over `k`, with morphisms
  `TauCeti.CommAlgCat.HodgePair.Hom`, projection lemmas (`id_alg`, `id_mod`, `comp_alg`,
  `comp_mod_apply`), and extensionality (`hom_ext`).
* `TauCeti.CommAlgCat.HodgePair.withIndex`: the functor `A ↦ (A, A^ι)` from `CommAlgCat k` to
  `HodgePair k`, with characterizing lemmas (`withIndex_obj_baseAlg`, `withIndex_obj_Index`,
  `withIndex_map_alg`, `withIndex_map_mod_apply`, `withIndex_map_mod_single`).
* `TauCeti.CommAlgCat.HodgePair.sqZeroExt`: the square-zero extension functor `(A, A^ι) ↦ A ⊕ A^ι`,
  with `sqZeroExt_obj` and `sqZeroExt_map_hom_apply`.
* `TauCeti.CommAlgCat.HodgePair.exteriorAlg`: the exterior algebra functor `(A, A^ι) ↦ ⋀_A A^ι`,
  with `exteriorAlg_obj` and `exteriorAlg_map_hom_apply`.
* `TauCeti.CommAlgCat.HodgePair.semilinearMap_mod_ιMulti`,
  `TauCeti.CommAlgCat.HodgePair.semilinearMap_mod_basis`, and
  `TauCeti.CommAlgCat.HodgePair.repr_withIndex_map`: compatibility of the exterior algebra map
  with `ExteriorAlgebra.ιMulti` and the standard wedge-product basis.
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

instance : Category (HodgePair k) where
  Hom := Hom
  id _ := ⟨𝟙 _, LinearMap.id⟩
  comp {X Y Z} f g :=
    letI : RingHomCompTriple (f.alg.hom : X.baseAlg →+* Y.baseAlg)
        (g.alg.hom : Y.baseAlg →+* Z.baseAlg)
        ((f.alg ≫ g.alg).hom : X.baseAlg →+* Z.baseAlg) := ⟨rfl⟩
    ⟨f.alg ≫ g.alg, g.mod ∘ₛₗ f.mod⟩

/-- The algebra component of the identity morphism is the identity. -/
@[simp]
theorem id_alg (X : HodgePair k) : (𝟙 X : X ⟶ X).alg = 𝟙 X.baseAlg := rfl

/-- The semilinear component of the identity morphism is the identity. -/
@[simp]
theorem id_mod (X : HodgePair k) : (𝟙 X : X ⟶ X).mod = LinearMap.id := rfl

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
  map {_ Y} f := _root_.CommAlgCat.ofHom
    { toFun x := inl (f.alg x.fst) + inr (f.mod x.snd)
      map_one' := by apply TrivSqZeroExt.ext <;> simp
      map_mul' x y := by
        apply TrivSqZeroExt.ext
        · simp
        · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_mul, op_smul_eq_smul,
            fst_add, fst_inl, fst_inr, add_zero, map_add, LinearMap.map_smulₛₗ, RingHom.coe_coe]
      map_zero' := by apply TrivSqZeroExt.ext <;> simp
      map_add' x y := by apply TrivSqZeroExt.ext <;> simp
      commutes' r := by apply TrivSqZeroExt.ext <;> simp [Algebra.algebraMap_eq_smul_one] }
  map_id _ := _root_.CommAlgCat.hom_ext <| AlgHom.ext fun x ↦ by
    apply TrivSqZeroExt.ext
    · simp
    · simp only [id_alg, _root_.CommAlgCat.hom_id, AlgHom.coe_id, id_eq, AlgHom.id_toRingHom,
        id_mod, ConcreteCategory.hom_ofHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, snd_add, snd_inl, snd_inr, zero_add]
      exact LinearMap.id_apply (snd x)
  map_comp f g := _root_.CommAlgCat.hom_ext <| AlgHom.ext fun x ↦ by
    apply TrivSqZeroExt.ext
    · simp
    · simpa using comp_mod_apply f g (snd x)

/-- On objects, `sqZeroExt` sends `(A, A^ι)` to `CommAlgCat.sqZeroExt A (ι → A)`. -/
@[simp]
theorem sqZeroExt_obj (X : HodgePair k) :
    sqZeroExt.obj X = _root_.CommAlgCat.sqZeroExt X.baseAlg (X.Index → X.baseAlg) := (rfl)

/-- On morphisms, `sqZeroExt.map f` acts by `f.alg` on the base component and `f.mod` on the
module component. -/
@[simp]
theorem sqZeroExt_map_hom_apply {X Y : HodgePair k} (f : X ⟶ Y)
    (x : TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg)) :
    (sqZeroExt.map f).hom x = inl (f.alg x.fst) + inr (f.mod x.snd) := (rfl)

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
  map_comp {X Y Z} f g := by
    let : RingHomCompTriple (f.alg.hom : X.baseAlg →+* Y.baseAlg)
        (g.alg.hom : Y.baseAlg →+* Z.baseAlg)
        ((f.alg ≫ g.alg).hom : X.baseAlg →+* Z.baseAlg) := ⟨rfl⟩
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

/-- The exterior algebra map of a Hodge pair morphism commutes with `ExteriorAlgebra.ιMulti`. -/
theorem semilinearMap_mod_ιMulti {P Q : HodgePair k} (f : P ⟶ Q) (n : ℕ)
    (v : Fin n → P.Index → P.baseAlg) :
    ExteriorAlgebra.semilinearMap f.mod (ExteriorAlgebra.ιMulti P.baseAlg n v) =
      ExteriorAlgebra.ιMulti Q.baseAlg n (f.mod ∘ v) := by
  simp only [ιMulti_apply, map_list_prod, List.map_ofFn, Function.comp_def, semilinearMap_ι]

/-- A morphism of Hodge pairs sending standard basis vectors along an order embedding `j` maps the
basis wedge form of `s` to the basis wedge form of `s.map j`. -/
theorem semilinearMap_mod_basis {P Q : HodgePair k} (f : P ⟶ Q) (j : P.Index ↪o Q.Index)
    (h_basis : ∀ i : P.Index, f.mod (Pi.single i 1) = Pi.single (j i) 1) (s : Finset P.Index) :
    ExteriorAlgebra.semilinearMap f.mod ((Pi.basisFun P.baseAlg P.Index).ExteriorAlgebra s) =
      (Pi.basisFun Q.baseAlg Q.Index).ExteriorAlgebra (s.map j.toEmbedding) := by
  have h_card : (s.map j.toEmbedding).card = s.card := Finset.card_map _
  have h_enum : (s.orderEmbOfFin rfl).trans j = (s.map j.toEmbedding).orderEmbOfFin h_card :=
    Finset.orderEmbOfFin_unique' h_card (by simp)
  rw [ExteriorAlgebra.basis_apply_ofCard _ rfl, ExteriorAlgebra.basis_apply_ofCard _ h_card,
    semilinearMap_mod_ιMulti]
  congr 1
  ext t
  have h_val : ((s.map j.toEmbedding).orderEmbOfFin h_card) t = j ((s.orderEmbOfFin rfl) t) := by
    rw [← h_enum, RelEmbedding.trans_apply]
  simp only [Function.comp_apply, Pi.basisFun_apply, h_basis,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, Set.powersetCard.ofCard, h_val]

/-- Under `(withIndex ι).map f`, the coordinate of a form in the exterior algebra basis transforms
by applying `f`. -/
theorem repr_withIndex_map {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B : _root_.CommAlgCat.{u} k} (f : A ⟶ B)
    (x : ExteriorAlgebra A (ι → A)) (s : Finset ι) :
    (Pi.basisFun B ι).ExteriorAlgebra.repr
        (ExteriorAlgebra.semilinearMap ((withIndex ι).map f).mod x) s =
      f ((Pi.basisFun A ι).ExteriorAlgebra.repr x s) := by
  have h_form (t : Finset ι) :
      ExteriorAlgebra.semilinearMap ((withIndex ι).map f).mod
          ((Pi.basisFun A ι).ExteriorAlgebra t) =
        (Pi.basisFun B ι).ExteriorAlgebra t :=
    (semilinearMap_mod_basis ((withIndex ι).map f) (RelEmbedding.refl _)
      (withIndex_map_mod_single f) t).trans (congrArg _ Finset.map_refl)
  have h_sum : ExteriorAlgebra.semilinearMap ((withIndex ι).map f).mod x =
      ∑ t : Finset ι, f ((Pi.basisFun A ι).ExteriorAlgebra.repr x t) •
        (Pi.basisFun B ι).ExteriorAlgebra t := by
    conv_lhs => rw [← (Pi.basisFun A ι).ExteriorAlgebra.sum_repr x]
    exact (map_sum (ExteriorAlgebra.semilinearMap ((withIndex ι).map f).mod) _ _).trans <|
      Finset.sum_congr rfl fun t _ ↦
        (ExteriorAlgebra.semilinearMap_smul ((withIndex ι).map f).mod
          ((Pi.basisFun A ι).ExteriorAlgebra.repr x t)
          ((Pi.basisFun A ι).ExteriorAlgebra t)).trans (congrArg (_ • ·) (h_form t))
  rw [h_sum]
  exact congrFun ((Pi.basisFun B ι).ExteriorAlgebra.repr_sum_self _) s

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
      ∑ i : ι, LinearMap.toSpanSingleton Z.baseAlg _ (φ.mod (Pi.single i 1)) ∘ₛₗ
        (liftAlg.hom : B →+* Z.baseAlg).toSemilinearMap ∘ₛₗ LinearMap.proj i
    have h_liftMod (i : ι) : liftMod (Pi.single i 1) = φ.mod (Pi.single i 1) := by
      simp [liftMod, Pi.single_apply]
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
