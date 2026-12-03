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
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.Algebra.Category.CommAlgCat.TrivSqZeroExt

/-!
# The category of Hodge pairs over a commutative ring

A *Hodge pair* over a commutative ring `k` is a commutative `k`-algebra `A` equipped with a finite
linearly ordered index set `ι`, representing the pair `(A, A^ι)` of an algebra and a finite free
module. A morphism `(A, A^ι) ⟶ (B, B^κ)` consists of a `k`-algebra homomorphism `alg : A → B` and
an `alg`-semilinear map `mod : A^ι → B^κ`.

## Main definitions and results

* `CommAlgCat.HodgePair`: the category of pairs `(A, A^ι)` over `k`, with morphisms
  `CommAlgCat.HodgePair.Hom`, projection lemmas (`id_alg`, `id_mod`, `comp_alg`, `comp_mod_apply`),
  and extensionality (`hom_ext`).
* `CommAlgCat.HodgePair.withIndex`: the functor `A ↦ (A, A^ι)` from `CommAlgCat k` to `HodgePair k`,
  with `withIndex_map_mod_single`.
* `CommAlgCat.HodgePair.sqZeroExt`: the square-zero extension functor `(A, A^ι) ↦ A ⊕ A^ι`.
* `CommAlgCat.HodgePair.exteriorAlg`: the exterior algebra functor `(A, A^ι) ↦ ⋀_A A^ι`.
* `CommAlgCat.HodgePair.exteriorMap_basis` and `CommAlgCat.HodgePair.repr_withIndex_map`:
  compatibility of the exterior algebra functor with the standard wedge-product basis.
* `CommAlgCat.HodgePair.existsUnique_lift_away_iff`: universal property of principal localization
  on Hodge pairs—morphisms out of `(B, B^ι)` for a localization `A → B` at `g` correspond uniquely
  to morphisms out of `(A, A^ι)` whose algebra map sends `g` to a unit.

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

namespace CommAlgCat

/-- A Hodge pair over `k`: a commutative `k`-algebra `A` together with a finite linearly ordered
index set `ι`, standing for the pair `(A, A^ι)`. -/
structure HodgePair (k : Type u) [CommRing k] where
  /-- The underlying commutative `k`-algebra. -/
  baseAlg : CommAlgCat.{u} k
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
  comp f g :=
    ⟨f.alg ≫ g.alg,
      { toFun x := g.mod (f.mod x)
        map_add' x y := by simp
        map_smul' r x := by simp [LinearMap.map_smulₛₗ] }⟩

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
abbrev withIndex (ι : Type u) [Fintype ι] [LinearOrder ι] : CommAlgCat.{u} k ⥤ HodgePair k where
  obj A := ⟨A, ι⟩
  map a :=
    ⟨a,
      { toFun x := a ∘ x
        map_add' x y := by ext i; simp
        map_smul' r x := by ext i; simp }⟩

/-- The semilinear component of `(withIndex ι).map f` fixes the standard basis vectors. -/
theorem withIndex_map_mod_single {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B : CommAlgCat.{u} k} (f : A ⟶ B) (i : ι) :
    ((withIndex ι).map f).mod (Pi.single i 1) = Pi.single i 1 :=
  (Pi.single_op (fun _ ↦ f) (fun _ ↦ map_zero f.hom) i 1).symm.trans
    (congrArg (Pi.single i) (map_one f.hom))

/-- The functor `(A, A^ι) ↦ A ⊕ A^ι` taking a Hodge pair to its trivial square-zero extension. -/
def sqZeroExt : HodgePair k ⥤ CommAlgCat.{u} k where
  obj X := CommAlgCat.sqZeroExt X.baseAlg (X.Index → X.baseAlg)
  map {_ Y} f := CommAlgCat.ofHom
    { toFun x := inl (f.alg x.fst) + inr (f.mod x.snd)
      map_one' := by apply TrivSqZeroExt.ext <;> simp
      map_mul' x y := by
        apply TrivSqZeroExt.ext
        · simp
        · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_mul, op_smul_eq_smul,
            fst_add, fst_inl, fst_inr, add_zero]
          rw [map_add f.mod, f.mod.map_smulₛₗ, f.mod.map_smulₛₗ]
          rfl
      map_zero' := by apply TrivSqZeroExt.ext <;> simp
      map_add' x y := by apply TrivSqZeroExt.ext <;> simp
      commutes' r := by apply TrivSqZeroExt.ext <;> simp [Algebra.algebraMap_eq_smul_one] }
  map_id _ := CommAlgCat.hom_ext <| AlgHom.ext fun x ↦ by
    apply TrivSqZeroExt.ext
    · simp
    · simp; rfl
  map_comp _ _ := CommAlgCat.hom_ext <| AlgHom.ext fun x ↦ by
    apply TrivSqZeroExt.ext
    · simp
    · simp; rfl

/-- The functor `(A, A^ι) ↦ ⋀_A A^ι` taking a Hodge pair to its exterior algebra as a `k`-algebra.
-/
noncomputable def exteriorAlg : HodgePair k ⥤ AlgCat.{u} k where
  obj X := AlgCat.of k (ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))
  map f := AlgCat.ofHom <|
    AlgHom.mk' (ExteriorAlgebra.semilinearMap f.mod) fun r x ↦ by
      simpa only [algebraMap_smul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] using
        ExteriorAlgebra.semilinearMap_smul f.mod (algebraMap k _ r) x
  map_id _ := by
    ext x
    exact DFunLike.congr_fun ExteriorAlgebra.semilinearMap_id x
  map_comp f g := by
    ext x
    simp only [AlgCat.hom_comp, AlgHom.coe_comp, Function.comp_apply, AlgCat.hom_ofHom,
      AlgHom.coe_mk']
    induction x using ExteriorAlgebra.induction with
    | algebraMap r => simp
    | ι v => simp; rfl
    | mul a b ha hb => simp [ha, hb]
    | add a b ha hb => simp [ha, hb]

/-- A morphism of Hodge pairs sending standard basis vectors along an order embedding `j` maps the
basis wedge form of `s` to the basis wedge form of `s.map j`. -/
theorem exteriorMap_basis {P Q : HodgePair k} (f : P ⟶ Q) (j : P.Index ↪o Q.Index)
    (h_basis : ∀ i : P.Index, f.mod (Pi.single i 1) = Pi.single (j i) 1) (s : Finset P.Index) :
    ExteriorAlgebra.semilinearMap f.mod ((Pi.basisFun P.baseAlg P.Index).ExteriorAlgebra s) =
      (Pi.basisFun Q.baseAlg Q.Index).ExteriorAlgebra (s.map j.toEmbedding) := by
  have h_card : (s.map j.toEmbedding).card = s.card := Finset.card_map _
  have h_enum : (s.orderEmbOfFin rfl).trans j = (s.map j.toEmbedding).orderEmbOfFin h_card :=
    Finset.orderEmbOfFin_unique' h_card (by simp)
  rw [ExteriorAlgebra.basis_apply_ofCard _ rfl, ExteriorAlgebra.basis_apply_ofCard _ h_card]
  simp [Function.comp_def, ιMulti_family, Set.powersetCard.ofFinEmbEquiv, ιMulti_apply,
    map_list_prod, h_basis, ← h_enum]

/-- Under `(withIndex ι).map f`, the coordinate of a form in the exterior algebra basis transforms
by applying `f`. -/
theorem repr_withIndex_map {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B : CommAlgCat.{u} k} (f : A ⟶ B)
    (x : ExteriorAlgebra A (ι → A)) (s : Finset ι) :
    (Pi.basisFun B ι).ExteriorAlgebra.repr
        (ExteriorAlgebra.semilinearMap ((withIndex ι).map f).mod x) s =
      f ((Pi.basisFun A ι).ExteriorAlgebra.repr x s) := by
  have h_form (t : Finset ι) :
      ExteriorAlgebra.semilinearMap ((withIndex ι).map f).mod
          ((Pi.basisFun A ι).ExteriorAlgebra t) =
        (Pi.basisFun B ι).ExteriorAlgebra t := by
    simpa using exteriorMap_basis ((withIndex ι).map f) (RelEmbedding.refl _)
      (withIndex_map_mod_single f) t
  conv_lhs => rw [← (Pi.basisFun A ι).ExteriorAlgebra.sum_repr x, map_sum]
  simp only [ExteriorAlgebra.semilinearMap_smul, h_form]
  exact congrFun ((Pi.basisFun B ι).ExteriorAlgebra.repr_sum_self _) s

/-- For a localization `f : A ⟶ B` at the powers of `g : A`, a morphism `(A, A^ι) ⟶ Z` factors
(necessarily uniquely) through `(withIndex ι).map f` iff its algebra map sends `g` to a unit. -/
theorem existsUnique_lift_away_iff {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B : CommAlgCat.{u} k} (f : A ⟶ B) (g : A)
    (h_loc : (Submonoid.powers g).IsLocalizationMap f.hom.toRingHom)
    {Z : HodgePair k} (φ : (withIndex ι).obj A ⟶ Z) :
    (∃! y : (withIndex ι).obj B ⟶ Z, (withIndex ι).map f ≫ y = φ) ↔ IsUnit (φ.alg g) := by
  let : Algebra A B := f.hom.toRingHom.toAlgebra
  have : IsLocalization.Away g B := ⟨h_loc⟩
  constructor
  · rintro ⟨y, rfl, -⟩
    exact (IsLocalization.Away.algebraMap_isUnit (S := B) g).map y.alg.hom
  · intro hg
    let liftAlg : B ⟶ Z.baseAlg :=
      CommAlgCat.ofHom (IsLocalization.Away.liftAlgHom (A := k) (S := B) g (f := φ.alg.hom) hg)
    let liftMod : (ι → B) →ₛₗ[(liftAlg.hom : B →+* Z.baseAlg)] (Z.Index → Z.baseAlg) :=
      ∑ i : ι, LinearMap.toSpanSingleton Z.baseAlg _ (φ.mod (Pi.single i 1)) ∘ₛₗ
        (liftAlg.hom : B →+* Z.baseAlg).toSemilinearMap ∘ₛₗ LinearMap.proj i
    have h_liftMod (i : ι) : liftMod (Pi.single i 1) = φ.mod (Pi.single i 1) := by
      simp [liftMod, Pi.single_apply]
    refine ⟨⟨liftAlg, liftMod⟩, hom_ext (CommAlgCat.hom_ext (AlgHom.ext fun x ↦
      IsLocalization.Away.lift_eq (S := B) g hg x)) fun i ↦ ?_, fun y hy ↦ hom_ext ?_ fun i ↦ ?_⟩
    · rw [comp_mod_apply, withIndex_map_mod_single, h_liftMod]
    · have h_fst : f ≫ y.alg = φ.alg := congrArg Hom.alg hy
      exact CommAlgCat.hom_ext (IsLocalization.algHom_ext (.powers g)
        (AlgHom.ext fun x ↦ (congrArg (fun u : A ⟶ Z.baseAlg ↦ u x) h_fst).trans
          (IsLocalization.Away.lift_eq (S := B) g hg x).symm))
    · have h_snd := congrArg (fun h : (withIndex ι).obj A ⟶ Z ↦ h.mod (Pi.single i 1)) hy
      rw [comp_mod_apply, withIndex_map_mod_single] at h_snd
      exact h_snd.trans (h_liftMod i).symm

end HodgePair

end CommAlgCat
