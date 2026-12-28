/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicObject.Bar.Monoid
public import TauCeti.CategoryTheory.Category.Pointed.Smash.Power
public import Mathlib.Algebra.GroupWithZero.WithZero

/-!
# The reduced cyclic bar construction of a monoid with zero

Let `P` be a monoid with zero, that is, a pointed monoid whose basepoint `0` is absorbing. Its
*reduced cyclic bar construction* `B^cy(P)` is the cyclic pointed set with `n`-simplices the smash
power `P^∧(n+1)`: the basepoint, and the tuples `(x₀, …, xₙ)` of nonzero elements of `P`. The faces,
degeneracies and cyclic operator are those of the cyclic bar construction of a monoid
(`TauCeti.cyclicBar`), a tuple with a zero entry being the basepoint. For example the face
`d₀(x, y) = (x y)` is the basepoint when `x y = 0`.

The topological Hochschild homology of the pointed monoid algebra `k(P)`
(`TauCeti.PointedMonoidAlgebra`) is that of `k` tensored with the realization of `B^cy(P)`. If the
zero of `P` is disjoint, `P = M₊` for a monoid `M`, then `B^cy(M₊) = B^cy(M)₊`.

## Main definitions

* `TauCeti.reducedCyclicBar P`: the reduced cyclic bar construction, a cyclic object of `Pointed`.
* `TauCeti.reducedCyclicBar.mk x`: the simplex given by a tuple `x`.
* `TauCeti.reducedCyclicBar.objIso`: the identification of the simplices with a smash power.
* `TauCeti.reducedCyclicBar.elim`: the function out of the simplices with given values at the
  basepoint and at the tuples of nonzero elements.
* `TauCeti.reducedCyclicBarMap φ`: the morphism induced by a homomorphism of monoids with zero.
* `TauCeti.cyclicBarWithZeroIso M`: the isomorphism `B^cy(M)₊ ≅ B^cy(M₊)`.
* `TauCeti.reducedCyclicBarWithZeroPUnitIso`: for `P = {0, 1}` it is the constant cyclic pointed set
  `S⁰`.

## Main results

* `TauCeti.reducedCyclicBar.map_τ_mk`, `TauCeti.reducedCyclicBar.map_δ_mk`,
  `TauCeti.reducedCyclicBar.map_σ_mk`: the cyclic operator, the faces and the degeneracies.

## References

* M. Speirs, *On the K-theory of coordinate axes in affine space*, Algebr. Geom. Topol. 21 (2021),
  137–171, [arXiv:1901.08550](https://arxiv.org/abs/1901.08550), §3.
* L. Hesselholt, T. Nikolaus, *Algebraic K-theory of planar cuspidal curves*,
  [arXiv:1903.08295](https://arxiv.org/abs/1903.08295), §1.
-/

public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace TauCeti

open ParacyclicCategory (toCyclic homRel barMap)

variable (P : Type u) [MonoidWithZero P]

/-- The action of a morphism of `Λ_∞` on the smash powers of a monoid with zero. -/
private def smashBarMap {a b : ParacyclicCategory} (f : a ⟶ b) :
    (Pointed.of (0 : P)).smashPow (Fin (b.len + 1)) ⟶
      (Pointed.of (0 : P)).smashPow (Fin (a.len + 1)) :=
  Pointed.smashPow.lift (fun x ↦ Pointed.smashPow.mk (X := Pointed.of (0 : P)) (barMap f x))
    fun _ i hi ↦ Pointed.smashPow.mk_eq_point_iff.2
      (ParacyclicCategory.exists_barMap_eq_zero f ⟨i, hi⟩)

variable {P} in
private lemma smashBarMap_mk {a b : ParacyclicCategory} (f : a ⟶ b) (x : Fin (b.len + 1) → P) :
    (smashBarMap P f).toFun (Pointed.smashPow.mk (X := Pointed.of (0 : P)) x) =
      Pointed.smashPow.mk (X := Pointed.of (0 : P)) (barMap f x) :=
  Pointed.smashPow.lift_mk (X := Pointed.of (0 : P)) _ _ x

/-- The reduced cyclic bar construction `B^cy(P)` of a monoid with zero `P`: the cyclic pointed set
with `n`-simplices the smash power `P^∧(n+1)`, on which the morphisms of Connes' cyclic category act
through `TauCeti.ParacyclicCategory.barMap`. -/
def reducedCyclicBar : ConnesCyclicObject Pointed.{u} :=
  .ofParacyclic
    { obj a := (Pointed.of (0 : P)).smashPow (Fin (a.unop.len + 1))
      map f := smashBarMap P f.unop
      map_id _ := Pointed.smashPow.hom_ext fun x ↦ by
        simp [smashBarMap_mk]
      map_comp f g := Pointed.smashPow.hom_ext fun x ↦ by
        simp [smashBarMap_mk] }
    fun _ _ f g h ↦ Pointed.smashPow.hom_ext fun x ↦ (smashBarMap_mk f x).trans <|
      (congrArg _ (ParacyclicCategory.barMap_eq_of_homRel h x)).trans (smashBarMap_mk g x).symm

namespace reducedCyclicBar

variable {P} {n : ℕ} {a b : CyclicCategory}

/-- The simplex of the reduced cyclic bar construction given by a tuple of elements of `P`. It is
the basepoint exactly when some entry is zero. -/
def mk (x : Fin (a.len + 1) → P) : (reducedCyclicBar P).obj (op a) :=
  Pointed.smashPow.mk (X := Pointed.of (0 : P)) x

/-- A tuple gives the basepoint exactly when some entry is zero. -/
@[simp]
lemma mk_eq_point_iff {x : Fin (a.len + 1) → P} :
    mk x = ((reducedCyclicBar P).obj (op a)).point ↔ ∃ i, x i = 0 :=
  Pointed.smashPow.mk_eq_point_iff (X := Pointed.of (0 : P))

/-- Two tuples give the same simplex exactly when they are equal or both have a zero entry. -/
lemma mk_eq_mk_iff {x y : Fin (a.len + 1) → P} :
    mk x = mk y ↔ x = y ∨ (∃ i, x i = 0) ∧ ∃ i, y i = 0 :=
  Pointed.smashPow.mk_eq_mk_iff (X := Pointed.of (0 : P))

/-- Every simplex is given by a tuple. -/
lemma mk_surjective : Function.Surjective (mk (P := P) (a := a)) := by
  refine Pointed.smashPow.ind (X := Pointed.of (0 : P)) ⟨fun _ ↦ 0, ?_⟩ fun x ↦ ⟨x, rfl⟩
  exact mk_eq_point_iff.2 ⟨0, rfl⟩

/-- Pointed maps out of the simplices of a fixed degree are determined by their values on tuples. -/
lemma hom_ext {X : Pointed.{u}} {f g : (reducedCyclicBar P).obj (op a) ⟶ X}
    (h : ∀ x, f.toFun (mk x) = g.toFun (mk x)) : f = g :=
  Pointed.Hom.ext (funext (mk_surjective.forall.2 h))

/-- A morphism of `Λ` acts on tuples through any morphism of `Λ_∞` representing it. -/
@[simp]
lemma map_toCyclic_map_mk {a b : ParacyclicCategory} (f : a ⟶ b) (x : Fin (b.len + 1) → P) :
    ((reducedCyclicBar P).map (toCyclic.map f).op).toFun (mk (a := toCyclic.obj b) x) =
      mk (a := toCyclic.obj a) (barMap f x) :=
  smashBarMap_mk f x

/-- The pointed set of simplices of `B^cy(P)` over an object `a` of `Λ` is a smash power of `P`. -/
def objIso (a : CyclicCategoryᵒᵖ) :
    (reducedCyclicBar P).obj a ≅ (Pointed.of (0 : P)).smashPow (Fin (a.unop.len + 1)) :=
  .refl _

@[simp]
lemma objIso_hom_mk (x : Fin (a.len + 1) → P) :
    (objIso (op a)).hom.toFun (mk x) = Pointed.smashPow.mk (X := Pointed.of (0 : P)) x :=
  (rfl)

@[simp]
lemma objIso_inv_mk (x : Fin (a.len + 1) → P) :
    (objIso (op a)).inv.toFun (Pointed.smashPow.mk (X := Pointed.of (0 : P)) x) = mk x :=
  (rfl)

/-- The function out of a degree of the reduced cyclic bar construction with value `d` at the
basepoint and value `F x` at the class of a tuple `x` of nonzero elements. -/
def elim {β : Sort*} (d : β) (F : (Fin (a.len + 1) → P) → β) :
    (reducedCyclicBar P).obj (op a) → β :=
  Pointed.smashPow.elim (X := Pointed.of (0 : P)) d F

@[simp]
lemma elim_point {β : Sort*} (d : β) (F : (Fin (a.len + 1) → P) → β) :
    elim d F ((reducedCyclicBar P).obj (op a)).point = d :=
  Pointed.smashPow.elim_point (X := Pointed.of (0 : P)) d F

lemma elim_mk {β : Sort*} (d : β) (F : (Fin (a.len + 1) → P) → β) {x : Fin (a.len + 1) → P}
    (hx : ∀ i, x i ≠ 0) : elim d F (mk x) = F x :=
  Pointed.smashPow.elim_mk (X := Pointed.of (0 : P)) d F hx

/-- The cyclic operator is `t(x₀, …, xₙ) = (xₙ, x₀, …, xₙ₋₁)`. -/
@[simp]
lemma map_τ_mk (x : Fin (n + 1) → P) :
    ((reducedCyclicBar P).map (CyclicCategory.τ n).op).toFun (mk (a := .mk n) x) =
      mk (a := .mk n) (x ∘ (finRotate (n + 1)).symm) :=
  -- `CyclicCategory.τ n` is `toCyclic.map (ParacyclicCategory.τ n)` by definition. The lemma
  -- `toCyclic_map_τ` cannot be used to rewrite, as the objects agree only up to unfolding.
  (map_toCyclic_map_mk (ParacyclicCategory.τ n) x).trans
    (congrArg _ (ParacyclicCategory.barMap_τ x))

/-- The faces are the Hochschild faces. -/
@[simp]
lemma map_δ_mk (i : Fin (n + 2)) (x : Fin (n + 2) → P) :
    ((reducedCyclicBar P).map (CyclicCategory.fromSimplex.map (SimplexCategory.δ i)).op).toFun
      (mk (a := .mk (n + 1)) x) = mk (a := .mk n) (hochschildFace i x) :=
  -- `CyclicCategory.fromSimplex` is `ParacyclicCategory.fromSimplex ⋙ toCyclic` by definition; see
  -- `map_τ_mk` for why this is not a rewrite.
  (map_toCyclic_map_mk (ParacyclicCategory.fromSimplex.map (SimplexCategory.δ i)) x).trans
    (congrArg _ (ParacyclicCategory.barMap_fromSimplex_map_δ i x))

/-- The degeneracy `sᵢ` inserts `1` after the `i`-th entry. -/
@[simp]
lemma map_σ_mk (i : Fin (n + 1)) (x : Fin (n + 1) → P) :
    ((reducedCyclicBar P).map (CyclicCategory.fromSimplex.map (SimplexCategory.σ i)).op).toFun
      (mk (a := .mk n) x) = mk (a := .mk (n + 1)) (i.succ.insertNth 1 x) :=
  -- `CyclicCategory.fromSimplex` is `ParacyclicCategory.fromSimplex ⋙ toCyclic` by definition; see
  -- `map_τ_mk` for why this is not a rewrite.
  (map_toCyclic_map_mk (ParacyclicCategory.fromSimplex.map (SimplexCategory.σ i)) x).trans
    (congrArg _ (ParacyclicCategory.barMap_fromSimplex_map_σ i x))

/-- Morphisms out of the reduced cyclic bar construction are determined by their values on tuples.
-/
@[ext]
lemma natTrans_ext {X : ConnesCyclicObject Pointed.{u}} {f g : reducedCyclicBar P ⟶ X}
    (h : ∀ (a : CyclicCategory) (x : Fin (a.len + 1) → P),
      (f.app (op a)).toFun (mk x) = (g.app (op a)).toFun (mk x)) : f = g :=
  NatTrans.ext (funext fun a ↦ hom_ext (h a.unop))

end reducedCyclicBar

open reducedCyclicBar

section Functoriality

variable {P} {Q R : Type u} [MonoidWithZero Q] [MonoidWithZero R]

/-- In a fixed degree, the map of smash powers applying `φ` to every entry of a tuple. -/
private def reducedCyclicBarMapApp (φ : P →*₀ Q) (a : CyclicCategory) :
    (reducedCyclicBar P).obj (op a) ⟶ (reducedCyclicBar Q).obj (op a) :=
  Pointed.smashPow.map (X := Pointed.of (0 : P)) (Y := Pointed.of (0 : Q)) (Fin (a.len + 1))
    ⟨φ, map_zero φ⟩

private lemma reducedCyclicBarMapApp_mk (φ : P →*₀ Q) {a : CyclicCategory}
    (x : Fin (a.len + 1) → P) : (reducedCyclicBarMapApp φ a).toFun (mk x) = mk (φ ∘ x) :=
  Pointed.smashPow.map_mk (X := Pointed.of (0 : P)) (Y := Pointed.of (0 : Q)) _ x

/-- The morphism of cyclic pointed sets induced by a homomorphism of monoids with zero, applying it
to every entry of a tuple. -/
def reducedCyclicBarMap (φ : P →*₀ Q) : reducedCyclicBar P ⟶ reducedCyclicBar Q :=
  ConnesCyclicObject.homMk (fun a ↦ reducedCyclicBarMapApp φ a.unop) fun _ _ f ↦
    hom_ext fun x ↦ by
      rw [Pointed.Hom.comp_toFun', Pointed.Hom.comp_toFun', Function.comp_apply,
        Function.comp_apply]
      -- The next lemmas cannot be used to rewrite, as the lengths of `a` and `toCyclic.obj a` agree
      -- only up to unfolding.
      exact (congrArg _ (map_toCyclic_map_mk f x)).trans <|
        (reducedCyclicBarMapApp_mk φ _).trans <|
          (congrArg mk (ParacyclicCategory.comp_barMap φ f x)).trans <|
            (map_toCyclic_map_mk f _).symm.trans (congrArg _ (reducedCyclicBarMapApp_mk φ x).symm)

@[simp]
lemma reducedCyclicBarMap_app_mk (φ : P →*₀ Q) {a : CyclicCategory} (x : Fin (a.len + 1) → P) :
    ((reducedCyclicBarMap φ).app (op a)).toFun (mk x) = mk (φ ∘ x) := by
  rw [reducedCyclicBarMap, ConnesCyclicObject.homMk_app]
  exact reducedCyclicBarMapApp_mk φ x

/-- In every degree, `reducedCyclicBarMap φ` is the smash power of the pointed map `φ`. -/
@[reassoc]
lemma reducedCyclicBarMap_app_comp_objIso_hom (φ : P →*₀ Q) (a : CyclicCategoryᵒᵖ) :
    (reducedCyclicBarMap φ).app a ≫ (objIso a).hom =
      (objIso a).hom ≫ Pointed.smashPow.map (X := Pointed.of (0 : P)) (Y := Pointed.of (0 : Q))
        (Fin (a.unop.len + 1)) ⟨φ, map_zero φ⟩ := by
  obtain ⟨a⟩ := a
  refine hom_ext fun x ↦ ?_
  simp only [Pointed.Hom.comp_toFun', Function.comp_apply, reducedCyclicBarMap_app_mk,
    objIso_hom_mk, Pointed.smashPow.map_mk]

@[simp]
lemma reducedCyclicBarMap_id : reducedCyclicBarMap (.id P) = 𝟙 (reducedCyclicBar P) := by
  ext a x
  simp [Function.comp_def]

@[simp, reassoc]
lemma reducedCyclicBarMap_comp (φ : P →*₀ Q) (ψ : Q →*₀ R) :
    reducedCyclicBarMap (ψ.comp φ) = reducedCyclicBarMap φ ≫ reducedCyclicBarMap ψ := by
  ext a x
  simp [Function.comp_assoc]

end Functoriality

section WithZero

variable (M : Type u) [Monoid M]

/-- In a fixed degree, the map from tuples of elements of `M` with a disjoint basepoint to the smash
power of `M₊`. -/
private def cyclicBarWithZeroApp (a : CyclicCategory) :
    typeToPointed.obj ((cyclicBar M).obj (op a)) ⟶ (reducedCyclicBar (WithZero M)).obj (op a) where
  toFun y := Option.elim y (Pointed.point _) fun x : Fin (a.len + 1) → M ↦
    mk fun i ↦ (x i : WithZero M)
  map_point := rfl

private lemma cyclicBarWithZeroApp_some {a : CyclicCategory} (x : Fin (a.len + 1) → M) :
    (cyclicBarWithZeroApp M a).toFun (some x) = mk fun i ↦ (x i : WithZero M) :=
  rfl

private lemma cyclicBarWithZeroApp_bijective (a : CyclicCategory) :
    Function.Bijective (cyclicBarWithZeroApp M a).toFun := by
  have h₀ (x : Fin (a.len + 1) → M) : mk (fun i ↦ (x i : WithZero M)) ≠
      ((reducedCyclicBar (WithZero M)).obj (op a)).point := by simp
  constructor
  · rintro (_ | x) (_ | y) h
    · rfl
    · exact absurd h.symm (h₀ y)
    · exact absurd h (h₀ x)
    · have h' := (cyclicBarWithZeroApp_some M x).symm.trans <|
        h.trans (cyclicBarWithZeroApp_some M y)
      rcases mk_eq_mk_iff.1 h' with h | ⟨⟨i, hi⟩, -⟩
      · exact congrArg some (WithZero.coe_injective.comp_left h)
      · exact absurd hi WithZero.coe_ne_zero
  · refine mk_surjective.forall.2 fun x ↦ ?_
    by_cases hx : ∃ i, x i = 0
    · exact ⟨none, (mk_eq_point_iff.2 hx).symm⟩
    · push Not at hx
      refine ⟨some fun i ↦ WithZero.unzero (hx i),
        (cyclicBarWithZeroApp_some M _).trans (congrArg mk (funext fun i ↦ ?_))⟩
      exact WithZero.coe_unzero (hx i)

/-- **`B^cy(M)₊ ≅ B^cy(M₊)`.** The reduced cyclic bar construction of a monoid `M` with a disjoint
zero is the cyclic bar construction of `M` with a disjoint basepoint. -/
def cyclicBarWithZeroIso :
    cyclicBar M ⋙ typeToPointed ≅ reducedCyclicBar (WithZero M) :=
  ConnesCyclicObject.isoMk
    (fun a ↦ Pointed.Iso.mk (Equiv.ofBijective _ (cyclicBarWithZeroApp_bijective M a.unop)) rfl)
    fun a b f ↦ Pointed.Hom.ext (funext fun y ↦ by
      rw [Pointed.Hom.comp_toFun', Pointed.Hom.comp_toFun', Function.comp_apply,
        Function.comp_apply]
      rcases y with _ | x
      · -- Both `typeToPointed.map g` and `cyclicBarWithZeroApp` send `none` to the basepoint by
        -- definition.
        exact (((reducedCyclicBar (WithZero M)).map (toCyclic.map f).op).map_point).symm
      · -- `typeToPointed.map g` sends `some x` to `some (g x)`, and `Pointed.Iso.mk` has the
        -- underlying map `cyclicBarWithZeroApp`, by definition.
        have h (x : Fin (b.len + 1) → M) :
            (fun i ↦ ((barMap f x i : M) : WithZero M)) = barMap f fun i ↦ (x i : WithZero M) :=
          ParacyclicCategory.comp_barMap WithZero.coeMonoidHom f x
        exact (cyclicBarWithZeroApp_some M (barMap f x)).trans <|
          (congrArg mk (h x)).trans <|
            (map_toCyclic_map_mk f _).symm.trans
              (congrArg _ (cyclicBarWithZeroApp_some M x).symm))

@[simp]
lemma cyclicBarWithZeroIso_hom_app_some (a : CyclicCategory) (x : Fin (a.len + 1) → M) :
    ((cyclicBarWithZeroIso M).hom.app (op a)).toFun (some x) = mk fun i ↦ (x i : WithZero M) := by
  rw [cyclicBarWithZeroIso, ConnesCyclicObject.isoMk_hom_app]
  exact cyclicBarWithZeroApp_some M x

@[simp]
lemma cyclicBarWithZeroIso_inv_app_mk (a : CyclicCategory) (x : Fin (a.len + 1) → M) :
    ((cyclicBarWithZeroIso M).inv.app (op a)).toFun (mk fun i ↦ (x i : WithZero M)) = some x := by
  have h := congrFun (congrArg Pointed.Hom.toFun
    ((cyclicBarWithZeroIso M).hom_inv_id_app (op a))) (some x)
  rw [Pointed.Hom.comp_toFun', Pointed.Hom.id_toFun'] at h
  -- It remains to evaluate the composite and `id` at `some x`, which is by definition.
  exact (congrArg _ (cyclicBarWithZeroIso_hom_app_some M a x).symm).trans h

/-- **`B^cy({0, 1}) ≅ S⁰`.** The reduced cyclic bar construction of the monoid with zero `{0, 1}` is
the constant cyclic pointed set on the pointed set with two elements. -/
def reducedCyclicBarWithZeroPUnitIso :
    reducedCyclicBar (WithZero PUnit.{u + 1}) ≅
      (Functor.const _).obj (typeToPointed.obj PUnit.{u + 1}) :=
  (cyclicBarWithZeroIso PUnit).symm ≪≫
    Functor.isoWhiskerRight (cyclicBarIsoOfSubsingleton PUnit) typeToPointed ≪≫
      Functor.constComp _ _ _

@[simp]
lemma reducedCyclicBarWithZeroPUnitIso_hom_app_mk (a : CyclicCategory)
    (x : Fin (a.len + 1) → PUnit.{u + 1}) :
    (reducedCyclicBarWithZeroPUnitIso.hom.app (op a)).toFun
      (mk fun i ↦ (x i : WithZero PUnit.{u + 1})) = some PUnit.unit := by
  simp only [reducedCyclicBarWithZeroPUnitIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.constComp_hom_app,
    Category.comp_id, Pointed.Hom.comp_toFun', Function.comp_apply, cyclicBarWithZeroIso_inv_app_mk]
  -- `typeToPointed.map g` sends `some x` to `some (g x)` by definition.
  exact congrArg some (Subsingleton.elim (α := PUnit) _ _)

@[simp]
lemma reducedCyclicBarWithZeroPUnitIso_inv_app_some (a : CyclicCategory) :
    (reducedCyclicBarWithZeroPUnitIso.inv.app (op a)).toFun (some PUnit.unit) =
      mk fun _ ↦ ((PUnit.unit : PUnit.{u + 1}) : WithZero PUnit.{u + 1}) := by
  have h := congrFun (congrArg Pointed.Hom.toFun
    (reducedCyclicBarWithZeroPUnitIso.hom_inv_id_app (op a))) (mk fun _ ↦ (PUnit.unit : PUnit))
  rwa [Pointed.Hom.comp_toFun', Pointed.Hom.id_toFun', Function.comp_apply, id_eq,
    reducedCyclicBarWithZeroPUnitIso_hom_app_mk] at h

end WithZero

end TauCeti
