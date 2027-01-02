/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.TateModule
public import TauCeti.AlgebraicGeometry.GroupScheme.BarsottiTate.Hom
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Points
import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp.Points

/-!
# The points of a Barsotti–Tate group

Let `G = (Gᵥ)` be a Barsotti–Tate group over a scheme `S` and let `Z` be a scheme over `S`. The
group of `Z`-valued points of `G` is the direct limit `G(Z) = colim_v Gᵥ(Z)` along the inclusions of
the levels (`TauCeti.AlgebraicGeometry.BarsottiTate.Points`), written additively. It is functorial
in `G` and in `Z`. The level `Gᵥ(Z)` is the `p ^ v`-torsion subgroup of `G(Z)`, and under this
identification multiplication by `p` from `Gᵥ₊₁` to `Gᵥ` is multiplication by `p` on `G(Z)`.

When `Z` is quasi-compact, these are the sections over `Z` of the sheaf `colim_v Gᵥ`. In general the
colimit here is the colimit of groups, which is not a sheaf in `Z`.

## Main definitions

* `TauCeti.AlgebraicGeometry.BarsottiTate.Points G Z`: the group `G(Z)`.
* `TauCeti.AlgebraicGeometry.BarsottiTate.Points.ofLevel v`: the map `Gᵥ(Z) → G(Z)`.
* `TauCeti.AlgebraicGeometry.BarsottiTate.Points.lift`: the universal property of the direct limit.
* `TauCeti.AlgebraicGeometry.BarsottiTate.Points.levelEquiv v`: the isomorphism of `Gᵥ(Z)` with the
  `p ^ v`-torsion subgroup of `G(Z)`.
* `TauCeti.AlgebraicGeometry.BarsottiTate.Points.map f`: the map `G(Z) → H(Z)` of a homomorphism
  `f : G ⟶ H`.
* `TauCeti.AlgebraicGeometry.BarsottiTate.Points.precomp t`: the map `G(Z) → G(Z')` of a morphism
  `t : Z' ⟶ Z`.
* `TauCeti.AlgebraicGeometry.BarsottiTate.Points.baseChangeEquiv`: the points of a base change of
  `G` are points of `G`.

## Main statements

* `TauCeti.AlgebraicGeometry.BarsottiTate.Points.range_ofLevel`: the image of `Gᵥ(Z)` in `G(Z)` is
  the `p ^ v`-torsion subgroup.
* `TauCeti.AlgebraicGeometry.BarsottiTate.Points.exists_pow_nsmul_eq_zero`: every point of `G` is
  killed by a power of `p`.

## References

* J. Tate, *`p`-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen,
  1966), Springer, 1967, §2.4.
* J. Stix, *A course on finite flat group schemes and `p`-divisible groups*, lecture notes,
  Heidelberg, 2012, §9.1.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.BarsottiTate

variable {S : Scheme.{u}} {p h h₁ h₂ h₃ : ℕ} (G : BarsottiTate S p h) (Z : Over S)

/-! ### The inductive system of points of the levels -/

/-- The map `Gᵥ(Z) → G_w(Z)`, for `v ≤ w`, given by the arrow `Gᵥ ⟶ G_w` of the inductive system of
levels. The groups of points are written additively. -/
noncomputable def levelPointsMap {v w : ℕ} (hvw : v ≤ w) :
    Additive (Z ⟶ (G.level v).toOver) →+ Additive (Z ⟶ (G.level w).toOver) :=
  (IsMonHom.monoidHom (G.diagram.map (homOfLE hvw)).hom.hom.hom Z).toAdditive

/-- The map `Gᵥ(Z) → G_w(Z)` is composition with the arrow `Gᵥ ⟶ G_w` of the inductive system. -/
@[simp]
theorem toMul_levelPointsMap {v w : ℕ} (hvw : v ≤ w) (y : Additive (Z ⟶ (G.level v).toOver)) :
    (G.levelPointsMap Z hvw y).toMul = y.toMul ≫ (G.diagram.map (homOfLE hvw)).hom.hom.hom := by
  rw [levelPointsMap, MonoidHom.toAdditive_apply_apply, toMul_ofMul, IsMonHom.monoidHom_apply]

/-- The maps `Gᵥ(Z) → G_w(Z)` between the points of the levels are injective. -/
theorem levelPointsMap_injective {v w : ℕ} (hvw : v ≤ w) :
    Function.Injective (G.levelPointsMap Z hvw) := fun y z h ↦ Additive.toMul.injective <| by
  rw [← cancel_mono (G.diagram.map (homOfLE hvw)).hom.hom.hom, ← toMul_levelPointsMap,
    ← toMul_levelPointsMap, h]

/-- The groups `Gᵥ(Z)` form a directed system. -/
instance directedSystem_levelPointsMap :
    DirectedSystem (fun v ↦ Additive (Z ⟶ (G.level v).toOver))
      (fun _ _ hvw ↦ G.levelPointsMap Z hvw) where
  map_self v y := Additive.toMul.injective <| by
    have h : (G.diagram.map (𝟙 v)).hom.hom.hom = 𝟙 (G.level v).toOver := by
      rw [CategoryTheory.Functor.map_id, FiniteFlatCommGroupScheme.id_hom, Grp.id_hom_hom]
      -- `G.diagram.obj v` is `G.level v` by `diagram_obj`
      rfl
    rw [toMul_levelPointsMap, Subsingleton.elim (homOfLE _) (𝟙 v), h]
    exact Category.comp_id _
  map_map u v w huv hvw y := Additive.toMul.injective <| by
    simp only [toMul_levelPointsMap, Category.assoc, ← homOfLE_comp huv hvw, Functor.map_comp,
      FiniteFlatCommGroupScheme.comp_hom, Grp.comp_hom_hom]

/-! ### The group of points -/

/-- **The group `G(Z)` of `Z`-valued points of a Barsotti–Tate group** `G` over `S`, for a scheme
`Z` over `S`: the direct limit of the groups `Gᵥ(Z)` along the inclusions of the levels, written
additively. -/
def Points : Type u :=
  AddCommGroup.DirectLimit (fun v ↦ Additive (Z ⟶ (G.level v).toOver))
    (fun _ _ hvw ↦ G.levelPointsMap Z hvw)

noncomputable instance : AddCommGroup (G.Points Z) :=
  inferInstanceAs <| AddCommGroup <|
    AddCommGroup.DirectLimit (fun v ↦ Additive (Z ⟶ (G.level v).toOver))
      (fun _ _ hvw ↦ G.levelPointsMap Z hvw)

namespace Points

variable {G Z}

/-- The map `Gᵥ(Z) → G(Z)` from the points of a level to the points of a Barsotti–Tate group. -/
noncomputable def ofLevel (v : ℕ) : Additive (Z ⟶ (G.level v).toOver) →+ G.Points Z :=
  AddCommGroup.DirectLimit.of _ (fun _ _ hvw ↦ G.levelPointsMap Z hvw) v

/-- Every point of a Barsotti–Tate group comes from a level. -/
theorem exists_ofLevel_eq (x : G.Points Z) : ∃ v y, ofLevel (G := G) (Z := Z) v y = x :=
  AddCommGroup.DirectLimit.induction_on x fun v y ↦ ⟨v, y, rfl⟩

/-- The maps `Gᵥ(Z) → G(Z)` are compatible with the inductive system of levels. -/
@[simp]
theorem ofLevel_levelPointsMap {v w : ℕ} (hvw : v ≤ w) (y : Additive (Z ⟶ (G.level v).toOver)) :
    ofLevel w (G.levelPointsMap Z hvw y) = ofLevel v y :=
  AddCommGroup.DirectLimit.of_f (f := fun _ _ hvw ↦ G.levelPointsMap Z hvw) hvw y

/-- The inclusion `Gᵥ ⟶ Gᵥ₊₁` of a level in the next one induces the identity on `G(Z)`. -/
@[simp]
theorem ofLevel_ofMul_comp_transition {v : ℕ} (y : Z ⟶ (G.level v).toOver) :
    ofLevel (v + 1) (.ofMul (y ≫ (G.transition v).hom.hom.hom)) = ofLevel v (.ofMul y) := by
  rw [← ofLevel_levelPointsMap v.le_succ]
  refine congrArg (ofLevel _) (Additive.toMul.injective ?_)
  rw [toMul_levelPointsMap, toMul_ofMul, toMul_ofMul, diagram_map_homOfLE_succ]

/-- The map `Gᵥ(Z) → G(Z)` is injective. -/
theorem ofLevel_injective (v : ℕ) : Function.Injective (ofLevel (G := G) (Z := Z) v) :=
  (injective_iff_map_eq_zero _).2 fun x hx ↦
    let ⟨_, hvw, h⟩ := AddCommGroup.DirectLimit.of.zero_exact
      (f := fun _ _ hvw ↦ G.levelPointsMap Z hvw) v x hx
    (map_eq_zero_iff _ (G.levelPointsMap_injective Z hvw)).1 h

/-- Two points of a level are equal if and only if they are equal in `G(Z)`. -/
@[simp]
theorem ofLevel_inj {v : ℕ} {y z : Additive (Z ⟶ (G.level v).toOver)} :
    ofLevel v y = ofLevel v z ↔ y = z :=
  (ofLevel_injective v).eq_iff

/-- A point of a level is sent to zero in `G(Z)` only if it is zero. -/
@[simp]
theorem ofLevel_eq_zero_iff {v : ℕ} {y : Additive (Z ⟶ (G.level v).toOver)} :
    ofLevel v y = 0 ↔ y = 0 :=
  map_eq_zero_iff _ (ofLevel_injective v)

section Lift

variable {A : Type*} [AddCommMonoid A]

/-- **The universal property of the group of points**: a compatible system of homomorphisms
`Gᵥ(Z) → A` induces a homomorphism `G(Z) → A`. -/
noncomputable def lift (g : ∀ v, Additive (Z ⟶ (G.level v).toOver) →+ A)
    (hg : ∀ v w (hvw : v ≤ w) y, g v y = g w (G.levelPointsMap Z hvw y)) : G.Points Z →+ A :=
  AddCommGroup.DirectLimit.lift _ _ _ g fun v w hvw y ↦ (hg v w hvw y).symm

/-- The homomorphism induced by a compatible system restricts to it on the levels. -/
@[simp]
theorem lift_ofLevel (g : ∀ v, Additive (Z ⟶ (G.level v).toOver) →+ A)
    (hg : ∀ v w (hvw : v ≤ w) y, g v y = g w (G.levelPointsMap Z hvw y)) (v : ℕ)
    (y : Additive (Z ⟶ (G.level v).toOver)) : lift g hg (ofLevel v y) = g v y :=
  AddCommGroup.DirectLimit.lift_of ..

/-- Two homomorphisms out of `G(Z)` agree if they agree on the points of every level. -/
@[ext]
theorem addHom_ext {f g : G.Points Z →+ A}
    (hfg : ∀ v, f.comp (ofLevel v) = g.comp (ofLevel v)) : f = g :=
  AddCommGroup.DirectLimit.hom_ext _ hfg

end Lift

/-! ### The levels as torsion subgroups -/

/-- **The level `Gᵥ(Z)` is the `p ^ v`-torsion of `G(Z)`**: a point of `G` comes from the level `Gᵥ`
exactly when it is killed by `p ^ v`. -/
theorem mem_range_ofLevel_iff {v : ℕ} {x : G.Points Z} :
    x ∈ (ofLevel (G := G) (Z := Z) v).range ↔ p ^ v • x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [← map_nsmul, show p ^ v • y = 0 from
      Additive.toMul.injective (by simp [← zpow_natCast]), map_zero]
  · intro hx
    obtain ⟨w, y, rfl⟩ := exists_ofLevel_eq x
    -- replace the level `w` by one that contains `Gᵥ`
    rw [← ofLevel_levelPointsMap (Nat.le_max_right v w) y] at hx ⊢
    generalize G.levelPointsMap Z (Nat.le_max_right v w) y = y at hx ⊢
    rw [← map_nsmul, ofLevel_eq_zero_iff] at hx
    obtain ⟨z, hz⟩ :=
      (G.exists_comp_diagram_map_iff (homOfLE (Nat.le_max_left v w)) y.toMul).2 <| by
        rw [← Nat.cast_pow, zpow_natCast, ← toMul_nsmul, hx, toMul_zero]
    refine ⟨.ofMul z, ?_⟩
    rw [← ofLevel_levelPointsMap (Nat.le_max_left v w)]
    refine congrArg (ofLevel _) (Additive.toMul.injective ?_)
    rw [toMul_levelPointsMap, toMul_ofMul]
    exact hz

/-- The image of the level `Gᵥ(Z)` in `G(Z)` is the `p ^ v`-torsion subgroup. -/
@[simp]
theorem range_ofLevel (v : ℕ) :
    (ofLevel (G := G) (Z := Z) v).range = AddSubgroup.torsionBy (G.Points Z) ((p ^ v : ℕ) : ℤ) := by
  ext x
  rw [mem_range_ofLevel_iff, AddSubgroup.torsionBy.nsmul_iff]

/-- Every point of a Barsotti–Tate group is killed by a power of `p`. -/
theorem exists_pow_nsmul_eq_zero (x : G.Points Z) : ∃ v, p ^ v • x = 0 :=
  let ⟨v, y, h⟩ := exists_ofLevel_eq x
  ⟨v, mem_range_ofLevel_iff.1 ⟨y, h⟩⟩

variable (G Z) in
/-- **The points of the level `Gᵥ` are the `p ^ v`-torsion points of `G`**, which form the `v`-th
level of the Tate module of `G(Z)`. -/
noncomputable def levelEquiv (v : ℕ) :
    Additive (Z ⟶ (G.level v).toOver) ≃+ TateModuleLevel p (G.Points Z) v :=
  (AddMonoidHom.ofInjective (ofLevel_injective v)).trans
    (AddEquiv.addSubgroupCongr (range_ofLevel v))

/-- The identification of `Gᵥ(Z)` with the `p ^ v`-torsion of `G(Z)` is the map `Gᵥ(Z) → G(Z)`. -/
@[simp]
theorem coe_levelEquiv {v : ℕ} (y : Additive (Z ⟶ (G.level v).toOver)) :
    (levelEquiv G Z v y : G.Points Z) = ofLevel v y := by
  rw [levelEquiv, AddEquiv.trans_apply, AddEquiv.addSubgroupCongr_apply,
    AddMonoidHom.ofInjective_apply]

/-- The point of the level `Gᵥ` that corresponds to a `p ^ v`-torsion point `x` of `G` has
image `x`. -/
@[simp]
theorem ofLevel_levelEquiv_symm {v : ℕ} (x : TateModuleLevel p (G.Points Z) v) :
    ofLevel v ((levelEquiv G Z v).symm x) = x := by
  rw [← coe_levelEquiv, AddEquiv.apply_symm_apply]

/-- **Multiplication by `p` from `Gᵥ₊₁` to `Gᵥ` induces multiplication by `p` on `G(Z)`.** -/
@[simp]
theorem ofLevel_ofMul_comp_mulP {v : ℕ} (y : Z ⟶ (G.level (v + 1)).toOver) :
    ofLevel v (.ofMul (y ≫ (G.mulP v).hom.hom.hom)) = p • ofLevel (v + 1) (.ofMul y) := by
  rw [← ofLevel_levelPointsMap v.le_succ, ← map_nsmul]
  refine congrArg (ofLevel _) (Additive.toMul.injective ?_)
  simp [GrpObj.comp_zpow, ← zpow_natCast]

/-! ### Functoriality in the Barsotti–Tate group -/

section Map

variable {H : BarsottiTate S p h₂} {K : BarsottiTate S p h₃}

variable (Z) in
/-- **The map `G(Z) → H(Z)`** induced by a homomorphism `f : G ⟶ H` of Barsotti–Tate groups, of any
two heights. -/
noncomputable def map {G : BarsottiTate S p h₁} (f : Hom G H) : G.Points Z →+ H.Points Z :=
  AddCommGroup.DirectLimit.map (fun v ↦ (IsMonHom.monoidHom (f.level v).hom.hom.hom Z).toAdditive)
    fun v w hvw ↦ by
      refine AddMonoidHom.ext fun y ↦ Additive.toMul.injective ?_
      have hf := congrArg (fun a ↦ a.hom.hom.hom) (diagram_map_comp_level f (homOfLE hvw))
      simp only [FiniteFlatCommGroupScheme.comp_hom, Grp.comp_hom_hom] at hf
      simpa using congrArg (y.toMul ≫ ·) hf

/-- On a level, the map induced by `f` is composition with the homomorphism of levels. -/
@[simp]
theorem map_ofLevel {G : BarsottiTate S p h₁} (f : Hom G H) {v : ℕ}
    (y : Additive (Z ⟶ (G.level v).toOver)) :
    map Z f (ofLevel v y) = ofLevel v (.ofMul (y.toMul ≫ (f.level v).hom.hom.hom)) :=
  (AddCommGroup.DirectLimit.map_apply_of ..).trans <| congrArg (ofLevel v) <| by
    rw [MonoidHom.toAdditive_apply_apply, IsMonHom.monoidHom_apply]

/-- The identity of `G` induces the identity of `G(Z)`. -/
@[simp]
theorem map_id : map Z (𝟙 G) = AddMonoidHom.id (G.Points Z) :=
  addHom_ext fun v ↦ AddMonoidHom.ext fun y ↦ by
    simp

/-- The composite of the maps induced by two homomorphisms of Barsotti–Tate groups, of any three
heights, is the map induced by their composite. -/
theorem map_comp_map {G : BarsottiTate S p h₁} (f : Hom G H) (g : Hom H K) :
    (map Z g).comp (map Z f) = map Z (f.comp g) :=
  addHom_ext fun v ↦ AddMonoidHom.ext fun y ↦ by
    simp [Category.assoc]

/-- The map induced by a composite of homomorphisms is the composite of the induced maps. -/
@[simp]
theorem map_comp {G H K : BarsottiTate S p h} (f : G ⟶ H) (g : H ⟶ K) :
    map Z (f ≫ g) = (map Z g).comp (map Z f) := by
  rw [map_comp_map, Hom.comp_eq_comp]

end Map

/-! ### Functoriality in the test scheme -/

section Precomp

variable {Z' Z'' : Over S}

/-- **The map `G(Z) → G(Z')`** given by composition with a morphism `t : Z' ⟶ Z` over `S`. -/
noncomputable def precomp (t : Z' ⟶ Z) : G.Points Z →+ G.Points Z' :=
  AddCommGroup.DirectLimit.map (fun v ↦ CommGrp.pointsPrecomp (CommGrp.mk (G.level v).toOver) t)
    fun v w hvw ↦ by
      refine AddMonoidHom.ext fun y ↦ Additive.toMul.injective ?_
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, CommGrp.pointsPrecomp_apply,
        CommGrp.pointsPrecomp_apply]
      simp

/-- On a level, `precomp t` is composition with `t`. -/
@[simp]
theorem precomp_ofLevel (t : Z' ⟶ Z) {v : ℕ} (y : Additive (Z ⟶ (G.level v).toOver)) :
    precomp t (ofLevel v y) = ofLevel v (.ofMul (t ≫ y.toMul)) :=
  (AddCommGroup.DirectLimit.map_apply_of ..).trans <|
    congrArg (ofLevel v) (CommGrp.pointsPrecomp_apply ..)

/-- Composition with the identity of `Z` is the identity of `G(Z)`. -/
@[simp]
theorem precomp_id : precomp (𝟙 Z) = AddMonoidHom.id (G.Points Z) :=
  addHom_ext fun v ↦ AddMonoidHom.ext fun y ↦ by
    simp

/-- Composition with a composite of morphisms is the composite, in the opposite order, of the
compositions with the morphisms. -/
@[simp]
theorem precomp_comp (t : Z' ⟶ Z) (t' : Z'' ⟶ Z') :
    precomp (G := G) (t' ≫ t) = (precomp t').comp (precomp t) :=
  addHom_ext fun v ↦ AddMonoidHom.ext fun y ↦ by
    simp

/-- The maps of points given by a homomorphism of Barsotti–Tate groups and by a morphism of test
schemes commute. -/
theorem map_precomp {H : BarsottiTate S p h₂} (f : Hom G H) (t : Z' ⟶ Z) (x : G.Points Z) :
    map Z' f (precomp t x) = precomp t (map Z f x) := by
  obtain ⟨v, y, rfl⟩ := exists_ofLevel_eq x
  simp

end Precomp

/-! ### Base change -/

section BaseChange

variable {T : Scheme.{u}} (s : T ⟶ S) {W W' : Over T}

variable (G W) in
/-- **The points of a base change**: for `s : T ⟶ S` and a scheme `W` over `T`, the `W`-valued
points of the base change of `G` along `s` are the points of `G` with values in `W`, viewed over
`S`. -/
noncomputable def baseChangeEquiv :
    (G.baseChange s).Points W ≃+ G.Points ((Over.map s).obj W) :=
  AddCommGroup.DirectLimit.congr
    (fun v ↦ MulEquiv.toAdditive ((G.level v).baseChangePointMulEquiv s W)) fun v w hvw ↦ by
      refine AddMonoidHom.ext fun y ↦ Additive.toMul.injective ?_
      simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddMonoidHom.coe_ofClass,
        MulEquiv.toAdditive_apply_apply, toMul_levelPointsMap, toMul_ofMul]
      have h := FiniteFlatCommGroupScheme.baseChangePointMulEquiv_naturality_right
        (G.diagram.map (homOfLE hvw)) s y.toMul
      rw [← baseChange_diagram_map] at h
      -- `G.diagram.obj v` is `G.level v` by `diagram_obj`
      exact h

/-- On a level, the identification of the points of a base change is projection to `G`. -/
@[simp]
theorem baseChangeEquiv_ofLevel {v : ℕ} (y : Additive (W ⟶ ((G.baseChange s).level v).toOver)) :
    baseChangeEquiv G s W (ofLevel v y) =
      ofLevel v (.ofMul ((G.level v).baseChangePointMulEquiv s W y.toMul)) :=
  AddCommGroup.DirectLimit.congr_apply_of ..

/-- On a level, the inverse of the identification of the points of a base change is the lift of a
point of `G` to the base change. -/
@[simp]
theorem baseChangeEquiv_symm_ofLevel {v : ℕ}
    (y : Additive ((Over.map s).obj W ⟶ (G.level v).toOver)) :
    (baseChangeEquiv G s W).symm (ofLevel v y) =
      ofLevel v (.ofMul (((G.level v).baseChangePointMulEquiv s W).symm y.toMul)) :=
  AddCommGroup.DirectLimit.congr_symm_apply_of ..

/-- The identification of the points of a base change is natural in the Barsotti–Tate group. -/
theorem baseChangeEquiv_map {H : BarsottiTate S p h₂} (f : Hom G H)
    (x : (G.baseChange s).Points W) :
    baseChangeEquiv H s W (map W (f.baseChange s) x) = map _ f (baseChangeEquiv G s W x) := by
  obtain ⟨v, y, rfl⟩ := exists_ofLevel_eq x
  simp only [map_ofLevel, baseChangeEquiv_ofLevel, toMul_ofMul, Hom.baseChange_level,
    FiniteFlatCommGroupScheme.baseChangePointMulEquiv_naturality_right]

/-- The identification of the points of a base change is natural in the test scheme. -/
theorem baseChangeEquiv_precomp (t : W' ⟶ W) (x : (G.baseChange s).Points W) :
    baseChangeEquiv G s W' (precomp t x) =
      precomp ((Over.map s).map t) (baseChangeEquiv G s W x) := by
  obtain ⟨v, y, rfl⟩ := exists_ofLevel_eq x
  simp only [precomp_ofLevel, baseChangeEquiv_ofLevel, toMul_ofMul,
    FiniteFlatCommGroupScheme.baseChangePointMulEquiv_naturality_left]

end BaseChange

end Points

end TauCeti.AlgebraicGeometry.BarsottiTate
