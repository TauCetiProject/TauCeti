/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.Cone.Dual
public import TauCeti.Algebra.Group.Submonoid.Units
public import TauCeti.Geometry.Convex.Cone.Saturation
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
public import TauCeti.Geometry.Toric.Algebraic.Ray.Basic

/-!
# Dual semigroups of toric cones

An integral character of a lattice extends uniquely to a real-linear functional on the ambient
real vector space (`TauCeti.Toric.IsIntegralLattice.realCharacter`). The dual semigroup of a cone
consists of the integral characters whose real extensions are nonnegative on the cone. When the
cone is rational polyhedral, this is the additive monoid whose semigroup algebra is the
coordinate ring of the corresponding affine toric variety; the definition itself imposes no
finiteness hypothesis on the cone.

The construction is expressed as the inverse image of Mathlib's `PointedCone.dual`, so its order
reversal and its behavior on cone hulls come directly from the convex-geometric duality API.
Maps of lattices carrying one cone into another induce contravariant maps of dual semigroups.

A splitting character projects the dual semigroups of opposite rays onto common characters.

## Main declarations

* `TauCeti.Toric.characterProjection`: projection along a splitting character.
* `TauCeti.Toric.posShift` and `TauCeti.Toric.negShift`: restrictions to the two ray semigroups.

* `TauCeti.Toric.dualSemigroup`: integral characters nonnegative on a cone.
* `TauCeti.Toric.nsmulSaturated_dualSemigroup`: the dual semigroup of any cone is saturated under
  positive natural multiples.
* `TauCeti.Toric.isAddUnit_iff_eq_zero_of_span_eq_top`: the dual semigroup of a cone spanning
  the ambient space is sharp.
* `TauCeti.Toric.dualSemigroupMap`: the contravariant map induced by a compatible map of
  lattices and cones.
* `TauCeti.Toric.mem_dualSemigroup_rayCone_iff`,
  `TauCeti.Toric.mem_dualSemigroup_rayCone_neg_iff`, and `TauCeti.Toric.rayCharacter`:
  membership in the dual semigroups of ray cones `rayCone i v` and `rayCone i (-v)`, and
  characters evaluating to `1` on `v`.

## References

The construction follows §1.2 of W. Fulton, *Introduction to Toric Varieties*, and §1.2 of
D. Cox, J. Little and H. Schenck, *Toric Varieties*.
-/

public section

namespace TauCeti.Toric

variable {N N' N'' V V' V'' : Type*}
  [AddCommGroup N] [AddCommGroup N'] [AddCommGroup N'']
  [AddCommGroup V] [AddCommGroup V'] [AddCommGroup V'']
  [Module ℝ V] [Module ℝ V'] [Module ℝ V'']
  {i : N →+ V} {i' : N' →+ V'} {i'' : N'' →+ V''}
  {σ : PointedCone ℝ V} {τ : PointedCone ℝ V'} {υ : PointedCone ℝ V''}

/-! ### The dual semigroup -/

/-- The dual semigroup of a cone consists of the integral characters whose real-linear
extensions are nonnegative on the cone. -/
noncomputable def dualSemigroup (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    AddSubmonoid (N →+ ℤ) :=
  (PointedCone.dual (Module.Dual.eval ℝ V) σ).latticePoints hi.realCharacter

/-- The dual semigroup is the lattice-point monoid of Mathlib's dual cone under real extension of
integral characters. -/
theorem dualSemigroup_def (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    dualSemigroup hi σ =
      (PointedCone.dual (Module.Dual.eval ℝ V) σ).latticePoints hi.realCharacter :=
  -- The parentheses matter: `(rfl)` elaborates against the definition, whereas a bare `rfl` in
  -- an exported theorem would require `dualSemigroup` to be `@[expose]`d.
  (rfl)

/-- An integral character belongs to the dual semigroup exactly when its real extension is
nonnegative at every point of the cone. -/
@[simp]
theorem mem_dualSemigroup (hi : IsIntegralLattice i) (m : N →+ ℤ) :
    m ∈ dualSemigroup hi σ ↔ ∀ ⦃x⦄, x ∈ σ → 0 ≤ hi.realCharacter m x := by
  simp only [dualSemigroup_def, PointedCone.mem_latticePoints, PointedCone.mem_dual,
    Module.Dual.eval_apply, SetLike.mem_coe]

/-- Enlarging a cone shrinks its dual semigroup. -/
@[gcongr]
theorem dualSemigroup_anti (hi : IsIntegralLattice i) {σ τ : PointedCone ℝ V} (h : σ ≤ τ) :
    dualSemigroup hi τ ≤ dualSemigroup hi σ := by
  intro m hm
  rw [mem_dualSemigroup] at hm ⊢
  exact fun x hx ↦ hm (h hx)

/-- Taking the dual semigroup reverses the order on pointed cones. -/
theorem dualSemigroup_antitone (hi : IsIntegralLattice i) :
    Antitone (dualSemigroup hi) := fun _ _ h ↦ dualSemigroup_anti hi h

/-- The dual semigroup of any cone is saturated under positive natural multiples: if a positive
multiple of an integral character is nonnegative on `σ`, so is the character itself. -/
@[simp]
theorem nsmulSaturated_dualSemigroup (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    (dualSemigroup hi σ).NSMulSaturated :=
  PointedCone.nsmulSaturated_latticePoints _ _

/-- The dual semigroup of a cone spanning the ambient space is sharp: its only additive unit is
zero. -/
theorem isAddUnit_iff_eq_zero_of_span_eq_top {hi : IsIntegralLattice i}
    (hspan : Submodule.span ℝ (σ : Set V) = ⊤) {x : dualSemigroup hi σ} :
    IsAddUnit x ↔ x = 0 := by
  refine ⟨fun hx ↦ Subtype.ext (hi.realCharacter_injective ?_), fun hx ↦ hx ▸ isAddUnit_zero⟩
  rw [AddSubmonoid.coe_zero, map_zero]
  refine LinearMap.ext_on hspan fun v hv ↦ ?_
  rw [LinearMap.zero_apply]
  refine le_antisymm ?_ ((mem_dualSemigroup hi _).1 x.property hv)
  simpa using (mem_dualSemigroup hi _).1 ((AddSubmonoid.isAddUnit_iff_neg_mem x).1 hx) hv

/-- The dual semigroup of the zero cone is the full character group. -/
@[simp]
theorem dualSemigroup_bot (hi : IsIntegralLattice i) :
    dualSemigroup hi (⊥ : PointedCone ℝ V) = ⊤ := by
  ext m
  simp

/-- The dual semigroup of the whole space is trivial: the dual cone of the whole space is zero
(`PointedCone.dual_univ`), and real extension of integral characters is injective. -/
@[simp]
theorem dualSemigroup_top (hi : IsIntegralLattice i) :
    dualSemigroup hi (⊤ : PointedCone ℝ V) = ⊥ := by
  refine eq_bot_iff.2 fun m hm ↦ AddSubmonoid.mem_bot.2 <| hi.realCharacter_injective ?_
  have h : hi.realCharacter m ∈ PointedCone.dual (Module.Dual.eval ℝ V) Set.univ := by
    rwa [dualSemigroup_def, PointedCone.mem_latticePoints] at hm
  rwa [PointedCone.dual_univ (p := Module.Dual.eval ℝ V) fun f g hfg ↦
    LinearMap.ext fun x ↦ LinearMap.congr_fun hfg x, Submodule.zero_eq_bot,
    Submodule.mem_bot, ← map_zero hi.realCharacter] at h

/-- The dual semigroup of the whole space has a single element, so the complex monoid algebra
of the corresponding affine toric chart is `ℂ` (`MonoidAlgebra.uniqueAlgEquiv`), and the chart
is a point. -/
instance subsingleton_dualSemigroup_top (hi : IsIntegralLattice i) :
    Subsingleton (dualSemigroup hi (⊤ : PointedCone ℝ V)) :=
  ⟨fun a b ↦ Subtype.ext <| by
    have ha : (a : N →+ ℤ) = 0 := by simpa using a.property
    have hb : (b : N →+ ℤ) = 0 := by simpa using b.property
    rw [ha, hb]⟩

/-- The dual semigroup of a join is the intersection of the two dual semigroups. -/
@[simp]
theorem dualSemigroup_sup (hi : IsIntegralLattice i) (σ τ : PointedCone ℝ V) :
    dualSemigroup hi (σ ⊔ τ) = dualSemigroup hi σ ⊓ dualSemigroup hi τ := by
  simp only [dualSemigroup_def, PointedCone.dual_sup, PointedCone.dual_union,
    PointedCone.latticePoints_inf]

/-- On a cone generated by a set of lattice vectors, membership in the dual semigroup is
equivalent to the corresponding family of integral inequalities. -/
theorem mem_dualSemigroup_hull_image (hi : IsIntegralLattice i) (s : Set N)
    (m : N →+ ℤ) :
    m ∈ dualSemigroup hi (PointedCone.hull ℝ (i '' s)) ↔
      ∀ n ∈ s, 0 ≤ m n := by
  rw [dualSemigroup_def, PointedCone.mem_latticePoints, PointedCone.dual_hull]
  simp

/-- An integral character lies in the dual semigroup of `rayCone i v` iff `0 ≤ m v`. -/
@[simp high]
theorem mem_dualSemigroup_rayCone_iff (hi : IsIntegralLattice i) (v : N) (m : N →+ ℤ) :
    m ∈ dualSemigroup hi (rayCone i v) ↔ 0 ≤ m v := by
  rw [rayCone_def, ← Set.image_singleton, mem_dualSemigroup_hull_image]
  simp

/-- An integral character lies in the dual semigroup of `rayCone i (-v)` iff `m v ≤ 0`. -/
theorem mem_dualSemigroup_rayCone_neg_iff (hi : IsIntegralLattice i) (v : N) (m : N →+ ℤ) :
    m ∈ dualSemigroup hi (rayCone i (-v)) ↔ m v ≤ 0 := by
  rw [mem_dualSemigroup_rayCone_iff, map_neg, neg_nonneg]

/-- A character `e : N →+ ℤ` with `e v = 1` viewed in `dualSemigroup hi (rayCone i v)`. -/
noncomputable def rayCharacter (hi : IsIntegralLattice i) {v : N} (e : N →+ ℤ) (he : e v = 1) :
    dualSemigroup hi (rayCone i v) :=
  ⟨e, (mem_dualSemigroup_rayCone_iff hi v e).mpr (by omega)⟩

/-- The underlying character of `rayCharacter` is `e`. -/
@[simp]
theorem rayCharacter_val (hi : IsIntegralLattice i) {v : N} (e : N →+ ℤ) (he : e v = 1) :
    (rayCharacter hi e he : N →+ ℤ) = e := by
  rw [rayCharacter]

/-! ### Functoriality -/

/-- A compatible map of lattices carrying a source cone into a target cone induces the
contravariant map on dual semigroups by precomposition of characters. -/
noncomputable def dualSemigroupMap (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (f : N →+ N') (g : V →ₗ[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n))
    (hστ : Set.MapsTo g σ τ) : dualSemigroup hi' τ →+ dualSemigroup hi σ :=
  (AddMonoidHom.compHom' f).restrict fun m hm ↦ by
    have hcomp : AddMonoidHom.compHom' f m = m.comp f := by
      ext n
      simp
    rw [SetLike.mem_coe, hcomp, mem_dualSemigroup, hi.realCharacter_comp hi' f g hfg]
    intro x hx
    exact (mem_dualSemigroup hi' m).1 hm (hστ hx)

/-- The map on dual semigroups is precomposition by the underlying map of lattices. -/
theorem dualSemigroupMap_apply (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (f : N →+ N') (g : V →ₗ[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n))
    (hστ : Set.MapsTo g σ τ) (m : dualSemigroup hi' τ) (n : N) :
    (dualSemigroupMap hi hi' f g hfg hστ m : N →+ ℤ) n = (m : N' →+ ℤ) (f n) :=
  by simp [dualSemigroupMap, AddMonoidHom.restrict]

/-- The underlying character of the image of a character under the map on dual semigroups is
its precomposition with the underlying map of lattices. -/
@[simp]
theorem coe_dualSemigroupMap (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (f : N →+ N') (g : V →ₗ[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n))
    (hστ : Set.MapsTo g σ τ) (m : dualSemigroup hi' τ) :
    (dualSemigroupMap hi hi' f g hfg hστ m : N →+ ℤ) = (m : N' →+ ℤ).comp f := by
  ext n
  simp [dualSemigroupMap_apply]

/-- Along the identity of a lattice, a cone inclusion `σ ≤ σ'` induces the inclusion of dual
semigroups: the image of a character is the same character. -/
theorem coe_dualSemigroupMap_id (hi : IsIntegralLattice i) {σ' : PointedCone ℝ V}
    (hσσ' : Set.MapsTo (LinearMap.id : V →ₗ[ℝ] V) σ σ') (m : dualSemigroup hi σ') :
    (dualSemigroupMap hi hi (AddMonoidHom.id N) LinearMap.id (fun _ ↦ rfl) hσσ' m : N →+ ℤ) =
      m := by
  ext n
  simp

/-- The identity map of a lattice induces the identity map of its dual semigroup. -/
@[simp]
theorem dualSemigroupMap_id (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    dualSemigroupMap hi hi (AddMonoidHom.id N) LinearMap.id (fun _ ↦ rfl)
      (Set.mapsTo_id _) = AddMonoidHom.id (dualSemigroup hi σ) := by
  ext m n
  simp only [dualSemigroupMap_apply, AddMonoidHom.id_apply]

/-- Contravariant dual-semigroup maps turn a composite of compatible cone maps into the
composite of the induced maps. -/
theorem dualSemigroupMap_comp (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (hi'' : IsIntegralLattice i'') (f : N →+ N') (f' : N' →+ N'')
    (g : V →ₗ[ℝ] V') (g' : V' →ₗ[ℝ] V'')
    (hfg : ∀ n, g (i n) = i' (f n)) (hf'g' : ∀ n, g' (i' n) = i'' (f' n))
    (hστ : Set.MapsTo g σ τ) (hτυ : Set.MapsTo g' τ υ) :
    dualSemigroupMap hi hi'' (f'.comp f) (g'.comp g)
        (fun n ↦ by simp [hfg, hf'g']) (hτυ.comp hστ) =
      (dualSemigroupMap hi hi' f g hfg hστ).comp
        (dualSemigroupMap hi' hi'' f' g' hf'g' hτυ) := by
  ext m n
  simp only [dualSemigroupMap_apply, AddMonoidHom.comp_apply]

/-- A lattice equivalence carrying one cone onto another identifies their dual semigroups
contravariantly, by precomposition of characters. -/
noncomputable def dualSemigroupEquiv (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (f : N ≃+ N') (e : V ≃ₗ[ℝ] V') (hfe : ∀ n, e (i n) = i' (f n))
    (hστ : σ.map (e : V →ₗ[ℝ] V') = τ) : dualSemigroup hi' τ ≃+ dualSemigroup hi σ := by
  have hforward : Set.MapsTo e σ τ := fun x hx ↦ by
    rw [← hστ]
    exact Submodule.mem_map_of_mem hx
  have hbackward : Set.MapsTo e.symm τ σ := by
    intro y hy
    rw [← hστ, SetLike.mem_coe, PointedCone.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa using hx
  have hsymm : ∀ n, e.symm (i' n) = i (f.symm n) := fun n ↦ by
    apply e.injective
    simp [hfe]
  exact
    { toFun := dualSemigroupMap hi hi' f.toAddMonoidHom e.toLinearMap hfe hforward
      invFun := dualSemigroupMap hi' hi f.symm.toAddMonoidHom e.symm.toLinearMap hsymm hbackward
      left_inv := fun m ↦ by ext n; simp
      right_inv := fun m ↦ by ext n; simp
      map_add' := fun m n ↦ map_add _ m n }

/-- The dual-semigroup equivalence precomposes with the integral lattice equivalence. -/
@[simp]
theorem dualSemigroupEquiv_apply (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (f : N ≃+ N') (e : V ≃ₗ[ℝ] V') (hfe : ∀ n, e (i n) = i' (f n))
    (hστ : σ.map (e : V →ₗ[ℝ] V') = τ) (m : dualSemigroup hi' τ) (n : N) :
    (dualSemigroupEquiv hi hi' f e hfe hστ m : N →+ ℤ) n = (m : N' →+ ℤ) (f n) := (rfl)

/-- The inverse dual-semigroup equivalence precomposes with the inverse lattice equivalence. -/
@[simp]
theorem dualSemigroupEquiv_symm_apply (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (f : N ≃+ N') (e : V ≃ₗ[ℝ] V') (hfe : ∀ n, e (i n) = i' (f n))
    (hστ : σ.map (e : V →ₗ[ℝ] V') = τ) (m : dualSemigroup hi σ) (n : N') :
    ((dualSemigroupEquiv hi hi' f e hfe hστ).symm m : N' →+ ℤ) n =
      (m : N →+ ℤ) (f.symm n) := (rfl)

section Shifts

variable (hi : IsIntegralLattice i) {v : N} {e : N →+ ℤ}

/-- Project characters onto the annihilator of `v` along `e` when `e v = 1`. -/
def characterProjection (v : N) (e : N →+ ℤ) : (N →+ ℤ) →+ (N →+ ℤ) where
  toFun a := a - a v • e
  map_zero' := by simp
  map_add' a b := by simp only [AddMonoidHom.add_apply, add_smul]; abel

@[simp] theorem characterProjection_apply (v : N) (e a : N →+ ℤ) :
    characterProjection v e a = a - a v • e := (rfl)

@[simp↓] theorem characterProjection_apply_self (he : e v = 1) (a : N →+ ℤ) :
    characterProjection v e a v = 0 := by
  simp [characterProjection, he]

theorem characterProjection_eq_self (e : N →+ ℤ) {a : N →+ ℤ} (ha : a v = 0) :
    characterProjection v e a = a := by simp [characterProjection, ha]

theorem characterProjection_of_nonneg (e : N →+ ℤ) (a : N →+ ℤ) (ha : 0 ≤ a v) :
    characterProjection v e a = a - (a v).toNat • e := by
  rw [← natCast_zsmul, Int.toNat_of_nonneg ha]
  rfl

theorem characterProjection_of_nonpos (e : N →+ ℤ) (a : N →+ ℤ) (ha : a v ≤ 0) :
    characterProjection v e a = a + (-a v).toNat • e := by
  rw [← natCast_zsmul, Int.toNat_of_nonneg (neg_nonneg.mpr ha), neg_smul, ← sub_eq_add_neg]
  rfl

/-- Restrict character projection to the nonnegative half-space. -/
def posShift (he : e v = 1) :
    dualSemigroup hi (rayCone i v) →+ dualSemigroup hi (rayCone i v) where
  toFun a := ⟨characterProjection v e a.val,
    (mem_dualSemigroup_rayCone_iff hi v _).mpr (characterProjection_apply_self he a.val).ge⟩
  map_zero' := Subtype.ext (map_zero (characterProjection v e))
  map_add' a b := Subtype.ext (map_add (characterProjection v e) a.val b.val)

@[simp↓] theorem posShift_val_apply_self (he : e v = 1) (a : dualSemigroup hi (rayCone i v)) :
    (posShift hi he a).val v = 0 :=
  characterProjection_apply_self he a.val

/-- Restrict character projection to the nonpositive half-space. -/
def negShift (he : e v = 1) :
    dualSemigroup hi (rayCone i (-v)) →+ dualSemigroup hi (rayCone i v) where
  toFun a := ⟨characterProjection v e a.val,
    (mem_dualSemigroup_rayCone_iff hi v _).mpr (characterProjection_apply_self he a.val).ge⟩
  map_zero' := Subtype.ext (map_zero (characterProjection v e))
  map_add' a b := Subtype.ext (map_add (characterProjection v e) a.val b.val)

@[simp↓] theorem negShift_val_apply_self (he : e v = 1) (a : dualSemigroup hi (rayCone i (-v))) :
    (negShift hi he a).val v = 0 :=
  characterProjection_apply_self he a.val

@[simp] theorem posShift_val (he : e v = 1) (a : dualSemigroup hi (rayCone i v)) :
    (posShift hi he a).val = a.val - (a.val v).toNat • e :=
  characterProjection_of_nonneg e a.val ((mem_dualSemigroup_rayCone_iff hi v _).mp a.property)

@[simp] theorem negShift_val (he : e v = 1) (a : dualSemigroup hi (rayCone i (-v))) :
    (negShift hi he a).val = a.val + (-a.val v).toNat • e :=
  characterProjection_of_nonpos e a.val ((mem_dualSemigroup_rayCone_neg_iff hi v _).mp a.property)

theorem negShift_val_add_nsmul_neg (he : e v = 1) (a : dualSemigroup hi (rayCone i (-v))) :
    (negShift hi he a).val + (-a.val v).toNat • (-e) = a.val := by
  simp [negShift_val]

theorem posShift_eq_of_zero (he : e v = 1) {a : dualSemigroup hi (rayCone i v)}
    (ha : a.val v = 0) : posShift hi he a = a :=
  Subtype.ext (characterProjection_eq_self e ha)

theorem negShift_eq_of_zero (he : e v = 1) {a : dualSemigroup hi (rayCone i (-v))}
    (ha : a.val v = 0) : (negShift hi he a).val = a.val :=
  characterProjection_eq_self e ha

/-- Nonnegative degree on the positive ray. -/
def posDegree (v : N) : dualSemigroup hi (rayCone i v) →+ ℕ where
  toFun a := (a.val v).toNat
  map_zero' := by simp
  map_add' a b := by
    rw [AddSubmonoid.coe_add, AddMonoidHom.add_apply, Int.toNat_add
      ((mem_dualSemigroup_rayCone_iff hi v _).mp a.property)
      ((mem_dualSemigroup_rayCone_iff hi v _).mp b.property)]

/-- Nonnegative degree on the opposite ray. -/
def negDegree (v : N) : dualSemigroup hi (rayCone i (-v)) →+ ℕ where
  toFun a := (-a.val v).toNat
  map_zero' := by simp
  map_add' a b := by
    have ha := (mem_dualSemigroup_rayCone_neg_iff hi v _).mp a.property
    have hb := (mem_dualSemigroup_rayCone_neg_iff hi v _).mp b.property
    rw [AddSubmonoid.coe_add, AddMonoidHom.add_apply, neg_add, Int.toNat_add (by omega) (by omega)]

@[simp] theorem posDegree_apply (v : N) (a : dualSemigroup hi (rayCone i v)) :
    posDegree hi v a = (a.val v).toNat := (rfl)

@[simp] theorem negDegree_apply (v : N) (a : dualSemigroup hi (rayCone i (-v))) :
    negDegree hi v a = (-a.val v).toNat := (rfl)

end Shifts

end TauCeti.Toric
