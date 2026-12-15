/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.AuslanderReiten.Defect.Formula
public import TauCeti.Examples.RepresentationTheory.ArtinAlgebra.UpperTriangular.Nakayama
public import TauCeti.RingTheory.Idempotents.Hom
import TauCeti.Algebra.Module.Injective.DivisionRing

/-!
# Auslander's defect formula for the upper triangular algebra

Let `T₂(k)` be the algebra of upper triangular `2 × 2` matrices over a commutative ring `k`, with
the projective first column `S₁ = P₁`, the second column `P₂` and its quotient `S₂ = k`, on which
a matrix acts by its lower right entry. Let `δ : 0 → S₁ → P₂ → S₂ → 0` be the sequence given by
the first-column inclusion and the lower right entry. When `k` is a field, `S₁` and `S₂` are the
simple modules, `S₂` is the top of `P₂`, and `δ` is almost split, with `τ S₂ = S₁`.

We test Auslander's defect formula `D δ^*(X) ≅ δ_*(D Tr X)`
(`Function.Exact.dualContravariantDefectEquivCovariantDefect`), with `D = Hom_k(-, k)`:

* at `X = S₂`, presented by `δ` itself, both sides are `k`: no map `S₂ → P₂` is nonzero, so
  `δ^*(S₂) = End(S₂) = k`;
* at `X = S₁`, presented by `0 → S₁ → S₁`, both sides are `0`: `S₁` is projective, so
  `δ^*(S₁) = 0`;
* the swapped formula `D δ_*(X) ≅ δ^*(D Tr X)` fails at `X = S₁`: no map `P₂ → S₁` is nonzero,
  so `δ_*(S₁) = End(S₁) = k`, while `Tr S₁ = 0` for this presentation.

Everything is proved over a commutative ring `k` (the failure of the swapped formula needs `k`
nonzero), except the two checks that go through the defect formula, which assume a field.

## References

* M. Auslander, *Functors and morphisms determined by objects*, in: Representation Theory of
  Algebras (Philadelphia, 1976), Marcel Dekker (1978), 1–244, Theorem III.4.1.
* H. Krause, *A short proof for Auslander's defect formula*, Linear Algebra Appl. **365** (2003),
  267–270.
-/

public section

namespace TauCeti.UpperTriangularTwo

open LinearMap Function

universe u

variable (k : Type u)

local notation "T₂" => Matrix.blockTriangularSubalgebra k k (_root_.id : Fin 2 → Fin 2)

-- Prefer the semiring structure underlying a ring structure, here that of `T₂` over the
-- subalgebra's own, so that the homomorphism groups between submodules of `T₂` get their additive
-- group structure.
attribute [local instance high] Ring.toSemiring

/-- The first column, the projective module `S₁`. -/
local notation "S₁" => (Ideal.span {diagonalUnit k 0} : Ideal (T₂))

/-- The second column, the projective module `P₂`. -/
local notation "P₂" => (Ideal.span {diagonalUnit k 1} : Ideal (T₂))

section CommRing

variable [CommRing k]

/-! ### The module `S₂` -/

/-- The lower right entry of an upper triangular matrix, as an algebra map. -/
def lowerRightEntry : T₂ →ₐ[k] k where
  toFun a := entry k a 1 1
  map_one' := by simp
  map_mul' a b := by simp [entry_mul]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by simp

@[simp]
theorem lowerRightEntry_apply (a : T₂) : lowerRightEntry k a = entry k a 1 1 := (rfl)

theorem lowerRightEntry_diagonalUnit_one : lowerRightEntry k (diagonalUnit k 1) = 1 := by
  simp

theorem lowerRightEntry_upperUnit : lowerRightEntry k (upperUnit k) = 0 := by
  simp [entry_upperUnit]

/-- The module `S₂`: the ring `k`, on which an upper triangular matrix acts by its lower
right entry. -/
@[expose] def SecondSimple : Type u := k

namespace SecondSimple

instance : AddCommGroup (SecondSimple k) := inferInstanceAs (AddCommGroup k)

instance : Module k (SecondSimple k) := inferInstanceAs (Module k k)

instance : Module T₂ (SecondSimple k) :=
  Module.compHom (SecondSimple k) (lowerRightEntry k).toRingHom

theorem smul_def (a : T₂) (x : SecondSimple k) : a • x = lowerRightEntry k a • x := (rfl)

instance : IsScalarTower k T₂ (SecondSimple k) :=
  ⟨fun c a x ↦ by rw [smul_def, smul_def, map_smul, smul_assoc]⟩

/-- An element of `k`, as an element of `S₂`. -/
def of (c : k) : SecondSimple k := c

/-- An element of `S₂`, as an element of the ring `k`. -/
def toRing (x : SecondSimple k) : k := x

omit [CommRing k] in
@[simp]
theorem toRing_of (c : k) : toRing k (of k c) = c := (rfl)

omit [CommRing k] in
@[simp]
theorem of_toRing (x : SecondSimple k) : of k (toRing k x) = x := (rfl)

@[simp]
theorem smul_of (c d : k) : c • of k d = of k (c * d) := (rfl)

@[simp]
theorem of_add (c d : k) : of k (c + d) = of k c + of k d := (rfl)

@[simp]
theorem toRing_add (x y : SecondSimple k) : toRing k (x + y) = toRing k x + toRing k y :=
  (rfl)

@[simp]
theorem toRing_smul (c : k) (x : SecondSimple k) : toRing k (c • x) = c * toRing k x := (rfl)

@[simp]
theorem of_eq_zero_iff (c : k) : of k c = 0 ↔ c = 0 := Iff.rfl

/-- An upper triangular matrix acts on `S₂` by its lower right entry. -/
@[simp]
theorem smul_of' (a : T₂) (c : k) : a • of k c = of k (entry k a 1 1 * c) := by
  rw [smul_def, smul_of, lowerRightEntry_apply]

/-- The value of a map out of `S₂` determines it. -/
@[ext]
theorem hom_ext {M : Type*} [AddCommGroup M] [Module T₂ M] [Module k M] [IsScalarTower k T₂ M]
    {g h : SecondSimple k →ₗ[T₂] M} (hgh : g (of k 1) = h (of k 1)) : g = h := by
  ext x
  have hx : x = toRing k x • of k 1 := by rw [smul_of, mul_one, of_toRing]
  rw [hx, map_smul_of_tower, map_smul_of_tower, hgh]

end SecondSimple

/-- The lower right entry, as the projection `P₂ → S₂` of the second column. -/
def secondSimpleProj : (P₂) →ₗ[T₂] SecondSimple k where
  toFun x := SecondSimple.of k (lowerRightEntry k x)
  map_add' x y := by rw [Submodule.coe_add, map_add, SecondSimple.of_add]
  map_smul' a x := by
    rw [Submodule.coe_smul, smul_eq_mul, map_mul, RingHom.id_apply, SecondSimple.smul_def,
      SecondSimple.smul_of]

@[simp]
theorem secondSimpleProj_apply (x : P₂) :
    secondSimpleProj k x = SecondSimple.of k (entry k x 1 1) := (rfl)

theorem secondSimpleProj_spanSingletonGenerator :
    secondSimpleProj k (spanSingletonGenerator (diagonalUnit k 1)) = SecondSimple.of k 1 := by
  rw [secondSimpleProj_apply, coe_spanSingletonGenerator, ← lowerRightEntry_apply,
    lowerRightEntry_diagonalUnit_one]

theorem secondSimpleProj_surjective : Surjective (secondSimpleProj k) := fun c ↦
  ⟨SecondSimple.toRing k c • spanSingletonGenerator (diagonalUnit k 1), by
    rw [map_smul_of_tower, secondSimpleProj_spanSingletonGenerator, SecondSimple.smul_of, mul_one,
      SecondSimple.of_toRing]⟩

/-- `0 → S₁ → P₂ → S₂ → 0` is exact in the middle. -/
theorem exact_firstColumnInclusion_secondSimpleProj :
    Exact (firstColumnInclusion k) (secondSimpleProj k) := fun x ↦ by
  rw [secondSimpleProj_apply, SecondSimple.of_eq_zero_iff]
  exact (mem_range_firstColumnInclusion_iff k x).symm

/-- Every map from `S₂` to `P₂` is zero. -/
theorem hom_secondSimple_secondColumn_eq_zero (g : SecondSimple k →ₗ[T₂] P₂) : g = 0 := by
  refine SecondSimple.hom_ext (M := P₂) k ?_
  rw [LinearMap.zero_apply]
  refine eq_zero_of_diagonalUnit_smul_eq_self_of_upperUnit_smul_eq_zero k ?_ ?_
  · rw [← map_smul, SecondSimple.smul_def, lowerRightEntry_diagonalUnit_one, one_smul]
  · rw [← map_smul, SecondSimple.smul_def, lowerRightEntry_upperUnit, zero_smul, map_zero]

/-- The contravariant defect `δ^*(X)` of `δ`. -/
local notation "δ^*" => contravariantDefect k (A := T₂) (M₂ := P₂) (M₃ := SecondSimple k)
  (secondSimpleProj k)

/-- The covariant defect `δ_*(Y)` of `δ`. -/
local notation "δ_*" => covariantDefect k (A := T₂) (M₁ := S₁) (M₂ := P₂)
  (firstColumnInclusion k)

/-- The endomorphisms of `S₂` are the scalars, by evaluation at `1`. -/
def endSecondSimpleEquiv : (SecondSimple k →ₗ[T₂] SecondSimple k) ≃ₗ[k] k where
  toFun g := SecondSimple.toRing k (g (SecondSimple.of k 1))
  map_add' g h := by rw [LinearMap.add_apply, SecondSimple.toRing_add]
  map_smul' c g := by
    rw [LinearMap.smul_apply, SecondSimple.toRing_smul, RingHom.id_apply, smul_eq_mul]
  invFun c := c • LinearMap.id
  left_inv g := SecondSimple.hom_ext k (by
    rw [LinearMap.smul_apply, id_apply, SecondSimple.smul_of, mul_one, SecondSimple.of_toRing])
  right_inv c := by
    dsimp only
    rw [LinearMap.smul_apply, id_apply, SecondSimple.smul_of, mul_one, SecondSimple.toRing_of]

@[simp]
theorem endSecondSimpleEquiv_apply (g : SecondSimple k →ₗ[T₂] SecondSimple k) :
    endSecondSimpleEquiv k g = SecondSimple.toRing k (g (SecondSimple.of k 1)) :=
  (rfl)

@[simp]
theorem endSecondSimpleEquiv_symm_apply (c : k) :
    (endSecondSimpleEquiv k).symm c = c • LinearMap.id :=
  (rfl)

/-- **`δ^*(S₂) = End(S₂) = k`**, since every map `S₂ → P₂` is zero. -/
def contravariantDefectSecondSimpleEquiv :
    δ^* (SecondSimple k) ≃ₗ[k] k :=
  Submodule.quotEquivOfEqBot _ (range_eq_bot.2 (LinearMap.ext fun g ↦ by
    rw [hom_secondSimple_secondColumn_eq_zero k g, map_zero, LinearMap.zero_apply])) ≪≫ₗ
    endSecondSimpleEquiv k

/-! ### The projective module `S₁` -/

/-- The corner `e₁₁ T₂ e₀₀` is zero: its elements live in the lower left entry. -/
theorem cornerSubmodule_diagonalUnit_one_diagonalUnit_zero_eq_bot :
    cornerSubmodule k (diagonalUnit k 1) (diagonalUnit k 0) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  rw [← (mem_cornerSubmodule_iff k (isIdempotentElem_diagonalUnit k 1)
    (isIdempotentElem_diagonalUnit k 0)).1 hx]
  refine ext_entry k ?_ ?_ ?_ <;> simp [entry_mul]

/-- Every map from `P₂` to `S₁` is zero, since the corner `e₁₁ T₂ e₀₀` is zero. -/
theorem hom_secondColumn_firstColumn_eq_zero (g : P₂ →ₗ[T₂] S₁) : g = 0 :=
  (spanSingletonHomEquivCorner (k := k) (isIdempotentElem_diagonalUnit k 1)).injective <|
    Subtype.ext <| by
      rw [map_zero, Submodule.coe_zero]
      exact (Submodule.eq_bot_iff _).1
        (cornerSubmodule_diagonalUnit_one_diagonalUnit_zero_eq_bot k) _
        (Submodule.coe_mem _)

/-- The corner `e₀₀ T₂ e₀₀` is `k`, by the upper left entry. -/
def cornerDiagonalUnitZeroEquiv :
    cornerSubmodule k (diagonalUnit k 0) (diagonalUnit k 0) ≃ₗ[k] k where
  toFun x := entry k x 0 0
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  invFun c := ⟨c • diagonalUnit k 0, Submodule.smul_mem _ c
    ((mem_cornerSubmodule_iff k (isIdempotentElem_diagonalUnit k 0)
      (isIdempotentElem_diagonalUnit k 0)).2 (by
        rw [(isIdempotentElem_diagonalUnit k 0).eq, (isIdempotentElem_diagonalUnit k 0).eq]))⟩
  left_inv x := Subtype.ext <| by
    rw [← (mem_cornerSubmodule_iff k (isIdempotentElem_diagonalUnit k 0)
      (isIdempotentElem_diagonalUnit k 0)).1 x.property]
    refine ext_entry k ?_ ?_ ?_ <;> simp [entry_mul]
  right_inv c := by simp

@[simp]
theorem cornerDiagonalUnitZeroEquiv_apply
    (x : cornerSubmodule k (diagonalUnit k 0) (diagonalUnit k 0)) :
    cornerDiagonalUnitZeroEquiv k x = entry k x 0 0 :=
  (rfl)

@[simp]
theorem coe_cornerDiagonalUnitZeroEquiv_symm_apply (c : k) :
    ((cornerDiagonalUnitZeroEquiv k).symm c : T₂) = c • diagonalUnit k 0 :=
  (rfl)

/-- The endomorphisms of `S₁` are the scalars: `End(T₂ e₀₀) = e₀₀ T₂ e₀₀ = k`. -/
def endFirstColumnEquiv : (S₁ →ₗ[T₂] S₁) ≃ₗ[k] k :=
  spanSingletonHomEquivCorner (k := k) (isIdempotentElem_diagonalUnit k 0) ≪≫ₗ
    cornerDiagonalUnitZeroEquiv k

/-- **`δ_*(S₁) = End(S₁) = k`**, since every map `P₂ → S₁` is zero. -/
def covariantDefectFirstColumnEquiv :
    δ_* S₁ ≃ₗ[k] k :=
  Submodule.quotEquivOfEqBot _ (range_eq_bot.2 (LinearMap.ext fun g ↦ by
    rw [hom_secondColumn_firstColumn_eq_zero k g, map_zero, LinearMap.zero_apply])) ≪≫ₗ
    endFirstColumnEquiv k

/-- The presentation `0 → S₁ → S₁ → 0` of the projective `S₁`. -/
private theorem exact_zero_id : Exact (0 : PUnit.{u + 1} →ₗ[T₂] S₁) (LinearMap.id (R := T₂)) :=
  (exact_zero_iff_injective (R := T₂) PUnit.{u + 1} (LinearMap.id : S₁ →ₗ[T₂] S₁)).2 injective_id

/-! ### The checks -/

/-- `D δ^*(S₂) = Hom_k(k, k) = k`. -/
def dualContravariantDefectSecondSimpleEquiv : (δ^* (SecondSimple k) →ₗ[k] k) ≃ₗ[k] k :=
  (contravariantDefectSecondSimpleEquiv k).arrowCongr (LinearEquiv.refl k k) ≪≫ₗ
    LinearMap.ringLmapEquivSelf k k k

/-- **At `X = S₂`, the dual of the contravariant defect is `k`.** -/
theorem nonempty_dual_contravariantDefect_secondSimple_equiv :
    Nonempty ((δ^* (SecondSimple k) →ₗ[k] k) ≃ₗ[k] k) :=
  ⟨dualContravariantDefectSecondSimpleEquiv k⟩

/-- **At `X = S₁`, the dual of the contravariant defect is zero**, as `S₁` is projective. -/
theorem subsingleton_dual_contravariantDefect_firstColumn : Subsingleton (δ^* S₁ →ₗ[k] k) := by
  have : Subsingleton (δ^* S₁) :=
    Submodule.Quotient.subsingleton_iff.2 (range_eq_top.2 fun g ↦
      Module.projective_lifting_property _ g (secondSimpleProj_surjective k))
  infer_instance

/-- `D δ_*(S₁) = Hom_k(k, k) = k`. -/
def dualCovariantDefectFirstColumnEquiv : (δ_* S₁ →ₗ[k] k) ≃ₗ[k] k :=
  (covariantDefectFirstColumnEquiv k).arrowCongr (LinearEquiv.refl k k) ≪≫ₗ
    LinearMap.ringLmapEquivSelf k k k

/-- **At `X = S₁`, the dual of the covariant defect is `k`**: the left side of the swapped
formula. -/
theorem nonempty_dual_covariantDefect_firstColumn_equiv :
    Nonempty ((δ_* S₁ →ₗ[k] k) ≃ₗ[k] k) :=
  ⟨dualCovariantDefectFirstColumnEquiv k⟩

/-- **At `X = S₁`, presented by `0 → S₁ → S₁`, the contravariant defect at `D Tr S₁` is zero**:
the right side of the swapped formula. -/
theorem subsingleton_contravariantDefect_matlisDual_auslanderReitenTranspose_firstColumn :
    Subsingleton (δ^* (MatlisDual k k (AuslanderReitenTranspose (0 : PUnit.{u + 1} →ₗ[T₂] S₁)))) :=
  inferInstance

variable [Nontrivial k] in
/-- **The swapped formula `D δ_*(X) ≅ δ^*(D Tr X)` fails at `X = S₁`**: the left side is `k`,
while the right side vanishes. -/
theorem isEmpty_dual_covariantDefect_equiv_contravariantDefect_firstColumn :
    IsEmpty ((δ_* S₁ →ₗ[k] k) ≃ₗ[k]
      δ^* (MatlisDual k k (AuslanderReitenTranspose (0 : PUnit.{u + 1} →ₗ[T₂] S₁)))) := by
  have := subsingleton_contravariantDefect_matlisDual_auslanderReitenTranspose_firstColumn k
  exact ⟨fun e ↦ not_subsingleton k ((dualCovariantDefectFirstColumnEquiv k).symm ≪≫ₗ
    e).toEquiv.subsingleton⟩

end CommRing

section Field

variable [Field k]

-- The defect notations again, as the previous section has ended.
local notation "δ^*" => contravariantDefect k (A := T₂) (M₂ := P₂) (M₃ := SecondSimple k)
  (secondSimpleProj k)

local notation "δ_*" => covariantDefect k (A := T₂) (M₁ := S₁) (M₂ := P₂)
  (firstColumnInclusion k)


/-! ### The checks through the defect formula -/

/-- **At `X = S₂`, presented by `δ`, the covariant defect at `D Tr S₂` is `k`**, by the defect
formula. -/
theorem nonempty_covariantDefect_matlisDual_auslanderReitenTranspose_secondSimple_equiv :
    Nonempty (δ_* (MatlisDual k k (AuslanderReitenTranspose (firstColumnInclusion k))) ≃ₗ[k] k) :=
  -- The modules are named, so that their instances are found before the maps are unified.
  ⟨(Exact.dualContravariantDefectEquivCovariantDefect (A := T₂) (P₀ := P₂) (P₁ := S₁)
    (X := SecondSimple k) (M₁ := S₁) (M₂ := P₂) (M₃ := SecondSimple k) (k := k) (E := k)
    (exact_firstColumnInclusion_secondSimpleProj k) (secondSimpleProj_surjective k)
    (firstColumnInclusion_injective k) (secondSimpleProj_surjective k)
    (exact_firstColumnInclusion_secondSimpleProj k)).symm ≪≫ₗ
    dualContravariantDefectSecondSimpleEquiv k⟩

/-- **At `X = S₁`, presented by `0 → S₁ → S₁`, the covariant defect at `D Tr S₁` is zero**, by
the defect formula. -/
theorem subsingleton_covariantDefect_matlisDual_auslanderReitenTranspose_firstColumn :
    Subsingleton (δ_* (MatlisDual k k (AuslanderReitenTranspose (0 : PUnit.{u + 1} →ₗ[T₂] S₁)))) :=
  have := subsingleton_dual_contravariantDefect_firstColumn k
  ((exact_zero_id k).dualContravariantDefectEquivCovariantDefect (E := k) surjective_id
    (firstColumnInclusion_injective k) (secondSimpleProj_surjective k)
    (exact_firstColumnInclusion_secondSimpleProj k)).symm.toEquiv.subsingleton

end Field

end TauCeti.UpperTriangularTwo
