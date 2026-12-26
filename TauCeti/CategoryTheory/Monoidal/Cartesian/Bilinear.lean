/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Bilinear, alternating and skew-symmetric morphisms of monoid and group objects

Let `C` be a cartesian monoidal category and `A`, `B`, `M` monoid objects of `C`. For every object
`T`, the morphisms `T ⟶ A` (the `T`-valued points of `A`) form a monoid under the pointwise
product (Mathlib's `CategoryTheory.Hom.monoid`, scoped in `CategoryTheory.MonObj`). A morphism
`e : A ⊗ B ⟶ M` is *bilinear* (`TauCeti.CategoryTheory.IsBilinear`) if, for every `T`, the pairing
`(a, b) ↦ lift a b ≫ e` of `T`-valued points is multiplicative in each variable, and a morphism
`e : A ⊗ A ⟶ M` is *alternating* (`TauCeti.CategoryTheory.IsAlternating`) if `lift a a ≫ e = 1`
for every point `a`. When `M` is a group object, `e : A ⊗ A ⟶ M` is *skew-symmetric*
(`TauCeti.CategoryTheory.IsSkewSymmetric`) if `lift b a ≫ e = (lift a b ≫ e)⁻¹` for all points
`a`, `b`; a bilinear alternating morphism is skew-symmetric. For group schemes over a base `S`,
that is `C = Over S`, these are the bilinear, alternating and skew-symmetric pairings of group
schemes, such as the Weil pairing `E[N] ×_S E[N] ⟶ μ_N`.

These conditions are stated on points, so they are preserved by every monoidal functor between
cartesian monoidal categories, which preserves points, products and the pointwise product. For a
faithful functor they are also reflected, so the bijection between morphisms `A ⊗ B ⟶ M` and
`F.obj A ⊗ F.obj B ⟶ F.obj M` given by a fully faithful monoidal functor
(`CategoryTheory.Functor.FullyFaithful.tensorHomEquiv`, in
`TauCeti.CategoryTheory.Monoidal.Functor`) matches bilinear, alternating and skew-symmetric
morphisms on the two sides. Applied to an equivalence of categories, such as Grothendieck's
Galois correspondence between finite étale schemes over a field and finite continuous Galois
sets, this transports alternating and skew-symmetric pairings of group objects.

## Main definitions

* `TauCeti.CategoryTheory.IsBilinear e`: the morphism `e : A ⊗ B ⟶ M` is bilinear.
* `TauCeti.CategoryTheory.IsAlternating e`: the morphism `e : A ⊗ A ⟶ M` vanishes on the
  diagonal.
* `TauCeti.CategoryTheory.IsSkewSymmetric e`: exchanging the variables of `e : A ⊗ A ⟶ M` inverts
  it.

## Main results

* `TauCeti.CategoryTheory.isBilinear_iff`, `TauCeti.CategoryTheory.isAlternating_iff` and
  `TauCeti.CategoryTheory.isSkewSymmetric_iff`: bilinearity, alternation and skew symmetry reduce
  to identities on the universal points.
* `TauCeti.CategoryTheory.IsAlternating.isSkewSymmetric`: a bilinear alternating morphism is
  skew-symmetric.
* `TauCeti.CategoryTheory.IsBilinear.map`, `TauCeti.CategoryTheory.IsAlternating.map` and
  `TauCeti.CategoryTheory.IsSkewSymmetric.map`: monoidal functors preserve bilinear, alternating
  and skew-symmetric morphisms.
* `CategoryTheory.Functor.isBilinear_map_iff`, `CategoryTheory.Functor.isAlternating_map_iff` and
  `CategoryTheory.Functor.isSkewSymmetric_map_iff`: faithful monoidal functors reflect them.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

open scoped MonObj Obj

universe v₁ v₂ u₁ u₂

namespace TauCeti.CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D]

section Defs

variable {A B M : C} [MonObj M]

/-- A morphism `e : A ⊗ B ⟶ M` of monoid objects is *bilinear* if the induced pairing
`(a, b) ↦ lift a b ≫ e` on `T`-valued points is multiplicative in each variable, for every
object `T`. -/
structure IsBilinear [MonObj A] [MonObj B] (e : A ⊗ B ⟶ M) : Prop where
  /-- Multiplicativity in the first variable. -/
  lift_mul_left {T : C} (a a' : T ⟶ A) (b : T ⟶ B) :
    lift (a * a') b ≫ e = (lift a b ≫ e) * (lift a' b ≫ e)
  /-- Multiplicativity in the second variable. -/
  lift_mul_right {T : C} (a : T ⟶ A) (b b' : T ⟶ B) :
    lift a (b * b') ≫ e = (lift a b ≫ e) * (lift a b' ≫ e)

/-- Bilinearity is a pair of identities on the universal triples over `(A ⊗ A) ⊗ B` and
`A ⊗ (B ⊗ B)`: multiplying in either variable before applying `e` agrees with the pointwise
product of applying `e` to each projection. -/
theorem isBilinear_iff [MonObj A] [MonObj B] {e : A ⊗ B ⟶ M} :
    IsBilinear e ↔
      μ[A] ▷ B ≫ e = (fst A A ▷ B ≫ e) * (snd A A ▷ B ≫ e) ∧
      A ◁ μ[B] ≫ e = (A ◁ fst B B ≫ e) * (A ◁ snd B B ≫ e) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ ⟨fun a a' b ↦ ?_, fun a b b' ↦ ?_⟩⟩
  · simpa only [← MonObj.comp_mul, ← MonObj.mul_eq_mul, ← lift_whiskerRight, lift_fst_snd,
      Category.id_comp] using
      h.lift_mul_left (fst (A ⊗ A) B ≫ fst A A) (fst (A ⊗ A) B ≫ snd A A) (snd (A ⊗ A) B)
  · simpa only [← MonObj.comp_mul, ← MonObj.mul_eq_mul, ← lift_whiskerLeft, lift_fst_snd,
      Category.id_comp] using
      h.lift_mul_right (fst A (B ⊗ B)) (snd A (B ⊗ B) ≫ fst B B) (snd A (B ⊗ B) ≫ snd B B)
  · simpa [MonObj.comp_mul, ← Hom.mul_def] using lift (lift a a') b ≫= h₁
  · simpa [MonObj.comp_mul, ← Hom.mul_def] using lift a (lift b b') ≫= h₂

/-- A morphism `e : A ⊗ A ⟶ M` into a monoid object is *alternating* if it is trivial on the
diagonal: `lift a a ≫ e = 1` for every `T`-valued point `a` of `A`. -/
def IsAlternating (e : A ⊗ A ⟶ M) : Prop :=
  ∀ ⦃T : C⦄ (a : T ⟶ A), lift a a ≫ e = 1

/-- Unfolding `IsAlternating`: `e` is alternating if and only if `lift a a ≫ e = 1` for every
`T`-valued point `a` of `A`. -/
theorem isAlternating_def {e : A ⊗ A ⟶ M} :
    IsAlternating e ↔ ∀ ⦃T : C⦄ (a : T ⟶ A), lift a a ≫ e = 1 :=
  Iff.rfl

/-- An alternating morphism is trivial on every diagonal point `lift a a`. -/
@[simp]
theorem IsAlternating.lift_self {e : A ⊗ A ⟶ M} (h : IsAlternating e) {T : C} (a : T ⟶ A) :
    lift a a ≫ e = 1 :=
  h a

/-- Alternation is a single identity, for the universal point `𝟙 A`: every point `a : T ⟶ A`
factors as `a ≫ 𝟙 A`. -/
theorem isAlternating_iff {e : A ⊗ A ⟶ M} :
    IsAlternating e ↔ lift (𝟙 A) (𝟙 A) ≫ e = 1 := by
  refine ⟨fun h ↦ h _, fun h T a ↦ ?_⟩
  rw [← Category.comp_id a, ← comp_lift_assoc, h, MonObj.comp_one]

/-- Postcomposing a bilinear morphism with a homomorphism of monoid objects gives a bilinear
morphism. -/
theorem IsBilinear.comp [MonObj A] [MonObj B] {N : C} [MonObj N] {e : A ⊗ B ⟶ M}
    (h : IsBilinear e) (g : M ⟶ N) [IsMonHom g] : IsBilinear (e ≫ g) where
  lift_mul_left a a' b := by
    rw [reassoc_of% h.lift_mul_left a a' b, MonObj.mul_comp, Category.assoc, Category.assoc]
  lift_mul_right a b b' := by
    rw [reassoc_of% h.lift_mul_right a b b', MonObj.mul_comp, Category.assoc, Category.assoc]

/-- Precomposing a bilinear morphism with homomorphisms of monoid objects in each variable gives a
bilinear morphism. -/
theorem IsBilinear.tensorHom_comp [MonObj A] [MonObj B] {A' B' : C} [MonObj A'] [MonObj B']
    {e : A ⊗ B ⟶ M} (h : IsBilinear e) (f : A' ⟶ A) (g : B' ⟶ B) [IsMonHom f] [IsMonHom g] :
    IsBilinear ((f ⊗ₘ g) ≫ e) where
  lift_mul_left a a' b := by
    simp only [lift_map_assoc, MonObj.mul_comp, h.lift_mul_left]
  lift_mul_right a b b' := by
    simp only [lift_map_assoc, MonObj.mul_comp, h.lift_mul_right]

/-- Postcomposing an alternating morphism with a homomorphism of monoid objects gives an
alternating morphism. -/
theorem IsAlternating.comp {N : C} [MonObj N] {e : A ⊗ A ⟶ M} (h : IsAlternating e)
    (g : M ⟶ N) [IsMonHom g] : IsAlternating (e ≫ g) := fun _ a ↦ by
  rw [← Category.assoc, h a, MonObj.one_comp]

/-- Precomposing an alternating morphism with `f ⊗ₘ f` gives an alternating morphism. -/
theorem IsAlternating.tensorHom_comp {A' : C} {e : A ⊗ A ⟶ M} (h : IsAlternating e)
    (f : A' ⟶ A) : IsAlternating ((f ⊗ₘ f) ≫ e) := fun _ a ↦ by
  rw [lift_map_assoc, h]

end Defs

section Skew

variable {A M : C} [GrpObj M]

/-- A morphism `e : A ⊗ A ⟶ M` into a group object is *skew-symmetric* if exchanging the two
variables inverts it: `lift b a ≫ e = (lift a b ≫ e)⁻¹` for all `T`-valued points `a`, `b` of
`A`. -/
def IsSkewSymmetric (e : A ⊗ A ⟶ M) : Prop :=
  ∀ ⦃T : C⦄ (a b : T ⟶ A), lift b a ≫ e = (lift a b ≫ e)⁻¹

/-- Unfolding `IsSkewSymmetric`: `e` is skew-symmetric if and only if
`lift b a ≫ e = (lift a b ≫ e)⁻¹` for all `T`-valued points `a`, `b` of `A`. -/
theorem isSkewSymmetric_def {e : A ⊗ A ⟶ M} :
    IsSkewSymmetric e ↔ ∀ ⦃T : C⦄ (a b : T ⟶ A), lift b a ≫ e = (lift a b ≫ e)⁻¹ :=
  Iff.rfl

/-- A skew-symmetric morphism is inverted by exchanging the two points. -/
theorem IsSkewSymmetric.lift_swap {e : A ⊗ A ⟶ M} (h : IsSkewSymmetric e) {T : C}
    (a b : T ⟶ A) : lift b a ≫ e = (lift a b ≫ e)⁻¹ :=
  h a b

/-- Skew symmetry is a single identity, for the universal pair of points `fst A A`, `snd A A`:
exchanging the factors of `A ⊗ A` inverts `e`. -/
theorem isSkewSymmetric_iff {e : A ⊗ A ⟶ M} :
    IsSkewSymmetric e ↔ lift (snd A A) (fst A A) ≫ e = e⁻¹ := by
  refine ⟨fun h ↦ by simpa only [lift_fst_snd, Category.id_comp] using h (fst A A) (snd A A),
    fun h T a b ↦ ?_⟩
  have hab : lift b a = lift a b ≫ lift (snd A A) (fst A A) := by
    rw [comp_lift, lift_snd, lift_fst]
  rw [hab, Category.assoc, h, GrpObj.comp_inv]

/-- Postcomposing a skew-symmetric morphism with a homomorphism of group objects gives a
skew-symmetric morphism. -/
theorem IsSkewSymmetric.comp {N : C} [GrpObj N] {e : A ⊗ A ⟶ M} (h : IsSkewSymmetric e)
    (g : M ⟶ N) [IsMonHom g] : IsSkewSymmetric (e ≫ g) := fun _ a b ↦ by
  rw [← Category.assoc, h a b, GrpObj.inv_comp, Category.assoc]

/-- Precomposing a skew-symmetric morphism with `f ⊗ₘ f` gives a skew-symmetric morphism. -/
theorem IsSkewSymmetric.tensorHom_comp {A' : C} {e : A ⊗ A ⟶ M} (h : IsSkewSymmetric e)
    (f : A' ⟶ A) : IsSkewSymmetric ((f ⊗ₘ f) ≫ e) := fun _ a b ↦ by
  rw [lift_map_assoc, lift_map_assoc, h]

/-- A bilinear morphism `e : A ⊗ A ⟶ M` that is alternating is skew-symmetric: expanding
`1 = e(a * b, a * b)` by bilinearity gives `e(a, b) * e(b, a) = 1`. The converse fails: on
`(ℤ/2ℤ)²`, the `{±1}`-valued pairing `(a, b) ↦ (-1)^(a₁ b₁ + a₂ b₂)` is bilinear and
skew-symmetric, but not alternating. -/
theorem IsAlternating.isSkewSymmetric [MonObj A] {e : A ⊗ A ⟶ M} (ha : IsAlternating e)
    (hb : IsBilinear e) : IsSkewSymmetric e := fun _ a b ↦ by
  have h := ha (a * b)
  rw [hb.lift_mul_left, hb.lift_mul_right, hb.lift_mul_right, ha a, ha b,
    _root_.one_mul, _root_.mul_one] at h
  exact eq_inv_of_mul_eq_one_right h

end Skew

section Functor

variable (F : C ⥤ D) [F.Monoidal] {A B M : C}

/-- A monoidal functor between cartesian monoidal categories preserves bilinear morphisms: if
`e : A ⊗ B ⟶ M` is bilinear, so is `μ F A B ≫ F.map e : F.obj A ⊗ F.obj B ⟶ F.obj M`. -/
theorem IsBilinear.map [MonObj M] [MonObj A] [MonObj B] {e : A ⊗ B ⟶ M} (h : IsBilinear e) :
    IsBilinear (Functor.LaxMonoidal.μ F A B ≫ F.map e) := by
  rw [isBilinear_iff] at h ⊢
  constructor
  · rw [← Functor.Monoidal.μ_fst, ← Functor.Monoidal.μ_snd]
    simpa [F.map_mul, MonObj.comp_mul, comp_whiskerRight,
      -Functor.Monoidal.μ_fst, -Functor.Monoidal.μ_snd] using
      (Functor.LaxMonoidal.μ F A A ▷ F.obj B ≫ Functor.LaxMonoidal.μ F (A ⊗ A) B) ≫=
        congrArg F.map h.1
  · rw [← Functor.Monoidal.μ_fst, ← Functor.Monoidal.μ_snd]
    simpa [F.map_mul, MonObj.comp_mul, MonoidalCategory.whiskerLeft_comp,
      -Functor.Monoidal.μ_fst, -Functor.Monoidal.μ_snd] using
      (F.obj A ◁ Functor.LaxMonoidal.μ F B B ≫ Functor.LaxMonoidal.μ F A (B ⊗ B)) ≫=
        congrArg F.map h.2

/-- A monoidal functor between cartesian monoidal categories preserves alternating morphisms: if
`e : A ⊗ A ⟶ M` is alternating, so is `μ F A A ≫ F.map e`. -/
theorem IsAlternating.map [MonObj M] {e : A ⊗ A ⟶ M} (h : IsAlternating e) :
    IsAlternating (Functor.LaxMonoidal.μ F A A ≫ F.map e) := by
  rw [isAlternating_iff] at h ⊢
  rw [← F.map_id, Functor.Monoidal.lift_μ_assoc, ← F.map_comp, h, F.map_one]

/-- A monoidal functor between cartesian monoidal categories preserves skew-symmetric morphisms:
if `e : A ⊗ A ⟶ M` is skew-symmetric, so is `μ F A A ≫ F.map e`. -/
theorem IsSkewSymmetric.map [GrpObj M] {e : A ⊗ A ⟶ M} (h : IsSkewSymmetric e) :
    IsSkewSymmetric (Functor.LaxMonoidal.μ F A A ≫ F.map e) := by
  rw [isSkewSymmetric_iff] at h ⊢
  have hswap : lift (snd (F.obj A) (F.obj A)) (fst (F.obj A) (F.obj A)) ≫
      Functor.LaxMonoidal.μ F A A =
        Functor.LaxMonoidal.μ F A A ≫ F.map (lift (snd A A) (fst A A)) := by
    rw [← Functor.Monoidal.lift_μ, comp_lift_assoc, Functor.Monoidal.μ_snd,
      Functor.Monoidal.μ_fst]
  rw [reassoc_of% hswap, ← F.map_comp, h, Functor.map_inv', GrpObj.comp_inv]

end Functor

end TauCeti.CategoryTheory

namespace CategoryTheory.Functor

open TauCeti.CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {A B M : C}

/-- A faithful monoidal functor between cartesian monoidal categories reflects bilinear
morphisms. -/
theorem isBilinear_map_iff [F.Faithful] [MonObj M] [MonObj A] [MonObj B] {e : A ⊗ B ⟶ M} :
    IsBilinear (Functor.LaxMonoidal.μ F A B ≫ F.map e) ↔ IsBilinear e := by
  refine ⟨fun h ↦ ⟨fun a a' b ↦ F.map_injective ?_, fun a b b' ↦ F.map_injective ?_⟩,
    fun h ↦ h.map F⟩
  · simpa only [F.map_mul, F.map_comp, ← Functor.Monoidal.lift_μ_assoc] using
      h.lift_mul_left (F.map a) (F.map a') (F.map b)
  · simpa only [F.map_mul, F.map_comp, ← Functor.Monoidal.lift_μ_assoc] using
      h.lift_mul_right (F.map a) (F.map b) (F.map b')

/-- A faithful monoidal functor between cartesian monoidal categories reflects alternating
morphisms. -/
theorem isAlternating_map_iff [F.Faithful] [MonObj M] {e : A ⊗ A ⟶ M} :
    IsAlternating (Functor.LaxMonoidal.μ F A A ≫ F.map e) ↔ IsAlternating e := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map F⟩
  rw [isAlternating_iff] at h ⊢
  apply F.map_injective
  rwa [F.map_one, F.map_comp, ← Functor.Monoidal.lift_μ_assoc, F.map_id]

/-- A faithful monoidal functor between cartesian monoidal categories reflects skew-symmetric
morphisms. -/
theorem isSkewSymmetric_map_iff [F.Faithful] [GrpObj M] {e : A ⊗ A ⟶ M} :
    IsSkewSymmetric (Functor.LaxMonoidal.μ F A A ≫ F.map e) ↔ IsSkewSymmetric e := by
  refine ⟨fun h T a b ↦ F.map_injective ?_, fun h ↦ h.map F⟩
  simpa only [Functor.map_inv', F.map_comp, ← Functor.Monoidal.lift_μ_assoc] using
    h (F.map a) (F.map b)

end CategoryTheory.Functor
