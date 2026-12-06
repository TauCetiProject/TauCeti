/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import TauCeti.CategoryTheory.FiberedCategory.CartesianFunctor
public import TauCeti.CategoryTheory.FiberedCategory.Fibered.Basic

/-!
# Opposite duality for fibered categories and opfibrations

A functor `p : 𝒳 ⥤ 𝒮` is an opfibration when its opposite `p.op : 𝒳ᵒᵖ ⥤ 𝒮ᵒᵖ` is a fibered
category (`Functor.IsFibered p.op`). This file develops the opposite-category duality between
`p` and `p.op` across Mathlib's `FiberedCategory` API:

* `IsHomLift`: `p.op.IsHomLift f.op φ.op ↔ p.IsHomLift f φ` and the corresponding `unop` duality.
* `IsCartesian` / `IsCocartesian` and `IsStronglyCartesian` / `IsStronglyCocartesian`:
  cartesian morphisms for `p.op` correspond to cocartesian morphisms for `p`, and dually,
  together with compatibility of the induced universal maps and uniqueness isomorphisms.
* `IsPreFibered` / `IsFibered` for `p.op`: characterization of opfibrations in terms of
  existence and composition of (strongly) cocartesian lifts, together with chosen cocartesian
  pushforwards `IsPreFibered.pushforwardObj`, `IsPreFibered.pushforwardMap`, and
  `IsFibered.pushforwardPushforwardIso`.
* `Fiber.opEquivalence`: the canonical isomorphism-level equivalence
  `(Fiber p S)ᵒᵖ ≌ Fiber p.op (op S)`.
* `BasedCategory.op`, `BasedFunctor.op`, `BasedNatTrans.op`: opposite duality for categories,
  functors, and natural transformations over a base category, including preservation of
  cocartesian morphisms when `F.op.IsCartesian`.

## References

* [A. Grothendieck, M. Raynaud, *SGA 1*](https://arxiv.org/abs/math/0206203), Exposé VI
* [A. Vistoli, *Notes on Grothendieck topologies, fibered categories and descent
  theory*][vistoli2004], §3
* [Stacks Project, Tags 02XJ, 02XK](https://stacks.math.columbia.edu/tag/02XJ)
-/

public section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Category Opposite

namespace CategoryTheory

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}

namespace IsHomLift

/-- If `φ` lifts `f` through `p`, then `φ.op` lifts `f.op` through `p.op`. -/
instance op {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift f φ] :
    p.op.IsHomLift f.op φ.op := by
  subst_hom_lift p f φ
  exact IsHomLift.map (p := p.op) φ.op

/-- If `φ.op` lifts `f.op` through `p.op`, then `φ` lifts `f` through `p`. -/
lemma of_op {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) [p.op.IsHomLift f.op φ.op] :
    p.IsHomLift f φ := by
  refine of_fac p f φ (congrArg unop (codomain_eq p.op f.op φ.op))
    (congrArg unop (domain_eq p.op f.op φ.op)) ?_
  have h := congrArg Quiver.Hom.unop (fac p.op f.op φ.op)
  simpa [Functor.op_map] using h

/-- A morphism `φ.op` lifts `f.op` through `p.op` iff `φ` lifts `f` through `p`. -/
@[simp]
lemma op_iff {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) :
    p.op.IsHomLift f.op φ.op ↔ p.IsHomLift f φ :=
  ⟨fun _ => of_op f φ, fun _ => inferInstance⟩

/-- If `φ` lifts `f` through `p.op`, then `φ.unop` lifts `f.unop` through `p`. -/
instance unop {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (f : R ⟶ S) (φ : a ⟶ b) [p.op.IsHomLift f φ] :
    p.IsHomLift f.unop φ.unop := by
  have : p.op.IsHomLift f.unop.op φ.unop.op := ‹p.op.IsHomLift f φ›
  exact of_op f.unop φ.unop

/-- If `φ.unop` lifts `f.unop` through `p`, then `φ` lifts `f` through `p.op`. -/
lemma of_unop {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (f : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift f.unop φ.unop] :
    p.op.IsHomLift f φ :=
  IsHomLift.op f.unop φ.unop

/-- A morphism `φ.unop` lifts `f.unop` through `p` iff `φ` lifts `f` through `p.op`. -/
@[simp]
lemma unop_iff {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (f : R ⟶ S) (φ : a ⟶ b) :
    p.IsHomLift f.unop φ.unop ↔ p.op.IsHomLift f φ :=
  ⟨fun _ => of_unop f φ, fun _ => inferInstance⟩

end IsHomLift

namespace Functor

/-! ### Cartesian and cocartesian morphisms under opposite categories -/

section IsCartesianCocartesian

/-- A cocartesian morphism `φ` for `p` over `f` becomes cartesian for `p.op` over `f.op`. -/
instance IsCartesian.op_of_isCocartesian {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b)
    [p.IsCocartesian f φ] : p.op.IsCartesian f.op φ.op where
  universal_property {b'} φ' hφ' := by
    have : p.IsHomLift f φ'.unop := IsHomLift.unop f.op φ'
    refine ⟨(IsCocartesian.map p f φ φ'.unop).op, ⟨?_, ?_⟩, ?_⟩
    · exact IsHomLift.op (𝟙 S) (IsCocartesian.map p f φ φ'.unop)
    · exact Quiver.Hom.unop_inj (IsCocartesian.fac p f φ φ'.unop)
    · rintro χ ⟨hχ₁, hχ₂⟩
      have : p.IsHomLift (𝟙 S) χ.unop := IsHomLift.unop (𝟙 (op S)) χ
      exact Quiver.Hom.unop_inj
        (IsCocartesian.map_uniq p f φ φ'.unop χ.unop (congrArg Quiver.Hom.unop hχ₂))

/-- If `φ.op` is cartesian for `p.op` over `f.op`, then `φ` is cocartesian for `p` over `f`. -/
lemma IsCocartesian.of_isCartesian_op {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b)
    [p.op.IsCartesian f.op φ.op] : p.IsCocartesian f φ where
  toIsHomLift := IsHomLift.of_op f φ
  universal_property {b'} φ' hφ' := by
    have : p.op.IsHomLift f.op φ'.op := IsHomLift.op f φ'
    refine ⟨(IsCartesian.map p.op f.op φ.op φ'.op).unop, ⟨?_, ?_⟩, ?_⟩
    · exact IsHomLift.unop (𝟙 (op S)) (IsCartesian.map p.op f.op φ.op φ'.op)
    · exact Quiver.Hom.op_inj (IsCartesian.fac p.op f.op φ.op φ'.op)
    · rintro χ ⟨hχ₁, hχ₂⟩
      have : p.op.IsHomLift (𝟙 (op S)) χ.op := IsHomLift.op (𝟙 S) χ
      exact Quiver.Hom.op_inj
        (IsCartesian.map_uniq p.op f.op φ.op φ'.op χ.op (congrArg Quiver.Hom.op hχ₂))

/-- A morphism `φ.op` is cartesian for `p.op` over `f.op` iff `φ` is cocartesian for `p` over
`f`. -/
@[simp]
lemma isCartesian_op_iff {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) :
    p.op.IsCartesian f.op φ.op ↔ p.IsCocartesian f φ :=
  ⟨fun _ => IsCocartesian.of_isCartesian_op f φ, fun _ => inferInstance⟩

/-- A cartesian morphism `φ` for `p.op` over `f` becomes cocartesian for `p` over `f.unop`. -/
instance IsCocartesian.unop_of_isCartesian {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (f : R ⟶ S) (φ : a ⟶ b)
    [p.op.IsCartesian f φ] : p.IsCocartesian f.unop φ.unop := by
  have : p.op.IsCartesian f.unop.op φ.unop.op := ‹p.op.IsCartesian f φ›
  exact IsCocartesian.of_isCartesian_op f.unop φ.unop

/-- A morphism `φ.unop` is cocartesian for `p` over `f.unop` iff `φ` is cartesian for `p.op`
over `f`. -/
@[simp]
lemma isCocartesian_unop_iff {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (f : R ⟶ S) (φ : a ⟶ b) :
    p.IsCocartesian f.unop φ.unop ↔ p.op.IsCartesian f φ :=
  ⟨fun _ => IsCartesian.op_of_isCocartesian f.unop φ.unop, fun _ => inferInstance⟩

/-- A cartesian morphism `φ` for `p` over `f` becomes cocartesian for `p.op` over `f.op`. -/
instance IsCocartesian.op_of_isCartesian {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b)
    [p.IsCartesian f φ] : p.op.IsCocartesian f.op φ.op where
  universal_property {a'} φ' hφ' := by
    have : p.IsHomLift f φ'.unop := IsHomLift.unop f.op φ'
    refine ⟨(IsCartesian.map p f φ φ'.unop).op, ⟨?_, ?_⟩, ?_⟩
    · exact IsHomLift.op (𝟙 R) (IsCartesian.map p f φ φ'.unop)
    · exact Quiver.Hom.unop_inj (IsCartesian.fac p f φ φ'.unop)
    · rintro χ ⟨hχ₁, hχ₂⟩
      have : p.IsHomLift (𝟙 R) χ.unop := IsHomLift.unop (𝟙 (op R)) χ
      exact Quiver.Hom.unop_inj
        (IsCartesian.map_uniq p f φ φ'.unop χ.unop (congrArg Quiver.Hom.unop hχ₂))

/-- If `φ.op` is cocartesian for `p.op` over `f.op`, then `φ` is cartesian for `p` over `f`. -/
lemma IsCartesian.of_isCocartesian_op {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b)
    [p.op.IsCocartesian f.op φ.op] : p.IsCartesian f φ where
  toIsHomLift := IsHomLift.of_op f φ
  universal_property {a'} φ' hφ' := by
    have : p.op.IsHomLift f.op φ'.op := IsHomLift.op f φ'
    refine ⟨(IsCocartesian.map p.op f.op φ.op φ'.op).unop, ⟨?_, ?_⟩, ?_⟩
    · exact IsHomLift.unop (𝟙 (op R)) (IsCocartesian.map p.op f.op φ.op φ'.op)
    · exact Quiver.Hom.op_inj (IsCocartesian.fac p.op f.op φ.op φ'.op)
    · rintro χ ⟨hχ₁, hχ₂⟩
      have : p.op.IsHomLift (𝟙 (op R)) χ.op := IsHomLift.op (𝟙 R) χ
      exact Quiver.Hom.op_inj
        (IsCocartesian.map_uniq p.op f.op φ.op φ'.op χ.op (congrArg Quiver.Hom.op hχ₂))

/-- A morphism `φ.op` is cocartesian for `p.op` over `f.op` iff `φ` is cartesian for `p` over
`f`. -/
@[simp]
lemma isCocartesian_op_iff {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) :
    p.op.IsCocartesian f.op φ.op ↔ p.IsCartesian f φ :=
  ⟨fun _ => IsCartesian.of_isCocartesian_op f φ, fun _ => inferInstance⟩

/-- A cocartesian morphism `φ` for `p.op` over `f` becomes cartesian for `p` over `f.unop`. -/
instance IsCartesian.unop_of_isCocartesian {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (f : R ⟶ S) (φ : a ⟶ b)
    [p.op.IsCocartesian f φ] : p.IsCartesian f.unop φ.unop := by
  have : p.op.IsCocartesian f.unop.op φ.unop.op := ‹p.op.IsCocartesian f φ›
  exact IsCartesian.of_isCocartesian_op f.unop φ.unop

/-- A morphism `φ.unop` is cartesian for `p` over `f.unop` iff `φ` is cocartesian for `p.op`
over `f`. -/
@[simp]
lemma isCartesian_unop_iff {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (f : R ⟶ S) (φ : a ⟶ b) :
    p.IsCartesian f.unop φ.unop ↔ p.op.IsCocartesian f φ :=
  ⟨fun _ => IsCocartesian.op_of_isCartesian f.unop φ.unop, fun _ => inferInstance⟩

/-- The cartesian universal map for `p.op` is the opposite of the cocartesian universal map
for `p`. -/
@[simp]
lemma IsCartesian.map_op {R S : 𝒮} {a b b' : 𝒳} (f : R ⟶ S) (φ : a ⟶ b)
    [p.IsCocartesian f φ] (φ' : a ⟶ b') [p.IsHomLift f φ'] :
    IsCartesian.map p.op f.op φ.op φ'.op = (IsCocartesian.map p f φ φ').op := by
  symm
  have : p.op.IsHomLift (𝟙 (op S)) (IsCocartesian.map p f φ φ').op :=
    IsHomLift.op (𝟙 S) (IsCocartesian.map p f φ φ')
  apply IsCartesian.map_uniq
  exact Quiver.Hom.unop_inj (IsCocartesian.fac p f φ φ')

/-- The cocartesian universal map for `p.op` is the opposite of the cartesian universal map
for `p`. -/
@[simp]
lemma IsCocartesian.map_op {R S : 𝒮} {a a' b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b)
    [p.IsCartesian f φ] (φ' : a' ⟶ b) [p.IsHomLift f φ'] :
    IsCocartesian.map p.op f.op φ.op φ'.op = (IsCartesian.map p f φ φ').op := by
  symm
  have : p.op.IsHomLift (𝟙 (op R)) (IsCartesian.map p f φ φ').op :=
    IsHomLift.op (𝟙 R) (IsCartesian.map p f φ φ')
  apply IsCocartesian.map_uniq
  exact Quiver.Hom.unop_inj (IsCartesian.fac p f φ φ')

/-- The cartesian domain uniqueness isomorphism for `p.op` is the opposite of the cocartesian
codomain uniqueness isomorphism for `p`. -/
@[simp]
lemma IsCartesian.domainUniqueUpToIso_op {R S : 𝒮} {a b b' : 𝒳} (f : R ⟶ S) (φ : a ⟶ b)
    (φ' : a ⟶ b') [p.IsCocartesian f φ] [p.IsCocartesian f φ'] :
    IsCartesian.domainUniqueUpToIso p.op f.op φ.op φ'.op =
      (IsCocartesian.codomainUniqueUpToIso p f φ φ').op := by
  ext
  simp [IsCocartesian.codomainUniqueUpToIso]

/-- The cocartesian codomain uniqueness isomorphism for `p.op` is the opposite of the cartesian
domain uniqueness isomorphism for `p`. -/
@[simp]
lemma IsCocartesian.codomainUniqueUpToIso_op {R S : 𝒮} {a a' b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b)
    (φ' : a' ⟶ b) [p.IsCartesian f φ] [p.IsCartesian f φ'] :
    IsCocartesian.codomainUniqueUpToIso p.op f.op φ.op φ'.op =
      (IsCartesian.domainUniqueUpToIso p f φ φ').op := by
  ext
  simp [IsCocartesian.codomainUniqueUpToIso]

end IsCartesianCocartesian

/-! ### Strongly cartesian and strongly cocartesian morphisms under opposite categories -/

section IsStronglyCartesianCocartesian

/-- A strongly cocartesian morphism `φ` for `p` over `f` becomes strongly cartesian for `p.op`
over `f.op`. -/
instance IsStronglyCartesian.op_of_isStronglyCocartesian {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S)
    (φ : a ⟶ b) [p.IsStronglyCocartesian f φ] : p.op.IsStronglyCartesian f.op φ.op where
  universal_property' {b'} g φ' hφ' := by
    have : p.IsHomLift (f ≫ g.unop) φ'.unop := IsHomLift.unop (g ≫ f.op) φ'
    refine ⟨(IsStronglyCocartesian.map p f φ (f' := f ≫ g.unop) rfl φ'.unop).op,
      ⟨?_, ?_⟩, ?_⟩
    · exact IsHomLift.op g.unop (IsStronglyCocartesian.map p f φ rfl φ'.unop)
    · exact Quiver.Hom.unop_inj (IsStronglyCocartesian.fac p f φ rfl φ'.unop)
    · rintro χ ⟨hχ₁, hχ₂⟩
      have : p.IsHomLift g.unop χ.unop := IsHomLift.unop g χ
      exact Quiver.Hom.unop_inj
        (IsStronglyCocartesian.map_uniq p f φ rfl φ'.unop χ.unop (congrArg Quiver.Hom.unop hχ₂))

/-- If `φ.op` is strongly cartesian for `p.op` over `f.op`, then `φ` is strongly cocartesian
for `p` over `f`. -/
lemma IsStronglyCocartesian.of_isStronglyCartesian_op {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S)
    (φ : a ⟶ b) [p.op.IsStronglyCartesian f.op φ.op] : p.IsStronglyCocartesian f φ where
  toIsHomLift := IsHomLift.of_op f φ
  universal_property' {b'} g φ' hφ' := by
    have : p.op.IsHomLift (g.op ≫ f.op) φ'.op := IsHomLift.op (f ≫ g) φ'
    refine ⟨(IsStronglyCartesian.map p.op f.op φ.op (g := g.op) rfl φ'.op).unop, ⟨?_, ?_⟩, ?_⟩
    · exact IsHomLift.unop g.op (IsStronglyCartesian.map p.op f.op φ.op rfl φ'.op)
    · exact Quiver.Hom.op_inj (IsStronglyCartesian.fac p.op f.op φ.op rfl φ'.op)
    · rintro χ ⟨hχ₁, hχ₂⟩
      have : p.op.IsHomLift g.op χ.op := IsHomLift.op g χ
      exact Quiver.Hom.op_inj
        (IsStronglyCartesian.map_uniq p.op f.op φ.op rfl φ'.op χ.op (congrArg Quiver.Hom.op hχ₂))

/-- A morphism `φ.op` is strongly cartesian for `p.op` over `f.op` iff `φ` is strongly
cocartesian for `p` over `f`. -/
@[simp]
lemma isStronglyCartesian_op_iff {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) :
    p.op.IsStronglyCartesian f.op φ.op ↔ p.IsStronglyCocartesian f φ :=
  ⟨fun _ => IsStronglyCocartesian.of_isStronglyCartesian_op f φ, fun _ => inferInstance⟩

/-- A strongly cartesian morphism `φ` for `p.op` over `f` becomes strongly cocartesian for `p`
over `f.unop`. -/
instance IsStronglyCocartesian.unop_of_isStronglyCartesian {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (f : R ⟶ S)
    (φ : a ⟶ b) [p.op.IsStronglyCartesian f φ] : p.IsStronglyCocartesian f.unop φ.unop := by
  have : p.op.IsStronglyCartesian f.unop.op φ.unop.op := ‹p.op.IsStronglyCartesian f φ›
  exact IsStronglyCocartesian.of_isStronglyCartesian_op f.unop φ.unop

/-- A morphism `φ.unop` is strongly cocartesian for `p` over `f.unop` iff `φ` is strongly
cartesian for `p.op` over `f`. -/
@[simp]
lemma isStronglyCocartesian_unop_iff {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (f : R ⟶ S) (φ : a ⟶ b) :
    p.IsStronglyCocartesian f.unop φ.unop ↔ p.op.IsStronglyCartesian f φ :=
  ⟨fun _ => IsStronglyCartesian.op_of_isStronglyCocartesian f.unop φ.unop, fun _ => inferInstance⟩

/-- A strongly cartesian morphism `φ` for `p` over `f` becomes strongly cocartesian for `p.op`
over `f.op`. -/
instance IsStronglyCocartesian.op_of_isStronglyCartesian {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S)
    (φ : a ⟶ b) [p.IsStronglyCartesian f φ] : p.op.IsStronglyCocartesian f.op φ.op where
  universal_property' {a'} g φ' hφ' := by
    have : p.IsHomLift (g.unop ≫ f) φ'.unop := IsHomLift.unop (f.op ≫ g) φ'
    refine ⟨(IsStronglyCartesian.map p f φ (f' := g.unop ≫ f) rfl φ'.unop).op,
      ⟨?_, ?_⟩, ?_⟩
    · exact IsHomLift.op g.unop (IsStronglyCartesian.map p f φ rfl φ'.unop)
    · exact Quiver.Hom.unop_inj (IsStronglyCartesian.fac p f φ rfl φ'.unop)
    · rintro χ ⟨hχ₁, hχ₂⟩
      have : p.IsHomLift g.unop χ.unop := IsHomLift.unop g χ
      exact Quiver.Hom.unop_inj
        (IsStronglyCartesian.map_uniq p f φ rfl φ'.unop χ.unop (congrArg Quiver.Hom.unop hχ₂))

/-- If `φ.op` is strongly cocartesian for `p.op` over `f.op`, then `φ` is strongly cartesian
for `p` over `f`. -/
lemma IsStronglyCartesian.of_isStronglyCocartesian_op {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S)
    (φ : a ⟶ b) [p.op.IsStronglyCocartesian f.op φ.op] : p.IsStronglyCartesian f φ where
  toIsHomLift := IsHomLift.of_op f φ
  universal_property' {a'} g φ' hφ' := by
    have : p.op.IsHomLift (f.op ≫ g.op) φ'.op := IsHomLift.op (g ≫ f) φ'
    refine ⟨(IsStronglyCocartesian.map p.op f.op φ.op (g := g.op) rfl φ'.op).unop, ⟨?_, ?_⟩, ?_⟩
    · exact IsHomLift.unop g.op (IsStronglyCocartesian.map p.op f.op φ.op rfl φ'.op)
    · exact Quiver.Hom.op_inj (IsStronglyCocartesian.fac p.op f.op φ.op rfl φ'.op)
    · rintro χ ⟨hχ₁, hχ₂⟩
      have : p.op.IsHomLift g.op χ.op := IsHomLift.op g χ
      exact Quiver.Hom.op_inj
        (IsStronglyCocartesian.map_uniq p.op f.op φ.op rfl φ'.op χ.op (congrArg Quiver.Hom.op hχ₂))

/-- A morphism `φ.op` is strongly cocartesian for `p.op` over `f.op` iff `φ` is strongly
cartesian for `p` over `f`. -/
@[simp]
lemma isStronglyCocartesian_op_iff {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) :
    p.op.IsStronglyCocartesian f.op φ.op ↔ p.IsStronglyCartesian f φ :=
  ⟨fun _ => IsStronglyCartesian.of_isStronglyCocartesian_op f φ, fun _ => inferInstance⟩

/-- A strongly cocartesian morphism `φ` for `p.op` over `f` becomes strongly cartesian for `p`
over `f.unop`. -/
instance IsStronglyCartesian.unop_of_isStronglyCocartesian {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (f : R ⟶ S)
    (φ : a ⟶ b) [p.op.IsStronglyCocartesian f φ] : p.IsStronglyCartesian f.unop φ.unop := by
  have : p.op.IsStronglyCocartesian f.unop.op φ.unop.op := ‹p.op.IsStronglyCocartesian f φ›
  exact IsStronglyCartesian.of_isStronglyCocartesian_op f.unop φ.unop

/-- A morphism `φ.unop` is strongly cartesian for `p` over `f.unop` iff `φ` is strongly
cocartesian for `p.op` over `f`. -/
@[simp]
lemma isStronglyCartesian_unop_iff {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (f : R ⟶ S) (φ : a ⟶ b) :
    p.IsStronglyCartesian f.unop φ.unop ↔ p.op.IsStronglyCocartesian f φ :=
  ⟨fun _ => IsStronglyCocartesian.op_of_isStronglyCartesian f.unop φ.unop, fun _ => inferInstance⟩

/-- The strongly cartesian universal map for `p.op` is the opposite of the strongly cocartesian
universal map for `p`. -/
lemma IsStronglyCartesian.map_op {R S S' : 𝒮} {a b b' : 𝒳} {f : R ⟶ S} {g : S ⟶ S'}
    {f' : R ⟶ S'} (hf' : f' = f ≫ g) (φ : a ⟶ b) [p.IsStronglyCocartesian f φ] (φ' : a ⟶ b')
    [p.IsHomLift f' φ'] :
    IsStronglyCartesian.map p.op f.op φ.op (g := g.op) (f' := f'.op) (by rw [hf', op_comp]) φ'.op =
      (IsStronglyCocartesian.map p f φ hf' φ').op := by
  symm
  have : p.op.IsHomLift g.op (IsStronglyCocartesian.map p f φ hf' φ').op :=
    IsHomLift.op g (IsStronglyCocartesian.map p f φ hf' φ')
  apply IsStronglyCartesian.map_uniq
  exact Quiver.Hom.unop_inj (IsStronglyCocartesian.fac p f φ hf' φ')

/-- The strongly cocartesian universal map for `p.op` is the opposite of the strongly cartesian
universal map for `p`. -/
lemma IsStronglyCocartesian.map_op {R' R S : 𝒮} {a' a b : 𝒳} {f : R ⟶ S} {g : R' ⟶ R}
    {f' : R' ⟶ S} (hf' : f' = g ≫ f) (φ : a ⟶ b) [p.IsStronglyCartesian f φ] (φ' : a' ⟶ b)
    [p.IsHomLift f' φ'] :
    IsStronglyCocartesian.map p.op f.op φ.op (g := g.op) (f' := f'.op)
        (by rw [hf', op_comp]) φ'.op =
      (IsStronglyCartesian.map p f φ hf' φ').op := by
  symm
  have : p.op.IsHomLift g.op (IsStronglyCartesian.map p f φ hf' φ').op :=
    IsHomLift.op g (IsStronglyCartesian.map p f φ hf' φ')
  apply IsStronglyCocartesian.map_uniq
  exact Quiver.Hom.unop_inj (IsStronglyCartesian.fac p f φ hf' φ')

/-- The strongly cartesian domain isomorphism over a base isomorphism for `p.op` is the opposite
of the strongly cocartesian codomain isomorphism for `p`. -/
lemma IsStronglyCartesian.domainIsoOfBaseIso_op {R S S' : 𝒮} {a b b' : 𝒳} {f : R ⟶ S}
    {f' : R ⟶ S'} {g : S ≅ S'} (h : f' = f ≫ g.hom) (φ : a ⟶ b) (φ' : a ⟶ b')
    [p.IsStronglyCocartesian f φ] [p.IsStronglyCocartesian f' φ'] :
    IsStronglyCartesian.domainIsoOfBaseIso p.op (f := f.op) (f' := f'.op) (g := g.op)
        (by rw [h, op_comp]; rfl) φ.op φ'.op =
      (IsStronglyCocartesian.codomainIsoOfBaseIso p h φ φ').op := by
  ext
  simp [IsStronglyCocartesian.codomainIsoOfBaseIso, IsStronglyCartesian.map_op h φ φ']

/-- The strongly cocartesian codomain isomorphism over a base isomorphism for `p.op` is the opposite
of the strongly cartesian domain isomorphism for `p`. -/
lemma IsStronglyCocartesian.codomainIsoOfBaseIso_op {R R' S : 𝒮} {a a' b : 𝒳} {f : R ⟶ S}
    {f' : R' ⟶ S} {g : R' ≅ R} (h : f' = g.hom ≫ f) (φ : a ⟶ b) (φ' : a' ⟶ b)
    [p.IsStronglyCartesian f φ] [p.IsStronglyCartesian f' φ'] :
    IsStronglyCocartesian.codomainIsoOfBaseIso p.op (f := f.op) (f' := f'.op) (g := g.op)
        (by rw [h, op_comp]; rfl) φ.op φ'.op =
      (IsStronglyCartesian.domainIsoOfBaseIso p h φ φ').op := by
  ext
  simp [IsStronglyCocartesian.codomainIsoOfBaseIso, IsStronglyCocartesian.map_op h φ φ']

end IsStronglyCartesianCocartesian

/-! ### Prefibered and fibered opposite functors (opfibrations) -/

section Opfibration

/-- `p.op` is prefibered iff every morphism `f : p.obj a ⟶ S` in `𝒮` admits a cocartesian
lift out of `a`. -/
lemma IsPreFibered.op_iff (p : 𝒳 ⥤ 𝒮) :
    p.op.IsPreFibered ↔
      ∀ {a : 𝒳} {S : 𝒮} (f : p.obj a ⟶ S), ∃ (b : 𝒳) (φ : a ⟶ b), p.IsCocartesian f φ := by
  constructor
  · intro _ a S f
    obtain ⟨b, φ, hφ⟩ := IsPreFibered.exists_isCartesian' (p := p.op) (a := op a) (R := op S) f.op
    exact ⟨b.unop, φ.unop, IsCocartesian.unop_of_isCartesian f.op φ⟩
  · intro h
    refine ⟨fun {a R} f => ?_⟩
    obtain ⟨b, φ, hφ⟩ := h f.unop
    exact ⟨op b, φ.op, IsCartesian.op_of_isCocartesian f.unop φ⟩

/-- Given `[p.op.IsPreFibered]` and `f : R ⟶ S` with `p.obj a = R`, there exists a cocartesian
lift of `f` with domain `a`. -/
lemma IsPreFibered.exists_isCocartesian (p : 𝒳 ⥤ 𝒮) [p.op.IsPreFibered] {a : 𝒳} {R S : 𝒮}
    (ha : p.obj a = R) (f : R ⟶ S) : ∃ (b : 𝒳) (φ : a ⟶ b), p.IsCocartesian f φ := by
  subst ha
  exact (IsPreFibered.op_iff p).mp inferInstance f

section Pushforward

variable [p.op.IsPreFibered] {R S : 𝒮} {a : 𝒳} (ha : p.obj a = R) (f : R ⟶ S)

/-- A chosen codomain for a cocartesian lift of `f : R ⟶ S` with domain `a` over `R`, obtained
via `IsPreFibered.pullbackObj` on `p.op`. -/
noncomputable def IsPreFibered.pushforwardObj : 𝒳 :=
  (IsPreFibered.pullbackObj (p := p.op) (congrArg op ha) f.op).unop

/-- A chosen cocartesian lift of `f : R ⟶ S` with domain `a` over `R`, obtained via
`IsPreFibered.pullbackMap` on `p.op`. -/
noncomputable def IsPreFibered.pushforwardMap : a ⟶ IsPreFibered.pushforwardObj ha f :=
  (IsPreFibered.pullbackMap (p := p.op) (congrArg op ha) f.op).unop

instance IsPreFibered.pushforwardMap_isCocartesian :
    p.IsCocartesian f (IsPreFibered.pushforwardMap ha f) :=
  IsCocartesian.unop_of_isCartesian f.op
    (IsPreFibered.pullbackMap (p := p.op) (congrArg op ha) f.op)

lemma IsPreFibered.pushforwardObj_proj : p.obj (IsPreFibered.pushforwardObj ha f) = S :=
  congrArg unop (IsPreFibered.pullbackObj_proj (p := p.op) (congrArg op ha) f.op)

end Pushforward

/-- When `p.op` is fibered, every cocartesian morphism for `p` is strongly cocartesian. -/
instance IsFibered.isStronglyCocartesian_of_isCocartesian (p : 𝒳 ⥤ 𝒮) [p.op.IsFibered]
    {R S : 𝒮} (f : R ⟶ S) {a b : 𝒳} (φ : a ⟶ b) [p.IsCocartesian f φ] :
    p.IsStronglyCocartesian f φ := by
  have : p.op.IsStronglyCartesian f.op φ.op := inferInstance
  exact IsStronglyCocartesian.of_isStronglyCartesian_op f φ

/-- `p.op` is fibered iff `p.op` is prefibered and cocartesian morphisms for `p` are closed under
composition. -/
lemma IsFibered.op_iff (p : 𝒳 ⥤ 𝒮) :
    p.op.IsFibered ↔
      p.op.IsPreFibered ∧
        ∀ {R S T : 𝒮} (f : R ⟶ S) (g : S ⟶ T) {a b c : 𝒳} (φ : a ⟶ b) (ψ : b ⟶ c)
          [p.IsCocartesian f φ] [p.IsCocartesian g ψ], p.IsCocartesian (f ≫ g) (φ ≫ ψ) := by
  constructor
  · intro _
    refine ⟨inferInstance, ?_⟩
    intro R S T f g a b c φ ψ _ _
    exact inferInstance
  · rintro ⟨_, hcomp⟩
    refine { toIsPreFibered := inferInstance, comp := ?_ }
    intro R S T f g a b c φ ψ _ _
    have : p.IsCocartesian (f ≫ g).unop (φ ≫ ψ).unop :=
      hcomp g.unop f.unop ψ.unop φ.unop
    exact IsCartesian.op_of_isCocartesian (f ≫ g).unop (φ ≫ ψ).unop

/-- Given `[p.op.IsFibered]` and `f : R ⟶ S` with `p.obj a = R`, there exists a strongly
cocartesian lift of `f` with domain `a`. -/
lemma IsFibered.exists_isStronglyCocartesian (p : 𝒳 ⥤ 𝒮) [p.op.IsFibered] {a : 𝒳} {R S : 𝒮}
    (ha : p.obj a = R) (f : R ⟶ S) : ∃ (b : 𝒳) (φ : a ⟶ b), p.IsStronglyCocartesian f φ := by
  obtain ⟨b, φ, hφ⟩ := IsPreFibered.exists_isCocartesian p ha f
  exact ⟨b, φ, inferInstance⟩

/-- `p.op` is fibered iff every morphism out of the image of an object admits a strongly
cocartesian lift. -/
lemma IsFibered.op_iff_exists_isStronglyCocartesian (p : 𝒳 ⥤ 𝒮) :
    p.op.IsFibered ↔
      ∀ (a : 𝒳) (S : 𝒮) (f : p.obj a ⟶ S),
        ∃ (b : 𝒳) (φ : a ⟶ b), p.IsStronglyCocartesian f φ := by
  rw [IsFibered.iff_exists_isStronglyCartesian]
  constructor
  · intro h a S f
    obtain ⟨b, φ, hφ⟩ := h (op a) (op S) f.op
    exact ⟨b.unop, φ.unop, IsStronglyCocartesian.unop_of_isStronglyCartesian f.op φ⟩
  · intro h a S f
    obtain ⟨b, φ, hφ⟩ := h a.unop S.unop f.unop
    exact ⟨op b, φ.op, IsStronglyCartesian.op_of_isStronglyCocartesian f.unop φ⟩

/-- If `p` admits strongly cocartesian lifts for all morphisms out of images of objects, then any
cocartesian morphism for `p` is strongly cocartesian. -/
lemma IsFibered.isStronglyCocartesian_of_exists_isCocartesian (p : 𝒳 ⥤ 𝒮)
    (h : ∀ (a : 𝒳) (S : 𝒮) (f : p.obj a ⟶ S),
      ∃ (b : 𝒳) (φ : a ⟶ b), p.IsStronglyCocartesian f φ)
    {R S : 𝒮} (f : R ⟶ S) {a b : 𝒳} (φ : a ⟶ b) [p.IsCocartesian f φ] :
    p.IsStronglyCocartesian f φ :=
  letI : p.op.IsFibered := (IsFibered.op_iff_exists_isStronglyCocartesian p).mpr h
  inferInstance

/-- Given `a` over `R` and composable arrows `R —f→ S —g→ T`, the canonical isomorphism between
the cocartesian pushforward along `f ≫ g` and the iterated cocartesian pushforward. -/
noncomputable def IsFibered.pushforwardPushforwardIso {p : 𝒳 ⥤ 𝒮} [p.op.IsFibered]
    {R S T : 𝒮} {a : 𝒳} (ha : p.obj a = R) (f : R ⟶ S) (g : S ⟶ T) :
    IsPreFibered.pushforwardObj ha (f ≫ g) ≅
      IsPreFibered.pushforwardObj (IsPreFibered.pushforwardObj_proj ha f) g :=
  IsCocartesian.codomainUniqueUpToIso p (f ≫ g) (IsPreFibered.pushforwardMap ha (f ≫ g))
    (IsPreFibered.pushforwardMap ha f ≫
      IsPreFibered.pushforwardMap (IsPreFibered.pushforwardObj_proj ha f) g)

@[reassoc (attr := simp)]
lemma IsFibered.pushforwardMap_comp_pushforwardPushforwardIso_hom {p : 𝒳 ⥤ 𝒮} [p.op.IsFibered]
    {R S T : 𝒮} {a : 𝒳} (ha : p.obj a = R) (f : R ⟶ S) (g : S ⟶ T) :
    IsPreFibered.pushforwardMap ha (f ≫ g) ≫
        (IsFibered.pushforwardPushforwardIso ha f g).hom =
      IsPreFibered.pushforwardMap ha f ≫
        IsPreFibered.pushforwardMap (IsPreFibered.pushforwardObj_proj ha f) g := by
  simp only [IsFibered.pushforwardPushforwardIso, IsCocartesian.codomainUniqueUpToIso]
  exact IsCocartesian.fac p (f ≫ g) (IsPreFibered.pushforwardMap ha (f ≫ g)) _

@[reassoc (attr := simp)]
lemma IsFibered.pushforwardMap_comp_pushforwardPushforwardIso_inv {p : 𝒳 ⥤ 𝒮} [p.op.IsFibered]
    {R S T : 𝒮} {a : 𝒳} (ha : p.obj a = R) (f : R ⟶ S) (g : S ⟶ T) :
    IsPreFibered.pushforwardMap ha f ≫
        IsPreFibered.pushforwardMap (IsPreFibered.pushforwardObj_proj ha f) g ≫
        (IsFibered.pushforwardPushforwardIso ha f g).inv =
      IsPreFibered.pushforwardMap ha (f ≫ g) := by
  rw [← Category.assoc]
  simp only [IsFibered.pushforwardPushforwardIso, IsCocartesian.codomainUniqueUpToIso]
  exact IsCocartesian.fac p (f ≫ g) _ (IsPreFibered.pushforwardMap ha (f ≫ g))

end Opfibration

/-! ### Opposite fibers -/

namespace Fiber

/-- The canonical functor `(Fiber p S)ᵒᵖ ⥤ Fiber p.op (op S)`. -/
-- Exposed: the statements of `fiberInclusion_map_opFunctor_map`, `opEquivalence_unitIso`, and
-- `opEquivalence_counitIso` only typecheck when `opFunctor` unfolds.
@[expose]
def opFunctor (p : 𝒳 ⥤ 𝒮) (S : 𝒮) : (Fiber p S)ᵒᵖ ⥤ Fiber p.op (op S) where
  obj x := mk (congrArg op x.unop.property)
  map φ :=
    have : p.IsHomLift (𝟙 S) φ.unop.val := φ.unop.property
    ⟨φ.unop.val.op, IsHomLift.op (𝟙 S) φ.unop.val⟩

/-- The canonical functor `Fiber p.op (op S) ⥤ (Fiber p S)ᵒᵖ`. -/
-- Exposed: the statements of `fiberInclusion_map_unopFunctor_map`, `opEquivalence_unitIso`, and
-- `opEquivalence_counitIso` only typecheck when `unopFunctor` unfolds.
@[expose]
def unopFunctor (p : 𝒳 ⥤ 𝒮) (S : 𝒮) : Fiber p.op (op S) ⥤ (Fiber p S)ᵒᵖ where
  obj x := op (mk (congrArg unop x.property))
  map φ :=
    have : p.op.IsHomLift (𝟙 (op S)) φ.val := φ.property
    op ⟨φ.val.unop, IsHomLift.unop (𝟙 (op S)) φ.val⟩

@[simp]
lemma fiberInclusion_obj_opFunctor_obj (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (x : (Fiber p S)ᵒᵖ) :
    fiberInclusion.obj ((opFunctor p S).obj x) = op (fiberInclusion.obj x.unop) :=
  rfl

@[simp]
lemma fiberInclusion_map_opFunctor_map (p : 𝒳 ⥤ 𝒮) (S : 𝒮) {x y : (Fiber p S)ᵒᵖ} (φ : x ⟶ y) :
    fiberInclusion.map ((opFunctor p S).map φ) = (fiberInclusion.map φ.unop).op :=
  rfl

@[simp]
lemma fiberInclusion_obj_unopFunctor_obj (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (x : Fiber p.op (op S)) :
    fiberInclusion.obj ((unopFunctor p S).obj x).unop = (fiberInclusion.obj x).unop :=
  rfl

@[simp]
lemma fiberInclusion_map_unopFunctor_map (p : 𝒳 ⥤ 𝒮) (S : 𝒮) {x y : Fiber p.op (op S)}
    (φ : x ⟶ y) :
    fiberInclusion.map ((unopFunctor p S).map φ).unop = (fiberInclusion.map φ).unop :=
  rfl

@[simp]
lemma opFunctor_comp_unopFunctor (p : 𝒳 ⥤ 𝒮) (S : 𝒮) :
    opFunctor p S ⋙ unopFunctor p S = 𝟭 (Fiber p S)ᵒᵖ :=
  rfl

@[simp]
lemma unopFunctor_comp_opFunctor (p : 𝒳 ⥤ 𝒮) (S : 𝒮) :
    unopFunctor p S ⋙ opFunctor p S = 𝟭 (Fiber p.op (op S)) :=
  rfl

lemma opFunctor_comp_fiberInclusion (p : 𝒳 ⥤ 𝒮) (S : 𝒮) :
    opFunctor p S ⋙ fiberInclusion = (fiberInclusion (p := p) (S := S)).op :=
  rfl

lemma unopFunctor_comp_fiberInclusion (p : 𝒳 ⥤ 𝒮) (S : 𝒮) :
    unopFunctor p S ⋙ (fiberInclusion (p := p) (S := S)).op = fiberInclusion :=
  rfl

/-- The canonical equivalence `(Fiber p S)ᵒᵖ ≌ Fiber p.op (op S)`. -/
-- Exposed: the statements of `opEquivalence_unitIso` and `opEquivalence_counitIso` only
-- typecheck when `opEquivalence` unfolds.
@[expose]
def opEquivalence (p : 𝒳 ⥤ 𝒮) (S : 𝒮) : (Fiber p S)ᵒᵖ ≌ Fiber p.op (op S) where
  functor := opFunctor p S
  inverse := unopFunctor p S
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := by
    -- `opFunctor p S ⋙ unopFunctor p S` and `unopFunctor p S ⋙ opFunctor p S` are
    -- definitionally `𝟭`, so the `Iso.refl _` unit and counit components are `𝟙`.
    change (opFunctor p S).map (𝟙 X) ≫ 𝟙 ((opFunctor p S).obj X) = 𝟙 ((opFunctor p S).obj X)
    rw [Functor.map_id, Category.comp_id]

@[simp]
lemma opEquivalence_functor (p : 𝒳 ⥤ 𝒮) (S : 𝒮) :
    (opEquivalence p S).functor = opFunctor p S :=
  (rfl)

@[simp]
lemma opEquivalence_inverse (p : 𝒳 ⥤ 𝒮) (S : 𝒮) :
    (opEquivalence p S).inverse = unopFunctor p S :=
  (rfl)

@[simp]
lemma opEquivalence_unitIso (p : 𝒳 ⥤ 𝒮) (S : 𝒮) :
    (opEquivalence p S).unitIso = Iso.refl _ :=
  (rfl)

@[simp]
lemma opEquivalence_counitIso (p : 𝒳 ⥤ 𝒮) (S : 𝒮) :
    (opEquivalence p S).counitIso = Iso.refl _ :=
  (rfl)

end Fiber

end Functor

/-! ### Opposite based categories, functors, and natural transformations -/

namespace BasedCategory

/-- The opposite of a based category over `𝒮`, viewed as a based category over `𝒮ᵒᵖ`. -/
-- The body is exposed so `𝒳.op.obj` and `𝒳.op.p` reduce definitionally in `BasedFunctor` types.
@[expose]
def op (𝒳 : BasedCategory.{v₂, u₂} 𝒮) : BasedCategory.{v₂, u₂} 𝒮ᵒᵖ where
  obj := 𝒳.objᵒᵖ
  p := 𝒳.p.op

@[simp]
lemma op_obj (𝒳 : BasedCategory.{v₂, u₂} 𝒮) : 𝒳.op.obj = 𝒳.objᵒᵖ :=
  (rfl)

@[simp]
lemma op_p (𝒳 : BasedCategory.{v₂, u₂} 𝒮) : 𝒳.op.p = 𝒳.p.op :=
  (rfl)

@[simp]
lemma op_ofFunctor (p : 𝒳 ⥤ 𝒮) : (BasedCategory.ofFunctor p).op = BasedCategory.ofFunctor p.op :=
  rfl

end BasedCategory

namespace BasedFunctor

variable {𝒳 : BasedCategory.{v₂, u₂} 𝒮} {𝒴 : BasedCategory.{v₃, u₃} 𝒮}

/-- The opposite of a based functor `F : 𝒳 ⥤ᵇ 𝒴`, as a based functor `𝒳.op ⥤ᵇ 𝒴.op`. -/
-- Exposed: the statements of `BasedFunctor.op_map` and `BasedNatTrans.op_toNatTrans` only
-- typecheck when `BasedFunctor.op` unfolds.
@[expose]
def op (F : 𝒳 ⥤ᵇ 𝒴) : 𝒳.op ⥤ᵇ 𝒴.op where
  toFunctor := F.toFunctor.op
  w := by
    rw [BasedCategory.op_p, BasedCategory.op_p]
    exact congrArg Functor.op F.w

@[simp]
lemma op_toFunctor (F : 𝒳 ⥤ᵇ 𝒴) : F.op.toFunctor = F.toFunctor.op :=
  (rfl)

lemma op_obj (F : 𝒳 ⥤ᵇ 𝒴) (a : 𝒳.op.obj) : F.op.obj a = Opposite.op (F.obj a.unop) :=
  (rfl)

lemma op_map (F : 𝒳 ⥤ᵇ 𝒴) {a b : 𝒳.op.obj} (φ : a ⟶ b) : F.op.map φ = (F.map φ.unop).op :=
  (rfl)

@[simp]
lemma op_id (𝒳 : BasedCategory.{v₂, u₂} 𝒮) : (BasedFunctor.id 𝒳).op = BasedFunctor.id 𝒳.op :=
  rfl

@[simp]
lemma op_comp {𝒵 : BasedCategory.{v₄, u₄} 𝒮} (F : 𝒳 ⥤ᵇ 𝒴) (G : 𝒴 ⥤ᵇ 𝒵) :
    (F ⋙ G).op = F.op ⋙ G.op :=
  rfl

/-- `F.op` is cartesian iff `F` preserves cocartesian morphisms. -/
lemma isCartesian_op_iff (F : 𝒳 ⥤ᵇ 𝒴) :
    F.op.IsCartesian ↔
      ∀ {R S : 𝒮} {a b : 𝒳.obj} (f : R ⟶ S) (φ : a ⟶ b) [𝒳.p.IsCocartesian f φ],
        𝒴.p.IsCocartesian f (F.map φ) := by
  constructor
  · intro _ R S a b f φ _
    have : 𝒳.op.p.IsCartesian f.op φ.op := inferInstanceAs (𝒳.p.op.IsCartesian f.op φ.op)
    have : 𝒴.p.op.IsCartesian f.op (F.map φ).op :=
      IsCartesian.isCartesian_map (F := F.op) f.op φ.op
    exact Functor.IsCocartesian.of_isCartesian_op f (F.map φ)
  · intro h
    refine ⟨fun {R S a b} f φ hφ => ?_⟩
    have : 𝒳.p.op.IsCartesian f φ := hφ
    have : 𝒳.p.IsCocartesian f.unop φ.unop := Functor.IsCocartesian.unop_of_isCartesian f φ
    have : 𝒴.p.IsCocartesian f.unop (F.map φ.unop) := h f.unop φ.unop
    exact Functor.IsCartesian.op_of_isCocartesian f.unop (F.map φ.unop)

/-- If `F.op` is cartesian, then `F` sends cocartesian morphisms to cocartesian morphisms. -/
instance isCocartesian_map_of_isCartesian_op (F : 𝒳 ⥤ᵇ 𝒴) [F.op.IsCartesian]
    {R S : 𝒮} {a b : 𝒳.obj} (f : R ⟶ S) (φ : a ⟶ b) [𝒳.p.IsCocartesian f φ] :
    𝒴.p.IsCocartesian f (F.map φ) :=
  (isCartesian_op_iff F).mp inferInstance f φ

/-- If `F.op` is cartesian and `𝒴.p.op` is fibered, then `F` sends cocartesian morphisms to
strongly cocartesian morphisms. -/
lemma isStronglyCocartesian_map_of_isCartesian_op (F : 𝒳 ⥤ᵇ 𝒴)
    [𝒴.p.op.IsFibered] [F.op.IsCartesian] {R S : 𝒮} {a b : 𝒳.obj} (f : R ⟶ S) (φ : a ⟶ b)
    [𝒳.p.IsCocartesian f φ] : 𝒴.p.IsStronglyCocartesian f (F.map φ) := by
  have : 𝒴.p.IsCocartesian f (F.map φ) := inferInstance
  infer_instance

end BasedFunctor

section FiberCompatibility

variable {𝒳 : BasedCategory.{v₂, u₂} 𝒮} {𝒴 : BasedCategory.{v₃, u₃} 𝒮}

lemma Functor.Fiber.opFunctor_comp_op_fiberFunctor (F : 𝒳 ⥤ᵇ 𝒴) (S : 𝒮) :
    Functor.Fiber.opFunctor 𝒳.p S ⋙ F.op.fiberFunctor (op S) =
      (F.fiberFunctor S).op ⋙ Functor.Fiber.opFunctor 𝒴.p S :=
  rfl

lemma Functor.Fiber.op_fiberFunctor_comp_unopFunctor (F : 𝒳 ⥤ᵇ 𝒴) (S : 𝒮) :
    F.op.fiberFunctor (op S) ⋙ Functor.Fiber.unopFunctor 𝒴.p S =
      Functor.Fiber.unopFunctor 𝒳.p S ⋙ (F.fiberFunctor S).op :=
  rfl

end FiberCompatibility

namespace BasedNatTrans

variable {𝒳 : BasedCategory.{v₂, u₂} 𝒮} {𝒴 : BasedCategory.{v₃, u₃} 𝒮}

/-- The opposite of a based natural transformation `α : F ⟶ G`. -/
def op {F G : 𝒳 ⥤ᵇ 𝒴} (α : F ⟶ G) : G.op ⟶ F.op where
  toNatTrans := NatTrans.op α.toNatTrans
  isHomLift' a := IsHomLift.op (𝟙 (𝒳.p.obj a.unop)) (α.toNatTrans.app a.unop)

@[simp]
lemma op_toNatTrans {F G : 𝒳 ⥤ᵇ 𝒴} (α : F ⟶ G) :
    (BasedNatTrans.op α).toNatTrans = NatTrans.op α.toNatTrans :=
  (rfl)

@[simp]
lemma op_id (F : 𝒳 ⥤ᵇ 𝒴) :
    BasedNatTrans.op (BasedNatTrans.id F) = BasedNatTrans.id F.op :=
  (rfl)

@[simp]
lemma op_comp {F G H : 𝒳 ⥤ᵇ 𝒴} (α : F ⟶ G) (β : G ⟶ H) :
    BasedNatTrans.op (BasedNatTrans.comp α β) =
      BasedNatTrans.comp (BasedNatTrans.op β) (BasedNatTrans.op α) :=
  (rfl)

end BasedNatTrans

end CategoryTheory
