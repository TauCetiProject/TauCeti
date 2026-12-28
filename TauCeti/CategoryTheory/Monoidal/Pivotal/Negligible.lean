/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.CyclicTrace
public import TauCeti.CategoryTheory.Monoidal.Envelope.Quotient.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Ideal

/-!
# Negligible morphisms in a pivotal category

A morphism `f : X ⟶ Y` of a pivotal category is *left negligible* when every morphism
`g : Y ⟶ X` in the other direction closes it to a loop of left trace zero,
`leftTrace (f ≫ g) = 0`, and *right negligible* when the same holds for the right trace. The
quotient of a spherical, or more generally of a suitable pivotal, category by its negligible
morphisms is its *semisimplification* (Barrett–Westbury; Etingof–Ostrik, §2).

Each of the two notions is a two-sided ideal on its own, by the cyclicity of its trace
(`TauCeti.leftNegligibleIdeal` and `TauCeti.rightNegligibleIdeal`). Each is also closed under
whiskering on one side: the left trace of an endomorphism of `W ⊗ X` is the left trace on `X` of its
partial trace over `W` (`TauCeti.leftTrace_tensorObj`), so tracing out `W` turns
`(W ◁ f) ≫ g` into `f ≫ g'` for a morphism `g'` built from `g` alone
(`TauCeti.leftTrace_whiskerLeft_comp`), and left negligibility passes to `W ◁ f`
(`TauCeti.IsLeftNegligible.whiskerLeft`). Symmetrically the right trace traces out the right
factor, and right negligibility passes to `f ▷ W` (`TauCeti.IsRightNegligible.whiskerRight`).

Closure on the other side is not available in a merely pivotal category. This is why the
negligible morphisms form a tensor ideal (`TauCeti.negligibleIdeal`) as soon as left and right
negligibility agree: the left whiskering of the common ideal is handled by the left trace and its
right whiskering by the right trace. The right adjoint mate exchanges the two notions
(`TauCeti.isRightNegligible_iff_isLeftNegligible_rightAdjointMate`).

The two notions agree in every spherical category
(`TauCeti.leftNegligibleIdeal_eq_rightNegligibleIdeal`), since there the two traces coincide; this
is the classical theorem that the negligible morphisms of a spherical category form a tensor
ideal. Following Etingof and Ostrik they also agree in a Krull–Schmidt pivotal category over a
division ring `k` in which every endomorphism of an indecomposable object is a scalar plus a
nilpotent endomorphism, the left trace vanishes on nilpotent endomorphisms, and an indecomposable
object has left dimension zero exactly when it has right dimension zero
(`TauCeti.leftNegligibleIdeal_eq_rightNegligibleIdeal_of_isKrullSchmidt`). The proof has three
steps.

* The vanishing of left traces of nilpotent endomorphisms implies that of right traces
  (`TauCeti.rightTrace_eq_zero_of_forall_leftTrace_eq_zero_of_isNilpotent`), because the right
  adjoint mate exchanges the two traces and preserves nilpotence (`IsNilpotent.rightAdjointMate`).
* If every endomorphism of `X` is a scalar plus a nilpotent, then the traces of a loop `f ≫ g` at
  `X` are its scalar `c` times the dimensions of `X`. Since `End (𝟙_ C)` is a module over the
  division ring `k`, `c • leftDim X = 0` exactly when `c = 0` or `leftDim X = 0`, and likewise on
  the right. So when the two dimensions of `X` vanish together, left and right negligibility agree
  on morphisms out of `X`
  (`TauCeti.isLeftNegligible_iff_isRightNegligible_of_forall_isNilpotent_sub_smul`).
* An ideal of a Krull–Schmidt category is determined by its morphisms out of objects with local
  endomorphism rings (`TauCeti.MorphismIdeal.ext_of_isKrullSchmidt`), and these objects are
  indecomposable.

The scalars of a pivotal category are its endomorphisms of the unit, so negligibility is defined
with traces valued there. When an evaluation `End (𝟙_ C) → R` is injective, the left negligible
ideal is the ideal of the scalar-valued cyclic trace `TauCeti.CyclicTrace.ofLeftTrace`
(`TauCeti.CyclicTrace.ideal_ofLeftTrace_eq_leftNegligibleIdeal`).

## Main declarations

* `TauCeti.IsLeftNegligible` and `TauCeti.IsRightNegligible`: the two notions of negligibility;
* `TauCeti.leftNegligibleIdeal` and `TauCeti.rightNegligibleIdeal`: the ideals they form;
* `TauCeti.IsLeftNegligible.whiskerLeft` and `TauCeti.IsRightNegligible.whiskerRight`: one-sided
  closure under whiskering, through the partial-trace identities
  `TauCeti.leftTrace_whiskerLeft_comp` and `TauCeti.rightTrace_whiskerRight_comp` of
  `TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor`;
* `TauCeti.negligibleIdeal`: when left and right negligibility agree, the negligible morphisms
  form a tensor ideal;
* `TauCeti.negligibleIdeal_eq_top_iff`: this ideal is everything exactly when the identity of the
  tensor unit is zero, with versions for the left and right negligible ideals;
* `TauCeti.MonoidalIdeal.le_negligibleIdeal`: if every nonzero endomorphism of the tensor unit is
  invertible, it contains every tensor ideal other than `⊤`, with versions for the left and right
  negligible ideals;
* `TauCeti.leftNegligibleIdeal_eq_rightNegligibleIdeal`: they agree in a spherical category;
* `TauCeti.leftNegligibleIdeal_eq_rightNegligibleIdeal_of_isKrullSchmidt`: they agree in a
  Krull–Schmidt pivotal category satisfying the hypotheses of Etingof–Ostrik.

## References

* J. W. Barrett and B. W. Westbury, *Spherical categories*, Adv. Math. 143 (1999), 357–375,
  [arXiv:hep-th/9310164](https://arxiv.org/abs/hep-th/9310164), §2.
* P. Etingof and V. Ostrik, *On semisimplification of tensor categories*,
  [arXiv:1801.04409](https://arxiv.org/abs/1801.04409), §§2.2–2.3.
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §4.7.
-/

public section

open CategoryTheory MonoidalCategory ExactPairing

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

/-! ### Negligible morphisms -/

section ZeroMorphisms

variable [Limits.HasZeroMorphisms C]

/-- A morphism `f : X ⟶ Y` of a pivotal category is **left negligible** when
`leftTrace (f ≫ g) = 0` for every morphism `g : Y ⟶ X`. -/
def IsLeftNegligible {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0

/-- A morphism `f : X ⟶ Y` of a pivotal category is **right negligible** when
`rightTrace (f ≫ g) = 0` for every morphism `g : Y ⟶ X`. -/
def IsRightNegligible {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ g : Y ⟶ X, rightTrace (f ≫ g) = 0

theorem isLeftNegligible_iff {X Y : C} {f : X ⟶ Y} :
    IsLeftNegligible f ↔ ∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0 :=
  Iff.rfl

theorem isRightNegligible_iff {X Y : C} {f : X ⟶ Y} :
    IsRightNegligible f ↔ ∀ g : Y ⟶ X, rightTrace (f ≫ g) = 0 :=
  Iff.rfl

namespace IsLeftNegligible

variable {W X Y Z : C} {f : X ⟶ Y}

/-- A left negligible endomorphism has left trace zero. -/
theorem leftTrace_eq_zero {f : X ⟶ X} (hf : IsLeftNegligible f) : leftTrace f = 0 := by
  simpa using hf (𝟙 X)

/-- Postcomposing a left negligible morphism keeps it left negligible. -/
theorem comp_right (hf : IsLeftNegligible f) (g : Y ⟶ Z) : IsLeftNegligible (f ≫ g) :=
  fun h ↦ by simpa only [Category.assoc] using hf (g ≫ h)

/-- Precomposing a left negligible morphism keeps it left negligible, by cyclicity of the left
trace. -/
theorem comp_left (g : W ⟶ X) (hf : IsLeftNegligible f) : IsLeftNegligible (g ≫ f) :=
  fun h ↦ by rw [Category.assoc, leftTrace_comm, Category.assoc]; exact hf (h ≫ g)

/-- **Left negligibility is stable under left whiskering**: the left trace traces out the
whiskering factor (`TauCeti.leftTrace_whiskerLeft_comp`). -/
theorem whiskerLeft (hf : IsLeftNegligible f) (W : C) : IsLeftNegligible (W ◁ f) :=
  fun g ↦ by rw [leftTrace_whiskerLeft_comp]; exact hf _

end IsLeftNegligible

namespace IsRightNegligible

variable {W X Y Z : C} {f : X ⟶ Y}

/-- A right negligible endomorphism has right trace zero. -/
theorem rightTrace_eq_zero {f : X ⟶ X} (hf : IsRightNegligible f) : rightTrace f = 0 := by
  simpa using hf (𝟙 X)

/-- Postcomposing a right negligible morphism keeps it right negligible. -/
theorem comp_right (hf : IsRightNegligible f) (g : Y ⟶ Z) : IsRightNegligible (f ≫ g) :=
  fun h ↦ by simpa only [Category.assoc] using hf (g ≫ h)

/-- Precomposing a right negligible morphism keeps it right negligible, by cyclicity of the right
trace. -/
theorem comp_left (g : W ⟶ X) (hf : IsRightNegligible f) : IsRightNegligible (g ≫ f) :=
  fun h ↦ by rw [Category.assoc, rightTrace_comm, Category.assoc]; exact hf (h ≫ g)

/-- **Right negligibility is stable under right whiskering**: the right trace traces out the
whiskering factor (`TauCeti.rightTrace_whiskerRight_comp`). -/
theorem whiskerRight (hf : IsRightNegligible f) (W : C) : IsRightNegligible (f ▷ W) :=
  fun g ↦ by rw [rightTrace_whiskerRight_comp]; exact hf _

end IsRightNegligible

/-- **Duality.** A morphism is right negligible exactly when its right adjoint mate is left
negligible: the mate exchanges the two traces and reverses composition. -/
theorem isRightNegligible_iff_isLeftNegligible_rightAdjointMate {X Y : C} {f : X ⟶ Y} :
    IsRightNegligible f ↔ IsLeftNegligible (rightAdjointMate f) := by
  refine ⟨fun hf g ↦ ?_, fun hf g ↦ ?_⟩
  · rw [← rightAdjointMate_leftAdjointMate g, ← comp_rightAdjointMate,
      leftTrace_rightAdjointMate, rightTrace_comm]
    exact hf _
  · rw [← leftTrace_rightAdjointMate, comp_rightAdjointMate, leftTrace_comm]
    exact hf _

/-- In a spherical category left and right negligibility agree, since the two traces do. -/
theorem isLeftNegligible_iff_isRightNegligible [SphericalCategory C] {X Y : C} {f : X ⟶ Y} :
    IsLeftNegligible f ↔ IsRightNegligible f := by
  simp only [IsLeftNegligible, IsRightNegligible, SphericalCategory.leftTrace_eq_rightTrace]

/-- The zero morphism is left negligible. -/
theorem isLeftNegligible_zero (X Y : C) : IsLeftNegligible (0 : X ⟶ Y) :=
  fun g ↦ by rw [Limits.zero_comp, leftTrace_zero]

/-- The zero morphism is right negligible. -/
theorem isRightNegligible_zero (X Y : C) : IsRightNegligible (0 : X ⟶ Y) :=
  fun g ↦ by rw [Limits.zero_comp, rightTrace_zero]

/-- An endomorphism of the tensor unit is its own left trace, so it is left negligible only if it is
zero. -/
@[simp]
theorem isLeftNegligible_unit_iff {a : 𝟙_ C ⟶ 𝟙_ C} : IsLeftNegligible a ↔ a = 0 := by
  refine ⟨fun h ↦ by simpa using h.leftTrace_eq_zero, ?_⟩
  rintro rfl
  exact isLeftNegligible_zero _ _

/-- An endomorphism of the tensor unit is its own right trace, so it is right negligible only if it
is zero. -/
@[simp]
theorem isRightNegligible_unit_iff {a : 𝟙_ C ⟶ 𝟙_ C} : IsRightNegligible a ↔ a = 0 := by
  refine ⟨fun h ↦ by simpa using h.rightTrace_eq_zero, ?_⟩
  rintro rfl
  exact isRightNegligible_zero _ _

end ZeroMorphisms

/-! ### The negligible ideals -/

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

variable (C) in
/-- The **left negligible ideal** of a preadditive pivotal category: the left negligible
morphisms, a two-sided ideal by cyclicity of the left trace. -/
def leftNegligibleIdeal : MorphismIdeal C where
  hom X Y :=
    { carrier := {f | IsLeftNegligible f}
      zero_mem' := isLeftNegligible_zero X Y
      add_mem' := fun {f f'} (hf : IsLeftNegligible f) (hf' : IsLeftNegligible f') g ↦ by
        rw [Preadditive.add_comp, leftTrace_add, hf g, hf' g, add_zero]
      neg_mem' := fun {f} (hf : IsLeftNegligible f) g ↦ by
        rw [Preadditive.neg_comp, leftTrace_neg, hf g, neg_zero] }
  comp_mem_left g _ hf := IsLeftNegligible.comp_left g hf
  comp_mem_right g hf := IsLeftNegligible.comp_right hf g

@[simp]
theorem mem_leftNegligibleIdeal_hom {X Y : C} {f : X ⟶ Y} :
    f ∈ (leftNegligibleIdeal C).hom X Y ↔ IsLeftNegligible f :=
  Iff.rfl

variable (C) in
/-- The **right negligible ideal** of a preadditive pivotal category: the right negligible
morphisms, a two-sided ideal by cyclicity of the right trace. -/
def rightNegligibleIdeal : MorphismIdeal C where
  hom X Y :=
    { carrier := {f | IsRightNegligible f}
      zero_mem' := isRightNegligible_zero X Y
      add_mem' := fun {f f'} (hf : IsRightNegligible f) (hf' : IsRightNegligible f') g ↦ by
        rw [Preadditive.add_comp, rightTrace_add, hf g, hf' g, add_zero]
      neg_mem' := fun {f} (hf : IsRightNegligible f) g ↦ by
        rw [Preadditive.neg_comp, rightTrace_neg, hf g, neg_zero] }
  comp_mem_left g _ hf := IsRightNegligible.comp_left g hf
  comp_mem_right g hf := IsRightNegligible.comp_right hf g

@[simp]
theorem mem_rightNegligibleIdeal_hom {X Y : C} {f : X ⟶ Y} :
    f ∈ (rightNegligibleIdeal C).hom X Y ↔ IsRightNegligible f :=
  Iff.rfl

variable (C) in
/-- In a spherical category the left and right negligible ideals coincide. -/
theorem leftNegligibleIdeal_eq_rightNegligibleIdeal [SphericalCategory C] :
    leftNegligibleIdeal C = rightNegligibleIdeal C :=
  MorphismIdeal.ext fun _ _ _ ↦ isLeftNegligible_iff_isRightNegligible

/-- **The negligible tensor ideal.** When the left and right negligible ideals coincide, the
negligible morphisms form a tensor ideal: left whiskering preserves left negligibility and right
whiskering preserves right negligibility. In particular this applies to every spherical category
(`TauCeti.leftNegligibleIdeal_eq_rightNegligibleIdeal`). -/
def negligibleIdeal (h : leftNegligibleIdeal C = rightNegligibleIdeal C) : MonoidalIdeal C where
  toMorphismIdeal := leftNegligibleIdeal C
  whiskerLeft_mem W _ _ _ hf := IsLeftNegligible.whiskerLeft hf W
  whiskerRight_mem W hf := by
    rw [h] at hf ⊢
    exact IsRightNegligible.whiskerRight hf W

@[simp]
theorem negligibleIdeal_toMorphismIdeal (h : leftNegligibleIdeal C = rightNegligibleIdeal C) :
    (negligibleIdeal h).toMorphismIdeal = leftNegligibleIdeal C :=
  (rfl)

theorem mem_negligibleIdeal_hom (h : leftNegligibleIdeal C = rightNegligibleIdeal C) {X Y : C}
    {f : X ⟶ Y} : f ∈ (negligibleIdeal h).hom X Y ↔ IsLeftNegligible f :=
  Iff.rfl

variable (C) in
/-- The left negligible ideal is everything exactly when the identity of the tensor unit is zero. -/
@[simp]
theorem leftNegligibleIdeal_eq_top_iff : leftNegligibleIdeal C = ⊤ ↔ 𝟙 (𝟙_ C) = 0 := by
  refine ⟨fun h ↦ isLeftNegligible_unit_iff.1 <| mem_leftNegligibleIdeal_hom.1 <|
    h ▸ MorphismIdeal.mem_top _, fun h ↦ MorphismIdeal.ext fun _ _ _ ↦ ?_⟩
  simp only [mem_leftNegligibleIdeal_hom, MorphismIdeal.mem_top, iff_true]
  exact fun _ ↦ by rw [← Category.comp_id (leftTrace _), h, Limits.comp_zero]

variable (C) in
/-- The right negligible ideal is everything exactly when the identity of the tensor unit is
zero. -/
@[simp]
theorem rightNegligibleIdeal_eq_top_iff : rightNegligibleIdeal C = ⊤ ↔ 𝟙 (𝟙_ C) = 0 := by
  refine ⟨fun h ↦ isRightNegligible_unit_iff.1 <| mem_rightNegligibleIdeal_hom.1 <|
    h ▸ MorphismIdeal.mem_top _, fun h ↦ MorphismIdeal.ext fun _ _ _ ↦ ?_⟩
  simp only [mem_rightNegligibleIdeal_hom, MorphismIdeal.mem_top, iff_true]
  exact fun _ ↦ by rw [← Category.comp_id (rightTrace _), h, Limits.comp_zero]

/-- **The negligible tensor ideal is everything exactly when the identity of the tensor unit is
zero.** -/
@[simp]
theorem negligibleIdeal_eq_top_iff (h : leftNegligibleIdeal C = rightNegligibleIdeal C) :
    negligibleIdeal h = ⊤ ↔ 𝟙 (𝟙_ C) = 0 := by
  rw [MonoidalIdeal.eq_top_iff_id_tensorUnit_mem, mem_negligibleIdeal_hom,
    isLeftNegligible_unit_iff]

namespace MonoidalIdeal

variable {J : MonoidalIdeal C}

omit [MonoidalPreadditive C] in
/-- The left trace of an endomorphism in a tensor ideal lies in the ideal. -/
theorem leftTrace_mem {X : C} {f : X ⟶ X} (hf : f ∈ J.hom X X) :
    leftTrace f ∈ J.hom (𝟙_ C) (𝟙_ C) := by
  rw [leftTrace_def]
  exact J.comp_mem_left _ (J.comp_mem_right _ (J.whiskerLeft_mem _ hf))

omit [MonoidalPreadditive C] in
/-- The right trace of an endomorphism in a tensor ideal lies in the ideal. -/
theorem rightTrace_mem {X : C} {f : X ⟶ X} (hf : f ∈ J.hom X X) :
    rightTrace f ∈ J.hom (𝟙_ C) (𝟙_ C) := by
  rw [rightTrace_def]
  exact J.comp_mem_left _ (J.comp_mem_right _ (J.whiskerRight_mem _ hf))

omit [RigidCategory C] [PivotalCategory C] [MonoidalPreadditive C] in
/-- If every nonzero endomorphism of the tensor unit is invertible, then a tensor ideal other than
`⊤` contains no nonzero endomorphism of the tensor unit. -/
theorem eq_zero_of_mem_hom_unit (hC : ∀ a : 𝟙_ C ⟶ 𝟙_ C, a ≠ 0 → IsIso a) (hJ : J ≠ ⊤)
    {a : 𝟙_ C ⟶ 𝟙_ C} (ha : a ∈ J.hom (𝟙_ C) (𝟙_ C)) : a = 0 := by
  by_contra h0
  have := hC a h0
  refine hJ (eq_top_iff_id_tensorUnit_mem.2 ?_)
  rw [← IsIso.hom_inv_id a]
  exact J.comp_mem_right _ ha

/-- If every nonzero endomorphism of the tensor unit is invertible, then every tensor ideal other
than `⊤` consists of left negligible morphisms. -/
theorem le_leftNegligibleIdeal (hC : ∀ a : 𝟙_ C ⟶ 𝟙_ C, a ≠ 0 → IsIso a) (hJ : J ≠ ⊤) :
    J.toMorphismIdeal ≤ leftNegligibleIdeal C := fun _ _ _ hf ↦
  mem_leftNegligibleIdeal_hom.2 fun g ↦
    eq_zero_of_mem_hom_unit hC hJ (leftTrace_mem (J.comp_mem_right g hf))

/-- If every nonzero endomorphism of the tensor unit is invertible, then every tensor ideal other
than `⊤` consists of right negligible morphisms. -/
theorem le_rightNegligibleIdeal (hC : ∀ a : 𝟙_ C ⟶ 𝟙_ C, a ≠ 0 → IsIso a) (hJ : J ≠ ⊤) :
    J.toMorphismIdeal ≤ rightNegligibleIdeal C := fun _ _ _ hf ↦
  mem_rightNegligibleIdeal_hom.2 fun g ↦
    eq_zero_of_mem_hom_unit hC hJ (rightTrace_mem (J.comp_mem_right g hf))

/-- **The negligible tensor ideal contains every tensor ideal other than `⊤`**, if every nonzero
endomorphism of the tensor unit is invertible. -/
theorem le_negligibleIdeal (hC : ∀ a : 𝟙_ C ⟶ 𝟙_ C, a ≠ 0 → IsIso a) (hJ : J ≠ ⊤)
    (h : leftNegligibleIdeal C = rightNegligibleIdeal C) : J ≤ negligibleIdeal h :=
  toMorphismIdeal_le.1 (le_leftNegligibleIdeal hC hJ)

end MonoidalIdeal

/-- Over a commutative ring `R`, the ideal of the scalar-valued cyclic trace
`TauCeti.CyclicTrace.ofLeftTrace ev` is the left negligible ideal whenever the evaluation
`ev : End (𝟙_ C) → R` is injective, for instance when it identifies `End (𝟙_ C)` with `R`. -/
theorem CyclicTrace.ideal_ofLeftTrace_eq_leftNegligibleIdeal {R : Type*} [CommRing R]
    [Linear R C] [MonoidalLinear R C] {ev : (𝟙_ C ⟶ 𝟙_ C) →ₗ[R] R}
    (hev : Function.Injective ev) : (CyclicTrace.ofLeftTrace ev).ideal = leftNegligibleIdeal C :=
  MorphismIdeal.ext fun _ _ f ↦ by
    simp only [CyclicTrace.mem_ideal_iff, CyclicTrace.ofLeftTrace_trace,
      mem_leftNegligibleIdeal_hom, isLeftNegligible_iff, map_eq_zero_iff ev hev]

end Preadditive

/-! ### Nilpotent loops -/

section Nilpotent

variable [Preadditive C]

/-- If the left trace vanishes on nilpotent endomorphisms, so does the right trace: the right
trace of `f` is the left trace of its right adjoint mate, which is nilpotent with `f`. -/
theorem rightTrace_eq_zero_of_forall_leftTrace_eq_zero_of_isNilpotent
    (hnil : ∀ (X : C) (f : X ⟶ X), IsNilpotent (End.of f) → leftTrace f = 0) {X : C}
    {f : X ⟶ X} (hf : IsNilpotent (End.of f)) : rightTrace f = 0 := by
  rw [← leftTrace_rightAdjointMate]
  exact hnil _ _ hf.rightAdjointMate

end Nilpotent

/-! ### Left and right negligibility in a Krull-Schmidt category -/

section KrullSchmidt

variable {k : Type*} [Preadditive C] [MonoidalPreadditive C]

section Semiring

variable [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- If an endomorphism `f` of `X` is a scalar `c` plus a nilpotent endomorphism and the left trace
vanishes on nilpotent endomorphisms, then the left trace of `f` is `c` times the left dimension of
`X`. -/
theorem leftTrace_eq_smul_leftDim_of_isNilpotent_sub_smul
    (hnil : ∀ (Z : C) (f : Z ⟶ Z), IsNilpotent (End.of f) → leftTrace f = 0) {X : C}
    {f : X ⟶ X} {c : k} (hf : IsNilpotent (End.of (f - c • 𝟙 X))) :
    leftTrace f = c • leftDim X := by
  have h := hnil _ _ hf
  rwa [leftTrace_sub, leftTrace_smul, leftTrace_id, sub_eq_zero] at h

/-- If an endomorphism `f` of `X` is a scalar `c` plus a nilpotent endomorphism and the left trace
vanishes on nilpotent endomorphisms, then the right trace of `f` is `c` times the right dimension
of `X`. -/
theorem rightTrace_eq_smul_rightDim_of_isNilpotent_sub_smul
    (hnil : ∀ (Z : C) (f : Z ⟶ Z), IsNilpotent (End.of f) → leftTrace f = 0) {X : C}
    {f : X ⟶ X} {c : k} (hf : IsNilpotent (End.of (f - c • 𝟙 X))) :
    rightTrace f = c • rightDim X := by
  have h := rightTrace_eq_zero_of_forall_leftTrace_eq_zero_of_isNilpotent hnil hf
  rwa [rightTrace_sub, rightTrace_smul, rightTrace_id, sub_eq_zero] at h

end Semiring

variable [DivisionRing k] [Linear k C] [MonoidalLinear k C]

/-- **Left and right negligibility agree on morphisms out of an object whose endomorphisms are
scalars plus nilpotents**, provided the left trace vanishes on nilpotent endomorphisms and the
left and right dimensions of the object vanish together (Etingof–Ostrik, §2.2). -/
theorem isLeftNegligible_iff_isRightNegligible_of_forall_isNilpotent_sub_smul
    (hnil : ∀ (Z : C) (f : Z ⟶ Z), IsNilpotent (End.of f) → leftTrace f = 0) {X Y : C}
    (hres : ∀ e : X ⟶ X, ∃ c : k, IsNilpotent (End.of (e - c • 𝟙 X)))
    (hdim : leftDim X = 0 ↔ rightDim X = 0) (f : X ⟶ Y) :
    IsLeftNegligible f ↔ IsRightNegligible f := by
  refine forall_congr' fun g ↦ ?_
  obtain ⟨c, hc⟩ := hres (f ≫ g)
  rw [leftTrace_eq_smul_leftDim_of_isNilpotent_sub_smul hnil hc,
    rightTrace_eq_smul_rightDim_of_isNilpotent_sub_smul hnil hc, smul_eq_zero, smul_eq_zero, hdim]

variable [Limits.HasFiniteBiproducts C] [IsKrullSchmidt C]

attribute [local instance] Limits.hasBinaryBiproducts_of_finite_biproducts

/-- **Left and right negligibility agree in a Krull-Schmidt pivotal category** in which every
endomorphism of an indecomposable object is a scalar plus a nilpotent endomorphism, the left trace
vanishes on nilpotent endomorphisms, and an indecomposable object has left dimension zero exactly
when it has right dimension zero (Etingof–Ostrik, §2.2). Together with
`TauCeti.negligibleIdeal` this makes the negligible morphisms of such a category a tensor ideal. -/
theorem leftNegligibleIdeal_eq_rightNegligibleIdeal_of_isKrullSchmidt
    (hres : ∀ X : C, Indecomposable X → ∀ e : X ⟶ X, ∃ c : k, IsNilpotent (End.of (e - c • 𝟙 X)))
    (hnil : ∀ (X : C) (f : X ⟶ X), IsNilpotent (End.of f) → leftTrace f = 0)
    (hdim : ∀ X : C, Indecomposable X → (leftDim X = 0 ↔ rightDim X = 0)) :
    leftNegligibleIdeal C = rightNegligibleIdeal C :=
  MorphismIdeal.ext_of_isKrullSchmidt fun X _ _ f ↦
    have hX : Indecomposable X := indecomposable_of_isLocalRing_end
    isLeftNegligible_iff_isRightNegligible_of_forall_isNilpotent_sub_smul hnil (hres X hX)
      (hdim X hX) f

end KrullSchmidt

end TauCeti
