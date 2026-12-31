/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Multiplier
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Nondegenerate
public import TauCeti.Analysis.CStarAlgebra.Module.Full
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.CStarAlgebra.Quotient
import TauCeti.Topology.Algebra.Module.Span

/-!
# Imprimitivity bimodules

Let `A` and `B` be C⋆-algebras. An `A`–`B` *imprimitivity bimodule* is a full right Hilbert
`B`-module `E` (`CStarModule Bᵐᵒᵖ E`) with a specified `⋆`-isomorphism `A ≅ K_B(E)` onto the
module-compact operators. The isomorphism gives a left action of `A` on `E` by adjointable
operators, and pulling back the rank-one operators `θ_{x,y}` gives the left inner product
`_A⟨x, y⟩`, linear in its first variable, with the compatibility identity
`_A⟨x, y⟩ z = x ⟨y, z⟩_B`.

This file also proves that this is the same as the more symmetric definition by two inner products
(Raeburn–Williams, Definition 3.1): a full right Hilbert `B`-module `E`, on which `A` acts on the
left by adjointable operators, with an `A`-valued pairing which is `A`-linear in its first
variable, has dense span, and satisfies the compatibility identity
(`ImprimitivityBimodule.ofLeftInner`). In terms of Mathlib's class, `CStarModule A E` is a *left*
Hilbert `A`-module with `_A⟨x, y⟩ = inner A y x`, and an imprimitivity bimodule is a Banach space
with two full structures `CStarModule A E` and `CStarModule Bᵐᵒᵖ E` satisfying the compatibility
identity (`ImprimitivityBimodule.ofCStarModule`, `ImprimitivityBimodule.leftCStarModule`). In
particular the two norms agree (`ImprimitivityBimodule.norm_leftInner_self`).

The left action is kept as the explicit `⋆`-homomorphism `X.action`; the scalar action of `A` on
`E` is only available as the reducible definition `X.leftSMul`.

## Main declarations

* `TauCeti.ImprimitivityBimodule A B E`: the structure, with the left action
  `ImprimitivityBimodule.action` and the left inner product `ImprimitivityBimodule.leftInner`.
* `TauCeti.ImprimitivityBimodule.action_leftInner_apply`: `_A⟨x, y⟩ z = x ⟨y, z⟩_B`.
* `TauCeti.ImprimitivityBimodule.norm_leftInner_self`: `‖_A⟨x, x⟩‖ = ‖x‖ ^ 2`.
* `TauCeti.ImprimitivityBimodule.dense_span_leftInner`: the left inner product is full.
* `TauCeti.ImprimitivityBimodule.ofAction`, `ofLeftInner`, `ofCStarModule`: constructions from a
  faithful action, from an action and a left pairing, and from two Hilbert module structures.
* `TauCeti.ImprimitivityBimodule.congrUnitary`: transport along a unitary of right Hilbert
  `B`-modules.
* `TauCeti.ImprimitivityBimodule.leftCStarModule`: the left Hilbert `A`-module structure.
* `TauCeti.ImprimitivityBimodule.compactOperatorIdeal`: a full Hilbert `B`-module `E` as a
  `K_B(E)`–`B` imprimitivity bimodule.
* `TauCeti.ImprimitivityBimodule.refl`, `ofStarAlgEquiv`: the `A`–`A` bimodule `A`, and the
  bimodule of a `⋆`-isomorphism.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 3.
-/

public section

open MulOpposite CStarModule

namespace TauCeti

/-- An `A`–`B` **imprimitivity bimodule** structure on a right Hilbert `B`-module `E`: `E` is full,
and `A` is identified with the module-compact operators `K_B(E)` by a specified
`⋆`-isomorphism. -/
structure ImprimitivityBimodule (A B E : Type*) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [CompleteSpace E] where
  /-- The inner products `⟨x, y⟩_B` span a dense subspace of `B`. -/
  isFull : CStarModule.IsFull Bᵐᵒᵖ E
  /-- The identification of `A` with the module-compact operators of `E`. -/
  compactEquiv : A ≃⋆ₐ[ℂ] AdjointableMap.compactOperatorIdeal Bᵐᵒᵖ E

namespace ImprimitivityBimodule

variable {A B E : Type*} [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [CompleteSpace E]

section Basic

variable (X : ImprimitivityBimodule A B E)

/-! ### The left action and the left inner product -/

/-- The left action of `A` on an `A`–`B` imprimitivity bimodule, by adjointable operators. -/
noncomputable def action : A →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ E E where
  -- The composite of `X.compactEquiv` with `TwoSidedIdeal.starAlgHom`, by components: for the
  -- bundled composite, instance synthesis on the ideal exceeds its heartbeat limit.
  toFun a := X.compactEquiv a
  map_smul' c a := congrArg Subtype.val (X.compactEquiv.map_smul' c a)
  map_zero' := by
    have h := congrArg Subtype.val (X.compactEquiv.map_add' 0 0)
    rw [add_zero] at h
    exact left_eq_add.1 h
  map_add' a b := congrArg Subtype.val (X.compactEquiv.map_add' a b)
  map_mul' a b := congrArg Subtype.val (X.compactEquiv.map_mul' a b)
  map_star' a := congrArg Subtype.val (X.compactEquiv.map_star' a)

@[simp]
theorem coe_compactEquiv (a : A) : (X.compactEquiv a : AdjointableMap Bᵐᵒᵖ E E) = X.action a :=
  (rfl)

/-- The inverse of `X.compactEquiv` sends a module-compact operator to the element of `A` acting by
it. -/
@[simp]
theorem action_compactEquiv_symm (T : AdjointableMap.compactOperatorIdeal Bᵐᵒᵖ E) :
    X.action (X.compactEquiv.symm T) = T := by
  rw [← coe_compactEquiv, StarAlgEquiv.apply_symm_apply]

/-- The left inner product `_A⟨x, y⟩` of an imprimitivity bimodule: the element of `A` acting as
the rank-one operator `θ_{x,y}`. It is linear in `x` and conjugate-linear in `y`. -/
noncomputable def leftInner (x y : E) : A :=
  X.compactEquiv.symm (AdjointableMap.rankOneIdeal Bᵐᵒᵖ x y)

@[simp]
theorem compactEquiv_symm_rankOneIdeal (x y : E) :
    X.compactEquiv.symm (AdjointableMap.rankOneIdeal Bᵐᵒᵖ x y) = X.leftInner x y :=
  (rfl)

/-- The identification `A ≅ K_B(E)` sends `_A⟨x, y⟩` to the rank-one operator `θ_{x,y}`. -/
@[simp]
theorem compactEquiv_leftInner (x y : E) :
    X.compactEquiv (X.leftInner x y) = AdjointableMap.rankOneIdeal Bᵐᵒᵖ x y := by
  rw [← compactEquiv_symm_rankOneIdeal, StarAlgEquiv.apply_symm_apply]

/-- `_A⟨x, y⟩` acts as the rank-one operator `θ_{x,y}`. -/
@[simp]
theorem action_leftInner (x y : E) :
    X.action (X.leftInner x y) = AdjointableMap.rankOne Bᵐᵒᵖ x y := by
  rw [← coe_compactEquiv, compactEquiv_leftInner, AdjointableMap.coe_rankOneIdeal]

/-- The compatibility identity `_A⟨x, y⟩ z = x ⟨y, z⟩_B`. -/
theorem action_leftInner_apply (x y z : E) :
    X.action (X.leftInner x y) z = inner Bᵐᵒᵖ y z • x := by
  rw [action_leftInner, AdjointableMap.rankOne_apply]

theorem action_injective : Function.Injective X.action := fun _ _ h ↦
  X.compactEquiv.injective (Subtype.ext h)

@[simp]
theorem action_inj {a b : A} : X.action a = X.action b ↔ a = b := X.action_injective.eq_iff

@[simp]
theorem norm_action (a : A) : ‖X.action a‖ = ‖a‖ :=
  NonUnitalStarAlgHom.norm_map X.action X.action_injective a

theorem isometry_action : Isometry X.action :=
  NonUnitalStarAlgHom.isometry X.action X.action_injective

theorem action_mem_compactOperator (a : A) :
    X.action a ∈ AdjointableMap.compactOperator Bᵐᵒᵖ E E :=
  AdjointableMap.mem_compactOperatorIdeal.1 (X.compactEquiv a).property

/-- The operators by which `A` acts are exactly the module-compact ones. -/
theorem mem_compactOperator_iff {T : AdjointableMap Bᵐᵒᵖ E E} :
    T ∈ AdjointableMap.compactOperator Bᵐᵒᵖ E E ↔ ∃ a, X.action a = T :=
  ⟨fun hT ↦ ⟨_, X.action_compactEquiv_symm
    ⟨T, AdjointableMap.mem_compactOperatorIdeal.2 hT⟩⟩,
    fun ⟨a, ha⟩ ↦ ha ▸ X.action_mem_compactOperator a⟩

/-- An imprimitivity bimodule structure is determined by its left action. -/
@[ext]
theorem ext {X Y : ImprimitivityBimodule A B E} (h : ∀ a x, X.action a x = Y.action a x) :
    X = Y := by
  have : X.compactEquiv = Y.compactEquiv := StarAlgEquiv.ext fun a ↦
    Subtype.ext (AdjointableMap.ext (h a))
  cases X; cases Y; congr

/-- Each vector `x` has the form `_A⟨y, y⟩ y`. -/
theorem exists_action_leftInner_self_apply_eq (x : E) :
    ∃ y, X.action (X.leftInner y y) y = x := by
  obtain ⟨y, hy⟩ := AdjointableMap.exists_rankOne_self_apply_eq (A := Bᵐᵒᵖ) x
  exact ⟨y, by rw [action_leftInner, hy]⟩

/-- The left action of an imprimitivity bimodule is nondegenerate. -/
theorem isNondegenerateAction_action : X.action.IsNondegenerateAction := by
  rw [NonUnitalStarAlgHom.isNondegenerateAction_iff_dense]
  refine dense_univ.mono fun x _ ↦ ?_
  obtain ⟨y, hy⟩ := X.exists_action_leftInner_self_apply_eq x
  exact Submodule.subset_span ⟨(_, y), hy⟩

/-! ### Algebraic rules for the left inner product -/

/-- `A`-linearity in the first variable: `_A⟨a x, y⟩ = a _A⟨x, y⟩`. -/
@[simp]
theorem leftInner_action_left (a : A) (x y : E) :
    X.leftInner (X.action a x) y = a * X.leftInner x y :=
  X.action_injective <| by simp

@[simp]
theorem star_leftInner (x y : E) : star (X.leftInner x y) = X.leftInner y x :=
  X.action_injective <| by rw [map_star]; simp

/-- `_A⟨x, a y⟩ = _A⟨x, y⟩ a⋆`. -/
@[simp]
theorem leftInner_action_right (a : A) (x y : E) :
    X.leftInner x (X.action a y) = X.leftInner x y * star a := by
  rw [← star_leftInner, leftInner_action_left, star_mul, star_leftInner]

@[simp]
theorem leftInner_add_left (x x' y : E) :
    X.leftInner (x + x') y = X.leftInner x y + X.leftInner x' y :=
  X.action_injective <| by simp

@[simp]
theorem leftInner_add_right (x y y' : E) :
    X.leftInner x (y + y') = X.leftInner x y + X.leftInner x y' :=
  X.action_injective <| by simp

@[simp]
theorem leftInner_smul_left (c : ℂ) (x y : E) : X.leftInner (c • x) y = c • X.leftInner x y :=
  X.action_injective <| by simp

@[simp]
theorem leftInner_smul_right (c : ℂ) (x y : E) :
    X.leftInner x (c • y) = star c • X.leftInner x y :=
  X.action_injective <| by simp

@[simp]
theorem leftInner_zero_left (y : E) : X.leftInner 0 y = 0 :=
  X.action_injective <| by simp

@[simp]
theorem leftInner_zero_right (x : E) : X.leftInner x 0 = 0 :=
  X.action_injective <| by simp

@[simp]
theorem leftInner_neg_left (x y : E) : X.leftInner (-x) y = -X.leftInner x y :=
  X.action_injective <| by simp

@[simp]
theorem leftInner_neg_right (x y : E) : X.leftInner x (-y) = -X.leftInner x y :=
  X.action_injective <| by simp

@[simp]
theorem leftInner_sub_left (x x' y : E) :
    X.leftInner (x - x') y = X.leftInner x y - X.leftInner x' y :=
  X.action_injective <| by simp

@[simp]
theorem leftInner_sub_right (x y y' : E) :
    X.leftInner x (y - y') = X.leftInner x y - X.leftInner x y' :=
  X.action_injective <| by simp

@[simp]
theorem leftInner_sum_left {ι : Type*} (s : Finset ι) (x : ι → E) (y : E) :
    X.leftInner (∑ i ∈ s, x i) y = ∑ i ∈ s, X.leftInner (x i) y :=
  map_sum (AddMonoidHom.mk' (X.leftInner · y) fun x x' ↦ X.leftInner_add_left x x' y) x s

@[simp]
theorem leftInner_sum_right {ι : Type*} (s : Finset ι) (x : E) (y : ι → E) :
    X.leftInner x (∑ i ∈ s, y i) = ∑ i ∈ s, X.leftInner x (y i) :=
  map_sum (AddMonoidHom.mk' (X.leftInner x) (X.leftInner_add_right x)) y s

/-- `_A⟨x b, y⟩ = _A⟨x, y b⋆⟩`. -/
theorem leftInner_op_smul_left (b : B) (x y : E) :
    X.leftInner (op b • x) y = X.leftInner x (op (star b) • y) :=
  X.action_injective <| by
    rw [action_leftInner, action_leftInner, AdjointableMap.rankOne_smul_coeff_left, op_star]

/-- `⟨a x, y⟩_B = ⟨x, a⋆ y⟩_B`. -/
theorem inner_action_left (a : A) (x y : E) :
    inner Bᵐᵒᵖ (X.action a x) y = inner Bᵐᵒᵖ x (X.action (star a) y) :=
  AdjointableMap.inner_map_apply_left X.action a x y

/-- `_A⟨x, y⟩ _A⟨u, v⟩ = _A⟨x ⟨y, u⟩_B, v⟩`. -/
theorem leftInner_mul_leftInner (x y u v : E) :
    X.leftInner x y * X.leftInner u v = X.leftInner (inner Bᵐᵒᵖ y u • x) v := by
  rw [← leftInner_action_left, action_leftInner_apply]

theorem leftInner_self_nonneg [PartialOrder A] [StarOrderedRing A] (x : E) :
    0 ≤ X.leftInner x x := by
  rw [← NonUnitalStarAlgHom.map_le_map_iff X.action X.action_injective, map_zero,
    action_leftInner]
  exact AdjointableMap.rankOne_self_nonneg x

/-- The norm of `E` as a left Hilbert `A`-module is its norm as a right Hilbert `B`-module. -/
@[simp]
theorem norm_leftInner_self (x : E) : ‖X.leftInner x x‖ = ‖x‖ ^ 2 := by
  rw [← norm_action X, action_leftInner, AdjointableMap.norm_rankOne_self]

theorem norm_leftInner_le (x y : E) : ‖X.leftInner x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [← norm_action X, action_leftInner]
  exact AdjointableMap.norm_rankOne_le x y

@[simp]
theorem leftInner_self_eq_zero {x : E} : X.leftInner x x = 0 ↔ x = 0 := by
  rw [← norm_eq_zero, norm_leftInner_self, sq_eq_zero_iff, norm_eq_zero]

theorem continuous_leftInner : Continuous fun p : E × E ↦ X.leftInner p.1 p.2 := by
  rw [X.isometry_action.isUniformInducing.isInducing.continuous_iff]
  simpa only [Function.comp_def, action_leftInner] using AdjointableMap.continuous_rankOne

/-- The left inner product is full: the elements `_A⟨x, y⟩` span a dense subspace of `A`. -/
theorem dense_span_leftInner :
    Dense (Submodule.span ℂ (Set.range fun p : E × E ↦ X.leftInner p.1 p.2) : Set A) := by
  rw [X.isometry_action.isUniformInducing.isInducing.dense_iff]
  intro a
  have ha := X.action_mem_compactOperator a
  rw [AdjointableMap.compactOperator_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    at ha
  refine closure_mono ?_ ha
  have h : Submodule.span ℂ {T | ∃ (x : E) (y : E), AdjointableMap.rankOne Bᵐᵒᵖ x y = T} ≤
      (Submodule.span ℂ (Set.range fun p : E × E ↦ X.leftInner p.1 p.2)).map
        (LinearMap.ofClass X.action) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨(x, y), rfl⟩, X.action_leftInner x y⟩
  rw [← LinearMap.coe_ofClass (f := X.action), ← Submodule.map_coe]
  exact SetLike.coe_subset_coe.2 h

end Basic

/-! ### Constructions -/

section OfAction

variable (φ : A →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ E E) (hφ : Function.Injective φ)
  (hE : CStarModule.IsFull Bᵐᵒᵖ E) (hK : ∀ a, φ a ∈ AdjointableMap.compactOperator Bᵐᵒᵖ E E)
  (hθ : ∀ x y : E, AdjointableMap.rankOne Bᵐᵒᵖ x y ∈ Set.range φ)

include hθ in
private theorem compactOperator_le_range {T : AdjointableMap Bᵐᵒᵖ E E}
    (hT : T ∈ AdjointableMap.compactOperator Bᵐᵒᵖ E E) : ∃ a, φ a = T := by
  have hc : IsClosed ((LinearMap.ofClass φ : A →ₗ[ℂ] AdjointableMap Bᵐᵒᵖ E E).range :
      Set (AdjointableMap Bᵐᵒᵖ E E)) := by
    rw [LinearMap.coe_range]
    exact φ.isClosed_setRange
  exact (AdjointableMap.compactOperator_le_iff hc).2 hθ hT

include hφ hK hθ in
private theorem bijective_codRestrict : Function.Bijective
    (φ.codRestrict (AdjointableMap.compactOperatorIdeal Bᵐᵒᵖ E).toNonUnitalStarSubalgebra
      fun a ↦ (TwoSidedIdeal.mem_toNonUnitalStarSubalgebra _).2 <|
        AdjointableMap.mem_compactOperatorIdeal.2 (hK a)) :=
  ⟨fun _ _ h ↦ hφ (congrArg Subtype.val h), fun T ↦ by
    obtain ⟨a, ha⟩ := compactOperator_le_range φ hθ <|
      AdjointableMap.mem_compactOperatorIdeal.1 <|
        (TwoSidedIdeal.mem_toNonUnitalStarSubalgebra _).1 T.property
    exact ⟨a, Subtype.ext ha⟩⟩

/-- **Imprimitivity bimodules from faithful actions.** A full right Hilbert `B`-module `E` with a
faithful left action of `A` by module-compact operators, such that every rank-one operator is the
action of some element of `A`, is an `A`–`B` imprimitivity bimodule. -/
noncomputable def ofAction : ImprimitivityBimodule A B E where
  isFull := hE
  compactEquiv := (StarAlgEquiv.ofBijective _ (bijective_codRestrict φ hφ hK hθ)).trans
    (AdjointableMap.compactOperatorIdeal Bᵐᵒᵖ E).toNonUnitalStarSubalgebraEquiv.symm

@[simp]
theorem action_ofAction : (ofAction φ hφ hE hK hθ).action = φ :=
  NonUnitalStarAlgHom.ext fun a ↦ by
    rw [← coe_compactEquiv, ofAction, StarAlgEquiv.trans_apply,
      TwoSidedIdeal.coe_toNonUnitalStarSubalgebraEquiv_symm_apply, StarAlgEquiv.ofBijective_apply,
      NonUnitalStarAlgHom.coe_codRestrict]

end OfAction

section OfLeftInner

variable (φ : A →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ E E) (l : E → E → A) (hE : CStarModule.IsFull Bᵐᵒᵖ E)
  (hl : ∀ a x y, l (φ a x) y = a * l x y) (hc : ∀ x y z, φ (l x y) z = inner Bᵐᵒᵖ y z • x)
  (hd : Dense (Submodule.span ℂ (Set.range fun p : E × E ↦ l p.1 p.2) : Set A))

omit [StarOrderedRing B] [CompleteSpace E] in
include hl hd in
private theorem injective_of_leftInner : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h0 (y : E) : l 0 y = 0 := by simpa using hl 0 0 y
  refine eq_zero_of_mul_eq_zero_of_dense_span hd ?_
  rintro _ ⟨⟨x, y⟩, rfl⟩
  rw [← hl, ha, zero_apply, h0]

omit [CompleteSpace E] in
include hc in
private theorem action_eq_rankOne (x y : E) : φ (l x y) = AdjointableMap.rankOne Bᵐᵒᵖ x y :=
  AdjointableMap.ext fun z ↦ by rw [hc, AdjointableMap.rankOne_apply]

include hl hc hd in
private theorem mem_compactOperator_of_leftInner (a : A) :
    φ a ∈ AdjointableMap.compactOperator Bᵐᵒᵖ E E := by
  refine (NonUnitalStarAlgHom.isometry φ
    (injective_of_leftInner φ l hl hd)).continuous.apply_mem_of_dense_span hd
      AdjointableMap.isClosed_compactOperator ?_ a
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact action_eq_rankOne φ l hc x y ▸ AdjointableMap.rankOne_mem_compactOperator x y

/-- **The definition by two inner products** (Raeburn–Williams, Definition 3.1). Let `E` be a full
right Hilbert `B`-module on which `A` acts on the left by adjointable operators, that is
`⟨a x, y⟩_B = ⟨x, a⋆ y⟩_B`, and let `l x y = _A⟨x, y⟩` be a pairing with `_A⟨a x, y⟩ = a _A⟨x, y⟩`,
`_A⟨x, y⟩ z = x ⟨y, z⟩_B` and dense span in `A`. Then `E` is an `A`–`B` imprimitivity bimodule with
left inner product `l`. Positivity, conjugate symmetry and additivity of `l`, and the equality of
the two norms, follow. -/
noncomputable def ofLeftInner : ImprimitivityBimodule A B E :=
  ofAction φ (injective_of_leftInner φ l hl hd) hE
    (mem_compactOperator_of_leftInner φ l hl hc hd) fun x y ↦ ⟨l x y, action_eq_rankOne φ l hc x y⟩

@[simp]
theorem action_ofLeftInner : (ofLeftInner φ l hE hl hc hd).action = φ :=
  action_ofAction ..

@[simp]
theorem leftInner_ofLeftInner (x y : E) : (ofLeftInner φ l hE hl hc hd).leftInner x y = l x y :=
  (ofLeftInner φ l hE hl hc hd).action_injective <| AdjointableMap.ext fun z ↦ by
    rw [action_leftInner_apply, action_ofLeftInner, hc]

end OfLeftInner

/-! ### Transport along a unitary -/

section CongrUnitary

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
  [CompleteSpace F]

/-- Transport of an `A`–`B` imprimitivity bimodule along a unitary `U : E ≅ F` of right Hilbert
`B`-modules, with left action `a y = U (a (U⁻¹ y))`. -/
noncomputable def congrUnitary (X : ImprimitivityBimodule A B E)
    (U : CStarModuleUnitary Bᵐᵒᵖ E F) : ImprimitivityBimodule A B F :=
  ofAction (U.conjStarAlgEquiv.toNonUnitalStarAlgHom.comp X.action)
    (by
      rw [NonUnitalStarAlgHom.coe_comp]
      exact U.conjStarAlgEquiv.injective.comp X.action_injective)
    (U.isFull_iff.1 X.isFull)
    (fun a ↦ by
      rw [NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply]
      exact U.conjStarAlgEquiv_mem_compactOperator (X.action_mem_compactOperator a))
    fun x y ↦ Set.mem_range.2 ⟨X.leftInner (U.symm x) (U.symm y), AdjointableMap.ext fun z ↦ by
      simp [U.inner_symm_left]⟩

@[simp]
theorem action_congrUnitary_apply (X : ImprimitivityBimodule A B E)
    (U : CStarModuleUnitary Bᵐᵒᵖ E F) (a : A) (y : F) :
    (X.congrUnitary U).action a y = U (X.action a (U.symm y)) := by
  rw [congrUnitary, action_ofAction]
  simp

@[simp]
theorem leftInner_congrUnitary (X : ImprimitivityBimodule A B E)
    (U : CStarModuleUnitary Bᵐᵒᵖ E F) (x y : F) :
    (X.congrUnitary U).leftInner x y = X.leftInner (U.symm x) (U.symm y) :=
  (X.congrUnitary U).action_injective <| AdjointableMap.ext fun z ↦ by
    simp [U.inner_symm_left]

end CongrUnitary

/-! ### Two Hilbert module structures on one Banach space -/

section LeftCStarModule

variable [PartialOrder A] [StarOrderedRing A] (X : ImprimitivityBimodule A B E)

/-- The left scalar action of `A` on an `A`–`B` imprimitivity bimodule. It is not an instance. -/
noncomputable abbrev leftSMul : SMul A E := ⟨fun a x ↦ X.action a x⟩

/-- An `A`–`B` imprimitivity bimodule as a left Hilbert `A`-module, with
`inner A y x = _A⟨x, y⟩`. It is not an instance. -/
noncomputable abbrev leftCStarModule : letI := X.leftSMul; CStarModule A E :=
  letI := X.leftSMul
  { inner := fun x y ↦ X.leftInner y x
    inner_add_right := X.leftInner_add_left _ _ _
    inner_self_nonneg := X.leftInner_self_nonneg _
    inner_self := X.leftInner_self_eq_zero
    inner_smul_right := X.leftInner_action_left _ _ _
    inner_smul_right_complex := X.leftInner_smul_left _ _ _
    star_inner := fun x y ↦ X.star_leftInner y x
    norm_eq_sqrt_norm_inner_self := fun x ↦ by
      rw [X.norm_leftInner_self, Real.sqrt_sq (norm_nonneg x)] }

omit [PartialOrder A] [StarOrderedRing A] in
/-- The scalar action of `X.leftSMul` is the left action of `X`. -/
@[simp]
theorem leftSMul_smul (a : A) (x : E) : letI := X.leftSMul; a • x = X.action a x :=
  (rfl)

/-- The inner product of `X.leftCStarModule` is the left inner product of `X`, with the arguments
exchanged. -/
@[simp]
theorem inner_leftCStarModule (x y : E) :
    letI := X.leftSMul; letI := X.leftCStarModule; inner A y x = X.leftInner x y :=
  (rfl)

/-- The left Hilbert `A`-module structure of an imprimitivity bimodule is full. -/
theorem isFull_leftCStarModule :
    letI := X.leftSMul; letI := X.leftCStarModule; CStarModule.IsFull A E := by
  let := X.leftSMul
  let := X.leftCStarModule
  rw [CStarModule.isFull_iff_dense, innerSubmodule_def]
  refine X.dense_span_leftInner.mono (Submodule.span_mono ?_)
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact ⟨(y, x), X.inner_leftCStarModule x y⟩

end LeftCStarModule

section OfCStarModule

variable [PartialOrder A] [SMul A E] [CStarModule A E]
  (hA : CStarModule.IsFull A E) (hB : CStarModule.IsFull Bᵐᵒᵖ E)
  (h : ∀ x y z : E, inner A y x • z = inner Bᵐᵒᵖ y z • x)

omit [StarOrderedRing B] [CompleteSpace E] in
include h in
/-- For two compatible Hilbert module structures, the left action satisfies
`⟨a x, y⟩_B = ⟨x, a⋆ y⟩_B`. -/
theorem inner_smul_left_of_compatible (a : A) (x y : E) :
    inner Bᵐᵒᵖ (a • x) y = inner Bᵐᵒᵖ x (star a • y) := by
  -- by the compatibility identity, the difference `c` of the two sides annihilates `E`
  set c := inner Bᵐᵒᵖ (a • x) y - inner Bᵐᵒᵖ x (star a • y) with hc
  have hsmul (z : E) : c • z = 0 := by
    rw [hc, CStarModule.sub_smul, ← h, ← h, CStarModule.inner_smul_left,
      (semigroupAction A E).mul_smul, sub_self]
  -- hence `c * inner u v = 0`, and `star c` is a difference of inner products
  have hmul (u v : E) : c * inner Bᵐᵒᵖ u v = 0 := by
    rw [← CStarModule.inner_smul_right, hsmul, CStarModule.inner_zero_right]
  refine sub_eq_zero.1 (mul_star_self_eq_zero.1 (?_ : c * star c = 0))
  rw [hc, star_sub, CStarModule.star_inner, CStarModule.star_inner, ← hc, mul_sub, hmul, hmul,
    sub_self]

/-- The left action of one of two compatible Hilbert module structures. -/
private noncomputable def smulAction : A →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ E E where
  toFun a := .ofAdjointPair (a • ·) (star a • ·) (inner_smul_left_of_compatible h a)
  map_smul' c a := AdjointableMap.ext fun x ↦ by
    simpa using (CStarModule.isScalarTower A E).smul_assoc c a x
  map_zero' := AdjointableMap.ext fun x ↦
    (AdjointableMap.ofAdjointPair_apply ..).trans ((smulWithZero A E).zero_smul x)
  map_add' a b := AdjointableMap.ext fun x ↦ by simpa using CStarModule.add_smul a b x
  map_mul' a b := AdjointableMap.ext fun x ↦ by
    simpa [mul_apply_eq_comp] using (semigroupAction A E).mul_smul a b x
  map_star' a := AdjointableMap.ext fun x ↦ by simp [AdjointableMap.star_eq_adjoint]

private theorem smulAction_apply (a : A) (x : E) : smulAction h a x = a • x :=
  -- `smulAction h a` is an `ofAdjointPair` by definition
  AdjointableMap.ofAdjointPair_apply ..

/-- **Imprimitivity bimodules from two Hilbert module structures.** A Banach space `E` with a full
left Hilbert `A`-module structure, `_A⟨x, y⟩ = inner A y x`, and a full right Hilbert `B`-module
structure satisfying `_A⟨x, y⟩ z = x ⟨y, z⟩_B` is an `A`–`B` imprimitivity bimodule. -/
noncomputable def ofCStarModule : ImprimitivityBimodule A B E :=
  ofLeftInner (smulAction h) (fun x y ↦ inner A y x) hB
    (fun a x y ↦ by rw [smulAction_apply, CStarModule.inner_smul_right])
    (fun x y z ↦ by rw [smulAction_apply, h])
    (by
      refine (CStarModule.isFull_iff_dense.1 hA).mono ?_
      rw [innerSubmodule_def]
      refine Submodule.span_mono ?_
      rintro _ ⟨⟨x, y⟩, rfl⟩
      exact ⟨(y, x), rfl⟩)

@[simp]
theorem action_ofCStarModule_apply (a : A) (x : E) :
    (ofCStarModule hA hB h).action a x = a • x := by
  rw [ofCStarModule, action_ofLeftInner, smulAction_apply]

@[simp]
theorem leftInner_ofCStarModule (x y : E) :
    (ofCStarModule hA hB h).leftInner x y = inner A y x :=
  leftInner_ofLeftInner ..

end OfCStarModule

/-- The two definitions agree: an imprimitivity bimodule is recovered from its two Hilbert module
structures. In the other direction see `action_ofCStarModule_apply` and
`leftInner_ofCStarModule`. -/
@[simp]
theorem ofCStarModule_leftCStarModule [PartialOrder A] [StarOrderedRing A]
    (X : ImprimitivityBimodule A B E) :
    letI := X.leftSMul
    letI := X.leftCStarModule
    ofCStarModule X.isFull_leftCStarModule X.isFull X.action_leftInner_apply = X := by
  let := X.leftSMul
  let := X.leftCStarModule
  exact ext fun a x ↦ (action_ofCStarModule_apply ..).trans (X.leftSMul_smul a x)

/-! ### Basic examples -/

section Examples

variable (E) in
/-- A full right Hilbert `B`-module `E` is a `K_B(E)`–`B` imprimitivity bimodule. -/
noncomputable def compactOperatorIdeal (hE : CStarModule.IsFull Bᵐᵒᵖ E) :
    ImprimitivityBimodule (AdjointableMap.compactOperatorIdeal Bᵐᵒᵖ E) B E :=
  ⟨hE, .refl ℂ _⟩

@[simp]
theorem action_compactOperatorIdeal (hE : CStarModule.IsFull Bᵐᵒᵖ E)
    (T : AdjointableMap.compactOperatorIdeal Bᵐᵒᵖ E) : (compactOperatorIdeal E hE).action T = T :=
  (rfl)

@[simp]
theorem leftInner_compactOperatorIdeal (hE : CStarModule.IsFull Bᵐᵒᵖ E) (x y : E) :
    (compactOperatorIdeal E hE).leftInner x y = AdjointableMap.rankOneIdeal Bᵐᵒᵖ x y :=
  (rfl)

/-- Changing the left algebra of an imprimitivity bimodule along a `⋆`-isomorphism. -/
noncomputable def congrLeft {A' : Type*} [NonUnitalCStarAlgebra A']
    (X : ImprimitivityBimodule A B E) (e : A' ≃⋆ₐ[ℂ] A) : ImprimitivityBimodule A' B E :=
  ⟨X.isFull, e.trans X.compactEquiv⟩

@[simp]
theorem action_congrLeft {A' : Type*} [NonUnitalCStarAlgebra A']
    (X : ImprimitivityBimodule A B E) (e : A' ≃⋆ₐ[ℂ] A) (a : A') :
    (X.congrLeft e).action a = X.action (e a) :=
  (rfl)

@[simp]
theorem leftInner_congrLeft {A' : Type*} [NonUnitalCStarAlgebra A']
    (X : ImprimitivityBimodule A B E) (e : A' ≃⋆ₐ[ℂ] A) (x y : E) :
    (X.congrLeft e).leftInner x y = e.symm (X.leftInner x y) :=
  (rfl)

variable (B) in
/-- A C⋆-algebra `B` is a `B`–`B` imprimitivity bimodule, with `⟨x, y⟩ = x⋆ y` on the right and
`⟨x, y⟩ = x y⋆` on the left. -/
noncomputable def refl : ImprimitivityBimodule B B B :=
  ⟨CStarModule.isFull_mulOpposite_self, AdjointableMap.compactOperatorMulOppositeStarAlgEquiv B⟩

@[simp]
theorem action_refl : (refl B).action = AdjointableMap.mulLeftStarHom B :=
  NonUnitalStarAlgHom.ext fun a ↦ by
    rw [← coe_compactEquiv, AdjointableMap.mulLeftStarHom_apply]
    exact AdjointableMap.coe_compactOperatorMulOppositeStarAlgEquiv_apply a

@[simp]
theorem leftInner_refl (x y : B) : (refl B).leftInner x y = x * star y :=
  -- the left inner product of `refl B` is this inverse at `θ_{x,y}`, by definition
  AdjointableMap.compactOperatorMulOppositeStarAlgEquiv_symm_rankOne x y

/-- A `⋆`-isomorphism `e : A ≃ B` makes `B` an `A`–`B` imprimitivity bimodule, with left action
`a x = e a * x`. -/
noncomputable def ofStarAlgEquiv (e : A ≃⋆ₐ[ℂ] B) : ImprimitivityBimodule A B B :=
  (refl B).congrLeft e

@[simp]
theorem action_ofStarAlgEquiv_apply (e : A ≃⋆ₐ[ℂ] B) (a : A) (x : B) :
    (ofStarAlgEquiv e).action a x = e a * x := by
  simp [ofStarAlgEquiv]

@[simp]
theorem leftInner_ofStarAlgEquiv (e : A ≃⋆ₐ[ℂ] B) (x y : B) :
    (ofStarAlgEquiv e).leftInner x y = e.symm (x * star y) := by
  simp [ofStarAlgEquiv]

end Examples

end ImprimitivityBimodule

end TauCeti
