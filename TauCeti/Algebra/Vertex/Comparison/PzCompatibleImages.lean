/-
Copyright (c) 2026 Leonardo Rastelli, Fedor K. Popov and the Tau Ceti contributors.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, and Claude.
module

public import TauCeti.Algebra.Vertex.Module.KernelImage
public import TauCeti.Algebra.Vertex.Module.Cyclic
public import TauCeti.Algebra.Vertex.Module.Ordinary.Basic
public import TauCeti.LinearAlgebra.Eigenspace.Transport
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Compatible images in a P(z) tensor dual

Fix a nonzero insertion point and an actual compatible weak-module carrier in the algebraic
dual of a tensor product.  An all-mode map into that carrier has a genuine mode-stable linear
range, factors through the restricted action on its range, and every vector in the range
satisfies the carrier's local delta compatibility and lower-truncation conditions.

The generalized `L(0)` part of an image is exactly the image of the matching generalized part
of a grading-restricted source.  This transfers finite-dimensionality and the integer-coset
lower bound to the image.  The ordinary specialization uses actual eigenspaces.  Binary sums
of compatible maps make their ranges directed, so their submodule sum is their literal union.

These are the image and directed-union steps in Huang--Lepowsky--Zhang IV, Assumption 5.30,
Definition 5.31, Propositions 5.33 and 5.36, and Theorem 5.50.  The fixed-carrier interface keeps
the local P(z) delta formula separate from these image arguments: it records that formula and
the twisted coproduct modes on the actual tensor dual, while this file proves that genuine
all-mode images preserve them.  This avoids importing pending reconstruction or local-grading
developments.
-/

public section

noncomputable section

open scoped TensorProduct VertexOperator

namespace TauCeti.VertexOperatorAlgebraAxioms.Pz

open FormalVertexAxioms

universe u v w

variable {K V M N C M₁ M₂ : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [AddCommGroup C] [Module K C]
  [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
  {A : VertexOperatorAlgebraAxioms K V}

/-! ## Ordinary grading restriction under images -/

end TauCeti.VertexOperatorAlgebraAxioms.Pz

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {K V M N : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {A : VertexOperatorAlgebraAxioms K V}

namespace IsOrdinary

variable {B : A.WeakModule M} {D : A.WeakModule N}

/-- Ordinary structure descends along a surjective all-mode map. -/
theorem surjective (hB : B.IsOrdinary) (f : Hom B D)
    (hf : Function.Surjective f) : D.IsOrdinary where
  iSup_weightSpace_eq_top := by
    have hmap (α : K) : (B.weightSpace α).map f.toLinearMap = D.weightSpace α :=
      hB.map_weightSpace f α |>.trans <| by
      rw [LinearMap.range_eq_top.mpr hf, top_inf_eq]
    calc
      ⨆ α, D.weightSpace α = ⨆ α, (B.weightSpace α).map f.toLinearMap :=
        iSup_congr fun α ↦ (hmap α).symm
      _ = (⨆ α, B.weightSpace α).map f.toLinearMap := by
        rw [← Submodule.map_iSup]
      _ = ⊤ := by
        rw [hB.iSup_weightSpace_eq_top, Submodule.map_top, LinearMap.range_eq_top.mpr hf]
  finiteDimensional_weightSpace α := by
    have hmap : (B.weightSpace α).map f.toLinearMap = D.weightSpace α :=
      hB.map_weightSpace f α |>.trans <| by
        rw [LinearMap.range_eq_top.mpr hf, top_inf_eq]
    rw [← hmap]
    have := hB.finiteDimensional_weightSpace α
    infer_instance
  exists_weightSpace_add_eq_bot α := by
    obtain ⟨n₀, hn₀⟩ := hB.exists_weightSpace_add_eq_bot α
    refine ⟨n₀, fun n hn ↦ ?_⟩
    have hmap : (B.weightSpace (α + n)).map f.toLinearMap = D.weightSpace (α + n) :=
      hB.map_weightSpace f (α + n) |>.trans <| by
        rw [LinearMap.range_eq_top.mpr hf, top_inf_eq]
    rw [← hmap, hn₀ n hn, Submodule.map_bot]

/-- The actual restricted range of an all-mode map from an ordinary source is ordinary. -/
theorem rangeRestrict (hB : B.IsOrdinary) (f : Hom B D) :
    (D.restrict (LinearMap.range f.toLinearMap) f.isStable_range).IsOrdinary := by
  apply hB.surjective f.rangeRestrict
  intro y
  obtain ⟨x, hx⟩ := y.property
  refine ⟨x, Subtype.ext ?_⟩
  exact (f.coe_rangeRestrict_apply x).trans hx

end IsOrdinary

end TauCeti.FormalVertexAxioms.WeakModule

namespace TauCeti.VertexOperatorAlgebraAxioms.Pz

open FormalVertexAxioms

variable {K V M N C M₁ M₂ : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [AddCommGroup C] [Module K C]
  [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
  {A : VertexOperatorAlgebraAxioms K V}

/-! ## A fixed actual P(z)-compatible carrier -/

/-- A fixed compatible weak carrier inside the actual algebraic tensor dual at nonzero `z`.

The ambient modes are the P(z)-twisted coproduct modes on the algebraic dual.  The inclusion is
required to intertwine every one of them.  The last two fields record the full local delta
compatibility and lower-truncation statements already established for every vector of this
carrier; compatible images below inherit the statements at their actual ambient values. -/
structure CompatibleCarrier (A : VertexOperatorAlgebraAxioms K V) (z : K)
    (M₁ M₂ C : Type*) [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂]
    [Module K M₂] [AddCommGroup C] [Module K C] where
  /-- The insertion point is nonzero. -/
  ne_zero : z ≠ 0
  /-- The genuine weak action on the compatible carrier. -/
  weakModule : A.WeakModule C
  /-- Inclusion into the actual algebraic tensor dual. -/
  inclusion : C →ₗ[K] Module.Dual K (M₁ ⊗[K] M₂)
  /-- The carrier is realized as an actual subspace of the tensor dual. -/
  inclusion_injective : Function.Injective inclusion
  /-- The actual P(z)-twisted coproduct modes on the tensor dual. -/
  ambientMode : V → ℤ → Module.End K (Module.Dual K (M₁ ⊗[K] M₂))
  /-- Inclusion intertwines every state mode with the actual ambient P(z) mode. -/
  map_mode : ∀ (a : V) (n : ℤ) (x : C),
    inclusion (((weakModule.field a)[[n]]) x) = ambientMode a n (inclusion x)
  /-- The full local P(z) delta-compatibility predicate on ambient dual vectors. -/
  LocalDeltaCompatible : Module.Dual K (M₁ ⊗[K] M₂) → Prop
  /-- Every vector in the carrier satisfies full local delta compatibility. -/
  localDeltaCompatible_inclusion : ∀ x : C, LocalDeltaCompatible (inclusion x)
  /-- The P(z) lower-truncation predicate on ambient dual vectors. -/
  LowerTruncated : Module.Dual K (M₁ ⊗[K] M₂) → Prop
  /-- Every vector in the carrier is lower truncated for the actual P(z) action. -/
  lowerTruncated_inclusion : ∀ x : C, LowerTruncated (inclusion x)

namespace CompatibleCarrier

variable {z : K} (P : CompatibleCarrier A z M₁ M₂ C)

/-- An actual compatible map is an all-mode map into the fixed P(z)-compatible carrier. -/
structure Map (B : A.WeakModule M) extends WeakModule.Hom B P.weakModule

namespace Map

variable {P} {B : A.WeakModule M} {D : A.WeakModule N}

instance : FunLike (P.Map B) M C where
  coe f := f.toHom
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact WeakModule.Hom.ext fun x ↦ congrFun h x

instance : LinearMapClass (P.Map B) K M C where
  map_add f := f.toHom.map_add
  map_smulₛₗ f := f.toHom.map_smul

/-- The underlying all-mode morphism. -/
@[coe]
def hom (f : P.Map B) : WeakModule.Hom B P.weakModule := f.toHom

/-- The actual map into the algebraic tensor dual. -/
def toTensorDual (f : P.Map B) : M →ₗ[K] Module.Dual K (M₁ ⊗[K] M₂) :=
  P.inclusion.comp f.toHom.toLinearMap

/-- Compatible maps intertwine every source mode with the actual ambient P(z) mode. -/
theorem map_ambientMode (f : P.Map B) (a : V) (n : ℤ) (x : M) :
    f.toTensorDual (M₁ := M₁) (M₂ := M₂) (((B.field a)[[n]]) x) =
      P.ambientMode a n (f.toTensorDual (M₁ := M₁) (M₂ := M₂) x) := by
  change P.inclusion (f.toHom (((B.field a)[[n]]) x)) =
    P.ambientMode a n (P.inclusion (f.toHom x))
  rw [f.toHom.map_ncoeff_field_apply, P.map_mode]

/-- A compatible map factors through its actual range with the restricted weak action. -/
def rangeRestrict (f : P.Map B) :
    WeakModule.Hom B
      (P.weakModule.restrict (LinearMap.range f.toHom.toLinearMap) f.toHom.isStable_range) :=
  f.toHom.rangeRestrict

/-- Ambient values of range factorization are the original compatible-map values. -/
theorem coe_rangeRestrict_apply (f : P.Map B) (x : M) :
    (f.rangeRestrict x : C) = f x :=
  f.toHom.coe_rangeRestrict_apply x

/-- Every actual value of a compatible map satisfies full local delta compatibility. -/
theorem localDeltaCompatible (f : P.Map B) (x : M) :
    P.LocalDeltaCompatible (f.toTensorDual (M₁ := M₁) (M₂ := M₂) x) :=
  P.localDeltaCompatible_inclusion (f x)

/-- Every actual value of a compatible map is lower truncated. -/
theorem lowerTruncated (f : P.Map B) (x : M) :
    P.LowerTruncated (f.toTensorDual (M₁ := M₁) (M₂ := M₂) x) :=
  P.lowerTruncated_inclusion (f x)

/-- The generalized weight space of the actual restricted range is exactly the image of the
matching generalized source weight space. -/
theorem map_maxGenEigenspace_rangeRestrict (f : P.Map B)
    (hspan : ⨆ α, (B.L 0).maxGenEigenspace α = ⊤) (α : K) :
    ((B.L 0).maxGenEigenspace α).map f.rangeRestrict.toLinearMap =
      ((P.weakModule.restrict (LinearMap.range f.toHom.toLinearMap)
        f.toHom.isStable_range).L 0).maxGenEigenspace α := by
  apply TauCeti.map_maxGenEigenspace_eq_of_intertwine
  · intro y
    obtain ⟨x, hx⟩ := y.property
    exact ⟨x, Subtype.ext ((f.coe_rangeRestrict_apply x).trans hx)⟩
  · exact fun x ↦ f.rangeRestrict.map_L_apply 0 x
  · exact hspan

/-- The actual range action of a compatible map from an ordinary source is ordinary. -/
theorem isOrdinary_range (f : P.Map B) (hB : B.IsOrdinary) :
    (P.weakModule.restrict (LinearMap.range f.toHom.toLinearMap)
      f.toHom.isStable_range).IsOrdinary :=
  hB.rangeRestrict f.toHom

/-- In the ordinary specialization, each weight space of the restricted range is exactly the
image of the matching source weight space. -/
theorem map_weightSpace_rangeRestrict (f : P.Map B) (hB : B.IsOrdinary) (α : K) :
    (B.weightSpace α).map f.rangeRestrict.toLinearMap =
      (P.weakModule.restrict (LinearMap.range f.toHom.toLinearMap)
        f.toHom.isStable_range).weightSpace α := by
  have hsurj : Function.Surjective f.rangeRestrict := by
    intro y
    obtain ⟨x, hx⟩ := y.property
    exact ⟨x, Subtype.ext ((f.coe_rangeRestrict_apply x).trans hx)⟩
  exact hB.map_weightSpace f.rangeRestrict α |>.trans <| by
    rw [LinearMap.range_eq_top.mpr hsurj, top_inf_eq]

/-- The zero map from an arbitrary source is compatible. -/
def zero (P : CompatibleCarrier A z M₁ M₂ C) (B : A.WeakModule M) : P.Map B where
  toLinearMap := 0
  map_ncoeff_field_apply' _ _ _ := by simp

end Map

/-! ## Cyclic carriers and selected source classes -/

/-- The all-mode stable submodule generated by one compatible-carrier vector. -/
def cyclicSubmodule (x : C) : Submodule K C :=
  P.weakModule.stableClosure (Submodule.span K {x})

/-- A vector is locally grading restricted when its cyclic submodule is contained in an actual
stable carrier whose maximal generalized `L(0)`-eigenspaces span, are finite-dimensional, and
vanish sufficiently far down in every integer coset. -/
def LocallyGradingRestricted (x : C) : Prop :=
  ∃ (Q : Submodule K C) (hQ : P.weakModule.IsStable Q), P.cyclicSubmodule x ≤ Q ∧
    (⨆ α, ((P.weakModule.restrict Q hQ).L 0).maxGenEigenspace α = ⊤) ∧
    (∀ α, FiniteDimensional K (((P.weakModule.restrict Q hQ).L 0).maxGenEigenspace α)) ∧
    ∀ α, ∃ n₀ : ℤ, ∀ n : ℤ, n < n₀ →
      ((P.weakModule.restrict Q hQ).L 0).maxGenEigenspace (α + n) = ⊥

/-! ## Binary sums and the directed union of compatible ranges -/

variable {I : Type u} {S : I → Type v} [Nonempty I] [∀ i, AddCommGroup (S i)]
  [∀ i, Module K (S i)]
  (B : ∀ i, A.WeakModule (S i))

/-- An index for an actual compatible map from one of the selected sources. -/
abbrev MapIndex := Σ i, P.Map (B i)

/-- The zero compatible map from any selected source supplies a range index. -/
instance : Nonempty (P.MapIndex B) := by
  let i := Classical.choice (inferInstance : Nonempty I)
  exact ⟨⟨i, Map.zero P (B i)⟩⟩

/-- Closure data supplied by actual binary direct sums in the selected source class.  The
linear equivalence identifies the selected sum source with the product of the two summands,
the mode equation records the coordinatewise weak action, and `sum_apply` says that the
compatible map out of it is the genuine addition map. -/
structure BinarySumClosure where
  /-- A compatible addition map dominating a pair of compatible maps. -/
  sum : ∀ _p _q : P.MapIndex B, P.MapIndex B
  /-- The selected sum source is linearly the binary direct sum of the source spaces. -/
  equiv : ∀ p q : P.MapIndex B, (S p.1 × S q.1) ≃ₗ[K] S (sum p q).1
  /-- Under that equivalence the weak action is coordinatewise, for every state mode. -/
  equiv_map_mode : ∀ (p q : P.MapIndex B) (a : V) (n : ℤ)
      (x : S p.1) (y : S q.1),
    equiv p q ((((B p.1).field a)[[n]]) x, (((B q.1).field a)[[n]]) y) =
      (((B (sum p q).1).field a)[[n]]) (equiv p q (x, y))
  /-- The compatible map on the binary direct sum is addition of the two maps. -/
  sum_apply : ∀ (p q : P.MapIndex B) (x : S p.1) (y : S q.1),
    (sum p q).2 (equiv p q (x, y)) = p.2 x + q.2 y

/-- Closure data for the selected source class used in the HLZ compatible-image construction.

The image of every compatible map is represented, bijectively and mode-equivariantly, by another
selected source.  The restricted contragredient operation is explicitly contravariant on genuine
all-mode maps; the identity and composition laws record the variance rather than treating the
dual operation as an unstructured permutation of indices. -/
structure SelectedSourceClass where
  /-- The maximal generalized weight spaces span every selected source. -/
  iSup_maxGenEigenspace_eq_top : ∀ i, ⨆ α, ((B i).L 0).maxGenEigenspace α = ⊤
  /-- Every generalized weight space of a selected source is finite-dimensional. -/
  finiteDimensional_maxGenEigenspace : ∀ i α,
    FiniteDimensional K (((B i).L 0).maxGenEigenspace α)
  /-- Generalized weights of every selected source are bounded below in each integer coset. -/
  exists_maxGenEigenspace_add_eq_bot : ∀ i α,
    ∃ n₀ : ℤ, ∀ n : ℤ, n < n₀ → ((B i).L 0).maxGenEigenspace (α + n) = ⊥
  /-- Selected sources are closed under the binary sums needed to direct the image ranges. -/
  binarySumClosure : P.BinarySumClosure B
  /-- Index of a selected presentation of a compatible image. -/
  image : P.MapIndex B → I
  /-- A genuine all-mode presentation of each compatible image by a selected source. -/
  imagePresentation : ∀ p : P.MapIndex B,
    WeakModule.Hom (B (image p))
      (P.weakModule.restrict (LinearMap.range p.2.toHom.toLinearMap)
        p.2.toHom.isStable_range)
  /-- The selected image presentation is an equivalence on underlying vectors. -/
  imagePresentation_bijective : ∀ p, Function.Bijective (imagePresentation p)
  /-- The selected restricted contragredient, on objects. -/
  restrictedContragredient : I → I
  /-- Restricted contragredients reverse genuine all-mode maps. -/
  restrictedContragredientMap : ∀ {i j}, WeakModule.Hom (B i) (B j) →
    WeakModule.Hom (B (restrictedContragredient j)) (B (restrictedContragredient i))
  /-- Restricted contragredient preserves identity maps. -/
  restrictedContragredientMap_id : ∀ i,
    restrictedContragredientMap (WeakModule.Hom.id (B i)) =
      WeakModule.Hom.id (B (restrictedContragredient i))
  /-- Restricted contragredient reverses composition. -/
  restrictedContragredientMap_comp : ∀ {i j k}
      (f : WeakModule.Hom (B i) (B j)) (g : WeakModule.Hom (B j) (B k)),
    restrictedContragredientMap (g.comp f) =
      (restrictedContragredientMap f).comp (restrictedContragredientMap g)

/-- The sum of the genuine ranges of all compatible maps from selected sources. -/
def maximalRange : Submodule K C :=
  ⨆ p : P.MapIndex B, LinearMap.range p.2.toHom.toLinearMap

omit [Nonempty I] in
/-- Every compatible range lies in the maximal range. -/
theorem range_le_maximalRange (p : P.MapIndex B) :
    LinearMap.range p.2.toHom.toLinearMap ≤ P.maximalRange B :=
  le_iSup (fun q : P.MapIndex B ↦ LinearMap.range q.2.toHom.toLinearMap) p

omit [Nonempty I] in
/-- The maximal range is stable under every state mode. -/
theorem isStable_maximalRange : P.weakModule.IsStable (P.maximalRange B) := by
  rw [P.weakModule.isStable_iff]
  intro a n x hx
  change x ∈ ⨆ p : P.MapIndex B, LinearMap.range p.2.toHom.toLinearMap at hx
  refine Submodule.iSup_induction
    (fun p : P.MapIndex B ↦ LinearMap.range p.2.toHom.toLinearMap)
    (motive := fun x ↦ ((P.weakModule.field a)[[n]]) x ∈ P.maximalRange B) hx ?_ ?_ ?_
  · intro p x hx
    exact P.range_le_maximalRange B p
      ((P.weakModule.isStable_iff _).1 p.2.toHom.isStable_range a n x hx)
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

namespace BinarySumClosure

omit [Nonempty I] in
/-- Binary direct sums make the genuine compatible ranges directed by inclusion. -/
theorem directed_range (h : P.BinarySumClosure B) :
    Directed (· ≤ ·) (fun p : P.MapIndex B ↦ LinearMap.range p.2.toHom.toLinearMap) := by
  intro p q
  refine ⟨h.sum p q, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨h.equiv p q (x, 0), ?_⟩
    change (h.sum p q).2 (h.equiv p q (x, 0)) = p.2 x
    rw [h.sum_apply]
    simp
  · rintro _ ⟨x, rfl⟩
    refine ⟨h.equiv p q (0, x), ?_⟩
    change (h.sum p q).2 (h.equiv p q (0, x)) = q.2 x
    rw [h.sum_apply]
    simp

/-- Because compatible ranges are directed, their submodule sum is their literal union. -/
theorem mem_maximalRange_iff (h : P.BinarySumClosure B) (x : C) :
    x ∈ P.maximalRange B ↔ ∃ p : P.MapIndex B, x ∈ LinearMap.range p.2.toHom.toLinearMap := by
  change x ∈ ⨆ p : P.MapIndex B, LinearMap.range p.2.toHom.toLinearMap ↔ _
  exact Submodule.mem_iSup_of_directed _ h.directed_range

end BinarySumClosure

namespace SelectedSourceClass

omit [Nonempty I] in
/-- Image closure transfers the spanning generalized-weight decomposition to each actual
restricted compatible range. -/
theorem iSup_maxGenEigenspace_image_eq_top (h : P.SelectedSourceClass B)
    (p : P.MapIndex B) :
    ⨆ α, ((P.weakModule.restrict (LinearMap.range p.2.toHom.toLinearMap)
      p.2.toHom.isStable_range).L 0).maxGenEigenspace α = ⊤ := by
  let f := h.imagePresentation p
  have hf := (h.imagePresentation_bijective p).2
  have hmap (α : K) :
      (((B (h.image p)).L 0).maxGenEigenspace α).map f.toLinearMap =
        ((P.weakModule.restrict (LinearMap.range p.2.toHom.toLinearMap)
          p.2.toHom.isStable_range).L 0).maxGenEigenspace α :=
    TauCeti.map_maxGenEigenspace_eq_of_intertwine hf
      (fun x ↦ f.map_L_apply 0 x) (h.iSup_maxGenEigenspace_eq_top (h.image p)) α
  calc
    ⨆ α, ((P.weakModule.restrict (LinearMap.range p.2.toHom.toLinearMap)
      p.2.toHom.isStable_range).L 0).maxGenEigenspace α =
        ⨆ α, (((B (h.image p)).L 0).maxGenEigenspace α).map f.toLinearMap :=
      iSup_congr fun α ↦ (hmap α).symm
    _ = (⨆ α, ((B (h.image p)).L 0).maxGenEigenspace α).map f.toLinearMap := by
      rw [← Submodule.map_iSup]
    _ = ⊤ := by
      rw [h.iSup_maxGenEigenspace_eq_top, Submodule.map_top,
        LinearMap.range_eq_top.mpr hf]

omit [Nonempty I] in
/-- Image closure transfers finite-dimensionality of every generalized weight space. -/
theorem finiteDimensional_maxGenEigenspace_image (h : P.SelectedSourceClass B)
    (p : P.MapIndex B) (α : K) :
    FiniteDimensional K (((P.weakModule.restrict (LinearMap.range p.2.toHom.toLinearMap)
      p.2.toHom.isStable_range).L 0).maxGenEigenspace α) := by
  let f := h.imagePresentation p
  rw [← TauCeti.map_maxGenEigenspace_eq_of_intertwine
    (h.imagePresentation_bijective p).2 (fun x ↦ f.map_L_apply 0 x)
    (h.iSup_maxGenEigenspace_eq_top (h.image p))]
  have := h.finiteDimensional_maxGenEigenspace (h.image p) α
  infer_instance

omit [Nonempty I] in
/-- Image closure transfers every integer-coset lower bound. -/
theorem exists_maxGenEigenspace_add_eq_bot_image (h : P.SelectedSourceClass B)
    (p : P.MapIndex B) (α : K) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n < n₀ →
      ((P.weakModule.restrict (LinearMap.range p.2.toHom.toLinearMap)
        p.2.toHom.isStable_range).L 0).maxGenEigenspace (α + n) = ⊥ := by
  obtain ⟨n₀, hn₀⟩ := h.exists_maxGenEigenspace_add_eq_bot (h.image p) α
  refine ⟨n₀, fun n hn ↦ ?_⟩
  let f := h.imagePresentation p
  rw [← TauCeti.map_maxGenEigenspace_eq_of_intertwine
    (h.imagePresentation_bijective p).2 (fun x ↦ f.map_L_apply 0 x)
    (h.iSup_maxGenEigenspace_eq_top (h.image p)), hn₀ n hn, Submodule.map_bot]

/-- Every vector in the maximal compatible image has a grading-restricted cyclic carrier. -/
theorem locallyGradingRestricted_of_mem_maximalRange (h : P.SelectedSourceClass B)
    {x : C} (hx : x ∈ P.maximalRange B) : P.LocallyGradingRestricted x := by
  obtain ⟨p, hp⟩ := (BinarySumClosure.mem_maximalRange_iff
    (P := P) (B := B) h.binarySumClosure x).1 hx
  refine ⟨LinearMap.range p.2.toHom.toLinearMap, p.2.toHom.isStable_range, ?_,
    iSup_maxGenEigenspace_image_eq_top (P := P) (B := B) h p,
    finiteDimensional_maxGenEigenspace_image (P := P) (B := B) h p,
    exists_maxGenEigenspace_add_eq_bot_image (P := P) (B := B) h p⟩
  rw [cyclicSubmodule, P.weakModule.stableClosure_le _ _ p.2.toHom.isStable_range,
    Submodule.span_singleton_le_iff_mem]
  exact hp

/-- The precise converse hypothesis in the compatible-image step of HLZ IV, Theorem 5.50:
every locally grading-restricted cyclic carrier embeds in one selected compatible image. -/
def HasCyclicImageConverse : Prop :=
  ∀ x : C, P.LocallyGradingRestricted x →
    ∃ p : P.MapIndex B, P.cyclicSubmodule x ≤ LinearMap.range p.2.toHom.toLinearMap

omit [Nonempty I] in
/-- Under the HLZ cyclic-image converse, local grading restriction puts a vector in the maximal
compatible image. -/
theorem mem_maximalRange_of_locallyGradingRestricted (_h : P.SelectedSourceClass B)
    (hconverse : HasCyclicImageConverse (P := P) B) {x : C}
    (hx : P.LocallyGradingRestricted x) : x ∈ P.maximalRange B := by
  obtain ⟨p, hp⟩ := hconverse x hx
  apply P.range_le_maximalRange B p
  apply hp
  exact P.weakModule.le_stableClosure _ (Submodule.mem_span_singleton_self x)

/-- HLZ IV, Theorem 5.50 at the fixed P(z)-carrier: with image closure, binary sums and the exact
cyclic-image converse, the maximal compatible image is precisely the locally grading-restricted
part of the carrier. -/
theorem mem_maximalRange_iff_locallyGradingRestricted (h : P.SelectedSourceClass B)
    (hconverse : HasCyclicImageConverse (P := P) B) (x : C) :
    x ∈ P.maximalRange B ↔ P.LocallyGradingRestricted x :=
  ⟨locallyGradingRestricted_of_mem_maximalRange (P := P) (B := B) h,
    mem_maximalRange_of_locallyGradingRestricted (P := P) (B := B) h hconverse⟩

end SelectedSourceClass

end CompatibleCarrier

end TauCeti.VertexOperatorAlgebraAxioms.Pz
