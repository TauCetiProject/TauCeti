/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarAut
public import TauCeti.Algebra.Group.TypeTags.IntDual
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Basic
public import TauCeti.Topology.Algebra.PointTopology.Group
public import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.Algebra.HopfAlgebra.GroupLike.FiniteGeneration
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.RingTheory.TensorProduct.LiftEquiv

/-!
# Points of a group of multiplicative type over a splitting field

Let `H` be a Hopf algebra over a commutative semiring `k`, and let `L` be a commutative `k`-algebra
without zero divisors, for instance a field, such that `L ⊗[k] H` is torsion-free over `L` and
spanned by its group-like elements. For the affine group `T = Spec H` this says that `T` becomes
diagonalizable over `L`. Let `X` be the group of group-like elements of `L ⊗[k] H`, that is the
group of characters of `T` over `L`. A point of `T` with values in an `L`-algebra `A` is then the
same as a homomorphism `X →* Aˣ`.

An automorphism `σ` of `L` over `k` acts on `T(L)` and on `X`. Under the identification of `T(L)`
with `X →* Lˣ` it acts by `b ↦ σ ∘ b ∘ σ⁻¹`.

## Main definitions

* `TauCeti.MultiplicativeType.SplitsOver`: the condition that the group-like elements span
  `L ⊗[k] H`.
* `TauCeti.MultiplicativeType.splitPointsMulEquiv`: the isomorphism from the group of points
  `H →ₐ[k] A` to the group of homomorphisms `X →* Aˣ`.

## Main results

* `TauCeti.MultiplicativeType.val_splitPointsMulEquiv_apply`: the homomorphism attached to a point
  sends a character to its value at the point.
* `TauCeti.MultiplicativeType.continuous_splitPointsMulEquiv_apply`: the value of a character at a
  point is continuous in the point.
* `TauCeti.MultiplicativeType.exists_forall_valuation_apply_le`: every function on `Spec H` has
  bounded valuation on the points at which all characters have valuation at most `1`.
* `TauCeti.MultiplicativeType.splitPointsMulEquiv_mapValue_apply`: a map of coefficient
  algebras over an automorphism of `L` acts through its inverse on characters.
* `TauCeti.MultiplicativeType.splitPointsMulEquiv_mapValue`,
  `TauCeti.MultiplicativeType.splitPointsMulEquiv_mapDomain`: the isomorphism is natural in the
  `L`-algebra and in the group.
* `TauCeti.MultiplicativeType.splitPointsMulEquiv_comp_mapValue_algEquiv`,
  `TauCeti.MultiplicativeType.splitPointsMulEquiv_mapValue_algEquiv`: the isomorphism carries the
  action of `σ` on `T(L)` to `MonoidHom.conjComp`.
-/

public section

open TensorProduct WithConv

namespace TauCeti.MultiplicativeType

section Defs

variable (k L H : Type*) [CommSemiring k] [CommSemiring L] [Algebra k L] [CommSemiring H]
  [HopfAlgebra k H]

/-- The affine group `Spec H` over `k` **splits over** `L`: the group-like elements span
`L ⊗[k] H`. If `L` has no zero divisors and `L ⊗[k] H` is torsion-free over `L`, for instance if `L`
is a field, this says that `Spec H` becomes diagonalizable over `L`. -/
abbrev SplitsOver : Prop :=
  Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤

end Defs

/-- If the characters over a faithfully flat splitting algebra are finitely generated,
the group is of finite type over the base. -/
theorem SplitsOver.finiteType {k L H : Type*} [CommRing k] [CommRing L] [Algebra k L]
    [Module.FaithfullyFlat k L] [CommRing H] [HopfAlgebra k H] (hsplit : SplitsOver k L H)
    [Group.FG (CharacterGroup k L H)] : Algebra.FiniteType k H := by
  have := TauCeti.GroupLike.finiteType_of_fg_of_groupLikeSetSpan_eq_top L (L ⊗[k] H)
    (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mpr hsplit)
  exact .of_finiteType_tensorProduct_of_faithfullyFlat L

section Points

variable {k L H : Type*} [CommSemiring k] [CommRing L] [NoZeroDivisors L] [Algebra k L]
  [CommSemiring H] [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)]
  (A : Type*) [CommSemiring A] [Algebra L A] [Algebra k A] [IsScalarTower k L A]
  (hsplit : SplitsOver k L H)

/-- **Points of a group which is diagonalizable over `L`.** Suppose that `L` has no zero divisors
and that `L ⊗[k] H` is torsion-free over `L`. If `Spec H` splits over `L`, its group of points with
values in an `L`-algebra `A` is isomorphic to the group of homomorphisms from its characters over
`L` to `Aˣ`. -/
noncomputable def splitPointsMulEquiv :
    WithConv (H →ₐ[k] A) ≃* (CharacterGroup k L H →* Aˣ) :=
  (AlgHom.baseChangePointsMulEquiv (K := L)).trans <|
    (GroupLike.evaluationBialgEquiv L (L ⊗[k] H) hsplit).mapDomainMulEquiv.trans
      DiagonalizableGroup.pointsMulEquiv

/-- The homomorphism attached to a point sends a character to its value at the point. -/
@[simp]
theorem val_splitPointsMulEquiv_apply (b : WithConv (H →ₐ[k] A)) (χ : CharacterGroup k L H) :
    (splitPointsMulEquiv A hsplit b χ : A) = AlgHom.liftEquiv k L H A b.ofConv χ.val := by
  simp [splitPointsMulEquiv]

/-- The homomorphism attached to a point `b` sends a character over `L` to its value at the point of
the scalar extension `L ⊗[k] H` given by `b`. -/
theorem splitPointsMulEquiv_apply (b : WithConv (H →ₐ[k] A)) (χ : CharacterGroup k L H) :
    splitPointsMulEquiv A hsplit b χ =
      χ.characterValue A (AlgHom.baseChangePointsMulEquiv (K := L) b) :=
  Units.ext <| by
    rw [val_splitPointsMulEquiv_apply, GroupLike.val_characterValue,
      AlgHom.baseChangePointsMulEquiv_apply_ofConv]

open scoped TauCeti.PointTopology in
/-- The value at a character over `L` of the homomorphism attached to a point is continuous in the
point. -/
theorem continuous_splitPointsMulEquiv_apply [TopologicalSpace A] [IsTopologicalSemiring A]
    (χ : CharacterGroup k L H) :
    Continuous fun b : WithConv (H →ₐ[k] A) ↦ splitPointsMulEquiv A hsplit b χ := by
  simp only [splitPointsMulEquiv_apply, ← PointTopology.baseChangePointsContinuousMulEquiv_apply]
  exact (χ.continuous_characterValue).comp
    (PointTopology.baseChangePointsContinuousMulEquiv (K := L)).continuous

/-- For a valuation `v` of `A`, the values `v (f(b))` of a function `f` on `Spec H` are bounded on
the set of points `b` at which every character `χ` over `L` satisfies `v (χ(b)) ≤ 1`. -/
theorem exists_forall_valuation_apply_le {A Γ₀ : Type*} [CommRing A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation A Γ₀) (f : H) :
    ∃ γ : Γ₀, ∀ b : WithConv (H →ₐ[k] A),
      (∀ χ : CharacterGroup k L H, v (splitPointsMulEquiv A hsplit b χ) ≤ 1) →
        v (b.ofConv f) ≤ γ := by
  -- Bound the values of every element of `L ⊗[k] H`, by induction on its expansion in characters.
  suffices h : ∀ z ∈ Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))),
      ∃ γ : Γ₀, ∀ b : WithConv (H →ₐ[k] A),
        (∀ χ : CharacterGroup k L H, v (splitPointsMulEquiv A hsplit b χ) ≤ 1) →
          v (AlgHom.liftEquiv k L H A b.ofConv z) ≤ γ by
    simpa using h (1 ⊗ₜ f) (hsplit ▸ Submodule.mem_top)
  intro z hz
  induction hz using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨χ, rfl⟩ := hx
    exact ⟨1, fun b hb ↦ by simpa using hb χ⟩
  | zero => exact ⟨0, fun b _ ↦ by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨γ, hγ⟩ := hx
    obtain ⟨δ, hδ⟩ := hy
    exact ⟨max γ δ, fun b hb ↦ by
      rw [map_add]
      exact (v.map_add _ _).trans (max_le_max (hγ b hb) (hδ b hb))⟩
  | smul c x _ hx =>
    obtain ⟨γ, hγ⟩ := hx
    exact ⟨v (algebraMap L A c) * γ, fun b hb ↦ by
      rw [map_smul, Algebra.smul_def, map_mul]
      gcongr
      exact hγ b hb⟩

/-- The point attached to a homomorphism `f` takes the value `f χ` at the character `χ`. -/
@[simp]
theorem liftEquiv_splitPointsMulEquiv_symm_apply (f : CharacterGroup k L H →* Aˣ)
    (χ : CharacterGroup k L H) :
    AlgHom.liftEquiv k L H A ((splitPointsMulEquiv A hsplit).symm f).ofConv χ.val = f χ := by
  rw [← val_splitPointsMulEquiv_apply A hsplit, MulEquiv.apply_symm_apply]

variable {A} in
/-- **Semilinear naturality.** Suppose that the coefficient map `q` agrees on `L` with
the automorphism `σ`. Evaluating the image of a point at `χ` applies `q` to its value
at `σ⁻¹ • χ`. The choice of `σ` is not determined by the left side, so this is not a
simplification rule. -/
theorem splitPointsMulEquiv_mapValue_apply {B : Type*} [CommSemiring B] [Algebra L B]
    [Algebra k B] [IsScalarTower k L B] (q : A →ₐ[k] B) (σ : L ≃ₐ[k] L)
    (hq : ∀ a, q (algebraMap L A a) = algebraMap L B (σ a))
    (b : WithConv (H →ₐ[k] A)) (χ : CharacterGroup k L H) :
    splitPointsMulEquiv B hsplit (AlgHom.mapValue q b) χ =
      Units.map (q : A →* B) (splitPointsMulEquiv A hsplit b (σ⁻¹ • χ)) := by
  apply Units.ext
  have h := AlgHom.liftEquiv_rTensor_apply b.ofConv (σ : L →ₐ[k] L) q hq (σ⁻¹ • χ).val
  rw [ScalarAut.algebraTensorProductMap_eq_smul, ← ScalarAut.val_smul, smul_inv_smul] at h
  simpa only [val_splitPointsMulEquiv_apply, Units.coe_map, MonoidHom.coe_ofClass,
    AlgHom.mapValue_apply, ofConv_toConv] using h

variable {A} in
/-- **Naturality in the algebra.** Let `f : A →ₐ[L] B` be a homomorphism of `L`-algebras. The
homomorphism attached to the image `f ∘ b` of a point `b` with values in `A` is the composite of the
homomorphism attached to `b` with the map `Aˣ → Bˣ` induced by `f`. -/
theorem splitPointsMulEquiv_mapValue {B : Type*} [CommSemiring B] [Algebra L B] [Algebra k B]
    [IsScalarTower k L B] (f : A →ₐ[L] B) (b : WithConv (H →ₐ[k] A)) :
    splitPointsMulEquiv B hsplit (AlgHom.mapValue (f.restrictScalars k) b) =
      (Units.map (f : A →* B)).comp (splitPointsMulEquiv A hsplit b) := by
  refine MonoidHom.ext fun χ ↦ Units.ext ?_
  rw [splitPointsMulEquiv_mapValue_apply hsplit (f.restrictScalars k)
    (1 : L ≃ₐ[k] L) (fun a ↦ by simp)]
  simp [Units.coe_map]

/-- **Naturality in the group.** Let `φ : H →ₐc[k] H'` be a morphism of coordinate rings. The
homomorphism attached to the image `b ∘ φ` of a point `b` of `Spec H'` is the composite of the map
on characters induced by `φ` with the homomorphism attached to `b`. -/
theorem splitPointsMulEquiv_mapDomain {H' : Type*} [CommSemiring H'] [HopfAlgebra k H']
    [Module.IsTorsionFree L (L ⊗[k] H')] (hsplit' : SplitsOver k L H') (φ : H →ₐc[k] H')
    (b : WithConv (H' →ₐ[k] A)) :
    splitPointsMulEquiv A hsplit (BialgHom.mapDomain φ b) =
      (splitPointsMulEquiv A hsplit' b).comp (characterMap L φ) := by
  refine MonoidHom.ext fun χ ↦ Units.ext ?_
  rw [val_splitPointsMulEquiv_apply, ← AlgHom.baseChangePointsMulEquiv_apply_ofConv,
    BialgHom.baseChangePointsMulEquiv_mapDomain, BialgHom.mapDomain_apply_apply,
    AlgHom.baseChangePointsMulEquiv_apply_ofConv, MonoidHom.comp_apply,
    val_splitPointsMulEquiv_apply, val_characterMap_apply]

end Points

section Frobenius

variable {k L H : Type*} [CommSemiring k] [CommRing L] [NoZeroDivisors L] [Algebra k L]
  [CommSemiring H] [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)]
  (hsplit : SplitsOver k L H)

/-- An automorphism `σ` of `L` over `k` acts on the points of `H` in `L`, viewed as homomorphisms
from the characters to `Lˣ`, by `b ↦ σ ∘ b ∘ σ⁻¹`. -/
theorem splitPointsMulEquiv_comp_mapValue_algEquiv (σ : L ≃ₐ[k] L) :
    ((splitPointsMulEquiv L hsplit : WithConv (H →ₐ[k] L) →* _)).comp
        (AlgHom.mapValue (σ : L →ₐ[k] L)) =
      (MonoidHom.conjComp (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ)
        (Units.map (σ : L →* L))).comp (splitPointsMulEquiv L hsplit) := by
  refine MonoidHom.ext fun b ↦ MonoidHom.ext fun χ ↦ Units.ext ?_
  simpa only [MonoidHom.comp_apply, MonoidHom.coe_ofClass,
    MonoidHom.conjComp_apply_apply, MulDistribMulAction.toMulEquiv_symm_apply,
    Units.coe_map, AlgEquiv.coe_toAlgHom] using
    congrArg Units.val (splitPointsMulEquiv_mapValue_apply hsplit (σ : L →ₐ[k] L) σ
      (fun a ↦ by simp) b χ)

/-- The homomorphism attached to the image `σ(b)` of a point `b` is `σ ∘ b ∘ σ⁻¹`. -/
theorem splitPointsMulEquiv_mapValue_algEquiv (σ : L ≃ₐ[k] L) (b : WithConv (H →ₐ[k] L)) :
    splitPointsMulEquiv L hsplit (AlgHom.mapValue (σ : L →ₐ[k] L) b) =
      MonoidHom.conjComp (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ)
        (Units.map (σ : L →* L)) (splitPointsMulEquiv L hsplit b) := by
  simpa only [MonoidHom.comp_apply, MonoidHom.coe_ofClass] using
    DFunLike.congr_fun (splitPointsMulEquiv_comp_mapValue_algEquiv hsplit σ) b

end Frobenius

end TauCeti.MultiplicativeType
