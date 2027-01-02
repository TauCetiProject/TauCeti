/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.EssentialImage
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarAut
public import TauCeti.Algebra.Group.TypeTags.IntDual
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Basic
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.Algebra.HopfAlgebra.GroupLike.FiniteGeneration
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.Coalgebra.BaseChange
import TauCeti.Algebra.Coalgebra.Cocommutative
import TauCeti.Algebra.Coalgebra.Comodule.Weight.Regular
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.RingTheory.Invariant.Units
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

* `TauCeti.MultiplicativeType.splitsOver_iff_groupLikeSpannedProperty_baseChange`: for groups of
  finite type over a commutative ring and an algebra which is a field, comparison with
  `TauCeti.DiagonalizableGroup.groupLikeSpannedProperty`.
* `TauCeti.MultiplicativeType.SplitsOver.of_injective`,
  `TauCeti.MultiplicativeType.SplitsOver.of_surjective`: quotients and closed subgroups of a group
  that splits over `L` split over `L`.
* `TauCeti.MultiplicativeType.SplitsOver.isCocomm`: a group that splits over a faithfully flat
  algebra is commutative.
* `TauCeti.MultiplicativeType.val_splitPointsMulEquiv_apply`: the homomorphism attached to a point
  sends a character to its value at the point.
* `TauCeti.MultiplicativeType.exists_forall_valuation_apply_le`: every function on `Spec H` has
  bounded valuation on the points at which all characters have valuation at most `1`.
* `TauCeti.MultiplicativeType.splitPointsMulEquiv_mapValue_apply`: a map of coefficient
  algebras over an automorphism of `L` acts through its inverse on characters.
* `TauCeti.MultiplicativeType.splitPointsMulEquiv_mapValue`,
  `TauCeti.MultiplicativeType.splitPointsMulEquiv_mapDomain`: the isomorphism is natural in the
  `L`-algebra and in the group.
* `TauCeti.MultiplicativeType.splitPointsMulEquiv_mapValue_semilinear`: the isomorphism carries the
  map `T(A) → T(B)` given by a semilinear homomorphism `A → B` to `MonoidHom.conjComp`.
* `TauCeti.MultiplicativeType.splitPointsMulEquiv_comp_mapValue_algEquiv`,
  `TauCeti.MultiplicativeType.splitPointsMulEquiv_mapValue_algEquiv`: the special case of the action
  of an automorphism `σ` of `L` on `T(L)`.
* `TauCeti.MultiplicativeType.splitPointsMulEquiv_mapValue_apply_eq_smul`: the action of an
  automorphism of an extension `L` of a normal splitting field.
* `TauCeti.MultiplicativeType.val_splitPointsMulEquiv_mapValue_gal`: the action of the Galois group
  `Gal(L/K)` of an extension of `K` that contains `M`, through its restriction to `M`.
* `TauCeti.MultiplicativeType.exists_splitPointsMulEquiv_mapValue_toAlgHom_eq_algebraMap`: a
  character that is fixed by `Gal(L/K)` has values in `K` at the points with values in `K`.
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

/-- An affine group of finite type over a commutative ring `k` splits over a `k`-algebra `L` that is
a field exactly when its base change to `L` is diagonalizable, in the sense that its group-like
elements span. -/
theorem splitsOver_iff_groupLikeSpannedProperty_baseChange.{u} {k L : Type u} [CommRing k]
    [Field L] [Algebra k L] {H : FiniteTypeCommHopfAlgCat.{u, u} k} :
    SplitsOver k L H ↔ DiagonalizableGroup.groupLikeSpannedProperty L
      (FiniteTypeCommHopfAlgCat.baseChange (K := L) H) :=
  Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.symm.trans
    (DiagonalizableGroup.groupLikeSpannedProperty_iff L
      (FiniteTypeCommHopfAlgCat.baseChange (K := L) H)).symm

/-- A quotient group of a group which splits over a field `L`, flat over `k`, splits over `L`. In
coordinates, a quotient group is an injective morphism. -/
theorem SplitsOver.of_injective {k L H H' : Type*} [CommRing k] [Field L] [Algebra k L]
    [Module.Flat k L] [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']
    (hsplit : SplitsOver k L H') (φ : H →ₐc[k] H') (hφ : Function.Injective φ) :
    SplitsOver k L H := by
  have h : Function.Injective (Bialgebra.TensorProduct.map (BialgHom.id L L) φ) := by
    rw [BialgHom.coe_tensorProduct_map_id, LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ hφ
  exact Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.1 <|
    CoalgHom.groupLikeSetSpan_eq_top_of_injective
      (Bialgebra.TensorProduct.map (BialgHom.id L L) φ).toCoalgHom h
      (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.2 hsplit)

/-- A closed subgroup of a group which splits over `L` splits over `L`. In coordinates, a closed
subgroup is a surjective morphism. -/
theorem SplitsOver.of_surjective {k L H H' : Type*} [CommRing k] [CommRing L] [Algebra k L]
    [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] (hsplit : SplitsOver k L H)
    (φ : H →ₐc[k] H') (hφ : Function.Surjective φ) : SplitsOver k L H' := by
  have h : Function.Surjective (Bialgebra.TensorProduct.map (BialgHom.id L L) φ) := by
    rw [BialgHom.coe_tensorProduct_map_id, LinearMap.baseChange_eq_lTensor]
    exact LinearMap.lTensor_surjective L hφ
  exact Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.1 <|
    CoalgHom.groupLikeSetSpan_eq_top_of_surjective
      (Bialgebra.TensorProduct.map (BialgHom.id L L) φ).toCoalgHom h
      (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.2 hsplit)

/-- If the characters over a faithfully flat splitting algebra are finitely generated,
the group is of finite type over the base. -/
theorem SplitsOver.finiteType {k L H : Type*} [CommRing k] [CommRing L] [Algebra k L]
    [Module.FaithfullyFlat k L] [CommRing H] [HopfAlgebra k H] (hsplit : SplitsOver k L H)
    [Group.FG (CharacterGroup k L H)] : Algebra.FiniteType k H := by
  have := TauCeti.GroupLike.finiteType_of_fg_of_groupLikeSetSpan_eq_top L (L ⊗[k] H)
    (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mpr hsplit)
  exact .of_finiteType_tensorProduct_of_faithfullyFlat L

/-- A group which splits over a faithfully flat algebra is commutative. -/
theorem SplitsOver.isCocomm {k L H : Type*} [CommRing k] [CommRing L] [Algebra k L]
    [Module.FaithfullyFlat k L] [CommRing H] [HopfAlgebra k H] (hsplit : SplitsOver k L H) :
    Coalgebra.IsCocomm k H := by
  -- `L ⊗[k] H` is a quotient of the group algebra on the characters, which is cocommutative.
  have : Coalgebra.IsCocomm L (L ⊗[k] H) := TauCeti.Coalgebra.IsCocomm.of_surjective
    (MonoidAlgebra.liftGroupLikeBialgHom (R := L) (A := L ⊗[k] H))
      ((GroupLike.liftGroupLikeBialgHom_surjective_iff_span_eq_top L (L ⊗[k] H)).mpr hsplit)
  exact TauCeti.Coalgebra.IsCocomm.of_baseChange (K := L)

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

/-- The point attached to a homomorphism `f` takes the value `f χ` at the character `χ`. -/
@[simp]
theorem liftEquiv_splitPointsMulEquiv_symm_apply (f : CharacterGroup k L H →* Aˣ)
    (χ : CharacterGroup k L H) :
    AlgHom.liftEquiv k L H A ((splitPointsMulEquiv A hsplit).symm f).ofConv χ.val = f χ := by
  rw [← val_splitPointsMulEquiv_apply A hsplit, MulEquiv.apply_symm_apply]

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
/-- Let `f` be a homomorphism from an `L`-algebra `A` to an `L`-algebra `B` which is semilinear over
an automorphism `σ` of `L`. The homomorphism attached to the image `f(b)` of a point `b` with values
in `A` is `f ∘ b ∘ σ⁻¹`. -/
theorem splitPointsMulEquiv_mapValue_semilinear {B : Type*} [CommSemiring B] [Algebra L B]
    [Algebra k B] [IsScalarTower k L B] (σ : L ≃ₐ[k] L) (f : A →ₐ[k] B)
    (hf : ∀ x, f (algebraMap L A x) = algebraMap L B (σ x)) (b : WithConv (H →ₐ[k] A)) :
    splitPointsMulEquiv B hsplit (AlgHom.mapValue f b) =
      MonoidHom.conjComp (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ)
        (Units.map (f : A →* B)) (splitPointsMulEquiv A hsplit b) :=
  MonoidHom.ext fun χ ↦ by
    rw [splitPointsMulEquiv_mapValue_apply hsplit f σ hf, MonoidHom.conjComp_apply_apply,
      MulDistribMulAction.toMulEquiv_symm_apply]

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
  refine MonoidHom.ext fun b ↦ ?_
  have hσ : ((σ : L →ₐ[k] L) : L →* L) = σ := MonoidHom.ext fun x ↦ by simp
  simpa only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, hσ] using
    splitPointsMulEquiv_mapValue_semilinear hsplit σ (σ : L →ₐ[k] L) (fun x ↦ by simp) b

/-- The homomorphism attached to the image `σ(b)` of a point `b` is `σ ∘ b ∘ σ⁻¹`. -/
theorem splitPointsMulEquiv_mapValue_algEquiv (σ : L ≃ₐ[k] L) (b : WithConv (H →ₐ[k] L)) :
    splitPointsMulEquiv L hsplit (AlgHom.mapValue (σ : L →ₐ[k] L) b) =
      MonoidHom.conjComp (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ)
        (Units.map (σ : L →* L)) (splitPointsMulEquiv L hsplit b) := by
  simpa only [MonoidHom.comp_apply, MonoidHom.coe_ofClass] using
    DFunLike.congr_fun (splitPointsMulEquiv_comp_mapValue_algEquiv hsplit σ) b

end Frobenius

section Normal

variable {k M L H : Type*} [Field k] [Field M] [Field L] [CommSemiring H] [HopfAlgebra k H]
  [Algebra k M] [Algebra k L] [Algebra M L] [IsScalarTower k M L] [Normal k M]
  (hsplit : SplitsOver k M H)

/-- An automorphism `g` of an extension `L` of a normal splitting field `M` acts on
`T(L) = Hom(X, Lˣ)`, for the group `X` of characters over `M`, by `t ↦ g ∘ t ∘ g⁻¹`. -/
theorem splitPointsMulEquiv_mapValue_apply_eq_smul (g : Gal(L/k)) (t : WithConv (H →ₐ[k] L))
    (χ : CharacterGroup k M H) :
    splitPointsMulEquiv L hsplit (AlgHom.mapValue (g : L →ₐ[k] L) t) χ =
      g • splitPointsMulEquiv L hsplit t ((AlgEquiv.restrictNormalHom M g)⁻¹ • χ) := by
  rw [splitPointsMulEquiv_mapValue_apply hsplit (g : L →ₐ[k] L) (AlgEquiv.restrictNormalHom M g)
    fun x ↦ (AlgEquiv.restrictNormal_commutes g M x).symm]
  -- The action of `g` on units is `Units.map` of `g`, by definition.
  rfl

/-- Let `L` be an extension of `K` that contains a normal splitting field `M`. For `γ ∈ Gal(L/K)`
and a point `t` of `T(L)`, the value of a character `χ` over `M` at `γ(t)` is `γ` applied to the
value of `γ⁻¹ χ` at `t`, where `γ` acts on characters through its restriction to `M`. -/
theorem val_splitPointsMulEquiv_mapValue_gal {K : Type*} [Field K] [Algebra k K] [Algebra K L]
    [IsScalarTower k K L] (γ : Gal(L/K)) (t : WithConv (H →ₐ[k] L)) (χ : CharacterGroup k M H) :
    (splitPointsMulEquiv L hsplit (AlgHom.mapValue ((γ : L →ₐ[K] L).restrictScalars k) t) χ : L) =
      γ (splitPointsMulEquiv L hsplit t
        ((IntermediateField.restrictRestrictAlgEquivMapHom k M K L γ)⁻¹ • χ)) := by
  rw [← AlgEquiv.toAlgHom_restrictScalars, splitPointsMulEquiv_mapValue_apply_eq_smul,
    AlgEquiv.restrictNormalHom_apply_eq_restrictNormal,
    ← IntermediateField.restrictRestrictAlgEquivMapHom_eq_restrictNormal, AlgEquiv.smul_units_def,
    Units.coe_map, MonoidHom.coe_ofClass, AlgEquiv.coe_restrictScalars]

/-- **Characters defined over `K` have values in `K`.** Let `L` be a Galois extension of `K` that
contains a normal splitting field `M`. The value of a character `χ` over `M` which is fixed by
`Gal(L/K)` at a point `b` with values in `K` is the image in `L` of a unit of `K`. -/
theorem exists_splitPointsMulEquiv_mapValue_toAlgHom_eq_algebraMap {K : Type*} [Field K]
    [Algebra k K] [Algebra K L] [IsScalarTower k K L] [IsGalois K L] (b : WithConv (H →ₐ[k] K))
    {χ : CharacterGroup k M H}
    (hχ : ∀ γ : Gal(L/K), IntermediateField.restrictRestrictAlgEquivMapHom k M K L γ • χ = χ) :
    ∃ u : Kˣ, (splitPointsMulEquiv L hsplit
      (AlgHom.mapValue (IsScalarTower.toAlgHom k K L) b) χ : L) = algebraMap K L u := by
  set b' := AlgHom.mapValue (IsScalarTower.toAlgHom k K L) b
  obtain ⟨u, hu⟩ := Algebra.IsInvariant.exists_unitsMap_eq (A := K) (G := Gal(L/K))
    (u := splitPointsMulEquiv L hsplit b' χ) fun γ ↦ by
      have h := val_splitPointsMulEquiv_mapValue_gal hsplit γ b' χ
      rw [(AlgHom.mem_mrange_mapValue_toAlgHom_iff K).1 ⟨b, rfl⟩ γ, ← map_inv, hχ] at h
      exact h.symm
  exact ⟨u, congrArg Units.val hu.symm⟩

end Normal

end TauCeti.MultiplicativeType
