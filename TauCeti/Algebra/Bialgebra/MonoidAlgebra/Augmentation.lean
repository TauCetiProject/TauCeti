/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.Algebra.MonoidAlgebra.ComapDomain
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.LocalProperties.Basic
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
import TauCeti.Algebra.Group.TypeTags.Hom
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.RingTheory.OrzechProperty

/-!
# The monoid-algebra counit is the coefficient sum

This identifies the bialgebra counit with the augmentation used in the ideal-theoretic exactness of
monoid algebras, and the bialgebra map induced by a monoid homomorphism with the ring map
`MonoidAlgebra.mapDomainRingHom` appearing there. In particular, a surjective monoid homomorphism
induces a surjective bialgebra map of monoid algebras. Over a nontrivial semiring the converse
holds, which bounds the rank of the target for finitely generated commutative groups; if the source
is free of finite rank at most the rank of the target, the homomorphism is also injective. Over a
commutative ring, it follows by localization that every surjective bialgebra map `R[X] → R[Y]` is
injective for such commutative groups `X` and `Y`. For an injective monoid homomorphism, the
restriction of coefficients is a linear left inverse of the bialgebra map.
-/

public section

namespace TauCeti.MonoidAlgebra

/-- The counit of a monoid algebra over its coefficient semiring is its coefficient-sum
augmentation. -/
@[simp]
theorem counitAlgHom_toRingHom (R M : Type*) [CommSemiring R] [Monoid M] :
    (Bialgebra.counitAlgHom R (MonoidAlgebra R M) : MonoidAlgebra R M →+* R) =
      MonoidAlgebra.augmentation R M := by
  apply MonoidAlgebra.ringHom_ext <;> intro <;> simp

/-- Forgetting the coalgebra structure gives the algebra homomorphism induced by the
same monoid homomorphism. This is untagged so one can still apply the bialgebra API. -/
theorem _root_.MonoidAlgebra.mapDomainBialgHom_toAlgHom (R : Type*) {M : Type*} {N : Type*}
    [CommSemiring R] [Monoid M] [Monoid N] (f : M →* N) :
    (MonoidAlgebra.mapDomainBialgHom R f).toAlgHom = MonoidAlgebra.mapDomainAlgHom R R f :=
  (rfl)

/-- The bialgebra map of monoid algebras induced by a monoid homomorphism is, as a ring
homomorphism, `MonoidAlgebra.mapDomainRingHom`. -/
@[simp]
theorem mapDomainBialgHom_toRingHom (R : Type*) {M N : Type*} [CommSemiring R] [Monoid M]
    [Monoid N] (f : M →* N) :
    ((MonoidAlgebra.mapDomainBialgHom R f : MonoidAlgebra R M →ₐ[R] MonoidAlgebra R N) :
        MonoidAlgebra R M →+* MonoidAlgebra R N) =
      MonoidAlgebra.mapDomainRingHom R f :=
  rfl

/-- The bialgebra map of monoid algebras induced by a monoid homomorphism `f` is, as a function,
`MonoidAlgebra.mapDomain f`. This is not a `simp` lemma, because Mathlib states its `simp` lemmas
for `MonoidAlgebra.mapDomainBialgHom`. -/
theorem coe_mapDomainBialgHom (R : Type*) {M N : Type*} [CommSemiring R] [Monoid M] [Monoid N]
    (f : M →* N) :
    ⇑(MonoidAlgebra.mapDomainBialgHom R f) = MonoidAlgebra.mapDomain (R := R) f :=
  funext fun x ↦ MonoidAlgebra.ext <| by
    rw [MonoidAlgebra.coeff_mapDomainBialgHom_apply, MonoidAlgebra.coeff_mapDomain]

/-- A surjective monoid homomorphism induces a surjective bialgebra map of monoid algebras. -/
theorem mapDomainBialgHom_surjective_of_surjective (R : Type*) {M N : Type*} [CommSemiring R]
    [Monoid M] [Monoid N] {f : M →* N} (hf : Function.Surjective f) :
    Function.Surjective (MonoidAlgebra.mapDomainBialgHom R f) := by
  rw [coe_mapDomainBialgHom]
  exact MonoidAlgebra.mapDomain_surjective hf

/-- Over a nontrivial semiring, a monoid homomorphism that induces a surjective bialgebra map of
monoid algebras is surjective.
This is the converse of `mapDomainBialgHom_surjective_of_surjective`. -/
theorem surjective_of_mapDomainBialgHom_surjective {R M N : Type*} [CommSemiring R] [Nontrivial R]
    [Monoid M] [Monoid N] {f : M →* N}
    (hf : Function.Surjective (MonoidAlgebra.mapDomainBialgHom R f)) : Function.Surjective f := by
  rw [coe_mapDomainBialgHom] at hf
  exact fun x ↦ (MonoidAlgebra.mem_range_mapDomain_iff (MonoidAlgebra.single x (1 : R))).1
    (hf _) x (by simp)

/-- Over a nontrivial semiring, if a homomorphism `X → Y` of commutative groups induces a surjective
bialgebra map of monoid algebras and `X` is finitely generated, then the rank of `Y` is at most the
rank of `X`. -/
theorem finrank_additive_le_of_mapDomainBialgHom_surjective {R X Y : Type*} [CommSemiring R]
    [Nontrivial R] [CommGroup X] [Module.Finite ℤ (Additive X)] [CommGroup Y] {f : X →* Y}
    (hf : Function.Surjective (MonoidAlgebra.mapDomainBialgHom R f)) :
    Module.finrank ℤ (Additive Y) ≤ Module.finrank ℤ (Additive X) := by
  refine LinearMap.finrank_le_finrank_of_surjective (f := f.toAdditive.toIntLinearMap) ?_
  rw [AddMonoidHom.coe_toIntLinearMap, MonoidHom.toAdditive_surjective_iff]
  exact surjective_of_mapDomainBialgHom_surjective hf

/-- Over a nontrivial semiring, let a homomorphism `X → Y` of commutative groups induce a surjective
bialgebra map of monoid algebras, and let `X` be free of finite rank at most the rank of `Y`. Then
the homomorphism `X → Y` is injective, and hence bijective. -/
theorem injective_of_mapDomainBialgHom_surjective_of_finrank_le {R X Y : Type*} [CommSemiring R]
    [Nontrivial R] [CommGroup X] [Module.Finite ℤ (Additive X)] [Module.Free ℤ (Additive X)]
    [CommGroup Y] {f : X →* Y} (hf : Function.Surjective (MonoidAlgebra.mapDomainBialgHom R f))
    (h : Module.finrank ℤ (Additive X) ≤ Module.finrank ℤ (Additive Y)) :
    Function.Injective f := by
  let ψ : Additive X →ₗ[ℤ] Additive Y := f.toAdditive.toIntLinearMap
  have hψ : Function.Surjective ψ := by
    rw [AddMonoidHom.coe_toIntLinearMap, MonoidHom.toAdditive_surjective_iff]
    exact surjective_of_mapDomainBialgHom_surjective hf
  have hinj := (hψ.bijective_of_finrank_le h).injective
  rwa [AddMonoidHom.coe_toIntLinearMap, MonoidHom.coe_toAdditive, Equiv.comp_injective,
    Equiv.injective_comp] at hinj

/-- An injective monoid homomorphism induces an injective bialgebra map of monoid algebras. -/
theorem mapDomainBialgHom_injective_of_injective (R : Type*) {M N : Type*} [CommSemiring R]
    [Monoid M] [Monoid N] {f : M →* N} (hf : Function.Injective f) :
    Function.Injective (MonoidAlgebra.mapDomainBialgHom R f) := by
  rw [coe_mapDomainBialgHom]
  exact MonoidAlgebra.mapDomain_injective hf

/-- **Closed diagonalizable subgroups of full rank.** Let `D(Y) → D(X)` be a closed immersion of
diagonalizable groups over a commutative ring, on coordinates a surjection. If `X` is free of finite
rank at most the rank of `Y`, then it is an isomorphism. -/
theorem injective_of_bialgHom_surjective_of_finrank_le {k X Y : Type*} [CommRing k]
    [CommGroup X] [Module.Finite ℤ (Additive X)] [Module.Free ℤ (Additive X)] [CommGroup Y]
    {f : MonoidAlgebra k X →ₐc[k] MonoidAlgebra k Y} (hf : Function.Surjective f)
    (h : Module.finrank ℤ (Additive X) ≤ Module.finrank ℤ (Additive Y)) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun p hp ↦ MonoidAlgebra.ext <|
    Finsupp.ext fun x ↦ eq_zero_of_localization _ fun M hM ↦ ?_
  -- Over the local ring `L` of `k` at a maximal ideal, `f` is induced by a homomorphism `X → Y`.
  let L := Localization.AtPrime M
  let g := (f.monoidAlgebraBaseChange L).comp
    (MonoidAlgebra.scalarTensorBialgEquiv k L (G := X)).symm.toBialgHom
  have hg : Function.Surjective g := (BialgHom.monoidAlgebraBaseChange_surjective L hf).comp
    (MonoidAlgebra.scalarTensorBialgEquiv k L (G := X)).symm.surjective
  have hinj : Function.Injective g := by
    rw [← MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHomPreimage L g] at hg ⊢
    exact mapDomainBialgHom_injective_of_injective L
      (injective_of_mapDomainBialgHom_surjective_of_finrank_le hg h)
  have hp' : MonoidAlgebra.mapAlgHom X (Algebra.ofId k L) p = 0 := by
    refine (injective_iff_map_eq_zero g).1 hinj _ ?_
    rw [← one_smul L (MonoidAlgebra.mapAlgHom X (Algebra.ofId k L) p),
      ← MonoidAlgebra.scalarTensorBialgEquiv_tmul]
    simp [g, hp, -MonoidAlgebra.scalarTensorBialgEquiv_tmul]
  simpa [Algebra.ofId_apply] using congrArg (·.coeff x) hp'

/-- For an injective monoid homomorphism `f`, the restriction of coefficients along `f` is a linear
left inverse of the bialgebra map induced by `f`. -/
theorem comapDomainLinearMap_comp_mapDomainBialgHom {R M N : Type*} [CommSemiring R] [Monoid M]
    [Monoid N] (f : M →* N) (hf : Function.Injective f) :
    MonoidAlgebra.comapDomainLinearMap f hf ∘ₗ
      (MonoidAlgebra.mapDomainBialgHom R f :
        MonoidAlgebra R M →ₐ[R] MonoidAlgebra R N).toLinearMap = .id := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, BialgHom.coe_toAlgHom, coe_mapDomainBialgHom,
    MonoidAlgebra.comapDomainLinearMap_mapDomain, LinearMap.id_apply]

end TauCeti.MonoidAlgebra
