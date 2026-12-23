/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import TauCeti.Algebra.Bialgebra.Module.Pullback
public import TauCeti.Algebra.Category.HopfModuleCat.Monoidal

/-!
# Pullback of modules along a homomorphism of bialgebras, as a monoidal functor

A homomorphism `φ : H → H'` of bialgebras over a field `k` gives a functor from `H'`-modules to
`H`-modules, `h • m = φ h • m`. The functor is exact, `k`-linear, faithful and monoidal for the
tensor products over `k` with the coproduct actions. If `φ` is surjective, the functor is full.

## Main definitions

* `TauCeti.HopfModuleCat.pullback`: the functor.
* `TauCeti.HopfModuleCat.pullbackCoreMonoidal`: its monoidal structure, which is the identity on
  pure tensors.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace TauCeti

open BialgebraModule

universe u v w

namespace HopfModuleCat

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H] {H' : Type w} [Ring H']
  [Bialgebra k H'] (φ : H →ₐc[k] H')

/-- The pullback of modules along a homomorphism of bialgebras. -/
def pullback : HopfModuleCat k H' ⥤ HopfModuleCat k H :=
  ModuleCat.restrictScalars (φ : H →+* H')

instance : PreservesFiniteLimits (pullback φ) :=
  inferInstanceAs (PreservesFiniteLimits (ModuleCat.restrictScalars.{u} (φ : H →+* H')))

instance : PreservesFiniteColimits (pullback φ) :=
  inferInstanceAs (PreservesFiniteColimits (ModuleCat.restrictScalars.{u} (φ : H →+* H')))

instance : (pullback φ).Additive :=
  inferInstanceAs (ModuleCat.restrictScalars (φ : H →+* H')).Additive

instance : (pullback φ).Faithful :=
  inferInstanceAs (ModuleCat.restrictScalars (φ : H →+* H')).Faithful

/-- The identity from the pullback of `M` to `M`. It is linear over `k`, whose action on the
pullback is defined through `H`. -/
def pullbackEquiv (M : HopfModuleCat k H') : (pullback φ).obj M ≃ₗ[k] M :=
  let e : (pullback φ).obj M ≃+ M := AddEquiv.refl _
  e.toLinearEquiv fun r x => by
    have h (y : (pullback φ).obj M) (h : H) : e (h • y) = φ h • e y := rfl
    rw [← algebraMap_smul H r x, h, AlgHomClass.commutes, algebraMap_smul]

/-- `H` acts on the pullback through `φ`. -/
@[simp]
theorem pullbackEquiv_smul (M : HopfModuleCat k H') (h : H) (x : (pullback φ).obj M) :
    pullbackEquiv φ M (h • x) = φ h • pullbackEquiv φ M x := (rfl)

/-- The pullback does not change the underlying map of a morphism. -/
@[simp]
theorem pullbackEquiv_map_hom {M N : HopfModuleCat k H'} (f : M ⟶ N) (x : (pullback φ).obj M) :
    pullbackEquiv φ N (((pullback φ).map f).hom x) = f.hom (pullbackEquiv φ M x) := (rfl)

instance : (pullback φ).Linear k where
  map_smul {_ N} f r := hom_ext <| LinearMap.ext fun x => (pullbackEquiv φ N).injective <| by
    rw [pullbackEquiv_map_hom, hom_smul, hom_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, pullbackEquiv_map_hom]

/-- If `φ` is surjective, every `H`-linear map between pullbacks is `H'`-linear. -/
theorem full_pullback (hφ : Function.Surjective φ) : (pullback φ).Full where
  map_surjective {M N} g :=
    ⟨ofHom { toFun x := pullbackEquiv φ N (g.hom ((pullbackEquiv φ M).symm x))
             map_add' x y := by rw [map_add, map_add, map_add]
             map_smul' h x := by
              obtain ⟨h, rfl⟩ := hφ h
              have : (pullbackEquiv φ M).symm (φ h • x) = h • (pullbackEquiv φ M).symm x :=
                (pullbackEquiv φ M).injective (by simp)
              rw [this, map_smul, pullbackEquiv_smul, RingHom.id_apply] }, rfl⟩

/-- The comparison of tensor products for the pullback, the identity on pure tensors. -/
def pullbackTensorIso (M N : HopfModuleCat k H') :
    (pullback φ).obj M ⊗ (pullback φ).obj N ≅ (pullback φ).obj (M ⊗ N) :=
  let e : ((pullback φ).obj M ⊗ (pullback φ).obj N : HopfModuleCat k H) ≃ₗ[H]
      (pullback φ).obj (M ⊗ N) :=
    { __ := ((tensorPullbackEquiv H H' (pullbackEquiv φ M) (pullbackEquiv φ N)).trans
        (pullbackEquiv φ (M ⊗ N)).symm).toAddEquiv
      map_smul' h x := (pullbackEquiv φ (M ⊗ N)).injective
        (tensorPullbackEquiv_smul φ (pullbackEquiv_smul φ M) (pullbackEquiv_smul φ N) h x) }
  e.toModuleIso

/-- The comparison of the unit objects for the pullback. -/
def pullbackUnitIso : 𝟙_ (HopfModuleCat k H) ≅ (pullback φ).obj (𝟙_ (HopfModuleCat k H')) :=
  let e : (𝟙_ (HopfModuleCat k H) : HopfModuleCat k H) ≃ₗ[H]
      (pullback φ).obj (𝟙_ (HopfModuleCat k H')) :=
    { __ := ((trivialPullbackEquiv k H H').trans
        (pullbackEquiv φ (𝟙_ (HopfModuleCat k H'))).symm).toAddEquiv
      map_smul' h x := (pullbackEquiv φ (𝟙_ (HopfModuleCat k H'))).injective
        (trivialPullbackEquiv_smul φ h x) }
  e.toModuleIso

@[simp]
theorem pullbackTensorIso_hom_tmul (M N : HopfModuleCat k H') (m : (pullback φ).obj M)
    (n : (pullback φ).obj N) :
    pullbackEquiv φ (M ⊗ N) ((pullbackTensorIso φ M N).hom.hom (tmul k H m n)) =
      tmul k H' (pullbackEquiv φ M m) (pullbackEquiv φ N n) :=
  tensorPullbackEquiv_tmul (pullbackEquiv φ M) (pullbackEquiv φ N) m n

@[simp]
theorem trivialEquiv_pullbackUnitIso_hom (x : (𝟙_ (HopfModuleCat k H) : HopfModuleCat k H)) :
    trivialEquiv k H' (pullbackEquiv φ (𝟙_ (HopfModuleCat k H')) ((pullbackUnitIso φ).hom.hom x)) =
      trivialEquiv k H x :=
  trivialEquiv_trivialPullbackEquiv k H H' x

/-- **The pullback along a homomorphism of bialgebras is monoidal**: the data. -/
def pullbackCoreMonoidal : (pullback φ).CoreMonoidal where
  εIso := pullbackUnitIso φ
  μIso := pullbackTensorIso φ
  μIso_hom_natural_left f N := tensor_ext fun m n =>
    (pullbackEquiv φ _).injective (by simp)
  μIso_hom_natural_right M f := tensor_ext fun m n =>
    (pullbackEquiv φ _).injective (by simp)
  associativity M N P := tensor_ext fun x p => by
    induction x using Tensor.inductionOn with
    | htmul m n =>
      refine (pullbackEquiv φ _).injective (Eq.trans (b := tmul k H' (pullbackEquiv φ M m)
        (tmul k H' (pullbackEquiv φ N n) (pullbackEquiv φ P p))) (by simp) ?_)
      rw [← pullbackTensorIso_hom_tmul φ N P]
      exact (pullbackTensorIso_hom_tmul φ M (N ⊗ P) m _).symm.trans
        (congrArg (fun z => pullbackEquiv φ (M ⊗ N ⊗ P) ((pullbackTensorIso φ M (N ⊗ P)).hom.hom z))
          ((whiskerLeft_tmul (pullbackTensorIso φ N P).hom m (tmul k H n p)).symm.trans
            (congrArg ((pullback φ).obj M ◁ (pullbackTensorIso φ N P).hom).hom
              (associator_hom_tmul m n p).symm)))
    | hadd x y hx hy => simp only [add_tmul, map_add, hx, hy]
  left_unitality M := tensor_ext fun r m => (pullbackEquiv φ _).injective (by simp)
  right_unitality M := tensor_ext fun m r => (pullbackEquiv φ _).injective (by simp)

/-- **The pullback along a homomorphism of bialgebras is a monoidal functor.** -/
instance : (pullback φ).Monoidal := (pullbackCoreMonoidal φ).toMonoidal

end HopfModuleCat

end TauCeti
