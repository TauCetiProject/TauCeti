/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarExtension.EndOfPoint
public import TauCeti.CategoryTheory.Monoidal.TensorSubquotientClosure
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts
import TauCeti.LinearAlgebra.PerfectPairing.BaseChange
import TauCeti.LinearAlgebra.PerfectPairing.Invariant
import TauCeti.RingTheory.OrzechProperty

/-!
# Finite comodules on which a point acts bijectively

Let `g` be a point, with values in a commutative algebra `A`, of a bialgebra `H` over a field `K`.
Without an antipode, `g` need not act bijectively on the scalar extension `A ⊗ M` of a finite
comodule `M`. This file studies the class `TauCeti.FGComoduleCat.bijectiveEndOfPoint g` of finite
comodules on which it does.

The class contains the unit and is closed under tensor products, finite sums, quotients and
subobjects. It contains every comodule `M` with an invariant pairing `M ⊗ N → K` or an invariant
copairing `K → M ⊗ N` that is perfect on underlying vector spaces. Hence if comodules of the last
two kinds generate all finite comodules, every point of `H` acts bijectively on every finite
comodule, which is what produces an antipode of `H`.

## Main declarations

* `TauCeti.FGComoduleCat.bijectiveEndOfPoint`: the class of finite comodules.
* `TauCeti.FGComoduleCat.bijectiveEndOfPoint_of_pairing` and
  `TauCeti.FGComoduleCat.bijectiveEndOfPoint_of_copairing`: membership from a perfect invariant
  pairing or copairing.

## References

* A. Huber, S. Müller-Stach, *On the relation between Nori motives and Kontsevich periods*,
  arXiv:1105.0865v5 (2014), Proposition C.4 and Remark C.5.
-/

public section

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

attribute [local instance] Comodule.tensor

universe u v w

variable {K : Type u} [Field K] {H : Type v} [Ring H] [Bialgebra K H]
  {A : Type w} [CommRing A] [Algebra K A]

/-- The finite comodules on whose scalar extension the point `g` acts bijectively. -/
def bijectiveEndOfPoint (g : H →ₐ[K] A) : ObjectProperty (FGComoduleCat.{u, v, u} K H) :=
  fun M ↦ Function.Bijective (Comodule.endOfPoint M g)

variable (g : H →ₐ[K] A) {M N : FGComoduleCat.{u, v, u} K H}

/-- Membership in `bijectiveEndOfPoint g` is bijectivity of the action of `g`. -/
theorem bijectiveEndOfPoint_iff :
    bijectiveEndOfPoint g M ↔ Function.Bijective (Comodule.endOfPoint M g) :=
  Iff.rfl

/-- On a finite comodule, a point acts bijectively as soon as it acts surjectively. -/
theorem bijectiveEndOfPoint_iff_surjective :
    bijectiveEndOfPoint g M ↔ Function.Surjective (Comodule.endOfPoint M g) :=
  ⟨And.right, OrzechProperty.bijective_of_surjective_endomorphism _⟩

/-- The scalar extension of a morphism of finite comodules intertwines the actions of `g`. -/
private theorem baseChange_endOfPoint (f : M ⟶ N) (z : A ⊗[K] M) :
    f.hom.toLinearMap.baseChange A (Comodule.endOfPoint M g z) =
      Comodule.endOfPoint N g (f.hom.toLinearMap.baseChange A z) :=
  LinearMap.congr_fun (Comodule.baseChange_comp_endOfPoint f.hom g) z

instance : (bijectiveEndOfPoint (H := H) g).IsClosedUnderQuotients where
  prop_of_epi {M N} f _ hM := by
    rw [bijectiveEndOfPoint_iff_surjective] at hM ⊢
    have hf : Function.Surjective (f.hom.toLinearMap.baseChange A) :=
      LinearMap.lTensor_surjective A (surjective_of_epi f)
    refine .of_comp (g := f.hom.toLinearMap.baseChange A) fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hf y
    obtain ⟨z, rfl⟩ := hM x
    exact ⟨z, (baseChange_endOfPoint g f z).symm⟩

instance : (bijectiveEndOfPoint (H := H) g).IsClosedUnderSubobjects where
  prop_of_mono {M N} f _ hN := by
    rw [bijectiveEndOfPoint_iff_surjective] at hN ⊢
    let := Module.addCommMonoidToAddCommGroup K (M := N)
    let := Module.addCommMonoidToAddCommGroup K (M := M)
    set i := f.hom.toLinearMap.baseChange A
    have hi : Function.Injective i :=
      Module.Flat.lTensor_preserves_injective_linearMap _ (injective_of_mono f)
    -- The image of `A ⊗ M` is a stable submodule of the finite module `A ⊗ N`, so the surjective
    -- action on `A ⊗ N` maps it onto itself.
    have hmap := (Submodule.map_eq_iff_mapsTo_of_surjective (N := LinearMap.range i) hN).2 <| by
      rintro _ ⟨z, rfl⟩
      exact ⟨_, baseChange_endOfPoint g f z⟩
    intro y
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hmap.ge (LinearMap.mem_range_self i y)
    exact ⟨z, hi ((baseChange_endOfPoint g f z).trans hz)⟩

instance : (bijectiveEndOfPoint (H := H) g).IsMonoidal where
  prop_unit := by
    have h : Comodule.endOfPoint (𝟙_ (FGComoduleCat.{u, v, u} K H)) g = LinearMap.id :=
      Comodule.endOfPoint_trivial (V := K) g
    rw [bijectiveEndOfPoint_iff, h]
    exact Function.bijective_id
  prop_tensor M N hM hN := by
    rw [bijectiveEndOfPoint_iff_surjective] at hM hN ⊢
    have h := Comodule.endOfPoint_tensor (V := M) (W := N) g
    refine .of_comp (g := (TensorProduct.AlgebraTensorModule.distribBaseChange K A M N).symm) ?_
    have h' := (TensorProduct.AlgebraTensorModule.distribBaseChange K A M N).symm.surjective.comp
      (TensorProduct.map_surjective hM hN)
    exact (congrArg (fun f : _ →ₗ[A] _ ↦ Function.Surjective f) h).mp h'

instance : (bijectiveEndOfPoint (H := H) g).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun M N hM hN ↦ by
    rw [bijectiveEndOfPoint_iff_surjective] at hM hN ⊢
    intro z
    -- `z` is the sum of its components in `A ⊗ M` and `A ⊗ N`, and `g` acts on each of them.
    have hz : (biprod.inl : M ⟶ M ⊞ N).hom.toLinearMap.baseChange A
          ((biprod.fst : M ⊞ N ⟶ M).hom.toLinearMap.baseChange A z) +
        (biprod.inr : N ⟶ M ⊞ N).hom.toLinearMap.baseChange A
          ((biprod.snd : M ⊞ N ⟶ N).hom.toLinearMap.baseChange A z) = z := by
      have h : (biprod.inl : M ⟶ M ⊞ N).hom.toLinearMap ∘ₗ
            (biprod.fst : M ⊞ N ⟶ M).hom.toLinearMap +
          (biprod.inr : N ⟶ M ⊞ N).hom.toLinearMap ∘ₗ
            (biprod.snd : M ⊞ N ⟶ N).hom.toLinearMap = LinearMap.id :=
        congrArg (fun f : M ⊞ N ⟶ M ⊞ N ↦ f.hom.toLinearMap) (biprod.total (X := M) (Y := N))
      simpa only [LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.baseChange_id,
        LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] using
          LinearMap.congr_fun (congrArg (LinearMap.baseChange A) h) z
    obtain ⟨x, hx⟩ := hM ((biprod.fst : M ⊞ N ⟶ M).hom.toLinearMap.baseChange A z)
    obtain ⟨y, hy⟩ := hN ((biprod.snd : M ⊞ N ⟶ N).hom.toLinearMap.baseChange A z)
    refine ⟨(biprod.inl : M ⟶ M ⊞ N).hom.toLinearMap.baseChange A x +
      (biprod.inr : N ⟶ M ⊞ N).hom.toLinearMap.baseChange A y, ?_⟩
    rw [map_add, ← baseChange_endOfPoint, ← baseChange_endOfPoint, hx, hy, hz]

/-- If a finite comodule `M` has an invariant pairing with a finite comodule `N` that identifies `M`
with the dual space of `N`, then every point acts bijectively on `M`. -/
theorem bijectiveEndOfPoint_of_pairing (e : M ⊗ N ⟶ 𝟙_ (FGComoduleCat.{u, v, u} K H))
    (he : Function.Bijective
      (TensorProduct.curry (e.hom.toLinearMap : M ⊗[K] N →ₗ[K] K))) :
    bijectiveEndOfPoint g M := by
  let := Module.addCommMonoidToAddCommGroup K (M := M)
  let := Module.addCommMonoidToAddCommGroup K (M := N)
  let e' : M ⊗[K] N →ₗ[K] K := e.hom.toLinearMap
  let D := TensorProduct.AlgebraTensorModule.distribBaseChange K A M N
  -- The extended pairing is the scalar extension of `e`, which `g` preserves because it acts
  -- trivially on the scalar extension of the unit.
  have hp (x : A ⊗[K] M) (y : A ⊗[K] N) : (TensorProduct.curry e').baseChangePairing A x y =
      TensorProduct.AlgebraTensorModule.rid K A A (e'.baseChange A (D.symm (x ⊗ₜ[A] y))) := by
    induction x with
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, hx, hx']
    | tmul a m =>
      induction y with
      | add y y' hy hy' => simp only [map_add, TensorProduct.tmul_add, hy, hy']
      | tmul b n => simp [D, Algebra.smul_def, mul_comm]
  have hunit : Comodule.endOfPoint (𝟙_ (FGComoduleCat.{u, v, u} K H)) g = LinearMap.id :=
    Comodule.endOfPoint_trivial (V := K) g
  have hg (z : A ⊗[K] (M ⊗[K] N)) :
      e'.baseChange A (Comodule.endOfPoint (M ⊗[K] N) g z) = e'.baseChange A z :=
    (baseChange_endOfPoint g e z).trans (by rw [hunit]; rfl)
  refine LinearMap.bijective_of_compl₁₂_eq_self (g := Comodule.endOfPoint N g)
    ((TensorProduct.curry e').bijective_baseChangePairing A he) (LinearMap.ext₂ fun x y ↦ ?_)
  rw [LinearMap.compl₁₂_apply, hp, hp, ← TensorProduct.map_tmul,
    ← hg (D.symm (x ⊗ₜ[A] y))]
  exact congrArg (fun z ↦ TensorProduct.AlgebraTensorModule.rid K A A (e'.baseChange A z))
    (LinearMap.congr_fun (Comodule.endOfPoint_tensor (V := M) (W := N) g) (x ⊗ₜ[A] y))

/-- If a finite comodule `M` has an invariant copairing `c` with a finite comodule `N`, and the
contractions of the tensor `c 1` with the functionals on `N` are all of `M`, then every point acts
bijectively on `M`. -/
theorem bijectiveEndOfPoint_of_copairing (c : 𝟙_ (FGComoduleCat.{u, v, u} K H) ⟶ M ⊗ N)
    (hc : Function.Surjective fun φ : Module.Dual K N ↦
      LinearMap.tensorComponent φ (c.hom.toLinearMap (1 : K) : M ⊗[K] N)) :
    bijectiveEndOfPoint g M := by
  let := Module.addCommMonoidToAddCommGroup K (M := M)
  let := Module.addCommMonoidToAddCommGroup K (M := N)
  let θ : M ⊗[K] N := c.hom.toLinearMap (1 : K)
  let D := TensorProduct.AlgebraTensorModule.distribBaseChange K A M N
  have hunit : Comodule.endOfPoint (𝟙_ (FGComoduleCat.{u, v, u} K H)) g = LinearMap.id :=
    Comodule.endOfPoint_trivial (V := K) g
  have hg : Comodule.endOfPoint (M ⊗[K] N) g (1 ⊗ₜ[K] θ) = 1 ⊗ₜ[K] θ := by
    have h := baseChange_endOfPoint g c ((1 : A) ⊗ₜ[K] (1 : K))
    rw [hunit] at h
    exact h.symm
  have hcomp (φ : Module.Dual K N) (t : M ⊗[K] N) :
      LinearMap.tensorComponent (Module.Dual.baseChange A φ) (D (1 ⊗ₜ[K] t)) =
        1 ⊗ₜ[K] LinearMap.tensorComponent φ t := by
    induction t with
    | add t t' ht ht' => simp only [map_add, TensorProduct.tmul_add, ht, ht']
    | tmul m n => simp [D]
  refine LinearMap.bijective_of_map_eq_self (θ := D (1 ⊗ₜ[K] θ)) (g := Comodule.endOfPoint N g)
    (fun x ↦ ?_) (D.symm.injective ?_)
  · -- The contractions form a submodule containing the vectors `1 ⊗ m`.
    induction x with
    | add x x' hx hx' =>
      obtain ⟨φ, rfl⟩ := hx
      obtain ⟨φ', rfl⟩ := hx'
      exact ⟨φ + φ', by simp⟩
    | tmul a m =>
      obtain ⟨φ, rfl⟩ := hc m
      exact ⟨a • Module.Dual.baseChange A φ, by simp [θ, hcomp, TensorProduct.smul_tmul']⟩
  · refine (LinearMap.congr_fun (Comodule.endOfPoint_tensor (V := M) (W := N) g) _).trans ?_
    exact (congrArg _ (D.symm_apply_apply _)).trans (hg.trans (D.symm_apply_apply _).symm)

end TauCeti.FGComoduleCat
