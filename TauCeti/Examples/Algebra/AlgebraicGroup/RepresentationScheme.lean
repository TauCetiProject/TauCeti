/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.DualNumber
public import Mathlib.GroupTheory.NoncommCoprod
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.RepresentationScheme.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Examples of representation schemes

We compute the representation scheme `Hom(Γ, G)` of an affine group scheme `G` in small cases.

* For the trivial group it is `Spec k`: `trivialEquiv`.
* For the infinite cyclic group it is `G`: `intEquiv`.
* For `ℤ × ℤ` its points are the pairs of commuting points of `G`: `intProdPointsEquiv`.
* For the group of order two and the multiplicative group over a field of characteristic two it is
  not reduced: `not_isReduced_two`. The value `t` of a homomorphism on the nontrivial element
  satisfies `(t - 1) ^ 2 = 0`, and `t = 1` at every point with values in a field, but `t ≠ 1` at a
  point with values in the dual numbers.
-/

public section

open Multiplicative PiTensorProduct WithConv
open scoped DualNumber TensorProduct

namespace TauCeti

namespace RepresentationScheme

section Trivial

variable (k A : Type*) [CommRing k] [CommRing A] [_root_.HopfAlgebra k A]
  {Γ S : Type*} [Group Γ] [Subsingleton Γ] [Fintype S] [DecidableEq S] (s : S → Γ)

/-- The representation scheme of the trivial group is `Spec k`. -/
noncomputable def trivialEquiv : RepresentationAlgebra k A s ≃ₐ[k] k :=
  AlgEquiv.ofAlgHom (ofHom s 1) (Algebra.ofId k _) (Subsingleton.elim _ _) <|
    (homEquiv (k := k) (A := A) (s := s) (Subsingleton.elim _ _)).injective <|
      MonoidHom.ext fun γ ↦ by rw [Subsingleton.elim γ 1, map_one, map_one]

/-- The isomorphism with `k` is evaluation at the trivial homomorphism. -/
@[simp]
theorem trivialEquiv_apply (x : RepresentationAlgebra k A s) :
    trivialEquiv k A s x = ofHom s (1 : Γ →* WithConv (A →ₐ[k] k)) x := (rfl)

end Trivial

section Int

variable (k A : Type*) [CommRing k] [CommRing A] [_root_.HopfAlgebra k A]

/-- The element `1` generates the infinite cyclic group. -/
theorem closure_range_ofAdd_one :
    Subgroup.closure (Set.range fun _ : Unit ↦ ofAdd (1 : ℤ)) = ⊤ := by
  rw [Set.range_const, ← Subgroup.zpowers_eq_closure, eq_top_iff]
  exact fun x _ ↦ ⟨x.toAdd, by simp [← ofAdd_zsmul]⟩

/-- The representation scheme of the infinite cyclic group is `G`, by evaluation at the
generator. -/
noncomputable def intEquiv :
    A ≃ₐ[k] RepresentationAlgebra k A fun _ : Unit ↦ ofAdd (1 : ℤ) :=
  AlgEquiv.ofAlgHom (universalHom k A closure_range_ofAdd_one (ofAdd 1)).ofConv
    (ofHom _ (zpowersHom _ (toConv (AlgHom.id k A))))
    (algHom_ext <| PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun a ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [← universalHom_apply_generator closure_range_ofAdd_one, ofHom_universalHom]
      simp)
    (AlgHom.ext fun a ↦ by
      rw [AlgHom.comp_apply, ofHom_universalHom]
      simp)

/-- The identification of `G` with the representation scheme of the infinite cyclic group is
evaluation at the generator. -/
@[simp]
theorem intEquiv_apply (a : A) :
    intEquiv k A a = (universalHom k A closure_range_ofAdd_one (ofAdd 1)).ofConv a := (rfl)

variable {k A} {S : Type*} [Fintype S] [DecidableEq S]
  {s : S → Multiplicative ℤ × Multiplicative ℤ} (hs : Subgroup.closure (Set.range s) = ⊤)
  {R : Type*} [CommSemiring R] [Algebra k R]

/-- The points of the representation scheme of `ℤ × ℤ` are the pairs of commuting points of
`G`. -/
noncomputable def intProdPointsEquiv :
    (RepresentationAlgebra k A s →ₐ[k] R) ≃
      {p : WithConv (A →ₐ[k] R) × WithConv (A →ₐ[k] R) // Commute p.1 p.2} :=
  (homEquiv hs).trans
    { toFun ρ := ⟨(ρ (ofAdd 1, 1), ρ (1, ofAdd 1)), by
        simp [Commute, SemiconjBy, ← map_mul]⟩
      invFun p := (zpowersHom _ p.val.1).noncommCoprod (zpowersHom _ p.val.2) fun m n ↦ by
        simpa using p.property.zpow_zpow _ _
      left_inv ρ := MonoidHom.ext fun x ↦ by
        have hx : x = (ofAdd 1, 1) ^ x.1.toAdd * (1, ofAdd 1) ^ x.2.toAdd := by
          ext <;> simp [← ofAdd_zsmul]
        conv_rhs => rw [hx, map_mul, map_zpow, map_zpow]
        simp
      right_inv p := by ext <;> simp }

/-- The commuting pair of a point consists of the values of the homomorphism at the two standard
generators. -/
@[simp]
theorem coe_intProdPointsEquiv_apply (f : RepresentationAlgebra k A s →ₐ[k] R) :
    (intProdPointsEquiv hs f).val =
      (homEquiv hs f (ofAdd 1, 1), homEquiv hs f (1, ofAdd 1)) := (rfl)

end Int

section Two

variable {k : Type*} [CommRing k]

/-- A unit `v` with `v * v = 1` gives a homomorphism from the group of order two to the points of
the multiplicative group, whose value at the nontrivial element is `v`. -/
private theorem exists_hom_two {R : Type*} [CommRing R] [Algebra k R] {v : Rˣ} (hv : v * v = 1) :
    ∃ ρ : Multiplicative (ZMod 2) →* WithConv (MonoidAlgebra k (Multiplicative ℤ) →ₐ[k] R),
      (ρ (ofAdd 1)).ofConv (.single (ofAdd 1) 1) = v := by
  let p := (DiagonalizableGroup.pointsMulEquiv (R := k)).symm (zpowersHom _ v)
  have hp : p * p = 1 := by
    have hχ : zpowersHom Rˣ v * zpowersHom Rˣ v = 1 := MonoidHom.ext_mint (by simpa using hv)
    rw [← map_mul, hχ, map_one]
  have h : ∀ c : Multiplicative (ZMod 2), c = 1 ∨ c = ofAdd 1 := by
    exact Multiplicative.forall.mpr (by decide)
  have h1 : (ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  have h2 : (ofAdd (1 : ZMod 2)) * ofAdd 1 = 1 := by decide
  refine ⟨{ toFun γ := if γ = 1 then 1 else p
            map_one' := ite_eq_left rfl
            map_mul' a b := by
              rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> simp [h1, h2, hp] }, ?_⟩
  simp [h1, p]

variable {S : Type*} [Finite S] [DecidableEq S] {s : S → Multiplicative (ZMod 2)}

/-- **The representation scheme of the group of order two in the multiplicative group is not
reduced in characteristic two.** -/
theorem not_isReduced_two [CharP k 2] (hs : Subgroup.closure (Set.range s) = ⊤) :
    ¬ IsReduced (RepresentationAlgebra k (MonoidAlgebra k (Multiplicative ℤ)) s) := by
  have := Fintype.ofFinite S
  let u := universalHom k (MonoidAlgebra k (Multiplicative ℤ)) hs (ofAdd 1)
  let t : RepresentationAlgebra k (MonoidAlgebra k (Multiplicative ℤ)) s :=
    u.ofConv (.single (ofAdd 1) 1)
  have hu : u * u = 1 := by
    rw [← map_mul, show (ofAdd (1 : ZMod 2)) * ofAdd 1 = 1 by decide, map_one]
  have ht : t * t = 1 := by
    have h := congrArg (fun v ↦ ((DiagonalizableGroup.pointsMulEquiv v (ofAdd 1) : _ˣ) :
      RepresentationAlgebra k (MonoidAlgebra k (Multiplicative ℤ)) s)) hu
    simpa only [map_mul, map_one, mul_apply, one_apply, Units.val_mul,
      Units.val_one, DiagonalizableGroup.pointsMulEquiv_apply,
      DiagonalizableGroup.charOfPoint_apply_coe] using h
  have h2 : (2 : RepresentationAlgebra k (MonoidAlgebra k (Multiplicative ℤ)) s) = 0 := by
    exact (map_ofNat (algebraMap k _) 2).symm.trans <|
      (congrArg _ CharTwo.two_eq_zero).trans (map_zero _)
  have hnil : IsNilpotent (t - 1) := ⟨2, by linear_combination ht + (1 - t) * h2⟩
  intro _
  have : Nontrivial k := CharP.nontrivial_of_char_ne_one (v := 2) (by decide)
  have ht1 : t = 1 := sub_eq_zero.mp hnil.eq_zero
  have hε : (1 + ε : k[ε]) * (1 + ε) = 1 := by
    ext <;> simp [CharTwo.add_self_eq_zero]
  obtain ⟨ρ, hρ⟩ := exists_hom_two (k := k) (v := ⟨1 + ε, 1 + ε, hε, hε⟩) (Units.ext hε)
  have h := congrArg (ofHom s ρ) ht1
  rw [ofHom_universalHom, hρ, map_one] at h
  simpa using congrArg TrivSqZeroExt.snd h

end Two

end RepresentationScheme

end TauCeti
