/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.DualNumber
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.RepresentationScheme.Points
public import TauCeti.Algebra.AlgebraicGroup.RepresentationScheme.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Examples of representation schemes

We compute the representation scheme `Hom(Γ, G)` of an affine group scheme `G` in small cases.

* For the trivial group it is `Spec k`: `trivialEquiv`.
* For the infinite cyclic group it is `G`: `intEquiv`.
* For `ℤ × ℤ` its points are the pairs of commuting points of `G`: `intProdPointsEquiv`.
* For the group of order two and the multiplicative group it is `Spec k[T] / (T ^ 2 - 1)`:
  `twoEquiv`.
* For the group of order two and the multiplicative group over a commutative ring of characteristic
  two it is not reduced: `not_isReduced_two`. The value `t` of a homomorphism on the nontrivial
  element satisfies `(t - 1) ^ 2 = 0`, and `t = 1` at every point with values in a field, but
  `t ≠ 1` at a point with values in the dual numbers.
* The conjugation action of the diagonal matrix `diag(u, 1)` on representations in `GL₂` multiplies
  the upper right entries by `u⁻¹` and the lower left entries by `u`:
  `representationEquiv_pointAct_diag`. The left action by conjugation would multiply the upper right
  entries by `u`.
-/

public section

open Multiplicative PiTensorProduct Polynomial WithConv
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

/-- The representation scheme of the infinite cyclic group is `G`, by evaluation at the
generator. -/
noncomputable def intEquiv :
    A ≃ₐ[k] RepresentationAlgebra k A fun _ : Unit ↦ ofAdd (1 : ℤ) :=
  have hs : Subgroup.closure (Set.range fun _ : Unit ↦ ofAdd (1 : ℤ)) = ⊤ := by
    rw [Set.range_const, Int.closure_ofAdd_one]
  AlgEquiv.ofAlgHom (universalHom k A hs (ofAdd 1)).ofConv
    (ofHom _ (zpowersHom _ (toConv (AlgHom.id k A))))
    (algHom_ext <| PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun a ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [← universalHom_apply_generator hs, ofHom_universalHom]
      simp)
    (AlgHom.ext fun a ↦ by
      rw [AlgHom.comp_apply, ofHom_universalHom]
      simp)

/-- The identification of `G` with the representation scheme of the infinite cyclic group is
evaluation at the generator. -/
@[simp]
theorem intEquiv_apply (a : A) :
    intEquiv k A a = (universalHom k A (s := fun _ : Unit ↦ ofAdd (1 : ℤ))
      (by rw [Set.range_const, Int.closure_ofAdd_one]) (ofAdd 1)).ofConv a := (rfl)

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
      left_inv ρ := by
        have h₁ : zpowersHom _ (ρ (ofAdd 1, 1)) = ρ.comp (.inl _ _) := MonoidHom.ext_mint (by simp)
        have h₂ : zpowersHom _ (ρ (1, ofAdd 1)) = ρ.comp (.inr _ _) := MonoidHom.ext_mint (by simp)
        simp only [h₁, h₂, ρ.noncommCoprod_unique]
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

/-- A unit `v` with `v ^ 2 = 1` gives a homomorphism from the group of order two to the points of
the multiplicative group, whose value at the nontrivial element is `v`. -/
private theorem exists_hom_two {R : Type*} [CommRing R] [Algebra k R] {v : R} (hv : v ^ 2 = 1) :
    ∃ ρ : Multiplicative (ZMod 2) →* WithConv (MonoidAlgebra k (Multiplicative ℤ) →ₐ[k] R),
      (ρ (ofAdd 1)).ofConv (.single (ofAdd 1) 1) = v := by
  let u : Rˣ := Units.ofPowEqOne v 2 hv two_ne_zero
  have hu : u ^ 2 = 1 := Units.pow_ofPowEqOne hv two_ne_zero
  let p := (DiagonalizableGroup.pointsMulEquiv (R := k)).symm (zpowersHom _ u)
  have hp : p ^ 2 = 1 := by
    have hχ : zpowersHom Rˣ u ^ 2 = 1 := MonoidHom.ext_mint (by simpa using hu)
    rw [← map_pow, hχ, map_one]
  refine ⟨(zmodMonoidHomEquiv 2 _).symm ⟨p, hp⟩, ?_⟩
  rw [zmodMonoidHomEquiv_symm_apply_ofAdd_one]
  simp [p, u]

variable {S : Type*} [Finite S] [DecidableEq S] {s : S → Multiplicative (ZMod 2)}

omit [Finite S] in
/-- The value of the universal homomorphism at the nontrivial element has square one. -/
private theorem universalHom_two_sq (hs : Subgroup.closure (Set.range s) = ⊤) :
    (universalHom k (MonoidAlgebra k (Multiplicative ℤ)) hs (ofAdd 1)).ofConv
      (.single (ofAdd 1) 1) ^ 2 = 1 := by
  let u := universalHom k (MonoidAlgebra k (Multiplicative ℤ)) hs (ofAdd 1)
  have hu : u * u = 1 := by
    rw [← map_mul, ofAdd_one_mul_ofAdd_one, map_one]
  have h := congrArg (fun v ↦ ((DiagonalizableGroup.pointsMulEquiv v (ofAdd 1) : _ˣ) :
    RepresentationAlgebra k (MonoidAlgebra k (Multiplicative ℤ)) s)) hu
  rw [sq]
  simpa only [map_mul, map_one, mul_apply, one_apply, Units.val_mul,
    Units.val_one, DiagonalizableGroup.pointsMulEquiv_apply,
    DiagonalizableGroup.charOfPoint_apply_coe] using h

/-- Two algebra homomorphisms from the representing algebra agree when they agree on the value `t`
of the universal homomorphism at the nontrivial element. -/
private theorem algHom_ext_two (hs : Subgroup.closure (Set.range s) = ⊤) {B : Type*}
    [CommSemiring B] [Algebra k B]
    {f g : RepresentationAlgebra k (MonoidAlgebra k (Multiplicative ℤ)) s →ₐ[k] B}
    (h : f ((universalHom k _ hs (ofAdd 1)).ofConv (.single (ofAdd 1) 1)) =
      g ((universalHom k _ hs (ofAdd 1)).ofConv (.single (ofAdd 1) 1))) : f = g := by
  have := Fintype.ofFinite S
  refine (homEquiv hs).injective <| (zmodMonoidHomEquiv 2 _).injective <| Subtype.ext ?_
  refine DiagonalizableGroup.pointsMulEquiv.injective <| MonoidHom.ext_mint <| Units.ext ?_
  simpa using h

/-- **The representation scheme of the group of order two in the multiplicative group** is
`Spec k[T] / (T ^ 2 - 1)`, the scheme of square roots of one. The class of `T` is the value of the
universal homomorphism at the nontrivial element. -/
noncomputable def twoEquiv (hs : Subgroup.closure (Set.range s) = ⊤) :
    AdjoinRoot (X ^ 2 - 1 : k[X]) ≃ₐ[k]
      RepresentationAlgebra k (MonoidAlgebra k (Multiplicative ℤ)) s :=
  have := Fintype.ofFinite S
  have hroot : AdjoinRoot.root (X ^ 2 - 1 : k[X]) ^ 2 = 1 := by
    have h := AdjoinRoot.aeval_eq (f := X ^ 2 - 1) (X ^ 2 - 1 : k[X])
    rwa [AdjoinRoot.mk_self, map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at h
  let ρ := (exists_hom_two (k := k) hroot).choose
  have hρ : (ρ (ofAdd 1)).ofConv (.single (ofAdd 1) 1) = AdjoinRoot.root _ :=
    (exists_hom_two (k := k) hroot).choose_spec
  let f := AdjoinRoot.liftAlgHom (X ^ 2 - 1 : k[X]) (Algebra.ofId k _)
    ((universalHom k (MonoidAlgebra k (Multiplicative ℤ)) hs (ofAdd 1)).ofConv
      (.single (ofAdd 1) 1)) (by simp [universalHom_two_sq hs])
  AlgEquiv.ofAlgHom f (ofHom s ρ)
    (algHom_ext_two hs (by rw [AlgHom.comp_apply, ofHom_universalHom, hρ]; simp [f]))
    (AdjoinRoot.algHom_ext (by
      rw [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, ofHom_universalHom, hρ, AlgHom.id_apply]))

/-- The isomorphism `twoEquiv` sends the class of `T` to the value of the universal homomorphism at
the nontrivial element. -/
@[simp]
theorem twoEquiv_root (hs : Subgroup.closure (Set.range s) = ⊤) :
    twoEquiv (k := k) hs (AdjoinRoot.root _) =
      (universalHom k (MonoidAlgebra k (Multiplicative ℤ)) hs (ofAdd 1)).ofConv
        (.single (ofAdd 1) 1) := by
  simp [twoEquiv]

/-- **The representation scheme of the group of order two in the multiplicative group is not
reduced in characteristic two.** -/
theorem not_isReduced_two [CharP k 2] (hs : Subgroup.closure (Set.range s) = ⊤) :
    ¬ IsReduced (RepresentationAlgebra k (MonoidAlgebra k (Multiplicative ℤ)) s) := by
  have := Fintype.ofFinite S
  let t : RepresentationAlgebra k (MonoidAlgebra k (Multiplicative ℤ)) s :=
    (universalHom k (MonoidAlgebra k (Multiplicative ℤ)) hs (ofAdd 1)).ofConv (.single (ofAdd 1) 1)
  have ht : t ^ 2 = 1 := universalHom_two_sq hs
  have h2 : (2 : RepresentationAlgebra k (MonoidAlgebra k (Multiplicative ℤ)) s) = 0 := by
    exact (map_ofNat (algebraMap k _) 2).symm.trans <|
      (congrArg _ CharTwo.two_eq_zero).trans (map_zero _)
  have hnil : IsNilpotent (t - 1) := ⟨2, by linear_combination ht + (1 - t) * h2⟩
  intro _
  have : Nontrivial k := CharP.nontrivial_of_char_ne_one (v := 2) (by decide)
  have ht1 : t = 1 := sub_eq_zero.mp hnil.eq_zero
  have hε : (1 + ε : k[ε]) ^ 2 = 1 := by
    rw [sq]
    ext <;> simp [CharTwo.add_self_eq_zero]
  obtain ⟨ρ, hρ⟩ := exists_hom_two (k := k) hε
  have h := congrArg (ofHom s ρ) ht1
  rw [ofHom_universalHom, hρ, map_one] at h
  simpa using congrArg TrivSqZeroExt.snd h

end Two

section GeneralLinear

open GeneralLinear Matrix

variable {k : Type*} [CommRing k] {Γ S : Type*} [Group Γ] [Fintype S] [DecidableEq S] {s : S → Γ}
  (hs : Subgroup.closure (Set.range s) = ⊤) {R : Type*} [CommRing R] [Algebra k R]

/-- **The direction of the conjugation action.** Conjugation by the point `diag(u, 1)` of `GL₂`
multiplies the upper right entries of the matrices of a representation by `u⁻¹` and the lower left
entries by `u`, and it does not change the diagonal entries. -/
theorem representationEquiv_pointAct_diag
    (f : RepresentationAlgebra k (coordinateHopfAlgebra k 2) s →ₐ[k] R) (u : Rˣ)
    {g : GL (Fin 2) R} (hg : g.val = !![(u : R), 0; 0, 1]) (γ : Γ) :
    letI := conjugationComoduleAlgebra (k := k) (A := coordinateHopfAlgebra k 2) hs
    (representationEquiv 2 hs (f.pointAct (generalLinearToPoint 2 g)) γ).val =
      !![(representationEquiv 2 hs f γ).val 0 0, u⁻¹ * (representationEquiv 2 hs f γ).val 0 1;
        u * (representationEquiv 2 hs f γ).val 1 0, (representationEquiv 2 hs f γ).val 1 1] := by
  let := conjugationComoduleAlgebra (k := k) (A := coordinateHopfAlgebra k 2) hs
  have hg' : (g⁻¹).val = !![((u⁻¹ : Rˣ) : R), 0; 0, 1] :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hg]; ext i j; fin_cases i <;> fin_cases j <;> simp)
  rw [representationEquiv_pointAct, pointsMulEquiv_apply, pointToGeneralLinear_generalLinearToPoint,
    GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul, hg, hg']
  generalize (representationEquiv 2 hs f γ).val = M
  rw [Matrix.eta_fin_two M, Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp [mul_right_comm _ _ (u : R), mul_comm _ (u : R)]

end GeneralLinear

end RepresentationScheme

end TauCeti
