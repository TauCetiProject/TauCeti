/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Basic
public import TauCeti.LinearAlgebra.Graded.Shift

/-!
# Integer powers of the grading shift

The integer powers of the grading-shift autoequivalence agree, up to natural isomorphism, with
the explicit internal shifts `M{d}`. This comparison lets graded Hom computations made using
the pieces `(M{d})ₚ = M_{p-d}` enter graded Ext and Euler characteristics, which use powers of
an autoequivalence. No finiteness or projectivity assumptions are required. After forgetting the
grading, every power of the shift becomes the identity functor on underlying modules
(`TauCeti.GradedModuleCat.shiftPowCompToModuleCatIso`), identifying the underlying module of
`M{d}` with that of `M`. Properties preserved by isomorphisms, `shift 𝒜`, and its inverse
propagate to all explicit shifts `M{d}` via `TauCeti.GradedModuleCat.shiftObj_induction`.
The explicit internal shifts by opposite integers are inverse equivalences
(`TauCeti.GradedModuleCat.shiftFunctorEquivalence`) and adjoint functors
(`TauCeti.GradedModuleCat.shiftFunctorAdjunction`).

## References

* Năstăsescu--Van Oystaeyen, *Methods of Graded Rings*, Section 2.3.
-/

public section

namespace TauCeti.GradedModuleCat

open CategoryTheory

universe v uk uA

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  (𝒜 : ℤ → Submodule k A)

/-- Transport along equality of internal shift amounts fixes the underlying module. -/
@[simp]
theorem hom_eqToHom_shiftObj (M : GradedModuleCat.{v} 𝒜) {a b : ℤ} (h : a = b) :
    (eqToHom (congrArg M.shiftObj h)).hom = LinearMap.id := by
  subst b
  exact hom_id

/-- The internal shift by zero is naturally isomorphic to the identity functor. -/
def shiftFunctorZeroIso : shiftFunctor (𝒜 := 𝒜) 0 ≅ 𝟭 (GradedModuleCat.{v} 𝒜) :=
  NatIso.ofComponents (fun M ↦ isoMk (LinearEquiv.refl A M) fun p x ↦ by simp)
    fun _ ↦ by ext; rfl

@[simp]
theorem hom_shiftFunctorZeroIso_hom_app (M : GradedModuleCat.{v} 𝒜) :
    ((shiftFunctorZeroIso 𝒜).hom.app M).hom = LinearMap.id :=
  (rfl)

@[simp]
theorem hom_shiftFunctorZeroIso_inv_app (M : GradedModuleCat.{v} 𝒜) :
    ((shiftFunctorZeroIso 𝒜).inv.app M).hom = LinearMap.id :=
  (rfl)

/-- Successive internal shifts add their amounts; the comparison preserves the underlying
linear maps. -/
def shiftFunctorAddIso (a b : ℤ) :
    shiftFunctor (𝒜 := 𝒜) a ⋙ shiftFunctor b ≅ shiftFunctor (a + b) :=
  NatIso.ofComponents (fun M ↦ isoMk (LinearEquiv.refl A M) fun p x ↦ by
    simp [add_comm]) fun _ ↦ by ext; rfl

@[simp]
theorem hom_shiftFunctorAddIso_hom_app (a b : ℤ) (M : GradedModuleCat.{v} 𝒜) :
    ((shiftFunctorAddIso 𝒜 a b).hom.app M).hom = LinearMap.id :=
  (rfl)

@[simp]
theorem hom_shiftFunctorAddIso_inv_app (a b : ℤ) (M : GradedModuleCat.{v} 𝒜) :
    ((shiftFunctorAddIso 𝒜 a b).inv.app M).hom = LinearMap.id :=
  (rfl)

/-- Internal shifts by opposite integers are inverse equivalences. -/
def shiftFunctorEquivalence (n : ℤ) : GradedModuleCat.{v} 𝒜 ≌ GradedModuleCat.{v} 𝒜 where
  functor := shiftFunctor n
  inverse := shiftFunctor (-n)
  unitIso := NatIso.ofComponents (fun M ↦ isoMk (LinearEquiv.refl A M) fun p x ↦ by simp)
    fun _ ↦ by ext; rfl
  counitIso := NatIso.ofComponents (fun M ↦ isoMk (LinearEquiv.refl A M) fun p x ↦ by simp)
    fun _ ↦ by ext; rfl
  functor_unitIso_comp M := by
    ext x
    rfl

/-- The forward functor of the internal-shift equivalence is shift by `n`. -/
@[simp]
theorem shiftFunctorEquivalence_functor (n : ℤ) :
    (shiftFunctorEquivalence 𝒜 n).functor = shiftFunctor n := (rfl)

/-- The inverse functor of the internal-shift equivalence is shift by `-n`. -/
@[simp]
theorem shiftFunctorEquivalence_inverse (n : ℤ) :
    (shiftFunctorEquivalence 𝒜 n).inverse = shiftFunctor (-n) := (rfl)

/-- Shifting degrees by `n` is left adjoint to shifting degrees by `-n`. -/
def shiftFunctorAdjunction (n : ℤ) :
    shiftFunctor (𝒜 := 𝒜) n ⊣ shiftFunctor (-n) :=
  (shiftFunctorEquivalence 𝒜 n).toAdjunction

private def shiftPowNatIso : ∀ n : ℕ,
    ((shift 𝒜).powNat n).functor ≅ shiftFunctor (𝒜 := 𝒜) n
  | 0 => (shiftFunctorZeroIso 𝒜).symm
  | 1 => Iso.refl _
  | n + 2 =>
    Functor.isoWhiskerLeft _ (shiftPowNatIso (n + 1)) ≪≫
      shiftFunctorAddIso 𝒜 1 ((n + 1 : ℕ) : ℤ) ≪≫
        eqToIso (congrArg (shiftFunctor (𝒜 := 𝒜))
          (by omega : 1 + ((n + 1 : ℕ) : ℤ) = ((n + 2 : ℕ) : ℤ)))

private def shiftInversePowNatIso : ∀ n : ℕ,
    ((shift 𝒜).symm.powNat n).functor ≅ shiftFunctor (𝒜 := 𝒜) (-(n : ℤ))
  | 0 => (shiftFunctorZeroIso 𝒜).symm
  | 1 => Iso.refl _
  | n + 2 =>
    Functor.isoWhiskerLeft _ (shiftInversePowNatIso (n + 1)) ≪≫
      shiftFunctorAddIso 𝒜 (-1) (-((n + 1 : ℕ) : ℤ)) ≪≫
        eqToIso (congrArg (shiftFunctor (𝒜 := 𝒜))
          (by omega : -1 + -((n + 1 : ℕ) : ℤ) = -((n + 2 : ℕ) : ℤ)))

/-- The `d`-th integer power of the grading-shift autoequivalence is the explicit internal
shift by `d`. Its components compare the same graded module with two presentations of its
shifted grading. -/
def shiftPowIso : ∀ d : ℤ, ((shift 𝒜) ^ d).functor ≅ shiftFunctor (𝒜 := 𝒜) d
  | Int.ofNat n => shiftPowNatIso 𝒜 n
  | Int.negSucc n => shiftInversePowNatIso 𝒜 (n + 1)

/-- Morphisms into the categorical `d`-th power of the grading shift are linearly equivalent to
morphisms into the explicit internal shift by `d`. -/
def homShiftPowEquiv (P M : GradedModuleCat.{v} 𝒜) (d : ℤ) :
    (P ⟶ ((shift 𝒜) ^ d).functor.obj M) ≃ₗ[k] (P ⟶ M.shiftObj d) :=
  Linear.homCongr k (Iso.refl P) ((shiftPowIso 𝒜 d).app M)

@[simp]
theorem homShiftPowEquiv_apply (P M : GradedModuleCat.{v} 𝒜) (d : ℤ)
    (f : P ⟶ ((shift 𝒜) ^ d).functor.obj M) :
    homShiftPowEquiv 𝒜 P M d f = f ≫ (shiftPowIso 𝒜 d).hom.app M := by
  rw [homShiftPowEquiv]
  exact (Linear.homCongr_apply k _ _ f).trans (by simp)

@[simp]
theorem homShiftPowEquiv_symm_apply (P M : GradedModuleCat.{v} 𝒜) (d : ℤ)
    (f : P ⟶ M.shiftObj d) :
    (homShiftPowEquiv 𝒜 P M d).symm f = f ≫ (shiftPowIso 𝒜 d).inv.app M := by
  rw [homShiftPowEquiv]
  exact (Linear.homCongr_symm_apply k _ _ f).trans (by simp)

/-- Forgetting the grading identifies every integer power of the grading shift with the
identity functor on underlying modules. -/
def shiftPowCompToModuleCatIso (j : ℤ) :
    ((shift 𝒜) ^ j).functor ⋙ toModuleCat ≅ toModuleCat.{v} (𝒜 := 𝒜) :=
  Functor.isoWhiskerRight (shiftPowIso 𝒜 j) toModuleCat ≪≫ shiftFunctorCompToModuleCatIso j

/-- The components of `shiftPowCompToModuleCatIso` are the underlying maps of the components of
`shiftPowIso`. -/
@[simp]
theorem shiftPowCompToModuleCatIso_hom_app_hom (j : ℤ) (M : GradedModuleCat.{v} 𝒜) :
    ((shiftPowCompToModuleCatIso 𝒜 j).hom.app M).hom = ((shiftPowIso 𝒜 j).hom.app M).hom := by
  rw [shiftPowCompToModuleCatIso, Iso.trans_hom, NatTrans.comp_app, ModuleCat.hom_comp,
    shiftFunctorCompToModuleCatIso_hom_app_hom]
  -- `LinearMap.id_comp` does not match syntactically: the identity is typed on the shifted
  -- carrier, whose module instances are those of `M` only up to unfolding `shiftObj`.
  rfl

/-- The inverse components of `shiftPowCompToModuleCatIso` are the underlying maps of the
inverse components of `shiftPowIso`. -/
@[simp]
theorem shiftPowCompToModuleCatIso_inv_app_hom (j : ℤ) (M : GradedModuleCat.{v} 𝒜) :
    ((shiftPowCompToModuleCatIso 𝒜 j).inv.app M).hom = ((shiftPowIso 𝒜 j).inv.app M).hom := by
  rw [shiftPowCompToModuleCatIso, Iso.trans_inv, NatTrans.comp_app, ModuleCat.hom_comp,
    shiftFunctorCompToModuleCatIso_inv_app_hom]
  -- As above, `LinearMap.comp_id` does not match the identity on the shifted carrier.
  rfl

variable {𝒜} in
/-- An isomorphism-invariant property of graded modules preserved by `shift 𝒜` and its inverse
holds on every explicit internal shift `X.shiftObj d` of an object satisfying it. -/
theorem shiftObj_induction (X : GradedModuleCat.{v} 𝒜)
    (P : GradedModuleCat.{v} 𝒜 → Prop)
    (hiso : ∀ ⦃M M' : GradedModuleCat.{v} 𝒜⦄, P M → (M ≅ M') → P M')
    (hfwd : ∀ ⦃M : GradedModuleCat.{v} 𝒜⦄, P M → P ((shift 𝒜).functor.obj M))
    (hinv : ∀ ⦃M : GradedModuleCat.{v} 𝒜⦄, P M → P ((shift 𝒜).inverse.obj M))
    (hX : P X) (d : ℤ) : P (X.shiftObj d) := by
  induction d using Int.induction_on with
  | zero => exact hiso hX ((shiftFunctorZeroIso 𝒜).app X).symm
  | succ n ih => exact hiso (hfwd ih) ((shiftFunctorAddIso 𝒜 n 1).app X)
  | pred n ih => exact hiso (hinv ih) ((shiftFunctorAddIso 𝒜 (-(n : ℤ)) (-1)).app X)

end TauCeti.GradedModuleCat

namespace LinearMap

universe v v' uk uA

/-- Shifting the target graded module by `n` subtracts `n` from the degree measured in
its original grading. -/
@[simp]
theorem isHomogeneous_shiftObj_iff
    {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
    {𝒜 : ℤ → Submodule k A} {M : TauCeti.GradedModuleCat.{v} 𝒜}
    {N : TauCeti.GradedModuleCat.{v'} 𝒜} (f : M →ₗ[A] N) (n q : ℤ) :
    LinearMap.IsHomogeneous f M.grading.piece (N.shiftObj n).grading.piece q ↔
      LinearMap.IsHomogeneous f M.grading.piece N.grading.piece (q - n) := by
  -- `shiftObj n` uses the internal shift by `-n`, opposite to the family-shift convention.
  have hpiece : (N.shiftObj n).grading.piece = TauCeti.Graded.shift N.grading.piece (-n) := by
    funext p
    rw [TauCeti.InternalGrading.shift_piece, TauCeti.Graded.shift_apply]
  rw [hpiece, LinearMap.isHomogeneous_shift_target_iff, sub_eq_add_neg]

end LinearMap
