/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Hochschild.Cofree

/-!
# Cohomology of the coordinate ring of a torsor

Let `H` be a commutative bialgebra over `R`, and let `A` be a commutative `H`-comodule algebra with
an algebra `B` that acts by coinvariants. If `A` is faithfully flat over `B` and the Galois map
`A ⊗[B] A → A ⊗[R] H` is bijective, then `Spec A → Spec B` is a torsor for the affine monoid scheme
`G = Spec H`. This file proves that the Hochschild cohomology of `A` vanishes in positive degrees.

The proof is descent along `B → A`. The tensor product of the Hochschild complex of `A` with `A`
over `B` is the Hochschild complex of `A ⊗[B] A`. By the Galois map this comodule is the cofree
comodule `A ⊗[R] H`, which has no cohomology in positive degrees.

For a closed subgroup `N` of an affine group `G` such that `G → G/N` is a torsor with affine base,
this says that the coordinate ring of `G` is acyclic for `N`. This is the input to compute the
cohomology of `N` by induction to `G`.

## Main results

* `TauCeti.ComoduleAlgebra.exactAt_hochschildComplex_succ_of_bijective_galoisMap`: the vanishing
  of the positive part of the Hochschild complex.
* `TauCeti.ComoduleAlgebra.isZero_cohomology_succ_of_bijective_galoisMap`: the same statement for
  the cohomology.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.4.5 and I.5.
* H.-J. Schneider, *Principal homogeneous spaces for arbitrary Hopf algebras*, Israel J. Math. 72
  (1990), 167–195.
-/

public section

open scoped TensorProduct
open TauCeti.Comodule TauCeti.Comodule.Cohomology

namespace TauCeti.ComoduleAlgebra

universe u v w x

noncomputable section

variable {R : Type u} [CommRing R] {H : Type v} [Ring H] [Bialgebra R H]
variable {A : Type (max v w)} [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]
variable {B : Type x} [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A]

/-- The Hochschild cochains, with the universe of the coefficients fixed. -/
private abbrev Cochains (R : Type u) [CommRing R] (H : Type v) [Ring H] [Bialgebra R H]
    (M : Type (max v w)) [AddCommGroup M] [Module R M] (n : ℕ) : Type (max v w) :=
  hochschildCochains.{u, v, max v w} R H M n

/-- The module structure over `B` on the Hochschild cochains of `A`, through the factor `A`. -/
private def cochainsModule (R : Type u) [CommRing R] (H : Type v) [Ring H] [Bialgebra R H]
    (A : Type (max v w)) [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]
    (B : Type x) [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A] :
    (n : ℕ) → {_m : Module B (Cochains.{u, v, w} R H A n) //
      IsScalarTower R B (Cochains.{u, v, w} R H A n)}
  | 0 => ⟨inferInstanceAs (Module B A), inferInstanceAs (IsScalarTower R B A)⟩
  | n + 1 =>
    let _ := (cochainsModule R H A B n).val
    let _ := (cochainsModule R H A B n).property
    ⟨inferInstanceAs (Module B (Cochains.{u, v, w} R H A n ⊗[R] H)),
      inferInstanceAs (IsScalarTower R B (Cochains.{u, v, w} R H A n ⊗[R] H))⟩

private instance (n : ℕ) : Module B (Cochains.{u, v, w} R H A n) :=
  (cochainsModule R H A B n).val

private instance (n : ℕ) : IsScalarTower R B (Cochains.{u, v, w} R H A n) :=
  (cochainsModule R H A B n).property

private theorem smul_cochains (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) (b : B) (n : ℕ)
    (c : Cochains.{u, v, w} R H A n) :
    b • c = cochainsMap.{u, v, w} (mulLeftHom (algebraMap B A b) (hB b)) n c := by
  induction n with
  | zero =>
    rw [cochainsMap_zero]
    exact (Algebra.smul_def (A := A) b c).trans (mulLeftHom_apply _ (hB b) _).symm
  | succ n ih =>
    rw [cochainsMap_succ]
    induction c using TensorProduct.inductionOn with
    | add c c' h h' =>
      exact (smul_add (A := Cochains.{u, v, w} R H A n ⊗[R] H) b c c').trans
        ((congrArg₂ (· + ·) h h').trans (map_add _ c c').symm)
    | tmul c h => exact congrArg (· ⊗ₜ[R] h) (ih c)

/-- The Hochschild differential of `A` is linear over `B`. -/
private def differential (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) (n : ℕ) :
    Cochains.{u, v, w} R H A n →ₗ[B] Cochains.{u, v, w} R H A (n + 1) where
  toFun := hochschildDifferential.{u, v, max v w} R H A n
  map_add' := map_add _
  map_smul' b c := by
    rw [smul_cochains hB, RingHom.id_apply]
    exact (LinearMap.congr_fun (hochschildDifferential_comp_cochainsMap _ n) c).trans
      (smul_cochains hB b (n + 1) _).symm

/-- The map `x ↦ a ⊗ x` from `A` to the base change `A ⊗[B] A`, as a comodule morphism. -/
private def tmulHom (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) (a : A) :
    letI := baseChange A hB
    Hom R H A (A ⊗[B] A) :=
  letI := baseChange A hB
  { toLinearMap := (TensorProduct.mk B A A a).restrictScalars R
    map_coact := LinearMap.ext fun x ↦ (baseChangeCoact_tmul_eq_rTensor hB a x).symm }

/-- The Hochschild cochains of `A ⊗[B] A` are the base change of the Hochschild cochains of `A`. -/
private def cochainsEquiv :
    (n : ℕ) → A ⊗[B] Cochains.{u, v, w} R H A n ≃ₗ[R] Cochains.{u, v, w} R H (A ⊗[B] A) n :=
  fun n ↦ n.rec (LinearEquiv.refl R (A ⊗[B] A)) fun n e ↦
    ((TensorProduct.AlgebraTensorModule.assoc R B B A
      (Cochains.{u, v, w} R H A n) H).symm.restrictScalars R).trans
        (TensorProduct.congr e (LinearEquiv.refl R H))

private theorem cochainsEquiv_tmul (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) (n : ℕ)
    (a : A) (c : Cochains.{u, v, w} R H A n) :
    letI := baseChange A hB
    cochainsEquiv n (a ⊗ₜ c) = cochainsMap.{u, v, w} (tmulHom hB a) n c := by
  let := baseChange A hB
  induction n with
  | zero =>
    rw [cochainsMap_zero]
    rfl
  | succ n ih =>
    rw [cochainsMap_succ]
    induction c using TensorProduct.inductionOn with
    | add c c' h h' =>
      exact ((congrArg _ (TensorProduct.tmul_add a c c')).trans (map_add _ _ _)).trans
        ((congrArg₂ (· + ·) h h').trans (map_add _ c c').symm)
    | tmul c h => exact congrArg (· ⊗ₜ[R] h) (ih c)

private theorem cochainsEquiv_differential (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)
    (n : ℕ) (t : A ⊗[B] Cochains.{u, v, w} R H A n) :
    letI := baseChange A hB
    cochainsEquiv (n + 1) ((differential hB n).lTensor A t) =
      hochschildDifferential.{u, v, max v w} R H (A ⊗[B] A) n (cochainsEquiv n t) := by
  let := baseChange A hB
  induction t with
  | add t t' h h' =>
    exact ((congrArg _ (map_add _ t t')).trans (map_add _ _ _)).trans
      ((congrArg₂ (· + ·) h h').trans ((congrArg _ (map_add _ t t')).trans (map_add _ _ _)).symm)
  | tmul a c =>
    exact (cochainsEquiv_tmul hB (n + 1) a _).trans
      ((LinearMap.congr_fun (hochschildDifferential_comp_cochainsMap (tmulHom hB a) n) c).symm.trans
        (congrArg _ (cochainsEquiv_tmul hB n a c).symm))

attribute [local instance] cofree

/-- The Galois map is a morphism of comodules to the cofree comodule. -/
private theorem galoisMap_eq_cofreeLift (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)
    (t : A ⊗[B] A) :
    letI := baseChange A hB
    Hom.cofreeLift (C := H)
      (((Algebra.TensorProduct.lmul' B (S := A)).restrictScalars R).toLinearMap) t =
        galoisMap B hB t := by
  let := baseChange A hB
  induction t with
  | add t t' h h' => rw [map_add, map_add, h, h']
  | tmul a x =>
    rw [Hom.cofreeLift_apply, galoisMap_tmul]
    refine (congrArg _ (baseChangeCoact_tmul_eq_rTensor hB a x)).trans ?_
    induction coact (R := R) (C := H) x with
    | add y y' h h' => simp only [map_add, mul_add, h, h']
    | tmul y h => simp

private theorem exactAt_baseChange (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)
    (hg : Function.Bijective (galoisMap B hB)) (n : ℕ) :
    letI := baseChange A hB
    (hochschildComplex.{u, v, max v w} R H (A ⊗[B] A)).ExactAt (n + 1) := by
  let := baseChange A hB
  let f : Hom R H (A ⊗[B] A) (A ⊗[R] H) := Hom.cofreeLift (C := H)
    (((Algebra.TensorProduct.lmul' B (S := A)).restrictScalars R).toLinearMap)
  have hf : Function.Bijective f := by
    convert hg using 1
    exact funext (galoisMap_eq_cofreeLift hB)
  refine (exactAt_hochschildComplex_succ_iff R H (A ⊗[B] A) n).mpr fun z hz ↦ ?_
  obtain ⟨w, hw⟩ := (exactAt_hochschildComplex_succ_iff R H (A ⊗[R] H) n).mp
    (exactAt_hochschildComplex_cofree R H A n) (cochainsMap f (n + 1) z) (by
      rw [← LinearMap.comp_apply, hochschildDifferential_comp_cochainsMap, LinearMap.comp_apply, hz,
        map_zero])
  refine ⟨cochainsMap (f.inverse hf) n w, ?_⟩
  rw [← LinearMap.comp_apply, hochschildDifferential_comp_cochainsMap, LinearMap.comp_apply, hw,
    ← LinearMap.comp_apply, ← cochainsMap_comp, Hom.inverse_comp_self, cochainsMap_id,
    LinearMap.id_apply]

/-- **The coordinate ring of a torsor is acyclic.** Let `A` be a comodule algebra over `H` that is
faithfully flat over an algebra `B` of coinvariants, with bijective Galois map. Then the Hochschild
complex of `A` is exact in positive degrees. -/
theorem exactAt_hochschildComplex_succ_of_bijective_galoisMap [Module.FaithfullyFlat B A]
    (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)
    (hg : Function.Bijective (galoisMap B hB)) (n : ℕ) :
    (hochschildComplex.{u, v, max v w} R H A).ExactAt (n + 1) := by
  let := baseChange A hB
  have hexact : Function.Exact (differential (R := R) (H := H) hB n) (differential hB (n + 1)) := by
    refine (Module.FaithfullyFlat.lTensor_exact_iff_exact B A (differential hB n)
      (differential hB (n + 1))).mp ?_
    intro t
    constructor
    · intro ht
      obtain ⟨w, hw⟩ := (exactAt_hochschildComplex_succ_iff R H (A ⊗[B] A) n).mp
        (exactAt_baseChange hB hg n) (cochainsEquiv (n + 1) t)
          ((cochainsEquiv_differential hB (n + 1) t).symm.trans
            ((congrArg _ ht).trans (map_zero _)))
      exact ⟨(cochainsEquiv n).symm w, (cochainsEquiv (n + 1)).injective
        ((cochainsEquiv_differential hB n _).trans
          ((congrArg _ (LinearEquiv.apply_symm_apply _ w)).trans hw))⟩
    · rintro ⟨w, rfl⟩
      exact (cochainsEquiv (n + 2)).injective
        ((cochainsEquiv_differential hB (n + 1) _).trans
          ((congrArg _ (cochainsEquiv_differential hB n w)).trans
            ((LinearMap.congr_fun
              (hochschildDifferential_comp_hochschildDifferential R H (A ⊗[B] A) n) _).trans
                (map_zero _).symm)))
  exact (exactAt_hochschildComplex_succ_iff R H A n).mpr fun z hz ↦ (hexact z).mp hz

/-- The Hochschild cohomology of the coordinate ring of a torsor vanishes in positive degrees. -/
theorem isZero_cohomology_succ_of_bijective_galoisMap [Module.FaithfullyFlat B A]
    (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)
    (hg : Function.Bijective (galoisMap B hB)) (n : ℕ) :
    CategoryTheory.Limits.IsZero (cohomology.{u, v, w} R H A (n + 1)) :=
  (exactAt_hochschildComplex_succ_of_bijective_galoisMap hB hg n).isZero_homology

end

end TauCeti.ComoduleAlgebra
