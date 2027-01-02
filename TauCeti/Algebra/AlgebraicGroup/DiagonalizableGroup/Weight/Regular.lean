/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.GroupLike
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Subcomodule
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Coalgebra.Convolution
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Weights of the regular comodule

Let `π : C → R[X]` be a surjective coalgebra morphism. This file proves that every element of `X`
occurs as a weight of the regular comodule of `C` after corestriction along `π`. When `C` is the
coordinate ring of an affine group `G` and `π` presents a closed diagonalizable subgroup `D(X)`,
this says that the character of `D(X)` given by any `x : X` is a weight of `D(X)` on the functions
on `G`.

The weight submodules of the regular comodule determine `π`, which need not be surjective, because
`π` sends a vector `c` of weight `x` to `ε(c) • x`. In particular, a homomorphism `D(X) → G` is
trivial exactly when the regular representation of `G` has weight `1` only. It is always trivial if
`G` is finite over the base ring and `X` is cancellative and torsion-free, because the weights of
the regular representation are then finite in number, and with `x` all powers of `x` are weights.

## Main results

* `CoalgHom.exists_mem_weightSpace_regular_map_eq_single`: every index `x` lifts
  to a vector of weight `x` in the regular comodule when the coalgebra morphism to `R[X]` is
  surjective.
* `TauCeti.DiagonalizableGroup.weightSpace_regular_ne_bot`: every index occurs as a weight of the
  regular comodule when the coalgebra morphism to `R[X]` is surjective.
* `TauCeti.DiagonalizableGroup.eq_of_forall_weightSpace_self_eq`: a coalgebra morphism to `R[X]` is
  determined by its weight submodules in the regular comodule.
* `TauCeti.DiagonalizableGroup.weightSpace_self_one_eq_top_iff`: a homomorphism for which every
  vector of the regular representation has weight `1` is trivial.
* `TauCeti.DiagonalizableGroup.comp_eq_unitBialgHom_comp_counitBialgHom_iff`: a composite
  `D(X) → G → Q` is trivial exactly when all functions on `Q` have weight `1` on `G`.
* `TauCeti.DiagonalizableGroup.coalgHom_apply_mem_weightSpace`: coalgebra morphisms preserve the
  weights of the regular comodules.
* `TauCeti.DiagonalizableGroup.single_mem_weightSpace`: on the functions on `D(Y)`, the basis
  element `y` has weight `q y` for the homomorphism `D(X) → D(Y)` given by `q : Y → X`.
* `TauCeti.DiagonalizableGroup.weightSpace_mapDomainBialgHom`: the functions on `D(Y)` of
  weight `x` are the linear combinations of the `y` with `q y = x`.
* `BialgHom.eq_unitBialgHom_comp_counitBialgHom_of_finite`: for cancellative torsion-free `X`,
  every homomorphism from `D(X)` to a finite group scheme is trivial.
-/

public section

open WithConv

namespace TauCeti.DiagonalizableGroup

variable {R C X : Type*} [CommSemiring R] [Nontrivial R] [AddCommMonoid C] [Module R C]
  [Coalgebra R C]

omit [Nontrivial R] in
/-- **Every index lifts to a weight vector of the regular comodule.** If the coalgebra morphism
`π : C → R[X]` is surjective, every `x` is the image under `π` of a vector of weight `x` in the
regular comodule of `C`. For a closed diagonalizable subgroup `D(X)` of an affine group `G`, the
character of `D(X)` given by `x : X` extends to a function on `G` of weight `x`. -/
theorem _root_.CoalgHom.exists_mem_weightSpace_regular_map_eq_single
    (π : C →ₗc[R] MonoidAlgebra R X)
    (hπ : Function.Surjective π) (x : X) :
    ∃ c ∈ weightSpace C π x, π c = MonoidAlgebra.single x 1 := by
  let _ : Comodule R (MonoidAlgebra R X) C := Comodule.Corestrict (M := C) π
  -- `π` maps the weight space of `x` onto the weight space of `x` in the regular comodule of
  -- `R[X]`, which contains the monomial of `x`.
  have hx : MonoidAlgebra.single x (1 : R) ∈
      Comodule.weightSpace R X (MonoidAlgebra R X) x := by
    simp [Comodule.mem_weightSpace]
  rw [π.toComoduleHom.weightSpace_eq_map_of_surjective
    (fun y ↦ (hπ y).imp fun c hc ↦ (π.toComoduleHom_apply c).trans hc) x] at hx
  obtain ⟨c, hc, hπc⟩ := hx
  rw [SetLike.mem_coe, ← weightSpace_eq_comoduleWeightSpace] at hc
  exact ⟨c, hc, (π.toComoduleHom_apply c).symm.trans hπc⟩

/-- **Every index is a weight of the regular comodule.** If the coalgebra morphism `π : C → R[X]`
is surjective, the regular comodule of `C` has a nonzero vector of weight `x` for every `x`. For a
closed diagonalizable subgroup `D(X)` of an affine group `G`, the character of `D(X)` given by any
`x : X` occurs as a weight of the functions on `G`. -/
theorem weightSpace_regular_ne_bot (π : C →ₗc[R] MonoidAlgebra R X)
    (hπ : Function.Surjective π) (x : X) : weightSpace C π x ≠ ⊥ := by
  obtain ⟨c, hc, hπc⟩ := π.exists_mem_weightSpace_regular_map_eq_single hπ x
  refine (Submodule.ne_bot_iff _).mpr ⟨c, hc, ?_⟩
  rintro rfl
  exact one_ne_zero (MonoidAlgebra.single_eq_zero.mp (hπc.symm.trans (map_zero π)))

omit [Nontrivial R] in
/-- **A coalgebra morphism to `R[X]` is determined by the weights of the regular comodule.** For an
affine group `G`, a homomorphism `D(X) → G` is determined by its weight spaces on the functions on
`G`. -/
theorem eq_of_forall_weightSpace_self_eq {π π' : C →ₗc[R] MonoidAlgebra R X}
    (h : ∀ x, weightSpace C π x = weightSpace C π' x) : π = π' := by
  classical
  refine Submodule.hom_ext_of_iSup_eq_top (isInternal_weightSpace C π).submodule_iSup_eq_top
    fun x v hv ↦ ?_
  rw [map_eq_counit_smul_single_of_mem_weightSpace π hv,
    map_eq_counit_smul_single_of_mem_weightSpace π' (h x ▸ hv)]

omit [Nontrivial R] in
/-- **Coalgebra morphisms preserve weights.** For homomorphisms `D(X) → G → G'` of affine groups,
the pullback to `G` of functions on `G'` preserves the weights of `D(X)`. -/
theorem coalgHom_apply_mem_weightSpace {D : Type*} [AddCommMonoid D] [Module R D] [Coalgebra R D]
    {π : C →ₗc[R] MonoidAlgebra R X} {π' : D →ₗc[R] MonoidAlgebra R X} (f : D →ₗc[R] C)
    (hf : π.comp f = π') {x : X} {d : D} (hd : d ∈ weightSpace D π' x) :
    f d ∈ weightSpace C π x := by
  subst hf
  let : Comodule R C D := Comodule.Corestrict f
  rw [← weightSpace_corestrict] at hd
  simpa only [CoalgHom.toComoduleHom_apply] using map_mem_weightSpace π f.toComoduleHom hd

omit [Nontrivial R] in
/-- For the homomorphism `D(X) → D(Y)` given by `q : Y → X`, the function on `D(Y)` given by `y` has
weight `q y`. -/
theorem single_mem_weightSpace {Y : Type*} [Monoid X] [Monoid Y] (q : Y →* X) (y : Y) (r : R) :
    MonoidAlgebra.single y r ∈ weightSpace (MonoidAlgebra R Y)
      (MonoidAlgebra.mapDomainBialgHom R q).toCoalgHom (q y) := by
  rw [← mul_one r, ← MonoidAlgebra.smul_single']
  refine Submodule.smul_mem _ r (mem_weightSpace.mpr ?_)
  simp

omit [Nontrivial R] in
/-- For the homomorphism `D(X) → D(Y)` given by `q : Y → X`, the functions on `D(Y)` of weight `x`
are the linear combinations of the `y ∈ Y` with `q y = x`. -/
theorem weightSpace_mapDomainBialgHom {Y : Type*} [Monoid X] [Monoid Y] (q : Y →* X) (x : X) :
    weightSpace (MonoidAlgebra R Y) (MonoidAlgebra.mapDomainBialgHom R q).toCoalgHom x =
      MonoidAlgebra.supported R R (q ⁻¹' {x}) := by
  refine le_antisymm ?_ ?_
  · -- An element of weight `y` for `D(Y)` itself is a multiple of `y`.
    rw [← CoalgHom.comp_id (MonoidAlgebra.mapDomainBialgHom R q).toCoalgHom,
      weightSpace_mapDomainBialgHom_comp, iSup₂_le_iff]
    intro y hy f hf
    rw [MonoidAlgebra.supported_eq_span_single,
      ← CoalgHom.id_apply (R := R) (A := MonoidAlgebra R Y) f,
      map_eq_counit_smul_single_of_mem_weightSpace _ hf]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, hy, rfl⟩)
  · rw [MonoidAlgebra.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨y, rfl, rfl⟩
    exact single_mem_weightSpace q y 1

section TrivialHom

variable {R C X : Type*} [CommSemiring R] [Semiring C] [Bialgebra R C]

/-- A homomorphism `D(X) → Spec C` is trivial exactly when every vector of the regular
representation has weight `1`. -/
theorem weightSpace_self_one_eq_top_iff [Monoid X] {π : C →ₐc[R] MonoidAlgebra R X} :
    weightSpace C π.toCoalgHom 1 = ⊤ ↔
      π = (Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp (Bialgebra.counitBialgHom R C) := by
  classical
  refine ⟨fun h ↦ BialgHom.toCoalgHom_injective (eq_of_forall_weightSpace_self_eq fun x ↦ ?_),
    fun h ↦ by rw [h, weightSpace_unitBialgHom_comp_counitBialgHom, ite_eq_left rfl]⟩
  rw [weightSpace_unitBialgHom_comp_counitBialgHom]
  split_ifs with hx
  · rw [hx, h]
  · exact weightSpace_eq_bot_of_eq_top h hx

/-- For homomorphisms `D(X) → G → Q`, the composite is trivial exactly when the pullback to `G` of
every function on `Q` has weight `1`. -/
theorem comp_eq_unitBialgHom_comp_counitBialgHom_iff [Monoid X] {B : Type*} [Semiring B]
    [Bialgebra R B] {π : C →ₐc[R] MonoidAlgebra R X} {f : B →ₐc[R] C} :
    π.comp f = (Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp (Bialgebra.counitBialgHom R B) ↔
      ∀ b, f b ∈ weightSpace C π.toCoalgHom 1 := by
  refine ⟨fun h b ↦ coalgHom_apply_mem_weightSpace f.toCoalgHom
    (by rw [← BialgHom.comp_toCoalgHom, h])
    (weightSpace_self_one_eq_top_iff (π := (Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp
      (Bialgebra.counitBialgHom R B)) |>.mpr rfl ▸ Submodule.mem_top),
    fun h ↦ BialgHom.ext fun b ↦ ?_⟩
  rw [BialgHom.comp_apply, ← BialgHom.toCoalgHom_apply π,
    map_eq_counit_smul_single_of_mem_weightSpace _ (h b)]
  simp [MonoidAlgebra.one_def, Algebra.algebraMap_eq_smul_one]

/-- **Homomorphisms to finite group schemes.** If `X` is cancellative and has no torsion, and `C` is
a finite module over `R`, then every homomorphism `D(X) → Spec C` is trivial. -/
theorem _root_.BialgHom.eq_unitBialgHom_comp_counitBialgHom_of_finite [Module.Finite R C]
    [LeftCancelMonoid X] [IsMulTorsionFree X] (π : C →ₐc[R] MonoidAlgebra R X) :
    π = (Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp (Bialgebra.counitBialgHom R C) := by
  classical
  refine Submodule.hom_ext_of_iSup_eq_top
    (isInternal_weightSpace C π.toCoalgHom).submodule_iSup_eq_top fun x v hv ↦ ?_
  have hπ : π v = Coalgebra.counit (R := R) v • MonoidAlgebra.single x 1 := by
    rw [← BialgHom.toCoalgHom_apply, map_eq_counit_smul_single_of_mem_weightSpace _ hv]
  obtain rfl | hx := eq_or_ne x 1
  · simp [hπ, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def]
  suffices h : Coalgebra.counit (R := R) v = 0 by simp [hπ, h]
  by_contra h
  -- The `n`-th convolution power of the identity is the coordinate map of `g ↦ g ^ n`. On `R[X]` it
  -- sends `x` to `x ^ n`, and it commutes with `π`, so `π` maps its value at `v` to `ε(v) • x ^ n`.
  have hx' (n : ℕ) : (toConv (LinearMap.id (R := R) (M := MonoidAlgebra R X)) ^ n).ofConv
      (.single x 1) = .single (x ^ n) 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp [pow_succ, (MonoidAlgebra.isGroupLikeElem_single_one x).ofConv_convMul_apply, ih]
  have hpow (n : ℕ) : π ((toConv (LinearMap.id (R := R) (M := C)) ^ n).ofConv v) =
      Coalgebra.counit (R := R) v • MonoidAlgebra.single (x ^ n) 1 := by
    have hcomm : π.toAlgHom.convPostcomp (toConv .id ^ n) =
        π.toCoalgHom.convPrecomp (toConv .id ^ n) := by
      rw [map_pow, map_pow, π.convPrecomp_eq_convPostcomp (g' := .id) fun _ ↦ rfl]
    simpa [-map_pow, -MonoidAlgebra.smul_single, hπ, hx'] using congr($(hcomm).ofConv v)
  -- Hence every `x ^ n` is a weight. But the weights of the regular representation are finite in
  -- number.
  refine infinite_powers.2 (not_isOfFinOrder_of_isMulTorsionFree hx)
    ((finite_setOf_weightSpace_ne_bot C π.toCoalgHom).subset ?_)
  rintro _ ⟨n, rfl⟩ hn
  have hmem := map_matrixCoefficient_mem_span_single π.toCoalgHom (Coalgebra.counit (R := R))
    ((toConv (LinearMap.id (R := R) (M := C)) ^ n).ofConv v)
  rw [Comodule.matrixCoefficient_counit_self, BialgHom.toCoalgHom_apply, hpow,
    ← MonoidAlgebra.supported_eq_span_single, MonoidAlgebra.mem_supported] at hmem
  simp [h, hn] at hmem

end TrivialHom

end TauCeti.DiagonalizableGroup
