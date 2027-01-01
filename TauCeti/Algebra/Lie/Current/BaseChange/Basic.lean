/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.ResidueCocycle
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import TauCeti.Algebra.Lie.BaseChange.Cancel
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.RestrictScalars
import TauCeti.LinearAlgebra.Projection.BaseChange

/-!
# Extension of scalars for formal currents

Let `S` be a commutative algebra over a commutative ring `R` and let `L` be a Lie algebra over `R`.
This file compares the extension of scalars `S ⊗[R] L((t))` of the formal currents
`L((t)) = R((t)) ⊗[R] L` (`TauCeti.currentAlgebra`) with the formal currents `(S ⊗[R] L)((t))` of
the extended Lie algebra. The comparison

`S ⊗[R] L((t)) → (S ⊗[R] L)((t))`, `s ⊗ (f ⊗ x) ↦ s f ⊗ (1 ⊗ x)`,

is a homomorphism of Lie algebras over `S`, for every `S`. It is an isomorphism when `S` is a
finitely presented `R`-module, because `S ⊗[R] R((t)) ≃ S((t))` in that case
(`HahnSeries.baseChangeAlgEquiv`). No condition on `L` is needed.

When `S` is a finite `R`-module, the comparison matches the filtrations by order: the currents of
order at least `N` over `S` are the extensions of those over `R`. For every `S`, it matches the
polynomial currents of order below `N`, and the
residue pairing `Res(f dg) Φ(x, y)` of a bilinear form `Φ` on `L` with that of the extended form
`Φ_S` on `S ⊗[R] L`.

## Main definitions

* `TauCeti.CurrentAlgebra.baseChangeHom`: the comparison homomorphism.
* `TauCeti.CurrentAlgebra.baseChangeEquiv`: the comparison as an isomorphism of Lie algebras over
  `S`, for `S` finitely presented as an `R`-module.

## Main results

* `TauCeti.CurrentAlgebra.coeff_baseChangeHom`: the comparison preserves coefficients.
* `TauCeti.CurrentAlgebra.baseChangeHom_eq_baseChangeAlgHom`: the comparison is induced by the
  coefficient extension `HahnSeries.baseChangeAlgHom` of Laurent series.
* `TauCeti.CurrentAlgebra.map_baseChangeHom_orderSubmodule`: for `S` finite over `R`, the comparison
  matches the currents of order at least `N`.
* `TauCeti.CurrentAlgebra.free_orderSubmodule_baseChange_of_finitePresentation`: for `S` finitely
  presented as an `R`-module, the currents of order at least `N` over `S` are free if those over `R`
  are. `TauCeti.CurrentAlgebra.free_orderSubmodule_baseChange` is the instance for `S` finite
  projective.
* `TauCeti.CurrentAlgebra.map_baseChangeHom_truncSubmodule`: the comparison matches the polynomial
  currents of order below `N`.
* `TauCeti.CurrentAlgebra.cancelBaseChange_baseChangeHom_rTensor`: the comparison is natural in `S`,
  on `S((t)) ⊗[R] L`.
* `TauCeti.CurrentAlgebra.residuePairing_baseChangeHom` and
  `TauCeti.CurrentAlgebra.residueProductPairing_baseChangeHom_one_tmul`: the comparison matches the
  residue pairings and the residue product pairings.
* `TauCeti.CurrentAlgebra.residueProductPairing_baseChange`: the residue product pairing of `Φ_S` is
  the residue of the `S((t))`-bilinear extension of `Φ`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §1.3, for the formal loop algebra
  `𝔤((t))` and its residue cocycle.
-/

public section

noncomputable section

open scoped TensorProduct LaurentSeries
open HahnSeries TensorProduct

namespace TauCeti.CurrentAlgebra

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

variable (R S L : Type*) [CommRing R] [CommRing S] [Algebra R S] [LieRing L] [LieAlgebra R L]

section

-- `R` acts on the currents over `S` through `S`. Only the definition below uses this structure. It
-- is not `LieAlgebra.restrictScalars`, whose body is not exposed: instance search must see that the
-- underlying module is the usual one.
private local instance : LieAlgebra R (currentAlgebra S (S ⊗[R] L)) where
  lie_smul r u v := by
    rw [← smul_one_smul S r v, LieAlgebra.lie_smul (R := S), smul_one_smul]

/-- **Coefficient extension of currents**: the homomorphism of Lie algebras over `S`
`S ⊗[R] L((t)) → (S ⊗[R] L)((t))` sending `s ⊗ (f ⊗ x)` to `s f ⊗ (1 ⊗ x)`, with the coefficients
of `f` mapped to `S`. It is an isomorphism when `S` is a finitely presented `R`-module
(`TauCeti.CurrentAlgebra.baseChangeEquiv`). -/
def baseChangeHom : S ⊗[R] currentAlgebra R L →ₗ⁅S⁆ currentAlgebra S (S ⊗[R] L) :=
  haveI : IsScalarTower R S⸨X⸩ (currentAlgebra S (S ⊗[R] L)) := TensorProduct.isScalarTower_left
  LieHom.liftBaseChange S
    (((LieAlgebra.ExtendScalars.cancelBaseChange R S S⸨X⸩ L).symm.toLieHom.restrictScalars R).comp
      (LieAlgebra.ExtendScalars.map (HahnSeries.mapAlgHom (Algebra.ofId R S)) .id))

end

variable {R S L}

/-- The comparison on pure tensors. -/
@[simp]
theorem baseChangeHom_tmul_tmul (s : S) (f : R⸨X⸩) (x : L) :
    baseChangeHom R S L (s ⊗ₜ (f ⊗ₜ x)) =
      (s • mapRingHom (algebraMap R S) f) ⊗ₜ (1 ⊗ₜ x) := by
  rw [baseChangeHom, LieHom.liftBaseChange_tmul]
  simp [smul_tmul', mapAlgHom_ofId_apply]

/-- The comparison is semilinear for the extension of coefficients of Laurent series. -/
theorem baseChangeHom_tmul_smul (s : S) (f : R⸨X⸩) (u : currentAlgebra R L) :
    baseChangeHom R S L (s ⊗ₜ (f • u)) =
      mapAlgHom (Algebra.ofId R S) f • baseChangeHom R S L (s ⊗ₜ u) := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [smul_add, tmul_add, map_add, hu, hv]
  | tmul g x => simp [smul_tmul', mapAlgHom_ofId_apply]

/-- The coefficients of the extension of a current are the extensions of its coefficients. -/
@[simp]
theorem coeff_baseChangeHom (n : ℤ) (u : S ⊗[R] currentAlgebra R L) :
    coeff S (S ⊗[R] L) n (baseChangeHom R S L u) = (coeff R L n).baseChange S u := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul s u =>
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [tmul_add, map_add, hu, hv]
  | tmul f x =>
    simp [smul_tmul', Algebra.smul_def (R := R), mul_comm s]

/-- Coefficient extension of currents is induced by coefficient extension of Laurent series
(`HahnSeries.baseChangeAlgHom`). -/
theorem baseChangeHom_eq_baseChangeAlgHom (u : S ⊗[R] currentAlgebra R L) :
    baseChangeHom R S L u = (AlgebraTensorModule.cancelBaseChange R S S S⸨X⸩ L).symm
      (TensorProduct.map ((HahnSeries.baseChangeAlgHom ℤ R S).toLinearMap.restrictScalars R)
        (.id : L →ₗ[R] L) ((TensorProduct.assoc R S R⸨X⸩ L).symm u)) := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul s u =>
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [tmul_add, map_add, hu, hv]
  | tmul f x => simp

/-- The coefficient extension of a current `u` over `R` is `R⸨t⸩ → S⸨t⸩` applied to its scalar
factor. -/
theorem cancelBaseChange_baseChangeHom_one_tmul (u : currentAlgebra R L) :
    LieAlgebra.ExtendScalars.cancelBaseChange R S S⸨X⸩ L (baseChangeHom R S L (1 ⊗ₜ u)) =
      (mapAlgHom (Algebra.ofId R S)).toLinearMap.rTensor L u := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
  | tmul f x => simp [mapAlgHom_ofId_apply]

/-- Coefficient extension of currents is natural in the coefficients. -/
theorem cancelBaseChange_baseChangeHom_rTensor {T : Type*} [CommRing T] [Algebra R T]
    (φ : S →ₐ[R] T) (z : S ⊗[R] currentAlgebra R L) :
    LieAlgebra.ExtendScalars.cancelBaseChange R T T⸨X⸩ L
        (baseChangeHom R T L (φ.toLinearMap.rTensor _ z)) =
      (mapAlgHom φ).toLinearMap.rTensor L
        (LieAlgebra.ExtendScalars.cancelBaseChange R S S⸨X⸩ L (baseChangeHom R S L z)) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul s u =>
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
  | tmul f x =>
    have h : φ s • mapRingHom (algebraMap R T) f =
        mapAlgHom φ (s • mapRingHom (algebraMap R S) f) :=
      HahnSeries.ext (by ext; simp)
    simp [h]

/-- Coefficient extension of currents is surjective when `S` is a finite `R`-module. -/
theorem baseChangeHom_surjective [Module.Finite R S] :
    Function.Surjective (baseChangeHom R S L) := by
  rw [funext baseChangeHom_eq_baseChangeAlgHom]
  exact (LinearEquiv.surjective _).comp ((TensorProduct.map_surjective
    baseChangeAlgHom_surjective Function.surjective_id).comp (LinearEquiv.surjective _))

/-- Coefficient extension of currents is bijective when `S` is a finitely presented
`R`-module. -/
theorem baseChangeHom_bijective [Module.FinitePresentation R S] :
    Function.Bijective (baseChangeHom R S L) := by
  rw [funext baseChangeHom_eq_baseChangeAlgHom]
  exact (LinearEquiv.bijective _).comp ((TensorProduct.map_bijective
    baseChangeAlgHom_bijective Function.bijective_id).comp (LinearEquiv.bijective _))

variable (R S L) in
/-- **Currents commute with finitely presented coefficient extension**: the isomorphism of Lie
algebras over `S` between `S ⊗[R] L((t))` and `(S ⊗[R] L)((t))`. -/
def baseChangeEquiv [Module.FinitePresentation R S] :
    S ⊗[R] currentAlgebra R L ≃ₗ⁅S⁆ currentAlgebra S (S ⊗[R] L) :=
  LieEquiv.ofBijective (baseChangeHom R S L) baseChangeHom_bijective

@[simp]
theorem baseChangeEquiv_apply [Module.FinitePresentation R S] (u : S ⊗[R] currentAlgebra R L) :
    baseChangeEquiv R S L u = baseChangeHom R S L u :=
  (rfl)

@[simp]
theorem baseChangeEquiv_symm_baseChangeHom [Module.FinitePresentation R S]
    (u : S ⊗[R] currentAlgebra R L) :
    (baseChangeEquiv R S L).symm (baseChangeHom R S L u) = u :=
  (baseChangeEquiv R S L).symm_apply_apply u

/-- The inverse comparison on a pure tensor whose series has coefficients in the image of `R`. -/
@[simp]
theorem baseChangeEquiv_symm_mapRingHom_tmul [Module.FinitePresentation R S] (s : S) (f : R⸨X⸩)
    (x : L) :
    (baseChangeEquiv R S L).symm (mapRingHom (algebraMap R S) f ⊗ₜ (s ⊗ₜ x)) = s ⊗ₜ (f ⊗ₜ x) := by
  rw [LieEquiv.symm_apply_eq, baseChangeEquiv_apply, baseChangeHom_tmul_tmul, smul_tmul,
    smul_tmul', smul_eq_mul, mul_one]

/-- The inverse comparison on the image of a pure tensor. -/
@[simp]
theorem baseChangeEquiv_symm_smul_mapRingHom_tmul [Module.FinitePresentation R S] (s : S)
    (f : R⸨X⸩) (x : L) :
    (baseChangeEquiv R S L).symm ((s • mapRingHom (algebraMap R S) f) ⊗ₜ (1 ⊗ₜ x)) =
      s ⊗ₜ (f ⊗ₜ x) := by
  rw [← baseChangeHom_tmul_tmul, baseChangeEquiv_symm_baseChangeHom]

/-! ### Currents of bounded order -/

/-- Coefficient extension carries currents of order at least `N` to such currents. -/
theorem map_baseChangeHom_orderSubmodule_le (N : ℤ) :
    ((orderSubmodule R L N).baseChange S).map (baseChangeHom R S L).toLinearMap ≤
      orderSubmodule S (S ⊗[R] L) N := by
  rw [orderSubmodule_def R, Submodule.baseChange_span, Submodule.map_span_le]
  rintro _ ⟨_, ⟨f, x, hf, rfl⟩, rfl⟩
  rw [TensorProduct.mk_apply, LieHom.coe_toLinearMap, baseChangeHom_tmul_tmul, one_smul]
  exact tmul_mem_orderSubmodule S _ N (hf.trans (orderTop_le_orderTop_mapRingHom f _)) _

/-- **Coefficient extension matches the polynomial currents**, for every `S`: the polynomial
currents of order below `N` with coefficients in `S ⊗[R] L` are the extensions of those with
coefficients in `L`. -/
theorem map_baseChangeHom_truncSubmodule (N : ℤ) :
    ((truncSubmodule R L N).baseChange S).map (baseChangeHom R S L).toLinearMap =
      truncSubmodule S (S ⊗[R] L) N := by
  refine le_antisymm ?_ ?_
  · rw [truncSubmodule_def R, Submodule.baseChange_span, Submodule.map_span_le]
    rintro _ ⟨_, ⟨m, hm, x, rfl⟩, rfl⟩
    rw [TensorProduct.mk_apply, LieHom.coe_toLinearMap, baseChangeHom_tmul_tmul, one_smul,
      mapRingHom_single]
    exact single_tmul_mem_truncSubmodule S _ hm _ _
  · rw [truncSubmodule_def S, Submodule.span_le]
    rintro _ ⟨m, hm, y, rfl⟩
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => rw [tmul_add]; exact add_mem hy hy'
    | tmul s x =>
      refine ⟨s ⊗ₜ (single m 1 ⊗ₜ x), Submodule.tmul_mem_baseChange_of_mem s
        (single_tmul_mem_truncSubmodule R L hm 1 x), ?_⟩
      rw [LieHom.coe_toLinearMap, baseChangeHom_tmul_tmul, mapRingHom_single, map_one, smul_tmul,
        smul_tmul', smul_eq_mul, mul_one]

/-- **Finite coefficient extension matches the order filtrations**: the currents of order at least
`N` with coefficients in `S ⊗[R] L` are the extensions of those with coefficients in `L`. -/
theorem map_baseChangeHom_orderSubmodule [Module.Finite R S] (N : ℤ) :
    ((orderSubmodule R L N).baseChange S).map (baseChangeHom R S L).toLinearMap =
      orderSubmodule S (S ⊗[R] L) N := by
  refine le_antisymm (map_baseChangeHom_orderSubmodule_le N) fun u hu ↦ ?_
  obtain ⟨z, rfl⟩ := baseChangeHom_surjective u
  -- Split `z` into its polynomial part below `N` and its part of order at least `N`.
  have hz : z ∈ (truncSubmodule R L N).baseChange S ⊔ (orderSubmodule R L N).baseChange S := by
    rw [← Submodule.baseChange_sup, (isCompl_truncSubmodule_orderSubmodule R L N).sup_eq_top,
      Submodule.baseChange_top]
    trivial
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hz
  have hq' := map_baseChangeHom_orderSubmodule_le N (Submodule.mem_map_of_mem hq)
  have hp' := (map_baseChangeHom_truncSubmodule N).le (Submodule.mem_map_of_mem hp)
  rw [LieHom.coe_toLinearMap] at hp' hq'
  rw [map_add] at hu ⊢
  rw [Submodule.disjoint_def.1 (isCompl_truncSubmodule_orderSubmodule S (S ⊗[R] L) N).disjoint _ hp'
    ((Submodule.add_mem_iff_left _ hq').1 hu), zero_add]
  exact Submodule.mem_map_of_mem hq

/-- **Coefficient extension preserves freeness of the currents of bounded order**: if the currents
of order at least `N` with coefficients in `L` are free over `R`, those with coefficients in
`S ⊗[R] L` are free over `S`, for a finitely presented `R`-module `S`. -/
theorem free_orderSubmodule_baseChange_of_finitePresentation [Module.FinitePresentation R S] (N : ℤ)
    [Module.Free R (orderSubmodule R L N)] : Module.Free S (orderSubmodule S (S ⊗[R] L) N) := by
  let f := (baseChangeHom R S L).toLinearMap ∘ₗ (orderSubmodule R L N).subtype.baseChange S
  have hf : Function.Injective f := baseChangeHom_bijective.1.comp <|
    Function.LeftInverse.injective (Submodule.baseChange_projectionOnto_baseChange_subtype
      (isCompl_truncSubmodule_orderSubmodule R L N).symm)
  have hr : LinearMap.range f = orderSubmodule S (S ⊗[R] L) N := by
    rw [← map_baseChangeHom_orderSubmodule, LinearMap.range_comp, LinearMap.range_baseChange,
      Submodule.range_subtype]
  exact .of_equiv ((LinearEquiv.ofInjective f hf).trans (.ofEq _ _ hr))

/-- The currents of bounded order over a finite projective `R`-module `S` are free if those over `R`
are. Instance search finds these hypotheses on `S`, for instance over a field. -/
instance free_orderSubmodule_baseChange [Module.Finite R S] [Module.Projective R S] (N : ℤ)
    [Module.Free R (orderSubmodule R L N)] : Module.Free S (orderSubmodule S (S ⊗[R] L) N) :=
  have := Module.finitePresentation_of_projective R S
  free_orderSubmodule_baseChange_of_finitePresentation N

/-! ### The residue pairings -/

/-- The residue product pairing of the extended form `S ⊗ Φ` is the residue of the
`S⸨t⸩`-bilinear extension of `Φ`, on `S⸨t⸩ ⊗[R] L`. -/
theorem residueProductPairing_baseChange (Φ : LinearMap.BilinForm R L)
    (p q : currentAlgebra S (S ⊗[R] L)) :
    residueProductPairing S (S ⊗[R] L) (Φ.baseChange S) p q =
      (Φ.baseChange S⸨X⸩ (LieAlgebra.ExtendScalars.cancelBaseChange R S S⸨X⸩ L p)
        (LieAlgebra.ExtendScalars.cancelBaseChange R S S⸨X⸩ L q)).coeff (-1) := by
  rw [residueProductPairing_apply_eq_coeff_baseChange,
    LinearMap.BilinForm.baseChange_baseChange_apply,
    LieAlgebra.ExtendScalars.cancelBaseChange_apply,
    LieAlgebra.ExtendScalars.cancelBaseChange_apply]

/-- **The residue product pairing commutes with coefficient extension.** -/
theorem residueProductPairing_baseChangeHom_one_tmul (Φ : LinearMap.BilinForm R L)
    (u v : currentAlgebra R L) :
    residueProductPairing S (S ⊗[R] L) (Φ.baseChange S) (baseChangeHom R S L (1 ⊗ₜ u))
        (baseChangeHom R S L (1 ⊗ₜ v)) =
      algebraMap R S (residueProductPairing R L Φ u v) := by
  rw [residueProductPairing_baseChange, cancelBaseChange_baseChangeHom_one_tmul,
    cancelBaseChange_baseChangeHom_one_tmul, LinearMap.BilinForm.baseChange_rTensor_rTensor,
    coeff_mapAlgHom, residueProductPairing_apply_eq_coeff_baseChange, Algebra.ofId_apply]

/-- **The residue pairing commutes with coefficient extension**: the residue pairing of the
extended form `S ⊗ Φ` on extended currents is the extension of the residue pairing of `Φ`. -/
theorem residuePairing_baseChangeHom (Φ : LinearMap.BilinForm R L)
    (u v : S ⊗[R] currentAlgebra R L) :
    residuePairing S (S ⊗[R] L) (Φ.baseChange S) (baseChangeHom R S L u) (baseChangeHom R S L v) =
      (residuePairing R L Φ).baseChange S u v := by
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
  | tmul s u =>
  induction v using TensorProduct.inductionOn with
  | add v v' hv hv' => simp only [map_add, hv, hv']
  | tmul t v =>
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' => simp only [tmul_add, map_add, LinearMap.add_apply, hu, hu']
  | tmul f x =>
  induction v using TensorProduct.inductionOn with
  | add v v' hv hv' => simp only [tmul_add, map_add, hv, hv']
  | tmul g y =>
    simp [← LaurentSeries.map_residuePairing, Algebra.smul_def (R := R)]
    ring

end TauCeti.CurrentAlgebra
