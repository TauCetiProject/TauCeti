/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import TauCeti.Algebra.Homology.ModuleCat.BaseChange.Canonical
public import TauCeti.LowDimTopology.Instanton.ReducedHomology
import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Flat base change of Frøyshov's reduced instanton homology

Reducible maps `(δ, δ', ν)` on a `ZMod 8`-graded complex `C` of `R`-modules extend along an
`R`-algebra `S` to reducible maps on the extension of scalars `S ⊗[R] C`: `δ` becomes the
`S`-linear functional `s ⊗ x ↦ δ(x) s`, `δ'(1)` becomes `1 ⊗ δ'(1)` and `ν` becomes `S ⊗ ν`.
This is how the integral counts of an integral homology sphere give the package over `ℤ[1/2]`,
over `ℚ` or over `ℂ`.

The comparison map `S ⊗[R] H(C) → H(S ⊗[R] C)`, `s ⊗ [x] ↦ [s ⊗ x]`, carries the maps `δⱼ` and the
classes `δ'ⱼ` of `C` to those of `S ⊗[R] C`, so it carries `S ⊗ B(I)` onto the reduced boundaries
of the extension for every `S`. The reduced cycles `Z(I) = ⋂ⱼ ker δⱼ` are an infinite intersection
of kernels, and flat base change in general commutes only with finite ones. When `ν²` on `Cᵢ` is
integral over `R`, for instance when `Cᵢ` is finitely generated, only finitely many `δⱼ` are needed
(`TauCeti.Instanton.ReducibleMaps.reducedCycles_eq_iInf_fin`), and then for flat `S` the
comparison identifies `S ⊗ Z(I)` with the reduced cycles of the extension. Since `S ⊗[R] -` is
right exact, the reduced homology of the extension in degree `i` is then `S ⊗[R] Îᵢ`, compatibly
with the point maps `u`. Localization is flat, so for a complex of finitely generated modules this
applies to `ℤ → ℤ[1/2]`: the reduced group of the localized counts is `ℤ[1/2] ⊗[ℤ]` the integral
reduced group, whose `2`-torsion is killed and whose odd torsion survives.

## Main definitions and results

* `TauCeti.Instanton.ReducibleMaps.baseChange`: the reducible maps on the extension of scalars,
  computed on pure tensors by `TauCeti.Instanton.ReducibleMaps.baseChange_δIter_apply`,
  `TauCeti.Instanton.ReducibleMaps.baseChange_δ'Iter`,
  `TauCeti.Instanton.ReducibleMaps.baseChange_ν_apply` and
  `TauCeti.Instanton.ReducibleMaps.baseChange_νSq_apply`; integrality of `ν²` passes to it
  (`TauCeti.Instanton.ReducibleMaps.isIntegral_baseChange_νSq`).
* `TauCeti.Instanton.ReducibleMaps.homologyδ_baseChange_comp_homologyBaseChange`,
  `TauCeti.Instanton.ReducibleMaps.homologyBaseChange_one_tmul_homologyδ'`: the comparison map
  carries `δⱼ` and `δ'ⱼ` to those of the extension.
* `TauCeti.Instanton.ReducibleMaps.reducedBoundaries_baseChange`: `B(I)` of the extension is the
  image of `S ⊗ B(I)`, for every `S`.
* `TauCeti.Instanton.ReducibleMaps.reducedCycles_baseChange`: `Z(I)` of the extension is the image
  of `S ⊗ Z(I)`, for flat `S` when `ν²` is integral.
* `TauCeti.Instanton.ReducibleMaps.reducedHomologyBaseChangeEquiv`: the isomorphism
  `S ⊗[R] Îᵢ ≃ Îᵢ(S ⊗[R] C)` under the same hypotheses, with
  `TauCeti.Instanton.ReducibleMaps.reducedPointMap_comp_reducedHomologyBaseChangeEquiv`.

## References

* K. A. Frøyshov, *Equivariant aspects of Yang–Mills Floer theory*, Topology 41 (2002),
  Section 2 and Definition 1, in the dual cohomological convention.
* C. Scaduto, *Instantons and odd Khovanov homology*, J. Topology 8 (2015), Sections 9.2–9.3.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex TensorProduct

namespace TauCeti.Instanton.ReducibleMaps

universe u v w

variable {R : Type u} [CommRing R] {C : ChainComplex (ModuleCat.{w} R) (ZMod 8)}
  (D : ReducibleMaps C) (S : Type v) [CommRing S] [Algebra R S]

/-! ### The reducible maps of the extension of scalars -/

variable (C) in
/-- `S ⊗[R] Cᵢ` as the term of degree `i` of the extension of scalars of `C`. -/
private def tensorX (i : ZMod 8) :
    S ⊗[R] C.X i ≃ₗ[S]
      (((ModuleCat.extendScalars.{u, v, w} (algebraMap R S)).mapHomologicalComplex _).obj C).X i :=
  (ModuleCat.extendScalarsAlgebraMapIso (C.X i)).toLinearEquiv.symm

private lemma tensorX_apply (i : ZMod 8) (y : S ⊗[R] C.X i) :
    tensorX C S i y = (ModuleCat.extendScalarsAlgebraMapIso (C.X i)).inv y :=
  (rfl)

/-- `S`-linear maps out of a term of the extension of scalars agree once they agree on the
elements `1 ⊗ x`. -/
private lemma ext_tensorX {i : ZMod 8} {N : Type*} [AddCommGroup N] [Module S N]
    {g₁ g₂ : (((ModuleCat.extendScalars.{u, v, w} (algebraMap R S)).mapHomologicalComplex _).obj
      C).X i →ₗ[S] N}
    (h : ∀ x : C.X i, g₁ (tensorX C S i (1 ⊗ₜ x)) = g₂ (tensorX C S i (1 ⊗ₜ x))) : g₁ = g₂ := by
  refine LinearMap.ext_on_range (ModuleCat.ExtendScalars.span_range_oneTmul _ (C.X i)) fun x ↦ ?_
  have hx := h x
  rw [tensorX_apply, ModuleCat.extendScalarsAlgebraMapIso_inv_tmul] at hx
  rw [ModuleCat.ExtendScalars.oneTmul_apply]
  exact hx

/-- The differential of the extension of scalars on a pure tensor. -/
private lemma d_tensorX (i j : ZMod 8) (s : S) (x : C.X i) :
    ((ModuleCat.extendScalars.{u, v, w} (algebraMap R S)).map (C.d i j)).hom
      (tensorX C S i (s ⊗ₜ x)) = tensorX C S j (s ⊗ₜ (C.d i j).hom x) :=
  ModuleCat.extendScalars_map_extendScalarsAlgebraMapIso_inv_tmul (C.d i j) s x

/-- The **extension of scalars** of reducible maps along an `R`-algebra `S`: the reducible maps on
the complex `S ⊗[R] C` given by `δ(s ⊗ x) = δ(x) s`, `δ'(1) = 1 ⊗ δ'(1)` and
`ν(s ⊗ x) = s ⊗ ν(x)`. -/
def baseChange :
    ReducibleMaps (((ModuleCat.extendScalars.{u, v, w} (algebraMap R S)).mapHomologicalComplex
      _).obj C) where
  δ i := Module.Dual.baseChange S (D.δ i) ∘ₗ (tensorX C S i).symm.toLinearMap
  δ' i := tensorX C S i (1 ⊗ₜ D.δ' i)
  ν i j := (tensorX C S j).toLinearMap ∘ₗ (D.ν i j).baseChange S ∘ₗ
    (tensorX C S i).symm.toLinearMap
  δ_eq_zero i hi := by simp [D.δ_eq_zero i hi]
  δ'_eq_zero i hi := by simp [D.δ'_eq_zero i hi]
  ν_eq_zero i j hij := by simp [D.ν_eq_zero i j hij]
  δ_comp_d i j := ext_tensorX S fun x ↦ by
    simp only [LinearMap.comp_apply, Functor.mapHomologicalComplex_obj_d]
    rw [d_tensorX]
    simp [show D.δ j ((C.d i j).hom x) = 0 from LinearMap.congr_fun (D.δ_comp_d i j) x]
  d_δ' i j := by
    simp only [Functor.mapHomologicalComplex_obj_d]
    rw [d_tensorX]
    simp [D.d_δ']
  comm i j := ext_tensorX S fun x ↦ by
    -- On `1 ⊗ x` the relation is `1 ⊗` the relation `d ν x = ν d x - 2 δ(x) δ'(1)` of `C`.
    have h := D.d_ν_apply (sub_add_cancel i 1) (rfl : j + 1 = j + 1) x
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      Functor.mapHomologicalComplex_obj_d, LinearMap.smul_apply, LinearMap.smulRight_apply,
      LinearMap.zero_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      LinearMap.baseChange_tmul]
    rw [d_tensorX, d_tensorX, h]
    simp only [LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul, tmul_sub, tmul_smul,
      Module.Dual.baseChange_apply_tmul, map_sub]
    rw [← algebraMap_smul S, map_smul, map_mul, map_ofNat, ← Algebra.algebraMap_eq_smul_one]
    module

private lemma baseChange_δIter_tensorX (k : ℕ) (i : ZMod 8) (s : S) (x : C.X i) :
    (D.baseChange S).δIter k i (tensorX C S i (s ⊗ₜ x)) = D.δIter k i x • s := by
  induction k generalizing i with
  | zero => simp [baseChange]
  | succ k ih =>
    rw [δIter_succ, LinearMap.comp_apply, δIter_succ, LinearMap.comp_apply, ← ih]
    simp [baseChange]

private lemma baseChange_δ'Iter_eq_tensorX (k : ℕ) (i : ZMod 8) :
    (D.baseChange S).δ'Iter k i = tensorX C S i (1 ⊗ₜ D.δ'Iter k i) := by
  induction k generalizing i with
  | zero => simp [baseChange]
  | succ k ih =>
    rw [δ'Iter_succ _ k (rfl : i + 4 = i + 4), δ'Iter_succ _ k (rfl : i + 4 = i + 4), ih]
    simp [baseChange]

-- Not `@[simp]`: `simp` first rewrites the type of the terms of the extended complex.
/-- The iterate `δ νᵏ` of the extension of scalars on a pure tensor: `δ νᵏ (s ⊗ x) = δ νᵏ(x) s`. -/
theorem baseChange_δIter_apply (k : ℕ) (i : ZMod 8) (s : S) (x : C.X i) :
    (D.baseChange S).δIter k i ((ModuleCat.extendScalarsAlgebraMapIso (C.X i)).inv (s ⊗ₜ x)) =
      D.δIter k i x • s := by
  rw [← tensorX_apply]
  exact D.baseChange_δIter_tensorX S k i s x

/-- The iterate `νᵏ δ'(1)` of the extension of scalars is `1 ⊗ νᵏ δ'(1)`. -/
@[simp]
theorem baseChange_δ'Iter (k : ℕ) (i : ZMod 8) :
    (D.baseChange S).δ'Iter k i =
      (ModuleCat.extendScalarsAlgebraMapIso (C.X i)).inv ((1 : S) ⊗ₜ D.δ'Iter k i) := by
  rw [← tensorX_apply]
  exact D.baseChange_δ'Iter_eq_tensorX S k i

-- Not `@[simp]`: `simp` first rewrites the type of the terms of the extended complex.
/-- `δ` of the extension of scalars on a pure tensor: `δ (s ⊗ x) = δ(x) s`. -/
theorem baseChange_δ_apply (i : ZMod 8) (s : S) (x : C.X i) :
    (D.baseChange S).δ i ((ModuleCat.extendScalarsAlgebraMapIso (C.X i)).inv (s ⊗ₜ x)) =
      D.δ i x • s := by
  simpa using D.baseChange_δIter_apply S 0 i s x

/-- `δ'(1)` of the extension of scalars is `1 ⊗ δ'(1)`. -/
@[simp]
theorem baseChange_δ' (i : ZMod 8) :
    (D.baseChange S).δ' i =
      (ModuleCat.extendScalarsAlgebraMapIso (C.X i)).inv ((1 : S) ⊗ₜ D.δ' i) := by
  simpa using D.baseChange_δ'Iter S 0 i

-- Not `@[simp]`: `simp` first rewrites the type of the terms of the extended complex.
/-- `ν` of the extension of scalars on a pure tensor: `ν (s ⊗ x) = s ⊗ ν(x)`. -/
theorem baseChange_ν_apply (i j : ZMod 8) (s : S) (x : C.X i) :
    (D.baseChange S).ν i j ((ModuleCat.extendScalarsAlgebraMapIso (C.X i)).inv (s ⊗ₜ x)) =
      (ModuleCat.extendScalarsAlgebraMapIso (C.X j)).inv (s ⊗ₜ D.ν i j x) := by
  rw [← tensorX_apply, ← tensorX_apply]
  simp [baseChange]

-- Not `@[simp]`: `simp` first rewrites the type of the terms of the extended complex.
/-- `ν²` of the extension of scalars on a pure tensor: `ν² (s ⊗ x) = s ⊗ ν²(x)`. -/
theorem baseChange_νSq_apply (i : ZMod 8) (s : S) (x : C.X i) :
    (D.baseChange S).νSq i ((ModuleCat.extendScalarsAlgebraMapIso (C.X i)).inv (s ⊗ₜ x)) =
      (ModuleCat.extendScalarsAlgebraMapIso (C.X i)).inv (s ⊗ₜ D.νSq i x) := by
  rw [νSq_apply, baseChange_ν_apply, baseChange_ν_apply, νSq_apply]

/-- `ν²` of the extension of scalars is the base change `S ⊗ ν²`, transported along
`S ⊗[R] Cᵢ ≃ (S ⊗[R] C)ᵢ`. -/
private lemma baseChange_νSq_eq_conjAlgEquiv (i : ZMod 8) :
    (D.baseChange S).νSq i = (tensorX C S i).conjAlgEquiv S ((D.νSq i).baseChange S) :=
  ext_tensorX S fun x ↦ by
    simp only [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]
    rw [tensorX_apply, tensorX_apply, baseChange_νSq_apply]

/-- **Integrality of `ν²` passes to the extension of scalars.** If `ν²` on `Cᵢ` is integral over
`R`, then `ν²` on `S ⊗[R] Cᵢ` is integral over `S`. -/
theorem isIntegral_baseChange_νSq {i : ZMod 8} (h : IsIntegral R (D.νSq i)) :
    IsIntegral S ((D.baseChange S).νSq i) := by
  rw [baseChange_νSq_eq_conjAlgEquiv]
  -- `S ⊗ -` is a ring map on endomorphisms over `algebraMap R S`; Mathlib has no `apply` lemma
  -- for `Module.End.baseChangeHom`, which is `LinearMap.baseChangeHom` bundled as an algebra map,
  -- so its value on `ν²` is `(ν²).baseChange S` by definition.
  exact (h.map_of_comp_eq (algebraMap R S) (Module.End.baseChangeHom R S (C.X i)).toRingHom
    (RingHom.ext fun r ↦ LinearMap.ext fun x ↦ by simp [Module.algebraMap_end_apply])).map
      ((tensorX C S i).conjAlgEquiv S)

/-! ### The comparison on homology -/

/-- **The comparison map carries `δⱼ` to `δⱼ`.** Composed with the comparison
`S ⊗[R] Hᵢ(C) → Hᵢ(S ⊗[R] C)`, the map `δⱼ` of the extension of scalars is the extension of
scalars `s ⊗ y ↦ δⱼ(y) s` of the map `δⱼ` of `C`. -/
theorem homologyδ_baseChange_comp_homologyBaseChange (k : ℕ) (i : ZMod 8) :
    (D.baseChange S).homologyδ k i ∘ₗ
        C.homologyBaseChange (ChainComplex.prev _ i) (ChainComplex.next _ i) S =
      Module.Dual.baseChange S (D.homologyδ k i) := by
  refine TensorProduct.AlgebraTensorModule.ext fun s x ↦ ?_
  obtain ⟨z, rfl⟩ := C.moduleCatKerHomologyClass_surjective (ChainComplex.next _ i) x
  rw [LinearMap.comp_apply, homologyBaseChange_tmul_moduleCatKerHomologyClass,
    homologyδ_moduleCatKerHomologyClass, Module.Dual.baseChange_apply_tmul,
    homologyδ_moduleCatKerHomologyClass]
  rw [extendScalarsTmulCycle_val]
  exact D.baseChange_δIter_apply S k i s z

/-- **The comparison map carries `δ'ⱼ` to `δ'ⱼ`.** The class `δ'ⱼ` of the extension of scalars is
the image of `1 ⊗ δ'ⱼ` under the comparison `S ⊗[R] Hᵢ(C) → Hᵢ(S ⊗[R] C)`. -/
theorem homologyBaseChange_one_tmul_homologyδ' (k : ℕ) (i : ZMod 8) :
    C.homologyBaseChange (ChainComplex.prev _ i) (ChainComplex.next _ i) S
        ((1 : S) ⊗ₜ D.homologyδ' k i) = (D.baseChange S).homologyδ' k i := by
  rw [homologyδ'_def, homologyBaseChange_tmul_moduleCatKerHomologyClass, homologyδ'_def]
  congr 1
  exact Subtype.ext ((C.extendScalarsTmulCycle_val S 1 _).trans (D.baseChange_δ'Iter S k i).symm)

/-- The comparison map carries `S ⊗ Z(I)` into the reduced cycles of the extension of scalars. -/
theorem homologyBaseChange_tmul_mem_reducedCycles {i : ZMod 8} (s : S) {x : C.homology i}
    (hx : x ∈ D.reducedCycles i) :
    C.homologyBaseChange (ChainComplex.prev _ i) (ChainComplex.next _ i) S (s ⊗ₜ x) ∈
      (D.baseChange S).reducedCycles i :=
  (D.baseChange S).mem_reducedCycles_iff.2 fun k ↦ by
    rw [← LinearMap.comp_apply, D.homologyδ_baseChange_comp_homologyBaseChange,
      Module.Dual.baseChange_apply_tmul, D.mem_reducedCycles_iff.1 hx k, zero_smul]

/-- **`B(I)` of the extension of scalars.** For every `R`-algebra `S`, the reduced boundaries of
the extension of scalars are the image of `S ⊗ B(I)` under the comparison
`S ⊗[R] Hᵢ(C) → Hᵢ(S ⊗[R] C)`. -/
theorem reducedBoundaries_baseChange (i : ZMod 8) :
    (D.baseChange S).reducedBoundaries i = ((D.reducedBoundaries i).baseChange S).map
      (C.homologyBaseChange (ChainComplex.prev _ i) (ChainComplex.next _ i) S) := by
  rw [reducedBoundaries_def, reducedBoundaries_def, Submodule.baseChange_span, Submodule.map_span,
    ← Set.range_comp, ← Set.range_comp]
  exact congrArg (fun f ↦ Submodule.span S (Set.range f))
    (funext fun k ↦ (D.homologyBaseChange_one_tmul_homologyδ' S k i).symm)

/-- **`Z(I)` of a flat extension of scalars.** If `S` is flat over `R` and `ν²` on `Cᵢ` is
integral over `R`, for instance when `Cᵢ` is finitely generated, the reduced cycles of the
extension of scalars are the image of `S ⊗ Z(I)` under the comparison
`S ⊗[R] Hᵢ(C) ≃ Hᵢ(S ⊗[R] C)`. -/
theorem reducedCycles_baseChange [Module.Flat R S] {i : ZMod 8} (h : IsIntegral R (D.νSq i)) :
    (D.baseChange S).reducedCycles i = ((D.reducedCycles i).baseChange S).map
      (C.homologyBaseChange (ChainComplex.prev _ i) (ChainComplex.next _ i) S) := by
  refine le_antisymm (fun y hy ↦ ?_) (Submodule.map_le_iff_le_comap.2 ?_)
  · -- By flatness `S ⊗ -` commutes with the finitely many kernels cutting out `Z(I)`.
    obtain ⟨t, rfl⟩ := (C.homologyBaseChange_bijective_of_flat (ChainComplex.prev _ i)
      (ChainComplex.next _ i) S).2 y
    refine Submodule.mem_map_of_mem ?_
    obtain ⟨p, hp, hpν⟩ := h
    rw [D.reducedCycles_eq_iInf_fin hp hpν, Submodule.baseChange_iInf_of_flat, Submodule.mem_iInf]
    intro j
    rw [← Module.Dual.ker_baseChange, LinearMap.mem_ker,
      ← D.homologyδ_baseChange_comp_homologyBaseChange S, LinearMap.comp_apply]
    exact (D.baseChange S).mem_reducedCycles_iff.1 hy j
  · exact Submodule.baseChange_le_iff_le_comap.2 fun x hx ↦
      D.homologyBaseChange_tmul_mem_reducedCycles S 1 hx

/-! ### The reduced homology of a flat extension of scalars -/

section Flat

variable [Module.Flat R S] {i : ZMod 8} (h : IsIntegral R (D.νSq i))

/-- `S ⊗ Z(I)` is the module of reduced cycles of the extension of scalars, by
`s ⊗ x ↦ [s ⊗ x]`: by flatness `S ⊗ Z(I)` is a submodule of `S ⊗ Hᵢ(C) ≃ Hᵢ(S ⊗[R] C)`. -/
private def reducedCyclesBaseChangeEquiv :
    S ⊗[R] D.reducedCycles i ≃ₗ[S] (D.baseChange S).reducedCycles i :=
  Submodule.toBaseChange.toLinearEquiv S (D.reducedCycles i) ≪≫ₗ
    Submodule.equivMapOfInjective _
      (C.homologyBaseChange_bijective_of_flat (ChainComplex.prev _ i) (ChainComplex.next _ i) S).1
      _ ≪≫ₗ
    LinearEquiv.ofEq _ _ (D.reducedCycles_baseChange S h).symm

private lemma coe_reducedCyclesBaseChangeEquiv_tmul (s : S) (z : D.reducedCycles i) :
    (↑(D.reducedCyclesBaseChangeEquiv S h (s ⊗ₜ z)) : _) =
      C.homologyBaseChange (ChainComplex.prev _ i) (ChainComplex.next _ i) S
        (s ⊗ₜ (z : C.homology i)) := by
  rw [reducedCyclesBaseChangeEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, Submodule.coe_equivMapOfInjective_apply,
    Submodule.toBaseChange.toLinearEquiv_apply, Submodule.coe_toBaseChange_tmul]

private lemma subtype_comp_reducedCyclesBaseChangeEquiv :
    ((D.baseChange S).reducedCycles i).subtype ∘ₗ
        (D.reducedCyclesBaseChangeEquiv S h).toLinearMap =
      C.homologyBaseChange (ChainComplex.prev _ i) (ChainComplex.next _ i) S ∘ₗ
        (D.reducedCycles i).subtype.baseChange S :=
  LinearMap.ext fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul s z =>
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul,
        Submodule.subtype_apply, LinearEquiv.coe_toLinearMap,
        coe_reducedCyclesBaseChangeEquiv_tmul, Submodule.subtype_apply]

/-- Under `S ⊗ Z(I) ≃ Z(I)(S ⊗[R] C)`, the image of `S ⊗ B(I)` is `B(I)` of the extension. -/
private lemma map_range_lTensor_reducedCyclesBaseChangeEquiv :
    (LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor S S
        (((D.reducedBoundaries i).comap (D.reducedCycles i).subtype).subtype.restrictScalars
          R))).map (D.reducedCyclesBaseChangeEquiv S h).toLinearMap =
      ((D.baseChange S).reducedBoundaries i).comap ((D.baseChange S).reducedCycles i).subtype := by
  apply Submodule.map_injective_of_injective
    (Submodule.injective_subtype ((D.baseChange S).reducedCycles i))
  -- Both sides are images under the comparison `S ⊗ Hᵢ(C) → Hᵢ(S ⊗[R] C)`: on the right of
  -- `S ⊗ B(I)`, by `reducedBoundaries_baseChange`; on the left of `S ⊗ (B(I) ∩ Z(I))`.
  rw [Submodule.map_comap_subtype, inf_eq_right.2
    ((D.baseChange S).reducedBoundaries_le_reducedCycles i), D.reducedBoundaries_baseChange,
    ← Submodule.map_comp, ← LinearMap.range_comp, D.subtype_comp_reducedCyclesBaseChangeEquiv S h]
  -- As `B(I) ≤ Z(I)`, `S ⊗ (B(I) ∩ Z(I))` has image `S ⊗ B(I)` in `S ⊗ Hᵢ(C)`.
  simp [TensorProduct.AlgebraTensorModule.lTensor_eq_baseChange, LinearMap.comp_assoc,
    ← LinearMap.baseChange_comp, LinearMap.range_comp, LinearMap.range_baseChange,
    Submodule.map_comap_subtype, D.reducedBoundaries_le_reducedCycles]

/-- **Flat base change of the reduced homology.** If `S` is flat over `R` and `ν²` on `Cᵢ` is
integral over `R`, for instance when `Cᵢ` is finitely generated, the reduced homology of the
extension of scalars in degree `i` is `S ⊗[R] Îᵢ`, by `s ⊗ [x] ↦ [s ⊗ x]`
(`TauCeti.Instanton.ReducibleMaps.reducedHomologyBaseChangeEquiv_tmul_mk`). -/
def reducedHomologyBaseChangeEquiv :
    S ⊗[R] D.reducedHomology i ≃ₗ[S] (D.baseChange S).reducedHomology i :=
  TensorProduct.AlgebraTensorModule.tensorQuotientEquiv S R S _ ≪≫ₗ
    Submodule.Quotient.equiv _ _ (D.reducedCyclesBaseChangeEquiv S h)
      (D.map_range_lTensor_reducedCyclesBaseChangeEquiv S h)

/-- `s ⊗ [x] ↦ [s ⊗ x]`: the isomorphism `S ⊗[R] Îᵢ ≃ Îᵢ(S ⊗[R] C)` is the comparison map on
classes. -/
@[simp]
theorem reducedHomologyBaseChangeEquiv_tmul_mk (s : S) (z : D.reducedCycles i) :
    D.reducedHomologyBaseChangeEquiv S h (s ⊗ₜ Submodule.Quotient.mk z) =
      Submodule.Quotient.mk
        ⟨C.homologyBaseChange (ChainComplex.prev _ i) (ChainComplex.next _ i) S
          (s ⊗ₜ (z : C.homology i)),
          D.homologyBaseChange_tmul_mem_reducedCycles S s z.property⟩ := by
  rw [reducedHomologyBaseChangeEquiv, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.tensorQuotientEquiv_apply_tmul,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  exact congrArg Submodule.Quotient.mk
    (Subtype.ext (D.coe_reducedCyclesBaseChangeEquiv_tmul S h s z))

/-- The isomorphism `S ⊗[R] Î ≃ Î(S ⊗[R] C)` carries `S ⊗ u` to the point map `u` of the extension
of scalars. -/
theorem reducedPointMap_comp_reducedHomologyBaseChangeEquiv
    (h' : IsIntegral R (D.νSq (i - 4))) :
    (D.baseChange S).reducedPointMap i ∘ₗ (D.reducedHomologyBaseChangeEquiv S h).toLinearMap =
      (D.reducedHomologyBaseChangeEquiv S h').toLinearMap ∘ₗ
        (D.reducedPointMap i).baseChange S := by
  ext x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s y =>
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨z, rfl⟩ := C.moduleCatKerHomologyClass_surjective (ChainComplex.next _ i) x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul,
      reducedHomologyBaseChangeEquiv_tmul_mk, reducedPointMap_mk,
      homologyBaseChange_tmul_moduleCatKerHomologyClass]
    -- Both sides are classes of the cycle `s ⊗ ν z`, as `baseChange_ν_apply` computes.
    congr 3
    refine Subtype.ext ?_
    simp only [extendScalarsTmulCycle_val]
    exact D.baseChange_ν_apply S i (i - 4) s z

end Flat

end TauCeti.Instanton.ReducibleMaps
