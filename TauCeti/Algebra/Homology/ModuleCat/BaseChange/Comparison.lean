/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.Homology.Embedding.MapExtend
public import TauCeti.Algebra.Homology.ModuleCat.Extend
public import TauCeti.Algebra.Homology.ModuleCat.BaseChange.Canonical
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Comparison of canonical homology base change maps

Bijectivity of canonical homology base change is preserved by extension by zero and by chain
maps that induce homology isomorphisms before and after scalar extension. A chain map from a
complex indexed by `ℤ` to the extension by zero of a complex indexed by `ℕ` that is a homology
isomorphism before and after scalar extension identifies the two base change maps
(`HomologicalComplex.exists_linearEquiv_comp_homologyBaseChange_eq`).
-/

public section

open CategoryTheory ComplexShape Module TensorProduct

noncomputable section

namespace HomologicalComplex

universe u v w

variable {R : Type u} [CommRing R] {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}

private lemma mapExtendIso_hom_f_extendScalarsTmul (K : HomologicalComplex (ModuleCat.{w} R) c)
    (e : c.Embedding c') {j : ι} {j' : ι'} (hj : e.f j = j')
    (S : Type v) [CommRing S] [Algebra R S] (s : S) (z : K.X j) :
    let F := ModuleCat.extendScalars (algebraMap R S)
    let L := (F.mapHomologicalComplex c).obj K
    (mapExtendIso F K e).hom.f j'
      ((ModuleCat.extendScalarsAlgebraMapIso (S := S) ((K.extend e).X j')).inv
        (s ⊗ₜ[R] (K.extendXIso e hj).inv z)) =
      (L.extendXIso e hj).inv ((ModuleCat.extendScalarsAlgebraMapIso (S := S) (K.X j)).inv
        (s ⊗ₜ[R] z)) := by
  let F := ModuleCat.extendScalars (algebraMap R S)
  dsimp only
  rw [mapExtendIso_hom_f F K e hj, ModuleCat.comp_apply]
  congr 1
  let g := (K.extendXIso e hj).hom
  let y := (K.extendXIso e hj).inv z
  have hy : g y = z := (K.extendXIso e hj).toLinearEquiv.apply_symm_apply z
  rw [ModuleCat.extendScalars_map_extendScalarsAlgebraMapIso_inv_tmul, hy]

/-- Extension by zero along an embedding preserves the canonical homology base change map. -/
theorem homologyBaseChange_extend (K : HomologicalComplex (ModuleCat.{w} R) c)
    (e : c.Embedding c') {j : ι} {j' : ι'} (hj : e.f j = j')
    {i k : ι} {i' k' : ι'} (hi : c.prev j = i) (hk : c.next j = k)
    (hi' : c'.prev j' = i') (hk' : c'.next j' = k')
    (S : Type v) [CommRing S] [Algebra R S] :
    (homologyMap (mapExtendIso (ModuleCat.extendScalars (algebraMap R S)) K e).hom j').hom ∘ₗ
        (K.extend e).homologyBaseChange hi' hk' S ∘ₗ
        (K.extendHomologyIso e hj).inv.hom.baseChange S =
      (extendHomologyIso (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
        c).obj K) e hj).inv.hom ∘ₗ
        K.homologyBaseChange hi hk S := by
  subst i k i' k'
  let F := ModuleCat.extendScalars (algebraMap R S)
  let L := (F.mapHomologicalComplex c).obj K
  let H := (L.extend e).homology j'
  let : Module R H := Module.restrictScalars R S H
  let : IsScalarTower R S H := IsScalarTower.restrictScalars R S H
  refine TensorProduct.AlgebraTensorModule.ext fun s x ↦ ?_
  obtain ⟨z, rfl⟩ := K.moduleCatKerHomologyClass_surjective rfl x
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul]
  let K' := K.extend e
  let ψ := (mapExtendIso F K e).hom
  -- Express the comparison on the chosen cycle representative in the two complexes.
  change homologyMap ψ j' (K'.homologyBaseChange rfl rfl S
      (s ⊗ₜ[R] (K.extendHomologyIso e hj).inv (K.moduleCatKerHomologyClass rfl z))) =
    (L.extendHomologyIso e hj).inv
      (K.homologyBaseChange rfl rfl S (s ⊗ₜ[R] K.moduleCatKerHomologyClass rfl z))
  rw [K.extendHomologyIso_inv_moduleCatKerHomologyClass e hj rfl rfl,
    K'.homologyBaseChange_tmul_moduleCatKerHomologyClass rfl rfl,
    K.homologyBaseChange_tmul_moduleCatKerHomologyClass rfl rfl]
  rw [L.extendHomologyIso_inv_moduleCatKerHomologyClass e hj rfl rfl,
    homologyMap_moduleCatKerHomologyClass rfl]
  congr 1
  apply Subtype.ext
  simp only [extendScalarsTmulCycle_val, extendKerCycle_val]
  exact mapExtendIso_hom_f_extendScalarsTmul K e hj S s z.val

/-- Bijectivity of canonical homology base change is invariant under extension by zero. -/
theorem homologyBaseChange_bijective_extend_iff (K : HomologicalComplex (ModuleCat.{w} R) c)
    (e : c.Embedding c') {j : ι} {j' : ι'} (hj : e.f j = j')
    {i k : ι} {i' k' : ι'} (hi : c.prev j = i) (hk : c.next j = k)
    (hi' : c'.prev j' = i') (hk' : c'.next j' = k')
    (S : Type v) [CommRing S] [Algebra R S] :
    Function.Bijective ((K.extend e).homologyBaseChange hi' hk' S) ↔
    Function.Bijective (K.homologyBaseChange hi hk S) := by
  subst i k i' k'
  let F := ModuleCat.extendScalars (algebraMap R S)
  let e₁ := (K.extendHomologyIso e hj).toLinearEquiv.symm.baseChange R S _ _
  let e₂ := (homologyMapIso (mapExtendIso F K e) j').toLinearEquiv
  let e₃ := (extendHomologyIso ((F.mapHomologicalComplex c).obj K) e hj).toLinearEquiv.symm
  let f := (K.extend e).homologyBaseChange (rfl : c'.prev j' = c'.prev j')
    (rfl : c'.next j' = c'.next j') S
  let g := K.homologyBaseChange (rfl : c.prev j = c.prev j) (rfl : c.next j = c.next j) S
  have h : e₃.toLinearMap.comp g = (e₂.toLinearMap.comp f).comp e₁.toLinearMap :=
    (K.homologyBaseChange_extend e hj rfl rfl rfl rfl S).symm
  exact (e₂.bijective.of_comp_iff' f).symm.trans (LinearEquiv.bijective_iff_of_comp_eq e₁ e₃ h)

/-- A chain map inducing an isomorphism on homology before and after scalar extension transfers
bijectivity of the canonical base change comparison in that degree. -/
theorem homologyBaseChange_bijective_iff_of_quasiIsoAt
    {K L : HomologicalComplex (ModuleCat.{w} R) c} (φ : K ⟶ L)
    {i' i j : ι} (hi' : c.prev i = i') (hij : c.next i = j)
    (S : Type v) [CommRing S] [Algebra R S] [QuasiIsoAt φ i]
    [QuasiIsoAt (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).map φ) i] :
    Function.Bijective (K.homologyBaseChange hi' hij S) ↔
      Function.Bijective (L.homologyBaseChange hi' hij S) := by
  let F := (ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c
  let e := (asIso (homologyMap φ i)).toLinearEquiv
  let e' := (asIso (homologyMap (F.map φ) i)).toLinearEquiv
  exact (LinearEquiv.bijective_iff_of_comp_eq (e.baseChange R S _ _) e'
    (K.homologyBaseChange_naturality hi' hij φ S)).symm

/-- A chain map `χ` from a complex `P` indexed by `ℤ` to the extension by zero of a complex `K`
indexed by `ℕ`, inducing isomorphisms on homology in degree `n` before and after extension of
scalars to `S`, identifies the base change maps on the homology of `P` and `K` in degree `n`. -/
theorem exists_linearEquiv_comp_homologyBaseChange_eq
    {P : CochainComplex (ModuleCat.{w} R) ℤ} {K : CochainComplex (ModuleCat.{w} R) ℕ}
    (χ : P ⟶ K.extend embeddingUpNat) (n : ℕ) [QuasiIsoAt χ (n : ℤ)]
    (S : Type v) [CommRing S] [Algebra R S]
    [QuasiIsoAt (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (.up ℤ)).map χ) (n : ℤ)] :
    ∃ e : (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex _).obj P).homology
        (n : ℤ) ≃ₗ[S]
        (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex _).obj K).homology n,
      e.toLinearMap ∘ₗ P.homologyBaseChange (CochainComplex.prev ℤ (n : ℤ))
          (CochainComplex.next ℤ (n : ℤ)) S =
        K.homologyBaseChange (rfl : (ComplexShape.up ℕ).prev n = _) (CochainComplex.next ℕ n) S ∘ₗ
          ((asIso (homologyMap χ (n : ℤ)) ≪≫
            K.extendHomologyIso embeddingUpNat (embeddingUpNat_f n)).toLinearEquiv.baseChange
              R S _ _).toLinearMap := by
  let F := ModuleCat.extendScalars (algebraMap R S)
  let ι := K.extendHomologyIso embeddingUpNat (embeddingUpNat_f n)
  let ι' := extendHomologyIso ((F.mapHomologicalComplex _).obj K) embeddingUpNat
    (embeddingUpNat_f n)
  let A := homologyMapIso (mapExtendIso F K embeddingUpNat) (n : ℤ)
  let χ' := asIso (homologyMap ((F.mapHomologicalComplex _).map χ) (n : ℤ))
  refine ⟨(χ' ≪≫ A ≪≫ ι').toLinearEquiv, LinearMap.ext_one_tmul fun x ↦ ?_⟩
  -- Combine naturality for `χ` with compatibility of base change and extension by zero.
  have h₁ := LinearMap.congr_fun (P.homologyBaseChange_naturality
    (CochainComplex.prev ℤ (n : ℤ)) (CochainComplex.next ℤ (n : ℤ)) χ S) (1 ⊗ₜ x)
  have h₂ := LinearMap.congr_fun (K.homologyBaseChange_extend embeddingUpNat (embeddingUpNat_f n)
    rfl (CochainComplex.next ℕ n) (CochainComplex.prev ℤ (n : ℤ))
    (CochainComplex.next ℤ (n : ℤ)) S)
    (1 ⊗ₜ ι.hom (homologyMap χ (n : ℤ) x))
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul] at h₁ h₂
  have h₃ : ι.inv (ι.hom (homologyMap χ (n : ℤ) x)) = homologyMap χ (n : ℤ) x :=
    ι.toLinearEquiv.symm_apply_apply _
  replace h₂ := congrArg ι'.hom
    ((congrArg (fun y ↦ A.hom ((K.extend embeddingUpNat).homologyBaseChange _ _ S (1 ⊗ₜ y)))
      h₃.symm).trans h₂)
  exact (congrArg (fun y ↦ ι'.hom (A.hom y)) h₁).trans
    (h₂.trans (ι'.toLinearEquiv.apply_symm_apply _))

end HomologicalComplex
