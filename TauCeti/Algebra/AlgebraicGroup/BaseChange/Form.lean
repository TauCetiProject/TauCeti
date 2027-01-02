/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Descent
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgEquiv
public import TauCeti.FieldTheory.Galois.Algebra.Form
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange.Topology
import TauCeti.Algebra.HopfAlgebra.GaloisDescent

/-!
# Forms of affine groups and nonabelian cohomology

Let `G` be an affine group over a field `k` and let `L / k` be a Galois extension, possibly of
infinite degree. A *form* of `G` split by `L` is an affine group `G₁` over `k` with an isomorphism
`G₁_L ≃ G_L`. The Galois group acts on the automorphisms of `G_L`, and an isomorphism
`ψ : G_L ≃ G₁_L` gives the cocycle `σ ↦ ψ⁻¹ ∘ σ(ψ)` in the automorphisms of `G_L`. This file proves
that every continuous cocycle comes from a form, and that two forms are isomorphic over `k` exactly
when their cocycles are cohomologous. For algebras without comultiplication this is
`TauCeti.AlgebraForm.equivNonabelianH1`.

Affine groups are represented by their coordinate Hopf algebras `H` and `H₁`. An automorphism `φ` of
`G_L` is represented by the pullback of functions along `φ⁻¹`, which is an element of the group
`Aut` of automorphisms of the Hopf algebra `L ⊗[k] H`. The product in `Aut` is the composition of
maps of Hopf algebras, so this preserves products. The isomorphism `ψ` is represented by its
coordinate map `e` from `L ⊗[k] H₁` to `L ⊗[k] H`, the pullback along `ψ`. So the value
`ψ⁻¹ ∘ σ(ψ)` of the cocycle is represented by the pullback along `σ(ψ)⁻¹ ∘ ψ`, which is
`e ∘ σ(e)⁻¹`. The group `Aut` has the topology of pointwise convergence
(`TauCeti.CommHopfAlgCat.autTopology`), which is discrete if `G` is of finite type.

## Main definitions

* `CategoryTheory.Iso.formCocycle`: the cocycle of a form.
* `TauCeti.HopfIdeal.twist`: the closed subgroup of a form over `k` which comes from a closed
  subgroup of `G` that the cocycle preserves, characterized by `TauCeti.HopfIdeal.mem_twist_iff`
  and `TauCeti.HopfIdeal.eq_twist_iff`.

## Main results

* `TauCeti.NonabelianH1.Cocycle.exists_formCocycle_eq`: every cocycle is the cocycle of a form.
* `CategoryTheory.Iso.exists_mapIso_eq_of_formCocycle_eq`: two forms with the same cocycle are
  isomorphic over `k`, compatibly with the isomorphisms over `L`.
* `CategoryTheory.Iso.mk_formCocycle_eq_iff`: two forms are isomorphic over `k` exactly when their
  cocycles are cohomologous.
* `CategoryTheory.Iso.existsUnique_baseChangeHopfIdeal_eq_comapOfSurjective`: a closed subgroup of
  `G` that is preserved by the cocycle of a form gives a closed subgroup of the form over `k`.
* `TauCeti.CommHopfAlgCat.exists_formCocycle_eq_baseChangeAction`: an action of the Galois group on
  `G` by automorphisms over `k` is the cocycle of a form, under a continuity condition.
  `TauCeti.FiniteTypeCommHopfAlgCat.exists_formCocycle_eq_baseChangeAction` is the case of a group
  of finite type and an action with open kernel, and
  `TauCeti.FiniteTypeCommHopfAlgCat.exists_formCocycle_toAlgEquiv_eq_baseChangeAction` its case for
  the absolute Galois group of a perfect field.
* `TauCeti.CommHopfAlgCat.inv_hom_one_tmul_eq_smul`: the Galois action on the functions on this
  form which come from functions on `G` over `k`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, III.1.
-/

public section

open CategoryTheory TauCeti TauCeti.CommHopfAlgCat
open scoped TensorProduct AlgEquiv

open CommHopfAlgCat (ofHom hom_ofHom)

universe u v w

variable {k : Type u} {L : Type w} [Field k] [Field L] [Algebra k L]
  {H H₁ H₂ : CommHopfAlgCat.{v} k}

namespace CategoryTheory.Iso

section Cocycle

variable [Algebra.IsIntegral k L]

/-- The cocycle of the underlying isomorphism of algebras takes values in the automorphisms of the
Hopf algebra: its value at `σ` is given by the composite of `σ(e)⁻¹` and `e`. -/
private theorem exists_autToAlgEquivHom_eq_formCocycle
    (e : baseChange (K := L) H₁ ≅ baseChange (K := L) H) (σ : Gal(L/k)) :
    ∃ a : Aut (baseChange (K := L) H),
      a.asIso.hom = ofHom (e.inv.hom.scalarConj σ) ≫ e.hom ∧ autToAlgEquivHom L H a =
        ((CommHopfAlgCat.ofIso e.symm).toAlgEquiv : L ⊗[k] H ≃ₐ[L] L ⊗[k] H₁).formCocycle σ := by
  let a : Aut (baseChange (K := L) H) := .of
    { hom := ofHom (e.inv.hom.scalarConj σ) ≫ e.hom
      inv := e.inv ≫ ofHom (e.hom.hom.scalarConj σ)
      hom_inv_id := by
        rw [Category.assoc, e.hom_inv_id_assoc, ofHom_scalarConj_comp_eq_id e.inv_hom_id]
      inv_hom_id := by
        rw [Category.assoc, reassoc_of% ofHom_scalarConj_comp_eq_id e.hom_inv_id, e.inv_hom_id] }
  refine ⟨a, rfl, AlgEquiv.ext fun x ↦ ?_⟩
  rw [autToAlgEquivHom_apply, CommHopfAlgCat.hom_comp, BialgHom.comp_apply, hom_ofHom,
    BialgHom.scalarConj_apply, AlgEquiv.formCocycle_apply]
  exact ((CommHopfAlgCat.ofIso_symm_apply e.symm _).trans <|
    congrArg (fun w : L ⊗[k] H₁ ↦ e.hom.hom (σ • w)) (CommHopfAlgCat.ofIso_apply e.symm _)).symm

/-- **The cocycle of a form.** An isomorphism `ψ : G_L ≃ G₁_L`, with coordinate map
`e : L ⊗[k] H₁ ≅ L ⊗[k] H`, gives the cocycle `σ ↦ ψ⁻¹ ∘ σ(ψ)`. Its value at `σ` is represented in
`Aut (L ⊗[k] H)` by the pullback along the inverse `σ(ψ)⁻¹ ∘ ψ`, which is the composite of
`σ(e)⁻¹` and `e`. -/
noncomputable def formCocycle (e : baseChange (K := L) H₁ ≅ baseChange (K := L) H) :
    NonabelianH1.Cocycle Gal(L/k) (Aut (baseChange (K := L) H)) :=
  .liftOfMemRange (autToAlgEquivHom L H) isEmbedding_autToAlgEquivHom
    AlgEquiv.autToAlgEquivHom_smul _ fun σ ↦
      (exists_autToAlgEquivHom_eq_formCocycle e σ).imp fun _ ↦ And.right

/-- The cocycle of a form lifts the cocycle of the underlying isomorphism of algebras. -/
theorem autToAlgEquivHom_formCocycle (e : baseChange (K := L) H₁ ≅ baseChange (K := L) H)
    (σ : Gal(L/k)) : autToAlgEquivHom L H (e.formCocycle σ) =
      ((CommHopfAlgCat.ofIso e.symm).toAlgEquiv : L ⊗[k] H ≃ₐ[L] L ⊗[k] H₁).formCocycle σ :=
  NonabelianH1.Cocycle.apply_liftOfMemRange ..

/-- The value at `σ` of the cocycle of a form is represented by the composite of `σ(e)⁻¹`
and `e`, the pullback along `σ(ψ)⁻¹ ∘ ψ`. -/
@[simp]
theorem formCocycle_asIso_hom (e : baseChange (K := L) H₁ ≅ baseChange (K := L) H)
    (σ : Gal(L/k)) :
    (e.formCocycle σ).asIso.hom = ofHom (e.inv.hom.scalarConj σ) ≫ e.hom := by
  obtain ⟨a, ha, h⟩ := exists_autToAlgEquivHom_eq_formCocycle e σ
  rw [← ha, isEmbedding_autToAlgEquivHom.injective <|
    h.trans (e.autToAlgEquivHom_formCocycle σ).symm]

/-- The coordinate map of the cocycle of a form at `σ` sends `x` to `e (σ • e⁻¹ (σ⁻¹ • x))`. -/
theorem formCocycle_asIso_hom_apply (e : baseChange (K := L) H₁ ≅ baseChange (K := L) H)
    (σ : Gal(L/k)) (x : L ⊗[k] H) :
    (e.formCocycle σ).asIso.hom.hom x =
      e.hom.hom (σ • (e.inv.hom (σ⁻¹ • x) : L ⊗[k] H₁) : L ⊗[k] H₁) := by
  rw [formCocycle_asIso_hom, CommHopfAlgCat.hom_comp, BialgHom.comp_apply, hom_ofHom,
    BialgHom.scalarConj_apply]

/-- The inverse of the value at `σ` of the cocycle of a form is represented by the composite of
`e⁻¹` and `σ(e)`, the pullback along `ψ⁻¹ ∘ σ(ψ)`. -/
@[simp]
theorem formCocycle_asIso_inv (e : baseChange (K := L) H₁ ≅ baseChange (K := L) H)
    (σ : Gal(L/k)) :
    (e.formCocycle σ).asIso.inv = e.inv ≫ ofHom (e.hom.hom.scalarConj σ) := by
  rw [← cancel_epi (e.formCocycle σ).asIso.hom, Iso.hom_inv_id, formCocycle_asIso_hom,
    Category.assoc, e.hom_inv_id_assoc, ofHom_scalarConj_comp_eq_id e.inv_hom_id]

/-- Changing the isomorphism of a form by an automorphism `a` of `G_L` changes the cocycle by the
gauge transformation of `a`. -/
theorem formCocycle_trans_asIso (e : baseChange (K := L) H₁ ≅ baseChange (K := L) H)
    (a : Aut (baseChange (K := L) H)) (σ : Gal(L/k)) :
    (e ≪≫ a.asIso).formCocycle σ = a * e.formCocycle σ * (σ • a)⁻¹ := by
  refine Aut.ext_asIso_hom ?_
  simp only [formCocycle_asIso_hom, Aut.mul_asIso, Iso.trans_hom, Iso.trans_inv,
    AlgEquiv.smul_aut_asIso_inv, Aut.inv_asIso, Iso.symm_hom, ofHom_scalarConj_comp, Category.assoc]

/-- For two forms of `G`, the cocycle of the resulting isomorphism between them is the quotient of
their cocycles, transported to the second form. -/
theorem formCocycle_trans_symm (e : baseChange (K := L) H₁ ≅ baseChange (K := L) H)
    (f : baseChange (K := L) H₂ ≅ baseChange (K := L) H) (σ : Gal(L/k)) :
    (e ≪≫ f.symm).formCocycle σ = f.symm.conjAut (e.formCocycle σ * (f.formCocycle σ)⁻¹) := by
  refine Aut.ext_asIso_hom ?_
  rw [Iso.conjAut_apply]
  simp only [formCocycle_asIso_hom, formCocycle_asIso_inv, Aut.mul_asIso, Iso.trans_hom,
    Iso.trans_inv, Aut.inv_asIso, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq,
    ofHom_scalarConj_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- The cocycle of a form is trivial at `σ` exactly when the isomorphism is fixed by `σ`. -/
theorem formCocycle_apply_eq_one_iff {e : baseChange (K := L) H₁ ≅ baseChange (K := L) H}
    {σ : Gal(L/k)} : e.formCocycle σ = 1 ↔ e.hom.hom.scalarConj σ = e.hom.hom := by
  rw [← inv_eq_one, Aut.ext_iff, Iso.ext_iff, Aut.inv_asIso, Iso.symm_hom, formCocycle_asIso_inv,
    Aut.one_asIso, Iso.refl_hom, Iso.inv_comp_eq, Category.comp_id, CommHopfAlgCat.hom_ext_iff,
    hom_ofHom]

/-- The identity gives the trivial cocycle. -/
@[simp]
theorem formCocycle_refl : (Iso.refl (baseChange (K := L) H)).formCocycle = 1 :=
  NonabelianH1.Cocycle.ext fun σ ↦ formCocycle_apply_eq_one_iff.2 <| by
    rw [Iso.refl_hom, hom_id_eq_bialgHom_id, AlgEquiv.scalarConj_bialgHom_id]

/-- Changing a form by an isomorphism over `k` does not change its cocycle. -/
@[simp]
theorem formCocycle_mapIso_trans (i : H₁ ≅ H₂)
    (f : baseChange (K := L) H₂ ≅ baseChange (K := L) H) :
    ((baseChangeFunctor (K := L)).mapIso i ≪≫ f).formCocycle = f.formCocycle :=
  NonabelianH1.Cocycle.ext fun σ ↦ Aut.ext_asIso_hom <| by
    simp only [formCocycle_asIso_hom, Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv,
      Functor.mapIso_hom, ofHom_scalarConj_comp, ofHom_scalarConj_baseChangeMap, Category.assoc]
    rw [← baseChangeFunctor_map, Iso.inv_hom_id_map_assoc]

/-- An isomorphism over `k` gives the trivial cocycle. -/
@[simp]
theorem formCocycle_mapIso (i : H₁ ≅ H) :
    ((baseChangeFunctor (K := L)).mapIso i).formCocycle = 1 := by
  rw [← formCocycle_refl, ← formCocycle_mapIso_trans i, Iso.trans_refl]

end Cocycle

variable [IsGalois k L]

/-- Two forms with the same cocycle are isomorphic over `k`, by the isomorphism that the
isomorphisms over `L` determine. -/
theorem exists_mapIso_eq_of_formCocycle_eq
    {e : baseChange (K := L) H₁ ≅ baseChange (K := L) H}
    {f : baseChange (K := L) H₂ ≅ baseChange (K := L) H} (h : e.formCocycle = f.formCocycle) :
    ∃ i : H₁ ≅ H₂, (baseChangeFunctor (K := L)).mapIso i = e ≪≫ f.symm := by
  have h' (σ : Gal(L/k)) : (e ≪≫ f.symm).hom.hom.scalarConj σ = (e ≪≫ f.symm).hom.hom := by
    rw [← formCocycle_apply_eq_one_iff, formCocycle_trans_symm, h, mul_inv_cancel, map_one]
  exact ⟨galoisDescendIso _ h', Iso.ext (baseChangeMap_galoisDescendIso_hom _ h')⟩

/-- **Two forms of an affine group are isomorphic if and only if their cocycles are
cohomologous.** -/
theorem mk_formCocycle_eq_iff {e : baseChange (K := L) H₁ ≅ baseChange (K := L) H}
    {f : baseChange (K := L) H₂ ≅ baseChange (K := L) H} :
    NonabelianH1.mk e.formCocycle = .mk f.formCocycle ↔ Nonempty (H₁ ≅ H₂) := by
  rw [NonabelianH1.mk_eq_mk_iff]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨i, -⟩ := exists_mapIso_eq_of_formCocycle_eq (e := e ≪≫ (a⁻¹).asIso) (f := f) <|
      NonabelianH1.Cocycle.ext fun σ ↦ by rw [formCocycle_trans_asIso, ha, smul_inv', inv_inv]
    exact ⟨i⟩
  · rintro ⟨i⟩
    let a : Aut (baseChange (K := L) H) :=
      .of (e.symm ≪≫ (baseChangeFunctor (K := L)).mapIso i ≪≫ f)
    have ha : e ≪≫ a.asIso = (baseChangeFunctor (K := L)).mapIso i ≪≫ f :=
      Iso.self_symm_id_assoc _ _
    refine ⟨a⁻¹, fun σ ↦ ?_⟩
    rw [← formCocycle_mapIso_trans i f, ← ha, formCocycle_trans_asIso, inv_inv, smul_inv']

/-- **Closed subgroups of a form.** Let `I` cut out a closed subgroup of `G` over `k` whose base
change to `L` is mapped into itself by the values of the cocycle of a form `G₁`. Then the
corresponding closed subgroup of `G₁_L` is defined over `k`, in a unique way. -/
theorem existsUnique_baseChangeHopfIdeal_eq_comapOfSurjective
    (e : baseChange (K := L) H₁ ≅ baseChange (K := L) H) (I : HopfIdeal k H)
    (hI : ∀ (σ : Gal(L/k)), ∀ x ∈ baseChangeHopfIdeal (K := L) I,
      (e.formCocycle σ).asIso.hom.hom x ∈ baseChangeHopfIdeal (K := L) I) :
    ∃! J : HopfIdeal k H₁, baseChangeHopfIdeal (K := L) J =
      (baseChangeHopfIdeal (K := L) I).comapOfSurjective e.hom.hom
        (ConcreteCategory.bijective_of_isIso e.hom).2 := by
  have hσ (σ : Gal(L/k)) (J : CommHopfAlgCat.{v} k) (I' : HopfIdeal L (baseChange (K := L) J))
      (x : L ⊗[k] J) : σ • x ∈ mapScalarsHopfIdeal (σ : L →ₐ[k] L) I' ↔ x ∈ I' := by
    rw [← ScalarAut.algebraTensorProductMap_eq_smul]
    exact map_mem_mapScalarsHopfIdeal_iff (.of_bijective σ.bijective)
  -- The preimage of `I` is stable under `σ`, as `e (σ • z)` is the value of the cocycle at
  -- `σ • e z`.
  have h (σ : Gal(L/k)) (z : L ⊗[k] H₁) (hz : e.hom.hom z ∈ baseChangeHopfIdeal (K := L) I) :
      e.hom.hom (σ • z : L ⊗[k] H₁) ∈ baseChangeHopfIdeal (K := L) I := by
    have hI' := hI σ (σ • (e.hom.hom z : L ⊗[k] H)) <| by
      rwa [← mapScalarsHopfIdeal_baseChangeHopfIdeal (σ : L →ₐ[k] L) I, hσ]
    rw [formCocycle_asIso_hom_apply, ScalarAut.inv_smul_smul_tensor] at hI'
    exact congrArg (fun w : L ⊗[k] H₁ ↦ e.hom.hom (σ • w)) (e.hom_inv_id_apply z) ▸ hI'
  refine (existsUnique_baseChangeHopfIdeal_eq_iff _).2 fun σ ↦ HopfIdeal.ext fun y ↦ ?_
  obtain ⟨z, rfl⟩ : ∃ z : L ⊗[k] H₁, σ • z = y := ⟨σ⁻¹ • y, ScalarAut.smul_inv_smul_tensor σ y⟩
  rw [hσ, HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_comapOfSurjective]
  exact ⟨h σ z, fun hz ↦ ScalarAut.inv_smul_smul_tensor σ z ▸ h σ⁻¹ _ hz⟩

end CategoryTheory.Iso

namespace TauCeti.NonabelianH1.Cocycle

/-- **Every cocycle is the cocycle of a form**: a continuous cocycle of the Galois group in the
automorphisms of `G_L` twists `G` into an affine group over `k`. -/
theorem exists_formCocycle_eq [IsGalois k L] {H : CommHopfAlgCat.{max v w} k}
    (c : Cocycle Gal(L/k) (Aut (baseChange (K := L) H))) :
    ∃ (H₁ : CommHopfAlgCat.{max v w} k) (e : baseChange (K := L) H₁ ≅ baseChange (K := L) H),
      e.formCocycle = c := by
  -- Twist the action on `L ⊗[k] H` by the underlying cocycle of algebra automorphisms.
  let a := c.map (.id _) (autToAlgEquivHom L H) AlgEquiv.autToAlgEquivHom_smul
  have haa (σ : Gal(L/k)) (x : L ⊗[k] H) : a σ x = (c σ).asIso.hom.hom x :=
    (DFunLike.congr_fun (map_apply _ _ _ c σ) x).trans (autToAlgEquivHom_apply (c σ) x)
  have ha : a.twistedAction.IsBialgebraAction :=
    ContinuousSemilinearAction.isBialgebraAction_iff.2 fun σ ↦
      ⟨((SemilinearAut.equivBialgEquiv.symm (CommHopfAlgCat.ofIso (c σ).asIso)).comp
        (SemilinearAut.standard H σ)).cast (one_mul _), fun x ↦ by
          rw [SemilinearAut.coe_cast, SemilinearAut.comp_apply, SemilinearAut.standard_apply,
            twistedAction_ρ_apply, haa]
          exact (SemilinearAut.equivBialgEquiv_symm_apply _ _).trans
            (CommHopfAlgCat.ofIso_apply _ _)⟩
  obtain ⟨B, _, _, e, he⟩ := galois_descent_hopfAlgebra k L _ _ ha
  refine ⟨.of k B, CommHopfAlgCat.isoMk e, Cocycle.ext fun σ ↦
    Aut.ext_asIso_hom <| CommHopfAlgCat.hom_ext <| BialgHom.ext fun x ↦ ?_⟩
  have h := he σ (e.symm (σ⁻¹ • x))
  rw [twistedAction_ρ_apply, BialgEquiv.apply_symm_apply, ScalarAut.smul_inv_smul_tensor, haa] at h
  rw [Iso.formCocycle_asIso_hom_apply, h, CommHopfAlgCat.isoMk_hom, CommHopfAlgCat.isoMk_inv,
    hom_ofHom, hom_ofHom, BialgEquiv.coe_toBialgHom, BialgEquiv.coe_toBialgHom]

end TauCeti.NonabelianH1.Cocycle

namespace TauCeti.CommHopfAlgCat

/-- **The twist by an action over the ground field.** Let the Galois group act on an affine group
`G` over `k` through a homomorphism `ρ` to the automorphisms of `G` over `k`, and suppose that its
base change to `L` is continuous. For `G` of finite type this means that the kernel of `ρ` is open.
The Galois group fixes the base changes of automorphisms over `k`, so that the base change of `ρ` is
a cocycle, and it is the cocycle of a form of `G`. -/
theorem exists_formCocycle_eq_baseChangeAction [IsGalois k L] {H : CommHopfAlgCat.{max v w} k}
    {ρ : Gal(L/k) →* Aut H} (hρ : Continuous (baseChangeAction L ρ)) :
    ∃ (H₁ : CommHopfAlgCat.{max v w} k) (e : baseChange (K := L) H₁ ≅ baseChange (K := L) H),
      ∀ σ, e.formCocycle σ = baseChangeAction L ρ σ := by
  let c : NonabelianH1.Cocycle Gal(L/k) (Aut (baseChange (K := L) H)) :=
    ⟨baseChangeAction L ρ, hρ, fun σ τ ↦ by
      rw [map_mul, AlgEquiv.smul_baseChangeAction]⟩
  obtain ⟨H₁, e, he⟩ := c.exists_formCocycle_eq
  exact ⟨H₁, e, fun σ ↦ DFunLike.congr_fun he σ⟩

/-- **The twist of an affine group of finite type by an action over the ground field.** Let the
Galois group of `L / k` act on an affine group `G` of finite type by automorphisms over `k`, with
open kernel. This action is the cocycle of a form of `G`, which is of finite type. -/
theorem _root_.TauCeti.FiniteTypeCommHopfAlgCat.exists_formCocycle_eq_baseChangeAction
    {k L : Type u} [Field k] [Field L] [Algebra k L] [IsGalois k L]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {ρ : Gal(L/k) →* Aut H.obj}
    (hρ : IsOpen (ρ.ker : Set Gal(L/k))) :
    ∃ (H₁ : FiniteTypeCommHopfAlgCat.{u, u} k)
      (e : baseChange (K := L) H₁.obj ≅ baseChange (K := L) H.obj),
      ∀ σ, e.formCocycle σ = baseChangeAction L ρ σ := by
  obtain ⟨H₁, e, he⟩ := CommHopfAlgCat.exists_formCocycle_eq_baseChangeAction <|
    MonoidHom.continuous_of_isOpen_ker (baseChangeAction L ρ) (isOpen_ker_baseChangeAction _ hρ)
  have : Algebra.FiniteType k H₁ := e.finiteType_of_baseChange
  exact ⟨.of k H₁, e, he⟩

/-- **The twist of an affine group by an action of the absolute Galois group.** Let the absolute
Galois group of a perfect field `k` act on an affine group `G` of finite type by automorphisms over
`k`, with open kernel. This action is the cocycle of a form of `G`, which is of finite type. -/
theorem _root_.TauCeti.FiniteTypeCommHopfAlgCat.exists_formCocycle_toAlgEquiv_eq_baseChangeAction
    {k : Type u} [Field k] [PerfectField k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (ρ : Field.absoluteGaloisGroup k →* Aut H.obj)
    (hρ : IsOpen (ρ.ker : Set (Field.absoluteGaloisGroup k))) :
    ∃ (H₁ : FiniteTypeCommHopfAlgCat.{u, u} k)
      (e : baseChange (K := AlgebraicClosure k) H₁.obj ≅
        baseChange (K := AlgebraicClosure k) H.obj),
      ∀ σ, e.formCocycle (Field.absoluteGaloisGroup.toAlgEquiv σ) =
        baseChangeAction (AlgebraicClosure k) ρ σ := by
  let τ := Field.absoluteGaloisGroup.toAlgEquiv (k := k)
  -- The topology of the absolute Galois group is the Krull topology by definition.
  have hτ : Continuous τ.symm := continuous_id
  obtain ⟨H₁, e, he⟩ := FiniteTypeCommHopfAlgCat.exists_formCocycle_eq_baseChangeAction
    (L := AlgebraicClosure k) (ρ := ρ.comp τ.symm.toMonoidHom) (hρ.preimage hτ)
  exact ⟨H₁, e, fun σ ↦ (he (τ σ)).trans <| baseChangeAction_congr _ <| by simp⟩

/-- Let `G₁` be a form of `G` whose cocycle at `σ` is the base change of the automorphism `ρ θ` of
`G` over `k`. Then `σ` acts on the functions on `G₁` which come from functions `1 ⊗ h` on `G`
through `ρ θ`. -/
theorem inv_hom_one_tmul_eq_smul [Algebra.IsIntegral k L] {H₁ H : CommHopfAlgCat.{v} k}
    {Θ : Type*} [Monoid Θ] {ρ : Θ →* Aut H}
    {e : baseChange (K := L) H₁ ≅ baseChange (K := L) H} {σ : Gal(L/k)} {θ : Θ}
    (h : e.formCocycle σ = baseChangeAction L ρ θ) (x : H) :
    e.inv.hom (1 ⊗ₜ (ρ θ).asIso.hom.hom x) = σ • (e.inv.hom (1 ⊗ₜ x) : L ⊗[k] H₁) := by
  have hc := e.formCocycle_asIso_hom_apply σ (1 ⊗ₜ x)
  rw [h, baseChangeAction_asIso_hom, baseChangeMap_apply_tmul, ScalarAut.smul_tmul, map_one] at hc
  exact (congrArg e.inv.hom hc).trans (e.hom_inv_id_apply _)

/-- Let the cocycle of a form of `G` at `σ` be the base change of the automorphism `ρ θ` of `G` over
`k`. If `ρ θ` maps a closed subgroup of `G` into itself, then the cocycle at `σ` maps its base
change to `L` into itself. -/
theorem formCocycle_hom_mem_baseChangeHopfIdeal [Algebra.IsIntegral k L]
    {H₁ H : CommHopfAlgCat.{v} k} {Θ : Type*} [Monoid Θ] {ρ : Θ →* Aut H}
    {e : baseChange (K := L) H₁ ≅ baseChange (K := L) H} {σ : Gal(L/k)} {θ : Θ}
    (h : e.formCocycle σ = baseChangeAction L ρ θ) {I : HopfIdeal k H}
    (hI : ∀ x ∈ I, (ρ θ).asIso.hom.hom x ∈ I) {x : L ⊗[k] H}
    (hx : x ∈ baseChangeHopfIdeal (K := L) I) :
    (e.formCocycle σ).asIso.hom.hom x ∈ baseChangeHopfIdeal (K := L) I := by
  rw [h, baseChangeAction_asIso_hom]
  exact baseChangeMap_hom_mem_baseChangeHopfIdeal hI hx

end TauCeti.CommHopfAlgCat

namespace TauCeti.HopfIdeal

variable [IsGalois k L] {H₁ H : CommHopfAlgCat.{v} k} (I : HopfIdeal k H)
  (e : baseChange (K := L) H₁ ≅ baseChange (K := L) H)
  (hI : ∀ (σ : Gal(L/k)), ∀ x ∈ baseChangeHopfIdeal (K := L) I,
    (e.formCocycle σ).asIso.hom.hom x ∈ baseChangeHopfIdeal (K := L) I)

/-- **The twist of a closed subgroup.** Let `I` cut out a closed subgroup of `G` over `k` whose base
change to `L` is mapped into itself by the values of the cocycle of a form `G₁`. This is the closed
subgroup of `G₁` over `k` which corresponds to it over `L`
(`TauCeti.HopfIdeal.baseChangeHopfIdeal_twist`). -/
noncomputable def twist : HopfIdeal k H₁ :=
  (e.existsUnique_baseChangeHopfIdeal_eq_comapOfSurjective I hI).choose

/-- Over `L`, the twist of a closed subgroup corresponds to it under the isomorphism of the form
with `G`. -/
@[simp]
theorem baseChangeHopfIdeal_twist :
    baseChangeHopfIdeal (K := L) (I.twist e hI) =
      (baseChangeHopfIdeal (K := L) I).comapOfSurjective e.hom.hom
        (ConcreteCategory.bijective_of_isIso e.hom).2 :=
  (e.existsUnique_baseChangeHopfIdeal_eq_comapOfSurjective I hI).choose_spec.1

/-- A function vanishes on the twist of a closed subgroup exactly when the corresponding function on
`G` over `L` vanishes on the closed subgroup. -/
@[simp]
theorem mem_twist_iff {x : H₁} :
    x ∈ I.twist e hI ↔ e.hom.hom (1 ⊗ₜ x) ∈ baseChangeHopfIdeal (K := L) I := by
  rw [← one_tmul_mem_baseChangeHopfIdeal_iff (K := L), baseChangeHopfIdeal_twist,
    mem_comapOfSurjective]

/-- The twist of a closed subgroup is the only closed subgroup of the form over `k` which
corresponds to it over `L`. -/
theorem eq_twist_iff {J : HopfIdeal k H₁} :
    J = I.twist e hI ↔ baseChangeHopfIdeal (K := L) J =
      (baseChangeHopfIdeal (K := L) I).comapOfSurjective e.hom.hom
        (ConcreteCategory.bijective_of_isIso e.hom).2 :=
  ⟨fun h ↦ h ▸ I.baseChangeHopfIdeal_twist e hI,
    (e.existsUnique_baseChangeHopfIdeal_eq_comapOfSurjective I hI).choose_spec.2 J⟩

end TauCeti.HopfIdeal
