/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Descent
public import TauCeti.CategoryTheory.Aut.Basic
public import TauCeti.FieldTheory.Galois.Algebra.Form
import Mathlib.RingTheory.Finiteness.Descent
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

Affine groups are represented by their coordinate Hopf algebras. So a form is given by an
isomorphism `e` from `L ⊗[k] H₁` to `L ⊗[k] H`, and its cocycle has the value `e ∘ σ(e)⁻¹` in the
group `Aut` of automorphisms of the Hopf algebra `L ⊗[k] H`, whose product is the composition of
maps of Hopf algebras. This group has the topology of pointwise convergence, which is discrete if
`G` is of finite type.

## Main definitions

* `TauCeti.CommHopfAlgCat.autMulDistribMulAction` and `TauCeti.CommHopfAlgCat.autTopology`: the
  action of the scalar automorphisms on the automorphism group of a scalar extension, and its
  topology. These are scoped instances.
* `TauCeti.CommHopfAlgCat.formCocycle`: the cocycle of a form.

## Main results

* `TauCeti.CommHopfAlgCat.exists_formCocycle_eq`: every cocycle is the cocycle of a form.
* `TauCeti.CommHopfAlgCat.exists_mapIso_eq_of_formCocycle_eq`: two forms with the same cocycle are
  isomorphic over `k`, compatibly with the isomorphisms over `L`.
* `TauCeti.CommHopfAlgCat.mk_formCocycle_eq_iff`: two forms are isomorphic over `k` exactly when
  their cocycles are cohomologous.
* `TauCeti.CommHopfAlgCat.existsUnique_baseChangeHopfIdeal_eq_comapOfSurjective`: a closed subgroup
  of `G` that is preserved by the cocycle of a form gives a closed subgroup of the form over `k`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, III.1.
-/

public section

open CategoryTheory
open scoped TensorProduct AlgEquiv

namespace TauCeti.CommHopfAlgCat

open _root_.CommHopfAlgCat (ofHom hom_ofHom autToAlgEquiv autToAlgEquiv_apply)

section Action

universe u v w

variable {k : Type u} {K : Type w} [CommRing k] [CommRing K] [Algebra k K]
  {H H' : _root_.CommHopfAlgCat.{v} k}

/-- Scalar conjugation preserves the relation that two morphisms compose to the identity. -/
theorem ofHom_scalarConj_comp_eq_id {f : baseChange (K := K) H ⟶ baseChange (K := K) H'}
    {g : baseChange (K := K) H' ⟶ baseChange (K := K) H} (h : f ≫ g = 𝟙 _) (σ : K ≃ₐ[k] K) :
    ofHom (f.hom.scalarConj σ) ≫ ofHom (g.hom.scalarConj σ) = 𝟙 _ := by
  rw [← _root_.CommHopfAlgCat.ofHom_comp, ← BialgHom.scalarConj_comp,
    ← _root_.CommHopfAlgCat.hom_comp, h, hom_id_eq_bialgHom_id, AlgEquiv.scalarConj_bialgHom_id]
  exact _root_.CommHopfAlgCat.ofHom_hom (𝟙 (baseChange (K := K) H))

/-- The scalar automorphisms act by conjugation on the automorphism group of the scalar extension of
an affine group. -/
noncomputable scoped instance autMulDistribMulAction :
    MulDistribMulAction (K ≃ₐ[k] K) (Aut (baseChange (K := K) H)) where
  smul σ a := .of
    { hom := ofHom (a.asIso.hom.hom.scalarConj σ)
      inv := ofHom (a.asIso.inv.hom.scalarConj σ)
      hom_inv_id := ofHom_scalarConj_comp_eq_id a.asIso.hom_inv_id σ
      inv_hom_id := ofHom_scalarConj_comp_eq_id a.asIso.inv_hom_id σ }
  one_smul _ := Aut.ext_asIso_hom <| congrArg ofHom (BialgHom.scalarConj_one _)
  mul_smul σ τ _ := Aut.ext_asIso_hom <| congrArg ofHom (BialgHom.scalarConj_mul σ τ _)
  smul_mul σ _ _ := Aut.ext_asIso_hom <| congrArg ofHom (BialgHom.scalarConj_comp σ _ _)
  smul_one σ := Aut.ext_asIso_hom <| congrArg ofHom (AlgEquiv.scalarConj_bialgHom_id σ)

/-- The coordinate map of `σ • a` is the scalar conjugate of the coordinate map of `a`. -/
@[simp]
theorem smul_aut_asIso_hom (σ : K ≃ₐ[k] K) (a : Aut (baseChange (K := K) H)) :
    (σ • a).asIso.hom = ofHom (a.asIso.hom.hom.scalarConj σ) :=
  (rfl)

/-- The map from automorphisms of the Hopf algebra to automorphisms of the algebra is equivariant
for the scalar automorphisms. -/
theorem autToAlgEquiv_smul (σ : K ≃ₐ[k] K) (a : Aut (baseChange (K := K) H)) :
    autToAlgEquiv (baseChange (K := K) H) (σ • a) =
      (σ • autToAlgEquiv (baseChange (K := K) H) a : K ⊗[k] H ≃ₐ[K] K ⊗[k] H) :=
  AlgEquiv.ext fun x ↦ by
    rw [autToAlgEquiv_apply, smul_aut_asIso_hom, hom_ofHom, BialgHom.scalarConj_apply,
      AlgEquiv.scalarConj_smul_apply, autToAlgEquiv_apply]

/-- The topology of pointwise convergence on the automorphism group of the scalar extension of an
affine group, for the discrete topology on its coordinate algebra. -/
noncomputable scoped instance autTopology : TopologicalSpace (Aut (baseChange (K := K) H)) :=
  .induced (autToAlgEquiv (baseChange (K := K) H))
    (inferInstanceAs (TopologicalSpace (K ⊗[k] H ≃ₐ[K] K ⊗[k] H)))

/-- The automorphism group of the Hopf algebra has the topology induced from the automorphism group
of the algebra. -/
theorem isEmbedding_autToAlgEquiv :
    Topology.IsEmbedding (Y := K ⊗[k] H ≃ₐ[K] K ⊗[k] H) (autToAlgEquiv (baseChange (K := K) H)) :=
  ⟨⟨rfl⟩, fun a b h ↦ Aut.ext_asIso_hom <| _root_.CommHopfAlgCat.hom_ext <| BialgHom.ext fun x ↦ by
    rw [← autToAlgEquiv_apply, h, autToAlgEquiv_apply]⟩

/-- A map to the automorphism group of a scalar extension is continuous if and only if its
evaluation at each element is locally constant. -/
theorem continuous_aut_iff_isLocallyConstant {X : Type*} [TopologicalSpace X]
    {c : X → Aut (baseChange (K := K) H)} :
    Continuous c ↔ ∀ x, IsLocallyConstant fun t ↦ (c t).asIso.hom.hom x :=
  isEmbedding_autToAlgEquiv.continuous_iff.trans <|
    AlgEquiv.continuous_scalarExtension_iff_isLocallyConstant.trans <|
      forall_congr' fun x ↦ iff_of_eq <| congrArg _ <| funext fun t ↦ autToAlgEquiv_apply _ (c t) x

/-- The automorphism group of a scalar extension is a topological group. -/
scoped instance isTopologicalGroup_aut : IsTopologicalGroup (Aut (baseChange (K := K) H)) :=
  isEmbedding_autToAlgEquiv.isInducing.isTopologicalGroup _

/-- The automorphism group of the scalar extension of an affine group of finite type is
discrete. -/
scoped instance discreteTopology_aut [Algebra.FiniteType k H] :
    DiscreteTopology (Aut (baseChange (K := K) H)) :=
  isEmbedding_autToAlgEquiv.discreteTopology

/-- A form of an affine group of finite type is of finite type. -/
theorem finiteType_of_iso_baseChange [Module.FaithfullyFlat k K] [Algebra.FiniteType k H]
    (e : baseChange (K := K) H' ≅ baseChange (K := K) H) : Algebra.FiniteType k H' := by
  have : Algebra.FiniteType K (K ⊗[k] H') :=
    .equiv (inferInstanceAs (Algebra.FiniteType K (K ⊗[k] H)))
      (_root_.CommHopfAlgCat.ofIso e.symm).toAlgEquiv
  exact .of_finiteType_tensorProduct_of_faithfullyFlat K

end Action

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {H H₁ H₂ : _root_.CommHopfAlgCat.{u} k}

section Cocycle

variable [Algebra.IsIntegral k L]

/-- **The cocycle of a form.** An isomorphism `ψ : G_L ≃ G₁_L`, with coordinate map
`e : L ⊗[k] H₁ ≅ L ⊗[k] H`, gives the cocycle `σ ↦ ψ⁻¹ ∘ σ(ψ)`. Its coordinate map is the composite
of `σ(e)⁻¹` and `e`. -/
noncomputable def formCocycle (e : baseChange (K := L) H₁ ≅ baseChange (K := L) H) :
    NonabelianH1.Cocycle Gal(L/k) (Aut (baseChange (K := L) H)) where
  toFun σ := .of
    { hom := ofHom (e.inv.hom.scalarConj σ) ≫ e.hom
      inv := e.inv ≫ ofHom (e.hom.hom.scalarConj σ)
      hom_inv_id := by
        rw [Category.assoc, e.hom_inv_id_assoc, ofHom_scalarConj_comp_eq_id e.inv_hom_id]
      inv_hom_id := by
        rw [Category.assoc, reassoc_of% ofHom_scalarConj_comp_eq_id e.hom_inv_id, e.inv_hom_id] }
  continuous_toFun := continuous_aut_iff_isLocallyConstant.2 fun x ↦ by
    have h := AlgEquiv.continuous_scalarExtension_iff_isLocallyConstant.1
      (_root_.CommHopfAlgCat.ofIso e.symm).toAlgEquiv.formCocycle.continuous x
    simp only [AlgEquiv.formCocycle_apply] at h
    simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply, hom_ofHom,
      BialgHom.scalarConj_apply]
    exact h
  map_mul' σ τ := Aut.ext_asIso_hom <| by
    rw [Aut.mul_asIso, Iso.trans_hom, smul_aut_asIso_hom]
    simp only [_root_.CommHopfAlgCat.hom_comp, hom_ofHom, BialgHom.scalarConj_comp,
      BialgHom.scalarConj_mul, _root_.CommHopfAlgCat.ofHom_comp, Category.assoc]
    rw [reassoc_of% ofHom_scalarConj_comp_eq_id e.hom_inv_id]

/-- The coordinate map of the cocycle of a form at `σ`. -/
@[simp]
theorem formCocycle_asIso_hom (e : baseChange (K := L) H₁ ≅ baseChange (K := L) H)
    (σ : Gal(L/k)) : (formCocycle e σ).asIso.hom = ofHom (e.inv.hom.scalarConj σ) ≫ e.hom :=
  (rfl)

/-- The inverse coordinate map of the cocycle of a form at `σ`. -/
@[simp]
theorem formCocycle_asIso_inv (e : baseChange (K := L) H₁ ≅ baseChange (K := L) H)
    (σ : Gal(L/k)) : (formCocycle e σ).asIso.inv = e.inv ≫ ofHom (e.hom.hom.scalarConj σ) :=
  (rfl)

/-- Changing the isomorphism of a form by an automorphism `a` of `G_L` changes the cocycle by the
gauge transformation of `a`. -/
theorem formCocycle_trans_asIso (e : baseChange (K := L) H₁ ≅ baseChange (K := L) H)
    (a : Aut (baseChange (K := L) H)) (σ : Gal(L/k)) :
    formCocycle (e ≪≫ a.asIso) σ = a * formCocycle e σ * (σ • a)⁻¹ := by
  rw [← smul_inv']
  refine Aut.ext_asIso_hom ?_
  simp only [formCocycle_asIso_hom, Aut.mul_asIso, Iso.trans_hom, Iso.trans_inv,
    smul_aut_asIso_hom, Aut.inv_asIso, Iso.symm_hom, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.scalarConj_comp, _root_.CommHopfAlgCat.ofHom_comp, Category.assoc]

/-- For two forms of `G`, the cocycle of the resulting isomorphism between them is the quotient of
their cocycles, transported to the second form. -/
theorem formCocycle_trans_symm (e : baseChange (K := L) H₁ ≅ baseChange (K := L) H)
    (f : baseChange (K := L) H₂ ≅ baseChange (K := L) H) (σ : Gal(L/k)) :
    formCocycle (e ≪≫ f.symm) σ = f.symm.conjAut (formCocycle e σ * (formCocycle f σ)⁻¹) := by
  refine Aut.ext_asIso_hom ?_
  rw [Iso.conjAut_apply]
  simp only [formCocycle_asIso_hom, formCocycle_asIso_inv, Aut.mul_asIso, Iso.trans_hom,
    Iso.trans_inv, Aut.inv_asIso, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq,
    _root_.CommHopfAlgCat.hom_comp, BialgHom.scalarConj_comp, _root_.CommHopfAlgCat.ofHom_comp,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- The cocycle of a form is trivial at `σ` exactly when the isomorphism is fixed by `σ`. -/
theorem formCocycle_apply_eq_one_iff {e : baseChange (K := L) H₁ ≅ baseChange (K := L) H}
    {σ : Gal(L/k)} : formCocycle e σ = 1 ↔ e.hom.hom.scalarConj σ = e.hom.hom := by
  rw [← inv_eq_one]
  constructor
  · intro h
    have h' := congrArg (fun a ↦ a.asIso.hom) h
    rw [Aut.inv_asIso, Iso.symm_hom, formCocycle_asIso_inv, Aut.one_asIso, Iso.refl_hom,
      Iso.inv_comp_eq, Category.comp_id] at h'
    exact congrArg _root_.CommHopfAlgCat.Hom.hom h'
  · intro h
    refine Aut.ext_asIso_hom ?_
    rw [Aut.inv_asIso, Iso.symm_hom, formCocycle_asIso_inv, h, _root_.CommHopfAlgCat.ofHom_hom,
      Iso.inv_hom_id, Aut.one_asIso, Iso.refl_hom]

/-- Changing a form by an isomorphism over `k` does not change its cocycle. -/
@[simp]
theorem formCocycle_mapIso_trans (i : H₁ ≅ H₂)
    (f : baseChange (K := L) H₂ ≅ baseChange (K := L) H) :
    formCocycle ((baseChangeFunctor (K := L)).mapIso i ≪≫ f) = formCocycle f :=
  NonabelianH1.Cocycle.ext fun σ ↦ Aut.ext_asIso_hom <| by
    rw [formCocycle_asIso_hom, formCocycle_asIso_hom, Iso.trans_inv, Iso.trans_hom,
      _root_.CommHopfAlgCat.hom_comp, BialgHom.scalarConj_comp, _root_.CommHopfAlgCat.ofHom_comp,
      Functor.mapIso_inv, baseChangeFunctor_map, hom_baseChangeMap, BialgHom.scalarConj_baseChange,
      ← hom_baseChangeMap, _root_.CommHopfAlgCat.ofHom_hom, Category.assoc,
      ← baseChangeFunctor_map, ← Functor.mapIso_inv, Iso.inv_hom_id_assoc]

end Cocycle

variable [IsGalois k L]

/-- Two forms with the same cocycle are isomorphic over `k`, by the isomorphism that the
isomorphisms over `L` determine. -/
theorem exists_mapIso_eq_of_formCocycle_eq
    {e : baseChange (K := L) H₁ ≅ baseChange (K := L) H}
    {f : baseChange (K := L) H₂ ≅ baseChange (K := L) H} (h : formCocycle e = formCocycle f) :
    ∃ i : H₁ ≅ H₂, (baseChangeFunctor (K := L)).mapIso i = e ≪≫ f.symm := by
  have h' (σ : Gal(L/k)) : (e ≪≫ f.symm).hom.hom.scalarConj σ = (e ≪≫ f.symm).hom.hom := by
    rw [← formCocycle_apply_eq_one_iff, formCocycle_trans_symm, h, mul_inv_cancel, map_one]
  exact ⟨galoisDescendIso _ h', Iso.ext (baseChangeMap_galoisDescendIso_hom _ h')⟩

/-- **Two forms of an affine group are isomorphic if and only if their cocycles are
cohomologous.** -/
theorem mk_formCocycle_eq_iff {e : baseChange (K := L) H₁ ≅ baseChange (K := L) H}
    {f : baseChange (K := L) H₂ ≅ baseChange (K := L) H} :
    NonabelianH1.mk (formCocycle e) = .mk (formCocycle f) ↔ Nonempty (H₁ ≅ H₂) := by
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

/-- **Every cocycle is the cocycle of a form**: a continuous cocycle of the Galois group in the
automorphisms of `G_L` twists `G` into an affine group over `k`. -/
theorem exists_formCocycle_eq (c : NonabelianH1.Cocycle Gal(L/k) (Aut (baseChange (K := L) H))) :
    ∃ (H₁ : _root_.CommHopfAlgCat.{u} k) (e : baseChange (K := L) H₁ ≅ baseChange (K := L) H),
      formCocycle e = c := by
  -- Twist the action on `L ⊗[k] H` by the underlying cocycle of algebra automorphisms.
  let a : NonabelianH1.Cocycle Gal(L/k) (L ⊗[k] H ≃ₐ[L] L ⊗[k] H) :=
    ⟨fun σ ↦ autToAlgEquiv (baseChange (K := L) H) (c σ),
      isEmbedding_autToAlgEquiv.continuous.comp c.continuous, fun σ τ ↦ by
        rw [c.apply_mul, map_mul, autToAlgEquiv_smul]⟩
  have haa (σ : Gal(L/k)) (x : L ⊗[k] H) : a σ x = (c σ).asIso.hom.hom x :=
    autToAlgEquiv_apply _ (c σ) x
  have ha : a.twistedAction.IsBialgebraAction :=
    ContinuousSemilinearAction.isBialgebraAction_iff.2 fun σ ↦
      ⟨((SemilinearAut.equivBialgEquiv.symm (_root_.CommHopfAlgCat.ofIso (c σ).asIso)).comp
        (SemilinearAut.standard H σ)).cast (one_mul _), fun x ↦ by
          rw [SemilinearAut.coe_cast, SemilinearAut.comp_apply, SemilinearAut.standard_apply,
            NonabelianH1.Cocycle.twistedAction_ρ_apply, haa]
          exact (SemilinearAut.equivBialgEquiv_symm_apply _ _).trans
            (_root_.CommHopfAlgCat.ofIso_apply _ _)⟩
  obtain ⟨B, _, _, e, he⟩ := galois_descent_hopfAlgebra k L _ _ ha
  refine ⟨.of k B, _root_.CommHopfAlgCat.isoMk e, NonabelianH1.Cocycle.ext fun σ ↦
    Aut.ext_asIso_hom <| _root_.CommHopfAlgCat.hom_ext <| BialgHom.ext fun x ↦ ?_⟩
  have h := he σ (e.symm (σ⁻¹ • x))
  rw [NonabelianH1.Cocycle.twistedAction_ρ_apply, BialgEquiv.apply_symm_apply,
    ScalarAut.smul_inv_smul_tensor, haa] at h
  rw [h, formCocycle_asIso_hom, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply, hom_ofHom,
    BialgHom.scalarConj_apply, _root_.CommHopfAlgCat.isoMk_hom, _root_.CommHopfAlgCat.isoMk_inv,
    hom_ofHom, hom_ofHom, BialgEquiv.coe_toBialgHom, BialgEquiv.coe_toBialgHom]

/-- **Closed subgroups of a form.** Let `I` cut out a closed subgroup of `G` over `k` whose base
change to `L` is preserved by the values of the cocycle of a form `G₁`. Then the corresponding
closed subgroup of `G₁_L` is defined over `k`, in a unique way. -/
theorem existsUnique_baseChangeHopfIdeal_eq_comapOfSurjective
    (e : baseChange (K := L) H₁ ≅ baseChange (K := L) H) (I : HopfIdeal k H)
    (hI : ∀ (σ : Gal(L/k)) (x : baseChange (K := L) H),
      (formCocycle e σ).asIso.hom.hom x ∈ baseChangeHopfIdeal (K := L) I ↔
        x ∈ baseChangeHopfIdeal (K := L) I) :
    ∃! J : HopfIdeal k H₁, baseChangeHopfIdeal (K := L) J =
      (baseChangeHopfIdeal (K := L) I).comapOfSurjective e.hom.hom
        (ConcreteCategory.bijective_of_isIso e.hom).2 := by
  refine (existsUnique_baseChangeHopfIdeal_eq_iff _).2 fun σ ↦ HopfIdeal.ext fun y ↦ ?_
  -- Membership is tested on `σ • z`, and `e (σ • z)` is the value of the cocycle at `σ • e z`.
  obtain ⟨z, rfl⟩ : ∃ z : L ⊗[k] H₁, σ • z = y := ⟨σ⁻¹ • y, ScalarAut.smul_inv_smul_tensor σ y⟩
  have hz : (formCocycle e σ).asIso.hom.hom (σ • (e.hom.hom z : L ⊗[k] H)) =
      e.hom.hom (σ • z : L ⊗[k] H₁) := by
    rw [formCocycle_asIso_hom, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply, hom_ofHom,
      BialgHom.scalarConj_apply, ScalarAut.inv_smul_smul_tensor]
    exact congrArg (fun w : L ⊗[k] H₁ ↦ e.hom.hom (σ • w)) (e.hom_inv_id_apply z)
  have hσ (J : _root_.CommHopfAlgCat.{u} k) (I' : HopfIdeal L (baseChange (K := L) J))
      (x : L ⊗[k] J) : σ • x ∈ mapBaseChangeHopfIdeal σ I' ↔ x ∈ I' := by
    rw [← ScalarAut.tensorProductMap_eq_smul]
    exact mem_mapBaseChangeHopfIdeal_map_iff σ I' x
  rw [hσ, HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_comapOfSurjective, ← hz, hI,
    ← hσ H (baseChangeHopfIdeal (K := L) I) (e.hom.hom z),
    mapBaseChangeHopfIdeal_baseChangeHopfIdeal]

end TauCeti.CommHopfAlgCat
