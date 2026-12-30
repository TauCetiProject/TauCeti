/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.Algebra.Homology.HomologicalComplex.Biprod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.LinearAlgebra.Dimension.Prod

/-!
# Biproducts of complexes of modules

A short complex `K ⟶ L₁ ⊞ L₂ ⟶ N` of homological complexes of modules whose maps are
`biprod.lift a₁ a₂` and `biprod.desc b₁ b₂` is short exact as soon as, in each degree and under
given identifications of the terms with modules, the linear maps `(a₁, a₂) : K → L₁ × L₂` and
`b₁ + b₂ : L₁ × L₂ → N` form a short exact sequence of modules
(`HomologicalComplex.moduleCat_shortExact_biprod`). Mayer–Vietoris sequences have this shape.

The comparison uses `ModuleCat.inl_comp_biprodIsoProd_hom` and
`ModuleCat.inr_comp_biprodIsoProd_hom` from `TauCeti.Algebra.Category.ModuleCat.Biproducts`:
under Mathlib's identification `ModuleCat.biprodIsoProd` of the biproduct of two modules with
their product, the biproduct inclusions are `LinearMap.inl` and `LinearMap.inr`. Along the same
identification, bases of `K.X i` and `L.X i` give the basis `HomologicalComplex.biprodXBasis` of
`(K ⊞ L).X i`, and bases of `K.homology i` and `L.homology i` give the basis
`HomologicalComplex.biprodHomologyBasis` of `(K ⊞ L).homology i`, made of their images under the
two biproduct inclusions; this is how a direct sum of based complexes is based on chains and on
homology. The terms of `K ⊞ L` are finitely generated, or projective, if those of `K` and `L` are.
For complexes of vector spaces with finite-dimensional terms, the ranks of the
differentials of `K ⊞ L` are the sums of those of `K` and `L`
(`HomologicalComplex.finrank_range_biprod_d`).

On elements, `biprod.lift` and `biprod.desc` act componentwise
(`HomologicalComplex.biprod_desc_f_apply`, `HomologicalComplex.biprod_lift_f_apply`), and an
element of a term of `K₁ ⊞ K₂` is the sum of the inclusions of its two components
(`HomologicalComplex.biprod_inl_fst_add_inr_snd_f_apply`); this is how elements of the middle
term of a Mayer–Vietoris sequence are handled.

Along `ModuleCat.biprodIsoProd`, exactness of a short complex of modules through a biproduct
`A ⊞ B`, with maps `biprod.lift f₁ f₂` into or `biprod.desc g₁ g₂` out of it, is exactness
(`Function.Exact`) of the pair map `f₁.hom.prod f₂.hom` into or the sum map
`g₁.hom.coprod g₂.hom` out of the product module `A × B`
(`CategoryTheory.ShortComplex.moduleCat_exact_biprod_lift_desc_iff`,
`CategoryTheory.ShortComplex.moduleCat_exact_biprod_lift_iff`,
`CategoryTheory.ShortComplex.moduleCat_exact_biprod_desc_iff`). This turns the homology sequences
of `TauCeti.Algebra.Homology.HomologySequenceBiprod`, such as the Mayer–Vietoris sequences, into
exact sequences of linear maps through `A × B`.

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Section 1.3.
-/

public section

open CategoryTheory Limits

universe u v

namespace CategoryTheory.ShortComplex

variable {R : Type u} [Ring R] {X A B Z Y : ModuleCat.{v} R}

/-- A short complex `X ⟶ A ⊞ B ⟶ Z` of modules with maps `biprod.lift f₁ f₂` and
`biprod.desc g₁ g₂` is exact if and only if the pair map `X → A × B` and the sum map
`A × B → Z` are exact. -/
lemma moduleCat_exact_biprod_lift_desc_iff {f₁ : X ⟶ A} {f₂ : X ⟶ B} {g₁ : A ⟶ Z}
    {g₂ : B ⟶ Z} (w : biprod.lift f₁ f₂ ≫ biprod.desc g₁ g₂ = 0) :
    (ShortComplex.mk _ _ w).Exact ↔
      Function.Exact (f₁.hom.prod f₂.hom) (g₁.hom.coprod g₂.hom) := by
  rw [ShortExact.moduleCat_exact_iff_function_exact]
  exact (Function.Exact.iff_of_ladder_linearEquiv (e₁ := LinearEquiv.refl R X)
    (e₂ := (ModuleCat.biprodIsoProd A B).toLinearEquiv) (e₃ := LinearEquiv.refl R Z)
    congr(ModuleCat.Hom.hom $(ModuleCat.biprod_lift_comp_biprodIsoProd_hom f₁ f₂)).symm
    congr(ModuleCat.Hom.hom $(ModuleCat.biprodIsoProd_hom_comp_ofHom_coprod g₁ g₂))).symm

/-- A short complex `Y ⟶ X ⟶ A ⊞ B` of modules whose second map is `biprod.lift f₁ f₂` is exact
if and only if its first map and the pair map `X → A × B` are exact. -/
lemma moduleCat_exact_biprod_lift_iff {δ : Y ⟶ X} {f₁ : X ⟶ A} {f₂ : X ⟶ B}
    (w : δ ≫ biprod.lift f₁ f₂ = 0) :
    (ShortComplex.mk _ _ w).Exact ↔ Function.Exact δ.hom (f₁.hom.prod f₂.hom) := by
  rw [ShortExact.moduleCat_exact_iff_function_exact]
  exact (Function.Exact.iff_of_ladder_linearEquiv (e₁ := LinearEquiv.refl R Y)
    (e₂ := LinearEquiv.refl R X) (e₃ := (ModuleCat.biprodIsoProd A B).toLinearEquiv) rfl
    congr(ModuleCat.Hom.hom $(ModuleCat.biprod_lift_comp_biprodIsoProd_hom f₁ f₂)).symm).symm

/-- A short complex `A ⊞ B ⟶ Z ⟶ Y` of modules whose first map is `biprod.desc g₁ g₂` is exact
if and only if the sum map `A × B → Z` and its second map are exact. -/
lemma moduleCat_exact_biprod_desc_iff {g₁ : A ⟶ Z} {g₂ : B ⟶ Z} {δ : Z ⟶ Y}
    (w : biprod.desc g₁ g₂ ≫ δ = 0) :
    (ShortComplex.mk _ _ w).Exact ↔ Function.Exact (g₁.hom.coprod g₂.hom) δ.hom := by
  rw [ShortExact.moduleCat_exact_iff_function_exact]
  exact (Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := (ModuleCat.biprodIsoProd A B).toLinearEquiv) (e₂ := LinearEquiv.refl R Z)
    (e₃ := LinearEquiv.refl R Y)
    congr(ModuleCat.Hom.hom $(ModuleCat.biprodIsoProd_hom_comp_ofHom_coprod g₁ g₂)) rfl).symm

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {K L₁ L₂ N : HomologicalComplex (ModuleCat.{v} R) c}
  {K' L₁' L₂' N' : ι → Type v} [∀ i, AddCommGroup (K' i)] [∀ i, Module R (K' i)]
  [∀ i, AddCommGroup (L₁' i)] [∀ i, Module R (L₁' i)] [∀ i, AddCommGroup (L₂' i)]
  [∀ i, Module R (L₂' i)] [∀ i, AddCommGroup (N' i)] [∀ i, Module R (N' i)]

/-- A short complex `K ⟶ L₁ ⊞ L₂ ⟶ N` of complexes of modules, with maps `biprod.lift a₁ a₂` and
`biprod.desc b₁ b₂`, is short exact when, in each degree and under identifications of the terms
with modules `K' i`, `L₁' i`, `L₂' i`, `N' i` carrying the components to linear maps `a₁' i`,
`a₂' i`, `b₁' i`, `b₂' i`, the pair map `(a₁' i).prod (a₂' i)` is injective, the sum map
`(b₁' i).coprod (b₂' i)` is surjective, and the two are exact. -/
theorem moduleCat_shortExact_biprod {a₁ : K ⟶ L₁} {a₂ : K ⟶ L₂} {b₁ : L₁ ⟶ N} {b₂ : L₂ ⟶ N}
    (w : biprod.lift a₁ a₂ ≫ biprod.desc b₁ b₂ = 0)
    (eK : ∀ i, K.X i ≅ ModuleCat.of R (K' i)) (eL₁ : ∀ i, L₁.X i ≅ ModuleCat.of R (L₁' i))
    (eL₂ : ∀ i, L₂.X i ≅ ModuleCat.of R (L₂' i)) (eN : ∀ i, N.X i ≅ ModuleCat.of R (N' i))
    (a₁' : ∀ i, K' i →ₗ[R] L₁' i) (a₂' : ∀ i, K' i →ₗ[R] L₂' i)
    (b₁' : ∀ i, L₁' i →ₗ[R] N' i) (b₂' : ∀ i, L₂' i →ₗ[R] N' i)
    (ha₁ : ∀ i, a₁.f i ≫ (eL₁ i).hom = (eK i).hom ≫ ModuleCat.ofHom (a₁' i))
    (ha₂ : ∀ i, a₂.f i ≫ (eL₂ i).hom = (eK i).hom ≫ ModuleCat.ofHom (a₂' i))
    (hb₁ : ∀ i, b₁.f i ≫ (eN i).hom = (eL₁ i).hom ≫ ModuleCat.ofHom (b₁' i))
    (hb₂ : ∀ i, b₂.f i ≫ (eN i).hom = (eL₂ i).hom ≫ ModuleCat.ofHom (b₂' i))
    (hexact : ∀ i, Function.Exact ((a₁' i).prod (a₂' i)) ((b₁' i).coprod (b₂' i)))
    (hinj : ∀ i, Function.Injective ((a₁' i).prod (a₂' i)))
    (hsurj : ∀ i, Function.Surjective ((b₁' i).coprod (b₂' i))) :
    (ShortComplex.mk (biprod.lift a₁ a₂) (biprod.desc b₁ b₂) w).ShortExact := by
  -- In each degree, transport the short exact sequence of modules along the identification of
  -- `(L₁ ⊞ L₂).X i` with the product module `L₁' i × L₂' i`.
  refine shortExact_of_degreewise_shortExact _ fun i ↦ ?_
  let e₂ := biprodXIso L₁ L₂ i ≪≫ biprod.mapIso (eL₁ i) (eL₂ i) ≪≫ ModuleCat.biprodIsoProd _ _
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk (eK i).symm e₂.symm (eN i).symm ?_ ?_)
    (ModuleCat.shortComplex_shortExact
      (ModuleCat.shortComplexOfCompEqZero _ _ (hexact i).linearMap_comp_eq_zero) (hexact i)
      (hinj i) (hsurj i))
  -- The two squares commute: compare components of the biproducts.
  · rw [← cancel_mono (biprodXIso L₁ L₂ i).hom]
    apply biprod.hom_ext
    · rw [← cancel_mono (eL₁ i).hom]
      ext x
      simp [e₂, ha₁, reassoc_of% ModuleCat.biprodIsoProd_inv_comp_fst]
    · rw [← cancel_mono (eL₂ i).hom]
      ext x
      simp [e₂, ha₂, reassoc_of% ModuleCat.biprodIsoProd_inv_comp_snd]
  · rw [← cancel_mono (eN i).hom]
    refine (cancel_epi (ModuleCat.biprodIsoProd (.of R (L₁' i)) (.of R (L₂' i))).hom).mp ?_
    apply biprod.hom_ext'
    · ext x
      simp [e₂, hb₁]
    · ext x
      simp [e₂, hb₂]

section Terms

variable (K) (L : HomologicalComplex (ModuleCat.{v} R) c) (i : ι)

/-- A term of the biproduct `K ⊞ L` is finitely generated if those of `K` and `L` are. -/
instance finite_X_biprod [Module.Finite R (K.X i)] [Module.Finite R (L.X i)] :
    Module.Finite R ((K ⊞ L).X i) :=
  .equiv (biprodXIso K L i ≪≫ ModuleCat.biprodIsoProd _ _).symm.toLinearEquiv

/-- A term of the biproduct `K ⊞ L` is projective if those of `K` and `L` are. -/
instance projective_X_biprod [Module.Projective R (K.X i)] [Module.Projective R (L.X i)] :
    Module.Projective R ((K ⊞ L).X i) :=
  .of_equiv (biprodXIso K L i ≪≫ ModuleCat.biprodIsoProd _ _).symm.toLinearEquiv

end Terms

section Basis

variable {L : HomologicalComplex (ModuleCat.{v} R) c} {i : ι} {κ σ : Type*}

/-- The basis of the term `(K ⊞ L).X i` of a biproduct of complexes of modules made of the images
of a basis `b` of `K.X i` under `biprod.inl`, followed by the images of a basis `b'` of `L.X i`
under `biprod.inr`. -/
noncomputable def biprodXBasis (b : Module.Basis κ R (K.X i)) (b' : Module.Basis σ R (L.X i)) :
    Module.Basis (κ ⊕ σ) R ((K ⊞ L).X i) :=
  (b.prod b').map (biprodXIso K L i ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv.symm

variable (K L i) in
/-- Under the identification `biprodXIso K L i ≪≫ ModuleCat.biprodIsoProd _ _` of `(K ⊞ L).X i`
with the product module `K.X i × L.X i`, the first biproduct inclusion is `LinearMap.inl`. -/
theorem inl_f_comp_biprodXIso_trans_biprodIsoProd_hom :
    (biprod.inl : K ⟶ K ⊞ L).f i ≫ (biprodXIso K L i ≪≫ ModuleCat.biprodIsoProd _ _).hom =
      ModuleCat.ofHom (LinearMap.inl R _ _) := by
  simp [← inl_biprodXIso_inv]

variable (K L i) in
/-- Under the identification `biprodXIso K L i ≪≫ ModuleCat.biprodIsoProd _ _` of `(K ⊞ L).X i`
with the product module `K.X i × L.X i`, the second biproduct inclusion is `LinearMap.inr`. -/
theorem inr_f_comp_biprodXIso_trans_biprodIsoProd_hom :
    (biprod.inr : L ⟶ K ⊞ L).f i ≫ (biprodXIso K L i ≪≫ ModuleCat.biprodIsoProd _ _).hom =
      ModuleCat.ofHom (LinearMap.inr R _ _) := by
  simp [← inr_biprodXIso_inv]

variable (b : Module.Basis κ R (K.X i)) (b' : Module.Basis σ R (L.X i))

@[simp]
theorem biprodXBasis_inl (k : κ) :
    biprodXBasis b b' (.inl k) = ((biprod.inl : K ⟶ K ⊞ L).f i).hom (b k) := by
  rw [biprodXBasis, Module.Basis.map_apply, LinearEquiv.symm_apply_eq, Iso.toLinearEquiv_apply,
    ← ModuleCat.comp_apply, inl_f_comp_biprodXIso_trans_biprodIsoProd_hom]
  simp

@[simp]
theorem biprodXBasis_inr (k : σ) :
    biprodXBasis b b' (.inr k) = ((biprod.inr : L ⟶ K ⊞ L).f i).hom (b' k) := by
  rw [biprodXBasis, Module.Basis.map_apply, LinearEquiv.symm_apply_eq, Iso.toLinearEquiv_apply,
    ← ModuleCat.comp_apply, inr_f_comp_biprodXIso_trans_biprodIsoProd_hom]
  simp

section HomologyBasis

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

/-- The basis of the homology `(K ⊞ L).homology i` of a biproduct of complexes of modules made of
the images of a basis `b` of `K.homology i` under `homologyMap biprod.inl i`, followed by the
images of a basis `b'` of `L.homology i` under `homologyMap biprod.inr i`. -/
noncomputable def biprodHomologyBasis (hb : Module.Basis κ R (K.homology i))
    (hb' : Module.Basis σ R (L.homology i)) :
    Module.Basis (κ ⊕ σ) R ((K ⊞ L).homology i) :=
  (hb.prod hb').map (homologyBiprodIso K L i ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv.symm

variable (K L i) in
/-- Under the identification `homologyBiprodIso K L i ≪≫ ModuleCat.biprodIsoProd _ _` of
`(K ⊞ L).homology i` with the product module `K.homology i × L.homology i`, the map induced on
homology by the first biproduct inclusion is `LinearMap.inl`. -/
theorem homologyMap_inl_comp_homologyBiprodIso_trans_biprodIsoProd_hom :
    homologyMap (biprod.inl : K ⟶ K ⊞ L) i ≫
        (homologyBiprodIso K L i ≪≫ ModuleCat.biprodIsoProd _ _).hom =
      ModuleCat.ofHom (LinearMap.inl R (K.homology i) (L.homology i)) := by
  have hinl : (biprod.inl : K.homology i ⟶ K.homology i ⊞ L.homology i) ≫
      (homologyBiprodIso K L i).inv = homologyMap (biprod.inl : K ⟶ K ⊞ L) i :=
    biprod.inl_desc _ _
  rw [Iso.trans_hom, ← hinl, Category.assoc, Iso.inv_hom_id_assoc,
    ModuleCat.inl_comp_biprodIsoProd_hom]

variable (K L i) in
/-- Under the identification `homologyBiprodIso K L i ≪≫ ModuleCat.biprodIsoProd _ _` of
`(K ⊞ L).homology i` with the product module `K.homology i × L.homology i`, the map induced on
homology by the second biproduct inclusion is `LinearMap.inr`. -/
theorem homologyMap_inr_comp_homologyBiprodIso_trans_biprodIsoProd_hom :
    homologyMap (biprod.inr : L ⟶ K ⊞ L) i ≫
        (homologyBiprodIso K L i ≪≫ ModuleCat.biprodIsoProd _ _).hom =
      ModuleCat.ofHom (LinearMap.inr R (K.homology i) (L.homology i)) := by
  have hinr : (biprod.inr : L.homology i ⟶ K.homology i ⊞ L.homology i) ≫
      (homologyBiprodIso K L i).inv = homologyMap (biprod.inr : L ⟶ K ⊞ L) i :=
    biprod.inr_desc _ _
  rw [Iso.trans_hom, ← hinr, Category.assoc, Iso.inv_hom_id_assoc,
    ModuleCat.inr_comp_biprodIsoProd_hom]

@[simp]
theorem biprodHomologyBasis_inl (hb : Module.Basis κ R (K.homology i))
    (hb' : Module.Basis σ R (L.homology i)) (k : κ) :
    biprodHomologyBasis hb hb' (.inl k) =
      (homologyMap (biprod.inl : K ⟶ K ⊞ L) i).hom (hb k) := by
  rw [biprodHomologyBasis, Module.Basis.map_apply, LinearEquiv.symm_apply_eq,
    Iso.toLinearEquiv_apply, ← ModuleCat.comp_apply,
    homologyMap_inl_comp_homologyBiprodIso_trans_biprodIsoProd_hom]
  simp

@[simp]
theorem biprodHomologyBasis_inr (hb : Module.Basis κ R (K.homology i))
    (hb' : Module.Basis σ R (L.homology i)) (k : σ) :
    biprodHomologyBasis hb hb' (.inr k) =
      (homologyMap (biprod.inr : L ⟶ K ⊞ L) i).hom (hb' k) := by
  rw [biprodHomologyBasis, Module.Basis.map_apply, LinearEquiv.symm_apply_eq,
    Iso.toLinearEquiv_apply, ← ModuleCat.comp_apply,
    homologyMap_inr_comp_homologyBiprodIso_trans_biprodIsoProd_hom]
  simp

end HomologyBasis

end Basis

/-! ### Ranks of the differentials of a biproduct -/

section Finrank

variable {F : Type*} [DivisionRing F] {K L : HomologicalComplex (ModuleCat.{v} F) c}

/-- The differentials of a biproduct of complexes of vector spaces have images of dimension the sum
of the dimensions of the images of the differentials of the two summands, when the terms of the
summands in the source degree are finite-dimensional. -/
theorem finrank_range_biprod_d (i j : ι) [Module.Finite F (K.X i)] [Module.Finite F (L.X i)] :
    Module.finrank F (LinearMap.range ((K ⊞ L).d i j).hom) =
      Module.finrank F (LinearMap.range (K.d i j).hom) +
        Module.finrank F (LinearMap.range (L.d i j).hom) := by
  let e (k : ι) := biprodXIso K L k ≪≫ ModuleCat.biprodIsoProd (K.X k) (L.X k)
  -- Read in the product modules, the differential of `K ⊞ L` is the product of the differentials.
  have hd : (K ⊞ L).d i j ≫ (e j).hom =
      (e i).hom ≫ ModuleCat.ofHom (LinearMap.prodMap (K.d i j).hom (L.d i j).hom) := by
    apply biprodX_ext_from
    · rw [reassoc_of% (biprod.inl : K ⟶ K ⊞ L).comm i j,
        inl_f_comp_biprodXIso_trans_biprodIsoProd_hom,
        reassoc_of% inl_f_comp_biprodXIso_trans_biprodIsoProd_hom]
      ext x <;> simp
    · rw [reassoc_of% (biprod.inr : L ⟶ K ⊞ L).comm i j,
        inr_f_comp_biprodXIso_trans_biprodIsoProd_hom,
        reassoc_of% inr_f_comp_biprodXIso_trans_biprodIsoProd_hom]
      ext x <;> simp
  have hrange : (LinearMap.range ((K ⊞ L).d i j).hom).map (e j).toLinearEquiv.toLinearMap =
      (LinearMap.range (K.d i j).hom).prod (LinearMap.range (L.d i j).hom) := by
    rw [← LinearMap.range_comp, ← LinearMap.range_prodMap,
      ← LinearMap.range_comp_of_range_eq_top _ (e i).toLinearEquiv.range]
    exact congrArg (fun f ↦ LinearMap.range (ModuleCat.Hom.hom f)) hd
  rw [← LinearEquiv.finrank_map_eq (e j).toLinearEquiv, hrange, Submodule.finrank_prod]

end Finrank

/-! ### Elements of biproducts of complexes of modules -/

section Elements

variable {K₁ K₂ : HomologicalComplex (ModuleCat.{v} R) c} (φ₁ : K₁ ⟶ K) (φ₂ : K₂ ⟶ K)
  (ψ₁ : K ⟶ K₁) (ψ₂ : K ⟶ K₂) (i : ι)

/-- `biprod.desc φ₁ φ₂` sends an element `x` of a term of `K₁ ⊞ K₂` to the sum of the images of
its two components. -/
theorem biprod_desc_f_apply (x : (K₁ ⊞ K₂).X i) :
    ((biprod.desc φ₁ φ₂).f i).hom x =
      (φ₁.f i).hom (((biprod.fst : K₁ ⊞ K₂ ⟶ K₁).f i).hom x) +
        (φ₂.f i).hom (((biprod.snd : K₁ ⊞ K₂ ⟶ K₂).f i).hom x) := by
  simp [biprod.desc_eq]

/-- `biprod.lift ψ₁ ψ₂` sends an element `x` of a term of `K` to the sum of the inclusions of its
two images. -/
theorem biprod_lift_f_apply (x : K.X i) :
    ((biprod.lift ψ₁ ψ₂).f i).hom x =
      ((biprod.inl : K₁ ⟶ K₁ ⊞ K₂).f i).hom ((ψ₁.f i).hom x) +
        ((biprod.inr : K₂ ⟶ K₁ ⊞ K₂).f i).hom ((ψ₂.f i).hom x) := by
  simp [biprod.lift_eq]

variable {i}

/-- The first projection of `K₁ ⊞ K₂` inverts the first inclusion. -/
@[simp]
theorem biprod_inl_fst_f_apply (x : K₁.X i) :
    (biprod.fst : K₁ ⊞ K₂ ⟶ K₁).f i ((biprod.inl : K₁ ⟶ K₁ ⊞ K₂).f i x) = x := by
  rw [← ConcreteCategory.comp_apply, biprod_inl_fst_f, ConcreteCategory.id_apply]

/-- The first projection of `K₁ ⊞ K₂` vanishes on the second summand. -/
@[simp]
theorem biprod_inr_fst_f_apply (y : K₂.X i) :
    (biprod.fst : K₁ ⊞ K₂ ⟶ K₁).f i ((biprod.inr : K₂ ⟶ K₁ ⊞ K₂).f i y) = 0 := by
  simp [← ConcreteCategory.comp_apply]

/-- The second projection of `K₁ ⊞ K₂` vanishes on the first summand. -/
@[simp]
theorem biprod_inl_snd_f_apply (x : K₁.X i) :
    (biprod.snd : K₁ ⊞ K₂ ⟶ K₂).f i ((biprod.inl : K₁ ⟶ K₁ ⊞ K₂).f i x) = 0 := by
  simp [← ConcreteCategory.comp_apply]

/-- The second projection of `K₁ ⊞ K₂` inverts the second inclusion. -/
@[simp]
theorem biprod_inr_snd_f_apply (y : K₂.X i) :
    (biprod.snd : K₁ ⊞ K₂ ⟶ K₂).f i ((biprod.inr : K₂ ⟶ K₁ ⊞ K₂).f i y) = y := by
  rw [← ConcreteCategory.comp_apply, biprod_inr_snd_f, ConcreteCategory.id_apply]

/-- An element of a term of `K₁ ⊞ K₂` is the sum of the inclusions of its two components. -/
theorem biprod_inl_fst_add_inr_snd_f_apply (x : (K₁ ⊞ K₂).X i) :
    (biprod.inl : K₁ ⟶ K₁ ⊞ K₂).f i ((biprod.fst : K₁ ⊞ K₂ ⟶ K₁).f i x) +
      (biprod.inr : K₂ ⟶ K₁ ⊞ K₂).f i ((biprod.snd : K₁ ⊞ K₂ ⟶ K₂).f i x) = x := by
  simpa only [ModuleCat.hom_add, LinearMap.add_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.id_apply] using ConcreteCategory.congr_hom (biprod_total_f K₁ K₂ i) x

end Elements

end HomologicalComplex
