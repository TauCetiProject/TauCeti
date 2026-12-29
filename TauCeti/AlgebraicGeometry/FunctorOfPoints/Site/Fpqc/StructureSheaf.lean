/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Sites.Sheaf
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Monoidal.Preadditive
import TauCeti.Algebra.Category.CommAlgCat.Basic
import TauCeti.Algebra.Category.CommAlgCat.ConnectedColimits
import TauCeti.Algebra.Category.CommAlgCat.PolynomialPresentation
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Sheaf
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Subcanonical
import TauCeti.CategoryTheory.Yoneda
import TauCeti.RingTheory.Flat.Amitsur.Basic

/-!
# The structure sheaf and the quasi-coherent sheaves of the affine fpqc site

For a commutative ring `k`, the presheaf `R ↦ R` on the affine site of commutative `k`-algebras is
a sheaf for the fpqc topology `TauCeti.CommAlgCat.fpqcTopology k`: it is represented by the affine
line, and the topology is subcanonical.

Hence families of elements, indexed by an arbitrary type, glue along an fpqc covering sieve. This is
the form in which the sheaf condition applies to the coefficients of a power series or of a Laurent
series, in `TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.LaurentSeries`.

More generally the presheaf `R ↦ R ⊗ M` of a `k`-module `M` is an fpqc sheaf. It is not
representable in general, and the proof is the criterion
`TauCeti.CommAlgCat.isSheaf_fpqcTopology_iff`: tensor products commute with finite products, and
vectors descend along faithfully flat maps by exactness of the Amitsur complex.

## Main results

* `TauCeti.CommAlgCat.isSheaf_forget_fpqcTopology`: `R ↦ R` is an fpqc sheaf.
* `TauCeti.CommAlgCat.existsUnique_unop_apply_eq_of_mem_fpqcTopology`: compatible families of
  elements glue uniquely along an fpqc covering sieve.
* `TauCeti.CommAlgCat.isSheaf_tensorRight_fpqcTopology`: `R ↦ R ⊗ M` is an fpqc sheaf.
* `TauCeti.CommAlgCat.existsUnique_rTensor_unop_eq_of_mem_fpqcTopology`: compatible families of
  vectors of the modules `R ⊗ M` glue uniquely along an fpqc covering sieve.

## References

* [Stacks Project, Lemma 35.8.1](https://stacks.math.columbia.edu/tag/03DT), the fpqc sheaf of a
  quasi-coherent module.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TensorProduct

universe u

namespace TauCeti.CommAlgCat

/-- **The structure presheaf is an fpqc sheaf.** The presheaf `R ↦ R` on the affine site of
commutative `k`-algebras is a sheaf for the fpqc topology: it is represented by the affine line. -/
theorem isSheaf_forget_fpqcTopology (k : Type u) [CommRing k] :
    Presheaf.IsSheaf (fpqcTopology k) (unopUnop _ ⋙ forget (_root_.CommAlgCat.{u} k)) := by
  rw [isSheaf_iff_isSheaf_of_type]
  have := (_root_.CommAlgCat.forgetCorepresentableBy.{u, u} k).unopUnop.isRepresentable
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

/-- **Compatible families of elements glue.** For an fpqc covering sieve of `R`, a family of
functions `a f : ι → R'`, one for each `f : R ⟶ R'` in the sieve, comes from a unique function
`ι → R` when it is compatible at each index. -/
theorem existsUnique_unop_apply_eq_of_mem_fpqcTopology {k : Type u} [CommRing k]
    {X : (_root_.CommAlgCat.{u} k)ᵒᵖ} {S : Sieve X} (hS : S ∈ fpqcTopology k X) {ι : Type*}
    (a : ∀ ⦃Y : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X), S f → ι → Y.unop)
    (ha : ∀ ⦃Y Z : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X) (g : Z ⟶ Y) (hf : S f) (i : ι),
      a (g ≫ f) (S.downward_closed hf g) i = g.unop (a f hf i)) :
    ∃! c : ι → X.unop, ∀ ⦃Y : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X) (hf : S f) (i : ι),
      f.unop (c i) = a f hf i := by
  have h := (isSheaf_iff_isSheaf_of_type _ _).mp (isSheaf_forget_fpqcTopology k) S hS
  choose c hc huniq using fun i ↦ h (fun Y f hf ↦ a f hf i)
    ((Presieve.compatible_iff_sieveCompatible _).mpr fun Y Z f g hf ↦ ha f g hf i)
  exact ⟨c, fun Y f hf i ↦ hc i f hf,
    fun d hd ↦ funext fun i ↦ huniq i (d i) fun Y f hf ↦ hd f hf i⟩

/-- The underlying module of a commutative `k`-algebra commutes with limits. -/
private theorem preservesLimits_forget₂_moduleCat (k : Type u) [CommRing k] :
    PreservesLimits (forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙
      forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)) := by
  have : PreservesLimits (forget₂ (CommAlgCat.{u} k) CommRingCat.{u}) :=
    preservesLimits_of_natIso (underForgetIsoForget₂ k)
  -- the sets underlying the module and the ring of an algebra are the same by definition
  have : PreservesLimits ((forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙
      forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)) ⋙ forget (ModuleCat.{u} k)) :=
    inferInstanceAs
      (PreservesLimits (forget₂ (CommAlgCat.{u} k) CommRingCat.{u} ⋙ forget CommRingCat))
  have : ReflectsLimits (forget (ModuleCat.{u} k)) := reflectsLimits_of_reflectsIsomorphisms
  exact preservesLimits_of_reflects_of_preserves _ (forget (ModuleCat.{u} k))

/-- **Quasi-coherent modules are fpqc sheaves.** For a `k`-module `M`, the presheaf `R ↦ R ⊗ M` on
the affine site of commutative `k`-algebras is a sheaf for the fpqc topology. -/
theorem isSheaf_tensorRight_fpqcTopology {k : Type u} [CommRing k] (M : ModuleCat.{u} k) :
    Presheaf.IsSheaf (fpqcTopology k) (unopUnop _ ⋙ (forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙
      forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)) ⋙ tensorRight M ⋙ forget (ModuleCat.{u} k)) := by
  rw [isSheaf_iff_isSheaf_of_type, isSheaf_fpqcTopology_iff]
  have := preservesLimits_forget₂_moduleCat k
  refine ⟨inferInstance, fun {A B} f hf (x : B ⊗[k] M) hx ↦ ?_⟩
  let := f.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq' f.hom.comp_algebraMap.symm
  have : Module.FaithfullyFlat A B := hf
  let i₁ : B ⟶ .of k (B ⊗[A] B) := _root_.CommAlgCat.ofHom
    ((Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars k)
  let i₂ : B ⟶ .of k (B ⊗[A] B) := _root_.CommAlgCat.ofHom
    ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k)
  have hi : f ≫ i₁ = f ≫ i₂ := by
    ext a
    exact ((Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).commutes a).trans
      ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).commutes a).symm
  -- The two images of `x` agree over the pushout, hence over `B ⊗[A] B`.
  have h := congrArg (((unopUnop _ ⋙ (forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙
    forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)) ⋙ tensorRight M ⋙ forget (ModuleCat.{u} k))).map
      (pushout.desc i₁ i₂ hi).op.op) hx
  simp only [← types_comp_apply, ← Functor.map_comp, ← op_comp, pushout.inl_desc,
    pushout.inr_desc] at h
  -- The restriction maps are the maps `rTensor M` by definition.
  exact Module.FaithfullyFlat.existsUnique_rTensor_eq (A := A) B M h

/-- **Compatible families of vectors glue.** For an fpqc covering sieve of `R`, a compatible family
of vectors `a f ∈ R' ⊗ M`, one for each `f : R ⟶ R'` in the sieve, comes from a unique vector of
`R ⊗ M`. -/
theorem existsUnique_rTensor_unop_eq_of_mem_fpqcTopology {k : Type u} [CommRing k]
    {X : (_root_.CommAlgCat.{u} k)ᵒᵖ} {S : Sieve X} (hS : S ∈ fpqcTopology k X) {M : Type u}
    [AddCommGroup M] [Module k M]
    (a : ∀ ⦃Y : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X), S f → Y.unop ⊗[k] M)
    (ha : ∀ ⦃Y Z : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X) (g : Z ⟶ Y) (hf : S f),
      a (g ≫ f) (S.downward_closed hf g) = g.unop.hom.toLinearMap.rTensor M (a f hf)) :
    ∃! c : X.unop ⊗[k] M, ∀ ⦃Y : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X) (hf : S f),
      f.unop.hom.toLinearMap.rTensor M c = a f hf :=
  (isSheaf_iff_isSheaf_of_type _ _).mp (isSheaf_tensorRight_fpqcTopology (.of k M)) S hS a
    ((Presieve.compatible_iff_sieveCompatible _).mpr ha)

end TauCeti.CommAlgCat
