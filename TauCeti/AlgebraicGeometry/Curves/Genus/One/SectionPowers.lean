/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.CanonicalSection
public import TauCeti.AlgebraicGeometry.Curves.HighDegree
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Sum
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.Cohomology.CohomologyAndBaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Linear systems of positive multiples of a section of a genus-one family

The line bundle `𝒪(ns)` of the multiple of a section of a smooth separated curve has degree
`n` on any proper field-valued fibre. If the fibre is also geometrically connected of genus one
and `n > 0`, the first cohomology vanishes and the dimension of global sections is `n`.

Let a proper smooth family with geometrically connected fibres over a ring be covered by two
affine opens with affine intersection, and suppose its global sections are finitely presented
and its first cohomology is finite. Then genus one on the closed fibres makes the global
sections finite projective and the first cohomology zero, and the base change map of the global
sections is bijective for every algebra over the base.

Along the way the file proves general facts on degree-zero cohomology and base change: sections
of a vector bundle over an affine open of a flat family are flat, sections lift along a
surjective base change, bijectivity of base change is invariant under isomorphism of the sheaf,
and a basis lifts from the closed fibre over a local ring.

## References

* R. Hartshorne, *Algebraic Geometry*, Theorems III.12.11 and IV.1.3.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, Proposition III.3.1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite Module
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

/-- Sections of a vector bundle over an affine open in a flat family are flat modules
over the base ring. -/
theorem flat_sectionsBase_of_finiteLocallyFree {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [Flat (X ↘ Spec (.of R))]
    (F : FiniteLocallyFreeSheaf X) {U : X.Opens} (hU : IsAffineOpen U) :
    Module.Flat R (((Scheme.Modules.sectionsBasePresheafFunctor R).obj F.obj).obj (op U)) := by
  let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  have : Module.Flat R Γ(X, U) := by
    change ((X.baseRingToStructurePresheaf R).app (op U)).hom.Flat
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
    exact (RingHom.Flat.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)).comp
      ((X ↘ Spec (.of R)).flat_appLE (isAffineOpen_top _) hU _)
  let : Module R Γ(F.obj, U) := AlgebraicGeometry.Scheme.Modules.sectionsBaseModule R F.obj U
  have : IsScalarTower R Γ(X, U) Γ(F.obj, U) := IsScalarTower.of_compHom _ _ _
  obtain ⟨_, _⟩ := F.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp F.property U hU
  exact Module.Flat.trans R Γ(X, U) Γ(F.obj, U)

/-- If the base ring map and the map on degree-zero cohomology after tensoring are surjective,
then every global section after base change lifts. -/
theorem surjective_pullbackSections_of_surjective_cohomologyBaseChange
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of A))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R A))))
    (M : X.Modules) (hR : Function.Surjective (algebraMap R A))
    (h : Function.Surjective (cohomologyBaseChange H M 0)) :
    Function.Surjective (g.pullbackSections M ⊤) := by
  intro y
  obtain ⟨x, hx⟩ := h ((cohomologyZeroEquiv ((Scheme.Modules.pullback g).obj M)).symm y)
  obtain ⟨w, rfl⟩ := TensorProduct.mk_surjective R (Cohomology M 0) A hR x
  refine ⟨cohomologyZeroEquiv M w, ?_⟩
  apply (cohomologyZeroEquiv ((Scheme.Modules.pullback g).obj M)).symm.injective
  rw [← g.cohomologyZeroEquiv_cohomologyPullback, AddEquiv.symm_apply_apply]
  simpa only [TensorProduct.mk_apply, cohomologyBaseChange_tmul, one_smul] using hx

/-- Bijectivity of cohomology and base change is unchanged when the coefficient sheaf
is replaced by an isomorphic one. -/
theorem bijective_cohomologyBaseChange_of_iso
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of A))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R A))))
    {M N : X.Modules} (e : M ≅ N) (n : ℕ)
    (h : Function.Bijective (cohomologyBaseChange H M n)) :
    Function.Bijective (cohomologyBaseChange H N n) := by
  let f := cohomologyBaseLinearEquivOfIso R e n
  let f' := cohomologyBaseLinearEquivOfIso A ((Scheme.Modules.pullback g).mapIso e) n
  let d := f.baseChange R A _ _
  have hw : f'.toLinearMap ∘ₗ cohomologyBaseChange H M n =
      cohomologyBaseChange H N n ∘ₗ d.toLinearMap :=
    by
      have h₁ : f.toLinearMap = cohomologyMapBaseLinear R X e.hom n :=
        LinearMap.ext fun x ↦ cohomologyBaseLinearEquivOfIso_apply R e n x
      have h₂ : f'.toLinearMap =
          cohomologyMapBaseLinear A Y ((Scheme.Modules.pullback g).map e.hom) n :=
        LinearMap.ext fun x ↦ cohomologyBaseLinearEquivOfIso_apply A _ n x
      rw [h₂, show d.toLinearMap = f.toLinearMap.baseChange A from
          LinearEquiv.coe_baseChange R A _ _ f,
        h₁]
      exact cohomologyMapBaseLinear_comp_cohomologyBaseChange H e.hom n
  apply (Function.Bijective.of_comp_iff (cohomologyBaseChange H N n) d.bijective).mp
  change Function.Bijective (cohomologyBaseChange H N n ∘ₗ d.toLinearMap)
  rw [← hw]
  exact f'.bijective.comp h

open TensorProduct in
/-- Prescribed classes upstairs form a basis if their reductions form the given basis of
the closed fibre and degree-zero cohomology is finite flat and commutes with base change. -/
theorem exists_basis_of_cohomology_closedFiber {R : Type u} [CommRing R] [IsLocalRing R]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of (IsLocalRing.ResidueField R)))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of (IsLocalRing.ResidueField R))) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))
    (M : X.Modules) [Module.Finite R (Cohomology M 0)] [Module.Flat R (Cohomology M 0)]
    (h : Function.Bijective (cohomologyBaseChange (R := R) (R' := IsLocalRing.ResidueField R)
      (g := g) H M 0)) {ι : Type*}
    (v : ι → Cohomology M 0) (b : Module.Basis ι (IsLocalRing.ResidueField R)
      (Cohomology ((Scheme.Modules.pullback g).obj M) 0))
    (hv : ∀ i, g.cohomologyPullback M 0 (v i) = b i) :
    ∃ b' : Module.Basis ι R (Cohomology M 0), ∀ i, b' i = v i := by
  let k := IsLocalRing.ResidueField R
  let e := LinearEquiv.ofBijective (cohomologyBaseChange (R := R) (R' := k) H M 0) h
  let w := b.map e.symm
  have ht : (TensorProduct.mk R k (Cohomology M 0) 1) ∘ v = ⇑w := by
    funext i
    apply e.injective
    change cohomologyBaseChange (R := R) (R' := k) H M 0 (1 ⊗ₜ[R] v i) = e (e.symm (b i))
    rw [e.apply_symm_apply, ← hv i]
    exact (cohomologyBaseChange_tmul (R := R) (R' := k) H M 0 1 _).trans (one_smul k _)
  have hli : LinearIndependent k ((TensorProduct.mk R k (Cohomology M 0) 1) ∘ v) := by
    rw [ht]
    exact w.linearIndependent
  have : Module.Free R (Cohomology M 0) := Module.free_of_flat_of_isLocalRing
  have := Module.finitePresentation_of_projective R (Cohomology M 0)
  apply Module.exists_basis_of_basis_baseChange v hli
  · rw [ht]
    exact w.span_eq
  · exact Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective

open TensorProduct in
/-- A basis of the degree-zero cohomology of the closed fibre lifts to a basis upstairs
if degree-zero cohomology is finite flat and commutes with residue field base change. -/
theorem exists_basis_lifting_cohomology_closedFiber {R : Type u} [CommRing R] [IsLocalRing R]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of (IsLocalRing.ResidueField R)))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of (IsLocalRing.ResidueField R))) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))
    (M : X.Modules) [Module.Finite R (Cohomology M 0)] [Module.Flat R (Cohomology M 0)]
    (h : Function.Bijective (cohomologyBaseChange (R := R) (R' := IsLocalRing.ResidueField R)
      (g := g) H M 0)) {ι : Type*}
    (b : Module.Basis ι (IsLocalRing.ResidueField R)
      (Cohomology ((Scheme.Modules.pullback g).obj M) 0)) :
    ∃ b' : Module.Basis ι R (Cohomology M 0), ∀ i, g.cohomologyPullback M 0 (b' i) = b i := by
  let k := IsLocalRing.ResidueField R
  let e := LinearEquiv.ofBijective (cohomologyBaseChange (R := R) (R' := k) H M 0) h
  obtain ⟨v, hv⟩ := (TensorProduct.mk_surjective R (Cohomology M 0) k
    IsLocalRing.residue_surjective).comp_left (b.map e.symm)
  have hp (i) : g.cohomologyPullback M 0 (v i) = b i := by
    have h' := congrArg e (congr_fun hv i)
    change e (1 ⊗ₜ[R] v i) = e (e.symm (b i)) at h'
    rw [e.apply_symm_apply] at h'
    exact ((one_smul k _).symm.trans
      (cohomologyBaseChange_tmul (R := R) (R' := k) H M 0 1 (v i)).symm).trans h'
  obtain ⟨b', hb⟩ := exists_basis_of_cohomology_closedFiber H M h v b hp
  exact ⟨b', fun i ↦ hb i ▸ hp i⟩

section Fibres

variable {S X : Scheme.{u}} {π : X ⟶ S} [IsSeparated π] [SmoothOfRelativeDimension 1 π]
  {s : S ⟶ X} (hs : s ≫ π = 𝟙 _) (n : ℕ)

/-- The line bundle of the multiple `n · s` of a section of a smooth separated curve. -/
noncomputable def sectionDivisorLineBundle : InvertibleSheaf X :=
  let D := Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension s hs
  (isRelativeEffectiveCartier_pow D n).isEffectiveCartier.toInvertibleSheaf.dual

/-- The class of the line bundle of a multiple of the section is the inverse of the
corresponding power of its ideal class. -/
theorem mk_sectionDivisorLineBundle_eq_inv_pow :
    LineBundleClass.mk (sectionDivisorLineBundle hs n) = (LineBundleClass.mk
      (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension s
        hs).isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ n := by
  let hI :=
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension s hs).isEffectiveCartier
  change LineBundleClass.mk (isEffectiveCartier_pow hI n).toInvertibleSheaf.dual = _
  rw [← LineBundleClass.inv_mk, LineBundleClass.mk_toInvertibleSheaf_pow hI, inv_pow]

/-- The line bundle of the multiple of a section has class the corresponding power of
the line bundle of the section. -/
theorem mk_sectionDivisorLineBundle :
    LineBundleClass.mk (sectionDivisorLineBundle hs n) =
      (LineBundleClass.mk (sectionDivisorLineBundle hs 1)) ^ n := by
  rw [mk_sectionDivisorLineBundle_eq_inv_pow, mk_sectionDivisorLineBundle_eq_inv_pow, pow_one]

/-- On an integral base change of a separated smooth curve the pullback of the bundle of
its section admits a nonzero section vanishing exactly on the pullback of the marked image. -/
theorem exists_section_nonvanishingLocus_pullback_sectionDivisorLineBundle
    {Y T : Scheme.{u}} [IsIntegral Y] {g : Y ⟶ X} {f : Y ⟶ T} {t : T ⟶ S}
    (H : IsPullback g f π t) :
    let L := (InvertibleSheaf.pullback g).obj (sectionDivisorLineBundle hs 1)
    ∃ z : Γ(L.obj, ⊤), z ≠ 0 ∧ L.obj.nonvanishingLocus z = g ⁻¹ᵁ s.ker.support.compl := by
  let D := Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension s hs
  let D' := D.comap_of_isPullback H
  let L := (InvertibleSheaf.pullback g).obj (sectionDivisorLineBundle hs 1)
  have hL : LineBundleClass.mk L = (LineBundleClass.mk D'.isEffectiveCartier.toInvertibleSheaf)⁻¹
      := by
    change LineBundleClass.mk ((InvertibleSheaf.pullback g).obj (sectionDivisorLineBundle hs 1)) = _
    rw [← LineBundleClass.pullback_mk, mk_sectionDivisorLineBundle_eq_inv_pow, pow_one,
      LineBundleClass.pullback_inv,
      D.isEffectiveCartier.pullback_mk_toInvertibleSheaf D'.isEffectiveCartier]
  let E := InvertibleSheaf.trivial Y
  let σ := InvertibleSheaf.trivialObjIsoUnit Y
  let one : Γ(SheafOfModules.unit Y.ringCatSheaf, ⊤) := (1 : Γ(Y, ⊤))
  have hσ : E.obj.nonvanishingLocus (σ.inv.app ⊤ one) = ⊤ := by
    exact (nonvanishingLocus_hom_app σ.symm one).trans
      ((nonvanishingLocus_unit (1 : Γ(Y, ⊤))).trans (Y.basicOpen_one (U := ⊤)))
  obtain ⟨z, hz⟩ := D'.isEffectiveCartier.exists_nonvanishingLocus_eq_inf_support_compl
    (L := E) (M := L) (n := 1) (by decide)
    (by rw [LineBundleClass.mk_trivial, one_mul, pow_one]; exact hL) (σ.inv.app ⊤ one)
  rw [hσ, top_inf_eq] at hz
  refine ⟨z, ?_, ?_⟩
  · intro h
    rw [h, nonvanishingLocus_zero] at hz
    obtain ⟨p, hp⟩ := D'.isEffectiveCartier.dense_support_compl.nonempty
    exact (show p ∈ (⊥ : Y.Opens) from hz.symm ▸ hp)
  · rw [hz, s.ker.support_comap]
    rfl

/-- The degree of the section thickening on each proper field-valued fibre. -/
theorem eulerDegree_pullback_dual_ker_pow_of_isPullback (k : Type u) [Field k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    {g : Y ⟶ X} {t : Spec (.of k) ⟶ S} (H : IsPullback g (Y ↘ Spec (.of k)) π t) :
    let L := sectionDivisorLineBundle hs n
    ((InvertibleSheaf.pullback g).obj L).eulerDegree k = n := by
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k)) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) H inferInstance
  have := Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial Y).obj 0
  have := Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial Y).obj 1
  let D := s.ker ^ n
  have hD : D.IsRelativeEffectiveCartier π := isRelativeEffectiveCartier_pow
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension s hs) n
  have hD' := hD.comap_of_isPullback H
  have := hD'.isFinite
  have : Flat (D.subschemeι ≫ π) := hD.flat
  have := SmoothOfRelativeDimension.smooth 1 π
  have hprod : (∏ _i : Fin n, s.ker) = D := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have : IsFinite (D.subschemeι ≫ π) := by
    rw [← hprod]
    exact isFinite_prod_ker (x := fun _ : Fin n ↦ s) (fun _ ↦ hs)
  change ((InvertibleSheaf.pullback g).obj
    hD.isEffectiveCartier.toInvertibleSheaf.dual).eulerDegree k = n
  rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk,
    LineBundleClass.pullback_inv,
    hD.isEffectiveCartier.pullback_mk_toInvertibleSheaf hD'.isEffectiveCartier,
    hD'.isEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf k _ default,
    D.finrank_comap_of_isPullback π g _ t H]
  exact_mod_cast (show (D.subschemeι ≫ π).finrank (t default) = n by
    rw [← hprod]
    simpa only [Fintype.card_fin] using finrank_prod_ker
      (x := fun _ : Fin n ↦ s) (fun _ ↦ hs) (t default))

/-- On a genus-one fibre the positive section powers have the expected sheaf cohomology. -/
theorem cohomology_pullback_dual_ker_pow_of_genus_eq_one (hn : 0 < n) (k : Type u) [Field k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k))] [GeometricallyConnected (Y ↘ Spec (.of k))]
    (hg : Y.genus k = 1) {g : Y ⟶ X} {t : Spec (.of k) ⟶ S}
    (H : IsPullback g (Y ↘ Spec (.of k)) π t) :
    let L := sectionDivisorLineBundle hs n
    Subsingleton (Cohomology ((InvertibleSheaf.pullback g).obj L).obj 1) ∧
      finrank k (Cohomology ((InvertibleSheaf.pullback g).obj L).obj 0) = n := by
  let L := sectionDivisorLineBundle hs n
  let M := (InvertibleSheaf.pullback g).obj L
  have := GeometricallyConnected.connectedSpace_of_subsingleton (Y ↘ Spec (.of k))
  have hdeg : M.eulerDegree k = n := eulerDegree_pullback_dual_ker_pow_of_isPullback hs n k H
  rw [Scheme.genus_def] at hg
  have hlt : 2 * (finrank k (Cohomology (InvertibleSheaf.trivial Y).obj 1) : ℤ) - 2 <
      M.eulerDegree k := by
    rw [hdeg, hg]
    omega
  refine ⟨M.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree hlt, ?_⟩
  have h := M.finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus_of_smooth hlt
  rw [hdeg, hg] at h
  change finrank k (Cohomology M.obj 0) = n
  omega

end Fibres

variable {R : Type u} [CommRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))]
  {s : Spec (.of R) ⟶ X} (hs : s ≫ (X ↘ Spec (.of R)) = 𝟙 _)
  {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
  (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤)

include hU hV hInter hUV in
/-- The linear system of a positive multiple of the section is finite projective, has
vanishing first cohomology, and commutes with every base change. -/
theorem cohomology_dual_ker_pow_of_genus_one_fibres (n : ℕ) (hn : 0 < n)
    [Module.FinitePresentation R (Cohomology (sectionDivisorLineBundle hs n).obj 0)]
    [Module.Finite R (Cohomology (sectionDivisorLineBundle hs n).obj 1)]
    (hg : ∀ (p : PrimeSpectrum R), p.asIdeal.IsMaximal →
      let t := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
      let Y := pullback (X ↘ Spec (.of R)) t
      let : Y.Over (Spec (.of p.asIdeal.ResidueField)) := ⟨pullback.snd _ _⟩
      finrank p.asIdeal.ResidueField (Cohomology (InvertibleSheaf.trivial Y).obj 1) = 1) :
    let L := sectionDivisorLineBundle hs n
    Module.Finite R (Cohomology L.obj 0) ∧ Module.Projective R (Cohomology L.obj 0) ∧
      Subsingleton (Cohomology L.obj 1) ∧
      ∀ (R' : Type u) [CommRing R'] [Algebra R R'] (Y : Scheme.{u}) [Y.Over (Spec (.of R'))]
        (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
        Function.Bijective (cohomologyBaseChange H L.obj 0) := by
  let L := sectionDivisorLineBundle hs n
  have hvan (p : PrimeSpectrum R) (hp : p.asIdeal.IsMaximal) :
      Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj L.obj) 1) := by
    let t := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
    let Y := pullback (X ↘ Spec (.of R)) t
    let : Y.Over (Spec (.of p.asIdeal.ResidueField)) := ⟨pullback.snd _ _⟩
    have H : IsPullback (pullback.fst _ _) (Y ↘ Spec (.of p.asIdeal.ResidueField))
        (X ↘ Spec (.of R)) t := IsPullback.of_hasPullback _ _
    have : IsProper (Y ↘ Spec (.of p.asIdeal.ResidueField)) :=
      MorphismProperty.of_isPullback (P := @IsProper) H inferInstance
    have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of p.asIdeal.ResidueField)) :=
      MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) H inferInstance
    have : GeometricallyConnected (Y ↘ Spec (.of p.asIdeal.ResidueField)) :=
      MorphismProperty.of_isPullback (P := @GeometricallyConnected) H inferInstance
    exact (cohomology_pullback_dual_ker_pow_of_genus_eq_one hs n hn p.asIdeal.ResidueField
      (by rw [Scheme.genus_def]; exact hg p hp) H).1
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of R))
  have hflat {Z : X.Opens} (hZ : IsAffineOpen Z) :
      Module.Flat R (((Scheme.Modules.sectionsBasePresheafFunctor R).obj L.obj).obj (op Z)) :=
    flat_sectionsBase_of_finiteLocallyFree ((InvertibleSheaf.toFiniteLocallyFree X).obj L) hZ
  have := hflat hU
  have := hflat hV
  have := hflat hInter
  have := (subsingleton_cohomology_one_iff_forall_isMaximal L.obj hU hV hInter hUV).mpr hvan
  refine ⟨inferInstance, projective_cohomology_zero_of_forall_isMaximal L.obj hU hV hInter hUV hvan,
    inferInstance, fun _ _ _ _ _ _ H ↦ ?_⟩
  exact bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one H L.obj hU hV hInter hUV

end TauCeti.AlgebraicGeometry
