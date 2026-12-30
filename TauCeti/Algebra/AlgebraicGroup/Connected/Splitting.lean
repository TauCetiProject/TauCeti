/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.Comultiplication
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Complement
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Retraction
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Reduction
public import TauCeti.RingTheory.TensorProduct.Reduced
public import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.Algebra.AlgebraicGroup.Connected.Finite
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Product
import TauCeti.Algebra.AlgebraicGroup.Tangent.Etale
import TauCeti.Algebra.Bialgebra.Hom.FormallyEtale
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# The splitting of a finite group scheme over a perfect field

Let `G = Spec H` be a finite affine group scheme over a field `k`, and suppose that its largest
reduced closed subscheme `G_red`, cut out by the nilradical of `H`, is a closed subgroup
(`TauCeti.HopfIdeal.reduction`). This is automatic when `k` is perfect. As a finite reduced group,
`G_red` is then étale. This file constructs a canonical homomorphism `G → G_red` which is the
identity on `G_red`, and shows that its scheme-theoretic kernel is the identity component `G⁰`. So
`1 → G⁰ → G → G_red → 1` is a split short exact sequence, the connected-étale sequence of `G`.
Hence multiplication `G⁰ × G_red → G` is an isomorphism of schemes, and an isomorphism of groups
when `G` is commutative.

On coordinate algebras the homomorphism `G → G_red` is a morphism of Hopf algebras
`H ⧸ nilradical H ⟶ H`, the unique section of the quotient map. It exists because
`H ⧸ nilradical H` is étale and the nilradical is nilpotent. Every morphism into `H` from an étale
Hopf algebra, or more generally from a formally unramified one, factors through it, and therefore it
is natural in `H`.

The two factors are determined by `G`: in any isomorphism of `G` with a product of a finite
connected group and a finite étale group, the two factors are `G⁰` and `G_red`.

The hypothesis on `G_red` is stated as reducedness of the tensor square of `H ⧸ nilradical H`, as in
`TauCeti.HopfIdeal.reduction`; for finite `G` it is equivalent to `G_red` being a subgroup. Over a
perfect field it holds because the tensor product of two reduced algebras is reduced
(`TauCeti.instIsReducedTensorProductOfPerfectField`). Over an imperfect field it can fail, and the
connected-étale sequence of a finite commutative group scheme need not split.

## Main declarations

* `TauCeti.HopfIdeal.etale_quotient_reduction`: `G_red` is étale.
* `CommHopfAlgCat.reductionSection`: the canonical section `H ⧸ nilradical H ⟶ H`.
* `CommHopfAlgCat.comp_mkQuotient_comp_reductionSection`: morphisms from formally unramified Hopf
  algebras factor through it.
* `CommHopfAlgCat.kernelHopfIdeal_reductionSection`: the kernel of `G → G_red` is the identity
  component.
* `CommHopfAlgCat.isShortExact_reductionSection`: the sequence `1 → G⁰ → G → G_red → 1` is exact.
* `CommHopfAlgCat.isComplement_identityComponentHopfIdeal_reduction`: `G_red` is a complement of
  `G⁰` in `G`.
* `CommHopfAlgCat.identityComponentReductionAlgEquiv`: the multiplication `G⁰ × G_red → G` is an
  isomorphism of schemes; `CommHopfAlgCat.map_identityComponentReductionAlgEquiv` is its naturality.
* `CommHopfAlgCat.identityComponentReductionBialgEquiv`: for commutative `G`, it is an isomorphism
  of affine groups; `CommHopfAlgCat.map_identityComponentReductionBialgEquiv` is its naturality.
* `BialgEquiv.identityComponentHopfIdeal_toIdeal_eq_ker` and
  `BialgEquiv.reduction_toIdeal_eq_ker`: uniqueness of the two factors.

## References

* J. Stix, *A course on finite flat group schemes and p-divisible groups* (2012), Proposition 39.
* R. Pink, *Finite group schemes*, lecture course WS 2004/05, ETH Zürich lecture notes, §15,
  Proposition 15.4 and Theorem 15.5.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §6.8.
-/

public section

open CategoryTheory TauCeti TauCeti.CommHopfAlgCat
open scoped TensorProduct

universe u v w

/-- The reduction of a finite affine group over a field is étale, being finite and reduced. -/
instance TauCeti.HopfIdeal.etale_quotient_reduction {k : Type u} [Field k] (H : Type v) [CommRing H]
    [HopfAlgebra k H] [Module.Finite k H]
    [IsReduced ((H ⧸ nilradical H) ⊗[k] (H ⧸ nilradical H))] :
    Algebra.Etale k (H ⧸ (HopfIdeal.reduction k H).toIdeal) :=
  HopfAlgebra.algebraEtale_of_finite_of_isReduced k _

namespace CommHopfAlgCat

section Noetherian

variable {R : Type u} [CommRing R] [IsReduced R] {H : CommHopfAlgCat.{v} R} [IsNoetherianRing H]
  [IsReduced ((H ⧸ nilradical H) ⊗[R] (H ⧸ nilradical H))]

variable (H) in
private theorem isNilpotent_ker_mkQuotient_reduction :
    IsNilpotent (RingHom.ker ((mkQuotient H (HopfIdeal.reduction R H)).hom :
      H →+* quotient H (HopfIdeal.reduction R H))) := by
  rw [mkQuotient_toRingHom, Ideal.mk_ker, HopfIdeal.reduction_toIdeal]
  exact IsNoetherianRing.isNilpotent_nilradical H

/-- Two morphisms from a formally unramified Hopf algebra into a Noetherian one, `H`, are equal if
they agree modulo the nilradical of `H`: a homomorphism from an affine group with Noetherian
coordinate algebra to a formally unramified one is determined by its restriction to the
reduction. -/
theorem hom_ext_of_comp_mkQuotient_reduction {E : CommHopfAlgCat.{v} R}
    [Algebra.FormallyUnramified R E] {f g : E ⟶ H}
    (h : f ≫ mkQuotient H (HopfIdeal.reduction R H) = g ≫ mkQuotient H (HopfIdeal.reduction R H)) :
    f = g :=
  hom_ext <| BialgHom.ext_of_formallyUnramified (isNilpotent_ker_mkQuotient_reduction H)
    (congrArg (fun φ ↦ φ.hom.toAlgHom) h)

end Noetherian

variable {k : Type u} [Field k] (H : CommHopfAlgCat.{v} k)
  [IsReduced ((H ⧸ nilradical H) ⊗[k] (H ⧸ nilradical H))] [Module.Finite k H]

/-- The canonical section `H ⧸ nilradical H ⟶ H` of the quotient map, for a finite commutative Hopf
algebra `H` over a field, for instance a perfect one, whose reduction is a Hopf algebra. It is the
coordinate map of a homomorphism `G → G_red` from a finite affine group to its largest reduced
closed subgroup which is the identity on `G_red`. -/
noncomputable def reductionSection : quotient H (HopfIdeal.reduction k H) ⟶ H :=
  have : IsNoetherianRing H := IsNoetherianRing.of_finite k H
  ofHom <| (BialgHom.id k _).liftOfFormallyEtale (mkQuotient H (HopfIdeal.reduction k H)).hom
    (mkQuotient_surjective H _) (isNilpotent_ker_mkQuotient_reduction H)

/-- The homomorphism `G → G_red` is the identity on `G_red`. -/
@[reassoc (attr := simp)]
theorem reductionSection_comp_mkQuotient :
    reductionSection H ≫ mkQuotient H (HopfIdeal.reduction k H) = 𝟙 _ :=
  hom_ext <| BialgHom.comp_liftOfFormallyEtale _ _ _ _

/-- The class of `reductionSection H y` modulo the nilradical is `y`. -/
-- Rewrite before `simp` normalizes the carrier of the source of `reductionSection H`.
@[simp↓]
theorem mk_reductionSection (y : quotient H (HopfIdeal.reduction k H)) :
    Ideal.Quotient.mk (HopfIdeal.reduction k H).toIdeal ((reductionSection H).hom y) = y := by
  rw [← Ideal.Quotient.mkₐ_eq_mk k, ← mkQuotient_apply]
  exact ConcreteCategory.congr_hom (reductionSection_comp_mkQuotient H) y

variable {H}

/-- **Universal property of the section.** Every morphism from a formally unramified Hopf algebra
into `H`, for instance from an étale one, factors through the section of the reduction: every
homomorphism from `G` to a formally unramified affine group factors through `G → G_red`. -/
@[reassoc (attr := simp)]
theorem comp_mkQuotient_comp_reductionSection {E : CommHopfAlgCat.{v} k}
    [Algebra.FormallyUnramified k E] (f : E ⟶ H) :
    f ≫ mkQuotient H (HopfIdeal.reduction k H) ≫ reductionSection H = f :=
  have : IsNoetherianRing H := IsNoetherianRing.of_finite k H
  hom_ext_of_comp_mkQuotient_reduction (by simp)

/-- The section of the reduction is the only section of the quotient map. -/
theorem reductionSection_unique {s : quotient H (HopfIdeal.reduction k H) ⟶ H}
    (hs : s ≫ mkQuotient H (HopfIdeal.reduction k H) = 𝟙 _) : s = reductionSection H := by
  simpa [reassoc_of% hs] using (comp_mkQuotient_comp_reductionSection s).symm

/-- The section of the reduction is natural. -/
@[reassoc]
theorem reductionSection_naturality {K : CommHopfAlgCat.{v} k} [Module.Finite k K]
    [IsReduced ((K ⧸ nilradical K) ⊗[k] (K ⧸ nilradical K))] (f : H ⟶ K) :
    quotientMap _ _ f (HopfIdeal.map_reduction_le f.hom) ≫ reductionSection K =
      reductionSection H ≫ f := by
  have : IsNoetherianRing K := IsNoetherianRing.of_finite k K
  apply hom_ext_of_comp_mkQuotient_reduction
  simp only [Category.assoc, reductionSection_comp_mkQuotient, Category.comp_id]
  rw [← mkQuotient_comp_quotientMap, reductionSection_comp_mkQuotient_assoc]

variable (H)

/-- The kernel of `G → G_red` is connected. -/
private theorem connectedSpace_quotient_kernelHopfIdeal_reductionSection :
    ConnectedSpace (PrimeSpectrum (H ⧸ (kernelHopfIdeal (reductionSection H)).toIdeal)) := by
  let I := kernelHopfIdeal (reductionSection H)
  let q := mkQuotient H (HopfIdeal.reduction k H)
  -- It suffices that the augmentation ideal of the kernel consists of nilpotent elements.
  refine (Bialgebra.counitAlgHom k (quotient H I)).toRingHom
    |>.connectedSpace_primeSpectrum_of_ker_le_nilradical fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := mkQuotient_surjective H I y
  have hx : Coalgebra.counit (R := k) x = 0 :=
    (CoalgHomClass.counit_comp_apply (mkQuotient H I).hom x).symm.trans hy
  -- Modulo the kernel ideal, `x` agrees with the nilpotent element `x - σ (q x)`.
  have hσ : (reductionSection H).hom (q.hom x) ∈ I :=
    mem_kernelHopfIdeal_of_mem_augmentation _ ((CoalgHomClass.counit_comp_apply q.hom x).trans hx)
  have hnil : IsNilpotent (x - (reductionSection H).hom (q.hom x)) := by
    rw [← HopfIdeal.mem_reduction k H, ← mkQuotient_eq_zero_iff, map_sub, sub_eq_zero]
    exact (mk_reductionSection H (q.hom x)).symm
  have hy' := hnil.map (mkQuotient H I).hom
  rwa [map_sub, (mkQuotient_eq_zero_iff H I _).mpr hσ, sub_zero, ← mem_nilradical] at hy'

/-- **The kernel of `G → G_red` is the identity component.** For a finite affine group `G`
over a field whose reduction is a subgroup, the canonical homomorphism `G → G_red` has
scheme-theoretic kernel `G⁰`. -/
@[simp]
theorem kernelHopfIdeal_reductionSection :
    kernelHopfIdeal (reductionSection H) =
      HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H) := by
  have : ConnectedSpace (PrimeSpectrum (quotient H (kernelHopfIdeal (reductionSection H)))) :=
    connectedSpace_quotient_kernelHopfIdeal_reductionSection H
  refine le_antisymm ?_ <| HopfIdeal.toIdeal_le_toIdeal.mp <|
    (HopfAlgebra.identityComponentHopfIdeal_toIdeal_le_ker (mkQuotient H _).hom).trans_eq
      (mkQuotient_ker H _)
  -- The identity component maps into the identity component of `G_red`, which is trivial.
  rw [kernelHopfIdeal_def, ← HopfAlgebra.identityComponentHopfIdeal_eq_augmentation_of_isReduced]
  exact HopfAlgebra.map_identityComponentHopfIdeal_le _

/-- **The connected-étale sequence of a finite affine group.** For a finite affine group `G` over a
field whose reduction `G_red` is a subgroup, the sequence `1 → G⁰ → G → G_red → 1` is short
exact. -/
theorem isShortExact_reductionSection :
    IsShortExact (reductionSection H)
      (mkQuotient H (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H))) := by
  rw [← kernelHopfIdeal_reductionSection]
  let _ : Algebra (H ⧸ (HopfIdeal.reduction k H).toIdeal) H :=
    (reductionSection H).hom.toAlgHom.toRingHom.toAlgebra
  -- The finite reduced algebra `H ⧸ nilradical H` is semisimple, so every module over it is flat.
  have : IsArtinianRing (H ⧸ (HopfIdeal.reduction k H).toIdeal) := IsArtinianRing.of_finite k _
  have : IsSemisimpleRing (H ⧸ (HopfIdeal.reduction k H).toIdeal) :=
    IsArtinianRing.isSemisimpleRing_of_isReduced _
  have : Module.Projective (H ⧸ (HopfIdeal.reduction k H).toIdeal) H :=
    Module.projective_of_isSemisimpleRing _ _
  exact isShortExact_mkQuotient_kernelHopfIdeal _ <| .of_flat_of_comp_eq_id
    (g := Ideal.Quotient.mk (HopfIdeal.reduction k H).toIdeal)
    (RingHom.flat_algebraMap_iff.mpr inferInstance) (RingHom.ext (mk_reductionSection H))

/-- **The reduction is a complement of the identity component.** For a finite affine group `G` over
a field whose reduction `G_red` is a subgroup, the composite `G_red → G → G / G⁰` is an isomorphism:
restriction to `G_red` is bijective on the functions on `G` invariant under `G⁰`. -/
theorem isComplement_identityComponentHopfIdeal_reduction :
    (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).IsComplement
      (HopfIdeal.reduction k H) := by
  rw [← kernelHopfIdeal_reductionSection]
  exact (reductionSection H).isComplement_kernelHopfIdeal_of_leftInverse
    (Ideal.Quotient.mk (HopfIdeal.reduction k H).toIdeal) (mk_reductionSection H) Ideal.mk_ker

/-- **The splitting of a finite affine group into its identity component and its reduction.** For a
finite affine group `G` over a field, for instance a perfect one, whose reduction is a subgroup,
multiplication `G⁰ × G_red → G` is an isomorphism of schemes: its coordinate map
`H → (H ⧸ I⁰) ⊗ (H ⧸ nilradical H)` is an isomorphism of algebras. Here `G` need not be
commutative. -/
noncomputable def identityComponentReductionAlgEquiv :
    H ≃ₐ[k] quotient H (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)) ⊗[k]
      quotient H (HopfIdeal.reduction k H) :=
  (isShortExact_reductionSection H).sectionProductAlgEquiv
    (mkQuotient H (HopfIdeal.reduction k H)).hom.toAlgHom
    (toAlgHom_comp_eq_id_of_comp_eq_id (reductionSection_comp_mkQuotient H))

/-- The isomorphism `H ≃ (H ⧸ I⁰) ⊗ (H ⧸ nilradical H)` of algebras is the coordinate map of the
multiplication `G⁰ × G_red → G`. -/
theorem identityComponentReductionAlgEquiv_apply (x : H) :
    identityComponentReductionAlgEquiv H x =
      (mkQuotient H (HopfAlgebra.identityComponentHopfIdeal
        (k := k) (H := H))).sectionProductAlgHom
          (mkQuotient H (HopfIdeal.reduction k H)).hom.toAlgHom x :=
  IsShortExact.sectionProductAlgEquiv_apply ..

-- The next four lemmas rewrite before `simp` normalizes the carriers of the two quotients.
/-- The component of the isomorphism of algebras in the identity component is the quotient map. -/
@[simp↓]
theorem projectLeft_identityComponentReductionAlgEquiv (x : H) :
    TauCeti.Bialgebra.TensorProduct.projectLeft (R := k)
        (identityComponentReductionAlgEquiv H x) =
      (mkQuotient H (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H))).hom x := by
  rw [identityComponentReductionAlgEquiv_apply, Hom.projectLeft_sectionProductAlgHom]

/-- The component of the isomorphism of algebras in the reduction is the quotient map. -/
@[simp↓]
theorem projectRight_identityComponentReductionAlgEquiv (x : H) :
    TauCeti.Bialgebra.TensorProduct.projectRight (R := k)
        (identityComponentReductionAlgEquiv H x) =
      (mkQuotient H (HopfIdeal.reduction k H)).hom x := by
  rw [identityComponentReductionAlgEquiv_apply, Hom.projectRight_sectionProductAlgHom]

/-- The inverse of the isomorphism of algebras is the section of the reduction on the second
factor. -/
@[simp↓]
theorem identityComponentReductionAlgEquiv_symm_one_tmul
    (y : quotient H (HopfIdeal.reduction k H)) :
    (identityComponentReductionAlgEquiv H).symm (1 ⊗ₜ[k] y) = (reductionSection H).hom y :=
  IsShortExact.sectionProductAlgEquiv_symm_one_tmul ..

/-- The isomorphism `H ≃ (H ⧸ I⁰) ⊗ (H ⧸ nilradical H)` of algebras is the inclusion of the second
factor on the image of the section of the reduction. -/
@[simp↓]
theorem identityComponentReductionAlgEquiv_reductionSection
    (y : quotient H (HopfIdeal.reduction k H)) :
    identityComponentReductionAlgEquiv H ((reductionSection H).hom y) = 1 ⊗ₜ[k] y := by
  rw [← identityComponentReductionAlgEquiv_symm_one_tmul, AlgEquiv.apply_symm_apply]

/-- The isomorphism of algebras is natural in the finite affine group. -/
theorem map_identityComponentReductionAlgEquiv {H K : CommHopfAlgCat.{v} k} [Module.Finite k H]
    [IsReduced ((H ⧸ nilradical H) ⊗[k] (H ⧸ nilradical H))] [Module.Finite k K]
    [IsReduced ((K ⧸ nilradical K) ⊗[k] (K ⧸ nilradical K))] (f : H ⟶ K) (x : H) :
    Algebra.TensorProduct.map
        (quotientMap _ _ f (HopfAlgebra.map_identityComponentHopfIdeal_le f.hom)).hom.toAlgHom
        (quotientMap _ _ f (HopfIdeal.map_reduction_le f.hom)).hom.toAlgHom
        (identityComponentReductionAlgEquiv H x) =
      identityComponentReductionAlgEquiv K (f.hom x) := by
  rw [identityComponentReductionAlgEquiv_apply, identityComponentReductionAlgEquiv_apply]
  have hred := mkQuotient_comp_quotientMap _ _ f (HopfIdeal.map_reduction_le f.hom)
  exact Hom.map_sectionProductAlgHom _ _ _ _ f _ _ (mkQuotient_comp_quotientMap _ _ _ _)
    (congrArg (fun g ↦ g.hom.toAlgHom) hred) x

section Commutative

variable [Coalgebra.IsCocomm k H]

/-- **The canonical splitting of a finite commutative affine group.** For a finite commutative and
cocommutative Hopf algebra `H` over a field, for instance a perfect one, whose reduction is a Hopf
algebra, the comultiplication induces an isomorphism `H ≃ (H ⧸ I⁰) ⊗ (H ⧸ nilradical H)` of
bialgebras: it is the coordinate map of the isomorphism of groups `G⁰ × G_red → G`. -/
noncomputable def identityComponentReductionBialgEquiv :
    H ≃ₐc[k] quotient H (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)) ⊗[k]
      quotient H (HopfIdeal.reduction k H) :=
  (isShortExact_reductionSection H).sectionProductBialgEquiv
    (mkQuotient H (HopfIdeal.reduction k H)) (reductionSection_comp_mkQuotient H)

/-- The isomorphism of algebras underlying the splitting of a commutative affine group is the one
which exists for every finite affine group. -/
@[simp]
theorem toAlgEquiv_identityComponentReductionBialgEquiv :
    (identityComponentReductionBialgEquiv H : H ≃ₐ[k] _) = identityComponentReductionAlgEquiv H :=
  IsShortExact.toAlgEquiv_sectionProductBialgEquiv ..

/-- The splitting `H ≃ (H ⧸ I⁰) ⊗ (H ⧸ nilradical H)` is the coordinate map of the multiplication
`G⁰ × G_red → G`. -/
theorem identityComponentReductionBialgEquiv_apply (x : H) :
    identityComponentReductionBialgEquiv H x =
      (mkQuotient H (HopfAlgebra.identityComponentHopfIdeal
        (k := k) (H := H))).sectionProductAlgHom
          (mkQuotient H (HopfIdeal.reduction k H)).hom.toAlgHom x :=
  IsShortExact.sectionProductBialgEquiv_apply ..

-- The next four lemmas rewrite before `simp` normalizes the carriers of the two quotients.
/-- The component of the splitting in the identity component is the quotient map. -/
@[simp↓]
theorem projectLeft_identityComponentReductionBialgEquiv (x : H) :
    TauCeti.Bialgebra.TensorProduct.projectLeft (R := k)
        (identityComponentReductionBialgEquiv H x) =
      (mkQuotient H (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H))).hom x :=
  IsShortExact.projectLeft_sectionProductBialgEquiv ..

/-- The component of the splitting in the reduction is the quotient map. -/
@[simp↓]
theorem projectRight_identityComponentReductionBialgEquiv (x : H) :
    TauCeti.Bialgebra.TensorProduct.projectRight (R := k)
        (identityComponentReductionBialgEquiv H x) =
      (mkQuotient H (HopfIdeal.reduction k H)).hom x :=
  IsShortExact.projectRight_sectionProductBialgEquiv ..

/-- The splitting is the inclusion of the second factor on the image of the section of the
reduction. -/
@[simp↓]
theorem identityComponentReductionBialgEquiv_reductionSection
    (y : quotient H (HopfIdeal.reduction k H)) :
    identityComponentReductionBialgEquiv H ((reductionSection H).hom y) = 1 ⊗ₜ[k] y :=
  IsShortExact.sectionProductBialgEquiv_hom_apply ..

/-- The inverse of the splitting is the section of the reduction on the second factor. -/
@[simp↓]
theorem identityComponentReductionBialgEquiv_symm_one_tmul
    (y : quotient H (HopfIdeal.reduction k H)) :
    (identityComponentReductionBialgEquiv H).symm (1 ⊗ₜ[k] y) = (reductionSection H).hom y :=
  IsShortExact.sectionProductBialgEquiv_symm_one_tmul ..

/-- The splitting is natural in the finite commutative affine group. -/
theorem map_identityComponentReductionBialgEquiv {H K : CommHopfAlgCat.{v} k} [Module.Finite k H]
    [IsReduced ((H ⧸ nilradical H) ⊗[k] (H ⧸ nilradical H))] [Coalgebra.IsCocomm k H]
    [Module.Finite k K] [IsReduced ((K ⧸ nilradical K) ⊗[k] (K ⧸ nilradical K))]
    [Coalgebra.IsCocomm k K] (f : H ⟶ K) (x : H) :
    Bialgebra.TensorProduct.map
        (quotientMap _ _ f (HopfAlgebra.map_identityComponentHopfIdeal_le f.hom)).hom
        (quotientMap _ _ f (HopfIdeal.map_reduction_le f.hom)).hom
        (identityComponentReductionBialgEquiv H x) =
      identityComponentReductionBialgEquiv K (f.hom x) :=
  (isShortExact_reductionSection H).map_sectionProductBialgEquiv _ _
    (isShortExact_reductionSection K) _ _ f _ _
    (mkQuotient_comp_quotientMap _ _ _ _) (mkQuotient_comp_quotientMap _ _ _ _) x

end Commutative

end CommHopfAlgCat

namespace BialgEquiv

variable {k : Type u} [Field k] {H : Type w} [CommRing H] [HopfAlgebra k H] {N E : Type v}
  [CommRing N] [HopfAlgebra k N] [ConnectedSpace (PrimeSpectrum N)] [CommRing E] [HopfAlgebra k E]

/-- **Uniqueness of the connected factor.** If a finite type affine group `G` over a field is a
product of a connected group and an unramified group, for instance an étale one, then the connected
factor is the identity component of `G`. -/
theorem identityComponentHopfIdeal_toIdeal_eq_ker [Algebra.FiniteType k H]
    [Algebra.FormallyUnramified k E] (e : H ≃ₐc[k] N ⊗[k] E) :
    (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).toIdeal =
      RingHom.ker ((TauCeti.Bialgebra.TensorProduct.projectLeft (R := k) (H₁ := N) (H₂ := E)).comp
        e.toBialgHom).toAlgHom.toRingHom := by
  have : Algebra.FiniteType k E := .of_surjective
    ((TauCeti.Bialgebra.TensorProduct.projectRight (R := k) (H₁ := N) (H₂ := E)).comp
      e.toBialgHom).toAlgHom fun y ↦ ⟨e.symm (1 ⊗ₜ y), by simp⟩
  have : Module.Finite k E := Algebra.FormallyUnramified.finite_of_free k E
  have : IsReduced E := Algebra.FormallyUnramified.isReduced_of_field k E
  refine (HopfAlgebra.identityComponentHopfIdeal_toIdeal_eq_ker_iff _ fun n ↦
    ⟨e.symm (n ⊗ₜ 1), by simp⟩).mpr ⟨inferInstance, fun x hx ↦ ?_⟩
  -- The kernel is generated by the augmentation ideal of `E`, which is its identity component.
  let i := CommHopfAlgCat.includeRight (.of k N) (.of k E)
  have hx' : e x ∈ (kernelHopfIdeal i).toIdeal :=
    (CommHopfAlgCat.mem_kernelHopfIdeal_includeRight_iff _ _).mpr hx
  let g : E →ₐc[k] H := e.symm.toBialgHom.comp i.hom
  have hle : (kernelHopfIdeal i).toIdeal ≤
      (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).toIdeal.comap
        (e.symm.toBialgHom : N ⊗[k] E →+* H) := by
    rw [kernelHopfIdeal_toIdeal, Ideal.map_le_iff_le_comap,
      ← HopfAlgebra.identityComponentHopfIdeal_eq_augmentation_of_isReduced]
    exact fun y hy ↦ HopfAlgebra.map_identityComponentHopfIdeal_le g (HopfIdeal.mem_map_of_mem g hy)
  simpa using hle hx'

/-- **Uniqueness of the reduced factor.** Let `G = Spec H` be an affine group over a field such that
the tensor square of `H ⧸ nilradical H` is reduced, so that `HopfIdeal.reduction` is defined. If `G`
is a product of a connected group with integral coordinate algebra, for instance a finite connected
group, and a reduced group, then the reduced factor is the reduction of `G`. -/
theorem reduction_toIdeal_eq_ker [IsReduced ((H ⧸ nilradical H) ⊗[k] (H ⧸ nilradical H))]
    [Algebra.IsIntegral k N] [IsReduced E] (e : H ≃ₐc[k] N ⊗[k] E) :
    (HopfIdeal.reduction k H).toIdeal =
      RingHom.ker ((TauCeti.Bialgebra.TensorProduct.projectRight (R := k) (H₁ := N) (H₂ := E)).comp
        e.toBialgHom).toAlgHom.toRingHom := by
  rw [HopfIdeal.reduction_toIdeal]
  refine le_antisymm (fun x hx ↦ ((mem_nilradical.mp hx).map _).eq_zero) fun x hx ↦ ?_
  -- The kernel is generated by the augmentation ideal of `N`, whose elements are nilpotent.
  let i := CommHopfAlgCat.includeLeft (.of k N) (.of k E)
  have hx' : e x ∈ (kernelHopfIdeal i).toIdeal :=
    (CommHopfAlgCat.mem_kernelHopfIdeal_includeLeft_iff _ _).mpr hx
  have hle : (kernelHopfIdeal i).toIdeal ≤ nilradical (N ⊗[k] E) := by
    rw [kernelHopfIdeal_toIdeal, Ideal.map_le_iff_le_comap]
    exact fun n hn ↦ (Bialgebra.isNilpotent_of_counit_eq_zero
      ((HopfIdeal.mem_augmentation k N).mp hn)).map _
  exact (IsNilpotent.map_iff e.injective).mp (hle hx')

end BialgEquiv
