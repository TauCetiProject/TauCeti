/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Factor
public import TauCeti.Algebra.AlgebraicGroup.Tangent.InvariantDerivation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map
public import TauCeti.Algebra.Lie.Pi.Basic
import TauCeti.RingTheory.Derivation.LocallyNilpotent

/-!
# The Lie algebra of a finite product of affine groups

Let `G i`, for `i : ι`, be a finite family of affine groups over a commutative ring `R`, with
coordinate Hopf algebras `H i`. A tangent vector at the identity of the product `∏ᵢ G i`, that is, a
counit-valued derivation of `⨂ᵢ H i`, is determined by its images in the Lie algebras of the
factors, and these images are arbitrary. So the Lie algebra of the product is the product of the
Lie algebras.

The left-invariant vector field of a tangent vector to the product is locally nilpotent exactly when
that of each of its components is.

## Main definitions

* `CommHopfAlgCat.derivationPiLieEquiv`: the isomorphism `Lie (∏ᵢ G i) ≃ ∏ᵢ Lie (G i)`.

## Main results

* `CommHopfAlgCat.derivationPiLieEquiv_derivationComp_projectFactor`,
  `CommHopfAlgCat.derivationPiLieEquiv_symm_apply`: the differential of the embedding of a factor,
  and the inverse isomorphism as a sum of these.
* `CommHopfAlgCat.dualCotangentMap_includeFactor_dualCotangentMap_projectFactor` and
  `CommHopfAlgCat.dual_cotangentSpace_ext_of_includeFactor`: the components of the image of a
  tangent vector to a factor, and extensionality by components, for tangent vectors as functionals
  on the cotangent space.
* `CommHopfAlgCat.sum_dualCotangentMap_projectFactor_dualCotangentMap_includeFactor`: a tangent
  vector is the sum of the images of its components.
* `CommHopfAlgCat.iSup_range_dualCotangentMap_projectFactor`: the differentials of the embeddings of
  the factors span the Lie algebra of the product.
* `CommHopfAlgCat.bijective_dualCotangentMap_pi`: the Lie algebra of a product given by arbitrary
  projections is the product of the Lie algebras, through the differentials of the projections.
* `CommHopfAlgCat.exists_iterate_leftInvariantDerivation_eq_zero_iff_forall`: local nilpotence is
  tested on the components.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 10.
-/

public section

open CategoryTheory TauCeti

namespace CommHopfAlgCat

universe u w

variable (R : Type u) [CommRing R] {ι : Type*} [Finite ι] (H : ι → CommHopfAlgCat.{max u w} R)
  (B : Type*) [CommRing B] [Algebra R B]

variable {R H B} in
/-- A tangent vector to a finite product of affine groups is determined by its components. -/
theorem derivation_ext_of_includeFactor
    {d d' : Derivation R (iteratedTensorProduct R H)
      (Bialgebra.CounitAlgebra R (iteratedTensorProduct R H) B)}
    (h : ∀ i, derivationComp (B := B) (includeFactor R H i).hom d =
      derivationComp (includeFactor R H i).hom d') : d = d' := by
  refine Derivation.ext_of_adjoin_eq_top _ (adjoin_iUnion_range_includeFactor R H) fun x hx ↦ ?_
  obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 hx
  have hy := congrArg (Bialgebra.CounitAlgebra.algEquivSelf R (H i) B)
    (DFunLike.congr_fun (h i) y)
  rw [algEquivSelf_derivationComp_apply, algEquivSelf_derivationComp_apply] at hy
  exact (Bialgebra.CounitAlgebra.algEquivSelf R (iteratedTensorProduct R H) B).injective hy

private theorem derivationComp_includeFactor_projectFactor_of_ne {i j : ι} (h : j ≠ i)
    (d : Derivation R (H i) (Bialgebra.CounitAlgebra R (H i) B)) :
    derivationComp (B := B) (includeFactor R H j).hom
      (derivationComp (B := B) (projectFactor R H i).hom d) = 0 :=
  derivationComp_derivationComp_eq_zero_of_comp_eq_counit_smul_one _ _ (fun a ↦
    (congr($(includeFactor_projectFactor_of_ne R H h).hom a)).trans
      (Algebra.algebraMap_eq_smul_one _)) d

private theorem derivationComp_includeFactor_projectFactor_self (i : ι)
    (d : Derivation R (H i) (Bialgebra.CounitAlgebra R (H i) B)) :
    derivationComp (B := B) (includeFactor R H i).hom
      (derivationComp (B := B) (projectFactor R H i).hom d) = d :=
  derivationComp_derivationComp_eq_self_of_comp_eq_id _ _
    (congrArg CommHopfAlgCat.Hom.hom (includeFactor_projectFactor_self R H i)) d

private theorem derivationComp_includeFactor_sum_projectFactor [Fintype ι]
    (d : ∀ i, Derivation R (H i) (Bialgebra.CounitAlgebra R (H i) B)) (j : ι) :
    derivationComp (B := B) (includeFactor R H j).hom
      (∑ i, derivationComp (B := B) (projectFactor R H i).hom (d i)) = d j := by
  rw [map_sum, Finset.sum_eq_single j
    (fun i _ hi ↦ derivationComp_includeFactor_projectFactor_of_ne R H B hi.symm _)
    (fun h ↦ absurd (Finset.mem_univ j) h),
    derivationComp_includeFactor_projectFactor_self]

/-- **The Lie algebra of a finite product of affine groups is the product of the Lie algebras.** The
component at `i` is the differential of the projection to the factor `i`. -/
noncomputable def derivationPiLieEquiv :
    Derivation R (iteratedTensorProduct R H)
        (Bialgebra.CounitAlgebra R (iteratedTensorProduct R H) B) ≃ₗ⁅B⁆
      ∀ i, Derivation R (H i) (Bialgebra.CounitAlgebra R (H i) B) where
  toFun d i := derivationCompLieHom (includeFactor R H i).hom d
  map_add' d d' := funext fun i ↦ map_add _ d d'
  map_smul' b d := funext fun i ↦ map_smul (derivationCompLieHom (includeFactor R H i).hom) b d
  map_lie' := funext fun i ↦ LieHom.map_lie _ _ _
  invFun d :=
    letI := Fintype.ofFinite ι
    ∑ i, derivationComp (projectFactor R H i).hom (d i)
  left_inv d := derivation_ext_of_includeFactor fun j ↦ by
    let _ := Fintype.ofFinite ι
    rw [derivationComp_includeFactor_sum_projectFactor]
    exact derivationCompLieHom_apply _ d
  right_inv d := funext fun j ↦ by
    let _ := Fintype.ofFinite ι
    exact (derivationCompLieHom_apply _ _).trans
      (derivationComp_includeFactor_sum_projectFactor R H B d j)

/-- The component at `i` of a tangent vector to a product is its image under the projection. -/
@[simp]
theorem derivationPiLieEquiv_apply
    (d : Derivation R (iteratedTensorProduct R H)
      (Bialgebra.CounitAlgebra R (iteratedTensorProduct R H) B)) (i : ι) :
    derivationPiLieEquiv R H B d i = derivationComp (includeFactor R H i).hom d :=
  derivationCompLieHom_apply _ _

/-- The tangent vector with given components has these components. -/
@[simp]
theorem derivationComp_includeFactor_derivationPiLieEquiv_symm
    (d : ∀ i, Derivation R (H i) (Bialgebra.CounitAlgebra R (H i) B)) (i : ι) :
    derivationComp (includeFactor R H i).hom ((derivationPiLieEquiv R H B).symm d) = d i := by
  rw [← derivationPiLieEquiv_apply, LieEquiv.apply_symm_apply]

/-- The image of a tangent vector to the factor `i` under the embedding of this factor has component
`d` at `i` and `0` at the other indices. -/
@[simp]
theorem derivationPiLieEquiv_derivationComp_projectFactor [DecidableEq ι] (i : ι)
    (d : Derivation R (H i) (Bialgebra.CounitAlgebra R (H i) B)) :
    derivationPiLieEquiv R H B (derivationComp (projectFactor R H i).hom d) = Pi.single i d := by
  refine funext fun j ↦ (derivationPiLieEquiv_apply R H B _ j).trans ?_
  obtain rfl | h := eq_or_ne j i
  · rw [derivationComp_includeFactor_projectFactor_self, Pi.single_eq_same]
  · rw [derivationComp_includeFactor_projectFactor_of_ne R H B h, Pi.single_eq_of_ne h]

/-- The tangent vector with given components is the sum of their images under the embeddings of the
factors. -/
theorem derivationPiLieEquiv_symm_apply (R : Type u) [CommRing R] {ι : Type*} [Fintype ι]
    (H : ι → CommHopfAlgCat.{max u w} R) (B : Type*) [CommRing B] [Algebra R B]
    (d : ∀ i, Derivation R (H i) (Bialgebra.CounitAlgebra R (H i) B)) :
    (derivationPiLieEquiv R H B).symm d =
      ∑ i, derivationComp (projectFactor R H i).hom (d i) :=
  derivation_ext_of_includeFactor fun j ↦ by
    rw [derivationComp_includeFactor_derivationPiLieEquiv_symm,
      derivationComp_includeFactor_sum_projectFactor]

/-- The embedding of the factor `i` followed by the projection to the factor `j`, on tangent
vectors: the identity for `j = i` and zero otherwise. -/
@[simp]
theorem dualCotangentMap_includeFactor_dualCotangentMap_projectFactor [DecidableEq ι] (i j : ι)
    (x : Module.Dual R (Bialgebra.CotangentSpace R (H i))) :
    Derivation.dualCotangentMap (includeFactor R H j).hom
        (Derivation.dualCotangentMap (projectFactor R H i).hom x) =
      Pi.single (M := fun j ↦ Module.Dual R (Bialgebra.CotangentSpace R (H j))) i x j := by
  refine (Derivation.cotangentLinearEquiv (R := R) (A := H j) (B := R)).injective ?_
  rw [Derivation.cotangentLinearEquiv_dualCotangentMap,
    Derivation.cotangentLinearEquiv_dualCotangentMap, ← derivationPiLieEquiv_apply,
    derivationPiLieEquiv_derivationComp_projectFactor]
  exact (Pi.apply_single (fun j ↦ Derivation.cotangentLinearEquiv (R := R) (A := H j) (B := R))
    (fun j ↦ map_zero _) i x j).symm

/-- The embedding of a factor is injective on tangent vectors. -/
theorem dualCotangentMap_projectFactor_injective (i : ι) :
    Function.Injective (Derivation.dualCotangentMap (projectFactor R H i).hom) :=
  (projectFactor R H i).hom.dualCotangentMap_injective_of_surjective
    (projectFactor_surjective R H i)

variable {R H} in
/-- Tangent vectors of a finite product agree when their images under the projections to the factors
do. -/
theorem dual_cotangentSpace_ext_of_includeFactor
    {x y : Module.Dual R (Bialgebra.CotangentSpace R (iteratedTensorProduct R H))}
    (h : ∀ i, Derivation.dualCotangentMap (includeFactor R H i).hom x =
      Derivation.dualCotangentMap (includeFactor R H i).hom y) : x = y := by
  refine (Derivation.cotangentLinearEquiv (R := R) (B := R)).injective
    (derivation_ext_of_includeFactor fun i ↦ ?_)
  rw [← Derivation.cotangentLinearEquiv_dualCotangentMap, h,
    Derivation.cotangentLinearEquiv_dualCotangentMap]

/-- A tangent vector of a finite product is the sum of the images of its components under the
embeddings of the factors. -/
theorem sum_dualCotangentMap_projectFactor_dualCotangentMap_includeFactor {R : Type u} [CommRing R]
    {ι : Type*} [Fintype ι] {H : ι → CommHopfAlgCat.{max u w} R}
    (x : Module.Dual R (Bialgebra.CotangentSpace R (iteratedTensorProduct R H))) :
    ∑ i, Derivation.dualCotangentMap (projectFactor R H i).hom
      (Derivation.dualCotangentMap (includeFactor R H i).hom x) = x := by
  classical
  exact dual_cotangentSpace_ext_of_includeFactor fun j ↦ by
    simp only [map_sum, dualCotangentMap_includeFactor_dualCotangentMap_projectFactor,
      Finset.sum_pi_single, Finset.mem_univ, ite_true]

/-- **The Lie algebra of a finite product is the sum of the Lie algebras of the factors**: the
images of the differentials of the embeddings of the factors span. -/
theorem iSup_range_dualCotangentMap_projectFactor :
    ⨆ i, LinearMap.range (Derivation.dualCotangentMap (projectFactor R H i).hom) = ⊤ := by
  let _ := Fintype.ofFinite ι
  refine eq_top_iff.2 fun y _ ↦ ?_
  rw [← sum_dualCotangentMap_projectFactor_dualCotangentMap_includeFactor y]
  exact Submodule.sum_mem_iSup fun i ↦ LinearMap.mem_range_self _ _

variable {R H} in
/-- **The Lie algebra of a product given by arbitrary projections** is the product of the Lie
algebras of the factors, through the differentials of the projections. Here `p i` is the coordinate
map of the projection to the factor `i`. -/
theorem bijective_dualCotangentMap_pi {G : CommHopfAlgCat.{max u w} R} (p : ∀ i, H i ⟶ G)
    [IsIso (iteratedTensorProductDesc R H p)] :
    Function.Bijective fun (v : Module.Dual R (Bialgebra.CotangentSpace R G)) (i : ι) ↦
      Derivation.dualCotangentMap (p i).hom v := by
  let e : iteratedTensorProduct R H ≃ₐc[R] G :=
    isoEquivBialgEquiv (asIso (iteratedTensorProductDesc R H p))
  let c (A : Type (max u w)) [CommRing A] [HopfAlgebra R A] :=
    Derivation.cotangentLinearEquiv (R := R) (A := A) (B := R)
  convert ((c _).trans ((derivationPiLieEquiv R H R).toLinearEquiv.trans
    (LinearEquiv.piCongrRight fun i ↦ (c (H i)).symm))).bijective.comp
      e.dualCotangentMap_bijective using 1
  funext v i
  have hp : (p i).hom = e.toBialgHom.comp (includeFactor R H i).hom :=
    congr(($(includeFactor_iteratedTensorProductDesc R H p i)).hom).symm
  refine (LinearEquiv.symm_apply_eq _).mpr ?_ |>.symm
  rw [hp, Derivation.dualCotangentMap_comp, LinearMap.comp_apply,
    Derivation.cotangentLinearEquiv_dualCotangentMap]
  exact derivationPiLieEquiv_apply R H R _ i

variable {R H} in
/-- **The invariant vector field of a tangent vector to a product is locally nilpotent exactly when
those of its components are.** -/
theorem exists_iterate_leftInvariantDerivation_eq_zero_iff_forall
    {d : Derivation R (iteratedTensorProduct R H)
      (Bialgebra.CounitAlgebra R (iteratedTensorProduct R H) R)} :
    (∀ x, ∃ n, (Bialgebra.leftInvariantDerivation d)^[n] x = 0) ↔
      ∀ i x, ∃ n, (Bialgebra.leftInvariantDerivation
        (derivationComp (includeFactor R H i).hom d))^[n] x = 0 := by
  refine ⟨fun h i ↦ BialgHom.exists_iterate_leftInvariantDerivation_derivationComp_eq_zero _ d h,
    fun h ↦ ?_⟩
  refine (Bialgebra.leftInvariantDerivation d).exists_iterate_eq_zero_of_adjoin_eq_top
    (adjoin_iUnion_range_includeFactor R H) fun x hx ↦ ?_
  obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 hx
  obtain ⟨n, hn⟩ := h i y
  exact ⟨n, by rw [← BialgHom.map_iterate_leftInvariantDerivation, hn, map_zero]⟩

end CommHopfAlgCat
