/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Product
public import TauCeti.Algebra.AlgebraicGroup.Product
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.DominantPoints
import TauCeti.Algebra.AlgebraicGroup.Connected.Product
import TauCeti.Algebra.AlgebraicGroup.FiniteType.Product

/-!
# Surjectivity on geometric points from surjectivity of the differential

Over a field of characteristic zero a homomorphism to a geometrically connected
affine group of finite type is dominant as soon as its differential is surjective.
The tangent vectors may be tested over any nonzero coefficient algebra. Applied
to a product, this lifts joint surjectivity from tangent spaces to geometric points.
-/

public section

open Function WithConv
open scoped TensorProduct

namespace TauCeti

section Product

variable {R A B H : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing H]
  [_root_.Bialgebra R A] [_root_.Bialgebra R B] [_root_.Bialgebra R H]
  (f : A →ₐc[R] H) (g : B →ₐc[R] H)

namespace Bialgebra.TensorProduct

/-- Multiplication after the tensor product of two bialgebra maps restricts to the first
map on the left factor. -/
theorem mulBialgHom_comp_map_comp_includeLeft :
    ((Bialgebra.mulBialgHom R H).comp (Bialgebra.TensorProduct.map f g)).comp includeLeft = f := by
  rw [BialgHom.comp_assoc, map_comp_includeLeft]
  ext x
  simp [Bialgebra.coe_mulBialgHom]

/-- Multiplication after the tensor product of two bialgebra maps restricts to the second
map on the right factor. -/
theorem mulBialgHom_comp_map_comp_includeRight :
    ((Bialgebra.mulBialgHom R H).comp (Bialgebra.TensorProduct.map f g)).comp includeRight = g := by
  rw [BialgHom.comp_assoc, map_comp_includeRight]
  ext x
  simp [Bialgebra.coe_mulBialgHom]

end Bialgebra.TensorProduct

open TauCeti.Bialgebra.TensorProduct

variable {D : Type*} [CommRing D] [Algebra R D]

/-- The differential of a pair of maps to affine monoids is surjective precisely when
their two differentials are jointly surjective. -/
theorem surjective_derivationCompLieHom_mulBialgHom_comp_map_iff :
    Surjective (derivationCompLieHom (B := D)
      ((Bialgebra.mulBialgHom R H).comp (Bialgebra.TensorProduct.map f g))) ↔
      Surjective ((derivationCompLieHom (B := D) f).prod (derivationCompLieHom (B := D) g)) := by
  let p := (Bialgebra.mulBialgHom R H).comp (Bialgebra.TensorProduct.map f g)
  set e := Derivation.tensorProductLieEquiv (R := R) (B := D) (H₁ := A) (H₂ := B) with he_def
  have he : e ∘ derivationCompLieHom (B := D) p =
      ⇑((derivationCompLieHom (B := D) f).prod (derivationCompLieHom (B := D) g)) := by
    funext x
    rw [Function.comp_apply, LieHom.prod_apply, he_def, Derivation.tensorProductLieEquiv_apply]
    simp only [← derivationCompLieHom_apply, ← LieHom.comp_apply,
      ← derivationCompLieHom_comp, p, mulBialgHom_comp_map_comp_includeLeft,
      mulBialgHom_comp_map_comp_includeRight]
  rw [← he]
  exact (EquivLike.comp_surjective _ e).symm

/-- A point evaluated on the product morphism gives the pair of its two images. -/
theorem AffineGroup.Product.pointsMulEquiv_mapDomain_mulBialgHom_comp_map
    (x : WithConv (H →ₐ[R] D)) :
    pointsMulEquiv (BialgHom.mapDomain
      ((Bialgebra.mulBialgHom R H).comp (Bialgebra.TensorProduct.map f g)) x) =
      ((BialgHom.mapDomain f).prod (BialgHom.mapDomain g)) x := by
  rw [pointsMulEquiv_apply, MonoidHom.prod_apply]
  simp only [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
    mulBialgHom_comp_map_comp_includeLeft, mulBialgHom_comp_map_comp_includeRight]

end Product

end TauCeti

namespace TauCeti.CommHopfAlgCat

universe u v

variable {k : Type u} [Field k] [CharZero k]
  {D : Type*} [CommRing D] [Algebra k D] [Nontrivial D]

/-- Surjectivity of the differential with coefficients in a nonzero algebra forces
dominance when the target group is geometrically connected and of finite type. -/
theorem injective_of_surjective_differential
    {A : _root_.CommHopfAlgCat.{v} k} [Algebra.FiniteType k A]
    {H : Type*} [CommRing H] [_root_.HopfAlgebra k H]
    (hA : geometricallyConnectedCommHopfAlgProperty k A)
    (f : A →ₐc[k] H) (hd : Surjective (derivationCompLieHom (B := D) f)) :
    Injective f := by
  rw [← HopfIdeal.ker_eq_bot_iff]
  apply HopfIdeal.eq_bot_of_lieSubalgebra_eq_top_of_charZero hA
  apply top_unique
  intro d _
  rw [HopfIdeal.mem_lieSubalgebra_iff]
  intro x hx
  obtain ⟨y, hy⟩ := hd (Derivation.mapValue (Algebra.ofId k D) d)
  have he := DFunLike.congr_fun hy x
  rw [derivationCompLieHom_apply, derivationComp_apply, Derivation.mapValue_apply] at he
  have hx' : f.toAlgHom x = 0 := (HopfIdeal.mem_ker f).mp hx
  rw [hx', map_zero] at he
  exact (Algebra.ofId k D).injective (he.symm.trans (map_zero _).symm)

/-- For maps to two geometrically connected groups of finite type in characteristic
zero, joint surjectivity of the differentials implies joint surjectivity on geometric
points. The two maps may have different targets. -/
theorem surjective_prod_mapDomain_of_surjective_differential
    {A B H : _root_.CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k A] [Algebra.FiniteType k B] [Algebra.FiniteType k H]
    (hA : geometricallyConnectedCommHopfAlgProperty k A)
    (hB : geometricallyConnectedCommHopfAlgProperty k B)
    (f : A →ₐc[k] H) (g : B →ₐc[k] H)
    (hd : Surjective ((derivationCompLieHom (B := D) f).prod (derivationCompLieHom (B := D) g)))
    (L : Type*) [Field L] [Algebra k L] [IsAlgClosed L] :
    Surjective ((BialgHom.mapDomain (A := L) f).prod (BialgHom.mapDomain (A := L) g)) := by
  let p := (Bialgebra.mulBialgHom k H).comp (Bialgebra.TensorProduct.map f g)
  have hdp := (surjective_derivationCompLieHom_mulBialgHom_comp_map_iff f g).mpr hd
  have : Algebra.FiniteType k (A ⊗[k] B) :=
    FiniteTypeCommHopfAlgCat.tensorProduct_finiteType _ _
  have hi := injective_of_surjective_differential
    (geometricallyConnectedCommHopfAlgProperty.tensorProduct _ _ hA hB) p hdp
  have hp := mapDomain_surjective_of_injective L (_root_.CommHopfAlgCat.ofHom p) hi
  rw [_root_.CommHopfAlgCat.hom_ofHom] at hp
  intro z
  obtain ⟨x, hx⟩ := hp (AffineGroup.Product.pointsMulEquiv.symm z)
  refine ⟨x, ?_⟩
  rw [← AffineGroup.Product.pointsMulEquiv_mapDomain_mulBialgHom_comp_map, hx,
    MulEquiv.apply_symm_apply]

end TauCeti.CommHopfAlgCat
