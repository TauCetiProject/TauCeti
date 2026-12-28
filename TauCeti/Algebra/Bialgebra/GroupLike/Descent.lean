/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.Bialgebra.GroupLike
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.Algebra.Bialgebra.GroupLike.Map
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarAut
import TauCeti.Algebra.Bialgebra.GaloisDescent
import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange
import TauCeti.Algebra.Bialgebra.GroupLike.Lift

/-!
# Descent of homomorphisms between bialgebras spanned by group-like elements

Let `A` and `B` be commutative bialgebras over a domain `R`, both spanned by their group-like
elements. For an extension `K` of `R` with connected spectrum, extending scalars creates no new
group-like elements, so a bialgebra homomorphism `K ⊗[R] A → K ⊗[R] B` is determined by a
homomorphism between the groups of group-like elements over `R`, and is therefore the base change of
a homomorphism `A → B`. For affine groups this says that homomorphisms between split groups of
multiplicative type are insensitive to extension of the base.

Over a Galois extension `L / k` it is enough that `L ⊗[k] A` is spanned by its group-like elements,
and `B` can be any bialgebra: the morphisms `A → B` over `k` are the Galois-equivariant
homomorphisms from the group-like elements of `L ⊗[k] A` to those of `L ⊗[k] B`.

## Main results

* `TauCeti.exists_tensorProductMap_eq_of_span_groupLike_eq_top`: the descent of homomorphisms.
* `BialgHom.mapGroupLike_tensorProductMap_injective`: a morphism is determined by its values on the
  group-like elements of a scalar extension which they span.
* `BialgHom.exists_mapGroupLike_tensorProductMap_eq`: equivariant homomorphisms of group-like
  elements descend along a Galois extension.
* `TauCeti.bialgHomEquivGaloisEquivariant`: Galois descent of homomorphisms of group-like elements.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 12.
-/

public section

open scoped TensorProduct

namespace TauCeti

/-- **Homomorphisms between bialgebras spanned by group-like elements descend**: over a domain `R`,
a homomorphism between their base changes to an extension with connected spectrum is the base change
of a homomorphism over `R`. -/
theorem exists_tensorProductMap_eq_of_span_groupLike_eq_top {R K A B : Type*} [CommRing R]
    [IsDomain R] [CommRing K] [Algebra R K] [ConnectedSpace (PrimeSpectrum K)]
    [CommRing A] [Bialgebra R A] [Module.IsTorsionFree R A]
    [CommRing B] [Bialgebra R B] [Module.IsTorsionFree R B]
    (hA : Submodule.span R (Set.range (GroupLike.val (R := R) (A := A))) = ⊤)
    (hB : Submodule.span R (Set.range (GroupLike.val (R := R) (A := B))) = ⊤)
    (f : K ⊗[R] A →ₐc[K] K ⊗[R] B) :
    ∃ g : A →ₐc[R] B, Bialgebra.TensorProduct.map (BialgHom.id K K) g = f := by
  let φ : GroupLike R A →* GroupLike R B :=
    (groupLikeBaseChangeEquiv (K := K) hB).symm.toMonoidHom.comp
      (f.mapGroupLike.comp groupLikeBaseChange)
  let g := φ.liftBialgHom linearIndep_groupLikeVal hA
  -- Both sides are linear in the element of `A`, so they are compared on group-like elements.
  have hg : (TensorProduct.mk R K B 1).comp (g : A →ₗ[R] B) =
      ((f : K ⊗[R] A →ₗ[K] K ⊗[R] B).restrictScalars R).comp (TensorProduct.mk R K A 1) :=
    LinearMap.ext_on_range hA fun χ ↦ by simp [g, φ]
  refine ⟨g, BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext (by ext) ?_)⟩
  exact AlgHom.ext fun x ↦ by simpa using LinearMap.congr_fun hg x

end TauCeti

/-- If `L ⊗[k] A` is spanned by its group-like elements, then a morphism `A → B` is determined by
the map it induces from these to the group-like elements of `L ⊗[k] B`. -/
theorem BialgHom.mapGroupLike_tensorProductMap_injective {k L A B : Type*} [CommSemiring k]
    [CommSemiring L] [Algebra k L] [FaithfulSMul k L] [Semiring A] [Bialgebra k A] [Semiring B]
    [Bialgebra k B] [Module.Flat k B]
    (hA : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] A))) = ⊤) :
    Function.Injective fun F : A →ₐc[k] B ↦
      (Bialgebra.TensorProduct.map (BialgHom.id L L) F).mapGroupLike := by
  intro F G h
  have hmap : (Bialgebra.TensorProduct.map (BialgHom.id L L) F : L ⊗[k] A →ₗ[L] L ⊗[k] B) =
      (Bialgebra.TensorProduct.map (BialgHom.id L L) G : L ⊗[k] A →ₗ[L] L ⊗[k] B) :=
    LinearMap.ext_on_range hA fun χ ↦ by
      simpa using congrArg GroupLike.val (DFunLike.congr_fun h χ)
  refine BialgHom.ext fun x ↦
    Algebra.TensorProduct.includeRight_injective (A := L) (FaithfulSMul.algebraMap_injective k L) ?_
  simpa using LinearMap.congr_fun hmap (1 ⊗ₜ x)

/-- Let `L / k` be Galois and let `L ⊗[k] A` be spanned by its group-like elements. Then every
Galois-equivariant homomorphism from these to the group-like elements of `L ⊗[k] B` is induced by a
morphism `A → B` over `k`. -/
theorem BialgHom.exists_mapGroupLike_tensorProductMap_eq {k L A B : Type*} [Field k] [Field L]
    [Algebra k L] [IsGalois k L] [Semiring A] [Bialgebra k A] [Semiring B] [Bialgebra k B]
    (hA : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] A))) = ⊤)
    (φ : GroupLike L (L ⊗[k] A) →* GroupLike L (L ⊗[k] B))
    (hφ : ∀ (σ : L ≃ₐ[k] L) χ, φ (σ • χ) = σ • φ χ) :
    ∃ F : A →ₐc[k] B, (Bialgebra.TensorProduct.map (BialgHom.id L L) F).mapGroupLike = φ := by
  -- Extend `φ` linearly over `L`, then descend the extension along `L / k`.
  let G := φ.liftBialgHom linearIndep_groupLikeVal hA
  have hG : G.mapGroupLike = φ := φ.mapGroupLike_liftBialgHom linearIndep_groupLikeVal hA
  have hequiv (σ : L ≃ₐ[k] L) (x : L ⊗[k] A) :
      G (TensorProduct.map σ.toLinearMap LinearMap.id x) =
        TensorProduct.map σ.toLinearMap LinearMap.id (G x) := by
    rw [TauCeti.ScalarAut.tensorProductMap_eq_smul, TauCeti.ScalarAut.tensorProductMap_eq_smul]
    exact (G.map_smul_iff_groupLike hA σ).mpr (fun χ ↦ by rw [hG, hφ]) x
  -- This group structure serves only to find that `B` is free, which the descent needs.
  let := Module.addCommMonoidToAddCommGroup k (M := B)
  have : Module.Free k B := .of_divisionRing k B
  exact ⟨G.galoisDescend hequiv, by rw [map_galoisDescend, hG]⟩

namespace TauCeti

variable {k L A : Type*} (B : Type*) [Field k] [Field L] [Algebra k L] [IsGalois k L]
  [Semiring A] [Bialgebra k A] [Semiring B] [Bialgebra k B]

/-- **Galois descent of homomorphisms of group-like elements.** Let `L / k` be Galois and let
`L ⊗[k] A` be spanned by its group-like elements. The bialgebra morphisms `A → B` over `k` are the
Galois-equivariant homomorphisms from the group-like elements of `L ⊗[k] A` to those of
`L ⊗[k] B`. -/
noncomputable def bialgHomEquivGaloisEquivariant
    (hA : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] A))) = ⊤) :
    (A →ₐc[k] B) ≃ {φ : GroupLike L (L ⊗[k] A) →* GroupLike L (L ⊗[k] B) //
      ∀ (σ : L ≃ₐ[k] L) χ, φ (σ • χ) = σ • φ χ} :=
  -- This group structure serves only to find `Module.Flat k B`, which the injectivity needs:
  -- the instance for vector spaces asks for an additive group, and `B` is only a semiring.
  letI := Module.addCommMonoidToAddCommGroup k (M := B)
  .ofBijective
    (fun F ↦ ⟨(Bialgebra.TensorProduct.map (BialgHom.id L L) F).mapGroupLike,
      F.mapGroupLike_baseChangeMap_smul⟩)
    ⟨fun _ _ h ↦ BialgHom.mapGroupLike_tensorProductMap_injective hA (congrArg Subtype.val h),
      fun φ ↦ (BialgHom.exists_mapGroupLike_tensorProductMap_eq hA φ.val φ.property).imp
        fun _ ↦ Subtype.ext⟩

variable {B}

/-- The homomorphism of group-like elements corresponding to `F` is induced by the scalar extension
of `F`. -/
@[simp]
theorem coe_bialgHomEquivGaloisEquivariant_apply
    (hA : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] A))) = ⊤)
    (F : A →ₐc[k] B) :
    (bialgHomEquivGaloisEquivariant B hA F).val =
      (Bialgebra.TensorProduct.map (BialgHom.id L L) F).mapGroupLike :=
  (rfl)

/-- The scalar extension of the morphism corresponding to `φ` induces `φ` on group-like
elements. -/
@[simp]
theorem mapGroupLike_map_bialgHomEquivGaloisEquivariant_symm
    (hA : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] A))) = ⊤)
    (φ : {φ : GroupLike L (L ⊗[k] A) →* GroupLike L (L ⊗[k] B) //
      ∀ (σ : L ≃ₐ[k] L) χ, φ (σ • χ) = σ • φ χ}) :
    (Bialgebra.TensorProduct.map (BialgHom.id L L)
      ((bialgHomEquivGaloisEquivariant B hA).symm φ)).mapGroupLike = φ.val := by
  rw [← coe_bialgHomEquivGaloisEquivariant_apply hA, Equiv.apply_symm_apply]

end TauCeti
