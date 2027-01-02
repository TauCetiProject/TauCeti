/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph, The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.Bialgebra.GroupLike
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.Algebra.Bialgebra.GroupLike.Map
public import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarAut
import TauCeti.Algebra.Bialgebra.GaloisDescent
import TauCeti.Algebra.Bialgebra.GroupLike.Lift
import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower
import TauCeti.Algebra.Coalgebra.GroupLike.BaseChange
import TauCeti.RingTheory.Flat.Amitsur.Basic

/-!
# Descent of group-like elements and of homomorphisms between bialgebras spanned by them

Let `A` and `B` be commutative bialgebras over a domain `R`, both spanned by their group-like
elements. For an extension `K` of `R` with connected spectrum, extending scalars creates no new
group-like elements, so a bialgebra homomorphism `K ⊗[R] A → K ⊗[R] B` is determined by a
homomorphism between the groups of group-like elements over `R`, and is therefore the base change of
a homomorphism `A → B`. For affine groups this says that homomorphisms between split groups of
multiplicative type are insensitive to extension of the base.

Over a Galois extension `L / k` it is enough that `L ⊗[k] A` is spanned by its group-like elements,
and `B` can be any bialgebra: the morphisms `A → B` over `k` are the Galois-equivariant
homomorphisms from the group-like elements of `L ⊗[k] A` to those of `L ⊗[k] B`.

Let `R → S` be a faithfully flat extension of a ring to a domain such that `S ⊗[R] S` has connected
spectrum. If `S ⊗[R] A` is torsion-free over `S` and spanned by its group-like elements, these
descend to `A`. The condition on `S ⊗[R] S` holds for a purely inseparable extension of fields,
where it is a local ring (`TauCeti.IsPurelyInseparable.isLocalRing_tensorProduct`), so a group of
multiplicative type split by a purely inseparable extension is already split. It also holds for a
finite totally ramified extension of discrete valuation rings. The two pullbacks of a group-like
element to the tensor square agree, because `S ⊗[R] A`, being spanned by its group-like elements,
acquires no new ones in an extension with connected spectrum. Exactness of the Amitsur complex
(`Module.FaithfullyFlat.exact_mk_one_lTensor_sub_mk_one`) then descends its coefficients.

## Main results

* `TauCeti.exists_tensorProductMap_eq_of_span_groupLike_eq_top`: the descent of homomorphisms.
* `TauCeti.groupLikeBaseChange_bijective_of_connectedSpace_tensorProduct`,
  `TauCeti.span_groupLike_eq_top_of_connectedSpace_tensorProduct`: descent of group-like elements,
  and of the property that they span, along an extension with connected tensor square.
* `BialgHom.mapGroupLike_tensorProductMap_injective`: a morphism is determined by its values on the
  group-like elements of a scalar extension which they span.
* `BialgHom.exists_mapGroupLike_tensorProductMap_eq`: equivariant homomorphisms of group-like
  elements descend along a Galois extension.
* `TauCeti.bialgHomEquivGaloisEquivariant`: Galois descent of homomorphisms of group-like elements.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 12; Theorem 12.18 and Corollary 12.20 for purely
  inseparable extensions.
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

/-! ### Faithfully flat descent of characters -/

section ConnectedTensorSquare

variable {R S A : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
  [ConnectedSpace (PrimeSpectrum (S ⊗[R] S))] [CommRing A] [Bialgebra R A]
  [Module.IsTorsionFree S (S ⊗[R] A)]

/-- The two pullbacks of a character of a split bialgebra to the tensor square of the extension
agree if the tensor square has connected spectrum. -/
private theorem map_includeLeft_val_eq_map_includeRight_val
    (hspan : Submodule.span S
      (Set.range (_root_.GroupLike.val (R := S) (A := S ⊗[R] A))) = ⊤)
    (g : _root_.GroupLike S (S ⊗[R] A)) :
    Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S) (AlgHom.id R A) g.val =
      Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S) (AlgHom.id R A) g.val := by
  let B := S ⊗[R] S
  have : ConnectedSpace (PrimeSpectrum B) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum (S ⊗[R] S)))
  let δ₁ := Algebra.TensorProduct.map
    (Algebra.TensorProduct.includeLeft : S →ₐ[R] B) (AlgHom.id R A)
  let δ₂ := Algebra.TensorProduct.map
    (Algebra.TensorProduct.includeRight : S →ₐ[R] B) (AlgHom.id R A)
  have hleftMap : IsScalarTower.toAlgHom R S B =
      (Algebra.TensorProduct.includeLeft : S →ₐ[R] B) := by
    ext l
    rfl
  -- Swapping the factors of `B` exchanges the pullbacks, so `δ₂ g` is a character over `B`.
  let σ : B ≃ₐ[R] B := Algebra.TensorProduct.comm R S S
  have hswap (x : S ⊗[R] A) : σ • δ₁ x = δ₂ x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, ScalarAut.smul_add_tensor, hx, hy]
    | tmul l a => simp [δ₁, δ₂, σ]
  have hg₂ : IsGroupLikeElem B (δ₂ g.val) := by
    rw [← hswap]
    apply ScalarAut.isGroupLikeElem_smul
    simpa only [val_groupLikeScalarTowerHom, hleftMap] using
      (groupLikeScalarTowerHom (k := R) (K := B) (A := A) g).isGroupLikeElem_val
  -- Rigidity over the connected spectrum of `B`: it is the first pullback of a character `h`.
  obtain ⟨h, hh⟩ := (groupLikeScalarTowerEquiv (K := B) hspan).surjective ⟨δ₂ g.val, hg₂⟩
  have heq : δ₁ h.val = δ₂ g.val := by
    simpa only [val_groupLikeScalarTowerEquiv, hleftMap] using congrArg _root_.GroupLike.val hh
  -- Multiplication `B → S` retracts both pullbacks, which identifies `h` with `g`.
  let q := Algebra.TensorProduct.map (Algebra.TensorProduct.lmul' R (S := S)) (AlgHom.id R A)
  have hq₁ : q.comp δ₁ = AlgHom.id R (S ⊗[R] A) := by
    rw [← Algebra.TensorProduct.map_comp, Algebra.TensorProduct.lmul'_comp_includeLeft,
      AlgHom.comp_id, Algebra.TensorProduct.map_id]
  have hq₂ : q.comp δ₂ = AlgHom.id R (S ⊗[R] A) := by
    rw [← Algebra.TensorProduct.map_comp, Algebra.TensorProduct.lmul'_comp_includeRight,
      AlgHom.comp_id, Algebra.TensorProduct.map_id]
  have hhg : h.val = g.val := by
    simpa only [← AlgHom.comp_apply, hq₁, hq₂, AlgHom.id_apply] using congrArg q heq
  rwa [hhg] at heq

/-- **Characters descend along a faithfully flat extension with connected tensor square.** Let
`R → S` be faithfully flat, `S` a domain, `Spec (S ⊗[R] S)` connected and `S ⊗[R] A` torsion-free
over `S`. If the group-like elements of `S ⊗[R] A` span it, then each of them comes from
a unique group-like element of `A`. -/
theorem groupLikeBaseChange_bijective_of_connectedSpace_tensorProduct [Module.FaithfullyFlat R S]
    (hspan : Submodule.span S
      (Set.range (_root_.GroupLike.val (R := S) (A := S ⊗[R] A))) = ⊤) :
    Function.Bijective (groupLikeBaseChange (R := R) (K := S) (A := A)) := by
  refine ⟨groupLikeBaseChange_injective, fun g ↦ ?_⟩
  -- Reassociate the two pullbacks of `g` into the Amitsur complex of `R → S`.
  let e := TensorProduct.assoc R S S A
  have h₁ (x : S ⊗[R] A) :
      e (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S) (AlgHom.id R A) x) =
        (TensorProduct.mk R S A 1).lTensor S x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul l a => simp [e]
  have h₂ (x : S ⊗[R] A) :
      e (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S) (AlgHom.id R A) x) =
        TensorProduct.mk R S (S ⊗[R] A) 1 x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul l a => simp [e]
  have hg : Amitsur.d₀ S A g.val = 0 := by
    rw [Amitsur.d₀_def, LinearMap.sub_apply, sub_eq_zero, ← h₁, ← h₂,
      map_includeLeft_val_eq_map_includeRight_val hspan g]
  -- Amitsur exactness descends the coefficients of `g`.
  obtain ⟨a, ha⟩ := (Module.FaithfullyFlat.exact_mk_one_lTensor_sub_mk_one S A g.val).mp hg
  rw [TensorProduct.mk_apply] at ha
  have hga : IsGroupLikeElem R a := by
    rw [← isGroupLikeElem_one_tmul_iff (K := S), ha]
    exact g.isGroupLikeElem_val
  exact ⟨⟨a, hga⟩, _root_.GroupLike.val_injective
    (by simpa only [val_groupLikeBaseChange] using ha)⟩

/-- **Splitting descends along a faithfully flat extension with connected tensor square.** Let
`R → S` be faithfully flat, `S` a domain, `Spec (S ⊗[R] S)` connected and `S ⊗[R] A` torsion-free
over `S`. If the group-like elements of `S ⊗[R] A` span it, then those of `A` span `A`. -/
theorem span_groupLike_eq_top_of_connectedSpace_tensorProduct [Module.FaithfullyFlat R S]
    (hspan : Submodule.span S
      (Set.range (_root_.GroupLike.val (R := S) (A := S ⊗[R] A))) = ⊤) :
    Submodule.span R (Set.range (_root_.GroupLike.val (R := R) (A := A))) = ⊤ :=
  span_groupLike_eq_top_of_surjective
    (groupLikeBaseChange_bijective_of_connectedSpace_tensorProduct hspan).surjective hspan

end ConnectedTensorSquare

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
