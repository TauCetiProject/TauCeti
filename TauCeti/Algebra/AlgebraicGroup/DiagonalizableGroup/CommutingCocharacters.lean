/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RationalPoints
import TauCeti.RingTheory.LocalRing.Card

/-!
# Homomorphisms from split tori and commuting cocharacters

Let `M` be a free abelian group with a finite basis `b`, so that `D(M)` is a split torus whose
cocharacter lattice has the dual basis `bᵢ*`. A homomorphism from `D(M)` to an affine group `G` is
determined by its composites with the cocharacters `bᵢ*`, over every commutative ring. Over an
infinite field, cocharacters `γᵢ` of `G` whose values commute for different indices come from such a
homomorphism, which is given by `t ↦ ∏ᵢ γᵢ(t(bᵢ))`.

The product of the `γᵢ` in any fixed order is a morphism of schemes `D(M) → G` without any
assumption. It is multiplicative on rational points if the `γᵢ` commute there, and the rational
points of a split torus over an infinite field are dense.

## Main results

* `TauCeti.DiagonalizableGroup.prod_cocharPoints_coord`: a point of `D(M)` is the product of its
  coordinates.
* `BialgHom.ext_cocharacter_coord`: a homomorphism from `D(M)` is determined by its cocharacters for
  the dual of a basis.
* `BialgHom.existsUnique_cocharacter_coord_eq`: commuting cocharacters extend to a homomorphism from
  a split torus.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 12.
-/

public section

open WithConv

namespace BialgHom

open TauCeti TauCeti.DiagonalizableGroup TauCeti.HopfIdeal

section Ring

variable {R H M ι : Type*} [CommRing R] [CommRing H] [Bialgebra R H] [AddCommGroup M]

/-- **A point of `D(M)` is the product of its coordinates.** For a basis `b` of `M`, every point `t`
of `D(M)` is the product of the values of the dual cocharacters `bᵢ*` at the units `t(bᵢ)`. -/
theorem _root_.TauCeti.DiagonalizableGroup.prod_cocharPoints_coord [Fintype ι]
    (b : Module.Basis ι ℤ M) {A : Type*} [CommRing A] [Algebra R A]
    (t : WithConv (MonoidAlgebra R (Multiplicative M) →ₐ[R] A)) :
    ∏ i, cocharPoints (b.coord i).toAddMonoidHom.toMultiplicative
      ((pointsMulEquiv (R := R)).symm (zpowersHom Aˣ (pointsMulEquiv t (.ofAdd (b i))))) = t := by
  apply (pointsMulEquiv (R := R) (A := A)).injective
  rw [map_prod]
  refine MonoidHom.ext fun m ↦ ?_
  rw [_root_.prod_apply]
  simp only [pointsMulEquiv_cocharPoints_symm_zpowersHom, pairing_def]
  conv_rhs => rw [← ofAdd_toAdd m, ← b.sum_repr m.toAdd, ofAdd_sum, map_prod]
  simp [ofAdd_zsmul]

/-- **A homomorphism from `D(M)` is determined by its cocharacters for the dual of a basis of `M`**,
over every commutative ring. -/
theorem ext_cocharacter_coord [Finite ι] (b : Module.Basis ι ℤ M)
    {τ τ' : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
    (h : ∀ i, τ.cocharacter (b.coord i).toAddMonoidHom.toMultiplicative =
      τ'.cocharacter (b.coord i).toAddMonoidHom.toMultiplicative) : τ = τ' := by
  have := Fintype.ofFinite ι
  -- It suffices to compare the images of the universal point of `D(M)`.
  let t := toConv (AlgHom.id R (MonoidAlgebra R (Multiplicative M)))
  have key : t ∈ MonoidHom.eqLocusM τ.mapDomain τ'.mapDomain := by
    rw [← prod_cocharPoints_coord b t]
    refine Submonoid.prod_mem _ fun i _ ↦ ?_
    rw [MonoidHom.mem_eqLocusM, ← pointsHom_cocharacter, ← pointsHom_cocharacter, h]
  refine BialgHom.ext fun x ↦ ?_
  simpa [t, mapDomain_apply] using congrArg (fun p ↦ p.ofConv x) (MonoidHom.mem_eqLocusM.mp key)

end Ring

section Field

variable {k H M ι : Type*} [Field k] [Infinite k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup M]

/-- Cocharacters `γᵢ` with commuting values are the coordinates of a homomorphism `D(M) → G`, which
sends a rational point `t` to the product of the values `γᵢ(t(bᵢ))`. -/
private theorem exists_mapDomain_eq_noncommPiCoprod [Fintype ι] (b : Module.Basis ι ℤ M)
    (γ : ι → H →ₐc[k] LaurentPolynomial k)
    (hγ : Pairwise fun i j ↦ ∀ u v : kˣ,
      Commute (Cocharacter.pointsHom k (γ i) u) (Cocharacter.pointsHom k (γ j) v)) :
    ∃ τ : H →ₐc[k] MonoidAlgebra k (Multiplicative M),
      ∀ t : WithConv (MonoidAlgebra k (Multiplicative M) →ₐ[k] k),
        τ.mapDomain t = MonoidHom.noncommPiCoprod (fun i ↦ Cocharacter.pointsHom k (γ i)) hγ
          fun i ↦ pointsMulEquiv t (.ofAdd (b i)) := by
  classical
  have : Module.Free ℤ M := .of_basis b
  let A := MonoidAlgebra k (Multiplicative M)
  -- The morphism `D(M) → G` is the product of the `γᵢ(bᵢ)`, taken in a fixed order. It is a
  -- homomorphism because it is one on rational points, which are dense.
  let u (i : ι) : Aˣ := pointsMulEquiv (toConv (AlgHom.id k A)) (.ofAdd (b i))
  let g : WithConv (H →ₐ[k] A) :=
    (Finset.univ.toList.map fun i ↦ Cocharacter.pointsHom A (γ i) (u i)).prod
  let E : WithConv (A →ₐ[k] k) →* (ι → kˣ) :=
    MonoidHom.pi fun i ↦ (MonoidHom.eval (.ofAdd (b i))).comp pointsMulEquiv.toMonoidHom
  let F := (MonoidHom.noncommPiCoprod (fun i ↦ Cocharacter.pointsHom k (γ i)) hγ).comp E
  have hg (t : WithConv (A →ₐ[k] k)) : AlgHom.mapValue t.ofConv g = F t := by
    have hu (i : ι) : Units.map (t.ofConv : A →ₐ[k] k).toMonoidHom (u i) = E t i := by
      refine Units.ext ?_
      exact (congrArg t.ofConv (pointsMulEquiv_toConv_id_apply_coe _)).trans
        (charOfPoint_apply_coe t.ofConv _).symm
    have hc : ((Finset.univ.toList.toFinset : Finset ι) : Set ι).Pairwise
        (Function.onFun Commute fun i ↦ Cocharacter.pointsHom k (γ i) (E t i)) :=
      fun i _ j _ hij ↦ hγ hij _ _
    have hF : F t =
        (Finset.univ.toList.map fun i ↦ Cocharacter.pointsHom k (γ i) (E t i)).prod := by
      rw [MonoidHom.comp_apply, MonoidHom.noncommPiCoprod_apply,
        ← Finset.noncommProd_toFinset _ _ hc (Finset.nodup_toList _)]
      exact Finset.noncommProd_congr (Finset.toList_toFinset _).symm (fun _ _ ↦ rfl) _
    rw [hF, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
    rw [Function.comp_apply, Cocharacter.mapValue_pointsHom, ← hu]
  obtain ⟨τ, hτ⟩ := HopfIdeal.exists_bialgHom_toAlgHom_eq (S := ⊤)
    DiagonalizableGroup.vanishingIdeal_top g.ofConv (F.comp (Subgroup.subtype _)) fun t ↦ by
      rw [MonoidHom.comp_apply, Subgroup.subtype_apply, ← hg, AlgHom.mapValue_apply, ofConv_toConv]
  refine ⟨τ, fun t ↦ ?_⟩
  rw [BialgHom.mapDomain_apply, hτ, ← AlgHom.mapValue_apply, hg, MonoidHom.comp_apply]
  -- By definition, `E t` is the family of the values of `t` at the basis.
  rfl

/-- **Commuting cocharacters generate a torus.** Let `b` be a finite basis of `M`, and let `γᵢ` be
cocharacters of an affine group `G` over an infinite field, one for each basis vector, whose values
at rational points commute for different indices. Then there is exactly one homomorphism `D(M) → G`
whose cocharacter for the dual basis vector `bᵢ*` is `γᵢ` for every `i`. -/
theorem existsUnique_cocharacter_coord_eq [Finite ι] (b : Module.Basis ι ℤ M)
    (γ : ι → H →ₐc[k] LaurentPolynomial k)
    (hγ : Pairwise fun i j ↦ ∀ u v : kˣ,
      Commute (Cocharacter.pointsHom k (γ i) u) (Cocharacter.pointsHom k (γ j) v)) :
    ∃! τ : H →ₐc[k] MonoidAlgebra k (Multiplicative M),
      ∀ i, τ.cocharacter (b.coord i).toAddMonoidHom.toMultiplicative = γ i := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨τ, hτ⟩ := exists_mapDomain_eq_noncommPiCoprod b γ hγ
  have hτ' (i : ι) : τ.cocharacter (b.coord i).toAddMonoidHom.toMultiplicative = γ i := by
    refine Cocharacter.pointsHom_injective (A := k) (algebraMap k k).injective
      (MonoidHom.ext fun u ↦ ?_)
    have h : (fun j ↦ pointsMulEquiv (cocharPoints (b.coord i).toAddMonoidHom.toMultiplicative
        ((pointsMulEquiv (R := k)).symm (zpowersHom kˣ u))) (.ofAdd (b j))) = Pi.mulSingle i u := by
      ext j
      rw [pointsMulEquiv_cocharPoints_symm_zpowersHom, pairing_def]
      obtain rfl | hij := eq_or_ne j i <;> simp [*]
    rw [pointsHom_cocharacter, hτ, h, MonoidHom.noncommPiCoprod_mulSingle]
  exact ⟨τ, hτ', fun τ' h ↦ ext_cocharacter_coord b fun i ↦ (h i).trans (hτ' i).symm⟩

end Field

end BialgHom
