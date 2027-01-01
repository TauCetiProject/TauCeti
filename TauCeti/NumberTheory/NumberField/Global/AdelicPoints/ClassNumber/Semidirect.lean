/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Complement
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.Functoriality
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.StrongApproximation.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.MultiplicativeType

/-!
# Class numbers of semidirect products

Let `R` be a Dedekind domain with fraction field `K`, and let `G = N ⋊ L` be an affine group over
`K` such that `N` has strong approximation with respect to the infinite places. In characteristic
zero every unipotent group `N` qualifies
(`TauCeti.unipotentCommHopfAlgProperty.hasStrongApproximation`), and so does `SLₙ` over every `K`
(`TauCeti.AdelicPoints.hasStrongApproximation_specialLinear`). Let `U` be an open subgroup of
`G(𝔸_{K,f})`. This file proves that every double coset in `G(K)\G(𝔸_{K,f})/U` meets
`L(𝔸_{K,f})`. So the map

`L(K)\L(𝔸_{K,f})/(U ∩ L(𝔸_{K,f})) → G(K)\G(𝔸_{K,f})/U`

is surjective, and the class set of `G` at level `U` is finite if that of `L` at level
`U ∩ L(𝔸_{K,f})` is.

For the proof, write `x ∈ G(𝔸_{K,f})` as `n l` with `n ∈ N(𝔸_{K,f})` and `l ∈ L(𝔸_{K,f})`. The
elements `n'` of `N(𝔸_{K,f})` with `l⁻¹ n' l ∈ U` form an open subgroup, so `n = γ n'` with
`γ ∈ N(K)` and `n'` in this subgroup, and `x = γ l (l⁻¹ n' l) ∈ G(K) l U`.

The semidirect product is given in one of three ways:

* by homomorphisms `N → G` and `L → G` with `G(𝔸_{K,f}) = N(𝔸_{K,f}) L(𝔸_{K,f})`;
* by a homomorphism `G → L` with a section, where `N` is its kernel;
* by a normal closed subgroup `N` and a complement `L`, in the sense of
  `TauCeti.HopfIdeal.IsComplement`.

## Main results

* `TauCeti.AdelicPoints.ClassSet.map_surjective_of_hasStrongApproximation`,
  `TauCeti.AdelicPoints.ClassSet.map_surjective_of_leftInverse`,
  `TauCeti.AdelicPoints.ClassSet.map_surjective_of_isComplement`: every double coset meets `L`, in
  each of the three settings.
* `TauCeti.AdelicPoints.ClassSet.map_bijective_of_leftInverse`: the class sets of `G` and `L`
  agree at levels compatible with the projection `G → L`.
* `TauCeti.AdelicPoints.finite_classSet_of_leftInverse`,
  `TauCeti.AdelicPoints.finite_classSet_of_isComplement`: if the class set of `L` is finite, then
  so is that of `G`.
* `TauCeti.AdelicPoints.finite_classSet_of_isComplement_of_multiplicativeType`: over a number field,
  the class sets of `G` are finite when `L` is of multiplicative type, for instance a torus.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), Proposition 2.7, p. 13, for unipotent `N`.
-/

public section

open IsDedekindDomain
open scoped Pointwise

universe u v

namespace TauCeti.AdelicPoints

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-! ### Complements of a subgroup with strong approximation -/

/-- Let `N → G` and `L → G` be homomorphisms of affine groups, with coordinate maps `φ` and `ψ`,
such that `G(𝔸_{K,f}) = N(𝔸_{K,f}) L(𝔸_{K,f})`. If `N` has strong approximation with respect to the
infinite places and `U` is an open subgroup of `G(𝔸_{K,f})`, then every double coset in
`G(K)\G(𝔸_{K,f})/U` meets the image of `L(𝔸_{K,f})`. -/
theorem ClassSet.map_surjective_of_hasStrongApproximation {K H HN HL : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] [Semiring H] [HopfAlgebra K H] [CommRing HN]
    [HopfAlgebra K HN] [Semiring HL] [HopfAlgebra K HL] (hN : HasStrongApproximation R K HN ∅)
    (φ : H →ₐc[K] HN) (ψ : H →ₐc[K] HL)
    (hφψ : ((BialgHom.mapDomain (A := FiniteAdeleRing R K) φ).range :
        Set (FiniteAdelicPoints R K H)) *
      ((BialgHom.mapDomain (A := FiniteAdeleRing R K) ψ).range :
        Set (FiniteAdelicPoints R K H)) = Set.univ)
    {U : Subgroup (FiniteAdelicPoints R K H)} (hU : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    {V : Subgroup (FiniteAdelicPoints R K HL)} (hV : V ≤ U.comap (BialgHom.mapDomain ψ)) :
    Function.Surjective (ClassSet.map ψ hV) := by
  rw [ClassSet.map_def]
  exact DoubleCoset.quotientMap_surjective_of_denseRange (hasStrongApproximation_empty_iff.1 hN)
    (BialgHom.continuous_mapDomain φ) hφψ (H' := (finiteDiagonal R K H).range)
    (fun g ↦ range_finiteDiagonal_le_comap_mapDomain R φ ⟨g, rfl⟩) hU _ hV

/-! ### Split extensions -/

section LeftInverse

variable {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K]
  {G L : _root_.CommHopfAlgCat.{u} K} {p : L ⟶ G} {s : G ⟶ L}

/-- Let `G → L` be a homomorphism of affine groups with a section `L → G`; on coordinates,
`p : O(L) → O(G)` and `s : O(G) → O(L)` with `s ∘ p = id`. If the kernel of `G → L` has strong
approximation with respect to the infinite places, then every double coset in
`G(K)\G(𝔸_{K,f})/U`, for `U` open, meets the image of `L(𝔸_{K,f})`. -/
theorem ClassSet.map_surjective_of_leftInverse (hsp : Function.LeftInverse s.hom p.hom)
    (hN : HasStrongApproximation R K
      (CommHopfAlgCat.quotient G (CommHopfAlgCat.kernelHopfIdeal p)) ∅)
    {U : Subgroup (FiniteAdelicPoints R K G)} (hU : IsOpen (U : Set (FiniteAdelicPoints R K G)))
    {V : Subgroup (FiniteAdelicPoints R K L)} (hV : V ≤ U.comap (BialgHom.mapDomain s.hom)) :
    Function.Surjective (ClassSet.map s.hom hV) := by
  refine ClassSet.map_surjective_of_hasStrongApproximation hN
    (CommHopfAlgCat.mkQuotient G (CommHopfAlgCat.kernelHopfIdeal p)).hom s.hom
    (Set.eq_univ_of_forall fun x ↦ ?_) hU hV
  -- The points `x` and `y = s(p(x))` have the same image in `L`, so `x y⁻¹` lies in the kernel.
  let y := BialgHom.mapDomain s.hom (BialgHom.mapDomain p.hom x)
  have hy : BialgHom.mapDomain p.hom x = BialgHom.mapDomain p.hom y := by
    have h : s.hom.comp p.hom = .id K L := BialgHom.ext hsp
    rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, h, BialgHom.mapDomain_id,
      MonoidHom.id_apply]
  refine ⟨x * y⁻¹, ?_, y, ⟨_, rfl⟩, inv_mul_cancel_right _ _⟩
  rw [MonoidHom.coe_range, CommHopfAlgCat.range_mapDomain_mkQuotient]
  exact (CommHopfAlgCat.mul_inv_mem_quotientPointsSubgroup_kernelHopfIdeal_iff p).2 hy

/-- Let `G → L` be a homomorphism of affine groups with a section `L → G`, and suppose that its
kernel has strong approximation with respect to the infinite places. If `G → L` carries the open
subgroup `U` of `G(𝔸_{K,f})` into `V`, and the section carries `V` into `U`, then the class sets of
`L` at level `V` and of `G` at level `U` agree. -/
theorem ClassSet.map_bijective_of_leftInverse (hsp : Function.LeftInverse s.hom p.hom)
    (hN : HasStrongApproximation R K
      (CommHopfAlgCat.quotient G (CommHopfAlgCat.kernelHopfIdeal p)) ∅)
    {U : Subgroup (FiniteAdelicPoints R K G)} (hU : IsOpen (U : Set (FiniteAdelicPoints R K G)))
    {V : Subgroup (FiniteAdelicPoints R K L)} (hV : V ≤ U.comap (BialgHom.mapDomain s.hom))
    (hUV : U ≤ V.comap (BialgHom.mapDomain p.hom)) :
    Function.Bijective (ClassSet.map s.hom hV) :=
  ⟨map_injective_of_leftInverse hsp hV hUV, map_surjective_of_leftInverse hsp hN hU hV⟩

/-- Let `G → L` be a homomorphism of affine groups with a section `L → G`, and suppose that its
kernel has strong approximation with respect to the infinite places. Let `U` be an open subgroup of
`G(𝔸_{K,f})`. If the class set of `L` at the preimage of `U` is finite, then so is the class set of
`G` at `U`. -/
theorem finite_classSet_of_leftInverse (hsp : Function.LeftInverse s.hom p.hom)
    (hN : HasStrongApproximation R K
      (CommHopfAlgCat.quotient G (CommHopfAlgCat.kernelHopfIdeal p)) ∅)
    {U : Subgroup (FiniteAdelicPoints R K G)} (hU : IsOpen (U : Set (FiniteAdelicPoints R K G)))
    [Finite (ClassSet (U.comap (BialgHom.mapDomain s.hom)))] : Finite (ClassSet U) :=
  .of_surjective _ (ClassSet.map_surjective_of_leftInverse hsp hN hU le_rfl)

end LeftInverse

/-! ### Complements of a normal closed subgroup -/

section IsComplement

variable {F : Type u} [Field F] [Algebra R F] [IsFractionRing R F]

/-- Let `L` be a complement of a normal closed subgroup `N` of an affine group `G`. If `N` has
strong approximation with respect to the infinite places, then every double coset in
`G(F)\G(𝔸_{F,f})/U`, for `U` open, meets `L(𝔸_{F,f})`. -/
theorem ClassSet.map_surjective_of_isComplement {G : _root_.CommHopfAlgCat.{u} F}
    {I J : HopfIdeal F G} (hIJ : I.IsComplement J) (hI : I.IsNormal)
    (hN : HasStrongApproximation R F (CommHopfAlgCat.quotient G I) ∅)
    {U : Subgroup (FiniteAdelicPoints R F G)} (hU : IsOpen (U : Set (FiniteAdelicPoints R F G)))
    {V : Subgroup (FiniteAdelicPoints R F (CommHopfAlgCat.quotient G J))}
    (hV : V ≤ U.comap (BialgHom.mapDomain (CommHopfAlgCat.mkQuotient G J).hom)) :
    Function.Surjective (ClassSet.map (CommHopfAlgCat.mkQuotient G J).hom hV) := by
  refine ClassSet.map_surjective_of_hasStrongApproximation hN
    (CommHopfAlgCat.mkQuotient G I).hom _ ?_ hU hV
  rw [MonoidHom.coe_range, MonoidHom.coe_range, CommHopfAlgCat.range_mapDomain_mkQuotient,
    CommHopfAlgCat.range_mapDomain_mkQuotient]
  exact (hIJ.isComplement'_quotientPointsSubgroup
    hI.toIdeal_eq_span_coinvariants_counit_eq_zero _).symm.mul_eq

/-- Let `L` be a complement of a normal closed subgroup `N` of an affine group `G`, where `N` has
strong approximation with respect to the infinite places, and let `U` be an open subgroup of
`G(𝔸_{F,f})`. If the class set of `L` at level `U ∩ L(𝔸_{F,f})` is finite, then so is the class set
of `G` at level `U`. -/
theorem finite_classSet_of_isComplement {G : _root_.CommHopfAlgCat.{u} F}
    {I J : HopfIdeal F G} (hIJ : I.IsComplement J) (hI : I.IsNormal)
    (hN : HasStrongApproximation R F (CommHopfAlgCat.quotient G I) ∅)
    {U : Subgroup (FiniteAdelicPoints R F G)} (hU : IsOpen (U : Set (FiniteAdelicPoints R F G)))
    [Finite (ClassSet (U.comap (BialgHom.mapDomain (CommHopfAlgCat.mkQuotient G J).hom)))] :
    Finite (ClassSet U) :=
  .of_surjective _ (ClassSet.map_surjective_of_isComplement hIJ hI hN hU le_rfl)

/-- Let `G` be an affine group of finite type over a number field `F`, with a normal closed subgroup
`N` that has strong approximation with respect to the infinite places, for instance a unipotent one.
If `N` has a complement of multiplicative type, for instance a torus, then the class set
`G(F)\G(𝔸_{F,f})/U` is finite for every open subgroup `U`. -/
theorem finite_classSet_of_isComplement_of_multiplicativeType [NumberField F]
    [Algebra.IsIntegral ℤ R] {G : FiniteTypeCommHopfAlgCat.{u, u} F} {I J : HopfIdeal F G}
    (hIJ : I.IsComplement J) (hI : I.IsNormal)
    (hN : HasStrongApproximation R F (CommHopfAlgCat.quotient G.obj I) ∅)
    (hJ : multiplicativeTypeCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.quotient G J))
    {U : Subgroup (FiniteAdelicPoints R F G)} (hU : IsOpen (U : Set (FiniteAdelicPoints R F G))) :
    Finite (ClassSet U) := by
  have : Finite (ClassSet (U.comap (BialgHom.mapDomain (CommHopfAlgCat.mkQuotient G.obj J).hom))) :=
    finite_doubleCosetQuotient_finiteDiagonal R hJ
      (hU.preimage (BialgHom.continuous_mapDomain (CommHopfAlgCat.mkQuotient G.obj J).hom))
  exact finite_classSet_of_isComplement (G := G.obj) hIJ hI hN hU

end IsComplement

end TauCeti.AdelicPoints
