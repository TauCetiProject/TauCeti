/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
public import TauCeti.Algebra.Module.Lattice
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Minuscule.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Minuscule
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Centralizer
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RationalPoints
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl
import TauCeti.Algebra.Module.Lattice.Conjugate
import TauCeti.LinearAlgebra.RootSystem.Base.Integral

/-!
# Stable lattices in minuscule representations are conjugate

Let `R` be a principal ideal domain with field of fractions `K`, for instance a discrete valuation
ring, and let `G = Spec H` be an affine group scheme of finite type over `R` with projective
cotangent space at the identity, a split maximal torus `T`, a reduced root datum `P` and a system of
root groups, whose generic fibre `G_K` is connected. Let `V` be a representation of `G_K` all of
whose weights are minuscule. The weights may lie in several Weyl orbits and occur with any
multiplicity.

A lattice in `V` to which the representation extends, as a homomorphism of group schemes from `G` to
the general linear group of the lattice, is a full `R`-lattice stable under the coaction of `H`: a
subcomodule of the restriction of scalars `TauCeti.Comodule.restrictScalars` of `V`. This file
proves that two such lattices are carried to each other by an automorphism of the representation
`V`, that is, by a `K`-point of the centralizer of the image of `G_K` in `GL(V)`.

It is not enough that the lattices are stable under the group `G(R)`. Let `𝔾ₘ` act on `ℚ₃ ^ 3`
with weights `0`, `2` and `1`. Every element of `ℤ₃ˣ` has a square congruent to `1` modulo `3`, so
`G(R) = ℤ₃ˣ` also preserves lattices that are not sums of their weight spaces, and these are not
conjugate to `ℤ₃ ^ 3` under the diagonal torus, which is the centralizer. For a Dedekind domain that
is not principal the statement fails for the trivial group, because two full lattices need not be
isomorphic.

## Proof

For every weight `x` the two lattices meet the weight space `V_x` in full lattices of `V_x`, which
are free of the same rank. So a linear automorphism of `V_x` carries one to the other. For dominant
`x` these automorphisms extend to an automorphism of the representation
(`BialgHom.exists_bijective_comoduleHom_forall_mem_dominantChamber_of_forall_isMinuscule`). It
carries one lattice to the other because a stable lattice is determined by its vectors of dominant
weight (`BialgHom.subcomodule_map_eq_of_forall_mem_dominantChamber`), also over `R`. No hypothesis
on the characteristic of `K` is needed.

## Main result

* `TauCeti.SplitMaximalTorus.RootGroups.exists_bijective_map_eq_of_forall_isMinuscule`: **two stable
  full lattices in a minuscule representation are conjugate under the automorphisms of the
  representation.** If `G` is flat over `R` and `V` is finite-dimensional, stable full lattices
  exist by `TauCeti.Subcomodule.exists_le_isFullLattice`.

## References

* M. Kisin, G. Pappas, R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Lemma 3.3.10.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part I, §10.
-/

public section

open TauCeti.DiagonalizableGroup RootPairing
open scoped TensorProduct

universe u

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] [IsPrincipalIdealRing R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
  {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] [ConnectedSpace (PrimeSpectrum (K ⊗[R] H))]
  {r : ℕ} {T : SplitMaximalTorus R H r}
  {ι Y : Type*} [AddCommGroup Y] {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  [P.IsReduced] (D : T.RootGroups P)
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  [Comodule K (K ⊗[R] H) V]

include D

/-- **Two stable lattices in a minuscule representation are conjugate.** Let `R` be a principal
ideal domain with field of fractions `K`, and `G` an affine group scheme of finite type over `R`
with projective cotangent space and connected generic fibre, with a system of root groups for a
split maximal torus and a reduced root datum. Let `V` be a representation of `G_K` with minuscule
weights, and let `M` and `M'` be full `R`-lattices in `V` that are subrepresentations over `R`. Then
there is an automorphism `f` of the representation `V` with `f(M) = M'`. -/
theorem exists_bijective_map_eq_of_forall_isMinuscule
    (hV : ∀ x : ULift.{u} (Fin r) →₀ ℤ,
      weightSpace V (T.baseChange K).coordinateMap.hom.toCoalgHom (.ofAdd x) ≠ ⊥ → P.IsMinuscule x)
    (M M' : letI := Comodule.restrictScalars (R := R) (A := K) (C := H) (M := V)
      Subcomodule R H V)
    [hM : letI := Comodule.restrictScalars (R := R) (A := K) (C := H) (M := V)
      M.toSubmodule.IsFullLattice K]
    [hM' : letI := Comodule.restrictScalars (R := R) (A := K) (C := H) (M := V)
      M'.toSubmodule.IsFullLattice K] :
    letI := Comodule.restrictScalars (R := R) (A := K) (C := H) (M := V)
    ∃ f : Comodule.Hom K (K ⊗[R] H) V V, Function.Bijective f ∧
      M.map (f.restrictScalars (R := R)) = M' := by
  let _ := Comodule.restrictScalars (R := R) (A := K) (C := H) (M := V)
  have : IsDomain R := (IsFractionRing.injective R K).isDomain _
  have : Finite ι := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge
  have : Module.Finite ℤ Y := .equiv P.flip.toLinearMap.toPerfPair.symm
  obtain ⟨b⟩ := P.nonempty_base_int
  have := D.algebraSmooth_baseChange K
  let X := ULift.{u} (Fin r) →₀ ℤ
  let π : H →ₐc[R] MonoidAlgebra R (Multiplicative X) := T.coordinateMap.hom
  let πK : K ⊗[R] H →ₐc[K] MonoidAlgebra K (Multiplicative X) :=
    (T.baseChange K).coordinateMap.hom
  have hπK (h : H) : πK (1 ⊗ₜ h) = MonoidAlgebra.mapAlgHom _ (Algebra.ofId R K) (π h) :=
    T.baseChange_coordinateMap_hom_one_tmul K h
  -- The simple reflections are induced by rational points of the normalizer, over `R` and over `K`.
  have hW (i : ι) : ∃ σ ∈ BialgHom.weylGroup π T.surjective,
      ∀ x, σ (.ofAdd x) = .ofAdd (P.reflection i x) :=
    ⟨_, D.reflection_mem_weylGroup i, fun x ↦ by
      rw [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply,
        ← Multiplicative.ofAdd_smul, RootPairing.Equiv.reflection_smul]⟩
  have hWK (i : ι) : ∃ σ ∈ BialgHom.weylGroup πK (T.baseChange K).surjective,
      ∀ x, σ (.ofAdd x) = .ofAdd (P.reflection i x) :=
    (hW i).imp fun _ h ↦
      ⟨BialgHom.mem_weylGroup_of_baseChange T.surjective (T.baseChange K).surjective hπK h.1, h.2⟩
  have hψ (h : K ⊗[R] H) (hh : πK h = 0) : h ∈ Cocharacter.leviDefiningHopfIdeal
      (πK.cocharacter (P.twoWeylCocharacter b)) := by
    rw [D.leviDefiningHopfIdeal_cocharacter_baseChange_eq_definingIdeal K
      (P.pairing_ofAdd_root_twoWeylCocharacter_ne_zero b)]
    exact ((T.baseChange K).mem_definingIdeal h).mpr hh
  have hws (x) : weightSpace V π.toCoalgHom x = (weightSpace V πK.toCoalgHom x).restrictScalars R :=
    weightSpace_restrictScalars V π.toCoalgHom πK.toCoalgHom
      (fun c y ↦ by simp [hπK, Algebra.ofId_apply]) x
  -- The two lattices meet every weight space in full lattices, which are free of the same rank.
  choose φ hφ using fun x ↦ M.toSubmodule.exists_linearEquiv_forall_coe_mem_iff M'.toSubmodule
    (weightSpace V πK.toCoalgHom x)
  obtain ⟨f, hf, hfφ⟩ :=
    BialgHom.exists_bijective_comoduleHom_forall_mem_dominantChamber_of_forall_isMinuscule
      (π := πK) (D.nontrivialAdjointWeights_baseChange_subset_range_root K) hψ hV hV
      (T.baseChange K).surjective (fun i _ ↦ hWK i) fun x _ ↦ φ (.ofAdd x)
  refine ⟨f, hf, BialgHom.subcomodule_map_eq_of_forall_mem_dominantChamber π T.surjective b
    (fun i _ ↦ hW i) _ fun x hx ↦ ?_⟩
  ext w
  simp only [Submodule.mem_map, Submodule.mem_inf, hws, Submodule.restrictScalars_mem,
    Subcomodule.mem_toSubmodule, Comodule.Hom.coe_toLinearMap, Comodule.Hom.restrictScalars_apply]
  constructor
  · rintro ⟨v, ⟨hvM, hv⟩, rfl⟩
    exact hfφ x hx ⟨v, hv⟩ ▸ ⟨(hφ _ _).mpr hvM, Subtype.property _⟩
  · rintro ⟨hwM, hw⟩
    obtain ⟨v, hv⟩ := (φ (.ofAdd x)).surjective ⟨w, hw⟩
    obtain rfl : (φ (.ofAdd x) v : V) = w := congrArg Subtype.val hv
    exact ⟨v, ⟨(hφ _ _).mp hwM, v.property⟩, hfφ x hx v⟩

end TauCeti.SplitMaximalTorus.RootGroups
