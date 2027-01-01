/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.ExteriorPower
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Vector
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Subcomodule
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Subcomodule
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.Coalgebra.Subcomodule.ExteriorPower
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# The determinant line of a stable subspace is spanned by a highest weight vector

Let `G = Spec H` be an affine group over a field `k`, with a homomorphism `D(X) → G` from a
diagonalizable group, for instance a split torus `T`, and a cocharacter `ψ` of `D(X)`. Let `U` be
the dynamic unipotent subgroup of `G` for `ψ`, and let `B` be a closed subgroup which contains `U`
and through which `D(X) → G` factors, for instance the dynamic parabolic subgroup of `ψ`.

Let `M` be a representation of `G` and `N` a subspace of finite dimension `d` that `B` stabilizes.
Then `N` is the direct sum of its intersections with the weight spaces of `M`
(`BialgHom.toSubmodule_eq_iSup_inf_weightSpace_of_le_ker`), and the image of
`⋀ᵈ N` in `⋀ᵈ M` is a line, spanned by a highest weight vector: this vector is fixed by `U`, and
its weight is the sum of the weights of `N`, each as often as the dimension of its weight space in
`N`. The character group `X` is written multiplicatively, so this weight is a product
(`TauCeti.DiagonalizableGroup.detWeight`). For `N = 0` the line is `⋀⁰ M`, of trivial weight.

The group `U` fixes the line because `B` acts on it through a character and `U` raises the weights
for `ψ` (`BialgHom.lTensor_coact_eq_tmul_map_one_of_eq_tmul`).

Let `G` be smooth and connected, and let `B` be the dynamic parabolic subgroup of `ψ`. Subspaces
that `B` stabilizes come from the cocharacters `ψ'` of `D(X)` with `⟨χ, ψ'⟩ ≥ 0` for every
nontrivial weight `χ` of `D(X)` on the Lie algebra of `B`: then `B` lies in the dynamic parabolic
subgroup of `ψ'`, and stabilizes the sum of the weight spaces of the weights `x` with
`⟨x, ψ'⟩ ≥ c`, for each integer `c`.

## Main declarations

* `BialgHom.lTensor_coact_eq_tmul_map_one_of_mem_range_exteriorPower_map`: `U` fixes every vector
  of the determinant line.
* `BialgHom.exists_ne_zero_range_exteriorPower_map_eq_span_singleton`: the determinant line is
  spanned by a highest weight vector.
* `BialgHom.exists_subcomodule_toSubmodule_eq_iSup_weightSpace`: `B` stabilizes the sum of the
  weight spaces of the weights `x` with `⟨x, ψ'⟩ ≥ c`.
* `BialgHom.exists_ne_zero_range_exteriorPower_map_iSup_weightSpace_eq_span_singleton`: the
  determinant line of this sum is spanned by a highest weight vector, whose weight is the sum of
  these weights with their multiplicities in `M`.
* `Module.Basis.exists_isHighestWeight_exteriorPower_prod`: in a basis of weight vectors of `M`, the
  product of the weights `x` with `⟨x, ψ'⟩ ≥ c` is a highest weight of an exterior power of `M`.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, §31.4.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, §2.
-/

public section

open Module TauCeti TauCeti.Cocharacter TauCeti.DiagonalizableGroup
open scoped TensorProduct

namespace BialgHom

attribute [local instance] Comodule.exteriorPower

section Subgroup

variable {k H M X : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup M] [Module k M]
  [Comodule k H M] [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X} {I : HopfIdeal k H}

/-- **The dynamic unipotent subgroup fixes the determinant line.** Let `l` be a cocharacter of `G`
and let `B = Spec (H ⧸ I)` be a closed subgroup of `G` which contains the dynamic unipotent subgroup
`U` of `l`. Let `N` be a subspace of `M` of finite dimension `d` that `B` stabilizes, and let `q` be
a linear map vanishing on the defining ideal of `U`, such as the restriction of functions to a
subgroup of `U`. Then every vector `w` of the image of `⋀ᵈ N` in `⋀ᵈ M`, with coaction `∑ w₀ ⊗ w₁`,
satisfies `∑ w₀ ⊗ q(w₁) = w ⊗ q(1)`: the points of `U` fix `w`. For `N` of infinite dimension the
statement holds with `d = 0`. -/
theorem lTensor_coact_eq_tmul_map_one_of_mem_range_exteriorPower_map
    {l : H →ₐc[k] LaurentPolynomial k} (hU : I ≤ l.unipotentDefiningHopfIdeal)
    {A : Type*} [AddCommMonoid A] [Module k A] {q : H →ₗ[k] A}
    (hq : ∀ h ∈ l.unipotentDefiningHopfIdeal, q h = 0) :
    letI := Comodule.Corestrict (M := M) (CommHopfAlgCat.mkQuotient (.of k H) I).hom.toCoalgHom
    ∀ N : Subcomodule k (CommHopfAlgCat.quotient (.of k H) I) M,
      ∀ w ∈ LinearMap.range (exteriorPower.map (finrank k N.toSubmodule) N.toSubmodule.subtype),
        q.lTensor _ (Comodule.coact w) = w ⊗ₜ[k] q 1 := by
  let := Comodule.Corestrict (M := M) (CommHopfAlgCat.mkQuotient (.of k H) I).hom.toCoalgHom
  intro N w hw
  let r := (CommHopfAlgCat.mkQuotient (.of k H) I).hom
  obtain ⟨L, hL, hL₁⟩ := Subcomodule.exists_line_corestrict_exteriorPower r N
  let : Comodule k (CommHopfAlgCat.quotient (.of k H) I) (⋀[k]^(finrank k N.toSubmodule) M) :=
    Comodule.Corestrict r.toCoalgHom
  -- `B` acts on the line through a character `χ`.
  obtain ⟨χ, hχ, -⟩ := L.existsUnique_le_groupLikeWeightSpace_of_finrank_eq_one hL₁
  have h := GroupLike.mem_weightSpace.mp (hχ (hL ▸ hw))
  rw [Comodule.corestrict_coact_apply] at h
  -- `q` factors through the coordinate ring of `B`.
  let : AddCommGroup A := Module.addCommMonoidToAddCommGroup k
  let q' : CommHopfAlgCat.quotient (.of k H) I →ₗ[k] A :=
    (I.toIdeal.restrictScalars k).liftQ q fun a ha ↦ hq a (hU ha)
  have hq' : q'.comp r.toCoalgHom.toLinearMap = q := by
    rw [CommHopfAlgCat.mkQuotient_toLinearMap]
    exact (I.toIdeal.restrictScalars k).liftQ_mkQ q _
  refine l.lTensor_coact_eq_tmul_map_one_of_eq_tmul hq (d := q' χ.val) ?_
  rw [← hq', LinearMap.lTensor_comp]
  exact congrArg (q'.lTensor _) h

/-- **The determinant line of a stable subspace is spanned by a highest weight vector.** Let
`B = Spec (H ⧸ I)` be a closed subgroup of `G` which contains the dynamic unipotent subgroup `U` of
the cocharacter of `ψ` and through which `D(X) → G` factors, for instance the dynamic parabolic
subgroup of `ψ`. Let `N` be a subspace of `M` of finite dimension `d` that `B` stabilizes. The image
of `⋀ᵈ N` in `⋀ᵈ M` is the line spanned by a nonzero vector `w` whose weight for `D(X)` is the
product of the weights of `N`, each as often as the dimension of its weight space in `N`, and which
`U` fixes: `∑ w₀ ⊗ q(w₁) = w ⊗ 1` for the restriction `q` of functions to `U`. Every nonzero vector
of the line has these properties, since it is a multiple of `w`. -/
theorem exists_ne_zero_range_exteriorPower_map_eq_span_singleton {ψ : X →* Multiplicative ℤ}
    (hT : I.toIdeal ≤ RingHom.ker π.toAlgHom.toRingHom)
    (hU : I ≤ (π.cocharacter ψ).unipotentDefiningHopfIdeal) :
    letI := Comodule.Corestrict (M := M) (CommHopfAlgCat.mkQuotient (.of k H) I).hom.toCoalgHom
    ∀ (N : Subcomodule k (CommHopfAlgCat.quotient (.of k H) I) M) [Module.Finite k N.toSubmodule],
      ∃ w ≠ 0,
        LinearMap.range (exteriorPower.map (finrank k N.toSubmodule) N.toSubmodule.subtype) =
            k ∙ w ∧
          w ∈ weightSpace (⋀[k]^(finrank k N.toSubmodule) M) π.toCoalgHom
            (detWeight π.toCoalgHom N.toSubmodule) ∧
          (CommHopfAlgCat.mkQuotient (.of k H)
              (π.cocharacter ψ).unipotentDefiningHopfIdeal).hom.toLinearMap.lTensor _
            (Comodule.coact w) = w ⊗ₜ[k] 1 := by
  let := Comodule.Corestrict (M := M) (CommHopfAlgCat.mkQuotient (.of k H) I).hom.toCoalgHom
  intro N _
  have hrank : finrank k (LinearMap.range
      (exteriorPower.map (finrank k N.toSubmodule) N.toSubmodule.subtype)) = 1 := by
    rw [exteriorPower.finrank_range_map N.toSubmodule.injective_subtype, Nat.choose_self]
  obtain ⟨w, hw, hw₀⟩ := (Submodule.isAtom_iff_finrank_eq_one.mpr hrank).ne_bot |>
    (Submodule.ne_bot_iff _).mp
  refine ⟨w, hw₀, eq_span_singleton_of_mem_of_finrank_eq_one hrank hw hw₀,
    range_exteriorPower_map_subtype_le_weightSpace π
      (toSubmodule_eq_iSup_inf_weightSpace_of_le_ker hT N) hw, ?_⟩
  refine (lTensor_coact_eq_tmul_map_one_of_mem_range_exteriorPower_map hU
    (fun h hh ↦ (CommHopfAlgCat.mkQuotient_eq_zero_iff (.of k H) _ h).mpr hh) N w hw).trans ?_
  exact congrArg (w ⊗ₜ[k] ·) (map_one (CommHopfAlgCat.mkQuotient (.of k H) _).hom)

end Subgroup

section WeightSum

universe u

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [ConnectedSpace (PrimeSpectrum H)] [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X}
  {ψ ψ' : X →* Multiplicative ℤ}
  (M : Type*) [AddCommGroup M] [Module k M] [Comodule k H M]

/-- **Sums of weight spaces stable under a dynamic parabolic subgroup.** Let `G` be smooth and
connected, and let `B` be the dynamic parabolic subgroup of `ψ`. Let `ψ'` be a cocharacter with
`⟨χ, ψ'⟩ ≥ 0` for every nontrivial adjoint weight `χ` of `G` with `⟨χ, ψ⟩ ≥ 0`; these are the
nontrivial weights of `D(X)` on the Lie algebra of `B`
(`BialgHom.mem_nontrivialAdjointWeights_liftBialgHom_parabolicDefiningHopfIdeal_iff`). Then `B`
stabilizes the sum of the weight spaces of `M` of the weights `x` with `⟨x, ψ'⟩ ≥ c`. -/
theorem exists_subcomodule_toSubmodule_eq_iSup_weightSpace
    (h : ∀ χ ∈ Derivation.nontrivialAdjointWeights π, 0 ≤ pairing χ ψ → 0 ≤ pairing χ ψ') (c : ℤ) :
    letI := Comodule.Corestrict (M := M) (CommHopfAlgCat.mkQuotient (.of k H)
      (parabolicDefiningHopfIdeal (π.cocharacter ψ))).hom.toCoalgHom
    ∃ N : Subcomodule k (CommHopfAlgCat.quotient (.of k H)
        (parabolicDefiningHopfIdeal (π.cocharacter ψ))) M,
      N.toSubmodule = ⨆ (x) (_ : c ≤ pairing x ψ'), weightSpace M π.toCoalgHom x := by
  let G : FiniteTypeCommHopfAlgCat k := .of k H
  have hle := (parabolicDefiningHopfIdeal_cocharacter_le_iff (H := G) π ψ ψ').mpr h
  exact ⟨(π.cocharacter ψ').subgroupWeightFiltration M hle c,
    ((π.cocharacter ψ').subgroupWeightFiltration_toSubmodule M hle c).trans
      (π.weightFiltration_cocharacter M ψ' c)⟩

/-- **The determinant line of a sum of weight spaces.** Let `G` be smooth and connected, and let
`ψ'` be a cocharacter with `⟨χ, ψ'⟩ ≥ 0` for every nontrivial weight `χ` of `D(X)` on the Lie
algebra of the dynamic parabolic subgroup of `ψ`. Suppose that the sum `N` of the weight spaces of
`M` of the weights `x` with `⟨x, ψ'⟩ ≥ c` has finite dimension `d`. The image of `⋀ᵈ N` in `⋀ᵈ M` is
the line spanned by a nonzero vector fixed by the dynamic unipotent subgroup of `ψ`, whose weight is
the product of the weights `x` with `⟨x, ψ'⟩ ≥ c`, each as often as the dimension of its weight
space in `M`. -/
theorem exists_ne_zero_range_exteriorPower_map_iSup_weightSpace_eq_span_singleton
    (h : ∀ χ ∈ Derivation.nontrivialAdjointWeights π, 0 ≤ pairing χ ψ → 0 ≤ pairing χ ψ') (c : ℤ)
    [Module.Finite k ↥(⨆ (x) (_ : c ≤ pairing x ψ'), weightSpace M π.toCoalgHom x)] :
    let N := ⨆ (x) (_ : c ≤ pairing x ψ'), weightSpace M π.toCoalgHom x
    ∃ w ≠ 0, LinearMap.range (exteriorPower.map (finrank k N) N.subtype) = k ∙ w ∧
      w ∈ weightSpace (⋀[k]^(finrank k N) M) π.toCoalgHom
        (∏ᶠ (x) (_ : c ≤ pairing x ψ'), x ^ finrank k (weightSpace M π.toCoalgHom x)) ∧
      (CommHopfAlgCat.mkQuotient (.of k H)
          (π.cocharacter ψ).unipotentDefiningHopfIdeal).hom.toLinearMap.lTensor _
        (Comodule.coact w) = w ⊗ₜ[k] 1 := by
  let := Comodule.Corestrict (M := M) (CommHopfAlgCat.mkQuotient (.of k H)
    (parabolicDefiningHopfIdeal (π.cocharacter ψ))).hom.toCoalgHom
  obtain ⟨N, hN⟩ := exists_subcomodule_toSubmodule_eq_iSup_weightSpace M h c
  have : Module.Finite k N.toSubmodule := hN ▸ inferInstance
  have key := exists_ne_zero_range_exteriorPower_map_eq_span_singleton
    (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ)
    (parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal (π.cocharacter ψ)) N
  have hσ : detWeight π.toCoalgHom (⨆ (x) (_ : c ≤ pairing x ψ'), weightSpace M π.toCoalgHom x) =
      ∏ᶠ (x) (_ : c ≤ pairing x ψ'), x ^ finrank k (weightSpace M π.toCoalgHom x) :=
    detWeight_biSup_weightSpace M π.toCoalgHom {x | c ≤ pairing x ψ'}
  rwa [hN, hσ] at key

variable {M} in
/-- **Products of weights are highest weights of exterior powers.** Let `G` be smooth and connected,
and let `ψ'` be a cocharacter with `⟨χ, ψ'⟩ ≥ 0` for every nontrivial adjoint weight `χ` of `G` with
`⟨χ, ψ⟩ ≥ 0`. Let `M` have a finite basis of weight vectors, of weights `wt j`. For every integer
`c`, the product of the `wt j` with `⟨wt j, ψ'⟩ ≥ c` is a highest weight, for the cocharacter `ψ`,
of an exterior power of `M`. -/
theorem _root_.Module.Basis.exists_isHighestWeight_exteriorPower_prod {J : Type*} [Fintype J]
    (b : Basis J k M)
    (h : ∀ χ ∈ Derivation.nontrivialAdjointWeights π, 0 ≤ pairing χ ψ → 0 ≤ pairing χ ψ')
    {wt : J → X} (hb : ∀ j, b j ∈ weightSpace M π.toCoalgHom (wt j)) (c : ℤ) :
    ∃ d : ℕ, π.IsHighestWeight ψ (⋀[k]^d M) (∏ j with c ≤ pairing (wt j) ψ', wt j) := by
  have : FiniteDimensional k M := .of_basis b
  obtain ⟨w, hw₀, -, hw, hwU⟩ :=
    exists_ne_zero_range_exteriorPower_map_iSup_weightSpace_eq_span_singleton M h c
  refine ⟨_, isHighestWeight_iff.mpr ⟨w, hw₀, ?_, ?_⟩⟩
  · have hprod := (detWeight_biSup_weightSpace M π.toCoalgHom {x | c ≤ pairing x ψ'}).symm.trans
      (b.detWeight_biSup_diagonalizableGroupWeightSpace_eq_prod hb _)
    simp only [Set.mem_ofPred_eq] at hprod
    rwa [hprod] at hw
  · rwa [CommHopfAlgCat.mkQuotient_toLinearMap] at hwU

end WeightSum

end BialgHom
