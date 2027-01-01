/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Quotient.Hom
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Arithmetic
public import TauCeti.Topology.Covering.BalancedProduct.OrbitDecomposition
import TauCeti.Topology.Constructions.SumProd
import TauCeti.Topology.Homeomorph.Quotient

/-!
# Decomposing `G(K)\(E × G(𝔸_{K,f})/U)` by the class set

Let `R` be a Dedekind domain with fraction field `K`, let `G = Spec H` be an affine group over `K`,
and let `U` be a subgroup of the finite adelic points `G(𝔸_{K,f})`. Suppose that the rational points
`G(K)` act on a space `E`. They act diagonally on `E × G(𝔸_{K,f})/U`, and the class `[e, x U]` in
the orbit space determines the double coset of `x` in the class set `G(K)\G(𝔸_{K,f})/U`. The part of
the orbit space over the double coset of `x` is `Γ_{x,U}\E`, where `Γ_{x,U} = G(K) ∩ x U x⁻¹` is the
arithmetic group `TauCeti.AdelicPoints.levelArithmetic x U`. If `U` is open and the family `x i`
represents the class set, then

`⊔_i Γ_{x_i,U}\E ≃ G(K)\(E × G(𝔸_{K,f})/U)`

is a homeomorphism.

For `E = G(K_∞)/K_∞` the right hand side is the level quotient `G(K)\G(𝔸_K)/K_∞U`, and for `E` the
Hermitian symmetric space of a Shimura datum it is the space of analytic points of the Shimura
variety.

## Main declarations

* `TauCeti.AdelicPoints.balancedProductToClassSet`: the projection `[e, x U] ↦ G(K) x U`.
* `TauCeti.AdelicPoints.levelFiberMap`: the map `Γ_{x,U}\E → G(K)\(E × G(𝔸_{K,f})/U)`,
  `[e] ↦ [e, x U]`. It is injective, its image is the fibre over the double coset of `x`
  (`TauCeti.AdelicPoints.range_levelFiberMap`), and it is an open embedding for open `U`
  (`TauCeti.AdelicPoints.isOpenEmbedding_levelFiberMap`).
* `TauCeti.AdelicPoints.mapRight_levelFiberMap_mul`: the effect of a change of level and of
  representative on these maps.
* `TauCeti.AdelicPoints.sigmaLevelFiberHomeomorph`: the decomposition for open `U`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Lemma 5.13,
  p. 57.
-/

public section

open IsDedekindDomain MulAction Topology

namespace TauCeti.AdelicPoints

variable {R K H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [HopfAlgebra K H]
  {E : Type*} [MulAction (WithConv (H →ₐ[K] K)) E]

/-! ### The projection to the class set -/

/-- The projection `G(K)\(E × G(𝔸_{K,f})/U) → G(K)\G(𝔸_{K,f})/U`, `[e, x U] ↦ G(K) x U`. -/
noncomputable def balancedProductToClassSet {U : Subgroup (FiniteAdelicPoints R K H)}
    (s : BalancedProduct (WithConv (H →ₐ[K] K)) E (FiniteAdelicPoints R K H ⧸ U)) : ClassSet U :=
  (doubleCosetEquivOrbitRelQuotient U).symm (BalancedProduct.orbitProj s)

/-- The class `[e, x U]` lies over the double coset of `x`. -/
@[simp]
theorem balancedProductToClassSet_mk (U : Subgroup (FiniteAdelicPoints R K H)) (e : E)
    (x : FiniteAdelicPoints R K H) :
    balancedProductToClassSet
        (.mk (WithConv (H →ₐ[K] K)) e (x : FiniteAdelicPoints R K H ⧸ U)) =
      DoubleCoset.mk (finiteDiagonal R K H).range U x := by
  rw [balancedProductToClassSet, BalancedProduct.orbitProj_mk, ← Quotient.mk''_eq_mk,
    doubleCosetEquivOrbitRelQuotient_symm_mk]

/-- Every double coset is attained when `E` is nonempty. -/
theorem balancedProductToClassSet_surjective [Nonempty E]
    (U : Subgroup (FiniteAdelicPoints R K H)) :
    Function.Surjective (balancedProductToClassSet (E := E) (U := U)) :=
  (doubleCosetEquivOrbitRelQuotient U).symm.surjective.comp BalancedProduct.orbitProj_surjective

/-- When `E` has at most one point, the class `[e, x U]` is determined by the double coset of
`x`. -/
theorem balancedProductToClassSet_injective [Subsingleton E]
    (U : Subgroup (FiniteAdelicPoints R K H)) :
    Function.Injective (balancedProductToClassSet (E := E) (U := U)) :=
  (doubleCosetEquivOrbitRelQuotient U).symm.injective.comp BalancedProduct.orbitProj_injective

/-! ### The fibres over the class set -/

variable (U : Subgroup (FiniteAdelicPoints R K H))

/-- The orbit space `Γ_{x,U}\E` is the orbit space of the stabilizer of the coset `x U`. -/
private noncomputable def orbitRelQuotientLevelArithmeticEquiv (x : FiniteAdelicPoints R K H) :
    orbitRel.Quotient (levelArithmetic x U) E ≃
      orbitRel.Quotient (stabilizer (WithConv (H →ₐ[K] K)) (x : FiniteAdelicPoints R K H ⧸ U)) E :=
  Quotient.congr (Equiv.refl E) fun _ _ ↦ by rw [Equiv.refl_apply, Equiv.refl_apply, stabilizer_mk]

private theorem orbitRelQuotientLevelArithmeticEquiv_mk (x : FiniteAdelicPoints R K H) (e : E) :
    orbitRelQuotientLevelArithmeticEquiv U x (Quotient.mk _ e) = Quotient.mk _ e := by
  rw [orbitRelQuotientLevelArithmeticEquiv, Quotient.congr_mk, Equiv.refl_apply]

/-- The map `Γ_{x,U}\E → G(K)\(E × G(𝔸_{K,f})/U)`, `[e] ↦ [e, x U]`, for
`Γ_{x,U} = G(K) ∩ x U x⁻¹`. -/
noncomputable def levelFiberMap (x : FiniteAdelicPoints R K H) :
    orbitRel.Quotient (levelArithmetic x U) E →
      BalancedProduct (WithConv (H →ₐ[K] K)) E (FiniteAdelicPoints R K H ⧸ U) :=
  TauCeti.MulAction.orbitRelQuotientStabilizerMap (x : FiniteAdelicPoints R K H ⧸ U) ∘
    orbitRelQuotientLevelArithmeticEquiv U x

/-- The map `Γ_{x,U}\E → G(K)\(E × G(𝔸_{K,f})/U)` sends the orbit of `e` to `[e, x U]`. -/
@[simp]
theorem levelFiberMap_mk (x : FiniteAdelicPoints R K H) (e : E) :
    levelFiberMap U x (Quotient.mk _ e) =
      .mk (WithConv (H →ₐ[K] K)) e (x : FiniteAdelicPoints R K H ⧸ U) := by
  rw [levelFiberMap, Function.comp_apply, orbitRelQuotientLevelArithmeticEquiv_mk,
    TauCeti.MulAction.orbitRelQuotientStabilizerMap_mk]

variable {U} in
/-- **Change of level and representative.** Let `U' ≤ U`, and let `γ ∈ G(K)` and `u ∈ U`. The map
`G(K)\(E × G(𝔸_{K,f})/U') → G(K)\(E × G(𝔸_{K,f})/U)` carries the piece of `γ x u` to the piece of
`x` by `[e] ↦ [γ⁻¹ e]`. For equal levels this is the change of representative of a double coset. -/
theorem mapRight_levelFiberMap_mul {U' : Subgroup (FiniteAdelicPoints R K H)} (h : U' ≤ U)
    (γ : WithConv (H →ₐ[K] K)) (x : FiniteAdelicPoints R K H) {u : FiniteAdelicPoints R K H}
    (hu : u ∈ U) (e : E) :
    BalancedProduct.mapRight (Subgroup.quotientMapOfLE h) (Subgroup.quotientMapOfLE_smul h)
        (levelFiberMap U' (finiteDiagonal R K H γ * x * u) (Quotient.mk _ e)) =
      levelFiberMap U x (Quotient.mk _ (γ⁻¹ • e)) := by
  rw [levelFiberMap_mk, levelFiberMap_mk, BalancedProduct.mapRight_mk,
    Subgroup.quotientMapOfLE_apply_mk, QuotientGroup.mk_mul_of_mem _ hu, ← rational_smul_mk,
    BalancedProduct.mk_smul_right]

/-- The map `Γ_{x,U}\E → G(K)\(E × G(𝔸_{K,f})/U)` is injective. -/
theorem levelFiberMap_injective (x : FiniteAdelicPoints R K H) :
    Function.Injective (levelFiberMap (E := E) U x) :=
  (TauCeti.MulAction.orbitRelQuotientStabilizerMap_injective _).comp (Equiv.injective _)

/-- The points of `Γ_{x,U}\E` lie over the double coset of `x`. -/
@[simp]
theorem balancedProductToClassSet_levelFiberMap (x : FiniteAdelicPoints R K H)
    (q : orbitRel.Quotient (levelArithmetic x U) E) :
    balancedProductToClassSet (levelFiberMap U x q) =
      DoubleCoset.mk (finiteDiagonal R K H).range U x := by
  induction q using Quotient.inductionOn with | h e =>
  rw [levelFiberMap_mk, balancedProductToClassSet_mk]

/-- The image of `Γ_{x,U}\E` is the fibre over the double coset of `x`. -/
theorem range_levelFiberMap (x : FiniteAdelicPoints R K H) :
    Set.range (levelFiberMap (E := E) U x) =
      balancedProductToClassSet ⁻¹' {DoubleCoset.mk (finiteDiagonal R K H).range U x} := by
  rw [levelFiberMap, (Equiv.surjective _).range_comp,
    BalancedProduct.range_orbitRelQuotientStabilizerMap]
  ext s
  rw [Set.mem_preimage, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff,
    balancedProductToClassSet, Equiv.symm_apply_eq, doubleCosetEquivOrbitRelQuotient_mk]

section Topology

variable [TopologicalSpace E]

/-- The identification of `Γ_{x,U}\E` with the orbit space of the stabilizer of `x U`, as a
homeomorphism. -/
private noncomputable def orbitRelQuotientLevelArithmeticHomeomorph (x : FiniteAdelicPoints R K H) :
    orbitRel.Quotient (levelArithmetic x U) E ≃ₜ
      orbitRel.Quotient (stabilizer (WithConv (H →ₐ[K] K)) (x : FiniteAdelicPoints R K H ⧸ U)) E :=
  Homeomorph.Quotient.congrRight fun _ _ ↦ by rw [stabilizer_mk]

private theorem orbitRelQuotientLevelArithmeticHomeomorph_mk (x : FiniteAdelicPoints R K H)
    (e : E) :
    orbitRelQuotientLevelArithmeticHomeomorph U x (Quotient.mk _ e) = Quotient.mk _ e := by
  rw [orbitRelQuotientLevelArithmeticHomeomorph, Homeomorph.Quotient.congrRight_mk]

private theorem coe_orbitRelQuotientLevelArithmeticHomeomorph (x : FiniteAdelicPoints R K H) :
    ⇑(orbitRelQuotientLevelArithmeticHomeomorph (E := E) U x) =
      orbitRelQuotientLevelArithmeticEquiv U x := by
  ext q
  induction q using Quotient.inductionOn with | h e =>
  rw [orbitRelQuotientLevelArithmeticHomeomorph_mk, orbitRelQuotientLevelArithmeticEquiv_mk]

variable [ContinuousConstSMul (WithConv (H →ₐ[K] K)) E]

/-- For open `U`, the orbit space `Γ_{x,U}\E` is an open subspace of `G(K)\(E × G(𝔸_{K,f})/U)`. -/
theorem isOpenEmbedding_levelFiberMap (hU : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (x : FiniteAdelicPoints R K H) : IsOpenEmbedding (levelFiberMap (E := E) U x) := by
  have := QuotientGroup.discreteTopology hU
  rw [levelFiberMap, ← coe_orbitRelQuotientLevelArithmeticHomeomorph]
  exact (BalancedProduct.isOpenEmbedding_orbitRelQuotientStabilizerMap _).comp
    (orbitRelQuotientLevelArithmeticHomeomorph U x).isOpenEmbedding

variable {U} {ι : Type*}

/-- **Decomposition by the class set.** For open `U` and a family `x i` representing each double
coset in `G(K)\G(𝔸_{K,f})/U` once, the maps `[e] ↦ [e, x_i U]` form a homeomorphism from the
disjoint union of the orbit spaces `Γ_{x_i,U}\E` onto `G(K)\(E × G(𝔸_{K,f})/U)`. -/
noncomputable def sigmaLevelFiberHomeomorph (hU : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (x : ι → FiniteAdelicPoints R K H)
    (hx : Function.Bijective fun i ↦ DoubleCoset.mk (finiteDiagonal R K H).range U (x i)) :
    (Σ i, orbitRel.Quotient (levelArithmetic (x i) U) E) ≃ₜ
      BalancedProduct (WithConv (H →ₐ[K] K)) E (FiniteAdelicPoints R K H ⧸ U) :=
  have := QuotientGroup.discreteTopology hU
  (Homeomorph.sigmaCongrRight fun i ↦ orbitRelQuotientLevelArithmeticHomeomorph U (x i)).trans <|
    BalancedProduct.stabilizerHomeomorph (fun i ↦ (x i : FiniteAdelicPoints R K H ⧸ U)) <| by
      simpa only [Function.comp_def, doubleCosetEquivOrbitRelQuotient_mk] using
        (doubleCosetEquivOrbitRelQuotient U).bijective.comp hx

/-- On the summand of `i` the decomposition is the map
`Γ_{x_i,U}\E → G(K)\(E × G(𝔸_{K,f})/U)`. -/
theorem sigmaLevelFiberHomeomorph_apply (hU : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (x : ι → FiniteAdelicPoints R K H)
    (hx : Function.Bijective fun i ↦ DoubleCoset.mk (finiteDiagonal R K H).range U (x i))
    (i : ι) (q : orbitRel.Quotient (levelArithmetic (x i) U) E) :
    sigmaLevelFiberHomeomorph hU x hx ⟨i, q⟩ = levelFiberMap U (x i) q := by
  have := QuotientGroup.discreteTopology hU
  induction q using Quotient.inductionOn with | h e =>
  rw [sigmaLevelFiberHomeomorph, Homeomorph.trans_apply, Homeomorph.sigmaCongrRight_apply,
    levelFiberMap_mk, orbitRelQuotientLevelArithmeticHomeomorph_mk,
    BalancedProduct.stabilizerHomeomorph_mk]

/-- The decomposition sends the orbit of `e` in the summand of `i` to `[e, x_i U]`. -/
@[simp]
theorem sigmaLevelFiberHomeomorph_mk (hU : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (x : ι → FiniteAdelicPoints R K H)
    (hx : Function.Bijective fun i ↦ DoubleCoset.mk (finiteDiagonal R K H).range U (x i))
    (i : ι) (e : E) :
    sigmaLevelFiberHomeomorph hU x hx ⟨i, Quotient.mk _ e⟩ =
      .mk (WithConv (H →ₐ[K] K)) e (x i : FiniteAdelicPoints R K H ⧸ U) :=
  (sigmaLevelFiberHomeomorph_apply hU x hx i _).trans (levelFiberMap_mk U (x i) e)

/-- The inverse of the decomposition sends `[e, x_i U]` to the orbit of `e` in the summand of
`i`. -/
@[simp]
theorem sigmaLevelFiberHomeomorph_symm_mk (hU : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (x : ι → FiniteAdelicPoints R K H)
    (hx : Function.Bijective fun i ↦ DoubleCoset.mk (finiteDiagonal R K H).range U (x i))
    (i : ι) (e : E) :
    (sigmaLevelFiberHomeomorph hU x hx).symm
        (.mk (WithConv (H →ₐ[K] K)) e (x i : FiniteAdelicPoints R K H ⧸ U)) =
      ⟨i, Quotient.mk _ e⟩ := by
  rw [Homeomorph.symm_apply_eq, sigmaLevelFiberHomeomorph_mk]

/-- A point in the summand of `i` maps to the double coset of `x i` in the class set. -/
@[simp]
theorem balancedProductToClassSet_sigmaLevelFiberHomeomorph
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) (x : ι → FiniteAdelicPoints R K H)
    (hx : Function.Bijective fun i ↦ DoubleCoset.mk (finiteDiagonal R K H).range U (x i))
    (q : Σ i, orbitRel.Quotient (levelArithmetic (x i) U) E) :
    balancedProductToClassSet (sigmaLevelFiberHomeomorph hU x hx q) =
      DoubleCoset.mk (finiteDiagonal R K H).range U (x q.1) := by
  rw [sigmaLevelFiberHomeomorph_apply, balancedProductToClassSet_levelFiberMap]

end Topology

end TauCeti.AdelicPoints
