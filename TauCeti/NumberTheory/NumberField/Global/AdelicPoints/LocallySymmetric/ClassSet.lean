/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.Map
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LocallySymmetric.Basic
import TauCeti.Topology.Constructions.SumProd
import TauCeti.Topology.Covering.BalancedProduct.OrbitDecomposition
import TauCeti.Topology.Homeomorph.Quotient

/-!
# Decomposing an arithmetic locally symmetric space by the class set

Let `X_U = G(K)\(E × G(𝔸_{K,f})/U)` be the locally symmetric space of an affine group `G` over `K`
at the level `U`, with archimedean factor `E`. The class `[x, a]_U` determines the double coset of
`a` in the class set `G(K)\G(𝔸_{K,f})/U`. The part of `X_U` over the double coset of `a` is
`Γ_a\E`, where `Γ_a = G(K) ∩ a U a⁻¹` is the arithmetic group
`TauCeti.AdelicPoints.levelArithmetic a U`. If `U` is open, `G(K)` acts on `E` by homeomorphisms and
the family `a i` represents the class set, then

`⊔_i Γ_{a_i}\E ≃ X_U`

is a homeomorphism. The space `E`, and hence `Γ_a\E`, can be disconnected, so the pieces need not be
the connected components of `X_U`.

For `E = G(K_∞)/K_∞` the space `X_U` is the level quotient `G(K)\G(𝔸_K)/K_∞U`
(`TauCeti.AdelicPoints.LevelQuotient.locallySymmetricSpaceHomeomorph`), and for `E` the conjugacy
class of a Shimura datum it is the space of analytic points of the Shimura variety.

## Main definitions

* `TauCeti.AdelicPoints.LocallySymmetricSpace.toClassSet`: the projection `[x, a]_U ↦ G(K) a U`.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.equivClassSet E U`: this projection as a bijection
  `X_U ≃ G(K)\G(𝔸_{K,f})/U`, when `E` is a point.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.fiberMap U a`: the map `Γ_a\E → X_U`,
  `[x] ↦ [x, a]_U`.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.sigmaFiberHomeomorph`: the decomposition for open `U`
  and an action of `G(K)` on `E` by homeomorphisms, and
  `TauCeti.AdelicPoints.LocallySymmetricSpace.fiberHomeomorph` for a class set with one element.

## Main results

* `TauCeti.AdelicPoints.LocallySymmetricSpace.fiberMap_injective`,
  `TauCeti.AdelicPoints.LocallySymmetricSpace.range_fiberMap`: the map `Γ_a\E → X_U` is injective,
  and its image is the fibre over the double coset of `a`.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.isOpenEmbedding_fiberMap`: if `U` is open and `G(K)`
  acts on `E` by homeomorphisms, this map is an open embedding.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.levelMap_fiberMap_mul`: the effect of a change of
  level and of representative on these maps.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.mk_eq_mk_left_iff`: `[x, a]_U = [y, a]_U` exactly
  when `x` and `y` are in one orbit of `Γ_a`.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.mk_left_surjective`: if the class set of `U` is a
  point, then `x ↦ [x, a]_U` is surjective.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.discreteTopology_of_subsingleton`: `X_U` is discrete
  if `U` is open and `E` is a point.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Lemma 5.13,
  p. 57.
-/

public section

open IsDedekindDomain MulAction Topology

namespace TauCeti.AdelicPoints.LocallySymmetricSpace

noncomputable section

variable {R K H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [HopfAlgebra K H]
  {E : Type*} [MulAction (WithConv (H →ₐ[K] K)) E] {U U' : Subgroup (FiniteAdelicPoints R K H)}

/-! ### The projection to the class set -/

/-- The projection `X_U → G(K)\G(𝔸_{K,f})/U`, `[x, a]_U ↦ G(K) a U`. -/
def toClassSet (s : LocallySymmetricSpace E U) : ClassSet U :=
  (doubleCosetEquivOrbitRelQuotient U).symm (BalancedProduct.orbitProj s)

/-- The class `[x, a]_U` lies over the double coset of `a`. -/
@[simp]
theorem toClassSet_mk (x : E) (a : FiniteAdelicPoints R K H) :
    toClassSet (mk U x a) = DoubleCoset.mk (finiteDiagonal R K H).range U a := by
  rw [toClassSet, mk_def, BalancedProduct.orbitProj_mk, ← Quotient.mk''_eq_mk,
    doubleCosetEquivOrbitRelQuotient_symm_mk]

/-- Every double coset is attained when `E` is nonempty. -/
theorem toClassSet_surjective [Nonempty E] :
    Function.Surjective (toClassSet (E := E) (U := U)) :=
  (doubleCosetEquivOrbitRelQuotient U).symm.surjective.comp BalancedProduct.orbitProj_surjective

/-- When `E` has at most one point, the class `[x, a]_U` is determined by the double coset of
`a`. -/
theorem toClassSet_injective [Subsingleton E] :
    Function.Injective (toClassSet (E := E) (U := U)) :=
  (doubleCosetEquivOrbitRelQuotient U).symm.injective.comp BalancedProduct.orbitProj_injective

/-- When `E` has at most one point and the class set of `U` is a point, `X_U` has at most one
point. -/
theorem subsingleton_of_subsingleton_classSet [Subsingleton E] [Subsingleton (ClassSet U)] :
    Subsingleton (LocallySymmetricSpace E U) :=
  toClassSet_injective.subsingleton

variable (E U) in
/-- When `E` is a point, `X_U` is the class set `G(K)\G(𝔸_{K,f})/U`. -/
def equivClassSet [Nonempty E] [Subsingleton E] : LocallySymmetricSpace E U ≃ ClassSet U :=
  .ofBijective toClassSet ⟨toClassSet_injective, toClassSet_surjective⟩

/-- The bijection with the class set is the projection `X_U → G(K)\G(𝔸_{K,f})/U`. -/
@[simp]
theorem coe_equivClassSet [Nonempty E] [Subsingleton E] : ⇑(equivClassSet E U) = toClassSet :=
  (rfl)

/-- The double coset of `a` corresponds to `[x, a]_U`, where `x` is the point of `E`. Not `@[simp]`:
the left-hand side does not determine the term `x`. -/
theorem equivClassSet_symm_mk [Nonempty E] [Subsingleton E] (x : E)
    (a : FiniteAdelicPoints R K H) :
    (equivClassSet E U).symm (DoubleCoset.mk (finiteDiagonal R K H).range U a) = mk U x a :=
  (Equiv.symm_apply_eq _).2 <| by rw [coe_equivClassSet, toClassSet_mk]

/-- Level maps are compatible with the projections to the class sets. -/
@[simp]
theorem toClassSet_levelMap (h : U' ≤ U) (s : LocallySymmetricSpace E U') :
    toClassSet (levelMap h s) = DoubleCoset.quotientMapOfLERight _ h (toClassSet s) := by
  cases s
  simp

/-- For an open level the projection to the class set is locally constant. -/
theorem isLocallyConstant_toClassSet [TopologicalSpace E]
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) :
    IsLocallyConstant (toClassSet (E := E) (U := U)) := by
  let _ : TopologicalSpace (ClassSet U) := ⊥
  have : DiscreteTopology (ClassSet U) := ⟨rfl⟩
  refine (IsLocallyConstant.iff_continuous _).2
    ((continuous_iff_forall_continuous_mk hU).2 fun a ↦ ?_)
  simpa only [toClassSet_mk] using continuous_const

/-- When `E` has at most one point and `U` is open, `X_U` is discrete. -/
theorem discreteTopology_of_subsingleton [TopologicalSpace E] [Subsingleton E]
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) :
    DiscreteTopology (LocallySymmetricSpace E U) :=
  let _ : TopologicalSpace (ClassSet U) := ⊥
  have : DiscreteTopology (ClassSet U) := ⟨rfl⟩
  .of_continuous_injective (isLocallyConstant_toClassSet hU).continuous toClassSet_injective

/-! ### The fibres over the class set -/

/-- The orbit space `Γ_a\E` is the orbit space of the stabilizer of the coset `a U`. -/
private def orbitRelQuotientLevelArithmeticEquiv (U : Subgroup (FiniteAdelicPoints R K H))
    (a : FiniteAdelicPoints R K H) :
    orbitRel.Quotient (levelArithmetic a U) E ≃
      orbitRel.Quotient (stabilizer (WithConv (H →ₐ[K] K)) (a : FiniteAdelicPoints R K H ⧸ U)) E :=
  Quotient.congr (Equiv.refl E) fun _ _ ↦ by rw [Equiv.refl_apply, Equiv.refl_apply, stabilizer_mk]

private theorem orbitRelQuotientLevelArithmeticEquiv_mk (a : FiniteAdelicPoints R K H) (x : E) :
    orbitRelQuotientLevelArithmeticEquiv U a (Quotient.mk _ x) = Quotient.mk _ x := by
  rw [orbitRelQuotientLevelArithmeticEquiv, Quotient.congr_mk, Equiv.refl_apply]

variable (U) in
/-- The map `Γ_a\E → X_U`, `[x] ↦ [x, a]_U`, for the arithmetic group `Γ_a = G(K) ∩ a U a⁻¹`. -/
def fiberMap (a : FiniteAdelicPoints R K H) :
    orbitRel.Quotient (levelArithmetic a U) E → LocallySymmetricSpace E U :=
  TauCeti.MulAction.orbitRelQuotientStabilizerMap (a : FiniteAdelicPoints R K H ⧸ U) ∘
    orbitRelQuotientLevelArithmeticEquiv U a

/-- The map `Γ_a\E → X_U` sends the orbit of `x` to `[x, a]_U`. -/
@[simp]
theorem fiberMap_mk (a : FiniteAdelicPoints R K H) (x : E) :
    fiberMap U a (Quotient.mk _ x) = mk U x a := by
  rw [fiberMap, Function.comp_apply, orbitRelQuotientLevelArithmeticEquiv_mk,
    TauCeti.MulAction.orbitRelQuotientStabilizerMap_mk, mk_def]

/-- The map `Γ_a\E → X_U` is injective. -/
theorem fiberMap_injective (a : FiniteAdelicPoints R K H) :
    Function.Injective (fiberMap (E := E) U a) :=
  (TauCeti.MulAction.orbitRelQuotientStabilizerMap_injective _).comp (Equiv.injective _)

/-- The points of `Γ_a\E` lie over the double coset of `a`. -/
@[simp]
theorem toClassSet_fiberMap (a : FiniteAdelicPoints R K H)
    (q : orbitRel.Quotient (levelArithmetic a U) E) :
    toClassSet (fiberMap U a q) = DoubleCoset.mk (finiteDiagonal R K H).range U a := by
  induction q using Quotient.inductionOn with | h x =>
  rw [fiberMap_mk, toClassSet_mk]

/-- The image of `Γ_a\E` in `X_U` is the fibre over the double coset of `a`. -/
theorem range_fiberMap (a : FiniteAdelicPoints R K H) :
    Set.range (fiberMap (E := E) U a) =
      toClassSet ⁻¹' {DoubleCoset.mk (finiteDiagonal R K H).range U a} := by
  rw [fiberMap, (Equiv.surjective _).range_comp,
    BalancedProduct.range_orbitRelQuotientStabilizerMap]
  ext s
  rw [Set.mem_preimage, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff,
    toClassSet, Equiv.symm_apply_eq, doubleCosetEquivOrbitRelQuotient_mk]

/-- **Change of level and representative.** Let `U' ≤ U`, and let `γ ∈ G(K)` and `u ∈ U`. The level
map `X_{U'} → X_U` carries the piece of `γ a u` to the piece of `a` by `[x] ↦ [γ⁻¹ x]`. For equal
levels this is the change of representative of a double coset. -/
theorem levelMap_fiberMap_mul (h : U' ≤ U) (γ : WithConv (H →ₐ[K] K))
    (a : FiniteAdelicPoints R K H) {u : FiniteAdelicPoints R K H} (hu : u ∈ U) (x : E) :
    levelMap h (fiberMap U' (finiteDiagonal R K H γ * a * u) (Quotient.mk _ x)) =
      fiberMap U a (Quotient.mk _ (γ⁻¹ • x)) := by
  rw [fiberMap_mk, fiberMap_mk, levelMap_mk, mk_mul_of_mem _ _ hu, ← mk_smul_smul γ (γ⁻¹ • x) a,
    smul_inv_smul, rational_smul_def]

/-- When the class set of `U` is a point, the map `Γ_a\E → X_U` is surjective. -/
theorem fiberMap_surjective [Subsingleton (ClassSet U)] (a : FiniteAdelicPoints R K H) :
    Function.Surjective (fiberMap (E := E) U a) := by
  rw [← Set.range_eq_univ, range_fiberMap, Set.eq_univ_iff_forall]
  exact fun _ ↦ Subsingleton.elim _ _

/-! ### Classes with a fixed finite adelic point -/

/-- For a fixed finite adelic point `a`, the classes `[x, a]_U` and `[y, a]_U` agree exactly when
`x` and `y` are in the same orbit of the arithmetic group `G(K) ∩ a U a⁻¹`. -/
theorem mk_eq_mk_left_iff {x y : E} {a : FiniteAdelicPoints R K H} :
    mk U x a = mk U y a ↔ ∃ γ ∈ levelArithmetic a U, y = γ • x := by
  rw [eq_comm, ← fiberMap_mk, ← fiberMap_mk, (fiberMap_injective a).eq_iff, Quotient.eq,
    orbitRel_apply, mem_orbit_iff]
  simp only [Subtype.exists, Subgroup.mk_smul, exists_prop, eq_comm]

/-- When the class set of `U` is a point, every class is of the form `[x, a]_U` for a fixed finite
adelic point `a`, for instance `a = 1`. -/
theorem mk_left_surjective [Subsingleton (ClassSet U)] (a : FiniteAdelicPoints R K H) :
    Function.Surjective fun x : E ↦ mk U x a := by
  simpa only [Function.comp_def, fiberMap_mk] using
    (fiberMap_surjective (E := E) a).comp Quotient.mk_surjective

/-! ### The topology of the pieces -/

section Topology

variable [TopologicalSpace E]

/-- The map `Γ_a\E → X_U` is continuous, for every level `U`. -/
@[fun_prop]
theorem continuous_fiberMap (a : FiniteAdelicPoints R K H) :
    Continuous (fiberMap (E := E) U a) :=
  isQuotientMap_quotient_mk'.continuous_iff.2 <|
    (continuous_mk continuous_id continuous_const).congr fun x ↦ (fiberMap_mk a x).symm

/-- The identification of `Γ_a\E` with the orbit space of the stabilizer of `a U`, as a
homeomorphism. -/
private def orbitRelQuotientLevelArithmeticHomeomorph (U : Subgroup (FiniteAdelicPoints R K H))
    (a : FiniteAdelicPoints R K H) :
    orbitRel.Quotient (levelArithmetic a U) E ≃ₜ
      orbitRel.Quotient (stabilizer (WithConv (H →ₐ[K] K)) (a : FiniteAdelicPoints R K H ⧸ U)) E :=
  Homeomorph.Quotient.congrRight fun _ _ ↦ by rw [stabilizer_mk]

private theorem orbitRelQuotientLevelArithmeticHomeomorph_mk (a : FiniteAdelicPoints R K H)
    (x : E) :
    orbitRelQuotientLevelArithmeticHomeomorph U a (Quotient.mk _ x) = Quotient.mk _ x := by
  rw [orbitRelQuotientLevelArithmeticHomeomorph, Homeomorph.Quotient.congrRight_mk]

private theorem coe_orbitRelQuotientLevelArithmeticHomeomorph (a : FiniteAdelicPoints R K H) :
    ⇑(orbitRelQuotientLevelArithmeticHomeomorph (E := E) U a) =
      orbitRelQuotientLevelArithmeticEquiv U a := by
  ext q
  induction q using Quotient.inductionOn with | h x =>
  rw [orbitRelQuotientLevelArithmeticHomeomorph_mk, orbitRelQuotientLevelArithmeticEquiv_mk]

variable [ContinuousConstSMul (WithConv (H →ₐ[K] K)) E]

/-- If `U` is open and `G(K)` acts on `E` by homeomorphisms, the orbit space `Γ_a\E` is an open
subspace of `X_U`. -/
theorem isOpenEmbedding_fiberMap (hU : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (a : FiniteAdelicPoints R K H) : IsOpenEmbedding (fiberMap (E := E) U a) := by
  have := QuotientGroup.discreteTopology hU
  rw [fiberMap, ← coe_orbitRelQuotientLevelArithmeticHomeomorph]
  exact (BalancedProduct.isOpenEmbedding_orbitRelQuotientStabilizerMap _).comp
    (orbitRelQuotientLevelArithmeticHomeomorph U a).isOpenEmbedding

/-- If `U` is open and `G(K)` acts on `E` by homeomorphisms, the map `E → X_U`, `x ↦ [x, a]_U`, is
open for each finite adelic point `a`. By
`TauCeti.AdelicPoints.LocallySymmetricSpace.mk_eq_mk_left_iff` its fibres are the orbits of the
arithmetic group `G(K) ∩ a U a⁻¹`. -/
theorem isOpenMap_mk_left (hU : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (a : FiniteAdelicPoints R K H) : IsOpenMap fun x : E ↦ mk U x a := by
  have : ContinuousConstSMul (levelArithmetic a U) E :=
    ⟨fun γ ↦ continuous_const_smul (γ : WithConv (H →ₐ[K] K))⟩
  simpa only [Function.comp_def, fiberMap_mk] using
    (isOpenEmbedding_fiberMap (E := E) hU a).isOpenMap.comp isOpenQuotientMap_quotientMk.isOpenMap

/-! ### The decomposition -/

/-- **A single class.** If `U` is open, `G(K)` acts on `E` by homeomorphisms and the class set of
`U` is a point, then `[x] ↦ [x, a]_U` is a homeomorphism from `Γ_a\E` onto `X_U`, for any finite
adelic point `a`. -/
def fiberHomeomorph [Subsingleton (ClassSet U)] (hU : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (a : FiniteAdelicPoints R K H) :
    orbitRel.Quotient (levelArithmetic a U) E ≃ₜ LocallySymmetricSpace E U :=
  (isOpenEmbedding_fiberMap hU a).isEmbedding.toHomeomorphOfSurjective (fiberMap_surjective a)

/-- For a single class the homeomorphism is the map `Γ_a\E → X_U`. -/
@[simp]
theorem fiberHomeomorph_apply [Subsingleton (ClassSet U)]
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) (a : FiniteAdelicPoints R K H)
    (q : orbitRel.Quotient (levelArithmetic a U) E) :
    fiberHomeomorph hU a q = fiberMap U a q := by
  rw [fiberHomeomorph, IsEmbedding.toHomeomorphOfSurjective_apply]

/-- For a single class the inverse homeomorphism sends `[x, a]_U` to the orbit of `x`. -/
@[simp]
theorem fiberHomeomorph_symm_mk [Subsingleton (ClassSet U)]
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) (a : FiniteAdelicPoints R K H) (x : E) :
    (fiberHomeomorph hU a).symm (mk U x a) = Quotient.mk _ x := by
  rw [Homeomorph.symm_apply_eq, fiberHomeomorph_apply, fiberMap_mk]

variable {ι : Type*}

/-- **Decomposition by the class set.** Let `U` be open, let `G(K)` act on `E` by homeomorphisms,
and let the family `a i` represent each double coset in `G(K)\G(𝔸_{K,f})/U` once. The maps
`[x] ↦ [x, a_i]_U` form a homeomorphism from the disjoint union of the orbit spaces `Γ_{a_i}\E` onto
`X_U`. -/
def sigmaFiberHomeomorph (hU : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (a : ι → FiniteAdelicPoints R K H)
    (ha : Function.Bijective fun i ↦ DoubleCoset.mk (finiteDiagonal R K H).range U (a i)) :
    (Σ i, orbitRel.Quotient (levelArithmetic (a i) U) E) ≃ₜ LocallySymmetricSpace E U :=
  have := QuotientGroup.discreteTopology hU
  (Homeomorph.sigmaCongrRight fun i ↦ orbitRelQuotientLevelArithmeticHomeomorph U (a i)).trans <|
    BalancedProduct.stabilizerHomeomorph (fun i ↦ (a i : FiniteAdelicPoints R K H ⧸ U)) <| by
      simpa only [Function.comp_def, doubleCosetEquivOrbitRelQuotient_mk] using
        (doubleCosetEquivOrbitRelQuotient U).bijective.comp ha

variable (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) (a : ι → FiniteAdelicPoints R K H)
  (ha : Function.Bijective fun i ↦ DoubleCoset.mk (finiteDiagonal R K H).range U (a i))

/-- On the summand of `i` the decomposition is the map `Γ_{a_i}\E → X_U`. -/
theorem sigmaFiberHomeomorph_apply (i : ι)
    (q : orbitRel.Quotient (levelArithmetic (a i) U) E) :
    sigmaFiberHomeomorph hU a ha ⟨i, q⟩ = fiberMap U (a i) q := by
  have := QuotientGroup.discreteTopology hU
  induction q using Quotient.inductionOn with | h x =>
  rw [sigmaFiberHomeomorph, Homeomorph.trans_apply, Homeomorph.sigmaCongrRight_apply,
    fiberMap_mk, orbitRelQuotientLevelArithmeticHomeomorph_mk,
    BalancedProduct.stabilizerHomeomorph_mk, mk_def]

/-- The decomposition sends the orbit of `x` in the summand of `i` to `[x, a_i]_U`. -/
@[simp]
theorem sigmaFiberHomeomorph_mk (i : ι) (x : E) :
    sigmaFiberHomeomorph hU a ha ⟨i, Quotient.mk _ x⟩ = mk U x (a i) :=
  (sigmaFiberHomeomorph_apply hU a ha i _).trans (fiberMap_mk (a i) x)

/-- The inverse of the decomposition sends `[x, a_i]_U` to the orbit of `x` in the summand of
`i`. -/
@[simp]
theorem sigmaFiberHomeomorph_symm_mk (i : ι) (x : E) :
    (sigmaFiberHomeomorph hU a ha).symm (mk U x (a i)) = ⟨i, Quotient.mk _ x⟩ := by
  rw [Homeomorph.symm_apply_eq, sigmaFiberHomeomorph_mk]

/-- A point in the summand of `i` maps to the double coset of `a i` in the class set. -/
@[simp]
theorem toClassSet_sigmaFiberHomeomorph
    (q : Σ i, orbitRel.Quotient (levelArithmetic (a i) U) E) :
    toClassSet (sigmaFiberHomeomorph hU a ha q) =
      DoubleCoset.mk (finiteDiagonal R K H).range U (a q.1) := by
  rw [sigmaFiberHomeomorph_apply, toClassSet_fiberMap]

end Topology

end

end TauCeti.AdelicPoints.LocallySymmetricSpace
