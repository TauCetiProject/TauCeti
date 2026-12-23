/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import TauCeti.NumberTheory.NumberField.InfinitePlace.CharacterMultiplicity
public import TauCeti.NumberTheory.NumberField.Units.Log.Embedding
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.TensorProduct.Torsion

/-!
# The multiplicity of a character in the units of a number field

Let `L` be a number field, `G = Aut(L/K)` for a subfield `K`, and let `k` be a field which is an
`ℝ`-algebra, for instance `ℂ`. The weighted logarithms `w ↦ mult w * log w(u)` of a unit `u` of
`𝓞 L`, read as a vector of the permutation module `k[S_∞(L)]` on the infinite places of `L`, extend
to a `G`-equivariant `k`-linear map

`k ⊗[ℤ] (𝓞 L)ˣ → k[S_∞(L)]`

(`TauCeti.NumberField.Units.unitsLog`). Dirichlet's unit theorem says that this map is
injective (`TauCeti.NumberField.Units.unitsLog_injective`) with image the augmentation
submodule of vectors with coefficient sum zero
(`TauCeti.NumberField.Units.range_unitsLog`). The roots of unity die in `A ⊗[ℤ] (𝓞 L)ˣ` for any
ring `A` which is a `ℚ`-vector space, which is therefore spanned by a fundamental system of units
(`TauCeti.NumberField.Units.span_range_one_tmul_fundSystem`). Over a division ring `A` of
characteristic zero these vectors are linearly independent, so `A ⊗[ℤ] (𝓞 L)ˣ` has dimension the
rank of the units (`TauCeti.NumberField.Units.finrank_tensorProduct_eq_rank`). Over `k`, the
images of a fundamental system under the logarithmic map are linearly independent because the
regulator, a real determinant, is nonzero.

For a nontrivial character `χ : G →* kˣ`, every `χ`-eigenvector of `k[S_∞(L)]` has coefficient sum
zero, so the logarithmic map identifies the `χ`-eigenspaces of `k ⊗[ℤ] (𝓞 L)ˣ` and of
`k[S_∞(L)]` (`TauCeti.NumberField.Units.unitsLogCharEquiv`). For a Galois extension `L/F`
and a nontrivial character `χ` of `Gal(L/F)` that is odd, in the sense that it is not trivial on
the stabilizer of any infinite place of `L` above a real place of `F`, the multiplicity of `χ` in
`k ⊗[ℤ] (𝓞 L)ˣ` is therefore the number `r₂(F)` of complex places of `F`
(`TauCeti.NumberField.Units.finrank_charEigenspace_units_eq_nrComplexPlaces`). The
hypothesis concerns the actual stabilizers, so no assumption on the roots of unity in the Galois
closure of `F` is needed.

## Main definitions

* `TauCeti.NumberField.Units.unitsLog`: the logarithmic map
  `k ⊗[ℤ] (𝓞 L)ˣ → k[S_∞(L)]` as an intertwining map.
* `TauCeti.NumberField.Units.unitsLogCharEquiv`: for a nontrivial character `χ`, the
  isomorphism of `χ`-eigenspaces induced by the logarithmic map.

## Main results

* `TauCeti.NumberField.Units.span_range_one_tmul_fundSystem`,
  `TauCeti.NumberField.Units.linearIndependent_one_tmul_fundSystem`,
  `TauCeti.NumberField.Units.finrank_tensorProduct_eq_rank`: a fundamental system of units is a
  basis of `A ⊗[ℤ] (𝓞 L)ˣ` over a division ring `A` of characteristic zero, which has dimension
  `rank L`.
* `TauCeti.NumberField.Units.unitsLog_injective`,
  `TauCeti.NumberField.Units.range_unitsLog`: the logarithmic map is injective, with
  image the augmentation submodule.
* `TauCeti.NumberField.Units.finrank_charEigenspace_units`: for a nontrivial
  character, the multiplicity in the units is the multiplicity in the permutation module of the
  infinite places.
* `TauCeti.NumberField.Units.finrank_charEigenspace_units_eq_nrComplexPlaces`: the
  multiplicity of a nontrivial odd character in the units is `r₂(F)`.

## References

* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023); arXiv:1712.04887v3, Proposition 2.12.
* J. Neukirch, *Algebraic Number Theory*, Chapter I, §7 (Dirichlet's unit theorem).
-/

public noncomputable section

open Module MonoidAlgebra NumberField NumberField.InfinitePlace NumberField.Units
  NumberField.Units.dirichletUnitTheorem Representation TensorProduct

namespace TauCeti.NumberField.Units

/-! ### The units after extending scalars to characteristic zero -/

section TensorProduct

variable (L : Type*) [Field L] [NumberField L] (A : Type*)

/-- The vectors `1 ⊗ ε` for a fundamental system of units `ε` span `A ⊗[ℤ] (𝓞 L)ˣ` for a ring `A`
which is a `ℚ`-vector space: the roots of unity die after extending scalars. -/
theorem span_range_one_tmul_fundSystem [Ring A] [Module ℚ A] :
    Submodule.span A (Set.range fun i ↦ (1 : A) ⊗ₜ[ℤ] Additive.ofMul (fundSystem L i)) = ⊤ := by
  rw [← Set.image_univ, ← Set.image_image (fun x : Additive (𝓞 L)ˣ ↦ (1 : A) ⊗ₜ[ℤ] x),
    Set.image_univ]
  refine span_one_tmul_eq_top_of_isOfFinAddOrder fun x ↦ ?_
  obtain ⟨⟨ζ, n⟩, hx, -⟩ := exist_unique_eq_mul_prod L x.toMul
  refine ⟨∑ i, n i • Additive.ofMul (fundSystem L i), AddSubgroup.sum_mem _ fun i _ ↦
    AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _, ?_⟩
  have hx' : x = Additive.ofMul (ζ : (𝓞 L)ˣ) + ∑ i, n i • Additive.ofMul (fundSystem L i) := by
    rw [← ofMul_toMul x, hx]
    simp [ofMul_prod, ofMul_zpow]
  rw [hx', add_sub_cancel_right, isOfFinAddOrder_ofMul_iff]
  exact (CommGroup.mem_torsion _).1 ζ.property

/-- `A ⊗[ℤ] (𝓞 L)ˣ` is finitely generated, by a fundamental system of units. -/
instance [Ring A] [Module ℚ A] : Module.Finite A (A ⊗[ℤ] Additive (𝓞 L)ˣ) :=
  Module.finite_def.2 (Submodule.fg_def.2
    ⟨_, Set.finite_range _, span_range_one_tmul_fundSystem L A⟩)

/-- The vectors `1 ⊗ ε` for a fundamental system of units `ε` are linearly independent over a
division ring `A` of characteristic zero, which is flat over `ℤ`, because the `ε` are linearly
independent modulo torsion. -/
theorem linearIndependent_one_tmul_fundSystem [DivisionRing A] [CharZero A] :
    LinearIndependent A fun i ↦ (1 : A) ⊗ₜ[ℤ] Additive.ofMul (fundSystem L i) := by
  refine Flat.linearIndependent_one_tmul (LinearIndependent.of_comp
    (AddMonoidHom.toIntLinearMap (M₂ := Additive ((𝓞 L)ˣ ⧸ torsion L))
      (QuotientGroup.mk' (torsion L)).toAdditive) ?_)
  convert (basisModTorsion L).linearIndependent
  ext i
  exact fundSystem_mk L i

/-- **Dirichlet's unit theorem after extending scalars**: for a division ring `A` of characteristic
zero, `A ⊗[ℤ] (𝓞 L)ˣ` has dimension the rank `r₁ + r₂ - 1` of the units of `L`. -/
theorem finrank_tensorProduct_eq_rank [DivisionRing A] [CharZero A] :
    finrank A (A ⊗[ℤ] Additive (𝓞 L)ˣ) = rank L := by
  rw [← finrank_top, ← span_range_one_tmul_fundSystem L A,
    finrank_span_eq_card (linearIndependent_one_tmul_fundSystem L A), Fintype.card_fin]

end TensorProduct

variable (K L k : Type*) [Field K] [Field L] [NumberField L] [Algebra K L] [Field k] [Algebra ℝ k]

/-! ### The logarithmic map with coefficients in `k` -/

/-- The weighted logarithms `(mult w * log w(x))_w` of a unit, as a vector of the permutation
module `k[S_∞(L)]`. -/
private def logVector : Additive (𝓞 L)ˣ →ₗ[ℤ] k[InfinitePlace L] :=
  AddMonoidHom.toIntLinearMap
    { toFun x := ∑ w, single w (algebraMap ℝ k (logSpaceExtend L (logEmbedding L x) w))
      map_zero' := by simp
      map_add' x y := by simp [Finset.sum_add_distrib, single_add] }

variable {L k} in
private theorem coeff_logVector (x : Additive (𝓞 L)ˣ) (w : InfinitePlace L) :
    (logVector L k x).coeff w = algebraMap ℝ k (logSpaceExtend L (logEmbedding L x) w) := by
  classical
  simp [logVector, coeff_sum, coeff_single, Finsupp.single_apply]

/-- The weighted logarithms are equivariant for the Galois action on units and on places. -/
private theorem logVector_ofMulDistribMulAction (σ : L ≃ₐ[K] L) (x : Additive (𝓞 L)ˣ) :
    logVector L k (ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ σ x) =
      ofMulAction k (L ≃ₐ[K] L) (InfinitePlace L) σ (logVector L k x) := by
  refine coeff_injective (Finsupp.ext fun w ↦ ?_)
  rw [coeff_ofMulAction, coeff_logVector, coeff_logVector, ofMulDistribMulAction_apply_apply,
    Additive.ofMul_smul, ofMul_toMul, logEmbedding_smul, logSpaceExtend_logSpaceRep]

/-- **The logarithmic map of the units with coefficients in `k`.** For a field `k` which is an
`ℝ`-algebra, the `k`-linear extension `k ⊗[ℤ] (𝓞 L)ˣ → k[S_∞(L)]` of the map sending a unit `u`
to its weighted logarithms `(mult w * log w(u))_w` at the infinite places of `L`
(`TauCeti.NumberField.Units.coeff_unitsLog_tmul`). It intertwines the Galois action of
`Aut(L/K)` on the units with the permutation of the infinite places. -/
def unitsLog :
    IntertwiningMap ((ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).baseChange k)
      (ofMulAction k (L ≃ₐ[K] L) (InfinitePlace L)) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _ ((logVector L k).liftBaseChange k)
    ((LinearMap.isIntertwiningMap_liftBaseChange_iff _ _ _).2
      (logVector_ofMulDistribMulAction K L k)).isIntertwining

variable {K L k}

private theorem unitsLog_tmul (a : k) (x : Additive (𝓞 L)ˣ) :
    unitsLog K L k (a ⊗ₜ x) = a • logVector L k x :=
  LinearMap.liftBaseChange_tmul _ _ _ _

/-- The logarithmic map sends `a ⊗ u` to `a` times the vector of weighted logarithms of `u`. -/
@[simp]
theorem coeff_unitsLog_tmul (a : k) (u : (𝓞 L)ˣ) (w : InfinitePlace L) :
    (unitsLog K L k (a ⊗ₜ Additive.ofMul u)).coeff w =
      a * algebraMap ℝ k (w.mult * Real.log (w u)) := by
  rw [unitsLog_tmul, coeff_smul_apply, coeff_logVector, logSpaceExtend_logEmbedding,
    smul_eq_mul]

/-! ### Dirichlet's unit theorem with coefficients in `k` -/

/-- The weighted logarithms of a fundamental system of units are linearly independent over `k`:
their coordinates away from `w₀` form a matrix whose determinant is, up to sign, the regulator. -/
private theorem linearIndependent_logVector_fundSystem :
    LinearIndependent k fun i ↦ logVector L k (Additive.ofMul (fundSystem L i)) := by
  classical
  let e := equivFinRank L
  let M : Matrix {w : InfinitePlace L // w ≠ w₀} {w : InfinitePlace L // w ≠ w₀} ℝ :=
    Matrix.of fun i ↦ logEmbedding L (Additive.ofMul (fundSystem L (e.symm i)))
  have hM : M.det ≠ 0 := abs_ne_zero.1 (regulator_eq_det' L ▸ regulator_ne_zero L)
  have hN : ((algebraMap ℝ k).mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ (algebraMap ℝ k).injective).2 hM
  -- the coordinates away from `w₀`
  let restr : k[InfinitePlace L] →ₗ[k] {w : InfinitePlace L // w ≠ w₀} → k :=
    LinearMap.pi fun w ↦ (MonoidAlgebra.basis (InfinitePlace L) k).coord w.val
  have hrestr : restr ∘ (fun i ↦ logVector L k (Additive.ofMul (fundSystem L i))) ∘ e.symm =
      fun i ↦ (algebraMap ℝ k).mapMatrix M i := by
    ext i w
    simp [restr, M, coeff_logVector]
  rw [← linearIndependent_equiv e.symm]
  exact LinearIndependent.of_comp restr (hrestr ▸ Matrix.linearIndependent_rows_of_det_ne_zero hN)

/-- The logarithmic map has image the span of the weighted logarithms of a fundamental system. -/
private theorem range_unitsLog_eq_span :
    LinearMap.range (unitsLog K L k).toLinearMap =
      Submodule.span k (Set.range fun i ↦ logVector L k (Additive.ofMul (fundSystem L i))) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℝ k).injective
  rw [LinearMap.range_eq_map, ← span_range_one_tmul_fundSystem L k, Submodule.map_span,
    ← Set.range_comp]
  congr 2
  ext i
  simp [unitsLog_tmul]

private theorem finrank_range_unitsLog :
    finrank k (LinearMap.range (unitsLog K L k).toLinearMap) = rank L := by
  rw [range_unitsLog_eq_span, finrank_span_eq_card linearIndependent_logVector_fundSystem,
    Fintype.card_fin]

/-- **Dirichlet's unit theorem with coefficients in `k`, injectivity**: the logarithmic map
`k ⊗[ℤ] (𝓞 L)ˣ → k[S_∞(L)]` is injective. -/
theorem unitsLog_injective : Function.Injective (unitsLog K L k) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℝ k).injective
  have hker := (unitsLog K L k).toLinearMap.finrank_range_add_finrank_ker
  rw [finrank_range_unitsLog, finrank_tensorProduct_eq_rank] at hker
  have hbot : LinearMap.ker (unitsLog K L k).toLinearMap = ⊥ :=
    Submodule.finrank_eq_zero.1 (by omega)
  exact fun x y h ↦ LinearMap.ker_eq_bot.1 hbot <| by
    rwa [IntertwiningMap.toLinearMap_apply, IntertwiningMap.toLinearMap_apply]

/-- **Dirichlet's unit theorem with coefficients in `k`, image**: the image of the logarithmic
map `k ⊗[ℤ] (𝓞 L)ˣ → k[S_∞(L)]` is the augmentation submodule of vectors whose coefficients sum to
zero. -/
theorem range_unitsLog :
    LinearMap.range (unitsLog K L k).toLinearMap =
      (augmentationSubrepresentation k (L ≃ₐ[K] L) (InfinitePlace L)).toSubmodule := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [range_unitsLog_eq_span, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, toSubmodule_augmentationSubrepresentation, LinearMap.mem_ker,
      Module.Basis.coe_sumCoords]
    simp only [MonoidAlgebra.basis_repr, Finsupp.sum_fintype, id_eq, implies_true,
      coeff_logVector]
    rw [← map_sum, sum_logSpaceExtend, map_zero]
  · rw [finrank_range_unitsLog, finrank_augmentationSubrepresentation,
      NumberField.Units.rank]

/-! ### Character eigenspaces -/

/-- For a nontrivial character, the logarithmic map is bijective on eigenspaces: it is injective,
and every eigenvector of `k[S_∞(L)]` lies in its image, the augmentation submodule. -/
private theorem bijective_charEigenspaceMap_unitsLog (χ : (L ≃ₐ[K] L) →* kˣ)
    (hχ : χ ≠ 1) : Function.Bijective ((unitsLog K L k).charEigenspaceMap χ) := by
  refine ⟨IntertwiningMap.charEigenspaceMap_injective χ unitsLog_injective, fun v ↦ ?_⟩
  obtain ⟨x, hx⟩ : (v : k[InfinitePlace L]) ∈
      LinearMap.range (unitsLog K L k).toLinearMap := by
    rw [range_unitsLog]
    exact charEigenspace_ofMulAction_le_augmentationSubrepresentation χ hχ v.property
  rw [IntertwiningMap.toLinearMap_apply] at hx
  -- the preimage `x` of `v` is an eigenvector, by injectivity and equivariance
  refine ⟨⟨x, (mem_charEigenspace_iff _ χ).2 fun g ↦ unitsLog_injective (K := K) ?_⟩,
    Subtype.ext ((IntertwiningMap.coe_charEigenspaceMap_apply _ _ _).trans hx)⟩
  rw [(unitsLog K L k).isIntertwining, map_smul, hx]
  exact (mem_charEigenspace_iff _ χ).1 v.property g

/-- **The units and the infinite places have the same eigenspaces for a nontrivial character.**
For a field `k` which is an `ℝ`-algebra and a nontrivial character `χ : Aut(L/K) →* kˣ`, the
logarithmic map restricts to an isomorphism from the `χ`-eigenspace of `k ⊗[ℤ] (𝓞 L)ˣ` onto the
`χ`-eigenspace of the permutation module `k[S_∞(L)]` of the infinite places of `L`
(`TauCeti.NumberField.Units.coe_unitsLogCharEquiv_apply`). -/
def unitsLogCharEquiv (χ : (L ≃ₐ[K] L) →* kˣ) (hχ : χ ≠ 1) :
    ((ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).baseChange k).charEigenspace χ ≃ₗ[k]
      (ofMulAction k (L ≃ₐ[K] L) (InfinitePlace L)).charEigenspace χ :=
  LinearEquiv.ofBijective _ (bijective_charEigenspaceMap_unitsLog χ hχ)

/-- The isomorphism of eigenspaces is the restriction of the logarithmic map. -/
@[simp]
theorem coe_unitsLogCharEquiv_apply (χ : (L ≃ₐ[K] L) →* kˣ) (hχ : χ ≠ 1)
    (u : ((ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).baseChange k).charEigenspace χ) :
    (unitsLogCharEquiv χ hχ u : k[InfinitePlace L]) = unitsLog K L k u := by
  rw [unitsLogCharEquiv, LinearEquiv.ofBijective_apply,
    IntertwiningMap.coe_charEigenspaceMap_apply]

/-- **The multiplicity of a nontrivial character in the units** of a number field `L` equals its
multiplicity in the permutation module `k[S_∞(L)]` of the infinite places of `L`, over any field
`k` which is an `ℝ`-algebra. -/
theorem finrank_charEigenspace_units (χ : (L ≃ₐ[K] L) →* kˣ) (hχ : χ ≠ 1) :
    finrank k (((ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).baseChange k).charEigenspace χ) =
      finrank k ((ofMulAction k (L ≃ₐ[K] L) (InfinitePlace L)).charEigenspace χ) :=
  (unitsLogCharEquiv χ hχ).finrank_eq

/-- **The multiplicity of an odd character in the units is `r₂(F)`.** Let `L/F` be a finite
Galois extension of number fields and `k` a field which is an `ℝ`-algebra, such as `ℂ`. Let `χ` be
a nontrivial character of `Gal(L/F)` with values in `k` that is not trivial on the stabilizer of
any infinite place of `L` above a real place of `F`. Then the `χ`-eigenspace of `k ⊗[ℤ] (𝓞 L)ˣ`
has dimension the number `r₂(F)` of complex places of `F`. -/
theorem finrank_charEigenspace_units_eq_nrComplexPlaces {F : Type*} [Field F]
    [NumberField F] [Algebra F L] [IsGalois F L] {χ : Gal(L/F) →* kˣ} (hχ : χ ≠ 1)
    (hodd : ∀ w : InfinitePlace L, (w.comap (algebraMap F L)).IsReal →
      ¬ MulAction.stabilizer Gal(L/F) w ≤ χ.ker) :
    finrank k (((ofMulDistribMulAction Gal(L/F) (𝓞 L)ˣ).baseChange k).charEigenspace χ) =
      nrComplexPlaces F := by
  rw [finrank_charEigenspace_units χ hχ,
    finrank_charEigenspace_ofMulAction_infinitePlace_eq_nrComplexPlaces hodd]

end TauCeti.NumberField.Units
