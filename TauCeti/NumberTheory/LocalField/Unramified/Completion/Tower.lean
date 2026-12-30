/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Completion
public import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
public import TauCeti.NumberTheory.LocalField.Unramified.Factorization
import TauCeti.Algebra.Group.Pow
import TauCeti.NumberTheory.LocalField.Norm.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.RingTheory.Unramified.Diagonal

/-!
# The completed maximal unramified extension in an unramified tower

Let `E'/E` be an unramified extension of nonarchimedean local fields, of residue degree `d`. The
maximal unramified extension of `E'` is also that of `E`. As `Breve E` and `Breve E'` are
constructed in the algebraic closures of `E` and of `E'`, they are not equal, but an isomorphism of
these algebraic closures over `E` gives an isomorphism `ψ : Breve E ≃ₐ[E] Breve E'`. This file
constructs one and determines what every such `ψ` does to the Frobenius automorphisms `σ` of
`Breve E` and `σ'` of `Breve E'`:

* `ψ ∘ σ ^ d = σ' ∘ ψ` if `ψ` is continuous;
* `ψ ∘ σ ∘ ψ⁻¹` restricts to the arithmetic Frobenius of `E'/E` on `E' ⊆ Breve E'`.

Both follow from the action of the Frobenius automorphisms on the roots of the polynomials
`X^{q^n} − X`.

The tower also describes the norm of `Breve E ⊗[E] K` over `Breve E` for an arbitrary finite
extension `K/E`: the maximal unramified subextension `K₀` of `K/E` embeds into `Breve E`, and `K/K₀`
is totally ramified, so the norm of a unit can be a uniformizer.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.unramifiedTowerEquiv E E'`: an isomorphism of the maximal
  unramified extensions of `E` and `E'` over `E`.
* `TauCeti.MaxUnramifiedCompletion.breveTowerEquiv E E'`: its extension to the completions.

## Main results

* `TauCeti.MaxUnramifiedCompletion.map_frobenius_pow_inertiaDegree`: a continuous `E`-algebra
  homomorphism `Breve E → Breve E'` intertwines `σ ^ d` with `σ'`.
* `TauCeti.MaxUnramifiedCompletion.map_frobenius_symm_algebraMap`: under an `E`-algebra isomorphism
  `Breve E ≃ Breve E'`, the Frobenius `σ` acts on `E'` as the arithmetic Frobenius of `E'/E`.
* `TauCeti.MaxUnramifiedCompletion.isUniformizer_algHom`: an embedding of an extension `E'/E` of
  nonarchimedean local fields into `Breve E` sends uniformizers to uniformizers.
* `TauCeti.MaxUnramifiedCompletion.exists_isUniformizer_norm_tensorProduct`: for a finite extension
  `K/E`, some unit of `Breve E ⊗[E] K` has norm a uniformizer of `Breve E`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter III, §5.
-/

public section
noncomputable section

open ValuativeRel UniformSpace IntermediateField
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

variable (E E' : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Field E'] [ValuativeRel E'] [TopologicalSpace E']
  [IsNonarchimedeanLocalField E'] [Algebra E E'] [ValuativeExtension E E']
  [IsUnramified E E']

/-- **The maximal unramified extensions in an unramified tower.** For an unramified extension `E'/E`
of nonarchimedean local fields, an isomorphism over `E` from the maximal unramified extension of `E`
to that of `E'`. It is the restriction of a chosen isomorphism of the algebraic closures. -/
def unramifiedTowerEquiv : Unramified E ≃ₐ[E] Unramified E' :=
  letI := finite_of_valuativeExtension E E'
  letI := IsAlgClosure.ofAlgebraic E E' (AlgebraicClosure E')
  let e : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E' := IsAlgClosure.equiv E _ _
  (intermediateFieldMap e (Unramified E)).trans <| equivOfEq <|
    e.map_maximalUnramifiedExtension.trans
      (IsUnramified.restrictScalars_maximalUnramifiedExtension (AlgebraicClosure E')).symm

/-- **The completed maximal unramified extensions in an unramified tower.** For an unramified
extension `E'/E` of nonarchimedean local fields, an isomorphism from `Breve E` to `Breve E'` over
`E`. It is the continuous extension of `unramifiedTowerEquiv E E'`. -/
def breveTowerEquiv : Breve E ≃ₐ[E] Breve E' :=
  have := ValuativeExtension.trans E E' (Unramified E')
  have := (unramifiedTowerEquiv E E').isAlgebraic
  Completion.mapAlgEquiv (unramifiedTowerEquiv E E')
    (unramifiedTowerEquiv E E' : Unramified E →ₐ[E] Unramified E').continuous_of_valuativeExtension
    ((unramifiedTowerEquiv E E').symm :
      Unramified E' →ₐ[E] Unramified E).continuous_of_valuativeExtension

/-- The isomorphism `breveTowerEquiv E E'` extends `unramifiedTowerEquiv E E'`. -/
@[simp]
theorem breveTowerEquiv_coe (x : Unramified E) :
    breveTowerEquiv E E' (x : Breve E) = (unramifiedTowerEquiv E E' x : Breve E') :=
  Completion.mapAlgEquiv_coe _ _ _ _

/-- The isomorphism `breveTowerEquiv E E'` is continuous. -/
@[fun_prop, continuity]
theorem continuous_breveTowerEquiv : Continuous (breveTowerEquiv E E') :=
  Completion.continuous_mapAlgEquiv _ _ _

/-- The inverse of `breveTowerEquiv E E'` extends the inverse of `unramifiedTowerEquiv E E'`. -/
@[simp]
theorem breveTowerEquiv_symm_coe (y : Unramified E') :
    (breveTowerEquiv E E').symm (y : Breve E') =
      ((unramifiedTowerEquiv E E').symm y : Breve E) := by
  rw [AlgEquiv.symm_apply_eq, breveTowerEquiv_coe, AlgEquiv.apply_symm_apply]

/-- The inverse of the isomorphism `breveTowerEquiv E E'` is continuous. -/
@[fun_prop, continuity]
theorem continuous_breveTowerEquiv_symm : Continuous (breveTowerEquiv E E').symm :=
  Completion.continuous_mapAlgEquiv_symm _ _ _

variable {E E'}

omit [IsUnramified E E'] in
/-- **The Frobenius automorphisms in a tower.** Let `d` be the residue degree of an extension `E'/E`
of nonarchimedean local fields. A continuous homomorphism from `Breve E` to `Breve E'` over `E`
intertwines the `d`-th power of the Frobenius of `Breve E` with the Frobenius of `Breve E'`. -/
theorem map_frobenius_pow_inertiaDegree {ψ : Breve E →ₐ[E] Breve E'} (hψ : Continuous ψ)
    (x : Breve E) : ψ ((frobenius E ^ inertiaDegree E E') x) = frobenius E' (ψ x) := by
  have hσ : Continuous (frobenius E ^ inertiaDegree E E') := by
    rw [AlgEquiv.coe_pow]
    exact continuous_frobenius.iterate _
  refine congrFun (Completion.ext (hψ.comp hσ) (continuous_frobenius.comp hψ) fun y ↦ ?_) x
  let ι : Unramified E →ₐ[E] Breve E := IsScalarTower.toAlgHom E (Unramified E) (Breve E)
  have hι (y) : ι y = y := congrFun (coe_toAlgHom E) y
  let φ₁ : Unramified E →ₐ[E] Breve E' :=
    (ψ.comp (frobenius E ^ inertiaDegree E E' : Breve E ≃ₐ[E] Breve E).toAlgHom).comp ι
  let φ₂ : Unramified E →ₐ[E] Breve E' :=
    ((frobenius E' : Breve E' →ₐ[E'] Breve E').restrictScalars E).comp (ψ.comp ι)
  suffices h : φ₁ = φ₂ by simpa [φ₁, φ₂, hι] using DFunLike.congr_fun h y
  refine algHom_ext_of_eq_adjoin E (maximalUnramifiedExtension_eq_adjoin E (AlgebraicClosure E))
    fun z hz ↦ ?_
  obtain ⟨f, hf, hz⟩ := hz
  have hzE : z ∈ Unramified E :=
    (maximalUnramifiedExtension_eq_adjoin E (AlgebraicClosure E)).ge
      (subset_adjoin E _ ⟨f, hf, hz⟩)
  have hx : ι ⟨z, hzE⟩ ^ Nat.card 𝓀[E] ^ f = ι ⟨z, hzE⟩ := by
    rw [← map_pow]
    exact congrArg ι (Subtype.ext hz)
  have hy : ψ (ι ⟨z, hzE⟩) ^ Nat.card 𝓀[E'] ^ f = ψ (ι ⟨z, hzE⟩) := by
    rw [natCard_residueField E E', ← pow_mul, mul_comm, pow_mul, ← map_pow, pow_pow_eq_self hx]
  calc ψ ((frobenius E ^ inertiaDegree E E') (ι ⟨z, hzE⟩))
      = ψ (ι ⟨z, hzE⟩) ^ Nat.card 𝓀[E'] := by
        rw [frobenius_pow_apply_of_pow_natCard_pow_eq_self hf hx, map_pow,
          natCard_residueField E E']
    _ = frobenius E' (ψ (ι ⟨z, hzE⟩)) := (frobenius_apply_of_pow_natCard_pow_eq_self hf hy).symm

attribute [local instance] IsUnramified.isGalois

/-- **Frobenius on the lower field of a tower.** Let `E'/E` be an unramified extension of
nonarchimedean local fields. Under an isomorphism from `Breve E` to `Breve E'` over `E`, the
Frobenius of `Breve E` acts on `E'` as the arithmetic Frobenius of `E'/E`. -/
theorem map_frobenius_symm_algebraMap [Module.Finite E E'] (ψ : Breve E ≃ₐ[E] Breve E') (s : E') :
    ψ (frobenius E (ψ.symm (algebraMap E' (Breve E') s))) =
      algebraMap E' (Breve E') (frobeniusAlgEquiv (K := E) s) := by
  have hE := IsUnramified.unramifiedExtension_inertiaDegree_eq_top E E'
  let ι : E' →ₐ[E] Breve E' := IsScalarTower.toAlgHom E E' (Breve E')
  suffices h : ((ψ.autCongr (frobenius E)).toAlgHom.comp ι).comp
      (unramifiedExtension E E' (inertiaDegree E E')).val =
      (ι.comp (frobeniusAlgEquiv (K := E) (L := E')).toAlgHom).comp
      (unramifiedExtension E E' (inertiaDegree E E')).val by
    simpa [ι, AlgEquiv.autCongr_apply] using DFunLike.congr_fun h ⟨s, hE ▸ mem_top⟩
  refine algHom_ext_of_eq_adjoin E (unramifiedExtension_def E E' _) fun z hz ↦ ?_
  rw [Polynomial.mem_rootSet, map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero] at hz
  have hz' : ψ.symm (ι z) ^ Nat.card 𝓀[E] ^ inertiaDegree E E' = ψ.symm (ι z) := by
    rw [← map_pow, ← map_pow, hz.2]
  have hd := (inertiaDegree_pos (K := E) (L := E')).ne'
  calc ψ (frobenius E (ψ.symm (ι z))) = ι z ^ Nat.card 𝓀[E] := by
        rw [frobenius_apply_of_pow_natCard_pow_eq_self hd hz', map_pow, AlgEquiv.apply_symm_apply]
    _ = ι (frobeniusAlgEquiv (K := E) z) := by
        rw [frobeniusAlgEquiv_apply_of_pow_natCard_pow_eq_self hd hz.2, map_pow]

omit [IsUnramified E E'] in
/-- An embedding over `E` of an extension `E'` of `E` into `Breve E` sends uniformizers to
uniformizers. Such an extension is unramified. -/
theorem isUniformizer_algHom (ι : E' →ₐ[E] Breve E) {π : E'ˣ} (hπ : IsUniformizer E' π) :
    (valuation (Breve E)).IsUniformizer (ι π) := by
  have := finite_of_valuativeExtension E E'
  let _ := ι.toAlgebra
  have : ValuativeExtension E' (Breve E) := ι.valuativeExtension
  -- For a uniformizer `ϖ` of `E` and `e = e(E'/E)`, the element `u = ϖ / π ^ e` is a unit.
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer E
  let j : E'ˣ →* (Breve E)ˣ := Units.map (ι : E' →* Breve E)
  let ϖ' : E'ˣ := Units.map (algebraMap E E' : E →* E') ϖ
  have hu : valuation E' (ϖ' / π ^ ramificationIndex E E' : E'ˣ) = 1 := by
    rw [← normalizedValuation_eq_one_iff, map_div, map_pow, normalizedValuation_algebraMap,
      (isUniformizer_def _).1 hϖ, (isUniformizer_def _).1 hπ, div_self']
  have hu' : (valuation (Breve E)).normalizedValuation
      (j (ϖ' / π ^ ramificationIndex E E')) = 1 := by
    have h := ValuativeExtension.mapValueGroupWithZero_valuation (A := E') (B := Breve E)
      (ϖ' / π ^ ramificationIndex E E' : E'ˣ)
    rw [hu, map_one] at h
    -- `algebraMap E' (Breve E)` is `ι` by the definition of `ι.toAlgebra`.
    exact ((valuation (Breve E)).normalizedValuation_eq_one_iff).2 h.symm
  have hj : j ϖ' = Units.map (algebraMap E (Breve E) : E →* Breve E) ϖ :=
    Units.ext (ι.commutes _)
  rw [map_div, map_pow, map_div, map_pow, hj, normalizedValuation_algebraMap_of_isUniformizer hϖ,
    div_eq_one] at hu'
  -- So `1 = e * m` for the normalized valuation `m` of `ι π`, and therefore `m = 1`.
  have hm := congrArg Multiplicative.toAdd hu'
  rw [toAdd_ofAdd, toAdd_pow, nsmul_eq_mul, eq_comm, Int.mul_eq_one_iff_eq_one_or_neg_one] at hm
  exact ((valuation (Breve E)).normalizedValuation_eq_ofAdd_one_iff (u := j π)).1
    (Multiplicative.toAdd.injective (by rw [toAdd_ofAdd]; omega))

variable (E) in
/-- **Uniformizers are norms from `Breve E ⊗[E] K`.** For a finite extension `K/E` of nonarchimedean
local fields, which may be ramified or inseparable, some unit of `Breve E ⊗[E] K` has norm a
uniformizer of `Breve E`. The norm of `1 ⊗ x` for `x` in `K` has valuation divisible by the residue
degree of `K/E`, so it does not suffice in general. -/
theorem exists_isUniformizer_norm_tensorProduct (K : Type*) [Field K] [Algebra E K]
    [Module.Finite E K] :
    ∃ y : (Breve E ⊗[E] K)ˣ,
      (valuation (Breve E)).IsUniformizer (Algebra.norm (Breve E) (y : Breve E ⊗[E] K)) := by
  -- Give `K` its structure of a local field, and its maximal unramified subextension `K₀` too.
  let _ := algebraicExtensionValuativeRel E K
  let _ := algebraicExtensionNormedFieldTopology E K
  have := finiteExtension_isNonarchimedeanLocalField E K
  have := algebraicExtension_valuativeExtension E K
  let K₀ := unramifiedExtension E K (inertiaDegree E K)
  let _ := finiteIntermediateFieldValuativeRel E K K₀
  let _ := finiteIntermediateFieldTopology E K K₀
  have := finiteIntermediateField_isNonarchimedeanLocalField E K K₀
  have := finiteIntermediateField_valuativeExtension E K K₀
  have : IsUnramified E K₀ := isUnramified_unramifiedExtension_inertiaDegree E K
  have : IsGalois E K₀ := IsUnramified.isGalois E K₀
  -- `K/K₀` is totally ramified, so the norm of a uniformizer `ϖ` of `K` is a uniformizer of `K₀`.
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  have hN : IsUniformizer K₀ (Algebra.normUnits K₀ ϖ) := (isUniformizer_normUnits_iff hϖ).2
    (isTotallyRamified_unramifiedExtension_inertiaDegree E K).inertiaDegree_eq_one
  -- Embed `K₀` into `Breve E`, and lift `1 ⊗ ϖ` from `Breve E ⊗[K₀] K` to `Breve E ⊗[E] K`.
  let ι : K₀ →ₐ[E] Breve E :=
    ((breveTowerEquiv E K₀).symm : Breve K₀ →ₐ[E] Breve E).comp
      (IsScalarTower.toAlgHom E K₀ (Breve K₀))
  let _ := ι.toAlgebra
  have : IsScalarTower E K₀ (Breve E) := .of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  have : Algebra.FormallyUnramified E K₀ := .of_isSeparable E K₀
  obtain ⟨y, hy⟩ :=
    Algebra.FormallyUnramified.exists_unit_norm_tensorProduct_eq (R := E) (S := K₀) (Breve E) ϖ
  refine ⟨y, hy ▸ ?_⟩
  have h := isUniformizer_algHom ι hN
  rw [Algebra.coe_normUnits] at h
  -- `algebraMap K₀ (Breve E)` is `ι` by the definition of `ι.toAlgebra`.
  exact h

end TauCeti.MaxUnramifiedCompletion
