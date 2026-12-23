/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.StrongApproximation.Basic
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Topology
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal.Units
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Decomposition
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology

/-!
# Examples for strong approximation

* `𝔾ₘ` over `ℚ` does not have strong approximation with respect to the infinite place: a positive
  answer would make `{±1}` dense in `∏ₚ ℤₚˣ`.
* The trivial group has strong approximation with respect to the infinite places and every set of
  finite places.
* The subgroup `G(K_S)` constrains the components outside `S` only. For `𝔾ₘ`, the point with
  component `ϖ ≠ 1` at the finite place `v` and `1` elsewhere lies in `G(K_{v})`, and does not lie
  in `G(K_∅)`. An adelic point with trivial finite component lies in `G(K_∅)`, whatever its infinite
  components are.
-/

public section

open IsDedekindDomain FiniteAdeleRing TauCeti TauCeti.AdelicPoints
open scoped LaurentPolynomial

/-- `𝔾ₘ` over `ℚ` does not have strong approximation with respect to the infinite place. -/
example : ¬HasStrongApproximation ℤ ℚ ℚ[T;T⁻¹] ∅ := by
  intro h
  let e := MultiplicativeGroup.pointsContinuousMulEquiv ℚ (FiniteAdeleRing ℤ ℚ)
  -- The principal ideles are dense in the finite ideles.
  have hd : DenseRange (unitEmbedding ℤ ℚ) := by
    refine (e.surjective.denseRange.comp (hasStrongApproximation_empty_iff.1 h)
      e.continuous).mono ?_
    rintro _ ⟨g, rfl⟩
    refine ⟨MultiplicativeGroup.pointsMulEquiv g, ?_⟩
    ext1
    simp [e]
  -- The everywhere-integral finite ideles are open, and the principal ones among them are `±1`, so
  -- all of them have square `1`.
  have hsq : (integralUnits ℤ ℚ : Set (FiniteAdeleRing ℤ ℚ)ˣ) ⊆ {u | u * u = 1} := by
    refine (hd.open_subset_closure_inter (isOpen_integralUnits ℤ ℚ)).trans
      (closure_minimal ?_ (isClosed_eq (continuous_id.mul continuous_id) continuous_const))
    rintro _ ⟨hu, q, rfl⟩
    have hq : q ∈ (integralUnits ℤ ℚ).comap (unitEmbedding ℤ ℚ) := hu
    rw [comap_unitEmbedding_integralUnits] at hq
    obtain ⟨n, rfl⟩ := hq
    rw [Set.mem_ofPred_eq, ← map_mul, ← map_mul, Int.units_mul_self, map_one, map_one]
  -- But some everywhere-integral finite idele reduces to `2` modulo `5`, and `2 * 2 ≠ 1` there.
  obtain ⟨ε, hε⟩ := units_map_integralAdelesToZMod_surjective 5 (ZMod.unitOfCoprime 2 (by decide))
  have hε' : ε * ε = 1 := by
    have := hsq (a := Units.map (integralAdeles ℤ ℚ).subtype.toMonoidHom ε)
      (mem_integralUnits_iff_val_mem_and_inv_mem.2 ⟨ε.val.property, ε⁻¹.val.property⟩)
    rw [Set.mem_ofPred_eq, ← map_mul] at this
    exact Units.map_injective Subtype.val_injective (this.trans (map_one _).symm)
  have h2 := congrArg (Units.map (integralAdelesToZMod 5 : integralAdeles ℤ ℚ →* ZMod 5)) hε'
  rw [map_mul, hε, map_one] at h2
  exact absurd h2 (by decide)

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The trivial group has strong approximation for every set of finite places. -/
example (S : Set (HeightOneSpectrum R)) : HasStrongApproximation R K K S := by
  have : Subsingleton (AdelicPoints R K K) := (WithConv.equiv _).subsingleton
  refine hasStrongApproximation_iff.2 fun x ↦ subset_closure ?_
  exact ⟨1, 1, fun v _ ↦ map_one _, Subsingleton.elim _ _⟩

/-- The adelic point of `𝔾ₘ` with component `ϖ ≠ 1` at `v` and `1` at every other place lies in
`G(K_{v})`, and not in `G(K_∅)`. -/
example (v : HeightOneSpectrum R) (ϖ : Kˣ) (hϖ : ϖ ≠ 1) :
    let u : (FiniteAdeleRing R K)ˣ := extendByOneUnits (Set.finite_singleton v)
      (Units.map (algebraMap K ((w : ({v} : Set (HeightOneSpectrum R))) →
        w.val.adicCompletion K)).toMonoidHom ϖ)
    let x : AdelicPoints R K K[T;T⁻¹] :=
      finiteEmbed R K _ (MultiplicativeGroup.pointsMulEquiv.symm u)
    x ∈ finiteSupportedOn R K K[T;T⁻¹] {v} ∧ x ∉ finiteSupportedOn R K K[T;T⁻¹] ∅ := by
  intro u x
  have hx (w : HeightOneSpectrum R) :
      localProjection R K _ w x = 1 ↔ (u : FiniteAdeleRing R K) w = 1 := by
    rw [localProjection_finiteEmbed, finiteLocalProjection_def,
      MultiplicativeGroup.mapValue_pointsMulEquiv_symm_apply, EmbeddingLike.map_eq_one_iff,
      Units.ext_iff, Units.val_one, Units.coe_map]
    simp [proj_apply]
  refine ⟨mem_finiteSupportedOn_iff.2 fun w hw ↦ (hx w).2 ?_, fun h ↦ hϖ ?_⟩
  · exact extendByOneUnits_apply_of_notMem _ _ hw
  · have := (hx v).1 (mem_finiteSupportedOn_iff.1 h v (Set.notMem_empty v))
    rw [extendByOneUnits_apply_of_mem _ _ (Set.mem_singleton v)] at this
    exact Units.ext ((algebraMap K (v.adicCompletion K)).injective (by simpa using this))

/-- An adelic point with trivial finite component lies in `G(K_∅)`. -/
example (H : Type*) [CommRing H] [HopfAlgebra K H] (x : AdelicPoints R K H)
    (hx : finiteProjection R K H x = 1) : x ∈ finiteSupportedOn R K H ∅ := by
  rwa [finiteSupportedOn_empty, MonoidHom.mem_ker]
