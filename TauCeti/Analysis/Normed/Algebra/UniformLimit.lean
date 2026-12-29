/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Infty
public import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Ring.IsBounded
import TauCeti.Topology.Separation.Hausdorff

/-!
# Uniform limits of Banach algebras

Let `A i` be normed algebras over a normed field `𝕜`, indexed by an ordered set, with continuous
transition homomorphisms `φ h : A j → A i` for `h : i ≤ j`. The limit of the underlying algebras
consists of all compatible families and carries no norm in general. The *uniform limit*
`TauCeti.uniformLimit φ` consists of the compatible families `a` with `sup ‖a i‖ < ∞`, with the norm
`‖a‖ = sup ‖a i‖`. It is a closed subalgebra of Mathlib's algebra `lp A ∞` of bounded families. So
it is complete when each `A i` is, and its norm is power-multiplicative when the norm of each `A i`
is: the uniform limit of uniform Banach algebras with their spectral norms is again one.

Over a nontrivially normed field `𝕜`, the uniform limit represents the compatible families of
continuous homomorphisms `B → A i` with a common bound. If in addition the norms of the `A i` are
power-multiplicative, every continuous homomorphism `B → A i` is contractive, so the common bound is
automatic, and the uniform limit is the limit for continuous homomorphisms.

The transition maps need not map closed balls to closed balls. They do when they are contractive,
and this is automatic for power-multiplicative norms over a nontrivially normed field
(`ContinuousAlgHom.norm_apply_le_of_isPowMul`). The statements about limits of the unit balls modulo
`ϖ` therefore assume contractive transition maps. All statements about unit balls modulo `ϖ` are for
commutative algebras with ultrametric norms and a scalar `ϖ` with `ϖ ≠ 0` and `‖ϖ‖ < 1`; those that
involve the unit ball of the uniform limit also assume that the index type is nonempty.

The statements hold for any relation `≤` on the index type: neither transitivity of the order nor
functoriality of `φ` is used.

## Main definitions

* `TauCeti.uniformLimit`: the algebra of bounded compatible families.
* `TauCeti.uniformLimit.proj`: the projections.
* `TauCeti.uniformLimit.lift`, `TauCeti.uniformLimit.homEquiv`,
  `TauCeti.uniformLimit.homEquivOfIsPowMul`: the universal property over a nontrivially normed
  field.
* `TauCeti.uniformLimit.map`: the map induced by a morphism of systems.
* `TauCeti.uniformLimit.unitClosedBallQuotientMap`: the comparison of the unit ball modulo
  `ϖ` with the product of the unit balls of the `A i` modulo `ϖ`.
* `TauCeti.uniformLimit.unitClosedBallQuotientLimit`: for contractive transition maps, the limit of
  the unit balls of the `A i` modulo `ϖ`.
* `TauCeti.uniformLimit.unitClosedBallQuotientToLimit`: the comparison with this limit.

## Main results

* `TauCeti.uniformLimit.instCompleteSpace`, `TauCeti.uniformLimit.isPowMul_norm`: the uniform
  limit is complete with power-multiplicative norm if each `A i` is.
* `TauCeti.uniformLimit.exists_norm_le_and_proj_eq_iff`: for `0 ≤ C`, the elements of norm at
  most `C` are the compatible families whose components have norm at most `C`.
* `TauCeti.uniformLimit.exists_isPowerBounded_and_proj_eq_iff`: for power-multiplicative norms over
  a nontrivially normed field, the power-bounded elements of the uniform limit are the compatible
  families of power-bounded elements.
* `TauCeti.uniformLimit.unitClosedBallQuotientMap_injective`: the unit ball of the uniform limit
  modulo `ϖ` embeds into the product of the unit balls modulo `ϖ`.
* `TauCeti.uniformLimit.unitClosedBallQuotientToLimit_injective`: for contractive transition maps it
  embeds into the limit of the unit balls modulo `ϖ`.

## References

* Y. André, *Le lemme d'Abhyankar perfectoide*, Publ. Math. IHÉS **127** (2018), §2.8.1.
-/

public noncomputable section

open TauCeti.NormedRing (PseudoUniformizer)
open scoped ENNReal

namespace TauCeti

variable {𝕜 ι : Type*} [LE ι]

section NormedField

variable [NormedField 𝕜] {A : ι → Type*} [∀ i, NormedRing (A i)] [∀ i, NormOneClass (A i)]
  [∀ i, NormedAlgebra 𝕜 (A i)]

/-- The uniform limit of a projective system of normed algebras `A i` with continuous transition
homomorphisms `φ h : A j → A i` for `h : i ≤ j`: the algebra of the families `a` with
`φ h (a j) = a i` and `sup ‖a i‖ < ∞`, with the norm `sup ‖a i‖`. -/
def uniformLimit (φ : ∀ ⦃i j : ι⦄, i ≤ j → A j →A[𝕜] A i) : Subalgebra 𝕜 (lp A ∞) where
  carrier := {a | ∀ ⦃i j : ι⦄ (h : i ≤ j), φ h (a j) = a i}
  mul_mem' ha hb i j h := by simp [ha h, hb h]
  add_mem' ha hb i j h := by simp [ha h, hb h]
  algebraMap_mem' r i j h := by simpa using AlgHomClass.commutes (φ h) r

variable {φ : ∀ ⦃i j : ι⦄, i ≤ j → A j →A[𝕜] A i}

/-- A bounded family lies in the uniform limit exactly when it is compatible. -/
@[simp]
theorem mem_uniformLimit {a : lp A ∞} :
    a ∈ uniformLimit φ ↔ ∀ ⦃i j : ι⦄ (h : i ≤ j), φ h (a j) = a i := Iff.rfl

variable (φ) in
/-- The underlying set of the uniform limit is the set of compatible bounded families. -/
theorem coe_uniformLimit :
    (uniformLimit φ : Set (lp A ∞)) = {a | ∀ ⦃i j : ι⦄ (h : i ≤ j), φ h (a j) = a i} :=
  Set.ext fun _ ↦ mem_uniformLimit

variable (φ) in
/-- The uniform limit is closed in the algebra of bounded families. -/
theorem isClosed_uniformLimit : IsClosed (uniformLimit φ : Set (lp A ∞)) := by
  have hc (i : ι) : Continuous fun a : lp A ∞ ↦ a i := (lp.lipschitzWith_one_eval ∞ i).continuous
  rw [coe_uniformLimit, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦
    isClosed_forall₂_eq (fun j h ↦ (φ h).continuous.comp (hc j)) fun _ _ ↦ hc i

namespace uniformLimit

/-- A uniform limit of complete algebras is complete. -/
instance instCompleteSpace [∀ i, CompleteSpace (A i)] : CompleteSpace (uniformLimit φ) :=
  (isClosed_uniformLimit φ).completeSpace_coe

variable (φ) in
/-- The projection of the uniform limit to the algebra with index `i`. -/
def proj (i : ι) : uniformLimit φ →A[𝕜] A i where
  toRingHom := (FunLike.evalRingHom (lp A ∞) i).comp (uniformLimit φ).val.toRingHom
  commutes' r := by simp
  cont := (lp.lipschitzWith_one_eval ∞ i).continuous.comp continuous_subtypeVal

@[simp]
theorem coe_apply (a : uniformLimit φ) (i : ι) : (a : lp A ∞) i = proj φ i a := (rfl)

@[simp]
theorem proj_mk (x : lp A ∞) (hx : x ∈ uniformLimit φ) (i : ι) : proj φ i ⟨x, hx⟩ = x i := (rfl)

@[ext]
theorem ext {a b : uniformLimit φ} (h : ∀ i, proj φ i a = proj φ i b) : a = b :=
  Subtype.ext (lp.ext (funext h))

/-- The projections are compatible with the transition maps. -/
@[simp]
theorem apply_proj {i j : ι} (h : i ≤ j) (a : uniformLimit φ) : φ h (proj φ j a) = proj φ i a :=
  mem_uniformLimit.mp a.property h

/-- The projections are compatible with the transition maps. -/
@[simp]
theorem comp_proj {i j : ι} (h : i ≤ j) : (φ h).comp (proj φ j) = proj φ i :=
  ContinuousAlgHom.ext (apply_proj h)

/-- The norm of the uniform limit is the supremum of the norms of the components. -/
theorem norm_eq_ciSup (a : uniformLimit φ) : ‖a‖ = ⨆ i, ‖proj φ i a‖ := by
  simpa only [AddSubgroupClass.coe_norm, coe_apply] using lp.norm_eq_ciSup (a : lp A ∞)

/-- The projections are contractive. -/
theorem norm_proj_le (i : ι) (a : uniformLimit φ) : ‖proj φ i a‖ ≤ ‖a‖ := by
  simpa only [AddSubgroupClass.coe_norm, coe_apply] using
    lp.norm_apply_le_norm ENNReal.top_ne_zero (a : lp A ∞) i

/-- An element of the uniform limit has norm at most `C ≥ 0` exactly when each component has. -/
theorem norm_le_iff {C : ℝ} (hC : 0 ≤ C) {a : uniformLimit φ} :
    ‖a‖ ≤ C ↔ ∀ i, ‖proj φ i a‖ ≤ C :=
  ⟨fun h i ↦ (norm_proj_le i a).trans h, fun h ↦ by
    rw [AddSubgroupClass.coe_norm]
    exact lp.norm_le_of_forall_le hC fun i ↦ by simpa only [coe_apply] using h i⟩

variable (φ) in
/-- The norm of the uniform limit is power-multiplicative if the norm of each algebra of the system
is. -/
theorem isPowMul_norm (hA : ∀ i, IsPowMul (norm : A i → ℝ)) :
    IsPowMul (norm : uniformLimit φ → ℝ) := fun a _ hn ↦ by
  simpa only [AddSubgroupClass.coe_norm, SubmonoidClass.coe_pow] using
    lp.isPowMul_norm_infty hA (a : lp A ∞) hn

/-- A family `x` is an element of the uniform limit of norm at most `C ≥ 0` exactly when it is
compatible and each component has norm at most `C`. If the transition maps are contractive, they
restrict to the closed balls of radius `C`, and the closed ball of the uniform limit is the limit of
these closed balls. -/
theorem exists_norm_le_and_proj_eq_iff {C : ℝ} (hC : 0 ≤ C) {x : ∀ i, A i} :
    (∃ a : uniformLimit φ, ‖a‖ ≤ C ∧ ∀ i, proj φ i a = x i) ↔
      (∀ ⦃i j : ι⦄ (h : i ≤ j), φ h (x j) = x i) ∧ ∀ i, ‖x i‖ ≤ C := by
  constructor
  · rintro ⟨a, ha, hx⟩
    simp only [← hx]
    exact ⟨fun _ _ h ↦ apply_proj h a, (norm_le_iff hC).mp ha⟩
  · rintro ⟨hx, hxC⟩
    let b : lp A ∞ := ⟨x, memℓp_infty ⟨C, Set.forall_mem_range.mpr hxC⟩⟩
    have hbx (i : ι) : b i = x i := rfl
    have hb : b ∈ uniformLimit φ := mem_uniformLimit.mpr fun _ _ h ↦ by
      simpa only [hbx] using hx h
    exact ⟨⟨b, hb⟩, (norm_le_iff hC).mpr fun i ↦ by simpa [hbx] using hxC i,
      fun i ↦ by simp [hbx]⟩

section Lift

variable {B : Type*} [SeminormedRing B] [Algebra 𝕜 B]

/-- The homomorphism into the uniform limit given by a compatible family of homomorphisms
`f i : B → A i` with a common bound. -/
def lift (f : ∀ i, B →A[𝕜] A i) (hf : ∀ ⦃i j : ι⦄ (h : i ≤ j), (φ h).comp (f j) = f i)
    (hb : ∃ C : ℝ, ∀ i b, ‖f i b‖ ≤ C * ‖b‖) : B →A[𝕜] uniformLimit φ where
  toAlgHom := (lp.piAlgHom (fun i ↦ (f i : B →ₐ[𝕜] A i)) fun b ↦
      memℓp_infty (by
        obtain ⟨C, hC⟩ := hb
        exact ⟨C * ‖b‖, Set.forall_mem_range.mpr fun i ↦ hC i b⟩)).codRestrict
    (uniformLimit φ) fun b ↦ mem_uniformLimit.mpr fun _ _ h ↦ by
      simpa using DFunLike.congr_fun (hf h) b
  cont := by
    obtain ⟨C, hC⟩ := hb
    refine AddMonoidHomClass.continuous_of_bound (AlgHom.codRestrict _ _ _) (max C 0) fun b ↦ ?_
    refine (norm_le_iff (by positivity)).mpr fun i ↦ ?_
    rw [← coe_apply, AlgHom.coe_codRestrict, lp.piAlgHom_apply_apply]
    exact (hC i b).trans <| mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg b)

variable (f : ∀ i, B →A[𝕜] A i) (hf : ∀ ⦃i j : ι⦄ (h : i ≤ j), (φ h).comp (f j) = f i)
  (hb : ∃ C : ℝ, ∀ i b, ‖f i b‖ ≤ C * ‖b‖)

@[simp]
theorem proj_lift (i : ι) (b : B) : proj φ i (lift f hf hb b) = f i b :=
  lp.piAlgHom_apply_apply _ _ b i

@[simp]
theorem proj_comp_lift (i : ι) : (proj φ i).comp (lift f hf hb) = f i :=
  ContinuousAlgHom.ext (proj_lift f hf hb i)

/-- A common bound `C ≥ 0` of the family `f` is a bound of `lift f`. -/
theorem norm_lift_le {C : ℝ} (hC : 0 ≤ C) (h : ∀ i b, ‖f i b‖ ≤ C * ‖b‖) (b : B) :
    ‖lift f hf ⟨C, h⟩ b‖ ≤ C * ‖b‖ :=
  (norm_le_iff (by positivity)).mpr fun i ↦ by simpa using h i b

end Lift

/-- Two homomorphisms into the uniform limit are equal if their composites with all projections
are. -/
theorem hom_ext {B : Type*} [Semiring B] [TopologicalSpace B] [Algebra 𝕜 B]
    {g g' : B →A[𝕜] uniformLimit φ}
    (h : ∀ i, (proj φ i).comp g = (proj φ i).comp g') : g = g' :=
  ContinuousAlgHom.ext fun b ↦ ext fun i ↦ DFunLike.congr_fun (h i) b

section Map

variable {A' : ι → Type*} [∀ i, NormedRing (A' i)] [∀ i, NormOneClass (A' i)]
  [∀ i, NormedAlgebra 𝕜 (A' i)] {φ' : ∀ ⦃i j : ι⦄, i ≤ j → A' j →A[𝕜] A' i}

/-- The homomorphism of uniform limits given by a morphism `ψ` of projective systems whose
components have a common bound. -/
def map (ψ : ∀ i, A i →A[𝕜] A' i)
    (hψ : ∀ ⦃i j : ι⦄ (h : i ≤ j), (φ' h).comp (ψ j) = (ψ i).comp (φ h))
    (hb : ∃ C : ℝ, ∀ i a, ‖ψ i a‖ ≤ C * ‖a‖) : uniformLimit φ →A[𝕜] uniformLimit φ' :=
  lift (fun i ↦ (ψ i).comp (proj φ i))
    (fun i j h ↦ by
      rw [← ContinuousAlgHom.comp_assoc, hψ h, ContinuousAlgHom.comp_assoc, comp_proj])
    (by
      obtain ⟨C, hC⟩ := hb
      refine ⟨max C 0, fun i a ↦ (hC i _).trans ?_⟩
      gcongr
      exacts [le_max_left _ _, norm_proj_le i a])

@[simp]
theorem proj_map (ψ : ∀ i, A i →A[𝕜] A' i)
    (hψ : ∀ ⦃i j : ι⦄ (h : i ≤ j), (φ' h).comp (ψ j) = (ψ i).comp (φ h))
    (hb : ∃ C : ℝ, ∀ i a, ‖ψ i a‖ ≤ C * ‖a‖) (i : ι) (a : uniformLimit φ) :
    proj φ' i (map ψ hψ hb a) = ψ i (proj φ i a) :=
  proj_lift _ _ _ i a

@[simp]
theorem map_id : map (φ := φ) (φ' := φ) (fun i ↦ .id 𝕜 (A i)) (fun _ _ _ ↦ by simp)
    ⟨1, fun i a ↦ by simp⟩ = .id 𝕜 (uniformLimit φ) := by
  ext a i
  simp

/-- The map induced by a composite of morphisms of systems is the composite of the induced maps. -/
@[simp]
theorem map_comp_map {A'' : ι → Type*} [∀ i, NormedRing (A'' i)] [∀ i, NormOneClass (A'' i)]
    [∀ i, NormedAlgebra 𝕜 (A'' i)] {φ'' : ∀ ⦃i j : ι⦄, i ≤ j → A'' j →A[𝕜] A'' i}
    {ψ : ∀ i, A i →A[𝕜] A' i} {ψ' : ∀ i, A' i →A[𝕜] A'' i}
    (hψ : ∀ ⦃i j : ι⦄ (h : i ≤ j), (φ' h).comp (ψ j) = (ψ i).comp (φ h))
    (hψ' : ∀ ⦃i j : ι⦄ (h : i ≤ j), (φ'' h).comp (ψ' j) = (ψ' i).comp (φ' h))
    (hb : ∃ C : ℝ, ∀ i a, ‖ψ i a‖ ≤ C * ‖a‖) (hb' : ∃ C : ℝ, ∀ i a, ‖ψ' i a‖ ≤ C * ‖a‖) :
    (map ψ' hψ' hb').comp (map ψ hψ hb) = map (φ := φ) (φ' := φ'') (fun i ↦ (ψ' i).comp (ψ i))
      (fun i j h ↦ by
        rw [← ContinuousAlgHom.comp_assoc, hψ' h, ContinuousAlgHom.comp_assoc, hψ h,
          ContinuousAlgHom.comp_assoc])
      (by
        obtain ⟨C, hC⟩ := hb
        obtain ⟨C', hC'⟩ := hb'
        refine ⟨max C' 0 * C, fun i a ↦ (hC' i _).trans ?_⟩
        rw [mul_assoc]
        gcongr
        exacts [le_max_left _ _, hC i a]) := by
  ext a i
  simp

end Map

end uniformLimit

end NormedField

namespace uniformLimit

section UniversalProperty

variable [NontriviallyNormedField 𝕜] {A : ι → Type*} [∀ i, NormedRing (A i)]
  [∀ i, NormOneClass (A i)] [∀ i, NormedAlgebra 𝕜 (A i)]
  {φ : ∀ ⦃i j : ι⦄, i ≤ j → A j →A[𝕜] A i} {B : Type*} [SeminormedRing B] [NormedAlgebra 𝕜 B]

variable (φ B) in
/-- **The universal property of the uniform limit**: over a nontrivially normed field, the
continuous homomorphisms `B → uniformLimit φ` are the compatible families of continuous
homomorphisms `B → A i` with a common bound. -/
def homEquiv : {f : ∀ i, B →A[𝕜] A i // (∀ ⦃i j : ι⦄ (h : i ≤ j), (φ h).comp (f j) = f i) ∧
    ∃ C : ℝ, ∀ i b, ‖f i b‖ ≤ C * ‖b‖} ≃ (B →A[𝕜] uniformLimit φ) where
  toFun f := lift f.val f.property.1 f.property.2
  invFun g := ⟨fun i ↦ (proj φ i).comp g,
    fun i j h ↦ by rw [← ContinuousAlgHom.comp_assoc, comp_proj], by
      obtain ⟨C, -, hC⟩ := g.toContinuousLinearMap.bound
      exact ⟨C, fun i b ↦ (norm_proj_le i (g b)).trans (hC b)⟩⟩
  left_inv f := Subtype.ext (funext fun i ↦ proj_comp_lift _ _ _ i)
  right_inv g := hom_ext fun i ↦ proj_comp_lift _ _ _ i

@[simp]
theorem proj_homEquiv (f : {f : ∀ i, B →A[𝕜] A i //
    (∀ ⦃i j : ι⦄ (h : i ≤ j), (φ h).comp (f j) = f i) ∧ ∃ C : ℝ, ∀ i b, ‖f i b‖ ≤ C * ‖b‖})
    (i : ι) (b : B) : proj φ i (homEquiv φ B f b) = f.val i b :=
  proj_lift _ f.property.1 f.property.2 i b

@[simp]
theorem homEquiv_symm_apply_coe (g : B →A[𝕜] uniformLimit φ) (i : ι) :
    ((homEquiv φ B).symm g).val i = (proj φ i).comp g := (rfl)

variable (φ B) in
/-- **The uniform limit is the limit for continuous homomorphisms**: over a nontrivially normed
field, if the norm of each `A i` is power-multiplicative, the continuous homomorphisms
`B → uniformLimit φ` are the compatible families of continuous homomorphisms `B → A i`. -/
def homEquivOfIsPowMul (hA : ∀ i, IsPowMul (norm : A i → ℝ)) :
    {f : ∀ i, B →A[𝕜] A i // ∀ ⦃i j : ι⦄ (h : i ≤ j), (φ h).comp (f j) = f i} ≃
      (B →A[𝕜] uniformLimit φ) :=
  (Equiv.subtypeEquivRight fun f ↦ (and_iff_left
    ⟨1, fun i b ↦ by simpa using (f i).norm_apply_le_of_isPowMul (hA i) b⟩).symm).trans
    (homEquiv φ B)

@[simp]
theorem proj_homEquivOfIsPowMul (hA : ∀ i, IsPowMul (norm : A i → ℝ))
    (f : {f : ∀ i, B →A[𝕜] A i // ∀ ⦃i j : ι⦄ (h : i ≤ j), (φ h).comp (f j) = f i})
    (i : ι) (b : B) : proj φ i (homEquivOfIsPowMul φ B hA f b) = f.val i b :=
  proj_homEquiv _ i b

@[simp]
theorem homEquivOfIsPowMul_symm_apply_coe (hA : ∀ i, IsPowMul (norm : A i → ℝ))
    (g : B →A[𝕜] uniformLimit φ) (i : ι) :
    ((homEquivOfIsPowMul φ B hA).symm g).val i = (proj φ i).comp g := (rfl)

end UniversalProperty

section PowerBounded

variable [NontriviallyNormedField 𝕜] {A : ι → Type*} [∀ i, NormedRing (A i)]
  [∀ i, NormOneClass (A i)] [∀ i, NormedAlgebra 𝕜 (A i)]
  {φ : ∀ ⦃i j : ι⦄, i ≤ j → A j →A[𝕜] A i}

/-- Over a nontrivially normed field, if the norm of each `A i` is power-multiplicative, the
power-bounded elements of the uniform limit are the compatible families of power-bounded
elements. -/
theorem exists_isPowerBounded_and_proj_eq_iff
    (hA : ∀ i, IsPowMul (norm : A i → ℝ)) {x : ∀ i, A i} :
    (∃ a : uniformLimit φ, Huber.IsPowerBounded a ∧ ∀ i, proj φ i a = x i) ↔
      (∀ ⦃i j : ι⦄ (h : i ≤ j), φ h (x j) = x i) ∧ ∀ i, Huber.IsPowerBounded (x i) := by
  cases isEmpty_or_nonempty ι
  · exact iff_of_true ⟨0, Huber.isPowerBounded_zero, isEmptyElim⟩ ⟨isEmptyElim, isEmptyElim⟩
  obtain ⟨c, hc, hc1⟩ := NormedField.exists_norm_lt_one 𝕜
  have hc0 : c ≠ 0 := norm_pos_iff.mp hc
  have h (a : uniformLimit φ) : Huber.IsPowerBounded a ↔ ‖a‖ ≤ 1 :=
    (PseudoUniformizer.ofAlgebraMap hc0 hc1).isPseudoUniformizer.isPowerBounded_iff_norm_le_one
      (isPowMul_norm φ hA)
  have h' (i : ι) (y : A i) : Huber.IsPowerBounded y ↔ ‖y‖ ≤ 1 :=
    (PseudoUniformizer.ofAlgebraMap hc0 hc1).isPseudoUniformizer.isPowerBounded_iff_norm_le_one
      (hA i)
  simp only [h, h']
  exact exists_norm_le_and_proj_eq_iff zero_le_one

end PowerBounded

section UnitClosedBall

variable [NormedField 𝕜]

section Transition

variable {A : ι → Type*} [∀ i, SeminormedRing (A i)] [∀ i, NormOneClass (A i)]
  [∀ i, NormedAlgebra 𝕜 (A i)] [∀ i, IsUltrametricDist (A i)]

/-- The restriction of a contractive transition map `φ h : A j → A i` to the closed unit balls. -/
def unitClosedBallTransition (φ : ∀ ⦃i j : ι⦄, i ≤ j → A j →A[𝕜] A i)
    (hφ : ∀ ⦃i j : ι⦄ (h : i ≤ j) (a : A j), ‖φ h a‖ ≤ ‖a‖) {i j : ι} (h : i ≤ j) :
    Subring.unitClosedBall (A j) →+* Subring.unitClosedBall (A i) :=
  (φ h : A j →+* A i).unitClosedBallMap (hφ h)

@[simp]
theorem coe_unitClosedBallTransition {φ : ∀ ⦃i j : ι⦄, i ≤ j → A j →A[𝕜] A i}
    (hφ : ∀ ⦃i j : ι⦄ (h : i ≤ j) (a : A j), ‖φ h a‖ ≤ ‖a‖) {i j : ι} (h : i ≤ j)
    (a : Subring.unitClosedBall (A j)) :
    (unitClosedBallTransition φ hφ h a : A i) = φ h a :=
  RingHom.coe_unitClosedBallMap _ (hφ h) a

end Transition

section Projection

variable {A : ι → Type*} [∀ i, NormedRing (A i)] [∀ i, NormOneClass (A i)]
  [∀ i, NormedAlgebra 𝕜 (A i)] [∀ i, IsUltrametricDist (A i)] [Nonempty ι]

/-- The projection of the closed unit ball of the uniform limit to the closed unit ball of
`A i`. -/
def unitClosedBallProj (φ : ∀ ⦃i j : ι⦄, i ≤ j → A j →A[𝕜] A i) (i : ι) :
    Subring.unitClosedBall (uniformLimit φ) →+* Subring.unitClosedBall (A i) :=
  (proj φ i : uniformLimit φ →+* A i).unitClosedBallMap (norm_proj_le i)

@[simp]
theorem coe_unitClosedBallProj {φ : ∀ ⦃i j : ι⦄, i ≤ j → A j →A[𝕜] A i} (i : ι)
    (a : Subring.unitClosedBall (uniformLimit φ)) :
    (unitClosedBallProj φ i a : A i) = proj φ i a :=
  RingHom.coe_unitClosedBallMap _ (norm_proj_le i) a

/-- The projections of the closed unit balls are compatible with the transition maps. -/
@[simp]
theorem unitClosedBallTransition_unitClosedBallProj {φ : ∀ ⦃i j : ι⦄, i ≤ j → A j →A[𝕜] A i}
    (hφ : ∀ ⦃i j : ι⦄ (h : i ≤ j) (a : A j), ‖φ h a‖ ≤ ‖a‖) {i j : ι} (h : i ≤ j)
    (a : Subring.unitClosedBall (uniformLimit φ)) :
    unitClosedBallTransition φ hφ h (unitClosedBallProj φ j a) = unitClosedBallProj φ i a :=
  Subtype.ext (by simp)

end Projection

section Limit

variable {A : ι → Type*} [∀ i, SeminormedCommRing (A i)] [∀ i, NormOneClass (A i)]
  [∀ i, NormedAlgebra 𝕜 (A i)] [∀ i, IsUltrametricDist (A i)]
  {φ : ∀ ⦃i j : ι⦄, i ≤ j → A j →A[𝕜] A i} {ϖ : 𝕜} (hϖ : ϖ ≠ 0) (hϖ1 : ‖ϖ‖ < 1)
  (hφ : ∀ ⦃i j : ι⦄ (h : i ≤ j) (a : A j), ‖φ h a‖ ≤ ‖a‖)

variable (φ) in
/-- The map of the closed unit balls modulo `ϖ` induced by a contractive transition map. -/
def unitClosedBallQuotientTransition {i j : ι} (h : i ≤ j) :
    Subring.unitClosedBall (A j) ⧸ Ideal.span
        {(PseudoUniformizer.ofAlgebraMap (A := A j) hϖ hϖ1).toUnitClosedBall} →+*
      Subring.unitClosedBall (A i) ⧸ Ideal.span
        {(PseudoUniformizer.ofAlgebraMap (A := A i) hϖ hϖ1).toUnitClosedBall} :=
  PseudoUniformizer.unitClosedBallQuotientMap hϖ hϖ1 (φ h : A j →ₐ[𝕜] A i) (hφ h)

@[simp]
theorem unitClosedBallQuotientTransition_mk {i j : ι} (h : i ≤ j)
    (a : Subring.unitClosedBall (A j)) :
    unitClosedBallQuotientTransition φ hϖ hϖ1 hφ h (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (unitClosedBallTransition φ hφ h a) := by
  rw [unitClosedBallQuotientTransition, PseudoUniformizer.unitClosedBallQuotientMap_mk]
  exact congrArg _ (Subtype.ext
    ((RingHom.coe_unitClosedBallMap _ _ _).trans (coe_unitClosedBallTransition hφ h a).symm))

variable (φ) in
/-- The limit of the closed unit balls of the `A i` modulo `ϖ` along contractive transition maps:
the subring of the compatible families in the product. -/
def unitClosedBallQuotientLimit :
    Subring (∀ i, Subring.unitClosedBall (A i) ⧸ Ideal.span
      {(PseudoUniformizer.ofAlgebraMap (A := A i) hϖ hϖ1).toUnitClosedBall}) :=
  ⨅ (i) (j) (h : i ≤ j), RingHom.eqLocus
    ((unitClosedBallQuotientTransition φ hϖ hϖ1 hφ h).comp (Pi.evalRingHom _ j))
    (Pi.evalRingHom _ i)

/-- A family of classes modulo `ϖ` lies in the limit exactly when it is compatible. -/
@[simp]
theorem mem_unitClosedBallQuotientLimit {x : ∀ i, Subring.unitClosedBall (A i) ⧸ Ideal.span
      {(PseudoUniformizer.ofAlgebraMap (A := A i) hϖ hϖ1).toUnitClosedBall}} :
    x ∈ unitClosedBallQuotientLimit φ hϖ hϖ1 hφ ↔
      ∀ ⦃i j : ι⦄ (h : i ≤ j), unitClosedBallQuotientTransition φ hϖ hϖ1 hφ h (x j) = x i := by
  simp only [unitClosedBallQuotientLimit, Subring.mem_iInf, RingHom.mem_eqLocus,
    RingHom.comp_apply, Pi.evalRingHom_apply]

end Limit

variable {A : ι → Type*} [∀ i, NormedCommRing (A i)] [∀ i, NormOneClass (A i)]
  [∀ i, NormedAlgebra 𝕜 (A i)] [∀ i, IsUltrametricDist (A i)]
  {φ : ∀ ⦃i j : ι⦄, i ≤ j → A j →A[𝕜] A i} {ϖ : 𝕜} (hϖ : ϖ ≠ 0) (hϖ1 : ‖ϖ‖ < 1) [Nonempty ι]

/-- An element of the closed unit ball of the uniform limit is divisible by `ϖ` there exactly when
each component is divisible by `ϖ` in the closed unit ball of `A i`. -/
theorem mem_span_toUnitClosedBall_iff {a : Subring.unitClosedBall (uniformLimit φ)} :
    a ∈ Ideal.span
        {(PseudoUniformizer.ofAlgebraMap (A := uniformLimit φ) hϖ hϖ1).toUnitClosedBall} ↔
      ∀ i, unitClosedBallProj φ i a ∈
        Ideal.span {(PseudoUniformizer.ofAlgebraMap (A := A i) hϖ hϖ1).toUnitClosedBall} := by
  simp only [PseudoUniformizer.mem_span_toUnitClosedBall_iff,
    PseudoUniformizer.coe_unit_ofAlgebraMap, norm_algebraMap', coe_unitClosedBallProj]
  exact norm_le_iff (norm_nonneg ϖ)

variable (φ) in
/-- The comparison of the closed unit ball of the uniform limit modulo `ϖ` with the closed unit
balls of the `A i` modulo `ϖ`. -/
def unitClosedBallQuotientMap :
    Subring.unitClosedBall (uniformLimit φ) ⧸ Ideal.span
        {(PseudoUniformizer.ofAlgebraMap (A := uniformLimit φ) hϖ hϖ1).toUnitClosedBall} →+*
      ∀ i, Subring.unitClosedBall (A i) ⧸ Ideal.span
        {(PseudoUniformizer.ofAlgebraMap (A := A i) hϖ hϖ1).toUnitClosedBall} :=
  RingHom.pi fun i ↦ PseudoUniformizer.unitClosedBallQuotientMap hϖ hϖ1
    (proj φ i : uniformLimit φ →ₐ[𝕜] A i) (norm_proj_le i)

@[simp]
theorem unitClosedBallQuotientMap_mk (a : Subring.unitClosedBall (uniformLimit φ)) (i : ι) :
    unitClosedBallQuotientMap φ hϖ hϖ1 (Ideal.Quotient.mk _ a) i =
      Ideal.Quotient.mk _ (unitClosedBallProj φ i a) := by
  rw [unitClosedBallQuotientMap, RingHom.pi_apply,
    PseudoUniformizer.unitClosedBallQuotientMap_mk]
  exact congrArg _ (Subtype.ext
    ((RingHom.coe_unitClosedBallMap _ _ _).trans (coe_unitClosedBallProj i a).symm))

variable (φ) in
/-- The closed unit ball of the uniform limit modulo `ϖ` embeds into the product of the closed
unit balls of the `A i` modulo `ϖ`. -/
theorem unitClosedBallQuotientMap_injective :
    Function.Injective (unitClosedBallQuotientMap φ hϖ hϖ1) := by
  refine (injective_iff_map_eq_zero (unitClosedBallQuotientMap φ hϖ hϖ1)).mpr fun x hx ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_toUnitClosedBall_iff]
  intro i
  simpa [Ideal.Quotient.eq_zero_iff_mem] using congrFun hx i

variable (hφ : ∀ ⦃i j : ι⦄ (h : i ≤ j) (a : A j), ‖φ h a‖ ≤ ‖a‖)

/-- The components of the comparison map are compatible with the transition maps modulo `ϖ`. -/
@[simp]
theorem unitClosedBallQuotientTransition_unitClosedBallQuotientMap {i j : ι} (h : i ≤ j)
    (x : Subring.unitClosedBall (uniformLimit φ) ⧸ Ideal.span
      {(PseudoUniformizer.ofAlgebraMap (A := uniformLimit φ) hϖ hϖ1).toUnitClosedBall}) :
    unitClosedBallQuotientTransition φ hϖ hϖ1 hφ h (unitClosedBallQuotientMap φ hϖ hϖ1 x j) =
      unitClosedBallQuotientMap φ hϖ hϖ1 x i := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp

variable (φ) in
/-- The comparison of the closed unit ball of the uniform limit modulo `ϖ` with the limit of the
closed unit balls of the `A i` modulo `ϖ`, for contractive transition maps. -/
def unitClosedBallQuotientToLimit :
    Subring.unitClosedBall (uniformLimit φ) ⧸ Ideal.span
        {(PseudoUniformizer.ofAlgebraMap (A := uniformLimit φ) hϖ hϖ1).toUnitClosedBall} →+*
      unitClosedBallQuotientLimit φ hϖ hϖ1 hφ :=
  (unitClosedBallQuotientMap φ hϖ hϖ1).codRestrict _ fun x ↦
    (mem_unitClosedBallQuotientLimit hϖ hϖ1 hφ).mpr fun _ _ h ↦
      unitClosedBallQuotientTransition_unitClosedBallQuotientMap hϖ hϖ1 hφ h x

@[simp]
theorem coe_unitClosedBallQuotientToLimit
    (x : Subring.unitClosedBall (uniformLimit φ) ⧸ Ideal.span
      {(PseudoUniformizer.ofAlgebraMap (A := uniformLimit φ) hϖ hϖ1).toUnitClosedBall}) :
    (unitClosedBallQuotientToLimit φ hϖ hϖ1 hφ x : ∀ i, Subring.unitClosedBall (A i) ⧸ Ideal.span
      {(PseudoUniformizer.ofAlgebraMap (A := A i) hϖ hϖ1).toUnitClosedBall}) =
      unitClosedBallQuotientMap φ hϖ hϖ1 x := (rfl)

variable (φ) in
/-- For contractive transition maps, the closed unit ball of the uniform limit modulo `ϖ` embeds
into the limit of the closed unit balls of the `A i` modulo `ϖ`. The transition maps are contractive
when the norms are power-multiplicative and `𝕜` is nontrivially normed, by
`ContinuousAlgHom.norm_apply_le_of_isPowMul`. -/
theorem unitClosedBallQuotientToLimit_injective :
    Function.Injective (unitClosedBallQuotientToLimit φ hϖ hϖ1 hφ) := by
  unfold unitClosedBallQuotientToLimit
  exact RingHom.injective_codRestrict.mpr (unitClosedBallQuotientMap_injective φ hϖ hϖ1)

end UnitClosedBall

end uniformLimit

end TauCeti
