/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.Algebra.Algebra.Subalgebra.Units
public import TauCeti.Algebra.Group.Units.Conjugation
import TauCeti.Algebra.Algebra.Bilinear
import TauCeti.Algebra.Algebra.Subalgebra.Normalizer
import TauCeti.LinearAlgebra.Determinant.Quotient

/-!
# The Weyl discriminant of a torus in the units of an algebra

Let `A` be an algebra over a commutative ring `K` and `E` a subalgebra, and let `T` be the group of
the units of `A` that lie in `E` together with their inverse. For `t ∈ T` the conjugation
`Ad(t)⁻¹ a = t⁻¹ a t` preserves `E`, so it acts on `A ⧸ E`. The **Weyl discriminant** of `t` is

`D(t) = det (1 - Ad(t)⁻¹ | A ⧸ E)`.

For `A` the matrix algebra and `E` the diagonal matrices this is `∏_{i ≠ j} (1 - tᵢ / tⱼ)`. In
general, if `E` is the Lie algebra of a maximal torus `T` of the group `Aˣ`, it is the Jacobian in
the Weyl integration formula for `Aˣ`. Replacing `Ad(t)⁻¹` by `Ad(t)` multiplies it by
`± det (Ad(t) | A ⧸ E)`, which is a sign if `E` is commutative and `Aˣ` is reductive.

Let `K` be a field and `A ⧸ E` finite-dimensional. If `E` is commutative and `D(t) ≠ 0`, then `E` is
the centralizer of `t`, and `A` is the direct sum of `E` and the image of `a ↦ t a - a t`, as a
bimodule over `E`. The elements of `Aˣ` that conjugate `t` to an element of `T` are those that
normalize `T`.

## Main definitions

* `Subalgebra.weylDiscriminant`: the Weyl discriminant.
* `Subalgebra.regularConjugates`: the conjugates of the `t ∈ T` with `D(t) ≠ 0`.

## Main results

* `Subalgebra.weylDiscriminant_ne_zero_iff`: over a field, if `A ⧸ E` is finite-dimensional, then
  `D(t) ≠ 0` exactly when `t a - a t ∈ E` implies `a ∈ E`.
* `Subalgebra.weylDiscriminant_conj`: over a field, if `E` is commutative, then conjugate elements
  of `T` have the same discriminant.

If `E` is commutative and `A ⧸ E` finite-dimensional over a field:

* `Subalgebra.exists_bimodule_projection`: if `D(t) ≠ 0` for some `t`, there is a projection of `A`
  onto `E` that is linear over `E` on both sides.
* `Subalgebra.det_add_mulLeft_sub_mulRight_mul_algebraNorm`: for a projection `P` onto `E`, the
  determinant of `a ↦ P a + (t a - a t)` is `D(t) N_A(t) / N_E(t)`, if `A` is finite-dimensional.
* `Subalgebra.mem_normalizer_units_of_weylDiscriminant_ne_zero`: if `D(t) ≠ 0`, the elements that
  conjugate `t` into `T` normalize `T`.

## References

* R. E. Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie algebras*, §7,
  for the formula on the Lie algebra.
-/

public section

namespace Subalgebra

variable {K A : Type*} [Ring A]

section Discriminant

variable [CommRing K] [Algebra K A] (E : Subalgebra K A) (t : E.toSubmonoid.units)

/-- For `t ∈ E` with inverse in `E`, the map `1 - Ad(t)⁻¹` preserves `E`. -/
theorem le_comap_id_sub_mulLeftRight :
    E.toSubmodule ≤ E.toSubmodule.comap
      (LinearMap.id - LinearMap.mulLeftRight K ((t : Aˣ)⁻¹.val, (t : Aˣ).val)) := fun a ha ↦ by
  rw [mem_toSubmodule] at ha
  rw [Submodule.mem_comap, mem_toSubmodule, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.mulLeftRight_apply]
  exact E.sub_mem ha (E.mul_mem (E.mul_mem (E.inv_val_mem_of_mem_units t.property) ha)
    (E.val_mem_of_mem_units t.property))

/-- The **Weyl discriminant** `det (1 - Ad(t)⁻¹ | A ⧸ E)` of a unit `t` of `A` that lies in the
subalgebra `E` together with its inverse. It is `1` if `A ⧸ E` has no finite basis, by
`Subalgebra.weylDiscriminant_def` and `LinearMap.det_eq_one_of_not_module_finite`. -/
noncomputable def weylDiscriminant : K :=
  LinearMap.det (E.toSubmodule.mapQ E.toSubmodule _ (E.le_comap_id_sub_mulLeftRight t))

theorem weylDiscriminant_def :
    E.weylDiscriminant t =
      LinearMap.det (E.toSubmodule.mapQ E.toSubmodule _ (E.le_comap_id_sub_mulLeftRight t)) :=
  (rfl)

/-- For `E = A` the Weyl discriminant is `1`. -/
@[simp]
theorem weylDiscriminant_top (t : (⊤ : Subalgebra K A).toSubmonoid.units) :
    (⊤ : Subalgebra K A).weylDiscriminant t = 1 := by
  have : Subsingleton (A ⧸ (⊤ : Subalgebra K A).toSubmodule) :=
    Submodule.Quotient.subsingleton_iff.2 Algebra.top_toSubmodule
  rw [weylDiscriminant_def]
  exact LinearMap.det_eq_one_of_subsingleton _

end Discriminant

section Regular

variable [Field K] [Algebra K A] (E : Subalgebra K A) (t : E.toSubmonoid.units)

/-- The Weyl discriminant of `t` is not zero exactly when `E` contains every `a` whose commutator
with `t` lies in `E`. -/
theorem weylDiscriminant_ne_zero_iff [FiniteDimensional K (A ⧸ E.toSubmodule)] :
    E.weylDiscriminant t ≠ 0 ↔ ∀ a : A, (t : Aˣ).val * a - a * (t : Aˣ).val ∈ E → a ∈ E := by
  rw [weylDiscriminant_def, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det,
    LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  have key (a : A) : a - (t : Aˣ)⁻¹.val * a * (t : Aˣ).val ∈ E ↔
      (t : Aˣ).val * a - a * (t : Aˣ).val ∈ E := by
    have h : (t : Aˣ).val * a - a * (t : Aˣ).val =
        (t : Aˣ).val * (a - (t : Aˣ)⁻¹.val * a * (t : Aˣ).val) := by
      simp [mul_sub, mul_assoc]
    rw [h]
    refine ⟨fun ha ↦ E.mul_mem (E.val_mem_of_mem_units t.property) ha, fun ha ↦ ?_⟩
    simpa using E.mul_mem (E.inv_val_mem_of_mem_units t.property) ha
  refine ⟨fun H a ha ↦ ?_, fun H a ha ↦ ?_⟩
  · refine (Submodule.Quotient.mk_eq_zero _).1 (H (Submodule.Quotient.mk a) ?_)
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.mulLeftRight_apply, mem_toSubmodule]
    exact (key a).2 ha
  · induction a using Submodule.Quotient.induction_on with | _ a
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at ha
    exact (Submodule.Quotient.mk_eq_zero _).2 (H a ((key a).1 (by simpa using ha)))

/-- If the Weyl discriminant of `t` is not zero, every element that commutes with `t` lies in
`E`. -/
theorem mem_of_commute_of_weylDiscriminant_ne_zero [FiniteDimensional K (A ⧸ E.toSubmodule)] {t}
    (ht : E.weylDiscriminant t ≠ 0) {a : A} (ha : Commute (t : Aˣ).val a) : a ∈ E :=
  (E.weylDiscriminant_ne_zero_iff t).1 ht a (by rw [ha.eq, sub_self]; exact E.zero_mem)

end Regular

section Projection

variable [Field K] [Algebra K A] (E : Subalgebra K A)

/-- If `E` is commutative and some element of `T` has nonzero discriminant, then there is a
projection of `A` onto `E` that is linear over `E` on both sides. -/
theorem exists_bimodule_projection [FiniteDimensional K (A ⧸ E.toSubmodule)] [IsMulCommutative E]
    {t : E.toSubmonoid.units} (ht : E.weylDiscriminant t ≠ 0) :
    ∃ P : A →ₗ[K] E, (∀ e : E, P e = e) ∧ (∀ (e : E) (a : A), P (e * a) = e * P a) ∧
      ∀ (a : A) (e : E), P (a * e) = P a * e := by
  let δ : A →ₗ[K] A := LinearMap.mulLeft K (t : Aˣ).val - LinearMap.mulRight K (t : Aˣ).val
  have hδ (a : A) : δ a = (t : Aˣ).val * a - a * (t : Aˣ).val := rfl
  have hcomm (e : E) : (t : Aˣ).val * e = e * (t : Aˣ).val :=
    setLike_mul_comm (s := E) (E.val_mem_of_mem_units t.property) e.property
  have hδE {a : A} (ha : a ∈ E) : δ a = 0 := by rw [hδ, hcomm ⟨a, ha⟩, sub_self]
  have hreg (a : A) (h : δ a ∈ E) : a ∈ E := (E.weylDiscriminant_ne_zero_iff t).1 ht a (hδ a ▸ h)
  have hdisj : Disjoint E.toSubmodule (LinearMap.range δ) := by
    rw [Submodule.disjoint_def]
    rintro _ h ⟨a, rfl⟩
    exact hδE (hreg a (E.mem_toSubmodule.1 h))
  -- The map that `δ` induces on `A ⧸ E` is injective, hence surjective.
  have hle : E.toSubmodule ≤ E.toSubmodule.comap δ := fun _ ha ↦
    Submodule.mem_comap.2 (hδE ha ▸ E.toSubmodule.zero_mem)
  have hinj : LinearMap.ker (E.toSubmodule.mapQ E.toSubmodule δ hle) = ⊥ := by
    rw [Submodule.ker_mapQ, ← LinearMap.le_ker_iff_map, Submodule.ker_mkQ]
    exact fun a ha ↦ E.mem_toSubmodule.2 (hreg a (E.mem_toSubmodule.1 (Submodule.mem_comap.1 ha)))
  have h : IsCompl E.toSubmodule (LinearMap.range δ) := by
    refine ⟨hdisj, codisjoint_iff.2 ((Submodule.map_mkQ_eq_top _ _).1 ?_)⟩
    rw [← Submodule.range_mapQ _ _ δ hle, ← LinearMap.ker_eq_bot_iff_range_eq_top, hinj]
  -- `E` and `E.toSubmodule` are the same module by definition, so this is a map to `E`.
  let P : A →ₗ[K] E := E.toSubmodule.projectionOnto _ h
  have hP (e : E) (a : A) : P (e + δ a) = e := by
    rw [map_add, Submodule.projectionOnto_apply_left h e,
      Submodule.projectionOnto_apply_of_mem_right h (LinearMap.mem_range_self δ a), add_zero]
  have hdec (a : A) : ∃ (e : E) (b : A), a = e + δ b := by
    obtain ⟨e, _, he, ⟨b, rfl⟩, hab⟩ := Submodule.codisjoint_iff_exists_add_eq.1 h.codisjoint a
    exact ⟨⟨e, he⟩, b, hab.symm⟩
  refine ⟨P, fun e ↦ by simpa using hP e 0, fun e a ↦ ?_, fun a e ↦ ?_⟩ <;>
    obtain ⟨e', b, rfl⟩ := hdec a
  · have : (e : A) * (e' + δ b) = (e * e' : E) + δ (e * b) := by
      simp only [hδ, mul_add, mul_sub, ← mul_assoc, hcomm, MulMemClass.coe_mul]
    rw [this, hP, hP]
  · have : (e' + δ b) * (e : A) = (e' * e : E) + δ (b * e) := by
      simp only [hδ, add_mul, sub_mul, mul_assoc, hcomm, MulMemClass.coe_mul]
    rw [this, hP, hP]

/-- For a projection `P` of `A` onto the commutative subalgebra `E` and `t ∈ T`, the determinant of
`a ↦ P a + (t a - a t)` is `D(t) N_A(t) / N_E(t)`. -/
theorem det_add_mulLeft_sub_mulRight_mul_algebraNorm [FiniteDimensional K A] [IsMulCommutative E]
    {P : A →ₗ[K] E} (hP : ∀ e : E, P e = e) (t : E.toSubmonoid.units) :
    LinearMap.det (E.val.toLinearMap ∘ₗ P +
        (LinearMap.mulLeft K (t : Aˣ).val - LinearMap.mulRight K (t : Aˣ).val)) *
        Algebra.norm K (E.unitsHom t) =
      E.weylDiscriminant t * Algebra.norm K (t : Aˣ).val := by
  have ht : (t : Aˣ).val ∈ E := E.val_mem_of_mem_units t.property
  have hle : E.toSubmodule ≤ E.toSubmodule.comap
      (LinearMap.mulLeft K (t : Aˣ).val - LinearMap.mulRight K (t : Aˣ).val) :=
    fun a ha ↦ by
      rw [mem_toSubmodule] at ha
      rw [Submodule.mem_comap, mem_toSubmodule, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply]
      exact E.sub_mem (E.mul_mem ht ha) (E.mul_mem ha ht)
  have hmul : E.toSubmodule ≤ E.toSubmodule.comap (LinearMap.mulLeft K (t : Aˣ).val) :=
    fun a ha ↦ by
      rw [Submodule.mem_comap, mem_toSubmodule, LinearMap.mulLeft_apply]
      exact E.mul_mem ht (E.mem_toSubmodule.1 ha)
  have hmapQ : E.toSubmodule.mapQ E.toSubmodule _ hle =
      E.toSubmodule.mapQ E.toSubmodule _ hmul ∘ₗ
        E.toSubmodule.mapQ E.toSubmodule _ (E.le_comap_id_sub_mulLeftRight t) := by
    rw [← Submodule.mapQ_comp]
    congr 1
    ext a
    simp [mul_sub, mul_assoc]
  -- The norm from `A` is the norm from `E` times the determinant on `A ⧸ E`. The restriction to
  -- `E.toSubmodule` is an endomorphism of `E`, which is the same module by definition.
  have hnorm : Algebra.norm K (t : Aˣ).val = Algebra.norm K (E.unitsHom t) *
      LinearMap.det (E.toSubmodule.mapQ E.toSubmodule _ hmul) := by
    have hres : (LinearMap.mulLeft K (t : Aˣ).val).restrict hmul =
        LinearMap.mulLeft K (E.unitsHom t) := LinearMap.ext fun _ ↦ Subtype.ext (by simp)
    rw [Algebra.norm_apply, Algebra.norm_apply, TauCeti.Algebra.lmul_eq_mulLeft,
      TauCeti.Algebra.lmul_eq_mulLeft, LinearMap.det_eq_det_mul_det E.toSubmodule _ hmul, hres]
  rw [add_comm, LinearMap.det_add_eq_det_mapQ (p := E.toSubmodule)
      (fun a ha ↦ by simpa [sub_eq_zero] using setLike_mul_comm (s := E) ht ha)
      (fun a ↦ (P a).property) (fun a ha ↦ congrArg Subtype.val (hP ⟨a, ha⟩)) hle, hmapQ,
    LinearMap.det_comp, ← weylDiscriminant_def, hnorm]
  ring

end Projection

section Conjugation

variable [CommRing K] [Algebra K A] {E : Subalgebra K A} {t t' : E.toSubmonoid.units} {n : Aˣ}

open scoped Pointwise in
/-- The Weyl discriminant is invariant under conjugation by the units that stabilize `E`. -/
theorem weylDiscriminant_conj_of_mem_conjStabilizer (hn : n ∈ E.toSubmodule.conjStabilizer)
    (h : n * t * n⁻¹ = (t' : Aˣ)) : E.weylDiscriminant t' = E.weylDiscriminant t := by
  let e : A ≃ₗ[K] A := DistribMulAction.toLinearEquiv K A (ConjAct.toConjAct n)
  have he (a : A) : e a = n * a * (n⁻¹ : Aˣ) := by simp [e, ConjAct.units_smul_def]
  have he' (a : A) : e.symm a = (n⁻¹ : Aˣ) * a * n := by
    rw [LinearEquiv.symm_apply_eq, he]
    simp [mul_assoc]
  have hcoe : (e : A →ₗ[K] A) = DistribSMul.toLinearMap K A (ConjAct.toConjAct n) :=
    LinearMap.ext fun a ↦ by
      rw [LinearEquiv.coe_toLinearMap, DistribMulAction.toLinearEquiv_apply,
        DistribSMul.toLinearMap_apply]
  have hmap : E.toSubmodule.map (e : A →ₗ[K] A) = E.toSubmodule := by
    rw [hcoe]
    exact Submodule.mem_stabilizer_submodule_iff_map_eq.1
      (Submodule.mem_conjStabilizer_iff_toConjAct.1 hn)
  rw [weylDiscriminant_def, weylDiscriminant_def]
  refine Eq.trans (congrArg _ (Submodule.linearMap_qext _ (LinearMap.ext fun a ↦ ?_)))
    (LinearMap.det_conj _ (Submodule.Quotient.equiv E.toSubmodule E.toSubmodule e hmap))
  simp [he, he', ← h, mul_assoc]

end Conjugation

section Commutative

variable [Field K] [Algebra K A] {E : Subalgebra K A} [FiniteDimensional K (A ⧸ E.toSubmodule)]
  [IsMulCommutative E] {t t' : E.toSubmonoid.units} {n : Aˣ}

/-- If `E` is commutative and `n` conjugates an element of `T` with nonzero discriminant to an
element of `T`, then conjugation by `n` stabilizes `E`. -/
theorem mem_conjStabilizer_of_weylDiscriminant_ne_zero (ht : E.weylDiscriminant t ≠ 0)
    (hn : n * t * n⁻¹ = (t' : Aˣ)) : n ∈ E.toSubmodule.conjStabilizer := by
  have hle : E.toSubmodule ≤ E.toSubmodule.comap (Units.conjLinear K n⁻¹) := fun a ha ↦ by
    rw [mem_toSubmodule] at ha
    rw [Submodule.mem_comap, mem_toSubmodule]
    refine E.mem_of_commute_of_weylDiscriminant_ne_zero ht ?_
    have h : (n * t * n⁻¹ : Aˣ).val * a = a * (n * t * n⁻¹ : Aˣ).val :=
      hn ▸ setLike_mul_comm (s := E) (E.val_mem_of_mem_units t'.property) ha
    rw [commute_iff_eq, Units.conjLinear_apply]
    simpa [mul_assoc] using congrArg (fun b ↦ (n⁻¹ : Aˣ).val * b * n) h
  have hinv (a : A) : Units.conjLinear K n⁻¹ (Units.conjLinear K n a) = a := by
    simp [Units.conjLinear_apply, mul_assoc]
  -- The surjective map that conjugation by `n⁻¹` induces on `A ⧸ E` is injective.
  have hker : LinearMap.ker (E.toSubmodule.mapQ E.toSubmodule _ hle) = ⊥ := by
    rw [LinearMap.ker_eq_bot_iff_range_eq_top, Submodule.range_mapQ,
      LinearMap.range_eq_top.2 fun a ↦ ⟨_, hinv a⟩, Submodule.map_top, Submodule.range_mkQ]
  rw [Submodule.ker_mapQ, ← LinearMap.le_ker_iff_map, Submodule.ker_mkQ] at hker
  exact Submodule.mem_conjStabilizer_iff.2
    ⟨fun a ha ↦ hker (Submodule.mem_comap.2 ((hinv a).symm ▸ ha)), fun _ ha ↦ hle ha⟩

/-- If `E` is commutative and `n` conjugates an element of `T` with nonzero discriminant to an
element of `T`, then `n` normalizes `T`. -/
theorem mem_normalizer_units_of_weylDiscriminant_ne_zero (ht : E.weylDiscriminant t ≠ 0)
    (hn : n * t * n⁻¹ = (t' : Aˣ)) : n ∈ Subgroup.normalizer (E.toSubmonoid.units : Set Aˣ) :=
  E.conjStabilizer_le_normalizer_units (mem_conjStabilizer_of_weylDiscriminant_ne_zero ht hn)

omit [FiniteDimensional K (A ⧸ E.toSubmodule)] in
/-- If `E` is commutative, elements of `T` that are conjugate in `Aˣ` have the same Weyl
discriminant. -/
theorem weylDiscriminant_conj (hn : n * t * n⁻¹ = (t' : Aˣ)) :
    E.weylDiscriminant t' = E.weylDiscriminant t := by
  by_cases hfin : FiniteDimensional K (A ⧸ E.toSubmodule)
  swap
  · rw [weylDiscriminant_def, weylDiscriminant_def, LinearMap.det_eq_one_of_not_module_finite hfin,
      LinearMap.det_eq_one_of_not_module_finite hfin]
  by_cases ht : E.weylDiscriminant t = 0
  · by_contra h
    have ht' : E.weylDiscriminant t' ≠ 0 := ht ▸ h
    have hn' : n⁻¹ * t' * n⁻¹⁻¹ = (t : Aˣ) := by rw [← hn]; group
    exact h (weylDiscriminant_conj_of_mem_conjStabilizer
      (mem_conjStabilizer_of_weylDiscriminant_ne_zero ht' hn') hn').symm
  · exact weylDiscriminant_conj_of_mem_conjStabilizer
      (mem_conjStabilizer_of_weylDiscriminant_ne_zero ht hn) hn

end Commutative

section RegularConjugates

variable [CommRing K] [Algebra K A] {E : Subalgebra K A}

/-- The **regular set** of the torus `T` of the units of `E`: the elements of `Aˣ` that are
conjugate to an element of `T` with nonzero Weyl discriminant. -/
def regularConjugates (E : Subalgebra K A) : Set Aˣ :=
  Group.conjugatesOfSet ((↑) '' {t : E.toSubmonoid.units | E.weylDiscriminant t ≠ 0})

theorem regularConjugates_def (E : Subalgebra K A) :
    E.regularConjugates =
      Group.conjugatesOfSet ((↑) '' {t : E.toSubmonoid.units | E.weylDiscriminant t ≠ 0}) :=
  (rfl)

/-- An element is regular for `T` if it is `x⁻¹ t x` for some `x` and some `t ∈ T` with nonzero
discriminant. -/
theorem mem_regularConjugates {y : Aˣ} :
    y ∈ E.regularConjugates ↔
      ∃ t : E.toSubmonoid.units, E.weylDiscriminant t ≠ 0 ∧ ∃ x : Aˣ, x⁻¹ * t * x = y := by
  rw [regularConjugates_def, Group.mem_conjugatesOfSet_iff, Set.exists_mem_image]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ isConj_iff.trans ?_
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x⁻¹, by rw [inv_inv, hx]⟩, fun ⟨x, hx⟩ ↦ ⟨x⁻¹, by rw [inv_inv, hx]⟩⟩

/-- The regular set is invariant under conjugation. -/
theorem mem_regularConjugates_iff_of_isConj {y y' : Aˣ} (h : IsConj y y') :
    y ∈ E.regularConjugates ↔ y' ∈ E.regularConjugates := by
  simp only [regularConjugates_def, Group.mem_conjugatesOfSet_iff]
  exact exists_congr fun a ↦ and_congr_right fun _ ↦ ⟨fun ha ↦ ha.trans h, fun ha ↦ ha.trans h.symm⟩

end RegularConjugates

/-- If `E` is commutative, an element of `T` is regular exactly when its Weyl discriminant is not
zero. -/
@[simp]
theorem coe_mem_regularConjugates [Field K] [Algebra K A] {E : Subalgebra K A}
    [IsMulCommutative E] {t : E.toSubmonoid.units} :
    (t : Aˣ) ∈ E.regularConjugates ↔ E.weylDiscriminant t ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_regularConjugates.2 ⟨t, h, 1, by simp⟩⟩
  obtain ⟨s, hs, x, hx⟩ := mem_regularConjugates.1 h
  exact (weylDiscriminant_conj (n := x⁻¹) (by rwa [inv_inv])).trans_ne hs

end Subalgebra
