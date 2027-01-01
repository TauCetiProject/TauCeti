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
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import TauCeti.RingTheory.Adjoin.Unit

/-!
# The Weyl discriminant of a torus in the units of an algebra

Let `A` be a finite-dimensional algebra over a field `K` and `E` a subalgebra, and let `T` be the
group of the units of `A` that lie in `E` together with their inverse. For `t ∈ T` the conjugation
`Ad(t)⁻¹ a = t⁻¹ a t` preserves `E`, so it acts on `A ⧸ E`. The **Weyl discriminant** of `t` is

`D(t) = det (1 - Ad(t)⁻¹ | A ⧸ E)`.

For `A` the matrix algebra and `E` the diagonal matrices this is `∏_{i ≠ j} (1 - tᵢ / tⱼ)`. In
general, if `E` is the Lie algebra of a maximal torus `T` of the group `Aˣ`, it is the Jacobian in
the Weyl integration formula for `Aˣ`. Replacing `Ad(t)⁻¹` by `Ad(t)` multiplies it by
`± det (Ad(t) | A ⧸ E)`, which is a sign if `Aˣ` is reductive.

If `E` is commutative and `D(t) ≠ 0`, then `E` is the centralizer of `t`, and `A` is the direct sum
of `E` and the image of `a ↦ t a - a t`, as a bimodule over `E`. The elements of `Aˣ` that conjugate
`t` to an element of `T` are those that normalize `T`.

## Main definitions

* `Subalgebra.WeylGroup`: the quotient `N(T) ⧸ T`.
* `Subalgebra.weylDiscriminant`: the Weyl discriminant.

## Main results

* `Subalgebra.weylDiscriminant_ne_zero_iff`: `D(t) ≠ 0` exactly when `t a - a t ∈ E` implies
  `a ∈ E`.
* `Subalgebra.exists_bimodule_projection`: if `D(t) ≠ 0` for some `t`, there is a projection of `A`
  onto `E` that is linear over `E` on both sides.
* `Subalgebra.det_add_mulLeft_sub_mulRight_mul_norm`: for a projection `P` onto `E`, the determinant
  of `a ↦ P a + (t a - a t)` is `D(t) N_A(t) / N_E(t)`.
* `Subalgebra.mem_normalizer_units_of_weylDiscriminant_ne_zero` and
  `Subalgebra.weylDiscriminant_conj_ne_zero`: if `D(t) ≠ 0`, the elements that conjugate `t` into
  `T` normalize `T`, and the conjugates have nonzero discriminant.

## References

* R. E. Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie algebras*, §7,
  for the formula on the Lie algebra.
-/

public section

namespace Subalgebra

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- An element of a subalgebra `E` of a finite-dimensional algebra has its inverse in `E`. -/
theorem mem_units_iff_val_mem [FiniteDimensional K A] (E : Subalgebra K A) {x : Aˣ} :
    x ∈ E.toSubmonoid.units ↔ (x : A) ∈ E := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  have hle : Algebra.adjoin K {(x : A)} ≤ E := Algebra.adjoin_le (by simpa using h)
  exact hle (Units.inv_mem_adjoin x (IsIntegral.of_finite K _))

/-- The **Weyl group** `N(T) ⧸ T` of the group `T` of the units of `E`. -/
abbrev WeylGroup (E : Subalgebra K A) : Type _ :=
  Subgroup.normalizer (E.toSubmonoid.units : Set Aˣ) ⧸
    E.toSubmonoid.units.subgroupOf (Subgroup.normalizer (E.toSubmonoid.units : Set Aˣ))

section Discriminant

variable (E : Subalgebra K A) (t : E.toSubmonoid.units)

/-- The elements of `T` lie in `E`. -/
theorem val_mem_of_units : (t : Aˣ).val ∈ E :=
  t.property.1

/-- The elements of `T` are units of `E`. -/
theorem isUnit_mk_of_units : IsUnit (⟨(t : Aˣ), E.val_mem_of_units t⟩ : E) :=
  ⟨⟨_, ⟨(t : Aˣ)⁻¹.val, t.property.2⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩, rfl⟩

omit t in
/-- Every unit of `E` is an element of `T`. -/
theorem exists_units_val_eq_of_isUnit {e : E} (he : IsUnit e) :
    ∃ t : E.toSubmonoid.units, (t : Aˣ).val = e := by
  obtain ⟨v, rfl⟩ := he
  exact ⟨⟨Units.map (E.val : E →* A) v, v.val.property, v⁻¹.val.property⟩, rfl⟩

/-- Left multiplication by an element of `E` preserves `E`. -/
theorem le_comap_mulLeft {x : A} (hx : x ∈ E) :
    E.toSubmodule ≤ E.toSubmodule.comap (LinearMap.mulLeft K x) :=
  fun _ ha ↦ E.mul_mem hx ha

/-- For `t ∈ E` with inverse in `E`, the map `1 - Ad(t)⁻¹` preserves `E`. -/
theorem le_comap_id_sub_mulLeftRight :
    E.toSubmodule ≤ E.toSubmodule.comap
      (LinearMap.id - LinearMap.mulLeftRight K ((t : Aˣ)⁻¹.val, (t : Aˣ).val)) :=
  fun _ ha ↦ E.sub_mem ha (E.mul_mem (E.mul_mem t.property.2 ha) t.property.1)

/-- The **Weyl discriminant** `det (1 - Ad(t)⁻¹ | A ⧸ E)` of a unit `t` of `A` that lies in the
subalgebra `E` together with its inverse. -/
noncomputable def weylDiscriminant : K :=
  LinearMap.det (E.toSubmodule.mapQ E.toSubmodule _ (E.le_comap_id_sub_mulLeftRight t))

theorem weylDiscriminant_def :
    E.weylDiscriminant t =
      LinearMap.det (E.toSubmodule.mapQ E.toSubmodule _ (E.le_comap_id_sub_mulLeftRight t)) :=
  (rfl)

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
    refine ⟨fun ha ↦ E.mul_mem t.property.1 ha, fun ha ↦ ?_⟩
    simpa using E.mul_mem t.property.2 ha
  refine ⟨fun H a ha ↦ ?_, fun H a ha ↦ ?_⟩
  · refine (Submodule.Quotient.mk_eq_zero _).1 (H (Submodule.Quotient.mk a) ?_)
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (key a).2 ha
  · induction a using Submodule.Quotient.induction_on with | _ a
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at ha
    exact (Submodule.Quotient.mk_eq_zero _).2 (H a ((key a).1 (by simpa using ha)))

/-- For `E = A` the Weyl discriminant is `1`. -/
@[simp]
theorem weylDiscriminant_top (t : (⊤ : Subalgebra K A).toSubmonoid.units) :
    (⊤ : Subalgebra K A).weylDiscriminant t = 1 := by
  have : Subsingleton (A ⧸ (⊤ : Subalgebra K A).toSubmodule) :=
    Submodule.Quotient.subsingleton_iff.2 Algebra.top_toSubmodule
  rw [weylDiscriminant_def]
  exact LinearMap.det_eq_one_of_subsingleton _

/-- If the Weyl discriminant of `t` is not zero, every element that commutes with `t` lies in
`E`. -/
theorem mem_of_commute_of_weylDiscriminant_ne_zero [FiniteDimensional K (A ⧸ E.toSubmodule)] {t}
    (ht : E.weylDiscriminant t ≠ 0) {a : A} (ha : Commute (t : Aˣ).val a) : a ∈ E :=
  (E.weylDiscriminant_ne_zero_iff t).1 ht a (by rw [ha.eq, sub_self]; exact E.zero_mem)

end Discriminant

section Projection

variable [FiniteDimensional K A] (E : Subalgebra K A)

/-- If `E` is commutative and some element of `T` has nonzero discriminant, then there is a
projection of `A` onto `E` that is linear over `E` on both sides. -/
theorem exists_bimodule_projection [IsMulCommutative E] {t : E.toSubmonoid.units}
    (ht : E.weylDiscriminant t ≠ 0) :
    ∃ P : A →ₗ[K] E, (∀ e : E, P e = e) ∧ (∀ (e : E) (a : A), P (e * a) = e * P a) ∧
      ∀ (a : A) (e : E), P (a * e) = P a * e := by
  let δ : A →ₗ[K] A := LinearMap.mulLeft K (t : Aˣ).val - LinearMap.mulRight K (t : Aˣ).val
  have hδ (a : A) : δ a = (t : Aˣ).val * a - a * (t : Aˣ).val := rfl
  have hcomm (e : E) : (t : Aˣ).val * e = e * (t : Aˣ).val :=
    setLike_mul_comm (s := E) (E.val_mem_of_units t) e.property
  have hker : LinearMap.ker δ = E.toSubmodule := by
    ext a
    rw [LinearMap.mem_ker, hδ, sub_eq_zero]
    exact ⟨fun h ↦ E.mem_of_commute_of_weylDiscriminant_ne_zero ht h, fun h ↦ hcomm ⟨a, h⟩⟩
  have hdisj : Disjoint E.toSubmodule (LinearMap.range δ) := by
    rw [Submodule.disjoint_def]
    rintro _ h ⟨a, rfl⟩
    rw [← LinearMap.mem_ker, hker]
    exact (E.weylDiscriminant_ne_zero_iff t).1 ht a h
  have h : IsCompl E.toSubmodule (LinearMap.range δ) :=
    (Submodule.isCompl_iff_disjoint _ _ (by
      rw [← hker, add_comm, LinearMap.finrank_range_add_finrank_ker])).2 hdisj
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

/-- The norm from `A` of an element of `E` is its norm from `E` times the determinant of left
multiplication on `A ⧸ E`. -/
theorem norm_coe_eq_mul_det_mapQ_mulLeft (e : E) :
    Algebra.norm K (e : A) = Algebra.norm K e *
      LinearMap.det (E.toSubmodule.mapQ E.toSubmodule _ (E.le_comap_mulLeft e.property)) :=
  LinearMap.det_eq_det_mul_det E.toSubmodule (LinearMap.mulLeft K (e : A))
    (E.le_comap_mulLeft e.property)

/-- For a projection `P` of `A` onto the commutative subalgebra `E` and `t ∈ T`, the determinant of
`a ↦ P a + (t a - a t)` is `D(t) N_A(t) / N_E(t)`. -/
theorem det_add_mulLeft_sub_mulRight_mul_norm [IsMulCommutative E] {P : A →ₗ[K] E}
    (hP : ∀ e : E, P e = e) (t : E.toSubmonoid.units) :
    LinearMap.det (E.val.toLinearMap ∘ₗ P +
        (LinearMap.mulLeft K (t : Aˣ).val - LinearMap.mulRight K (t : Aˣ).val)) *
        Algebra.norm K (⟨(t : Aˣ), E.val_mem_of_units t⟩ : E) =
      E.weylDiscriminant t * Algebra.norm K (t : Aˣ).val := by
  set ψ := E.val.toLinearMap ∘ₗ P +
    (LinearMap.mulLeft K (t : Aˣ).val - LinearMap.mulRight K (t : Aˣ).val)
  have hψ (a : A) : ψ a = P a + ((t : Aˣ).val * a - a * (t : Aˣ).val) := rfl
  have hE (e : E) : ψ e = e := by
    rw [hψ, hP, setLike_mul_comm (s := E) (E.val_mem_of_units t) e.property, sub_self, add_zero]
  have hle : E.toSubmodule ≤ E.toSubmodule.comap ψ := fun e he ↦ by
    rw [Submodule.mem_comap, hE ⟨e, he⟩]
    exact he
  have hres : ψ.restrict hle = LinearMap.id := LinearMap.ext fun e ↦ Subtype.ext (hE e)
  have hmapQ : E.toSubmodule.mapQ E.toSubmodule ψ hle =
      E.toSubmodule.mapQ E.toSubmodule _ (E.le_comap_mulLeft (E.val_mem_of_units t)) ∘ₗ
        E.toSubmodule.mapQ E.toSubmodule _ (E.le_comap_id_sub_mulLeftRight t) := by
    rw [← Submodule.mapQ_comp]
    refine Submodule.linearMap_qext _ (LinearMap.ext fun a ↦ ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      Submodule.Quotient.eq, hψ]
    convert (P a).property using 1
    simp [mul_sub, mul_assoc]
  rw [LinearMap.det_eq_det_mul_det E.toSubmodule ψ hle, hres, LinearMap.det_id, one_mul, hmapQ,
    LinearMap.det_comp, ← weylDiscriminant_def,
    E.norm_coe_eq_mul_det_mapQ_mulLeft (⟨(t : Aˣ), E.val_mem_of_units t⟩ : E)]
  ring

end Projection

section Normalizer

variable [FiniteDimensional K A] (E : Subalgebra K A)

variable [IsMulCommutative E] {t t' : E.toSubmonoid.units} {n : Aˣ}

/-- If `E` is commutative and `n` conjugates an element of `T` with nonzero discriminant to an
element of `T`, then conjugation by `n⁻¹` preserves `E`. -/
theorem inv_mul_mul_mem_of_weylDiscriminant_ne_zero (ht : E.weylDiscriminant t ≠ 0)
    (hn : n * t * n⁻¹ = (t' : Aˣ)) {a : A} (ha : a ∈ E) : (n⁻¹ : Aˣ) * a * n ∈ E := by
  refine E.mem_of_commute_of_weylDiscriminant_ne_zero ht ?_
  have h : Commute (n * t * n⁻¹ : Aˣ).val a := hn ▸ setLike_mul_comm (s := E) t'.property.1 ha
  have h' := congrArg (fun b ↦ (n⁻¹ : Aˣ).val * b * n) h.eq
  simpa [Commute, SemiconjBy, mul_assoc] using h'

/-- If `E` is commutative, the conjugates in `T` of an element with nonzero discriminant have
nonzero discriminant. -/
theorem weylDiscriminant_conj_ne_zero (ht : E.weylDiscriminant t ≠ 0)
    (hn : n * t * n⁻¹ = (t' : Aˣ)) : E.weylDiscriminant t' ≠ 0 := by
  have key {a : A} (ha : a ∈ E) := E.inv_mul_mul_mem_of_weylDiscriminant_ne_zero ht hn ha
  refine (E.weylDiscriminant_ne_zero_iff t').2 fun a ha ↦ ?_
  have h1 : (n⁻¹ : Aˣ) * a * n ∈ E := (E.weylDiscriminant_ne_zero_iff t).1 ht _ <| by
    have h2 := key ha
    rw [← hn] at h2
    simpa [mul_sub, sub_mul, mul_assoc] using h2
  -- Conjugation by `n⁻¹` is injective on `E`, hence surjective.
  let c : E →ₗ[K] E := (LinearMap.mulLeftRight K ((n⁻¹ : Aˣ).val, n.val)).restrict
    (p := E.toSubmodule) (q := E.toSubmodule) fun _ ↦ key
  have hc (b : E) : (c b : A) = (n⁻¹ : Aˣ) * b * n := rfl
  have hinj : Function.Injective c := fun b b' h ↦ by
    have h := congrArg Subtype.val h
    rw [hc, hc] at h
    exact Subtype.ext (n⁻¹.isUnit.mul_left_cancel (n.isUnit.mul_right_cancel h))
  obtain ⟨b, hb⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨_, h1⟩
  have hb := congrArg Subtype.val hb
  rw [hc] at hb
  exact n⁻¹.isUnit.mul_left_cancel (n.isUnit.mul_right_cancel hb) ▸ b.property

/-- If `E` is commutative and `n` conjugates an element of `T` with nonzero discriminant to an
element of `T`, then `n` normalizes `T`. -/
theorem mem_normalizer_units_of_weylDiscriminant_ne_zero (ht : E.weylDiscriminant t ≠ 0)
    (hn : n * t * n⁻¹ = (t' : Aˣ)) : n ∈ Subgroup.normalizer (E.toSubmonoid.units : Set Aˣ) := by
  have hn' : n⁻¹ * t' * n⁻¹⁻¹ = (t : Aˣ) := by rw [← hn]; group
  have ht' := E.weylDiscriminant_conj_ne_zero ht hn
  refine Subgroup.mem_normalizer_iff.2 fun e ↦ ⟨fun he ↦ ?_, fun he ↦ ?_⟩ <;>
    rw [mem_units_iff_val_mem] at he ⊢
  · simpa using E.inv_mul_mul_mem_of_weylDiscriminant_ne_zero ht' hn' he
  · simpa [mul_assoc] using E.inv_mul_mul_mem_of_weylDiscriminant_ne_zero ht hn he

end Normalizer

end Subalgebra
