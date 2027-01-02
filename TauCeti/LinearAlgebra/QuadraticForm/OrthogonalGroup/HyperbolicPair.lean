/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.NoncommPiCoprod
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection
import Mathlib.Tactic.LinearCombination

/-!
# The split torus of a hyperbolic pair

Let `Q` be a quadratic form with un-halved polar form `B = polar Q`, and let `u`, `v` be a
*hyperbolic pair*: `Q u = Q v = 0` and `B u v = 1`. For a unit `t`, the linear map

`x ↦ x + ((t - 1) * B x v) • u + ((t⁻¹ - 1) * B x u) • v`

scales `u` by `t`, scales `v` by `t⁻¹`, and fixes every vector orthogonal to both. It is an
isometry of `Q`, and `t ↦` (this map) is an injective homomorphism from `Rˣ` into the orthogonal
group: the diagonal torus `diag(t, t⁻¹)` of the hyperbolic plane spanned by `u` and `v`, extended
by the identity on its orthogonal complement, but written without choosing that complement. It is
the product of the reflections in `u + v` and in `u + t • v`, so it has determinant one (on a
module without a finite basis the determinant is `1` by convention). The torus depends on the
pair only through the ordered pair of lines it spans: rescaling `u, v` to `a u, a⁻¹ v` does not
change it, and swapping `u` and `v` inverts it.

Over a normed field the vectors `t • u` are unbounded, so this torus is the standard witness that
the orthogonal group of an isotropic nondegenerate form is not compact.

## Main definitions

* `TauCeti.QuadraticMap.hyperbolicPairTorus Q hu hv huv`: the homomorphism `Rˣ →* O(Q)`
  attached to a hyperbolic pair `u`, `v`.
* `TauCeti.QuadraticMap.hyperbolicPairSpecialTorus Q hu hv huv`: the same torus as a homomorphism
  `Rˣ →* SO(Q)`.
* `QuadraticMap.IsHyperbolicFamily Q e f`: `(e i, f i)` is a family of mutually orthogonal
  hyperbolic pairs.
* `QuadraticMap.IsHyperbolicFamily.specialTorus`: the product of the tori of the pairs of a finite
  hyperbolic family, as a homomorphism `(ι → Rˣ) →* SO(Q)`.

## Main results

* `TauCeti.QuadraticMap.hyperbolicPairTorus_apply`: the defining formula.
* `TauCeti.QuadraticMap.hyperbolicPairTorus_apply_left`,
  `TauCeti.QuadraticMap.hyperbolicPairTorus_apply_right`: the torus scales `u` by `t` and `v`
  by `t⁻¹`.
* `TauCeti.QuadraticMap.hyperbolicPairTorus_injective`: the torus is injective.
* `TauCeti.QuadraticMap.hyperbolicPairTorus_eq_reflection_mul_reflection`: the torus element `t`
  is the product of the reflections in `u + v` and in `u + t • v`.
* `TauCeti.QuadraticMap.hyperbolicPairTorus_mem_specialOrthogonalGroup`: the torus lies in the
  special orthogonal group.
* `TauCeti.QuadraticMap.hyperbolicPairTorus_swap`, `TauCeti.QuadraticMap.hyperbolicPairTorus_smul`:
  the torus of `v, u` at `t` is that of `u, v` at `t⁻¹`, and the torus of `a u, a⁻¹ v` is that of
  `u, v`.
* `TauCeti.QuadraticMap.hyperbolicPairSpecialTorus_mem_stabilizer`: the torus in `SO(Q)` fixes
  every vector orthogonal to the pair.
* `QuadraticMap.IsHyperbolicFamily.polar_left_left_eq_zero`,
  `QuadraticMap.IsHyperbolicFamily.polar_left_right_eq_ite`: the pairings of the `e i` with each
  other and with the `f j`.
* `QuadraticMap.IsHyperbolicFamily.polar_right_sum_smul_left`: the coefficients of a linear
  combination of the `e i` are its pairings with the `f i`.
* `QuadraticMap.IsHyperbolicFamily.specialTorus_apply_left`,
  `QuadraticMap.IsHyperbolicFamily.specialTorus_apply_right`,
  `QuadraticMap.IsHyperbolicFamily.specialTorus_injective`: the torus of a hyperbolic family scales
  `e i` by `t i` and `f i` by `(t i)⁻¹`, and is injective.
-/

public section

namespace TauCeti

namespace QuadraticMap

open _root_.QuadraticMap (polar polar_add_left polar_add_right polar_sub_right polar_smul_left
  polar_smul_right polar_comm polar_self)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) {u v : M}

/-- The underlying linear map `x ↦ x + ((t - 1) * B x v) • u + ((t⁻¹ - 1) * B x u) • v` of the
torus of a hyperbolic pair. -/
private noncomputable def hyperbolicPairTorusAux (u v : M) (t : Rˣ) : M →ₗ[R] M :=
  LinearMap.id + (((t : R) - 1) • Q.polarBilin.flip v).smulRight u +
    ((((t⁻¹ : Rˣ) : R) - 1) • Q.polarBilin.flip u).smulRight v

private theorem hyperbolicPairTorusAux_apply (t : Rˣ) (x : M) :
    hyperbolicPairTorusAux Q u v t x =
      x + (((t : R) - 1) * polar Q x v) • u + ((((t⁻¹ : Rˣ) : R) - 1) * polar Q x u) • v := by
  simp [hyperbolicPairTorusAux]

variable {Q}

private theorem polar_hyperbolicPairTorusAux_right (hv : Q v = 0)
    (huv : polar Q u v = 1) (t : Rˣ) (x : M) :
    polar Q (hyperbolicPairTorusAux Q u v t x) v = t * polar Q x v := by
  simp only [hyperbolicPairTorusAux_apply, polar_add_left, polar_smul_left, huv, polar_self, hv,
    smul_eq_mul]
  ring

private theorem polar_hyperbolicPairTorusAux_left (hu : Q u = 0)
    (huv : polar Q u v = 1) (t : Rˣ) (x : M) :
    polar Q (hyperbolicPairTorusAux Q u v t x) u = ((t⁻¹ : Rˣ) : R) * polar Q x u := by
  simp only [hyperbolicPairTorusAux_apply, polar_add_left, polar_smul_left, polar_comm Q v u,
    huv, polar_self, hu, smul_eq_mul]
  ring

private theorem hyperbolicPairTorusAux_mul (hu : Q u = 0) (hv : Q v = 0)
    (huv : polar Q u v = 1) (s t : Rˣ) (x : M) :
    hyperbolicPairTorusAux Q u v s (hyperbolicPairTorusAux Q u v t x) =
      hyperbolicPairTorusAux Q u v (s * t) x := by
  rw [hyperbolicPairTorusAux_apply Q s, polar_hyperbolicPairTorusAux_right hv huv,
    polar_hyperbolicPairTorusAux_left hu huv, hyperbolicPairTorusAux_apply,
    hyperbolicPairTorusAux_apply, mul_inv_rev, Units.val_mul, Units.val_mul]
  module

private theorem hyperbolicPairTorusAux_one (x : M) : hyperbolicPairTorusAux Q u v 1 x = x := by
  simp [hyperbolicPairTorusAux_apply]

private theorem hyperbolicPairTorusAux_comp_inv (hu : Q u = 0) (hv : Q v = 0)
    (huv : polar Q u v = 1) (t : Rˣ) :
    (hyperbolicPairTorusAux Q u v t).comp (hyperbolicPairTorusAux Q u v t⁻¹) = LinearMap.id :=
  LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, hyperbolicPairTorusAux_mul hu hv huv, mul_inv_cancel,
      hyperbolicPairTorusAux_one, LinearMap.id_apply]

private theorem hyperbolicPairTorusAux_mem (hu : Q u = 0) (hv : Q v = 0)
    (huv : polar Q u v = 1) (t : Rˣ) (x : M) :
    Q (hyperbolicPairTorusAux Q u v t x) = Q x := by
  have ht : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv t
  rw [hyperbolicPairTorusAux_apply]
  simp only [QuadraticMap.map_add Q, QuadraticMap.map_smul, polar_add_left, polar_smul_left,
    polar_smul_right, hu, hv, huv, smul_eq_mul]
  linear_combination (polar Q x u * polar Q x v) * ht

variable (Q)

/-- **The split torus of a hyperbolic pair.** For isotropic vectors `u`, `v` with
`polar Q u v = 1`, the unit `t` acts by
`x ↦ x + ((t - 1) * polar Q x v) • u + ((t⁻¹ - 1) * polar Q x u) • v`: it scales `u` by `t`, `v`
by `t⁻¹`, and fixes every vector orthogonal to both. This is an injective homomorphism from `Rˣ`
into the orthogonal group of `Q`. -/
noncomputable def hyperbolicPairTorus (hu : Q u = 0) (hv : Q v = 0) (huv : polar Q u v = 1) :
    Rˣ →* orthogonalGroup Q where
  toFun t := ⟨LinearEquiv.ofLinearMap (f := hyperbolicPairTorusAux Q u v t)
      (g := hyperbolicPairTorusAux Q u v t⁻¹) (hyperbolicPairTorusAux_comp_inv hu hv huv t)
      (by simpa using hyperbolicPairTorusAux_comp_inv hu hv huv t⁻¹),
    mem_orthogonalGroup_iff.mpr (hyperbolicPairTorusAux_mem hu hv huv t)⟩
  map_one' := Subtype.ext <| LinearEquiv.ext <| hyperbolicPairTorusAux_one
  map_mul' s t := Subtype.ext <| LinearEquiv.ext fun x =>
    (hyperbolicPairTorusAux_mul hu hv huv s t x).symm

variable {Q}

/-- The torus of a hyperbolic pair acts by
`x ↦ x + ((t - 1) * polar Q x v) • u + ((t⁻¹ - 1) * polar Q x u) • v`. -/
theorem hyperbolicPairTorus_apply (hu : Q u = 0) (hv : Q v = 0) (huv : polar Q u v = 1)
    (t : Rˣ) (x : M) :
    (hyperbolicPairTorus Q hu hv huv t : M ≃ₗ[R] M) x =
      x + (((t : R) - 1) * polar Q x v) • u + ((((t⁻¹ : Rˣ) : R) - 1) * polar Q x u) • v :=
  hyperbolicPairTorusAux_apply Q t x

/-- The torus of a hyperbolic pair scales the first vector by `t`. -/
@[simp]
theorem hyperbolicPairTorus_apply_left (hu : Q u = 0) (hv : Q v = 0) (huv : polar Q u v = 1)
    (t : Rˣ) : (hyperbolicPairTorus Q hu hv huv t : M ≃ₗ[R] M) u = (t : R) • u := by
  rw [hyperbolicPairTorus_apply, huv, polar_self, hu]
  module

/-- The torus of a hyperbolic pair scales the second vector by `t⁻¹`. -/
@[simp]
theorem hyperbolicPairTorus_apply_right (hu : Q u = 0) (hv : Q v = 0) (huv : polar Q u v = 1)
    (t : Rˣ) : (hyperbolicPairTorus Q hu hv huv t : M ≃ₗ[R] M) v = ((t⁻¹ : Rˣ) : R) • v := by
  rw [hyperbolicPairTorus_apply, polar_comm Q v u, huv, polar_self, hv]
  module

/-- The torus of a hyperbolic pair fixes every vector orthogonal to both vectors of the pair. -/
@[simp]
theorem hyperbolicPairTorus_apply_of_polar_eq_zero (hu : Q u = 0) (hv : Q v = 0)
    (huv : polar Q u v = 1) (t : Rˣ) {x : M} (hxu : polar Q x u = 0) (hxv : polar Q x v = 0) :
    (hyperbolicPairTorus Q hu hv huv t : M ≃ₗ[R] M) x = x := by
  simp [hyperbolicPairTorus_apply, hxu, hxv]

/-- The torus of a hyperbolic pair is injective: `t` is recovered as `polar Q (g u) v`. -/
theorem hyperbolicPairTorus_injective (hu : Q u = 0) (hv : Q v = 0) (huv : polar Q u v = 1) :
    Function.Injective (hyperbolicPairTorus Q hu hv huv) := by
  intro s t hst
  have h := congrArg (fun g : orthogonalGroup Q => polar Q ((g : M ≃ₗ[R] M) u) v) hst
  simp only [hyperbolicPairTorus_apply_left, polar_smul_left, huv, smul_eq_mul, mul_one] at h
  exact Units.ext h

/-- The torus element `t` of a hyperbolic pair is the product of the reflections in `u + v` and
in `u + t • v`, whose norms are `1` and `t`. -/
theorem hyperbolicPairTorus_eq_reflection_mul_reflection (hu : Q u = 0) (hv : Q v = 0)
    (huv : polar Q u v = 1) (t : Rˣ) [Invertible (Q (u + v))]
    [Invertible (Q (u + (t : R) • v))] :
    (hyperbolicPairTorus Q hu hv huv t : M ≃ₗ[R] M) =
      reflection Q (u + v) * reflection Q (u + (t : R) • v) := by
  have hi₁ : ⅟(Q (u + v)) = 1 :=
    invOf_eq_right_inv (by simp [QuadraticMap.map_add Q, hu, hv, huv])
  have hi₂ : ⅟(Q (u + (t : R) • v)) = ((t⁻¹ : Rˣ) : R) :=
    invOf_eq_right_inv (by
      simp [QuadraticMap.map_add Q, QuadraticMap.map_smul, hu, hv, polar_smul_right, huv])
  have ht : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv t
  ext x
  rw [mul_apply_eq_comp, reflection_apply, reflection_apply, hi₁, hi₂,
    hyperbolicPairTorus_apply]
  simp only [polar_add_left, polar_add_right, polar_sub_right, polar_smul_left, polar_smul_right,
    polar_comm Q v u, polar_comm Q u x, polar_comm Q v x, polar_self, hu, hv, huv, smul_eq_mul,
    one_mul, mul_one, mul_zero, add_zero, zero_add, nsmul_eq_mul]
  match_scalars
  · ring
  · linear_combination (-(polar Q x u + t * polar Q x v)) * ht
  · linear_combination (-polar Q x v) * ht

/-- The torus of a hyperbolic pair lies in the special orthogonal group. On a module without a
finite basis the determinant is `1` by convention, and otherwise the torus element is a product of
two reflections. -/
theorem hyperbolicPairTorus_mem_specialOrthogonalGroup
    (hu : Q u = 0) (hv : Q v = 0) (huv : polar Q u v = 1) (t : Rˣ) :
    (hyperbolicPairTorus Q hu hv huv t : M ≃ₗ[R] M) ∈ specialOrthogonalGroup Q := by
  refine mem_specialOrthogonalGroup_iff.mpr ⟨(hyperbolicPairTorus Q hu hv huv t).property, ?_⟩
  by_cases hb : ∃ s : Finset M, Nonempty (Module.Basis s R M)
  · obtain ⟨s, ⟨b⟩⟩ := hb
    have := Module.Free.of_basis b
    have := Module.Finite.of_basis b
    let _ : Invertible (Q (u + v)) :=
      invertibleOne.copy _ (by simp [QuadraticMap.map_add Q, hu, hv, huv])
    let _ : Invertible (Q (u + (t : R) • v)) := t.invertible.copy _ (by
      simp [QuadraticMap.map_add Q, QuadraticMap.map_smul, hu, hv, polar_smul_right, huv])
    rw [hyperbolicPairTorus_eq_reflection_mul_reflection hu hv huv t, map_mul, det_reflection,
      det_reflection]
    norm_num
  · refine Units.ext ?_
    rw [LinearEquiv.coe_det, LinearMap.det_def, dite_eq_right hb]
    rfl

/-- **Swapping a hyperbolic pair inverts its torus**: the torus of `v, u` at `t` is the torus of
`u, v` at `t⁻¹`. -/
theorem hyperbolicPairTorus_swap (hu : Q u = 0) (hv : Q v = 0) (huv : polar Q u v = 1)
    (hvu : polar Q v u = 1) (t : Rˣ) :
    hyperbolicPairTorus Q hv hu hvu t = hyperbolicPairTorus Q hu hv huv t⁻¹ := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  rw [hyperbolicPairTorus_apply, hyperbolicPairTorus_apply, inv_inv]
  abel

/-- **Rescaling a hyperbolic pair leaves its torus unchanged**: the torus of `a u, a⁻¹ v` is the
torus of `u, v`. -/
theorem hyperbolicPairTorus_smul (hu : Q u = 0) (hv : Q v = 0) (huv : polar Q u v = 1) (a : Rˣ)
    (hu' : Q ((a : R) • u) = 0) (hv' : Q (((a⁻¹ : Rˣ) : R) • v) = 0)
    (huv' : polar Q ((a : R) • u) (((a⁻¹ : Rˣ) : R) • v) = 1) :
    hyperbolicPairTorus Q hu' hv' huv' = hyperbolicPairTorus Q hu hv huv := by
  have ha : ((a⁻¹ : Rˣ) : R) * a = 1 := a.inv_mul
  refine MonoidHom.ext fun t => Subtype.ext (LinearEquiv.ext fun x => ?_)
  rw [hyperbolicPairTorus_apply, hyperbolicPairTorus_apply]
  simp only [polar_smul_right]
  match_scalars
  · ring
  · linear_combination ((t : R) - 1) * polar Q x v * ha
  · linear_combination (((t⁻¹ : Rˣ) : R) - 1) * polar Q x u * ha

variable (Q) in
/-- The torus of a hyperbolic pair as a homomorphism `Rˣ →* SO(Q)` into the special orthogonal
group: `t` scales `u` by `t` and `v` by `t⁻¹`. -/
noncomputable def hyperbolicPairSpecialTorus (hu : Q u = 0) (hv : Q v = 0)
    (huv : polar Q u v = 1) : Rˣ →* specialOrthogonalGroup Q :=
  ((orthogonalGroup Q).subtype.comp (hyperbolicPairTorus Q hu hv huv)).codRestrict _
    (hyperbolicPairTorus_mem_specialOrthogonalGroup hu hv huv)

/-- The torus of a hyperbolic pair in `SO(Q)` is its torus in `O(Q)`. -/
@[simp]
theorem coe_hyperbolicPairSpecialTorus (hu : Q u = 0) (hv : Q v = 0) (huv : polar Q u v = 1)
    (t : Rˣ) :
    (hyperbolicPairSpecialTorus Q hu hv huv t : M ≃ₗ[R] M) = hyperbolicPairTorus Q hu hv huv t :=
  (rfl)

/-- Swapping a hyperbolic pair inverts its torus in `SO(Q)`. -/
theorem hyperbolicPairSpecialTorus_swap (hu : Q u = 0) (hv : Q v = 0) (huv : polar Q u v = 1)
    (hvu : polar Q v u = 1) (t : Rˣ) :
    hyperbolicPairSpecialTorus Q hv hu hvu t = hyperbolicPairSpecialTorus Q hu hv huv t⁻¹ :=
  Subtype.ext (by simp [hyperbolicPairTorus_swap hu hv huv hvu])

/-- Rescaling a hyperbolic pair leaves its torus in `SO(Q)` unchanged. -/
theorem hyperbolicPairSpecialTorus_smul (hu : Q u = 0) (hv : Q v = 0) (huv : polar Q u v = 1)
    (a : Rˣ) (hu' : Q ((a : R) • u) = 0) (hv' : Q (((a⁻¹ : Rˣ) : R) • v) = 0)
    (huv' : polar Q ((a : R) • u) (((a⁻¹ : Rˣ) : R) • v) = 1) :
    hyperbolicPairSpecialTorus Q hu' hv' huv' = hyperbolicPairSpecialTorus Q hu hv huv :=
  MonoidHom.ext fun t => Subtype.ext (by simp [hyperbolicPairTorus_smul hu hv huv a hu' hv' huv'])

/-- The torus of a hyperbolic pair in `SO(Q)` stabilizes every vector orthogonal to the pair. -/
theorem hyperbolicPairSpecialTorus_mem_stabilizer (hu : Q u = 0) (hv : Q v = 0)
    (huv : polar Q u v = 1) (t : Rˣ) {x : M} (hxu : polar Q x u = 0) (hxv : polar Q x v = 0) :
    hyperbolicPairSpecialTorus Q hu hv huv t ∈
      MulAction.stabilizer (specialOrthogonalGroup Q) x := by
  rw [mem_stabilizer_specialOrthogonalGroup_iff, coe_hyperbolicPairSpecialTorus]
  exact hyperbolicPairTorus_apply_of_polar_eq_zero hu hv huv t hxu hxv

end QuadraticMap

end TauCeti

namespace QuadraticMap

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- `(e i, f i)` is a family of mutually orthogonal hyperbolic pairs: `Q (e i) = Q (f i) = 0`,
`polar Q (e i) (f i) = 1`, and vectors from different pairs are orthogonal. -/
structure IsHyperbolicFamily (Q : QuadraticForm R M) (e f : ι → M) : Prop where
  left_isotropic : ∀ i, Q (e i) = 0
  right_isotropic : ∀ i, Q (f i) = 0
  polar_left_right : ∀ i, polar Q (e i) (f i) = 1
  polar_left_left : Pairwise fun i j => polar Q (e i) (e j) = 0
  polar_left_right_of_ne : Pairwise fun i j => polar Q (e i) (f j) = 0
  polar_right_right : Pairwise fun i j => polar Q (f i) (f j) = 0

/-- In a hyperbolic family, `f i` pairs to `1` with `e i`. -/
theorem IsHyperbolicFamily.polar_right_left {Q : QuadraticForm R M} {e f : ι → M}
    (h : IsHyperbolicFamily Q e f) (i : ι) : polar Q (f i) (e i) = 1 :=
  (polar_comm _ _ _).trans (h.polar_left_right i)

/-- In a hyperbolic family, `f i` is orthogonal to `e j` for `i ≠ j`. -/
theorem IsHyperbolicFamily.polar_right_left_of_ne {Q : QuadraticForm R M} {e f : ι → M}
    (h : IsHyperbolicFamily Q e f) : Pairwise fun i j => polar Q (f i) (e j) = 0 :=
  fun _ _ hij => (polar_comm _ _ _).trans (h.polar_left_right_of_ne hij.symm)

/-- The first vectors of a hyperbolic family are pairwise orthogonal, each one to itself included.
-/
theorem IsHyperbolicFamily.polar_left_left_eq_zero {Q : QuadraticForm R M} {e f : ι → M}
    (h : IsHyperbolicFamily Q e f) (i j : ι) : polar Q (e i) (e j) = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · rw [polar_self, h.left_isotropic, smul_zero]
  · exact h.polar_left_left hij

/-- The two halves of a hyperbolic family are dual to each other. -/
theorem IsHyperbolicFamily.polar_left_right_eq_ite [DecidableEq ι] {Q : QuadraticForm R M}
    {e f : ι → M} (h : IsHyperbolicFamily Q e f) (i j : ι) :
    polar Q (e i) (f j) = if i = j then 1 else 0 := by
  split_ifs with hij
  · rw [hij, h.polar_left_right]
  · exact h.polar_left_right_of_ne hij

/-- The coefficients of a linear combination of the first vectors of a finite hyperbolic family are
its pairings with the second vectors. -/
theorem IsHyperbolicFamily.polar_right_sum_smul_left [Fintype ι] {Q : QuadraticForm R M}
    {e f : ι → M} (h : IsHyperbolicFamily Q e f) (c : ι → R) (k : ι) :
    polar Q (f k) (∑ i, c i • e i) = c k := by
  classical
  rw [← polarBilin_apply_apply, map_sum]
  simp [polar_comm Q (f k), h.polar_left_right_eq_ite]

namespace IsHyperbolicFamily

open TauCeti.QuadraticMap

variable {Q : QuadraticForm R M} {e f : ι → M} (h : IsHyperbolicFamily Q e f)

/-- The tori of two different pairs of a hyperbolic family commute. -/
theorem commute_hyperbolicPairSpecialTorus {i j : ι} (hij : i ≠ j) (s t : Rˣ) :
    Commute
      (hyperbolicPairSpecialTorus Q (h.left_isotropic i) (h.right_isotropic i)
        (h.polar_left_right i) s)
      (hyperbolicPairSpecialTorus Q (h.left_isotropic j) (h.right_isotropic j)
        (h.polar_left_right j) t) := by
  refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
  simp only [Subgroup.coe_mul, mul_apply_eq_comp, coe_hyperbolicPairSpecialTorus,
    hyperbolicPairTorus_apply, polar_add_left, polar_smul_left, h.polar_left_left hij,
    h.polar_left_left hij.symm, h.polar_left_right_of_ne hij, h.polar_left_right_of_ne hij.symm,
    h.polar_right_left_of_ne hij, h.polar_right_left_of_ne hij.symm, h.polar_right_right hij,
    h.polar_right_right hij.symm, smul_eq_mul, mul_zero, add_zero]
  abel

/-- The tori of the pairs of a hyperbolic family pairwise commute. -/
theorem pairwise_commute_hyperbolicPairSpecialTorus :
    Pairwise fun i j ↦ ∀ s t : Rˣ, Commute
      (hyperbolicPairSpecialTorus Q (h.left_isotropic i) (h.right_isotropic i)
        (h.polar_left_right i) s)
      (hyperbolicPairSpecialTorus Q (h.left_isotropic j) (h.right_isotropic j)
        (h.polar_left_right j) t) :=
  fun _ _ hij ↦ h.commute_hyperbolicPairSpecialTorus hij

variable [Fintype ι]

/-- **The split torus of a hyperbolic family.** The product of the tori
`hyperbolicPairSpecialTorus` of the pairs `(e i, f i)`: the family of units `t` acts by scaling
each `e i` by `t i` and each `f i` by `(t i)⁻¹`, and fixes every vector orthogonal to all of them.
It is an injective homomorphism `(ι → Rˣ) →* SO(Q)`. -/
noncomputable def specialTorus : (ι → Rˣ) →* specialOrthogonalGroup Q :=
  MonoidHom.noncommPiCoprod (N := fun _ ↦ Rˣ)
    (fun i ↦ hyperbolicPairSpecialTorus Q (h.left_isotropic i) (h.right_isotropic i)
      (h.polar_left_right i))
    h.pairwise_commute_hyperbolicPairSpecialTorus

/-- On a family concentrated at the index `i`, the torus of a hyperbolic family is the torus of
the pair `(e i, f i)`. -/
@[simp]
theorem specialTorus_mulSingle [DecidableEq ι] (i : ι) (t : Rˣ) :
    h.specialTorus (Pi.mulSingle i t) =
      hyperbolicPairSpecialTorus Q (h.left_isotropic i) (h.right_isotropic i)
        (h.polar_left_right i) t :=
  MonoidHom.noncommPiCoprod_mulSingle (N := fun _ ↦ Rˣ) _ i t

/-- A vector orthogonal to the pairs `(e i, f i)` with `i ≠ k` is moved by the torus of the
hyperbolic family only through the torus of the pair `(e k, f k)`. -/
private theorem specialTorus_apply_eq (t : ι → Rˣ) (k : ι) {x : M}
    (hx : ∀ i, i ≠ k → polar Q x (e i) = 0 ∧ polar Q x (f i) = 0) :
    (h.specialTorus t : M ≃ₗ[R] M) x =
      (hyperbolicPairTorus Q (h.left_isotropic k) (h.right_isotropic k) (h.polar_left_right k)
        (t k) : M ≃ₗ[R] M) x := by
  classical
  rw [specialTorus, MonoidHom.noncommPiCoprod_apply (N := fun _ ↦ Rˣ),
    ← Finset.mul_noncommProd_erase _ (Finset.mem_univ k)]
  -- The product of the tori of the other pairs fixes `x`.
  have hmem := Subgroup.noncommProd_mem (MulAction.stabilizer (specialOrthogonalGroup Q) x)
    (t := Finset.univ.erase k)
    (f := fun i ↦ hyperbolicPairSpecialTorus Q (h.left_isotropic i) (h.right_isotropic i)
      (h.polar_left_right i) (t i)) (fun _ _ _ _ hij ↦
        h.commute_hyperbolicPairSpecialTorus hij _ _) fun i hi ↦ by
    obtain ⟨hxe, hxf⟩ := hx i (Finset.ne_of_mem_erase hi)
    exact hyperbolicPairSpecialTorus_mem_stabilizer _ _ _ _ hxe hxf
  rw [mem_stabilizer_specialOrthogonalGroup_iff] at hmem
  rw [Subgroup.coe_mul, mul_apply_eq_comp, hmem, coe_hyperbolicPairSpecialTorus]

/-- The torus of a hyperbolic family scales `e k` by `t k`. -/
@[simp]
theorem specialTorus_apply_left (t : ι → Rˣ) (k : ι) :
    (h.specialTorus t : M ≃ₗ[R] M) (e k) = (t k : R) • e k := by
  rw [h.specialTorus_apply_eq t k fun i hik ↦
    ⟨h.polar_left_left hik.symm, h.polar_left_right_of_ne hik.symm⟩,
    hyperbolicPairTorus_apply_left]

/-- The torus of a hyperbolic family scales `f k` by `(t k)⁻¹`. -/
@[simp]
theorem specialTorus_apply_right (t : ι → Rˣ) (k : ι) :
    (h.specialTorus t : M ≃ₗ[R] M) (f k) = (((t k)⁻¹ : Rˣ) : R) • f k := by
  rw [h.specialTorus_apply_eq t k fun i hik ↦
    ⟨h.polar_right_left_of_ne hik.symm, h.polar_right_right hik.symm⟩,
    hyperbolicPairTorus_apply_right]

/-- The torus of a hyperbolic family fixes every vector orthogonal to all the `e i` and `f i`. -/
theorem specialTorus_apply_of_polar_eq_zero (t : ι → Rˣ) {x : M}
    (hxe : ∀ i, polar Q x (e i) = 0) (hxf : ∀ i, polar Q x (f i) = 0) :
    (h.specialTorus t : M ≃ₗ[R] M) x = x := by
  have hle : (h.specialTorus).range ≤ MulAction.stabilizer (specialOrthogonalGroup Q) x := by
    rw [specialTorus, MonoidHom.noncommPiCoprod_range, iSup_le_iff]
    rintro i _ ⟨s, rfl⟩
    exact hyperbolicPairSpecialTorus_mem_stabilizer _ _ _ _ (hxe i) (hxf i)
  exact mem_stabilizer_specialOrthogonalGroup_iff.mp (hle ⟨t, rfl⟩)

/-- The torus of a hyperbolic family is injective: `t k` is recovered as `polar Q (g (e k)) (f k)`.
-/
theorem specialTorus_injective : Function.Injective h.specialTorus := by
  intro s t hst
  funext k
  have hk := congrArg (fun g : specialOrthogonalGroup Q ↦ polar Q ((g : M ≃ₗ[R] M) (e k)) (f k))
    hst
  simp only [specialTorus_apply_left, polar_smul_left, h.polar_left_right, smul_eq_mul,
    mul_one] at hk
  exact Units.ext hk

end IsHyperbolicFamily

end QuadraticMap
