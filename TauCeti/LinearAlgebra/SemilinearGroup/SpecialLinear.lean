/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import TauCeti.LinearAlgebra.SemilinearGroup.Scalar
import Mathlib.LinearAlgebra.Transvection.Basic
import TauCeti.LinearAlgebra.Determinant.Semilinear
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.LinearMap.Proportional
import TauCeti.LinearAlgebra.SpecialLinearGroup.Basic

/-!
# The special linear group among the additive automorphisms

For a vector space `V` over a field `K`, `TauCeti.specialLinearInt K V` is the group `SL(V)` as a
subgroup of the group `V ≃ₗ[ℤ] V` of additive automorphisms of `V`. In this form it can be
compared with the linear groups for other vector space structures on the same additive group.

Conjugating a linear map by a semilinear automorphism applies the companion ring automorphism to
its determinant, so `SL(V)` is normal in the semilinear group `ΓL(V)`; the definition and this fact
are stated for modules over a commutative ring. Conversely, if `V` is a vector space of dimension at
least two then only the scalars commute with all transvections, and therefore the additive
automorphisms normalizing `SL(V)` are exactly the semilinear ones.

In dimension one `SL(V)` is trivial and its normalizer is the whole group `V ≃ₗ[ℤ] V`, which is
larger than `ΓL(V)` as soon as `K` has an additive automorphism not of the form `x ↦ a * σ x`.

## Main definitions

* `TauCeti.specialLinearInt K V`: the group `SL(V)` of additive automorphisms of `V`.

## Main results

* `TauCeti.range_specialLinearGroup_eq_specialLinearInt`: it is the image of Mathlib's
  `SpecialLinearGroup K V`.
* `TauCeti.mem_specialLinearInt_pi_iff`: on `n → K` it consists of the maps `v ↦ A *ᵥ v` for `A` in
  `Matrix.SpecialLinearGroup n K`.
* `TauCeti.normal_specialLinearInt_subgroupOf`: `SL(V)` is normal in `ΓL(V)`.
* `TauCeti.centralizer_specialLinearInt`: the additive automorphisms commuting with `SL(V)` are the
  scalars.
* `TauCeti.normalizer_specialLinearInt`: the normalizer of `SL(V)` is `ΓL(V)`.

## References

* P. J. Cameron, *Notes on classical groups*, §1.3.
-/

public section

open Subgroup Module

open scoped Matrix

namespace TauCeti

section CommRing

variable (K : Type*) [CommRing K] (V : Type*) [AddCommGroup V] [Module K V]

/-- The special linear group `SL(V)` as a group of additive automorphisms of `V`: the image of the
linear automorphisms of determinant one. As for `LinearEquiv.det`, this is the whole linear group
when `V` has no finite basis. -/
noncomputable def specialLinearInt : Subgroup (V ≃ₗ[ℤ] V) :=
  (LinearEquiv.det : (V ≃ₗ[K] V) →* Kˣ).ker.map (linearToInt K V)

variable {K V} in
/-- The elements of `SL(V)` are the linear automorphisms of determinant one. -/
theorem mem_specialLinearInt_iff {f : V ≃ₗ[ℤ] V} :
    f ∈ specialLinearInt K V ↔ ∃ g : V ≃ₗ[K] V, g.det = 1 ∧ linearToInt K V g = f := by
  simp [specialLinearInt]

variable {K V} in
/-- A linear automorphism belongs to `SL(V)` exactly when its determinant is one. -/
@[simp] theorem linearToInt_mem_specialLinearInt_iff {g : V ≃ₗ[K] V} :
    linearToInt K V g ∈ specialLinearInt K V ↔ g.det = 1 := by
  simp [mem_specialLinearInt_iff, (linearToInt_injective K V).eq_iff]

/-- `SL(V)` is the image of Mathlib's `SpecialLinearGroup K V`. -/
theorem range_specialLinearGroup_eq_specialLinearInt :
    ((linearToInt K V).comp SpecialLinearGroup.toLinearEquiv).range = specialLinearInt K V := by
  have hval (g : SpecialLinearGroup K V) : SpecialLinearGroup.toLinearEquiv g = g.val :=
    LinearEquiv.ext fun v ↦ SpecialLinearGroup.toLinearEquiv_apply g v
  ext f
  simp only [MonoidHom.mem_range, MonoidHom.comp_apply, hval, mem_specialLinearInt_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g.val, g.property, hg⟩, fun ⟨g, hg, h⟩ ↦ ⟨⟨g, hg⟩, h⟩⟩

variable {K} in
/-- On `n → K` the group `SL(V)` consists of the maps `v ↦ A *ᵥ v` for the matrices `A` of
determinant one. -/
theorem mem_specialLinearInt_pi_iff {n : Type*} [Fintype n] [DecidableEq n]
    {f : (n → K) ≃ₗ[ℤ] (n → K)} :
    f ∈ specialLinearInt K (n → K) ↔
      ∃ A : Matrix.SpecialLinearGroup n K, ∀ v, f v = A.val *ᵥ v := by
  rw [← range_specialLinearGroup_eq_specialLinearInt, MonoidHom.mem_range,
    Matrix.SpecialLinearGroup.toLin'_equiv.surjective.exists]
  refine exists_congr fun A ↦ LinearEquiv.ext_iff.trans <| forall_congr' fun v ↦ eq_comm.trans ?_
  rw [MonoidHom.comp_apply, linearToInt_apply, SpecialLinearGroup.toLinearEquiv_apply,
    Matrix.SpecialLinearGroup.toLin'_equiv_apply]

/-- The elements of `SL(V)` are linear. -/
theorem specialLinearInt_le_range_linearToInt :
    specialLinearInt K V ≤ (linearToInt K V).range :=
  Subgroup.map_le_range _ _

/-- The elements of `SL(V)` are semilinear, for the identity of `K`. -/
theorem specialLinearInt_le_semilinearGroup : specialLinearInt K V ≤ semilinearGroup K V :=
  (specialLinearInt_le_range_linearToInt K V).trans (range_linearToInt_le_semilinearGroup K V)

/-- Semilinear automorphisms normalize `SL(V)`, in every dimension. -/
theorem semilinearGroup_le_normalizer_specialLinearInt :
    semilinearGroup K V ≤ normalizer (specialLinearInt K V : Set (V ≃ₗ[ℤ] V)) := by
  rw [le_normalizer_iff]
  intro f hf h hh
  obtain ⟨σ, hσ⟩ := (mem_semilinearGroup_iff K V).1 hf
  obtain ⟨g, hg, rfl⟩ := mem_specialLinearInt_iff.1 hh
  have := RingHomInvPair.of_ringEquiv σ
  have := RingHomInvPair.of_ringEquiv_symm σ
  let F : V ≃ₛₗ[(σ : K →+* K)] V := { f.toAddEquiv with map_smul' := hσ }
  refine mem_specialLinearInt_iff.2 ⟨(F.symm.trans g).trans F, ?_, LinearEquiv.ext fun v ↦ ?_⟩
  swap
  · simp [F]
  -- The determinant of the conjugate is `σ (det g) = 1`.
  rw [LinearEquiv.det_conjₛₗ, hg, map_one]

/-- `SL(V)` is a normal subgroup of the semilinear group `ΓL(V)`. -/
instance normal_specialLinearInt_subgroupOf :
    ((specialLinearInt K V).subgroupOf (semilinearGroup K V)).Normal :=
  (normal_subgroupOf_iff_le_normalizer (specialLinearInt_le_semilinearGroup K V)).2
    (semilinearGroup_le_normalizer_specialLinearInt K V)

end CommRing

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- An additive automorphism `f` commuting with the transvection `x ↦ x + φ x • v` satisfies
`f (φ x • v) = φ (f x) • v`. -/
private theorem apply_smul_eq_of_mem_centralizer {f : V ≃ₗ[ℤ] V}
    (hf : f ∈ centralizer (specialLinearInt K V : Set (V ≃ₗ[ℤ] V))) {φ : Dual K V} {v : V}
    (hφ : φ v = 0) (x : V) : f (φ x • v) = φ (f x) • v := by
  have h := mem_centralizer_iff.1 hf (linearToInt K V (LinearEquiv.transvection hφ))
    (linearToInt_mem_specialLinearInt_iff.2 (LinearEquiv.transvection.det_eq_one hφ))
  simpa [LinearMap.transvection.apply] using (LinearEquiv.congr_fun h x).symm

/-- An additive automorphism commuting with `SL(V)` sends each vector `v` to a multiple `d • v`, and
the vectors `c • v` to the same multiples `d • c • v`. -/
private theorem exists_forall_apply_smul_eq (hV : 1 < Module.rank K V) {f : V ≃ₗ[ℤ] V}
    (hf : f ∈ centralizer (specialLinearInt K V : Set (V ≃ₗ[ℤ] V))) (v : V) :
    ∃ d : K, ∀ c : K, f (c • v) = d • c • v := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨0, by simp⟩
  obtain ⟨w, hw⟩ := exists_linearIndependent_pair_of_one_lt_rank hV hv
  obtain ⟨φ, hφ⟩ := hw.exists_dual_forall_apply_eq_ite
  have hφv : φ 1 v = 0 := by simpa using hφ 1 0
  have hφw : φ 1 w = 1 := by simpa using hφ 1 1
  refine ⟨φ 1 (f w), fun c ↦ ?_⟩
  simpa [hφw] using
    apply_smul_eq_of_mem_centralizer hf (φ := φ 1) (v := c • v) (by simp [hφv]) w

/-- **The centralizer of `SL(V)`.** In dimension at least two, the additive automorphisms of `V`
that commute with `SL(V)` are the multiplications by nonzero scalars. -/
theorem centralizer_specialLinearInt (hV : 1 < Module.rank K V) :
    centralizer (specialLinearInt K V : Set (V ≃ₗ[ℤ] V)) = scalarInt K V := by
  refine le_antisymm (fun f hf ↦ mem_scalarInt_iff_exists.2 ?_) (fun f hf ↦ ?_)
  · have h := exists_forall_apply_smul_eq hV hf
    let g : V →ₗ[K] V :=
      { f.toAddEquiv.toAddMonoidHom with
        map_smul' := fun c v ↦ by
          obtain ⟨d, hd⟩ := h v
          simpa [smul_comm c d, hd c] using congrArg (c • ·) (hd 1).symm }
    obtain ⟨c, hc⟩ := LinearMap.exists_smul_eq_of_forall_exists_smul hV (f := LinearMap.id)
      (g := g) (LinearMap.ker_eq_bot.1 LinearMap.ker_id) fun v ↦
        (h v).imp fun d hd ↦ by simpa [g] using hd 1
    exact ⟨c, fun v ↦ by simpa [g] using hc v⟩
  · obtain ⟨u, hu⟩ := mem_scalarInt_iff.1 hf
    refine mem_centralizer_iff.2 fun h hh ↦ LinearEquiv.ext fun v ↦ ?_
    have hlin := (mem_range_linearToInt_iff K V).1 (specialLinearInt_le_range_linearToInt K V hh)
    simp [hu, Units.smul_def, hlin]

/-- **The normalizer of `SL(V)`.** In dimension at least two, the additive automorphisms of `V`
that normalize `SL(V)` are the semilinear ones. -/
theorem normalizer_specialLinearInt (hV : 1 < Module.rank K V) :
    normalizer (specialLinearInt K V : Set (V ≃ₗ[ℤ] V)) = semilinearGroup K V :=
  le_antisymm (normalizer_le_semilinearGroup (centralizer_specialLinearInt hV))
    (semilinearGroup_le_normalizer_specialLinearInt K V)

end TauCeti
