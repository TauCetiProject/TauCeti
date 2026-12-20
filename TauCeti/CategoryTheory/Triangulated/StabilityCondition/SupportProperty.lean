/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.CentralCharge
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.PreStability
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Algebra.Module.ZLattice.LiftBaseChange

/-!
# The support property and stability conditions

Let `C` be an essentially small pretriangulated category, `Λ` an additive commutative group and
`v : K₀(C) →+ Λ` a class map. Write `Λ_ℝ = ℝ ⊗[ℤ] Λ` and, for a pre-stability condition `σ` with
central charge `Z : Λ →+ ℂ`, write `Z_ℝ = σ.realCharge : Λ_ℝ →ₗ[ℝ] ℂ` for the real-linear extension
`Z.toIntLinearMap.liftBaseChange ℝ` of `Z`. The pre-stability condition `σ` has the *support
property* with respect to a quadratic form `Q` on `Λ_ℝ` (Bayer–Macrì–Stellari, Definition A.3;
Bayer, Definition 1.1) when `Q` is negative definite on the kernel of `Z_ℝ` and
`Q (1 ⊗ v[E]) ≥ 0` for every object `E` of every slice. A *stability condition* is a pre-stability
condition with the support property for some quadratic form (Bayer, Definition 2.7).

For `ℝ ⊗[ℤ] Λ` finite-dimensional, for instance for `Λ` finitely generated, the support property for
some quadratic form is the support property in the norm form of Kontsevich–Soibelman
(Bayer–Macrì–Stellari, Definition A.2 and Lemma A.4): for a norm on `Λ_ℝ`, given as `x ↦ ‖L x‖` for
an injective linear map `L` into a normed space, there is `K > 0` with
`‖L (1 ⊗ v[E])‖ ≤ K |Z(v[E])|` for every object `E` of every slice. Since the first condition does
not mention a norm, the second holds for one norm exactly when it holds for every norm.

Summed over the Harder–Narasimhan factors, the norm form gives `‖L (1 ⊗ v[E])‖ ≤ K · σ.mass E` for
every object `E` (`TauCeti.PreStabilityCondition.norm_map_le_mul_mass`). For `Λ` finitely generated
and every `r`, only finitely many `x : Λ` have `‖L (1 ⊗ x)‖ ≤ r`, the torsion of `Λ` included, since
`L` is injective (`LinearMap.finite_preimage_of_injective_liftBaseChange`). So the classes of the
objects of mass at most `m` form a finite set, and with them the classes of the objects of the
slices with `|Z(v[E])| ≤ m`, since the mass of such an object is `|Z(v[E])|`. In particular the
central charges of the nonzero objects of the slices are bounded away from zero.

## Main definitions

* `TauCeti.PreStabilityCondition.realCharge σ`: the real-linear extension `Z_ℝ` of the central
  charge.
* `TauCeti.PreStabilityCondition.SupportProperty σ Q`: the support property of `σ` with respect to
  the quadratic form `Q`.
* `TauCeti.StabilityCondition v`: the stability conditions with respect to `v`.

## Main results

* `TauCeti.PreStabilityCondition.exists_supportProperty_iff_exists_norm_le`: the support property
  in its norm form.
* `TauCeti.PreStabilityCondition.supportProperty_comp_iff_injective`: for a nonnegative quadratic
  form `Q₀` on `ℂ`, such as `z ↦ |z|²`, the form `Q₀ ∘ Z_ℝ` gives the support property exactly when
  `Z_ℝ` is injective.
* `TauCeti.StabilityCondition.finite_image_setOf_mass_le`: bounded mass, the classes of the
  objects of mass at most `m` form a finite set.
* `TauCeti.StabilityCondition.finite_image_setOf_mem_norm_Z_le`: the classes of the objects of
  the slices with `|Z(v[E])| ≤ m` form a finite set.
* `TauCeti.StabilityCondition.exists_pos_le_norm_Z`: the central charges of the nonzero objects
  of the slices are bounded away from zero.

## References

* A. Bayer, E. Macrì, P. Stellari, *The space of stability conditions on abelian threefolds, and
  on some Calabi–Yau threefolds*, Invent. Math. 206 (2016), Appendix A, Definitions A.2 and A.3 and
  Lemma A.4.
* A. Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), Definitions 1.1 and 2.7.
* M. Kontsevich, Y. Soibelman, *Stability structures, motivic Donaldson–Thomas invariants and
  cluster transformations*, arXiv:0811.2435, §1.2.
* A. Bayer, M. Lahoz, E. Macrì, H. Nuer, A. Perry, P. Stellari, *Stability conditions in
  families*, Publ. Math. IHÉS 133 (2021), Remark 12.3: finitely many classes of bounded central
  charge.
* T. Bridgeland, *Stability conditions on K3 surfaces*, Duke Math. J. 141 (2008), Lemma 9.2:
  finitely many classes of bounded mass, for K3 surfaces.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, file `Finite.lean` of the folder
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Weak/Support/Predicate/`
  (MIT licence). Its `HasSupportProperty.finite_classes` is the counterpart of
  `TauCeti.StabilityCondition.finite_image_setOf_mem_norm_Z_le`, for a lattice given as a discrete
  range.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated
open scoped TensorProduct

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  {Λ : Type*} [AddCommGroup Λ]

namespace PreStabilityCondition

variable {v : TriangulatedK0.{w} C →+ Λ} (σ : PreStabilityCondition v)

/-- The real-linear extension `Z_ℝ : ℝ ⊗[ℤ] Λ →ₗ[ℝ] ℂ` of the central charge `Z : Λ →+ ℂ` of a
pre-stability condition. -/
noncomputable def realCharge : ℝ ⊗[ℤ] Λ →ₗ[ℝ] ℂ :=
  σ.Z.toIntLinearMap.liftBaseChange ℝ

theorem realCharge_def : σ.realCharge = σ.Z.toIntLinearMap.liftBaseChange ℝ := (rfl)

@[simp]
theorem realCharge_tmul (r : ℝ) (x : Λ) : σ.realCharge (r ⊗ₜ x) = r • σ.Z x := by
  simp [realCharge_def]

/-- The support property of a pre-stability condition `σ` with respect to a quadratic form `Q` on
`ℝ ⊗[ℤ] Λ` (Bayer–Macrì–Stellari, Definition A.3; Bayer, Definition 1.1): `Q` is negative definite
on the kernel of the real-linear extension `Z_ℝ` of the central charge, and `Q (1 ⊗ v[E]) ≥ 0` for
every object `E` of every slice of `σ`. -/
structure SupportProperty (Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ)) : Prop where
  /-- `Q` is negative definite on the kernel of the real-linear extension of the central charge. -/
  Z_mem_negDefKernelCharges : σ.Z ∈ negDefKernelCharges Q
  /-- `Q` is nonnegative at the class of every object of every slice. -/
  nonneg_of_mem {φ : ℝ} {E : C} (hE : σ.slicing.P φ E) :
    0 ≤ Q ((1 : ℝ) ⊗ₜ v (TriangulatedK0.of E))

variable {σ}

/-- The support property of `σ` with respect to `Q` in terms of `Z_ℝ = σ.realCharge`: `Q x < 0` for
every nonzero `x` with `Z_ℝ x = 0`, and `Q (1 ⊗ v[E]) ≥ 0` for every object `E` of every slice. -/
theorem supportProperty_iff {Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ)} :
    σ.SupportProperty Q ↔ (∀ x, σ.realCharge x = 0 → x ≠ 0 → Q x < 0) ∧
      ∀ {φ : ℝ} {E : C}, σ.slicing.P φ E → 0 ≤ Q ((1 : ℝ) ⊗ₜ v (TriangulatedK0.of E)) := by
  rw [realCharge_def, ← mem_negDefKernelCharges]
  exact ⟨fun h ↦ ⟨h.Z_mem_negDefKernelCharges, h.nonneg_of_mem⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- **The support property in its norm form** (Bayer–Macrì–Stellari, Definition A.2 and
Lemma A.4). Let `ℝ ⊗[ℤ] Λ` be finite-dimensional (`[FiniteDimensional ℝ (ℝ ⊗[ℤ] Λ)]`, which holds
for `Λ` finitely generated) and let `L` be an injective linear map from `ℝ ⊗[ℤ] Λ` into a normed
space, so that `x ↦ ‖L x‖` is a norm on `ℝ ⊗[ℤ] Λ`. Then `σ` has the support property
with respect to some quadratic form exactly when there is `K > 0` with
`‖L (1 ⊗ v[E])‖ ≤ K |Z(v[E])|` for every object `E` of every slice of `σ`. -/
theorem exists_supportProperty_iff_exists_norm_le [FiniteDimensional ℝ (ℝ ⊗[ℤ] Λ)] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {L : ℝ ⊗[ℤ] Λ →ₗ[ℝ] V} (hL : Function.Injective L) :
    (∃ Q, σ.SupportProperty Q) ↔ ∃ K, 0 < K ∧ ∀ {φ : ℝ} {E : C}, σ.slicing.P φ E →
      ‖L ((1 : ℝ) ⊗ₜ v (TriangulatedK0.of E))‖ ≤ K * ‖σ.Z (v (TriangulatedK0.of E))‖ := by
  -- Transport to the range of `L`, a finite-dimensional normed space.
  let e := LinearEquiv.ofInjective L hL
  let T := σ.realCharge ∘ₗ e.symm.toLinearMap
  have he (x : ℝ ⊗[ℤ] Λ) : ‖e x‖ = ‖L x‖ := by simp [e]
  have hT (x : ℝ ⊗[ℤ] Λ) : T (e x) = σ.realCharge x := by simp [T]
  have hT₁ (x : Λ) : T (e ((1 : ℝ) ⊗ₜ x)) = σ.Z x := by simp [hT]
  refine ⟨fun ⟨Q, hQ⟩ ↦ ?_, fun ⟨K, _, hK⟩ ↦ ?_⟩
  · obtain ⟨hneg, hnonneg⟩ := supportProperty_iff.1 hQ
    obtain ⟨K, hK, h⟩ := (Q.comp e.symm.toLinearMap).exists_norm_le_of_negDef_on_ker (T := T)
      fun y hy hy₀ ↦ by
        simpa using hneg (e.symm y) (by simpa [T] using hy) (by simpa using hy₀)
    refine ⟨K, hK, fun hE ↦ ?_⟩
    have := h (e ((1 : ℝ) ⊗ₜ _)) (by simpa using hnonneg hE)
    rwa [he, hT₁] at this
  · obtain ⟨Q, hQ, hQ'⟩ := T.exists_negDef_on_ker_nonneg_of_norm_le K
    refine ⟨Q.comp e.toLinearMap, supportProperty_iff.2
      ⟨fun x hx hx₀ ↦ by simpa using hQ (e x) (by rwa [hT]) (by simpa using hx₀), fun hE ↦ ?_⟩⟩
    simpa using hQ' (e _) (by rw [he, hT₁]; exact hK hE)

/-- For a quadratic form `Q₀ ≥ 0` on `ℂ`, such as `z ↦ |z|²`, a pre-stability condition has the
support property with respect to `Q₀ ∘ Z_ℝ`, for `Z_ℝ` the real-linear extension of its central
charge, exactly when `Z_ℝ` is injective. -/
theorem supportProperty_comp_iff_injective {Q₀ : QuadraticForm ℝ ℂ} (hQ₀ : ∀ z, 0 ≤ Q₀ z) :
    σ.SupportProperty (Q₀.comp σ.realCharge) ↔ Function.Injective σ.realCharge := by
  refine ⟨fun h ↦ (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_,
    fun h ↦ ⟨mem_negDefKernelCharges_of_injective _ (by rwa [realCharge_def] at h),
      fun _ ↦ by rw [QuadraticMap.comp_apply]; exact hQ₀ _⟩⟩
  by_contra hx₀
  simpa [hx] using (supportProperty_iff.1 h).1 x hx hx₀

end PreStabilityCondition

variable (v : TriangulatedK0.{w} C →+ Λ) in
/-- A stability condition with respect to the class map `v : K₀(C) →+ Λ` (Bayer, Definition 2.7):
a pre-stability condition with the support property with respect to some quadratic form on
`ℝ ⊗[ℤ] Λ`. -/
@[ext]
structure StabilityCondition extends PreStabilityCondition v where
  /-- The pre-stability condition has the support property with respect to some quadratic form. -/
  exists_supportProperty :
    ∃ Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ), toPreStabilityCondition.SupportProperty Q

namespace StabilityCondition

variable {v : TriangulatedK0.{w} C →+ Λ} (σ : StabilityCondition v) [Module.Finite ℤ Λ]

/-- **Bounded mass.** For a stability condition `σ` with `Λ` finitely generated and every real
`m`, the classes `v[E]` of the objects `E` with `σ.mass E ≤ m` form a finite set. -/
theorem finite_image_setOf_mass_le (m : ℝ) :
    ((fun E : C ↦ v (TriangulatedK0.of E)) '' {E | σ.mass E ≤ m}).Finite := by
  have : IsAddFG Λ := Module.Finite.iff_addGroup_fg.1 inferInstance
  -- Coordinates `e` in a basis give a norm on `ℝ ⊗[ℤ] Λ`, and `l x = e (1 ⊗ x)` extends to `e`.
  let e := (Module.finBasis ℝ (ℝ ⊗[ℤ] Λ)).equivFun
  let l := (LinearMap.liftBaseChangeEquiv ℝ).symm e.toLinearMap
  have he : Function.Injective e.toLinearMap := by
    rw [LinearEquiv.coe_toLinearMap]
    exact e.injective
  have hl : l.liftBaseChange ℝ = e.toLinearMap := by simp [l]
  obtain ⟨K, hK, h⟩ := (PreStabilityCondition.exists_supportProperty_iff_exists_norm_le
    (σ := σ.toPreStabilityCondition) he).1 σ.exists_supportProperty
  -- By the norm form, `‖l (v[E])‖ ≤ K · σ.mass E ≤ K m`.
  refine (l.finite_preimage_of_injective_liftBaseChange (by rwa [hl])
    (Metric.isBounded_closedBall (x := 0) (r := K * m))).subset ?_
  rintro _ ⟨E, hE, rfl⟩
  have := σ.norm_map_le_mul_mass l.toAddMonoidHom (fun hA ↦ by simpa [l] using h hA) E
  simpa using this.trans (mul_le_mul_of_nonneg_left hE hK.le)

/-- **Finiteness of the classes of semistable objects.** For a stability condition `σ` with `Λ`
finitely generated and every real `m`, the classes `v[E]` of the objects `E` of the slices with
`|Z(v[E])| ≤ m` form a finite set. -/
theorem finite_image_setOf_mem_norm_Z_le (m : ℝ) :
    ((fun E : C ↦ v (TriangulatedK0.of E)) ''
      {E | (∃ φ, σ.slicing.P φ E) ∧ ‖σ.Z (v (TriangulatedK0.of E))‖ ≤ m}).Finite :=
  (σ.finite_image_setOf_mass_le m).subset <| Set.image_mono fun _ ⟨⟨_, hE⟩, hm⟩ ↦
    (σ.mass_eq_norm_Z_of_mem hE).trans_le hm

/-- **The central charges of semistable objects are bounded away from zero.** For a stability
condition `σ` with `Λ` finitely generated, there is `c > 0` with `c ≤ |Z(v[E])|` for every nonzero
object `E` of every slice. -/
theorem exists_pos_le_norm_Z :
    ∃ c, 0 < c ∧ ∀ {φ : ℝ} {E : C}, σ.slicing.P φ E → ¬ IsZero E →
      c ≤ ‖σ.Z (v (TriangulatedK0.of E))‖ := by
  -- The classes of nonzero central charge in the finite set of classes with `|Z| ≤ 1`.
  let s := (fun E : C ↦ v (TriangulatedK0.of E)) ''
      {E | (∃ φ, σ.slicing.P φ E) ∧ ‖σ.Z (v (TriangulatedK0.of E))‖ ≤ 1} ∩ {x | σ.Z x ≠ 0}
  obtain ⟨c, hc, hcs⟩ : ∃ c, 0 < c ∧ ∀ x ∈ s, c ≤ ‖σ.Z x‖ := by
    rcases s.eq_empty_or_nonempty with hs | hs
    · exact ⟨1, one_pos, by simp [hs]⟩
    obtain ⟨x, hx, hmin⟩ := Set.exists_min_image s (‖σ.Z ·‖)
      ((σ.finite_image_setOf_mem_norm_Z_le 1).inter_of_left _) hs
    exact ⟨_, norm_pos_iff.2 hx.2, hmin⟩
  refine ⟨min 1 c, lt_min one_pos hc, fun {φ E} hE hE' ↦ ?_⟩
  by_cases h : ‖σ.Z (v (TriangulatedK0.of E))‖ ≤ 1
  · exact (min_le_right _ _).trans (hcs _ ⟨⟨_, ⟨⟨_, hE⟩, h⟩, rfl⟩, σ.Z_ne_zero_of_mem hE hE'⟩)
  · exact (min_le_left _ _).trans (le_of_not_ge h)

end StabilityCondition

end TauCeti
