/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.Basic
public import TauCeti.CategoryTheory.Triangulated.Slicing.TStructure
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.SupportProperty
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.GrothendieckGroup.Triangulated.Heart
import TauCeti.CategoryTheory.Triangulated.Slicing.GrothendieckGroup
import TauCeti.CategoryTheory.Triangulated.Slicing.TorsionPair

/-!
# The mass of a subobject in the heart of a stability condition

Let `σ = (Z, P)` be a pre-stability condition on a triangulated category, with heart `P((0, 1])`. A
subobject `X` of an object `Y` of the heart can have larger mass than `Y`, but its mass is bounded
in terms of its central charge and the mass of `Y`: `m(X) ≤ Re Z(X) + 3 m(Y)`. This is a weak form
of a lemma of Bayer, which bounds `m(X) - Re Z(X)` by `m(Y) - Re Z(Y)`, at most `2 m(Y)`.

For a stability condition with a finitely generated class group `Λ`, the objects of mass below a
given bound have only finitely many classes in `Λ`. So the subobjects `X` of a fixed `Y` with
`Re Z(X)` below a given bound have only finitely many classes, and the same holds for `Re Z + d`
when `d : Λ →+ ℝ` is bounded below by `-c |Z|` on the semistable objects of the heart, for some
`c < 1`. In Bayer's proof of the deformation theorem this gives the Harder–Narasimhan filtrations
for the central charge `Z + d`.

## The argument

Every `E` in the heart has a subobject `E'`, the step of its Harder–Narasimhan filtration made of
the factors of phase above `1/2`, with `E' ∈ P((1/2, 1])` and `E / E' ∈ P((0, 1/2])`. The factors of
phase above `1/2` are those whose charge `z` has `Re z < 0`. Summing `|z| ≤ |Re z| + Im z` over all
the factors gives `m(E) ≤ Re Z(E) + Im Z(E) - 2 Re Z(E')`, and summing `-Re z ≤ |z|` over those of
`E'` gives `-Re Z(E') ≤ m(E)`.

For `X ⊆ Y`, there is no nonzero map from `X'` to `Y / Y'`, so `X' ⊆ Y'`. The quotient `Y' / X'` of
`Y'` has phases above `1/2` too, so `-Re Z(X') ≤ -Re Z(Y') ≤ m(Y)`. Also
`Im Z(X) ≤ Im Z(Y) ≤ m(Y)`. Together, `m(X) ≤ Re Z(X) + m(Y) + 2 m(Y)`.

## Main results

* `TauCeti.PreStabilityCondition.mass_le_re_Z_add_three_mul_mass`: `m(X) ≤ Re Z(X) + 3 m(Y)` for a
  monomorphism `X ⟶ Y` of the heart `P((0, 1])`.
* `TauCeti.StabilityCondition.finite_setOf_exists_subobject_re_Z_add_le`: the classes of the
  subobjects `X` of `Y` in the heart with `Re Z(X) + d(X) ≤ M` form a finite set, for
  `d : Λ →+ ℝ` with `-d ≤ c |Z|` on the semistable objects of the heart, where `c < 1`.

## References

* Arend Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), Lemmas 5.5 and 5.6.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated Triangulated Set

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable [EssentiallySmall.{w} C]

namespace PreStabilityCondition

variable {Λ : Type*} [AddZero Λ] {v : TriangulatedK0.{w} C →+ Λ} (σ : PreStabilityCondition v)

/-- For the central charge `z` of an object of a slice `P(φ)` of the heart, `|z| ≤ |Re z| + Im z`,
where `Re z ≤ 0` for `φ > 1/2` and `Re z ≥ 0` for `φ ≤ 1/2`. -/
private theorem norm_Z_le_of_mem {φ : ℝ} {A : C} (hφ : φ ∈ Ioc 0 1) (hA : σ.slicing.P φ A) :
    ‖σ.Z (v (TriangulatedK0.of A))‖ ≤
      (σ.Z (v (TriangulatedK0.of A))).re + (σ.Z (v (TriangulatedK0.of A))).im -
        2 * if 1 / 2 < φ then (σ.Z (v (TriangulatedK0.of A))).re else 0 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_nonneg (σ.im_Z_nonneg_of_interval_Icc
    (σ.slicing.P_le_interval (Ioc_subset_Icc_self hφ) _ hA))]
  split_ifs with h
  · rw [abs_of_nonpos (σ.re_Z_nonpos_of_interval_Icc
      (σ.slicing.P_le_interval (I := Icc (1 / 2) (3 / 2)) ⟨h.le, by linarith [hφ.2]⟩ _ hA))]
    linarith
  · have hφ' : φ ∈ Icc (-(1 / 2)) (1 / 2) := ⟨by linarith [hφ.1], not_lt.1 h⟩
    simp [abs_of_nonneg (σ.re_Z_nonneg_of_interval_Icc (σ.slicing.P_le_interval hφ' _ hA))]

variable [IsTriangulated C]

/-- Every object `E` of the heart `P((0, 1])` has a subobject `A` in the heart, the part of phases
above `1/2`, with `A ∈ P((1/2, 1])` and `E / A ∈ P((0, 1/2])`. It satisfies `-Re Z(A) ≤ m(E)` and
`m(E) ≤ Re Z(E) + Im Z(E) - 2 Re Z(A)`. -/
private theorem exists_shortExact_interval_Ioc
    (E : (σ.slicing.tStructure 0).heart.FullSubcategory) :
    ∃ (A B : (σ.slicing.tStructure 0).heart.FullSubcategory) (i : A ⟶ E) (p : E ⟶ B)
      (w : i ≫ p = 0), (ShortComplex.mk i p w).ShortExact ∧
      σ.slicing.interval (Ioc (1 / 2) 1) A.obj ∧ σ.slicing.interval (Ioc 0 (1 / 2)) B.obj ∧
      -(σ.Z (v (TriangulatedK0.of A.obj))).re ≤ σ.mass E.obj ∧
      σ.mass E.obj ≤ (σ.Z (v (TriangulatedK0.of E.obj))).re +
        (σ.Z (v (TriangulatedK0.of E.obj))).im - 2 * (σ.Z (v (TriangulatedK0.of A.obj))).re := by
  let t := σ.slicing.tStructure 0
  let := t.hasHeartFullSubcategory
  obtain ⟨F, hF⟩ := σ.slicing.interval_iff.1 (σ.slicing.interval_Ioc_obj E)
  rw [zero_add] at hF
  obtain ⟨k, hk⟩ := F.exists_castSucc_lt_iff_lt_phase (1 / 2)
  obtain ⟨_, B, i, p, δ, hT, ⟨⟩, hB⟩ := F.extensionProduct_singleton_obj k
    (σ.slicing.interval (Ioc 0 (1 / 2))) fun i hi ↦ σ.slicing.P_le_interval (I := Ioc 0 (1 / 2))
      ⟨(hF i).1, not_lt.1 ((hk i).not.1 hi.not_gt)⟩ _ (F.mem_factor i)
  have hA : σ.slicing.interval (Ioc (1 / 2) 1) (F.obj k) :=
    F.prop_obj_of_forall_factor _ k fun j hj ↦
      σ.slicing.P_le_interval (I := Ioc (1 / 2) 1) ⟨(hk j).1 hj, (hF j).2⟩ _ (F.mem_factor j)
  have hheart {I : Set ℝ} (hI : I ⊆ Ioc 0 1) {X : C} (hX : σ.slicing.interval I X) : t.heart X := by
    rw [Slicing.heart_tStructure, zero_add]
    exact σ.slicing.interval_mono hI _ hX
  let A' : t.heart.FullSubcategory := ⟨F.obj k, hheart (Ioc_subset_Ioc_left (by norm_num)) hA⟩
  let B' : t.heart.FullSubcategory := ⟨B, hheart (Ioc_subset_Ioc_right (by norm_num)) hB⟩
  let i' : A' ⟶ E := ⟨i⟩
  let p' : E ⟶ B' := ⟨p⟩
  have w : i' ≫ p' = 0 := ObjectProperty.hom_ext _
    (by simpa [i', p'] using comp_distTriang_mor_zero₁₂ _ hT)
  have hZA : (σ.Z (v (TriangulatedK0.of (F.obj k)))).re = ∑ j,
      if 1 / 2 < F.phase j then (σ.Z (v (TriangulatedK0.of (F.factor j)))).re else 0 := by
    simp_rw [← hk, ← Finset.sum_filter]
    simpa [Fin.partialSum, List.sum_take_ofFn, Fin.lt_def] using
      congrArg (Complex.reAddGroupHom.comp (σ.Z.comp v)) (F.of_obj_eq_partialSum k)
  -- For the heart structure `hasHeartFullSubcategory`, `ιHeart` is `heart.ι` by definition, so `hT`
  -- is the required triangle.
  refine ⟨A', B', i', p', w, (t.shortExact_iff_exists_distTriang _).2 ⟨δ, hT⟩, hA, hB, ?_, ?_⟩
  · rw [hZA, σ.mass_eq_sum_factor F, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs
    · exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    · simp
  · rw [hZA, σ.mass_eq_sum_factor F, F.map_map_of_eq_sum_factor, Complex.re_sum, Complex.im_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ ↦ σ.norm_Z_le_of_mem (hF j) (F.mem_factor j)

/-- **The mass of a subobject.** For a monomorphism `X ⟶ Y` of the heart `P((0, 1])` of a
pre-stability condition with central charge `Z`, the mass of `X` is at most `Re Z(X) + 3 m(Y)`. This
is a weak form of Bayer, Lemma 5.5, which has `m(Y) - Re Z(Y)`, at most `2 m(Y)`, in place of
`3 m(Y)`. -/
theorem mass_le_re_Z_add_three_mul_mass {X Y : (σ.slicing.tStructure 0).heart.FullSubcategory}
    (f : X ⟶ Y) [Mono f] :
    σ.mass X.obj ≤ (σ.Z (v (TriangulatedK0.of X.obj))).re + 3 * σ.mass Y.obj := by
  let t := σ.slicing.tStructure 0
  let := t.hasHeartFullSubcategory
  have hK {D E : t.heart.FullSubcategory} (j : D ⟶ E) [Mono j] :
      σ.Z (v (TriangulatedK0.of E.obj)) =
        σ.Z (v (TriangulatedK0.of D.obj)) + σ.Z (v (TriangulatedK0.of (cokernel j).obj)) := by
    simpa using congrArg (σ.Z.comp v)
      (t.triangulatedK0_of_eq_add_of_shortExact (cokernelSequence_shortExact j))
  obtain ⟨A, _, i, _, _, hX, hA, _, _, hmX⟩ := σ.exists_shortExact_interval_Ioc X
  obtain ⟨A', B', i', p', _, hY, hA', hB', hmY, _⟩ := σ.exists_shortExact_interval_Ioc Y
  -- The objects of the heart with phases in `(1/2, 1]` are the torsion class of a torsion pair.
  have hT : Abelian.TorsionPair ((σ.slicing.interval (Ioc (1 / 2) 1)).inverseImage t.heart.ι)
      ((σ.slicing.interval (Ioc 0 (1 / 2))).inverseImage t.heart.ι) := by
    simpa only [zero_add] using σ.slicing.torsionPair_heart_tStructure 0 (1 / 2)
  have := hT.isTorsionClass
  -- `A ⟶ Y` factors through `A'`, by a monomorphism `g`.
  have h₀ : (i ≫ f) ≫ p' = 0 := hT.rightOrthogonal_eq.ge _ hB' _ hA
  have := hX.mono_f
  have := hY.mono_f
  let g : A ⟶ A' := hY.exact.lift (i ≫ f) h₀
  have hg : g ≫ i' = i ≫ f := hY.exact.lift_f _ _
  have : Mono g := mono_of_mono_fac hg
  -- The quotient `A' / A` has phases in `(1/2, 1]`, as a quotient of `A'`.
  have hQ : σ.slicing.interval (Ioc (1 / 2) 1) (cokernel g).obj :=
    ((σ.slicing.interval (Ioc (1 / 2) 1)).inverseImage t.heart.ι).prop_of_epi (cokernel.π g) hA'
  have hgZ := congrArg Complex.re (hK g)
  have hfZ := congrArg Complex.im (hK f)
  have hfQ := σ.im_Z_nonneg_of_interval_Icc (σ.slicing.interval_mono Ioc_subset_Icc_self _
    (by simpa using σ.slicing.interval_Ioc_obj (cokernel f)))
  have hYZ := (Complex.im_le_norm _).trans (σ.norm_Z_le_mass Y.obj)
  rw [Complex.add_re] at hgZ
  rw [Complex.add_im] at hfZ
  linarith [σ.re_Z_nonpos_of_interval_Icc (σ.slicing.interval_mono
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num))) _ hQ)]

end PreStabilityCondition

namespace StabilityCondition

variable [IsTriangulated C] {Λ : Type*} [AddCommGroup Λ] [Module.Finite ℤ Λ]
  {v : TriangulatedK0.{w} C →+ Λ} (σ : StabilityCondition v)

/-- **Finitely many classes of subobjects** (Bayer, Lemma 5.6). Let `σ` be a stability condition
with central charge `Z` and with `Λ` finitely generated, and let `d : Λ →+ ℝ` satisfy
`-d ≤ c |Z|` on the semistable objects of the heart `P((0, 1])`, for some `c < 1`. For every object
`Y` of the heart and every real `M`, the classes `v[X]` of the subobjects `X` of `Y` in the heart
with `Re Z(v[X]) + d(v[X]) ≤ M` form a finite set. -/
theorem finite_setOf_exists_subobject_re_Z_add_le (d : Λ →+ ℝ) {c : ℝ} (hc : c < 1)
    (hd : ∀ {φ : ℝ} {A : C}, φ ∈ Ioc 0 1 → σ.slicing.P φ A →
      -d (v (TriangulatedK0.of A)) ≤ c * ‖σ.Z (v (TriangulatedK0.of A))‖)
    (Y : (σ.slicing.tStructure 0).heart.FullSubcategory) (M : ℝ) :
    {x : Λ | (σ.Z x).re + d x ≤ M ∧ ∃ X : Subobject Y, v (TriangulatedK0.of
      (X : (σ.slicing.tStructure 0).heart.FullSubcategory).obj) = x}.Finite := by
  refine (σ.finite_image_setOf_mass_le ((M + 3 * σ.mass Y.obj) / (1 - c))).subset ?_
  rintro _ ⟨hM, X, rfl⟩
  refine ⟨_, ?_, rfl⟩
  have hX := σ.mass_le_re_Z_add_three_mul_mass X.arrow
  -- Sum `hd` over the Harder–Narasimhan factors of `X`, which have phases in `(0, 1]`.
  obtain ⟨F, hF⟩ := σ.slicing.interval_iff.1 (σ.slicing.interval_Ioc_obj
    (X : (σ.slicing.tStructure 0).heart.FullSubcategory))
  rw [zero_add] at hF
  have hdX := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hd (hF j) (F.mem_factor j)
  rw [Finset.sum_neg_distrib, ← F.map_map_of_eq_sum_factor, ← Finset.mul_sum,
    ← σ.mass_eq_sum_factor F] at hdX
  rw [mem_ofPred_eq, le_div_iff₀ (sub_pos.2 hc)]
  linarith

end StabilityCondition

end TauCeti
