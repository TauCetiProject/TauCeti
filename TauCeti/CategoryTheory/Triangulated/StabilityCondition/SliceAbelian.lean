/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Abelian.Transfer
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Triangulated.Slicing.TStructure
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.PreStability
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Triangulated.Slicing.GrothendieckGroup

/-!
# The slices of a pre-stability condition are abelian

Let `σ` be a pre-stability condition on a triangulated category `C`, with slicing `P` and central
charge `Z`. For every `φ`, the heart `P((φ - 1, φ])` of the t-structure `σ.slicing.tStructure
(φ - 1)` is abelian, and `P(φ)` is its top slice. Bridgeland's Lemma 5.2 says that `P(φ)` is closed
under kernels and cokernels there, so that `P(φ)` is an abelian category.

More is true: `P(φ)` is a Serre class of the heart `P((φ - 1, φ])`, closed under subobjects,
quotients and extensions. Closure under quotients and extensions holds for every slicing
(`TauCeti.Slicing.isClosedUnderQuotients_inverseImage_heart_ι`). Closure under subobjects involves
the central charge: an object with phases in `(φ - 1, φ]` whose central charge lies on the real
line through `exp (iπφ)` lies in `P(φ)`, and in a short exact sequence `0 ⟶ A ⟶ E ⟶ B ⟶ 0` of the
heart with `E` and `B` in `P(φ)` the central charge `Z(v[A]) = Z(v[E]) - Z(v[B])` lies on that
line.

The abelian structure on `P(φ)` is that of its full subcategory of `C`, carried over from the
heart along the equivalence between `P(φ)` and its image in the heart. An abelian structure on a
category adds no data to its preadditive structure, so it does not depend on the heart used to
build it.

## Main results

* `TauCeti.PreStabilityCondition.Z_eq_norm_mul_exp_of_mem`: the central charge of an object of
  `P(φ)` is `|Z(v[E])| · exp (iπφ)`.
* `TauCeti.PreStabilityCondition.P_of_interval_Ioc_of_im_eq_zero`: an object with phases in
  `(φ - 1, φ]` and central charge on the real line through `exp (iπφ)` lies in `P(φ)`.
* `TauCeti.PreStabilityCondition.P_obj₁_of_distTriang`: in a distinguished triangle
  `A ⟶ E ⟶ B ⟶ A⟦1⟧` with `A` in `P((φ - 1, ∞))`, `E` in `P(φ)` and `B` in `P((-∞, φ])`, the
  object `A` lies in `P(φ)`.
* `TauCeti.PreStabilityCondition.isSerreClass_inverseImage_heart_ι`: `P(φ)` is a Serre class of
  the heart `P((φ - 1, φ])`, so it is closed under kernels and cokernels there.
* `TauCeti.PreStabilityCondition.instAbelianFullSubcategoryP`: **Bridgeland, Lemma 5.2**: the
  full subcategory `P(φ)` of `C` is abelian.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Lemma 5.2 and its proof.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, file `TopSlice.lean` of the folder
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Foundation/` (MIT licence). Its
  `charge_eq_real_mul_of_P` is followed by `TauCeti.PreStabilityCondition.Z_eq_norm_mul_exp_of_mem`,
  its `factor_term` by `TauCeti.PreStabilityCondition.im_exp_mul_Z_of_mem`, its
  `P_sub_of_mem_P_top` by `TauCeti.PreStabilityCondition.P_of_interval_Ioc_of_im_eq_zero` and
  `TauCeti.PreStabilityCondition.P_obj₁_of_distTriang`, and its `P_quotient_of_mem_P_top` by
  `TauCeti.Slicing.P_obj₃_of_distTriang`, which is proved here by the extension closure of
  `P([φ, ∞))` in place of the vanishing of morphisms.
-/

public section

namespace TauCeti.PreStabilityCondition

open CategoryTheory Limits Pretriangulated Triangulated ObjectProperty Set

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  {Λ : Type*} [AddZero Λ] {v : TriangulatedK0.{w} C →+ Λ} (σ : PreStabilityCondition v)
  {φ : ℝ} {E : C}

/-- The central charge of an object `E` of the slice `P(φ)` is `|Z(v[E])| · exp (iπφ)`, a zero
object included. -/
theorem Z_eq_norm_mul_exp_of_mem (hE : σ.slicing.P φ E) :
    σ.Z (v (TriangulatedK0.of E)) =
      ‖σ.Z (v (TriangulatedK0.of E))‖ * Complex.exp (((Real.pi * φ : ℝ) : ℂ) * Complex.I) := by
  by_cases hE' : IsZero E
  · simp [TriangulatedK0.of_eq_zero_of_isZero hE']
  obtain ⟨m, hm, h⟩ := σ.mem_ray φ E hE hE'
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hm.le]

/-- For an object `E` of the slice `P(ψ)`, the central charge `Z(v[E])` rotated by `exp (-iπφ)`
has imaginary part `|Z(v[E])| · sin (π(ψ - φ))`. -/
theorem im_exp_mul_Z_of_mem {ψ : ℝ} (hE : σ.slicing.P ψ E) :
    (Complex.exp (((-(Real.pi * φ) : ℝ) : ℂ) * Complex.I) * σ.Z (v (TriangulatedK0.of E))).im =
      ‖σ.Z (v (TriangulatedK0.of E))‖ * Real.sin (Real.pi * (ψ - φ)) := by
  have h : Complex.exp (((-(Real.pi * φ) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((Real.pi * ψ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((Real.pi * (ψ - φ) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  conv_lhs => rw [σ.Z_eq_norm_mul_exp_of_mem hE, mul_left_comm, h]
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- An object `E` with phases in `(φ - 1, φ]` whose central charge `Z(v[E])` lies on the real line
through `exp (iπφ)`, that is, has real rotation by `exp (-iπφ)`, lies in the slice `P(φ)`
(Bridgeland, proof of Lemma 5.2). -/
theorem P_of_interval_Ioc_of_im_eq_zero (hE : σ.slicing.interval (Ioc (φ - 1) φ) E)
    (h : (Complex.exp (((-(Real.pi * φ) : ℝ) : ℂ) * Complex.I) *
      σ.Z (v (TriangulatedK0.of E))).im = 0) :
    σ.slicing.P φ E := by
  let F := σ.slicing.hnFiltration E
  have hF := (σ.slicing.interval_iff_forall_phase_mem F).1 hE
  let u : ℂ := Complex.exp (((-(Real.pi * φ) : ℝ) : ℂ) * Complex.I)
  -- The angle `π(ψ - φ)` of each factor, of phase `ψ`, lies in `(-π, 0]`.
  have hθ (i : Fin F.n) :
      -Real.pi < Real.pi * (F.phase i - φ) ∧ Real.pi * (F.phase i - φ) ≤ 0 := by
    constructor <;> nlinarith [(hF i).1, (hF i).2, Real.pi_pos]
  -- Rotated by `u`, the central charge of each factor has nonpositive imaginary part.
  have hle (i : Fin F.n) : (u * σ.Z (v (TriangulatedK0.of (F.factor i)))).im ≤ 0 := by
    rw [σ.im_exp_mul_Z_of_mem (F.mem_factor i)]
    exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le (hθ i).2 (hθ i).1.le)
  -- They add up to the rotated central charge of `E`, whose imaginary part is zero.
  have hsum : ∑ i, (u * σ.Z (v (TriangulatedK0.of (F.factor i)))).im = 0 := by
    rw [← Complex.im_sum, ← Finset.mul_sum, ← F.map_map_of_eq_sum_factor]
    exact h
  rw [← σ.slicing.interval_singleton, σ.slicing.interval_iff_forall_phase_mem F]
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ hle i).1 hsum i (Finset.mem_univ i)
  rw [σ.im_exp_mul_Z_of_mem (F.mem_factor i)] at hi
  have hs := (mul_eq_zero.1 hi).resolve_left (norm_ne_zero_iff.2
    (σ.Z_ne_zero_of_mem (F.mem_factor i) (F.not_isZero_factor i)))
  have h0 := (Real.sin_eq_zero_iff_of_lt_of_lt (hθ i).1 ((hθ i).2.trans_lt Real.pi_pos)).1 hs
  exact mem_singleton_iff.2
    (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left Real.pi_ne_zero))

/-- In a distinguished triangle `A ⟶ E ⟶ B ⟶ A⟦1⟧` with the phases of `A` above `φ - 1`, `E` in
`P(φ)` and the phases of `B` at most `φ`, the object `A` lies in `P(φ)`. Thus a subobject, in the
heart `P((φ - 1, φ])`, of an object of `P(φ)` lies in `P(φ)` (Bridgeland, proof of Lemma 5.2). -/
theorem P_obj₁_of_distTriang (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : σ.slicing.interval (Ioi (φ - 1)) T.obj₁) (h₂ : σ.slicing.P φ T.obj₂)
    (h₃ : σ.slicing.interval (Iic φ) T.obj₃) : σ.slicing.P φ T.obj₁ := by
  -- `A` is an extension of `E` by `B⟦-1⟧`, so its phases are also at most `φ`.
  have h₁' : σ.slicing.interval (Ioc (φ - 1) φ) T.obj₁ := by
    rw [← Ioi_inter_Iic, Slicing.interval_inter]
    refine ⟨h₁, (σ.slicing.interval (Iic φ)).ext_of_isTriangulatedClosed₂ _
      (inv_rot_of_distTriang _ hT) ?_ (σ.slicing.P_le_interval self_mem_Iic _ h₂)⟩
    rw [Triangle.invRotate_obj₁, Slicing.interval_shift_iff]
    exact σ.slicing.interval_mono
      (fun x hx ↦ by simpa using (mem_Iic.1 hx).trans (le_add_of_nonneg_right zero_le_one)) _ h₃
  have h₃' := σ.slicing.P_obj₃_of_distTriang T hT (σ.slicing.interval_mono Ioi_subset_Ici_self _ h₁)
    (σ.slicing.P_le_interval self_mem_Ici _ h₂) h₃
  refine σ.P_of_interval_Ioc_of_im_eq_zero h₁' ?_
  -- The rotated central charges of `E` and `B` are real, and that of `E` is the sum of those of
  -- `A` and `B`.
  have hZ : σ.Z (v (TriangulatedK0.of T.obj₂)) =
      σ.Z (v (TriangulatedK0.of T.obj₁)) + σ.Z (v (TriangulatedK0.of T.obj₃)) := by
    rw [TriangulatedK0.of_distTriang hT, map_add, map_add]
  have hE := σ.im_exp_mul_Z_of_mem (φ := φ) h₂
  have hB := σ.im_exp_mul_Z_of_mem (φ := φ) h₃'
  simp only [sub_self, mul_zero, Real.sin_zero] at hE hB
  rwa [hZ, mul_add, Complex.add_im, hB, add_zero] at hE

variable [IsTriangulated C]

/-- The top slice `P(φ)` of the heart `P((φ - 1, φ])` of `σ.slicing.tStructure (φ - 1)` is closed
under subobjects there (Bridgeland, proof of Lemma 5.2). -/
instance isClosedUnderSubobjects_inverseImage_heart_ι (φ : ℝ) :
    ((σ.slicing.P φ).inverseImage (σ.slicing.tStructure (φ - 1)).heart.ι).IsClosedUnderSubobjects
    where
  prop_of_mono {X Y} f _ hY := by
    let := (σ.slicing.tStructure (φ - 1)).hasHeartFullSubcategory
    -- The short exact sequence `0 ⟶ X ⟶ Y ⟶ coker f ⟶ 0` of the heart is a distinguished
    -- triangle.
    obtain ⟨δ, hT⟩ := (σ.slicing.tStructure (φ - 1)).exists_distTriang_of_shortExact
      (TauCeti.cokernelSequence_shortExact f)
    have hX : σ.slicing.interval (Ioc (φ - 1) φ) X.obj := by simpa using X.property
    have hQ : σ.slicing.interval (Ioc (φ - 1) φ) (cokernel f).obj := by
      simpa using (cokernel f).property
    -- For the heart structure `hasHeartFullSubcategory`, `ιHeart` is `heart.ι` by definition, so
    -- the vertices of `hT` are `X.obj`, `Y.obj` and `(cokernel f).obj`.
    exact σ.P_obj₁_of_distTriang _ hT (σ.slicing.interval_mono Ioc_subset_Ioi_self _ hX) hY
      (σ.slicing.interval_mono Ioc_subset_Iic_self _ hQ)

/-- **Bridgeland, Lemma 5.2, in the heart.** The top slice `P(φ)` of the heart `P((φ - 1, φ])` of
`σ.slicing.tStructure (φ - 1)` is a Serre class there: it contains the zero objects and is closed
under subobjects, quotients and extensions. In particular it is closed under kernels and cokernels
in the heart. -/
instance isSerreClass_inverseImage_heart_ι (φ : ℝ) :
    ((σ.slicing.P φ).inverseImage (σ.slicing.tStructure (φ - 1)).heart.ι).IsSerreClass where

example (φ : ℝ) :
    ((σ.slicing.P φ).inverseImage (σ.slicing.tStructure (φ - 1)).heart.ι).IsClosedUnderKernels :=
  inferInstance

example (φ : ℝ) :
    ((σ.slicing.P φ).inverseImage (σ.slicing.tStructure (φ - 1)).heart.ι).IsClosedUnderCokernels :=
  inferInstance

/-- **Bridgeland, Lemma 5.2.** For a pre-stability condition `σ` on a triangulated category `C`,
each slice `P(φ)`, as a full subcategory of `C`, is an abelian category, with the preadditive
structure of a full subcategory of `C`. -/
noncomputable instance instAbelianFullSubcategoryP (φ : ℝ) :
    Abelian (σ.slicing.P φ).FullSubcategory :=
  have h : σ.slicing.P φ ≤ (σ.slicing.tStructure (φ - 1)).heart ⊓ σ.slicing.P φ :=
    le_inf (σ.slicing.P_le_heart_tStructure (φ - 1)
      (mem_Ioc.2 ⟨sub_one_lt φ, (sub_add_cancel φ 1).ge⟩)) le_rfl
  have := (isEquivalence_ιOfLE_iff h).2 (inf_le_right.trans (σ.slicing.P φ).le_isoClosure)
  abelianOfEquivalence (ιOfLE h ⋙
    ((σ.slicing.tStructure (φ - 1)).heart.iteratedFullSubcategoryEquivalence _).inverse)

-- The abelian structure on `P(φ)` extends its preadditive structure as a full subcategory of `C`.
example (φ : ℝ) :
    (instAbelianFullSubcategoryP σ φ).toPreadditive =
      (inferInstance : Preadditive (σ.slicing.P φ).FullSubcategory) := by
  with_reducible_and_instances rfl

end TauCeti.PreStabilityCondition
