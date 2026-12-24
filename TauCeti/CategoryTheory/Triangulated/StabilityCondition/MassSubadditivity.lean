/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.PreStability
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.CategoryTheory.GrothendieckGroup.Triangulated.Heart
import TauCeti.CategoryTheory.Triangulated.Slicing.TStructure
import TauCeti.Data.Fin.PartialProd

/-!
# The mass is subadditive on distinguished triangles

Let `σ` be a pre-stability condition on an essentially small triangulated category `C`. The mass
`m_σ(E)` of an object `E` is the sum of the `|Z(v[Aᵢ])|` over the Harder–Narasimhan factors `Aᵢ` of
`E`. This file proves that it satisfies the triangle inequality: `m_σ(E) ≤ m_σ(X) + m_σ(Y)` for a
distinguished triangle `X ⟶ E ⟶ Y ⟶ X⟦1⟧` (Ikeda, Proposition 3.3, at parameter `t = 0`). Hence
`m_σ(E)` is at most the sum of the masses `m_σ(Aᵢ)` of the factors of any filtration of `E` by
distinguished triangles, such as its Harder–Narasimhan filtration for another slicing.

## Main results

* `TauCeti.PreStabilityCondition.mass_le_add_of_distTriang`: the mass is subadditive on
  distinguished triangles.
* `TauCeti.PreStabilityCondition.mass_le_sum_mass_factor`: the mass of an object is at most the sum
  of the masses of the factors of a filtration.

## Implementation notes

For `θ : ℝ`, the private `PreStabilityCondition.height θ E`, written `h_θ(E)` in the docstrings, is
the imaginary part of `exp (-iπθ) · Z(v[H⁰_θ(E)])`, where `H⁰_θ` is the cohomology in degree zero of
the t-structure of the slicing at `θ`, whose heart is `P((θ, θ + 1])`.

* `h_θ(E) ≤ h_θ(X) + h_θ(Y)` for a distinguished triangle `X ⟶ E ⟶ Y ⟶ X⟦1⟧` (`height_le_add`).
* `h_θ(E)` is the sum of `|Z(v[Aᵢ])| · sin (π(φᵢ - θ))` over the Harder–Narasimhan factors `Aᵢ` of
  `E` whose phase `φᵢ` lies in `(θ, θ + 1]` (`height_eq_sum`).
* `∫ h_θ(E) dθ = (2/π) · m_σ(E)` (`integral_height`).

## References

* Akishi Ikeda, *Mass growth of objects and categorical entropy*, Nagoya Math. J. 244 (2021),
  Proposition 3.3; arXiv:1612.00995.
* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  the paragraph after Lemma 5.2, for the mass.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, folder
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Mass/Subadditivity/` (MIT licence),
  proves the same inequality by another method, with Harder–Narasimhan polygons.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated Triangulated Set MeasureTheory

universe w

namespace AbelianK0

variable {A : Type*} [Category* A] [Abelian A] [EssentiallySmall.{w} A]
  {G : Type*} [AddCommGroup G] [Preorder G] [IsOrderedAddMonoid G]

/-- An additive map out of abelian `K₀` which is nonnegative on the classes of objects is
subadditive on exact sequences `X₁ ⟶ X₂ ⟶ X₃`, where `X₁ ⟶ X₂` need not be a monomorphism nor
`X₂ ⟶ X₃` an epimorphism. -/
private theorem map_le_add_of_exact (f : AbelianK0.{w} A →+ G) (hf : ∀ X : A, 0 ≤ f (of X))
    {S : ShortComplex A} (hS : S.Exact) : f (of S.X₂) ≤ f (of S.X₁) + f (of S.X₃) := by
  have h₁ : f (of S.X₁) = f (of (kernel S.g)) + f (of (kernel S.f)) := by
    rw [← of_kernel_add_of_kernel_of_exact hS, map_add]
  have h₂ : f (of S.X₂) - f (of S.X₃) = f (of (kernel S.g)) - f (of (cokernel S.g)) := by
    simpa using congrArg f (of_sub_of_eq_of_kernel_sub_of_cokernel S.g)
  rw [← sub_le_iff_le_add, h₂, h₁]
  exact (sub_le_self _ (hf _)).trans (le_add_of_nonneg_right (hf _))

end AbelianK0

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

namespace Slicing

variable (s : Slicing C) {θ : ℝ} {E : C}

/-- An object whose phases are all at most `θ`, or all greater than `θ + 1`, has no cohomology in
degree zero for the heart `P((θ, θ + 1])`. -/
private lemma isZero_homologyZero_of_interval
    (hE : s.interval (Iic θ) E ∨ s.interval (Ioi (θ + 1)) E) :
    IsZero ((s.tStructure θ).homologyZero.obj E) := by
  refine IsZero.of_iso ?_ (((s.tStructure θ).homologyZero.isoShiftZero ℤ).app E).symm
  rcases hE with hE | hE
  · have := (s.isGE_tStructure_iff θ E 1).2 (by simpa using hE)
    exact (s.tStructure θ).isZero_homologyZero_shift_obj_of_isGE E 1 0 one_pos
  · have := (s.isLE_tStructure_iff θ E (-1)).2 (by simpa using hE)
    exact (s.tStructure θ).isZero_homologyZero_shift_obj_of_isLE E (-1) 0 neg_one_lt_zero

end Slicing

namespace PreStabilityCondition

variable [EssentiallySmall.{w} C] {Λ : Type*} [AddZero Λ]
  {v : TriangulatedK0.{w} C →+ Λ} (σ : PreStabilityCondition v) {E : C}

/-- The imaginary part of the central charge rotated by `exp (-iπθ)`, as an additive map on `K₀` of
the heart `P((θ, θ + 1])` of `σ.slicing.tStructure θ`. -/
private noncomputable def heartHeight (θ : ℝ) :
    AbelianK0.{w} (σ.slicing.tStructure θ).heart.FullSubcategory →+ ℝ :=
  Complex.imAddGroupHom.comp ((AddMonoidHom.mulRight
    (Complex.exp ((-(Real.pi * θ) : ℝ) * Complex.I))).comp
      ((σ.Z.comp v).comp (σ.slicing.tStructure θ).heartToTriangulatedK0))

private lemma heartHeight_of (θ : ℝ) (X : (σ.slicing.tStructure θ).heart.FullSubcategory) :
    σ.heartHeight θ (AbelianK0.of X) =
      (σ.Z (v (TriangulatedK0.of X.obj)) *
        Complex.exp ((-(Real.pi * θ) : ℝ) * Complex.I)).im := by
  simp [heartHeight, Complex.imAddGroupHom]

/-- The phases of an object of `P((θ, θ + 1])` minus `θ` lie in `(0, 1]`, so its rotated central
charge has nonnegative imaginary part. -/
private lemma heartHeight_nonneg (θ : ℝ)
    (X : (σ.slicing.tStructure θ).heart.FullSubcategory) :
    0 ≤ σ.heartHeight θ (AbelianK0.of X) := by
  have hX : σ.slicing.interval (Ioc θ (θ + 1)) X.obj := by simpa using X.property
  let F := σ.slicing.hnFiltration X.obj
  rw [heartHeight_of, σ.im_Z_mul_exp_eq_sum F]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) ?_
  obtain ⟨h₁, h₂⟩ := (σ.slicing.interval_iff_forall_phase_mem F).1 hX i
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])

/-- The number `h_θ(E)`: the imaginary part of the central charge, rotated by
`exp (-iπθ)`, of the cohomology of `E` in degree zero for the heart `P((θ, θ + 1])`. -/
private noncomputable def height (θ : ℝ) (E : C) : ℝ :=
  σ.heartHeight θ (AbelianK0.of ((σ.slicing.tStructure θ).homologyZero.obj E))

private lemma height_eq_zero {θ : ℝ} (h : IsZero ((σ.slicing.tStructure θ).homologyZero.obj E)) :
    σ.height θ E = 0 := by
  rw [height, AbelianK0.of_eq_zero_of_isZero h, map_zero]

private lemma height_congr (θ : ℝ) {E' : C} (e : E ≅ E') : σ.height θ E = σ.height θ E' := by
  rw [height, height,
    AbelianK0.of_congr ((σ.slicing.tStructure θ).homologyZero.mapIso e)]

/-- `h_θ` is subadditive on distinguished triangles, as `H⁰_θ` is a homological functor. -/
private lemma height_le_add (θ : ℝ) (T : Triangle C) (hT : T ∈ distTriang C) :
    σ.height θ T.obj₂ ≤ σ.height θ T.obj₁ + σ.height θ T.obj₃ :=
  AbelianK0.map_le_add_of_exact (σ.heartHeight θ) (σ.heartHeight_nonneg θ)
    ((σ.slicing.tStructure θ).homologyZero.map_distinguished_exact T hT)

/-- The function `sin (πu)` on `(0, 1]`, extended by zero: the value `h_θ(A) / |Z(v[A])|` for a
semistable object `A` of phase `θ + u`. -/
private noncomputable def weight : ℝ → ℝ := (Ioc 0 1).indicator fun u ↦ Real.sin (Real.pi * u)

/-- The value of `h_θ` on an object of a slice. -/
private lemma height_of_mem {θ φ : ℝ} {A : C} (hA : σ.slicing.P φ A) :
    σ.height θ A = ‖σ.Z (v (TriangulatedK0.of A))‖ * weight (φ - θ) := by
  have hw : φ - θ ∈ Ioc 0 1 ↔ φ ∈ Ioc θ (θ + 1) := by
    simp [add_comm θ 1]
  by_cases hφ : φ ∈ Ioc θ (θ + 1)
  · -- `A` lies in the heart, so it is its own zeroth cohomology.
    let X : (σ.slicing.tStructure θ).heart.FullSubcategory :=
      ⟨A, σ.slicing.P_le_heart_tStructure θ hφ _ hA⟩
    have e : (σ.slicing.tStructure θ).homologyZero.obj A ≅ X :=
      (σ.slicing.tStructure θ).heartιCompHomologyZeroIso.app X
    rw [height, AbelianK0.of_congr e, heartHeight_of]
    rw [σ.im_Z_mul_exp_of_mem hA, weight, indicator_of_mem (hw.2 hφ)]
  · -- Otherwise the zeroth cohomology of `A` vanishes.
    rw [weight, indicator_of_notMem (hw.not.2 hφ), mul_zero]
    exact σ.height_eq_zero (σ.slicing.isZero_homologyZero_of_interval ((le_or_gt φ θ).imp
      (fun h ↦ σ.slicing.P_le_interval (mem_Iic.2 h) _ hA)
      fun h ↦ σ.slicing.P_le_interval (mem_Ioi.2 (lt_of_not_ge fun h' ↦ hφ ⟨h, h'⟩)) _ hA))

/-- `h_θ` is additive on a distinguished triangle whose third object lies in `P(φ)` and whose first
object has all its phases above `φ`, such as a step of a Harder–Narasimhan filtration. -/
private lemma height_add {θ φ : ℝ} (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : σ.slicing.interval (Ioi φ) T.obj₁) (h₃ : σ.slicing.P φ T.obj₃) :
    σ.height θ T.obj₂ = σ.height θ T.obj₁ + σ.height θ T.obj₃ := by
  let t := σ.slicing.tStructure θ
  rcases le_or_gt φ (θ + 1) with hφ | hφ
  · -- `T.obj₃` is `≥ 0`, and it is `≥ 1` or `T.obj₁` is `≤ 0`, so that `H⁰` of the triangle is a
    -- short exact sequence.
    have : Mono (t.homologyZero.map T.mor₁) := t.mono_homologyZero_map_mor₁_of_isGE T hT
      ((σ.slicing.isGE_tStructure_iff θ _ 0).2 (σ.slicing.P_le_interval (by simpa using hφ) _ h₃))
    have : Epi (t.homologyZero.map T.mor₂) := by
      rcases le_or_gt φ θ with h | h
      · exact (σ.slicing.isZero_homologyZero_of_interval
          (.inl (σ.slicing.P_le_interval (mem_Iic.2 h) _ h₃))).epi _
      · exact t.epi_homologyZero_map_mor₂_of_isLE T hT ((σ.slicing.isLE_tStructure_iff θ _ 0).2
          (σ.slicing.interval_mono (by simpa using h.le) _ h₁))
    exact AbelianK0.map_of_shortExact (σ.heartHeight θ)
      { exact := t.homologyZero.map_distinguished_exact T hT, mono_f := ‹_›, epi_g := ‹_› }
  · -- All three objects have their phases above `θ + 1`.
    have h₁' := σ.slicing.interval_mono (Ioi_subset_Ioi hφ.le) _ h₁
    have h₃' := σ.slicing.P_le_interval (mem_Ioi.2 hφ) _ h₃
    have h {X : C} (hX : σ.slicing.interval (Ioi (θ + 1)) X) : σ.height θ X = 0 :=
      σ.height_eq_zero (σ.slicing.isZero_homologyZero_of_interval (.inr hX))
    rw [h h₁', h h₃', h (ObjectProperty.ext_of_isTriangulatedClosed₂ _ T hT h₁' h₃'), add_zero]

/-- `h_θ(E)` is the sum of the values of `h_θ` on the Harder–Narasimhan factors of `E`. -/
private lemma height_eq_sum (θ : ℝ) (F : HNFiltration σ.slicing.P E) :
    σ.height θ E = ∑ i, ‖σ.Z (v (TriangulatedK0.of (F.factor i)))‖ * weight (F.phase i - θ) := by
  suffices h : ∀ i, σ.height θ (F.obj i) = Fin.partialSum (fun j ↦ σ.height θ (F.factor j)) i by
    rw [← σ.height_congr θ F.isoTop, h, Fin.partialSum_last]
    exact Finset.sum_congr rfl fun i _ ↦ σ.height_of_mem (F.mem_factor i)
  intro i
  induction i using Fin.induction with
  | zero =>
    rw [Fin.partialSum_zero]
    exact σ.height_eq_zero (Functor.map_isZero _ F.isZero_obj_zero)
  | succ i ih =>
    obtain ⟨g, h, hT⟩ := F.exists_distTriang i
    rw [Fin.partialSum_succ, ← ih]
    exact σ.height_add _ hT (F.prop_obj_of_forall_factor _ _ fun j hj ↦
      σ.slicing.P_le_interval (mem_Ioi.2 (F.phase_strictAnti hj)) _ (F.mem_factor j))
      (F.mem_factor i)

private lemma integrable_weight : Integrable weight :=
  (Continuous.integrableOn_Ioc (by fun_prop)).integrable_indicator measurableSet_Ioc

private lemma integral_weight : ∫ u, weight u = 2 / Real.pi := by
  rw [weight, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.sin x) Real.pi_ne_zero,
    one_add_one_eq_two, div_eq_inv_mul]

private lemma integrable_height (E : C) : Integrable fun θ ↦ σ.height θ E := by
  simp_rw [σ.height_eq_sum _ (σ.slicing.hnFiltration E)]
  exact integrable_finsetSum _ fun i _ ↦ (integrable_weight.comp_sub_left _).const_mul _

/-- The integral of `h_θ(E)` over `θ` is `(2/π) · m_σ(E)`. -/
private lemma integral_height (E : C) : ∫ θ, σ.height θ E = σ.mass E * (2 / Real.pi) := by
  let F := σ.slicing.hnFiltration E
  simp_rw [σ.height_eq_sum _ F, σ.mass_eq_sum_factor F, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ ↦ (integrable_weight.comp_sub_left _).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_sub_left_eq_self weight, integral_weight]

/-- **The mass is subadditive on distinguished triangles** (Ikeda, Proposition 3.3, at `t = 0`):
`m_σ(E) ≤ m_σ(X) + m_σ(Y)` for a distinguished triangle `X ⟶ E ⟶ Y ⟶ X⟦1⟧`. -/
theorem mass_le_add_of_distTriang (T : Triangle C) (hT : T ∈ distTriang C) :
    σ.mass T.obj₂ ≤ σ.mass T.obj₁ + σ.mass T.obj₃ := by
  refine le_of_mul_le_mul_right ?_ (div_pos two_pos Real.pi_pos)
  rw [add_mul, ← integral_height, ← integral_height, ← integral_height,
    ← integral_add (σ.integrable_height _) (σ.integrable_height _)]
  exact integral_mono (σ.integrable_height _)
    ((σ.integrable_height _).add (σ.integrable_height _)) fun θ ↦ σ.height_le_add θ T hT

/-- The mass of an object is at most the sum of the masses of the factors of a filtration of it. The
filtration can be one for any family `P`, such as the Harder–Narasimhan filtration for the slicing
of another pre-stability condition. -/
theorem mass_le_sum_mass_factor {P : ℝ → ObjectProperty C} (F : HNFiltration P E) :
    σ.mass E ≤ ∑ i, σ.mass (F.factor i) := by
  suffices h : ∀ i, σ.mass (F.obj i) ≤ Fin.partialSum (fun j ↦ σ.mass (F.factor j)) i by
    rw [← σ.mass_congr F.isoTop, ← Fin.partialSum_last]
    exact h _
  intro i
  induction i using Fin.induction with
  | zero => simp [F.isZero_obj_zero]
  | succ i ih =>
    obtain ⟨g, h, hT⟩ := F.exists_distTriang i
    rw [Fin.partialSum_succ]
    have := σ.mass_le_add_of_distTriang _ hT
    exact this.trans (add_le_add_left ih _)

end PreStabilityCondition

end TauCeti
