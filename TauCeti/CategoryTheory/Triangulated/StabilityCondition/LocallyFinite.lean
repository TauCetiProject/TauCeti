/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.LocallyFinite
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.SupportProperty
import TauCeti.CategoryTheory.GrothendieckGroup.Triangulated.Heart
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms
import TauCeti.CategoryTheory.Triangulated.Slicing.SubobjectPhases

/-!
# Stability conditions are locally finite

Let `σ` be a pre-stability condition on a triangulated category, with slicing `P`, central charge
`Z` and class map `v`, and suppose that `|Z(v[A])| ≥ c` for every nonzero object `A` of every slice.
For `η ≤ 1/2` and a real `t`, consider the short exact sequences of the heart
`P((t - 1/2, t + 1/2])` with all terms in `P((t - η, t + η))`. The function
`E ↦ Re (exp (-iπt) · Z(v[E]))` is additive on them, and it is at least `cos (πη) · c` on the
nonzero objects of `P((t - η, t + η))`. So a chain `A₀ < A₁ < ⋯ < Aₙ` of subobjects of `E` in the
heart with all `Aᵢ` and `E / Aᵢ` in `P((t - η, t + η))` has length

`n ≤ Re (exp (-iπt) · Z(v[E])) / (cos (πη) · c)`

for `0 < η < 1/2` and `c > 0`. In particular the slicing of `σ` is locally finite
(`TauCeti.Slicing.IsLocallyFinite`), and every `η` with `0 < η < 1/2` works in the definition.
For a stability condition with `Λ` finitely generated such a `c > 0` exists
(`TauCeti.StabilityCondition.exists_pos_le_norm_Z`), as a consequence of the support property.

## Main results

* `TauCeti.PreStabilityCondition.length_mul_le_re_exp_mul_Z`: the bound on the length of a chain.
* `TauCeti.PreStabilityCondition.strictFiniteLength_of_forall_le_norm_Z`,
  `TauCeti.PreStabilityCondition.isLocallyFinite_of_forall_le_norm_Z`: for `|Z|` bounded below by
  some `c > 0` on the nonzero objects of the slices, the finite length condition for every
  `η < 1/2`, and local finiteness.
* `TauCeti.StabilityCondition.strictFiniteLength`, `TauCeti.StabilityCondition.isLocallyFinite`: the
  same for every stability condition with `Λ` finitely generated.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Definition 5.7.
* A. Bayer, M. Lahoz, E. Macrì, H. Nuer, A. Perry, P. Stellari, *Stability conditions in
  families*, Publ. Math. IHÉS 133 (2021), Remark 12.3: finite length of the slices from the
  support property.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, file `LocallyFinite.lean` of the folder
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Support/` (MIT licence). Its
  `isStrictFiniteLength_of_hasSupportProperty_of_radius_lt_half` also uses the real part of the
  rotated central charge; there the chain conditions come from the finiteness of the set of classes
  of the strict subobjects, here from the bound on the length of chains.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated Triangulated ObjectProperty Set

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [EssentiallySmall.{w} C]

namespace PreStabilityCondition

variable {Λ : Type*} [AddZero Λ] {v : TriangulatedK0.{w} C →+ Λ} (σ : PreStabilityCondition v)
  {c η t : ℝ}

/-- **The central charge bounds the length of a chain of strict subobjects.** Let `σ` be a
pre-stability condition with `|Z(v[A])| ≥ c` for every nonzero object `A` of every slice, and let
`η ≤ 1/2`. In the heart `P((t - 1/2, t + 1/2])`, a strictly increasing chain `A₀ < ⋯ < Aₙ` of
subobjects of `E` with all `Aᵢ` and `E / Aᵢ` in `P((t - η, t + η))` satisfies
`n · (cos (πη) · c) ≤ Re (exp (-iπt) · Z(v[E]))`. -/
theorem length_mul_le_re_exp_mul_Z
    (hc : ∀ {φ : ℝ} {A : C}, σ.slicing.P φ A → ¬ IsZero A →
      c ≤ ‖σ.Z (v (TriangulatedK0.of A))‖) (hη : η ≤ 1 / 2)
    {E : (σ.slicing.tStructure (t - 1 / 2)).heart.FullSubcategory}
    (p : LTSeries (((σ.slicing.interval (Ioo (t - η) (t + η))).inverseImage
      (σ.slicing.tStructure (t - 1 / 2)).heart.ι).strictSubobjects E)) :
    p.length * (Real.cos (Real.pi * η) * c) ≤
      (Complex.exp (((-(Real.pi * t) : ℝ) : ℂ) * Complex.I) *
        σ.Z (v (TriangulatedK0.of E.obj))).re := by
  let H := (σ.slicing.tStructure (t - 1 / 2)).heart
  let P := (σ.slicing.interval (Ioo (t - η) (t + η))).inverseImage H.ι
  have hP (Y : H.FullSubcategory) : P Y ↔ σ.slicing.interval (Ioo (t - η) (t + η)) Y.obj :=
    prop_inverseImage_iff _ _ _
  let r (Y : H.FullSubcategory) : ℝ := (Complex.exp (((-(Real.pi * t) : ℝ) : ℂ) * Complex.I) *
    σ.Z (v (TriangulatedK0.of Y.obj))).re
  have hr : P.IsAdditiveOn r := (P.isAdditiveOn_iff r).2 fun S hS _ _ _ ↦ by
    simp only [r, TStructure.triangulatedK0_of_eq_add_of_shortExact _ hS, map_add, mul_add,
      Complex.add_re]
  have hmass Y (hY : P Y) : Real.cos (Real.pi * η) * σ.mass Y.obj ≤ r Y :=
    -- The right side of the estimate is the value `r Y` of the local function `r`.
    σ.cos_mul_mass_le_re_exp_mul_Z (hη.trans (by norm_num))
      (σ.slicing.interval_mono Ioo_subset_Icc_self _ ((hP Y).1 hY))
  -- A nonzero object of `P((t - η, t + η))` exists only for `0 < η`.
  have hcos Y (hY : P Y) (hY' : ¬ IsZero Y.obj) : 0 ≤ Real.cos (Real.pi * η) := by
    have hη₀ := (σ.slicing.phiMinus_mem_and_phiPlus_mem hY' ((hP Y).1 hY)).1
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos, hη₀.1, hη₀.2, hη]
  have h₀ Y (hY : P Y) : 0 ≤ r Y := by
    by_cases hY' : IsZero Y.obj
    · simp [r, TriangulatedK0.of_eq_zero_of_isZero hY']
    · exact (mul_nonneg (hcos Y hY hY') (σ.mass_nonneg _)).trans (hmass Y hY)
  rw [← nsmul_eq_mul]
  refine hr.length_nsmul_le h₀ (fun Y hY hY' ↦ ?_) (prop_of_mem_strictSubobjects p.head.property)
    (fun A B h hA hB ↦ (hP _).2 <| σ.slicing.interval_cokernel_ofLE h
      ((hP _).1 (P.mem_strictSubobjects_iff.1 hB).1)
      ((hP _).1 (P.mem_strictSubobjects_iff.1 hA).2)) p
  -- `H.ι.obj Y` is `Y.obj` by definition (`ObjectProperty.ι_obj`).
  replace hY' : ¬ IsZero Y.obj := mt H.ι.isZero_of_isZero_obj hY'
  exact (mul_le_mul_of_nonneg_left (σ.le_mass_of_forall_le_norm_Z hc hY') (hcos Y hY hY')).trans
    (hmass Y hY)

/-- Let `σ` be a pre-stability condition with `|Z(v[A])| ≥ c > 0` for every nonzero object `A` of
every slice, and let `η < 1/2`. In the heart `P((t - 1/2, t + 1/2])`, every object has finite length
with respect to the short exact sequences with all terms in `P((t - η, t + η))`. -/
theorem strictFiniteLength_of_forall_le_norm_Z (hc₀ : 0 < c)
    (hc : ∀ {φ : ℝ} {A : C}, σ.slicing.P φ A → ¬ IsZero A →
      c ≤ ‖σ.Z (v (TriangulatedK0.of A))‖) (hη : η < 1 / 2)
    (E : (σ.slicing.tStructure (t - 1 / 2)).heart.FullSubcategory) :
    ((σ.slicing.interval (Ioo (t - η) (t + η))).inverseImage
      (σ.slicing.tStructure (t - 1 / 2)).heart.ι).strictFiniteLength E := by
  -- It is enough to treat `max η 0`, whose cosine is positive.
  have hη' : max η 0 < 1 / 2 := max_lt hη (by norm_num)
  refine Slicing.strictFiniteLength_interval_of_subset
    (Ioo_subset_Ioo (sub_le_sub_left (le_max_left η 0) t) (add_le_add_right (le_max_left η 0) t)) ?_
  have hcos : 0 < Real.cos (Real.pi * max η 0) * c := mul_pos (Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos, le_max_right η 0], by nlinarith [Real.pi_pos]⟩) hc₀
  exact strictFiniteLength_of_forall_length_le fun p ↦
    Nat.le_floor ((le_div_iff₀ hcos).2 (σ.length_mul_le_re_exp_mul_Z hc hη'.le p))

/-- A pre-stability condition with `|Z(v[A])| ≥ c > 0` for every nonzero object `A` of every slice
is locally finite. -/
theorem isLocallyFinite_of_forall_le_norm_Z (hc₀ : 0 < c)
    (hc : ∀ {φ : ℝ} {A : C}, σ.slicing.P φ A → ¬ IsZero A →
      c ≤ ‖σ.Z (v (TriangulatedK0.of A))‖) : σ.slicing.IsLocallyFinite :=
  Slicing.isLocallyFinite_iff.2 ⟨1 / 4, by norm_num, fun _ E _ ↦
    σ.strictFiniteLength_of_forall_le_norm_Z hc₀ hc (by norm_num) E⟩

end PreStabilityCondition

namespace StabilityCondition

variable {Λ : Type*} [AddCommGroup Λ] [Module.Finite ℤ Λ] {v : TriangulatedK0.{w} C →+ Λ}
  (σ : StabilityCondition v) {η t : ℝ}

/-- For a stability condition with `Λ` finitely generated and every `η < 1/2`, every object of the
heart `P((t - 1/2, t + 1/2])` has finite length with respect to the short exact sequences with all
terms in `P((t - η, t + η))`. -/
theorem strictFiniteLength (hη : η < 1 / 2)
    (E : (σ.slicing.tStructure (t - 1 / 2)).heart.FullSubcategory) :
    ((σ.slicing.interval (Ioo (t - η) (t + η))).inverseImage
      (σ.slicing.tStructure (t - 1 / 2)).heart.ι).strictFiniteLength E :=
  have ⟨_, hc₀, hc⟩ := σ.exists_pos_le_norm_Z
  σ.strictFiniteLength_of_forall_le_norm_Z hc₀ hc hη E

/-- **Every stability condition is locally finite**, for `Λ` finitely generated. -/
theorem isLocallyFinite : σ.slicing.IsLocallyFinite :=
  have ⟨_, hc₀, hc⟩ := σ.exists_pos_le_norm_Z
  σ.isLocallyFinite_of_forall_le_norm_Z hc₀ hc

end StabilityCondition

end TauCeti
