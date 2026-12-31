/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Null.Hypersurface
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.InducedForm
public import TauCeti.LinearAlgebra.BilinearMap.QuotKer
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# The screen space of a null hypersurface

Let `g` be a nondegenerate metric of any signature `(p, q)` on `M` and let `F : S → M` be a map from
a manifold `S`. The induced form `F^* g` on `T_y S`, `(v, w) ↦ g(dF v, dF w)`
(`TauCeti.Manifold.ContMDiffNondegenerateMetric.inducedForm`), descends to a nondegenerate form on
the quotient of `T_y S` by its radical.

When `F` is a null hypersurface the radical is the line spanned by the tangent vector `x` with
`dF x = L y`, for any null normal `L`. The quotient `T_y S / ℝ L` is the *screen space* of the null
hypersurface at `y`. It has dimension `dim S - 1`, and the *screen form* on it has inertia
indices `(p - 1, q - 1)`. For a Lorentzian metric the screen form is positive definite.

Since the quotient is by the radical, the screen space does not depend on the choice of a null
normal, and it needs no choice of a complement of the null line.

## Main definitions

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `ScreenSpace`: the quotient of a tangent space of the source by the radical of the induced form.
* `screenForm`: the nondegenerate form induced on the screen space.

## Main results

* `IsNormalOn.ker_inducedForm_eq_span`: the radical of the induced form of a null hypersurface is
  the null line.
* `IsNullHypersurface.isContMDiffDistribution_ker_inducedForm`: the null lines form a `C^n` line
  field, for a `C^(n+1)` null hypersurface.
* `IsNullHypersurface.finrank_screenSpace_add_one` and
  `IsNullHypersurface.sigPos_sigNeg_screenForm`: the dimension of the screen space and the
  indices `(p - 1, q - 1)` of the screen form.
* `TauCeti.Manifold.LorentzianMetric.posDef_screenForm`: the screen form of a null hypersurface of a
  Lorentzian metric is positive definite.

## References

* G. J. Galloway, *Null geometry and the Einstein equations*, 2004, §3, pp. 5–6.
-/

public section

noncomputable section

open Function Module QuadraticMap Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] {k : ℕ∞ω}

namespace ContMDiffNondegenerateMetric

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (F : S → M) (y : S)

/-! ### The screen space and the screen form -/

variable (J) in
/-- The **screen space** of a map `F : S → M` at `y`: the quotient of `T_y S` by the radical of the
induced form. For a null hypersurface with null normal `L` this is `T_y S / ℝ L`, see
`IsNormalOn.ker_inducedForm_eq_span`. -/
abbrev ScreenSpace : Type _ := TangentSpace J y ⧸ LinearMap.ker (g.inducedForm J F y)

variable (J) in
/-- The **screen form** of a map `F : S → M` at `y`: the form that `g` induces on the screen space,
`(v, w) ↦ g(dF v, dF w)` on representatives. -/
def screenForm : LinearMap.BilinForm ℝ (g.ScreenSpace J F y) :=
  (g.isSymm_inducedForm F y).isRefl.liftQ₂ _ (LinearMap.ker (g.inducedForm J F y)) le_rfl

@[simp]
theorem screenForm_mk_mk (v w : TangentSpace J y) :
    g.screenForm J F y (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) =
      g (F y) (mfderiv J I F y v) (mfderiv J I F y w) := by
  simp [screenForm]

/-- The screen form is symmetric. -/
theorem isSymm_screenForm : (g.screenForm J F y).IsSymm :=
  ⟨fun v w ↦ by
    induction v using Submodule.Quotient.induction_on with | H v => ?_
    induction w using Submodule.Quotient.induction_on with | H w => ?_
    simp [g.apply_comm (F y) (mfderiv J I F y v)]⟩

/-- The screen form is nondegenerate, for every map `F`. -/
theorem nondegenerate_screenForm : (g.screenForm J F y).Nondegenerate :=
  (g.isSymm_screenForm F y).isRefl.nondegenerate_iff_separatingLeft.mpr
    (g.isSymm_inducedForm F y).isRefl.separatingLeft_liftQ₂_ker

variable {g F y}

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- **The radical is the null line.** For a null normal `L` of a null hypersurface and the tangent
vector `x` with `dF x = L y`, the radical of the induced form at `y` is `ℝ x`. -/
theorem IsNormalOn.ker_inducedForm_eq_span {L : (y : S) → TangentSpace I (F y)} {s : Set S}
    (hL : g.IsNormalOn J F L s) (hF : g.IsNullHypersurface J F) (hy : y ∈ s)
    {x : TangentSpace J y} (hx : mfderiv J I F y x = L y) :
    LinearMap.ker (g.inducedForm J F y) = Submodule.span ℝ {x} := by
  have hinj := hF.isImmersion.mfderiv_injective one_ne_zero y
  ext v
  have h : v ∈ LinearMap.ker (g.inducedForm J F y) ↔
      mfderiv J I F y v ∈ (g (F y)).toBilinForm.orthogonal (mfderiv J I F y).range := by
    rw [mem_ker_inducedForm_iff, LinearMap.BilinForm.mem_orthogonal_iff]
    refine ⟨?_, fun h w ↦ (g.apply_comm _ _ _).trans (h _ ⟨w, rfl⟩)⟩
    rintro h _ ⟨w, rfl⟩
    exact (g.apply_comm _ _ _).trans (h w)
  rw [h, hL.orthogonal_eq_span hinj hF.finrank_add_one hy, Submodule.mem_span_singleton,
    Submodule.mem_span_singleton]
  exact exists_congr fun c ↦ by rw [← hx, ← map_smul, hinj.eq_iff]

namespace IsNullHypersurface

variable (hF : g.IsNullHypersurface J F)
include hF

/-- The radical of the induced form of a null hypersurface is a line. -/
theorem finrank_ker_inducedForm (y : S) :
    finrank ℝ (LinearMap.ker (g.inducedForm J F y)) = 1 := by
  obtain ⟨U, -, hyU, L, hL⟩ :=
    hF.isImmersion.exists_isNormalOn (g := g) hF.finrank_add_one y
  obtain ⟨X, hX⟩ := hL.exists_mfderiv_eq hF
  rw [hL.ker_inducedForm_eq_span hF hyU (hX y hyU)]
  refine finrank_span_singleton fun h ↦ hL.ne_zero y hyU ?_
  rw [← hX y hyU, h, map_zero]

/-- The screen space of a null hypersurface `S` has dimension `dim S - 1`. -/
theorem finrank_screenSpace_add_one (y : S) :
    finrank ℝ (g.ScreenSpace J F y) + 1 = finrank ℝ E' := by
  have := hF.isImmersion.finiteDimensional_tangentSpace y one_ne_zero
  rw [← hF.finrank_ker_inducedForm y, Submodule.finrank_quotient_add_finrank]
  exact finrank_tangentSpace y

/-- The model space of a null hypersurface which has a point is finite-dimensional. -/
theorem finiteDimensional_model (y : S) : FiniteDimensional ℝ E' :=
  .of_finrank_pos (hF.finrank_screenSpace_add_one y ▸ Nat.succ_pos _)

omit [FiniteDimensional ℝ E] in
/-- The null lines of a null hypersurface of class `C^(n+1)`, for a metric of class `C^k` with
`n ≤ k`, form a `C^n` line field. -/
theorem isContMDiffDistribution_ker_inducedForm {n : ℕ∞ω} [IsManifold J (n + 1) S]
    (hF1 : ContMDiff J I (n + 1) F) (hnk : n ≤ k) :
    letI : IsManifold J 1 S := .of_le (n := n + 1) le_add_self
    IsContMDiffDistribution J n 1 fun y ↦ LinearMap.ker (g.inducedForm J F y) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (hF.finrank_add_one ▸ Nat.succ_pos _)
  have : IsManifold J 1 S := .of_le (n := n + 1) le_add_self
  refine isContMDiffDistribution_iff.mpr fun y ↦ ?_
  have := hF.finiteDimensional_model y
  exact isContMDiffDistribution_iff.mp
    (g.isContMDiffDistribution_ker_inducedForm hF1 hnk hF.finrank_ker_inducedForm) y

/-- **The signature of the screen form.** For a metric of signature `(p, q)`, the screen form of a
null hypersurface has inertia indices `(p - 1, q - 1)`. -/
theorem sigPos_sigNeg_screenForm (y : S) :
    sigPos (g.screenForm J F y).toQuadraticMap = (g.signature (F y)).1 - 1 ∧
      sigNeg (g.screenForm J F y).toQuadraticMap = (g.signature (F y)).2 - 1 := by
  have := hF.isImmersion.finiteDimensional_tangentSpace y one_ne_zero
  -- The screen form and the restriction to the tangent image both pull back to the induced form.
  have h1 : (g.screenForm J F y).toQuadraticMap.comp (LinearMap.ker (g.inducedForm J F y)).mkQ =
      ((g (F y)).toBilinForm.restrict (mfderiv J I F y).range).toQuadraticMap.comp
        (mfderiv J I F y).toLinearMap.rangeRestrict := by
    ext v
    simp [LinearMap.BilinMap.toQuadraticMap_apply]
  have h2 := hF.sigPos_sigNeg_restrict y
  rw [← QuadraticForm.sigPos_comp_of_surjective _ (Submodule.mkQ_surjective _),
    ← QuadraticForm.sigNeg_comp_of_surjective _ (Submodule.mkQ_surjective _), h1,
    QuadraticForm.sigPos_comp_of_surjective _ (LinearMap.surjective_rangeRestrict _),
    QuadraticForm.sigNeg_comp_of_surjective _ (LinearMap.surjective_rangeRestrict _)]
  exact h2

end IsNullHypersurface

end FiniteDimensional

end ContMDiffNondegenerateMetric

namespace LorentzianMetric

variable [FiniteDimensional ℝ E] {g : LorentzianMetric I M k} {F : S → M}

/-- **The screen form of a null hypersurface of a Lorentzian metric is positive definite.** -/
theorem posDef_screenForm (hF : g.val.IsNullHypersurface J F) (y : S) :
    (g.val.screenForm J F y).toQuadraticMap.PosDef := by
  have := hF.isImmersion.finiteDimensional_tangentSpace y one_ne_zero
  refine (LinearMap.BilinForm.posDef_toQuadraticMap_iff_finrank_ker_eq_zero_and_sigNeg_eq_zero
    _ (g.val.isSymm_screenForm F y)).mpr ⟨?_, ?_⟩
  · rw [LinearMap.separatingLeft_iff_ker_eq_bot.mp (g.val.nondegenerate_screenForm F y).1,
      finrank_bot]
  · rw [(hF.sigPos_sigNeg_screenForm y).2, g.signature_val, Nat.sub_self]

end LorentzianMetric

end TauCeti.Manifold
