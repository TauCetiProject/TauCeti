/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.Coorientation
public import TauCeti.LinearAlgebra.Orientation.Dual
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.VectorBundle.Orientation.Comap
import TauCeti.Topology.VectorBundle.Orientation.Dual

/-!
# Coorientations as orientations of the quotient line

Let `D` be a smooth hyperplane field on a manifold `M`, with quotient line bundle `L = TM ⧸ D`
(`TauCeti.IsContMDiffDistribution.quotientPrebundle`). For a contact structure this is the contact
line, in which the Levi form takes its values. A coorientation of `D` (`TauCeti.IsCoorientation`) is
a continuous choice of orientations of the annihilator lines `D⁰_x ⊆ T*_x M`. This file shows that
the coorientations of `D` are exactly the orientations of the line bundle `L`, that is, continuous
choices of a positive side of each hyperplane `D x`.

At a point, `D⁰_x` is the dual of the line `L_x = T_x M ⧸ D x`
(`TauCeti.CotangentBundle.annihilatorSpaceLinearEquivDualQuotient`), so an orientation of `L_x`
determines the dual orientation of `D⁰_x` (`Orientation.dual`): a covector is positive exactly when
it is positive on the positive vectors of `L_x`
(`TauCeti.IsContMDiffDistribution.orientation_eq_orientationQuotientEquivAnnihilator_iff`). This
is a bijection `TauCeti.IsContMDiffDistribution.orientationQuotientEquivAnnihilator` between the
orientations of `L_x` and those of `D⁰_x`. A family `o` of orientations of the fibres of `L` is an
orientation of the bundle `L` exactly when the corresponding orientations of `D⁰` form a
coorientation (`isCoorientation_orientationQuotientEquivAnnihilator_iff`, in the namespace
`TauCeti.IsContMDiffDistribution`), so every coorientation corresponds to exactly one
orientation of `L`
(`TauCeti.IsContMDiffDistribution.isCoorientation_iff_exists_vectorBundleOrientation_quotient`).
The proof transports orientations along the bundle isomorphism `D⁰ ≅ L*`
(`TauCeti.IsContMDiffDistribution.annihilatorDualQuotientDiffeomorph`) and compares orientations of
a line bundle with those of its dual (`TauCeti.VectorBundleOrientation.exists_coe_eq_iff_dual`).

A one-form `α` vanishing nowhere with kernel `D` descends to a nonzero functional on every `L_x`,
and defines the orientation of `L` in which this functional is positive
(`TauCeti.SmoothForm.quotientOrientation`,
`TauCeti.SmoothForm.orientation_eq_quotientOrientation_iff`): a vector `[v]` is positive exactly
when `α v > 0`. It is the orientation of `L` corresponding to the coorientation of `α`. Rescaling
`α` by `c` keeps this orientation where `c > 0` and reverses it where `c < 0`
(`TauCeti.SmoothForm.quotientOrientation_eq_iff_pos`,
`TauCeti.SmoothForm.quotientOrientation_eq_neg_iff_neg`). On a Hausdorff σ-compact manifold `D` is
the kernel of a global nowhere-zero one-form exactly when the line bundle `L` is orientable
(`exists_smoothForm_ker_eq_iff_nonempty_vectorBundleOrientation_quotient`, in the namespace
`TauCeti.IsContMDiffDistribution`).

## Main definitions

* `TauCeti.IsContMDiffDistribution.orientationQuotientEquivAnnihilator`: orientations of the
  quotient line `T_x M ⧸ D x` correspond to orientations of the annihilator line `D⁰_x`.
* `TauCeti.SmoothForm.quotientOrientation`: the orientation of `TM ⧸ D` in which a defining form
  is positive.

## Main results

* `TauCeti.IsContMDiffDistribution.isCoorientation_orientationQuotientEquivAnnihilator_iff`:
  fibre orientations of `TM ⧸ D` form an orientation of the bundle exactly when the corresponding
  orientations of `D⁰` form a coorientation.
* `TauCeti.IsContMDiffDistribution.isCoorientation_iff_exists_vectorBundleOrientation_quotient`:
  the coorientations of `D` are exactly the orientations of `TM ⧸ D`.
* `TauCeti.SmoothForm.exists_vectorBundleOrientation_quotientOrientation`: the orientation of
  `TM ⧸ D` defined by a defining form is an orientation of the bundle.
* `exists_smoothForm_ker_eq_iff_nonempty_vectorBundleOrientation_quotient`, in the namespace
  `TauCeti.IsContMDiffDistribution`: a hyperplane field is the kernel of a global nowhere-zero
  one-form exactly when its quotient line is orientable.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008, Section 1.1
  (coorientations of hyperplane fields).
-/

public section

noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {k : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)}

open CotangentBundle

namespace IsContMDiffDistribution

/-- The quotient `T_x M ⧸ D x` by a distribution of rank `k` on a manifold of dimension `k + r`
has dimension `r`. -/
theorem finrank_quotient [IsManifold I 1 M] {n : ℕ∞ω} {r : ℕ} (hD : IsContMDiffDistribution I n k D)
    (hr : k + r = finrank ℝ E) (x : M) : finrank ℝ (TangentSpace I x ⧸ D x) = r := by
  have := (D x).finrank_quotient_add_finrank
  -- The tangent space at `x` is the model space `E`.
  have hE : finrank ℝ (TangentSpace I x) = finrank ℝ E := rfl
  rw [hD.finrank_eq x, hE] at this
  omega

variable [IsManifold I ∞ M] (hD : IsContMDiffDistribution I ∞ k D) (hk : k + 1 = finrank ℝ E)

/-- **Orientations of the quotient line and of the annihilator line correspond.** An orientation
of the line `T_x M ⧸ D x` determines the dual orientation of the annihilator line `D⁰_x`, its dual:
the orientation in which a covector is positive when it is positive on the positive vectors of the
quotient (`TauCeti.IsContMDiffDistribution.orientation_eq_orientationQuotientEquivAnnihilator_iff`).
-/
def orientationQuotientEquivAnnihilator (x : M) :
    Orientation ℝ (TangentSpace I x ⧸ D x) (Fin 1) ≃
      Orientation ℝ (annihilatorSpace I D x) (Fin 1) :=
  (Orientation.dualEquiv (by rw [Fintype.card_fin, hD.finrank_quotient hk x])).trans
    (Orientation.map (Fin 1) (annihilatorSpaceLinearEquivDualQuotient I D x).symm)

/-- **The coorientation corresponding to an orientation of the quotient line.** A one-covector
basis `(β₀)` of `D⁰_x` has the orientation corresponding to that of a one-vector basis `(b₀)` of
`T_x M ⧸ D x` exactly when `β₀` takes a positive value on `b₀`. -/
theorem orientation_eq_orientationQuotientEquivAnnihilator_iff {x : M}
    (b : Basis (Fin 1) ℝ (TangentSpace I x ⧸ D x)) (β : Basis (Fin 1) ℝ (annihilatorSpace I D x)) :
    β.orientation = hD.orientationQuotientEquivAnnihilator hk x b.orientation ↔
      0 < annihilatorSpaceEquivDualQuotient I D x (β 0) (b 0) := by
  rw [orientationQuotientEquivAnnihilator, Equiv.trans_apply, ← Orientation.map_symm,
    Equiv.eq_symm_apply, ← β.orientation_map, Orientation.dualEquiv_apply,
    Basis.orientation_eq_dual_iff]
  simp

/-- The orientation of the annihilator line corresponding to the opposite orientation of the
quotient line is the opposite one. -/
@[simp]
theorem orientationQuotientEquivAnnihilator_neg (x : M)
    (o : Orientation ℝ (TangentSpace I x ⧸ D x) (Fin 1)) :
    hD.orientationQuotientEquivAnnihilator hk x (-o) =
      -hD.orientationQuotientEquivAnnihilator hk x o := by
  simp only [orientationQuotientEquivAnnihilator, Equiv.trans_apply, Orientation.dualEquiv_apply,
    Orientation.dual_neg, Orientation.map_neg]

/-- **Coorientations are orientations of the quotient line.** For a smooth hyperplane field `D`,
a family `o` of orientations of the lines `T_x M ⧸ D x` is an orientation of the line bundle
`TM ⧸ D` exactly when the corresponding orientations of the annihilator lines `D⁰_x` form a
coorientation of `D`. -/
theorem isCoorientation_orientationQuotientEquivAnnihilator_iff
    (o : Π x : M, Orientation ℝ (TangentSpace I x ⧸ D x) (Fin 1)) :
    haveI : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
    letI := (hD.quotientPrebundle hk).totalSpaceTopology
    letI := (hD.quotientPrebundle hk).toFiberBundle
    letI := (hD.quotientPrebundle hk).toVectorBundle
    IsCoorientation I D (fun x ↦ hD.orientationQuotientEquivAnnihilator hk x (o x)) ↔
      ∃ O : VectorBundleOrientation (Fin 1 → ℝ) (fun x ↦ TangentSpace I x ⧸ D x) (Fin 1),
        ⇑O = o := by
  have : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  let := (hD.quotientPrebundle hk).totalSpaceTopology
  let := (hD.quotientPrebundle hk).toFiberBundle
  let := (hD.quotientPrebundle hk).toVectorBundle
  let := hD.annihilatorFiberBundle hk
  let := hD.annihilatorVectorBundle hk
  have hι : Fintype.card (Fin 1) = finrank ℝ (Fin 1 → ℝ) := by simp
  let Φ := hD.annihilatorDualQuotientDiffeomorph hk
  let φ := annihilatorSpaceEquivDualQuotient I D
  -- The orientations of `(TM ⧸ D)*` corresponding to `o`, through `D⁰_x ≃ (T_x M ⧸ D x)*`.
  have hdual := VectorBundleOrientation.exists_coe_eq_iff_dual hι o
    (fun x ↦ Orientation.map (Fin 1) (φ x).toLinearEquiv
      (hD.orientationQuotientEquivAnnihilator hk x (o x))) fun x β β' hβ hβ' ↦ by
    have h := (hD.orientation_eq_orientationQuotientEquivAnnihilator_iff hk β
      (β'.map (φ x).symm.toLinearEquiv)).1 (by
        rw [Basis.orientation_map, hβ, hβ', ContinuousLinearEquiv.toLinearEquiv_symm,
          ← Orientation.map_symm, Equiv.symm_apply_apply])
    rwa [Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.apply_symm_apply] at h
  rw [IsCoorientation.iff_exists_vectorBundleOrientation, hdual]
  -- Transport orientations along the bundle isomorphism `D⁰ ≅ (TM ⧸ D)*` and its inverse.
  have hι' : Fintype.card (Fin 1) = finrank ℝ ((Fin 1 → ℝ) →L[ℝ] ℝ) := by
    rw [ContinuousLinearMap.dual_finrank_eq]
    simp
  have hφ : Continuous fun v : TotalSpace (Fin 1 → ℝ) (fun x ↦ annihilatorSpace I D x) ↦
      TotalSpace.mk' ((Fin 1 → ℝ) →L[ℝ] ℝ) (E := fun x ↦ TangentSpace I x ⧸ D x →L[ℝ] ℝ)
        (ContinuousMap.id M v.proj) (φ v.proj v.snd) :=
    Φ.continuous.congr fun v ↦ hD.annihilatorDualQuotientDiffeomorph_apply hk v
  have hφ' : Continuous fun v : TotalSpace ((Fin 1 → ℝ) →L[ℝ] ℝ)
      (fun x ↦ TangentSpace I x ⧸ D x →L[ℝ] ℝ) ↦
      TotalSpace.mk' (Fin 1 → ℝ) (E := fun x ↦ annihilatorSpace I D x)
        (ContinuousMap.id M v.proj) ((φ v.proj).symm v.snd) :=
    Φ.symm.continuous.congr fun v ↦ hD.annihilatorDualQuotientDiffeomorph_symm_apply hk v
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C.comap (g := ContinuousMap.id M) (φ := fun x ↦ (φ x).symm) hι' hφ',
      funext fun x ↦ (VectorBundleOrientation.comap_apply hι' C hφ' x).trans ?_⟩
    exact congrArg (Orientation.map (Fin 1) (φ x).toLinearEquiv) (congrFun hC x)
  · rintro ⟨O', hO'⟩
    refine ⟨O'.comap hι hφ, funext fun x ↦
      (VectorBundleOrientation.comap_apply hι O' hφ x).trans ?_⟩
    refine (congrArg (Orientation.map (Fin 1) (φ x).symm.toLinearEquiv) (congrFun hO' x)).trans ?_
    rw [ContinuousLinearEquiv.toLinearEquiv_symm, ← Orientation.map_symm]
    exact Equiv.symm_apply_apply _ _

/-- **The coorientations of a hyperplane field are the orientations of its quotient line.** A
family `c` of orientations of the annihilator lines of a smooth hyperplane field `D` is a
coorientation of `D` exactly when it corresponds to an orientation of the line bundle `TM ⧸ D`. That
orientation is unique, since `orientationQuotientEquivAnnihilator` is a bijection at every point. -/
theorem isCoorientation_iff_exists_vectorBundleOrientation_quotient
    (c : Π x : M, Orientation ℝ (annihilatorSpace I D x) (Fin 1)) :
    haveI : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
    letI := (hD.quotientPrebundle hk).totalSpaceTopology
    letI := (hD.quotientPrebundle hk).toFiberBundle
    letI := (hD.quotientPrebundle hk).toVectorBundle
    IsCoorientation I D c ↔
      ∃ O : VectorBundleOrientation (Fin 1 → ℝ) (fun x ↦ TangentSpace I x ⧸ D x) (Fin 1),
        ∀ x, hD.orientationQuotientEquivAnnihilator hk x (O x) = c x := by
  obtain ⟨o, rfl⟩ : ∃ o : Π x, Orientation ℝ (TangentSpace I x ⧸ D x) (Fin 1),
      c = fun x ↦ hD.orientationQuotientEquivAnnihilator hk x (o x) :=
    ⟨fun x ↦ (hD.orientationQuotientEquivAnnihilator hk x).symm (c x),
      funext fun x ↦ (Equiv.apply_symm_apply _ _).symm⟩
  rw [hD.isCoorientation_orientationQuotientEquivAnnihilator_iff hk]
  simp only [(Equiv.injective _).eq_iff, funext_iff]

variable [T2Space M] [SigmaCompactSpace M]

/-- **A hyperplane field is the kernel of a global one-form exactly when its quotient line is
orientable.** On a Hausdorff σ-compact manifold, a smooth hyperplane field `D` is the kernel of a
smooth one-form vanishing nowhere exactly when the line bundle `TM ⧸ D` has an orientation. -/
theorem exists_smoothForm_ker_eq_iff_nonempty_vectorBundleOrientation_quotient :
    haveI : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
    letI := (hD.quotientPrebundle hk).totalSpaceTopology
    letI := (hD.quotientPrebundle hk).toFiberBundle
    letI := (hD.quotientPrebundle hk).toVectorBundle
    (∃ α : SmoothForm I M ℝ 1, ∀ x, α.val x ≠ 0 ∧ RoughForm.ker α.val x = D x) ↔
      Nonempty (VectorBundleOrientation (Fin 1 → ℝ) (fun x ↦ TangentSpace I x ⧸ D x) (Fin 1)) := by
  rw [← hD.exists_isCoorientation_iff hk]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨O, -⟩ := (hD.isCoorientation_iff_exists_vectorBundleOrientation_quotient hk c).1 hc
    exact ⟨O⟩
  · rintro ⟨O⟩
    exact ⟨_, (hD.isCoorientation_iff_exists_vectorBundleOrientation_quotient hk _).2
      ⟨O, fun _ ↦ rfl⟩⟩

end IsContMDiffDistribution

namespace SmoothForm

variable [IsManifold I ∞ M] (hD : IsContMDiffDistribution I ∞ k D) (hk : k + 1 = finrank ℝ E)
  {α β : SmoothForm I M ℝ 1}

/-- The **orientation of the quotient line defined by a defining form.** For a one-form `α`
vanishing nowhere with kernel a smooth hyperplane field `D`, the orientation of the line
`T_x M ⧸ D x` in which the functional `[v] ↦ α v` is positive
(`TauCeti.SmoothForm.orientation_eq_quotientOrientation_iff`). It corresponds to the coorientation
of `α`. -/
def quotientOrientation (hα : ∀ x, α.val x ≠ 0 ∧ RoughForm.ker α.val x = D x) (x : M) :
    Orientation ℝ (TangentSpace I x ⧸ D x) (Fin 1) :=
  (hD.orientationQuotientEquivAnnihilator hk x).symm (α.coorientation hα x)

/-- The orientation of the quotient line defined by `α` corresponds to the coorientation of `α`. -/
@[simp]
theorem orientationQuotientEquivAnnihilator_quotientOrientation
    (hα : ∀ x, α.val x ≠ 0 ∧ RoughForm.ker α.val x = D x) (x : M) :
    hD.orientationQuotientEquivAnnihilator hk x (α.quotientOrientation hD hk hα x) =
      α.coorientation hα x :=
  Equiv.apply_symm_apply _ _

/-- **A defining form is positive on the quotient line.** A one-vector basis `([v])` of
`T_x M ⧸ D x` has the orientation defined by `α` exactly when `α v > 0`. -/
theorem orientation_eq_quotientOrientation_iff
    (hα : ∀ x, α.val x ≠ 0 ∧ RoughForm.ker α.val x = D x) {x : M}
    (b : Basis (Fin 1) ℝ (TangentSpace I x ⧸ D x)) {v : TangentSpace I x}
    (hv : Submodule.Quotient.mk v = b 0) :
    b.orientation = α.quotientOrientation hD hk hα x ↔ 0 < degreeOneEquiv α x v := by
  -- The coorientation of `α` at `x` is the orientation of the one-covector basis `(α_x)`.
  let β : Basis (Fin 1) ℝ (annihilatorSpace I D x) :=
    FiniteDimensional.basisSingleton (Fin 1) (finrank_annihilatorSpace_eq_one (hα x).1 (hα x).2)
      ⟨degreeOneEquiv α x, degreeOneEquiv_mem_annihilatorSpace (hα x).2⟩
      fun h ↦ degreeOneEquiv_ne_zero (hα x).1 (congrArg Subtype.val h)
  have hβ : β.orientation = α.coorientation hα x := by
    rw [orientation_eq_coorientation_iff]
    simpa [β] using SameRay.rfl
  rw [quotientOrientation, Equiv.eq_symm_apply, ← hβ, eq_comm,
    hD.orientation_eq_orientationQuotientEquivAnnihilator_iff hk, ← hv]
  simp [β]

/-- The orientation of the quotient line defined by a defining form is an orientation of the line
bundle `TM ⧸ D`. -/
theorem exists_vectorBundleOrientation_quotientOrientation
    (hα : ∀ x, α.val x ≠ 0 ∧ RoughForm.ker α.val x = D x) :
    haveI : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
    letI := (hD.quotientPrebundle hk).totalSpaceTopology
    letI := (hD.quotientPrebundle hk).toFiberBundle
    letI := (hD.quotientPrebundle hk).toVectorBundle
    ∃ O : VectorBundleOrientation (Fin 1 → ℝ) (fun x ↦ TangentSpace I x ⧸ D x) (Fin 1),
      ⇑O = α.quotientOrientation hD hk hα := by
  rw [← hD.isCoorientation_orientationQuotientEquivAnnihilator_iff hk]
  simpa using isCoorientation_coorientation hα

/-- **Rescaling by a positive function keeps the orientation of the quotient line.** If `β = c α`
at `x`, the two defining forms define the same orientation of `T_x M ⧸ D x` exactly when
`c > 0`. -/
theorem quotientOrientation_eq_iff_pos (hα : ∀ x, α.val x ≠ 0 ∧ RoughForm.ker α.val x = D x)
    (hβ : ∀ x, β.val x ≠ 0 ∧ RoughForm.ker β.val x = D x) {x : M} {c : ℝ}
    (h : β.val x = c • α.val x) :
    β.quotientOrientation hD hk hβ x = α.quotientOrientation hD hk hα x ↔ 0 < c := by
  rw [quotientOrientation, quotientOrientation, (Equiv.injective _).eq_iff,
    coorientation_eq_iff_pos hα hβ h]

/-- The orientation of the quotient line defined by `-α` is opposite to that defined by `α`. -/
@[simp]
theorem quotientOrientation_neg (hα : ∀ x, (-α).val x ≠ 0 ∧ RoughForm.ker (-α).val x = D x) :
    (-α).quotientOrientation hD hk hα =
      -α.quotientOrientation hD hk fun x ↦ neg_val_ne_zero_and_ker_eq_iff.1 (hα x) := by
  funext x
  rw [Pi.neg_apply, quotientOrientation, Equiv.symm_apply_eq,
    IsContMDiffDistribution.orientationQuotientEquivAnnihilator_neg,
    orientationQuotientEquivAnnihilator_quotientOrientation, coorientation_neg, Pi.neg_apply]

/-- **Rescaling by a negative function reverses the orientation of the quotient line.** If
`β = c α` at `x`, the defining form `β` defines at `x` the orientation of `T_x M ⧸ D x` opposite to
that defined by `α` exactly when `c < 0`. -/
theorem quotientOrientation_eq_neg_iff_neg
    (hα : ∀ x, α.val x ≠ 0 ∧ RoughForm.ker α.val x = D x)
    (hβ : ∀ x, β.val x ≠ 0 ∧ RoughForm.ker β.val x = D x) {x : M} {c : ℝ}
    (h : β.val x = c • α.val x) :
    β.quotientOrientation hD hk hβ x = -α.quotientOrientation hD hk hα x ↔ c < 0 := by
  rw [quotientOrientation, Equiv.symm_apply_eq,
    IsContMDiffDistribution.orientationQuotientEquivAnnihilator_neg,
    orientationQuotientEquivAnnihilator_quotientOrientation, coorientation_eq_neg_iff_neg hα hβ h]

end SmoothForm

end TauCeti
