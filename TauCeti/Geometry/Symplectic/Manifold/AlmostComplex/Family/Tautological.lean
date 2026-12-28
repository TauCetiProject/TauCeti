/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.CayleySlice
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff.EndomorphismField
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Endomorphism.Evaluation

/-!
# The tautological family over a space of almost complex structures

Let `M` be a compact boundaryless manifold. A map `f` from a manifold `P` to the `C^k` almost
complex structures on `M`, `k` finite, which is `C^k` as a map to the Banach algebra of `C^k`
tangent endomorphism fields, is a jointly `C^k` family of almost complex structures with parameter
in `P` (`TauCeti.ContMDiffAlmostComplexStructureFamily.ofParametrization`). Although the structures
are only of class `C^k`, no regularity is lost: evaluation is `C^k` on the product of the Banach
space of fields with `M` (`TauCeti.EndomorphismField.contMDiff_totalSpace_eval`).

The main example is the inclusion of a Banach manifold of almost complex structures with a global
Cayley chart (`TauCeti.IsCayleySlice.tautologicalFamily`), such as the structures tamed by a
symplectic form (`TauCeti.ContMDiffAlmostComplexStructure.isCayleySlice_tames`), those compatible
with it (`TauCeti.ContMDiffAlmostComplexStructure.isCayleySlice_compatible`), and those with
prescribed values on a set (`TauCeti.IsCayleySlice.restrict_fixedOn`). The family over such a
manifold whose value at `J` is `J` is the coefficient of the universal Cauchy–Riemann equation.

## Main definitions

* `TauCeti.ContMDiffAlmostComplexStructureFamily.ofParametrization`: the family of a `C^k` map to
  the almost complex structures.
* `TauCeti.IsCayleySlice.tautologicalFamily`: the family over a Banach manifold of almost complex
  structures whose value at `J` is `J`.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.2.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff TauCeti.EndomorphismField TauCeti.ContMDiffAlmostComplexStructure

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] {k : ℕ}

namespace ContMDiffAlmostComplexStructureFamily

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]

/-- **The family of a `C^k` map to the almost complex structures.** If `f` is `C^k` from a manifold
`P` to the Banach space of `C^k` endomorphism fields, with values in the almost complex structures,
then `(p, x) ↦ f p x` is a jointly `C^k` family. -/
def ofParametrization (f : P → ContMDiffAlmostComplexStructure I (k : ℕ∞) M)
    (hf : ContMDiff IP 𝓘(ℝ, EndomorphismField I (k : ℕ∞) M) k fun p ↦ (f p).toEndomorphism) :
    ContMDiffAlmostComplexStructureFamily I M IP P (k : ℕ∞) :=
  ofContMDiff (fun q ↦ (f q.1).toEndomorphism q.2)
    (EndomorphismField.contMDiff_totalSpace_eval.comp
      ((hf.comp contMDiff_fst).prodMk contMDiff_snd))
    fun q v ↦ (f q.1).apply_apply q.2 v

/-- The family of `f` at `(p, x)` is the value at `x` of the structure `f p`. -/
@[simp]
theorem ofParametrization_toEndomorphism_apply
    (f : P → ContMDiffAlmostComplexStructure I (k : ℕ∞) M)
    (hf : ContMDiff IP 𝓘(ℝ, EndomorphismField I (k : ℕ∞) M) k fun p ↦ (f p).toEndomorphism)
    (q : P × M) : (ofParametrization f hf).toEndomorphism q = (f q.1).toEndomorphism q.2 :=
  ofContMDiff_toEndomorphism_apply _ _ _ q

/-- The value of the family of `f` at the parameter `p` is `f p`. -/
@[simp]
theorem freeze_ofParametrization (f : P → ContMDiffAlmostComplexStructure I (k : ℕ∞) M)
    (hf : ContMDiff IP 𝓘(ℝ, EndomorphismField I (k : ℕ∞) M) k fun p ↦ (f p).toEndomorphism)
    (p : P) : (ofParametrization f hf).freeze p = f p := by
  ext x v
  exact DFunLike.congr_fun ((freeze_toEndomorphism_apply _ p x).trans
    (ofParametrization_toEndomorphism_apply f hf (p, x))) v

end ContMDiffAlmostComplexStructureFamily

namespace IsCayleySlice

variable {A₀ : EndomorphismField I (k : ℕ∞) M} {W : Submodule ℝ (EndomorphismField I (k : ℕ∞) M)}
  {Q : ContMDiffAlmostComplexStructure I (k : ℕ∞) M → Prop}

/-- **The tautological family** over a Banach manifold of `C^k` almost complex structures with a
global Cayley chart: its value at the parameter `J` is `J`. -/
def tautologicalFamily (h : IsCayleySlice A₀ W fun J : {J // Q J} ↦ J.val.toEndomorphism) :
    letI := h.chartedSpace
    ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, W) {J // Q J} (k : ℕ∞) :=
  letI := h.chartedSpace
  .ofParametrization Subtype.val (h.contMDiff.of_le le_top)

/-- The tautological family at `(J, x)` is the value of `J` at `x`. -/
@[simp]
theorem tautologicalFamily_toEndomorphism_apply
    (h : IsCayleySlice A₀ W fun J : {J // Q J} ↦ J.val.toEndomorphism) (q : {J // Q J} × M) :
    letI := h.chartedSpace
    h.tautologicalFamily.toEndomorphism q = q.1.val.toEndomorphism q.2 :=
  letI := h.chartedSpace
  ContMDiffAlmostComplexStructureFamily.ofParametrization_toEndomorphism_apply _ _ q

/-- The value of the tautological family at `J` is `J`. -/
@[simp]
theorem freeze_tautologicalFamily
    (h : IsCayleySlice A₀ W fun J : {J // Q J} ↦ J.val.toEndomorphism) (J : {J // Q J}) :
    letI := h.chartedSpace
    h.tautologicalFamily.freeze J = J.val :=
  letI := h.chartedSpace
  ContMDiffAlmostComplexStructureFamily.freeze_ofParametrization _ _ J

end IsCayleySlice

end TauCeti
