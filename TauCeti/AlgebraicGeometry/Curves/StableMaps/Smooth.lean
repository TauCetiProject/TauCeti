/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Smooth

/-!
# Stable maps from smooth irreducible curves

Let `F : C ⟶ V` be a prestable map over a separably closed field `K` whose source `C` is smooth
and irreducible. The blowup of `C` along its singular subscheme is then an isomorphism, so the
dual graph of `C` has a single vertex, whose component is all of `C`. That vertex is contracted
exactly when `F` is constant, and its log-canonical degree is `2g(C) - 2 + n` for `n` markings.
So `F` is a stable fibre exactly when, if `F` is constant, `2 < 2g(C) + n`.

## Main results

In the namespace `TauCeti.AlgebraicGeometry.PrestableMap`:

* `isContractedVertex_iff_of_smoothLocus_eq_top`: with a smooth irreducible source over a
  separably closed field, a vertex is contracted exactly when the map is constant.
* `isStableFiber_iff_isStable_of_smoothLocus_eq_top`: such a map is a stable fibre exactly when,
  if it is constant, the dual graph of its source is stable.
* `isStableFiber_iff_of_smoothLocus_eq_top`: such a map is a stable fibre exactly when, if it is
  constant, `2 < 2g + n`.

## References

* K. Behrend and Yu. Manin, *Stacks of stable maps and Gromov–Witten invariants*,
  Duke Math. J. 85 (1996), 1–60, Definition 3.2.
* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*,
  Proc. Sympos. Pure Math. 62 (1997), Part 2, 45–96, Section 1.1.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

namespace PrestableMap

variable {n : ℕ} {V : Scheme.{u}} {K : Type u} [Field K] [IsSepClosed K] {q : V ⟶ Spec (.of K)}
  (F : PrestableMap q n)

/-- **With a smooth irreducible source, a vertex is contracted exactly when the map is
constant.** -/
theorem isContractedVertex_iff_of_smoothLocus_eq_top [IrreducibleSpace F.curve.total]
    (hs : F.curve.toBase.smoothLocus = ⊤) (v : F.curve.dualGraph.Vertex) :
    F.IsContractedVertex v ↔ (Set.range F.map).Subsingleton := by
  -- The blowup of the smooth curve along its singular subscheme is an isomorphism, and it is
  -- irreducible, so the component of the only vertex is the whole blowup, mapping onto the curve.
  have := F.curve.total.isIso_blowupToBase_singularLocus_of_smoothLocus_eq_top (R := K) hs
  have := F.curve.total.irreducibleSpace_blowup_singularLocus_of_smoothLocus_eq_top (R := K) hs
  have hv : ∀ E ∈ irreducibleComponents (F.curve.total.singularLocus K).blowup,
      E = Set.univ := by
    simp [irreducibleComponents_eq_singleton]
  rw [isContractedVertex_iff, hv _ (F.curve.total.dualGraphVertexEquiv F.curve.markingPoint v).prop,
    Set.image_univ]
  have hν := ((F.curve.total.singularLocus K).blowupToBase).surjective
  constructor
  · rintro h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hν x
    obtain ⟨y, rfl⟩ := hν y
    exact h ⟨x, by simp⟩ ⟨y, by simp⟩
  · rintro h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact h ⟨_, (Scheme.Hom.comp_apply _ _ x).symm⟩ ⟨_, (Scheme.Hom.comp_apply _ _ y).symm⟩

/-- **A prestable map with a smooth irreducible source is a stable fibre exactly when, if it is
constant, the dual graph of its source is stable.** -/
theorem isStableFiber_iff_isStable_of_smoothLocus_eq_top [IrreducibleSpace F.curve.total]
    (hs : F.curve.toBase.smoothLocus = ⊤) :
    F.IsStableFiber ↔ ((Set.range F.map).Subsingleton → F.curve.dualGraph.IsStable) := by
  -- The only vertex is contracted exactly when the map is constant.
  simp only [isStableFiber_iff, F.isContractedVertex_iff_of_smoothLocus_eq_top hs,
    DualGraph.isStable_iff]
  exact ⟨fun h hF v ↦ h v hF, fun h v hF ↦ h hF v⟩

/-- **A prestable map with a smooth irreducible source of genus `g` and `n` markings is a stable
fibre exactly when, if it is constant, `2 < 2g + n`.** -/
theorem isStableFiber_iff_of_smoothLocus_eq_top [IrreducibleSpace F.curve.total]
    [FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial F.curve.total).obj 1)]
    (hs : F.curve.toBase.smoothLocus = ⊤) :
    F.IsStableFiber ↔ ((Set.range F.map).Subsingleton → 2 < 2 * F.curve.total.genus K + n) := by
  -- The dual graph has a single vertex, of log-canonical degree `2g - 2 + n`.
  rw [F.isStableFiber_iff_isStable_of_smoothLocus_eq_top hs, PointedPrestableFamily.dualGraph,
    Scheme.isStable_dualGraph_iff_of_smoothLocus_eq_top _ _ hs, Fintype.card_fin]

end PrestableMap

end TauCeti.AlgebraicGeometry
