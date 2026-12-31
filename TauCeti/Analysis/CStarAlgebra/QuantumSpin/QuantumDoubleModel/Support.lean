/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.QuantumDoubleModel.Gauge

/-!
# Edge-support locality of quantum-double gauge operators

Using the full-lattice local-algebra inclusion `TauCeti.QuantumSpin.inclusionUniv`, this file
records the edge support of the basic edge and vertex operators of
`TauCeti.QuantumDoubleModel.Gauge`:

* `edgeOp c` lies in the range of `QuantumSpin.inclusionUniv A` whenever `c` is `1` outside `A`;
* `labelProj e h`, `leftShift e g`, and `rightShift e g` are supported on `{e}`;
* `vertexOp src tgt v g` and `vertexProj G src tgt v` are supported on `starEdges src tgt v`.

## References

* A. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Physics 303 (2003), §4,
  formulas (9)–(10); arXiv:quant-ph/9707021v1.
-/

public section

open Matrix

namespace TauCeti.QuantumDoubleModel

variable {V E G : Type*} [Fintype E]

/-- The finite set of edges incident to a vertex `v`. -/
def starEdges [DecidableEq V] (src tgt : E → V) (v : V) : Finset E :=
  Finset.univ.filter fun e => src e = v ∨ tgt e = v

@[simp]
theorem mem_starEdges_iff [DecidableEq V] {src tgt : E → V} {v : V} {e : E} :
    e ∈ starEdges src tgt v ↔ src e = v ∨ tgt e = v := by
  simp [starEdges]

variable [DecidableEq E] [Fintype G] [DecidableEq G]

/-- An edge operator `edgeOp c` with `c e = 1` outside `A` is supported on `A`. -/
theorem edgeOp_mem_range_inclusionUniv [Group G] (A : Finset E) (c : E → G × G)
    (hc : ∀ e ∉ A, c e = 1) :
    edgeOp c ∈ Set.range (QuantumSpin.inclusionUniv (R := ℂ) (S := G) A) := by
  refine ⟨Matrix.of fun σ τ =>
      if ∀ e : A, σ e = (c e).1 * τ e * (c e).2⁻¹ then 1 else 0, ?_⟩
  ext x y
  rw [QuantumSpin.inclusionUniv_apply, edgeOp_apply]
  simp only [Matrix.of_apply, ← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨hoff, hin⟩
    funext e
    rw [edgePerm_apply]
    by_cases he : e ∈ A
    · exact hin ⟨e, he⟩
    · simp [hc e he, hoff e he]
  · intro h
    refine ⟨fun e he => by simpa [hc e he] using congrFun h e, fun e => ?_⟩
    simpa [edgePerm_apply] using congrFun h e

/-- `labelProj e h` is supported on `{e}`. -/
theorem labelProj_mem_range_inclusionUniv (e : E) (h : G) :
    labelProj e h ∈ Set.range (QuantumSpin.inclusionUniv (R := ℂ) (S := G) {e}) := by
  have : Nonempty G := ⟨h⟩
  rw [labelProj_def]
  exact QuantumSpin.diagonal_mem_range_inclusionUniv {e} _ fun z z' hz => by
    rw [hz e (Finset.mem_singleton_self e)]

/-- `leftShift e g` is supported on `{e}`. -/
theorem leftShift_mem_range_inclusionUniv [Group G] (e : E) (g : G) :
    leftShift e g ∈ Set.range (QuantumSpin.inclusionUniv (R := ℂ) (S := G) {e}) := by
  rw [leftShift_def]
  exact edgeOp_mem_range_inclusionUniv {e} _ fun e' he' => by
    simp [Pi.mulSingle_eq_of_ne (by simpa using he')]

/-- `rightShift e g` is supported on `{e}`. -/
theorem rightShift_mem_range_inclusionUniv [Group G] (e : E) (g : G) :
    rightShift e g ∈ Set.range (QuantumSpin.inclusionUniv (R := ℂ) (S := G) {e}) := by
  rw [rightShift_def]
  exact edgeOp_mem_range_inclusionUniv {e} _ fun e' he' => by
    simp [Pi.mulSingle_eq_of_ne (by simpa using he')]

/-- `vertexOp src tgt v g` is supported on `starEdges src tgt v`. -/
theorem vertexOp_mem_range_inclusionUniv [Group G] [DecidableEq V] (src tgt : E → V) (v : V)
    (g : G) :
    vertexOp src tgt v g ∈
      Set.range (QuantumSpin.inclusionUniv (R := ℂ) (S := G) (starEdges src tgt v)) := by
  rw [vertexOp_def, gaugeOp_apply]
  refine edgeOp_mem_range_inclusionUniv (starEdges src tgt v) _ fun e he => ?_
  have hns : src e ≠ v := fun h => he (by simp [h])
  have hnt : tgt e ≠ v := fun h => he (by simp [h])
  simp [gaugeToEdge_apply, Pi.mulSingle_eq_of_ne hns, Pi.mulSingle_eq_of_ne hnt, Prod.one_eq_mk]

/-- `vertexProj G src tgt v` is supported on `starEdges src tgt v`. -/
theorem vertexProj_mem_range_inclusionUniv [Group G] [DecidableEq V] (src tgt : E → V) (v : V) :
    vertexProj G src tgt v ∈
      Set.range (QuantumSpin.inclusionUniv (R := ℂ) (S := G) (starEdges src tgt v)) := by
  rw [vertexProj_def]
  have hsub (g : G) : vertexOp src tgt v g ∈
      (QuantumSpin.inclusionUniv (R := ℂ) (S := G) (starEdges src tgt v)).range :=
    vertexOp_mem_range_inclusionUniv src tgt v g
  exact (QuantumSpin.inclusionUniv (R := ℂ) (S := G) (starEdges src tgt v)).range.smul_mem
    (sum_mem fun g _ => hsub g) _

end TauCeti.QuantumDoubleModel
