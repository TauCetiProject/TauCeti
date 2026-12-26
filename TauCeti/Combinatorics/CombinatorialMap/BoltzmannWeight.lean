/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.ENNReal.Basic
public import TauCeti.Combinatorics.CombinatorialMap.Bipartite
public import TauCeti.Combinatorics.CombinatorialMap.Rooted
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Boltzmann weights of combinatorial maps

Let `q : ℕ → ℝ≥0∞` be face weights. The *Boltzmann weight* of a combinatorial map `M` is the
product over the faces of `M` of `q (d / 2)`, where `d` is the degree of a face, and a face of odd
degree contributes `0`. A face of infinite degree has degree `0` by convention and contributes
`q 0`. The product is a `finprod`: if infinitely many faces have factor different from `1`, its
value is the default value `1` of `finprod`.

The Boltzmann weight is invariant under relabelling the darts of a map, so it descends to a
function on pointed rooted classes. It is also invariant under taking the mirror image. If every
face of a map has degree `2 k`, the weight is `q k` raised to the number of faces, with both sides
`1` when there are infinitely many faces.

## Main definitions

* `TauCeti.CombinatorialMap.boltzmannWeight`: the Boltzmann weight of a map.
* `TauCeti.CombinatorialMap.classWeight`: the Boltzmann weight of a pointed rooted class.

## Main statements

* `TauCeti.CombinatorialMap.boltzmannWeight_transport`: relabelling the darts preserves the weight.
* `TauCeti.CombinatorialMap.boltzmannWeight_mirror`: the mirror image has the same weight.
* `TauCeti.CombinatorialMap.boltzmannWeight_eq_zero_iff`: a map with finitely many faces has
  weight `0` iff a dart has an odd face or a half-degree of weight `0`.
* `TauCeti.CombinatorialMap.boltzmannWeight_eq_pow_faceCount`: if every face has degree `2 k`,
  the weight is `q k ^ M.faceCount`.
* `TauCeti.CombinatorialMap.IsQuadrangulation.boltzmannWeight_eq`: a quadrangulation has weight
  `q 2 ^ M.faceCount`.
* `TauCeti.CombinatorialMap.classWeight_mk`: the weight of the class of a pointed map is the
  Boltzmann weight of the map.

## References

* J.-F. Marckert and G. Miermont, *Invariance principles for random bipartite planar maps*, Ann.
  Probab. 35 (2007), 1642–1705, Section 1.
* S. Janson and S. Ö. Stefánsson, *Scaling limits of random planar maps with a unique large face*,
  Ann. Probab. 43 (2015), 1045–1081, (1.1).
-/

open scoped ENNReal

public section

namespace TauCeti

namespace CombinatorialMap

variable {D D' : Type*} {q : ℕ → ℝ≥0∞}

/-- The Boltzmann weight of a combinatorial map for face weights `q`: the product over the faces
`f` of `M` of `q k` when `f` has degree `2 k`, and `0` when `f` has odd degree. A face of infinite
degree has degree `0` and contributes `q 0`. If infinitely many faces have factor different from
`1`, the `finprod` takes its default value `1`. -/
noncomputable def boltzmannWeight (q : ℕ → ℝ≥0∞) (M : CombinatorialMap D) : ℝ≥0∞ :=
  ∏ᶠ f : M.Face, if Even (M.faceDegree f.out) then q (M.faceDegree f.out / 2) else 0

/-- The Boltzmann weight is the product over the faces of `q (d / 2)` for a face of even degree
`d`, and of `0` for a face of odd degree. -/
theorem boltzmannWeight_def (M : CombinatorialMap D) :
    boltzmannWeight q M =
      ∏ᶠ f : M.Face, if Even (M.faceDegree f.out) then q (M.faceDegree f.out / 2) else 0 := (rfl)

/-- A map with finitely many faces has Boltzmann weight `0` exactly when some dart lies in a face
of odd degree or in a face whose half-degree has weight `0`. -/
theorem boltzmannWeight_eq_zero_iff {M : CombinatorialMap D} [Finite M.Face] :
    boltzmannWeight q M = 0 ↔
      ∃ d, ¬ Even (M.faceDegree d) ∨ q (M.faceDegree d / 2) = 0 := by
  let : Fintype M.Face := Fintype.ofFinite M.Face
  rw [boltzmannWeight_def, finprod_eq_prod_of_fintype, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.out, ?_⟩
    by_cases he : Even (M.faceDegree f.out)
    · exact Or.inr (by simpa [he] using hf)
    · exact Or.inl he
  · rintro ⟨d, hodd | hq0⟩
    · refine ⟨M.faceOf d, ?_⟩
      rw [faceDegree_out_faceOf]
      simp [hodd]
    · refine ⟨M.faceOf d, ?_⟩
      rw [faceDegree_out_faceOf]
      by_cases he : Even (M.faceDegree d)
      · simp [he, hq0]
      · simp [he]

/-- Two maps whose faces correspond through an equivalence with equal face degrees have the same
Boltzmann weight. -/
private theorem boltzmannWeight_congr_faces {M : CombinatorialMap D} {N : CombinatorialMap D'}
    (e : M.Face ≃ N.Face) (h : ∀ f : M.Face, N.faceDegree (e f).out = M.faceDegree f.out) :
    boltzmannWeight q N = boltzmannWeight q M := by
  rw [boltzmannWeight_def, ← finprod_comp_equiv e]
  exact finprod_congr fun f ↦ by rw [h f]

/-- Relabelling the darts of a map preserves its Boltzmann weight. -/
@[simp]
theorem boltzmannWeight_transport (M : CombinatorialMap D) (e : D ≃ D') :
    boltzmannWeight q (M.transport e) = boltzmannWeight q M := by
  refine boltzmannWeight_congr_faces (M := M) (N := M.transport e)
    (M.transportFaceEquiv e) fun f ↦ ?_
  obtain ⟨d, rfl⟩ := M.faceOf_surjective f
  rw [transportFaceEquiv_faceOf, faceDegree_out_faceOf, faceDegree_out_faceOf,
    faceDegree_transport, e.symm_apply_apply]

/-- The mirror image of a map has the same Boltzmann weight. -/
@[simp]
theorem boltzmannWeight_mirror (M : CombinatorialMap D) :
    boltzmannWeight q M.mirror = boltzmannWeight q M := by
  refine boltzmannWeight_congr_faces (M := M) (N := M.mirror) M.mirrorFaceEquiv fun f ↦ ?_
  obtain ⟨d, rfl⟩ := M.faceOf_surjective f
  rw [mirrorFaceEquiv_faceOf, faceDegree_out_faceOf, faceDegree_out_faceOf,
    faceDegree_mirror, M.α_α]

/-- If every face of a map has degree `2 * k`, then its Boltzmann weight is
`q k ^ M.faceCount`. If there are infinitely many faces, then both sides are `1`. -/
theorem boltzmannWeight_eq_pow_faceCount {M : CombinatorialMap D} {k : ℕ}
    (h : ∀ d, M.faceDegree d = 2 * k) : boltzmannWeight q M = q k ^ M.faceCount := by
  have hq (f : M.Face) :
      (if Even (M.faceDegree f.out) then q (M.faceDegree f.out / 2) else 0) = q k := by
    rw [h f.out]
    have hdiv : 2 * k / 2 = k := Nat.mul_div_cancel_left k (by norm_num)
    simp [hdiv]
  rw [boltzmannWeight_def, finprod_congr hq, ← finprod_mem_univ, Set.finprod_mem_const,
    Set.ncard_univ, natCard_face]

/-- **A quadrangulation has Boltzmann weight `q 2 ^ M.faceCount`.** -/
theorem IsQuadrangulation.boltzmannWeight_eq {M : CombinatorialMap D}
    (h : M.IsQuadrangulation) : boltzmannWeight q M = q 2 ^ M.faceCount :=
  boltzmannWeight_eq_pow_faceCount (k := 2) h.faceDegree_eq

variable {P : CombinatorialMap D → Prop} {r : D}

/-- The Boltzmann weight of a pointed rooted class of maps with property `P`: the common value of
`boltzmannWeight q` on its representatives. -/
noncomputable def classWeight (q : ℕ → ℝ≥0∞) : PointedRootedClass P r → ℝ≥0∞ :=
  PointedRootedClass.lift (fun M _ ↦ boltzmannWeight q M.val)
    fun _ _ _ _ τ _ hτ _ ↦ by
      rw [← hτ, smul_eq_transport]
      exact (boltzmannWeight_transport _ τ).symm

/-- The weight of the pointed rooted class of a map and a dart is the Boltzmann weight of the
map. -/
@[simp]
theorem classWeight_mk {q : ℕ → ℝ≥0∞} (M : {M // P M}) (p : D) :
    classWeight q (PointedRootedClass.mk r M p) = boltzmannWeight q M.val := by
  rw [classWeight, PointedRootedClass.lift_mk]

end CombinatorialMap

end TauCeti
