/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.QuantumDoubleModel.Flux
import Mathlib.Analysis.Complex.Order
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic

/-!
# Flatness and ground projector of the quantum double model

Building on the vertex gauge projectors and global gauge projector `gaugeProj` of
`QuantumDoubleModel.Gauge` and the flux projectors of `QuantumDoubleModel.Flux`, this file defines
the flatness predicate `IsFlat`, the flatness projector `flatProj`, the joint ground projector
`groundProj`, and the explicit ground-state vector `trivialGroundState`.

For a finite group `G`, finite vertex set `V`, finite edge set `E` with endpoints `src, tgt`, and
a finite face set `F` with closed oriented boundary words `bdry : F → List (E × Bool)`, the
projectors `A(v)` and `B(p)` pairwise commute. Their product is `groundProj = gaugeProj * flatProj`,
where `flatProj` projects onto configurations with trivial holonomy along every face boundary
(`flatProj_eq_noncommProd_faceProj`). When every face boundary is a closed walk, `groundProj` is a
star projection (`isStarProjection_groundProj`) whose range equals the common fixed-point space of
all `A(v)` and `B(p)` (`groundProj_mulVec_eq_self_iff`), and the gauge average `trivialGroundState`
of the trivial flat configuration `1 : E → G` is nonzero and fixed by `groundProj`, proving that
the ground space is always nontrivial (`range_groundProj_ne_bot`).

## References

* A. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Physics 303 (2003), §4,
  formulas (12)–(13); arXiv:quant-ph/9707021v1.
-/

public section

open Matrix
open scoped ComplexOrder

namespace TauCeti.QuantumDoubleModel

variable {V E F G : Type*}

section Flatness

variable [Group G]

/-- A configuration `z : E → G` is *flat* with respect to face boundary words `bdry` if its
holonomy around every face boundary is `1`. -/
def IsFlat (bdry : F → List (E × Bool)) (z : E → G) : Prop :=
  ∀ p : F, pathHolonomy z (bdry p) = 1

theorem isFlat_iff (bdry : F → List (E × Bool)) (z : E → G) :
    IsFlat bdry z ↔ ∀ p : F, pathHolonomy z (bdry p) = 1 :=
  Iff.rfl

@[simp]
theorem isFlat_one (bdry : F → List (E × Bool)) : IsFlat bdry (1 : E → G) :=
  fun p => pathHolonomy_one (bdry p)

/-- Flatness along closed face boundaries is invariant under gauge transformations. -/
theorem isFlat_gaugePerm_iff (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p))
    (a : V → G) (z : E → G) :
    IsFlat bdry (gaugePerm src tgt a z) ↔ IsFlat bdry z :=
  forall_congr' fun p => pathHolonomy_gaugePerm_eq_one_iff src tgt a z (hbdry p)

end Flatness

section GlobalProjectors

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Group G] [Fintype G] [DecidableEq G]

/-- The global flatness projector onto configurations with trivial holonomy on every face. -/
noncomputable def flatProj (bdry : F → List (E × Bool)) : Matrix (E → G) (E → G) ℂ :=
  open scoped Classical in
  diagonal fun z => if IsFlat bdry z then 1 else 0

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype G] in
theorem flatProj_def (bdry : F → List (E × Bool)) :
    flatProj (G := G) bdry =
      open scoped Classical in diagonal fun z => if IsFlat bdry z then 1 else 0 :=
  (rfl)

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype G] in
@[simp]
theorem flatProj_apply (bdry : F → List (E × Bool)) (x y : E → G) :
    flatProj (G := G) bdry x y =
      open scoped Classical in if x = y ∧ IsFlat bdry x then 1 else 0 := by
  classical
  exact Matrix.diagonal_ite_one_zero_apply (IsFlat bdry) x y

omit [Fintype V] [DecidableEq V] in
theorem flatProj_mulVec_single (bdry : F → List (E × Bool)) (z : E → G) :
    flatProj (G := G) bdry *ᵥ Pi.single z 1 =
      open scoped Classical in if IsFlat bdry z then Pi.single z 1 else 0 := by
  classical
  exact Matrix.diagonal_ite_one_zero_mulVec_single (IsFlat bdry) z

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype G] in
@[simp]
theorem star_flatProj (bdry : F → List (E × Bool)) :
    star (flatProj (G := G) bdry) = flatProj bdry := by
  classical
  exact Matrix.star_diagonal_ite_one_zero (IsFlat bdry)

omit [Fintype V] [DecidableEq V] in
/-- The global flatness projector `flatProj` is an orthogonal projection. -/
theorem isStarProjection_flatProj (bdry : F → List (E × Bool)) :
    IsStarProjection (flatProj (G := G) bdry) := by
  classical
  rw [flatProj_def, Matrix.diagonal_ite_one_zero_eq_indicator]
  exact Matrix.isStarProjection_diagonal_indicator_one {z : E → G | IsFlat bdry z}

omit [Fintype V] [DecidableEq V] in
/-- The fixed points of `flatProj` are the vectors fixed by every flux projector `B(p)`. -/
theorem flatProj_mulVec_eq_self_iff (bdry : F → List (E × Bool)) (ψ : (E → G) → ℂ) :
    flatProj (G := G) bdry *ᵥ ψ = ψ ↔ ∀ p : F, faceProj (G := G) (bdry p) *ᵥ ψ = ψ := by
  classical
  constructor
  · intro h p
    ext z
    have hz : (if IsFlat bdry z then ψ z else 0) = ψ z := by
      simpa [flatProj, mulVec_diagonal] using congrFun h z
    by_cases hf : IsFlat bdry z
    · simp [faceProj_def, faceOp_def, mulVec_diagonal, hf p]
    · have hψz : ψ z = 0 := by simpa [hf] using hz.symm
      simp [faceProj_def, faceOp_def, mulVec_diagonal, hψz]
  · intro h
    ext z
    by_cases hf : IsFlat bdry z
    · simp [flatProj, mulVec_diagonal, hf]
    · obtain ⟨p, hp⟩ : ∃ p, pathHolonomy z (bdry p) ≠ 1 := by
        simpa [IsFlat] using hf
      have hz : (if pathHolonomy z (bdry p) = 1 then ψ z else 0) = ψ z := by
        simpa [faceProj_def, faceOp_def, mulVec_diagonal] using congrFun (h p) z
      have hψz : ψ z = 0 := by simpa [hp] using hz.symm
      simp [flatProj, mulVec_diagonal, hf, hψz]

omit [Fintype V] [DecidableEq V] in
theorem flatProj_mul_faceProj (bdry : F → List (E × Bool)) (p : F) :
    flatProj (G := G) bdry * faceProj (bdry p) = flatProj bdry := by
  classical
  rw [flatProj, faceProj_def, faceOp_def, diagonal_mul_diagonal]
  congr 1; ext z
  by_cases hf : IsFlat bdry z
  · simp [hf, hf p]
  · simp [hf]

omit [Fintype V] [DecidableEq V] in
theorem faceProj_mul_flatProj (bdry : F → List (E × Bool)) (p : F) :
    faceProj (G := G) (bdry p) * flatProj bdry = flatProj bdry :=
  (isStarProjection_flatProj bdry).isSelfAdjoint.mul_eq_right_of_mul_eq_left
    (isStarProjection_faceProj (bdry p)).isSelfAdjoint (flatProj_mul_faceProj bdry p)

omit [Fintype V] [DecidableEq V] in
/-- The unordered product of the flux projectors `B(p)` over a finite subset `s` of faces is the
diagonal projection onto configurations flat on every face in `s`. -/
theorem noncommProd_faceProj_eq_diagonal (bdry : F → List (E × Bool)) (s : Finset F) :
    s.noncommProd (fun p => faceProj (G := G) (bdry p)) (fun _ _ _ _ _ => commute_faceProj _ _) =
      open scoped Classical in
      diagonal fun z => if ∀ p ∈ s, pathHolonomy z (bdry p) = 1 then 1 else 0 := by
  classical
  have hmap :
      s.noncommProd (fun p => faceProj (G := G) (bdry p)) (fun _ _ _ _ _ => commute_faceProj _ _) =
      Matrix.diagonalRingHom (E → G) ℂ
        (s.noncommProd
          (fun p => fun z : E → G => if pathHolonomy z (bdry p) = 1 then (1 : ℂ) else 0)
          (fun _ _ _ _ _ => mul_comm _ _)) := by
    have hm := Finset.map_noncommProd s
      (fun p => fun z : E → G => if pathHolonomy z (bdry p) = 1 then (1 : ℂ) else 0)
      (fun _ _ _ _ _ => mul_comm _ _) (Matrix.diagonalRingHom (E → G) ℂ)
    refine (hm.trans ?_).symm
    exact Finset.noncommProd_congr rfl (fun p _ => by
      simp only [faceProj_def, faceOp_def, Matrix.diagonalRingHom_apply]) _
  rw [hmap, Finset.noncommProd_eq_prod, Matrix.diagonalRingHom_apply]
  congr 1; ext z
  rw [Finset.prod_apply, Finset.prod_boole]

omit [Fintype V] [DecidableEq V] in
/-- The global flatness projector equals the unordered product of all flux projectors `B(p)`. -/
theorem flatProj_eq_noncommProd_faceProj [Fintype F] (bdry : F → List (E × Bool)) :
    flatProj (G := G) bdry =
      Finset.univ.noncommProd (fun p => faceProj (G := G) (bdry p))
        (fun _ _ _ _ _ => commute_faceProj _ _) := by
  rw [noncommProd_faceProj_eq_diagonal, flatProj_def]
  congr 1; ext z
  by_cases hz : IsFlat bdry z
  · rw [ite_eq_left hz, ite_eq_left (fun p _ => hz p)]
  · rw [ite_eq_right hz, ite_eq_right (fun h => hz fun p => h p (Finset.mem_univ p))]

omit [Fintype V] [DecidableEq V] in
theorem commute_gaugeOp_flatProj (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) (a : V → G) :
    Commute (gaugeOp src tgt a) (flatProj (G := G) bdry) := by
  classical
  rw [Commute, SemiconjBy, flatProj, diagonal_mul_gaugeOp]
  congr 2; ext z
  simp [isFlat_gaugePerm_iff src tgt hbdry a z]

theorem commute_gaugeProj_flatProj (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) :
    Commute (gaugeProj G src tgt) (flatProj (G := G) bdry) := by
  rw [gaugeProj_def]
  exact (Commute.sum_left _ _ _ fun a _ => commute_gaugeOp_flatProj src tgt hbdry a).smul_left _

variable (G) in
/-- The joint ground-space operator `P = gaugeProj * flatProj = ∏_v A(v) ∏_p B(p)`. When every
face boundary is a closed walk, `groundProj` is an orthogonal projection
(`isStarProjection_groundProj`). -/
noncomputable def groundProj (src tgt : E → V) (bdry : F → List (E × Bool)) :
    Matrix (E → G) (E → G) ℂ :=
  gaugeProj G src tgt * flatProj bdry

theorem groundProj_def (src tgt : E → V) (bdry : F → List (E × Bool)) :
    groundProj G src tgt bdry = gaugeProj G src tgt * flatProj bdry :=
  (rfl)

/-- If every face boundary is a closed walk, `groundProj` is an orthogonal projection. -/
theorem isStarProjection_groundProj (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) :
    IsStarProjection (groundProj G src tgt bdry) :=
  (isStarProjection_gaugeProj src tgt).mul (isStarProjection_flatProj bdry)
    (commute_gaugeProj_flatProj src tgt hbdry)

/-- If the boundary word of face `p` is a closed walk, `B(p)` absorbs `groundProj` on the left. -/
theorem faceProj_mul_groundProj (src tgt : E → V) {bdry : F → List (E × Bool)} {p : F}
    (hp : (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) :
    faceProj (G := G) (bdry p) * groundProj G src tgt bdry = groundProj G src tgt bdry := by
  have hcomm : Commute (gaugeProj G src tgt) (faceProj (G := G) (bdry p)) := by
    rw [gaugeProj_def]
    exact (Commute.sum_left _ _ _ fun a _ => commute_gaugeOp_faceProj src tgt a hp).smul_left _
  rw [groundProj_def, ← Matrix.mul_assoc, ← hcomm.eq, Matrix.mul_assoc, faceProj_mul_flatProj]

theorem groundProj_mul_faceProj (src tgt : E → V) (bdry : F → List (E × Bool)) (p : F) :
    groundProj G src tgt bdry * faceProj (bdry p) = groundProj G src tgt bdry := by
  rw [groundProj_def, Matrix.mul_assoc, flatProj_mul_faceProj]

variable (G) in
/-- The gauge average of the trivial flat configuration `1 : E → G`. When every face boundary is
a closed walk, it lies in the ground space and witnesses that it is nonzero
(`groundProj_mulVec_trivialGroundState`). -/
noncomputable def trivialGroundState (src tgt : E → V) : (E → G) → ℂ :=
  gaugeProj G src tgt *ᵥ Pi.single 1 1

/-- Defining gauge-average vector formula for `trivialGroundState`. -/
theorem trivialGroundState_def (src tgt : E → V) :
    trivialGroundState G src tgt = gaugeProj G src tgt *ᵥ Pi.single 1 1 :=
  (rfl)

theorem trivialGroundState_apply (src tgt : E → V) (z : E → G) :
    trivialGroundState G src tgt z =
      (Fintype.card (V → G) : ℂ)⁻¹ *
        ((Finset.univ.filter fun a : V → G => gaugePerm src tgt a 1 = z).card : ℂ) := by
  simp only [trivialGroundState, gaugeProj_def, smul_mulVec, sum_mulVec, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, gaugeOp_mulVec_single, Pi.single_apply,
    Finset.sum_boole]
  congr 1; congr 1
  exact congrArg Finset.card (Finset.filter_congr fun a _ => eq_comm)

theorem trivialGroundState_apply_one_re_pos (src tgt : E → V) :
    0 < (trivialGroundState G src tgt 1).re := by
  rw [trivialGroundState_apply]
  have hcard_pos : 0 < (Finset.univ.filter fun a : V → G => gaugePerm src tgt a 1 = 1).card :=
    Finset.card_pos.mpr ⟨1, by simp⟩
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.natCast_re]
  positivity

/-- The explicit vector `trivialGroundState` is nonzero. -/
theorem trivialGroundState_ne_zero (src tgt : E → V) :
    trivialGroundState G src tgt ≠ 0 := by
  intro h
  have hpos := trivialGroundState_apply_one_re_pos (G := G) src tgt
  rw [h] at hpos
  simp at hpos

/-- For arbitrary boundary words, `groundProj` maps the trivial configuration basis vector to
`trivialGroundState`. -/
theorem groundProj_mulVec_single_one (src tgt : E → V) (bdry : F → List (E × Bool)) :
    groundProj G src tgt bdry *ᵥ Pi.single 1 1 = trivialGroundState G src tgt := by
  classical
  rw [groundProj_def, ← mulVec_mulVec, flatProj_mulVec_single, ite_eq_left (isFlat_one bdry),
    trivialGroundState_def]

/-- If every face boundary is a closed walk, `groundProj` fixes `trivialGroundState`. -/
theorem groundProj_mulVec_trivialGroundState (src tgt : E → V)
    {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) :
    groundProj G src tgt bdry *ᵥ trivialGroundState G src tgt =
      trivialGroundState G src tgt := by
  calc groundProj G src tgt bdry *ᵥ trivialGroundState G src tgt
      = (gaugeProj G src tgt * (flatProj bdry * gaugeProj G src tgt)) *ᵥ Pi.single 1 1 := by
          rw [trivialGroundState, groundProj_def, mulVec_mulVec, Matrix.mul_assoc]
    _ = (gaugeProj G src tgt * (gaugeProj G src tgt * flatProj bdry)) *ᵥ Pi.single 1 1 := by
          rw [(commute_gaugeProj_flatProj src tgt hbdry).symm.eq]
    _ = (gaugeProj G src tgt * flatProj bdry) *ᵥ Pi.single 1 1 := by
          rw [← Matrix.mul_assoc, (isStarProjection_gaugeProj src tgt).isIdempotentElem.eq]
    _ = trivialGroundState G src tgt :=
          groundProj_mulVec_single_one src tgt bdry

/-- The ground operator is always nonzero (it maps `Pi.single 1 1` to `trivialGroundState`). -/
theorem groundProj_ne_zero (src tgt : E → V) (bdry : F → List (E × Bool)) :
    groundProj G src tgt bdry ≠ 0 := by
  intro h
  have := groundProj_mulVec_single_one (G := G) src tgt bdry
  rw [h, zero_mulVec] at this
  exact trivialGroundState_ne_zero (G := G) src tgt this.symm

/-- The range of `groundProj` is always nontrivial. -/
theorem range_groundProj_ne_bot (src tgt : E → V) (bdry : F → List (E × Bool)) :
    LinearMap.range (groundProj G src tgt bdry).mulVecLin ≠ ⊥ := by
  intro h
  have hmem : trivialGroundState G src tgt ∈
      LinearMap.range (groundProj G src tgt bdry).mulVecLin :=
    ⟨Pi.single 1 1, groundProj_mulVec_single_one src tgt bdry⟩
  rw [h, Submodule.mem_bot] at hmem
  exact trivialGroundState_ne_zero (G := G) src tgt hmem

/-- `groundProj` equals the unordered product of all vertex projectors `A(v)` times the unordered
product of all flux projectors `B(p)`. -/
theorem groundProj_eq_noncommProd [Fintype F] (src tgt : E → V)
    (bdry : F → List (E × Bool)) :
    groundProj G src tgt bdry =
      Finset.univ.noncommProd (vertexProj G src tgt)
        (fun _ _ _ _ _ => commute_vertexProj src tgt _ _) *
      Finset.univ.noncommProd (fun p => faceProj (G := G) (bdry p))
        (fun _ _ _ _ _ => commute_faceProj _ _) := by
  rw [groundProj_def, gaugeProj_eq_noncommProd_vertexProj, flatProj_eq_noncommProd_faceProj]

theorem vertexProj_mul_groundProj (src tgt : E → V) (bdry : F → List (E × Bool)) (v : V) :
    vertexProj G src tgt v * groundProj G src tgt bdry = groundProj G src tgt bdry := by
  rw [groundProj_def, ← Matrix.mul_assoc, vertexProj_mul_gaugeProj]

theorem groundProj_mul_vertexProj (src tgt : E → V) {bdry : F → List (E × Bool)}
    (hbdry : ∀ p, (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk (bdry p)) (v : V) :
    groundProj G src tgt bdry * vertexProj G src tgt v = groundProj G src tgt bdry := by
  have hP := (isStarProjection_groundProj (G := G) src tgt hbdry).isSelfAdjoint
  have hcomm : Commute (vertexProj G src tgt v) (groundProj G src tgt bdry) :=
    IsSelfAdjoint.commute_of_mul_eq_isSelfAdjoint
      (vertexProj G src tgt v) (groundProj G src tgt bdry) (groundProj G src tgt bdry)
      (isStarProjection_vertexProj src tgt v).isSelfAdjoint hP hP
      (vertexProj_mul_groundProj src tgt bdry v)
  rw [← hcomm.eq, vertexProj_mul_groundProj]

/-- The fixed points of `groundProj` are the vectors fixed by every `A(v)` and every `B(p)`. -/
theorem groundProj_mulVec_eq_self_iff (src tgt : E → V) (bdry : F → List (E × Bool))
    (ψ : (E → G) → ℂ) :
    groundProj G src tgt bdry *ᵥ ψ = ψ ↔
      (∀ v : V, vertexProj G src tgt v *ᵥ ψ = ψ) ∧
      (∀ p : F, faceProj (G := G) (bdry p) *ᵥ ψ = ψ) := by
  rw [groundProj_def,
    (isStarProjection_gaugeProj src tgt).mul_mulVec_eq_self_iff (isStarProjection_flatProj bdry) ψ,
    gaugeProj_mulVec_eq_self_iff, flatProj_mulVec_eq_self_iff]

end GlobalProjectors

end TauCeti.QuantumDoubleModel
