/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.QuantumDoubleModel.Flux
import TauCeti.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic
import TauCeti.RepresentationTheory.GroupAlgebra.Average

/-!
# Flatness and ground projector of the quantum double model

Building on the vertex gauge projectors of `QuantumDoubleModel.Gauge` and the flux projectors of
`QuantumDoubleModel.Flux`, this file defines the flatness predicate `IsFlat`, the global gauge
projector `gaugeProj`, the flatness projector `flatProj`, the joint ground projector `groundProj`,
and the explicit ground-state vector `trivialGroundState`.

For a finite group `G`, finite vertex set `V`, finite edge set `E` with endpoints `src, tgt`, and
a finite face set `F` with closed oriented boundary words `bdry : F → List (OrientedEdge E)`, the
projectors `A(v)` and `B(p)` pairwise commute. Their product is `groundProj = gaugeProj * flatProj`,
where `gaugeProj` is the gauge-group average `|G^V|⁻¹ ∑_a gaugeOp src tgt a`
(`gaugeProj_eq_noncommProd_vertexProj`) and `flatProj` projects onto configurations with trivial
holonomy along every face boundary (`flatProj_eq_noncommProd_faceProj`). The range of `groundProj`
equals the common fixed-point space of all `A(v)` and `B(p)` (`groundProj_mulVec_eq_self_iff`), and
the gauge average `trivialGroundState` of the trivial flat configuration `1 : E → G` is nonzero and
fixed by `groundProj`, proving that the ground space is always nontrivial
(`range_groundProj_ne_bot`).

## References

* A. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Physics 303 (2003), §4,
  formulas (12)–(13); arXiv:quant-ph/9707021v1.
-/

public section

open Matrix

namespace TauCeti.QuantumDoubleModel

variable {V E F G : Type*}

section Flatness

variable [Group G]

/-- A configuration `z : E → G` is *flat* with respect to face boundary words `bdry` if its
holonomy around every face boundary is `1`. -/
def IsFlat (bdry : F → List (OrientedEdge E)) (z : E → G) : Prop :=
  ∀ p : F, pathHolonomy z (bdry p) = 1

theorem isFlat_iff (bdry : F → List (OrientedEdge E)) (z : E → G) :
    IsFlat bdry z ↔ ∀ p : F, pathHolonomy z (bdry p) = 1 :=
  Iff.rfl

@[simp]
theorem isFlat_one (bdry : F → List (OrientedEdge E)) : IsFlat bdry (1 : E → G) :=
  fun p => pathHolonomy_one (bdry p)

/-- Flatness along closed face boundaries is invariant under gauge transformations. -/
theorem isFlat_gaugePerm_iff (src tgt : E → V) {bdry : F → List (OrientedEdge E)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) (a : V → G) (z : E → G) :
    IsFlat bdry (gaugePerm src tgt a z) ↔ IsFlat bdry z :=
  forall_congr' fun p => pathHolonomy_gaugePerm_eq_one_iff src tgt a z (hbdry p)

end Flatness

section GlobalProjectors

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Group G] [Fintype G] [DecidableEq G]

variable (G) in
/-- The global gauge-averaging projector `|G^V|⁻¹ ∑_a gaugeOp src tgt a`. -/
noncomputable def gaugeProj (src tgt : E → V) : Matrix (E → G) (E → G) ℂ :=
  (Fintype.card (V → G) : ℂ)⁻¹ • ∑ a : V → G, gaugeOp src tgt a

theorem gaugeProj_def (src tgt : E → V) :
    gaugeProj G src tgt = (Fintype.card (V → G) : ℂ)⁻¹ • ∑ a : V → G, gaugeOp src tgt a :=
  (rfl)

/-- `gaugeProj` is the image of the averaging idempotent `GroupAlgebra.average` of `ℂ[V → G]`
under `gaugeOp`. -/
theorem gaugeProj_eq_lift_average [Invertible (Fintype.card (V → G) : ℂ)] (src tgt : E → V) :
    gaugeProj G src tgt =
      MonoidAlgebra.lift ℂ _ (V → G) (gaugeOp src tgt) (GroupAlgebra.average ℂ (V → G)) := by
  simp [gaugeProj, GroupAlgebra.average, invOf_eq_inv]

theorem gaugeOp_mul_gaugeProj (src tgt : E → V) (a : V → G) :
    gaugeOp src tgt a * gaugeProj G src tgt = gaugeProj G src tgt := by
  let := invertibleOfNonzero
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero : (Fintype.card (V → G) : ℂ) ≠ 0)
  rw [gaugeProj_eq_lift_average]
  conv_rhs => rw [← GroupAlgebra.mul_average_left ℂ (V → G) a]
  rw [map_mul, MonoidAlgebra.lift_single, one_smul]

theorem gaugeProj_mul_gaugeOp (src tgt : E → V) (a : V → G) :
    gaugeProj G src tgt * gaugeOp src tgt a = gaugeProj G src tgt := by
  let := invertibleOfNonzero
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero : (Fintype.card (V → G) : ℂ) ≠ 0)
  rw [gaugeProj_eq_lift_average]
  conv_rhs => rw [← GroupAlgebra.mul_average_right ℂ (V → G) a]
  rw [map_mul, MonoidAlgebra.lift_single, one_smul]

/-- `gaugeProj` is an orthogonal projection. -/
theorem isStarProjection_gaugeProj (src tgt : E → V) :
    IsStarProjection (gaugeProj G src tgt) := by
  let := invertibleOfNonzero
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero : (Fintype.card (V → G) : ℂ) ≠ 0)
  refine ⟨?_, ?_⟩
  · rw [gaugeProj_eq_lift_average]
    exact (GroupAlgebra.isIdempotentElem_average ℂ (V → G)).map _
  · rw [IsSelfAdjoint, gaugeProj, star_smul, star_sum, star_inv₀, star_natCast]
    simp_rw [star_gaugeOp]
    exact congrArg _ (Equiv.sum_comp (Equiv.inv (V → G)) (gaugeOp src tgt))

/-- The global flatness projector onto configurations with trivial holonomy on every face. -/
noncomputable def flatProj (bdry : F → List (OrientedEdge E)) : Matrix (E → G) (E → G) ℂ :=
  open scoped Classical in
  diagonal fun z => if IsFlat bdry z then 1 else 0

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype G] in
theorem flatProj_def (bdry : F → List (OrientedEdge E)) :
    flatProj (G := G) bdry =
      open scoped Classical in diagonal fun z => if IsFlat bdry z then 1 else 0 :=
  (rfl)

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype G] in
@[simp]
theorem flatProj_apply (bdry : F → List (OrientedEdge E)) (x y : E → G) :
    flatProj (G := G) bdry x y =
      open scoped Classical in if x = y ∧ IsFlat bdry x then 1 else 0 := by
  classical
  by_cases hxy : x = y <;> simp [flatProj, hxy]

omit [Fintype V] [DecidableEq V] in
theorem flatProj_mulVec_single (bdry : F → List (OrientedEdge E)) (z : E → G) :
    flatProj (G := G) bdry *ᵥ Pi.single z 1 =
      open scoped Classical in if IsFlat bdry z then Pi.single z 1 else 0 := by
  classical
  ext x
  by_cases hz : IsFlat bdry z <;> by_cases hx : x = z <;> simp [flatProj, hz, hx]

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype G] in
@[simp]
theorem star_flatProj (bdry : F → List (OrientedEdge E)) :
    star (flatProj (G := G) bdry) = flatProj bdry := by
  classical
  rw [flatProj, star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1; ext z
  by_cases hz : IsFlat bdry z <;> simp [hz]

omit [Fintype V] in
theorem isStarProjection_flatProj (bdry : F → List (OrientedEdge E)) :
    IsStarProjection (flatProj (G := G) bdry) := by
  classical
  refine ⟨?_, by simp [IsSelfAdjoint]⟩
  rw [IsIdempotentElem, flatProj, diagonal_mul_diagonal]
  congr 1; ext z
  by_cases hz : IsFlat bdry z <;> simp [hz]

omit [Fintype V] in
/-- The fixed points of `flatProj` are the vectors fixed by every flux projector `B(p)`. -/
theorem flatProj_mulVec_eq_self_iff (bdry : F → List (OrientedEdge E)) (ψ : (E → G) → ℂ) :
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

omit [Fintype V] in
theorem faceProj_mul_flatProj (bdry : F → List (OrientedEdge E)) (p : F) :
    faceProj (G := G) (bdry p) * flatProj bdry = flatProj bdry := by
  classical
  rw [faceProj_def, faceOp_def, flatProj, diagonal_mul_diagonal]
  congr 1; ext z
  by_cases hf : IsFlat bdry z
  · simp [hf, hf p]
  · simp [hf]

omit [Fintype V] in
theorem flatProj_mul_faceProj (bdry : F → List (OrientedEdge E)) (p : F) :
    flatProj (G := G) bdry * faceProj (bdry p) = flatProj bdry := by
  classical
  rw [flatProj, faceProj_def, faceOp_def, diagonal_mul_diagonal]
  congr 1; ext z
  by_cases hf : IsFlat bdry z
  · simp [hf, hf p]
  · simp [hf]

omit [Fintype V] [DecidableEq V] in
private theorem noncommProd_faceProj_eq_diagonal (bdry : F → List (OrientedEdge E)) (s : Finset F) :
    s.noncommProd (fun p => faceProj (G := G) (bdry p)) (fun _ _ _ _ _ => commute_faceProj _ _) =
      open scoped Classical in
      diagonal fun z => if ∀ p ∈ s, pathHolonomy z (bdry p) = 1 then 1 else 0 := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    rw [show (∅ : Finset F).noncommProd (fun p => faceProj (G := G) (bdry p))
        (fun _ _ _ _ _ => commute_faceProj _ _) = 1 from Finset.noncommProd_empty _ _]
    simp
  | cons p s hp ih =>
    rw [show (Finset.cons p s hp).noncommProd (fun p => faceProj (G := G) (bdry p))
        (fun _ _ _ _ _ => commute_faceProj _ _) =
        faceProj (G := G) (bdry p) * s.noncommProd (fun p => faceProj (G := G) (bdry p))
          (fun _ _ _ _ _ => commute_faceProj _ _) from
      Finset.noncommProd_cons s p _ hp _, ih, faceProj_def, faceOp_def, diagonal_mul_diagonal]
    congr 1; ext z
    by_cases h1 : pathHolonomy z (bdry p) = 1 <;> simp [h1]

omit [Fintype V] [DecidableEq V] in
/-- The global flatness projector equals the unordered product of all flux projectors `B(p)`. -/
theorem flatProj_eq_noncommProd_faceProj [Fintype F] (bdry : F → List (OrientedEdge E)) :
    flatProj (G := G) bdry =
      Finset.univ.noncommProd (fun p => faceProj (G := G) (bdry p))
        (fun _ _ _ _ _ => commute_faceProj _ _) := by
  rw [noncommProd_faceProj_eq_diagonal, flatProj_def]
  congr 1; ext z
  by_cases hz : IsFlat bdry z
  · rw [ite_eq_left hz, ite_eq_left (fun p _ => hz p)]
  · rw [ite_eq_right hz, ite_eq_right (fun h => hz fun p => h p (Finset.mem_univ p))]

omit [Fintype V] [DecidableEq V] in
theorem commute_gaugeOp_flatProj (src tgt : E → V) {bdry : F → List (OrientedEdge E)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) (a : V → G) :
    Commute (gaugeOp src tgt a) (flatProj (G := G) bdry) := by
  classical
  rw [flatProj, gaugeOp_apply, edgeOp_def, permMatrixHom_apply, Commute, SemiconjBy,
    diagonal_mul_permMatrix]
  congr 2; ext z
  refine if_congr ?_ rfl rfl
  have hz_eq : (edgePerm (gaugeToEdge src tgt a))⁻¹.symm z = gaugePerm src tgt a z := by
    ext e
    simp [Equiv.Perm.inv_def]
  rw [hz_eq]
  exact (isFlat_gaugePerm_iff src tgt hbdry a z).symm

theorem commute_gaugeProj_flatProj (src tgt : E → V) {bdry : F → List (OrientedEdge E)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) :
    Commute (gaugeProj G src tgt) (flatProj (G := G) bdry) := by
  rw [gaugeProj_def]
  exact (Commute.sum_left _ _ _ fun a _ => commute_gaugeOp_flatProj src tgt hbdry a).smul_left _

variable (G) in
/-- The joint ground-space projector `P = gaugeProj * flatProj = ∏_v A(v) ∏_p B(p)`. -/
noncomputable def groundProj (src tgt : E → V) (bdry : F → List (OrientedEdge E)) :
    Matrix (E → G) (E → G) ℂ :=
  gaugeProj G src tgt * flatProj bdry

theorem groundProj_def (src tgt : E → V) (bdry : F → List (OrientedEdge E)) :
    groundProj G src tgt bdry = gaugeProj G src tgt * flatProj bdry :=
  (rfl)

theorem isStarProjection_groundProj (src tgt : E → V) {bdry : F → List (OrientedEdge E)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) :
    IsStarProjection (groundProj G src tgt bdry) :=
  (isStarProjection_gaugeProj src tgt).mul (isStarProjection_flatProj bdry)
    (commute_gaugeProj_flatProj src tgt hbdry)

theorem faceProj_mul_groundProj (src tgt : E → V) {bdry : F → List (OrientedEdge E)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) (p : F) :
    faceProj (G := G) (bdry p) * groundProj G src tgt bdry = groundProj G src tgt bdry := by
  rw [groundProj_def, (commute_gaugeProj_flatProj src tgt hbdry).eq, ← Matrix.mul_assoc,
    faceProj_mul_flatProj]

theorem groundProj_mul_faceProj (src tgt : E → V) (bdry : F → List (OrientedEdge E)) (p : F) :
    groundProj G src tgt bdry * faceProj (bdry p) = groundProj G src tgt bdry := by
  rw [groundProj_def, Matrix.mul_assoc, flatProj_mul_faceProj]

variable (G) in
/-- The gauge average of the trivial flat configuration `1 : E → G`, witnessing that the ground
space is always nonzero. -/
noncomputable def trivialGroundState (src tgt : E → V) : (E → G) → ℂ :=
  gaugeProj G src tgt *ᵥ Pi.single 1 1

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
  have hre : ((Fintype.card (V → G) : ℂ)⁻¹ *
      ((Finset.univ.filter fun a : V → G => gaugePerm src tgt a 1 = 1).card : ℂ)).re =
      (Fintype.card (V → G) : ℝ)⁻¹ *
        ((Finset.univ.filter fun a : V → G => gaugePerm src tgt a 1 = 1).card : ℝ) := by
    rw [show (Fintype.card (V → G) : ℂ)⁻¹ *
        ((Finset.univ.filter fun a : V → G => gaugePerm src tgt a 1 = 1).card : ℂ) =
        (((Fintype.card (V → G) : ℝ)⁻¹ *
          ((Finset.univ.filter fun a : V → G => gaugePerm src tgt a 1 = 1).card : ℝ) : ℝ) : ℂ) by
      push_cast; rfl, Complex.ofReal_re]
  rw [hre]
  positivity

theorem trivialGroundState_ne_zero (src tgt : E → V) :
    trivialGroundState G src tgt ≠ 0 := by
  intro h
  have hpos := trivialGroundState_apply_one_re_pos (G := G) src tgt
  rw [h] at hpos
  simp at hpos

theorem groundProj_mulVec_trivialGroundState (src tgt : E → V)
    {bdry : F → List (OrientedEdge E)} (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) :
    groundProj G src tgt bdry *ᵥ trivialGroundState G src tgt =
      trivialGroundState G src tgt := by
  have hflat : flatProj (G := G) bdry *ᵥ Pi.single 1 1 = Pi.single 1 1 := by
    classical
    rw [flatProj_mulVec_single, ite_eq_left (isFlat_one bdry)]
  calc groundProj G src tgt bdry *ᵥ trivialGroundState G src tgt
      = (gaugeProj G src tgt * (flatProj bdry * gaugeProj G src tgt)) *ᵥ Pi.single 1 1 := by
          rw [trivialGroundState, groundProj_def, mulVec_mulVec, Matrix.mul_assoc]
    _ = (gaugeProj G src tgt * (gaugeProj G src tgt * flatProj bdry)) *ᵥ Pi.single 1 1 := by
          rw [(commute_gaugeProj_flatProj src tgt hbdry).symm.eq]
    _ = (gaugeProj G src tgt * flatProj bdry) *ᵥ Pi.single 1 1 := by
          rw [← Matrix.mul_assoc, (isStarProjection_gaugeProj src tgt).isIdempotentElem.eq]
    _ = gaugeProj G src tgt *ᵥ (flatProj bdry *ᵥ Pi.single 1 1) := by
          rw [← mulVec_mulVec]
    _ = trivialGroundState G src tgt := by
          rw [hflat, trivialGroundState]

/-- The ground projector is always nonzero (it fixes `trivialGroundState`). -/
theorem groundProj_ne_zero (src tgt : E → V) {bdry : F → List (OrientedEdge E)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) :
    groundProj G src tgt bdry ≠ 0 := by
  intro h
  have := groundProj_mulVec_trivialGroundState (G := G) src tgt hbdry
  rw [h, zero_mulVec] at this
  exact trivialGroundState_ne_zero (G := G) src tgt this.symm

/-- The ground space `range P` is always nontrivial. -/
theorem range_groundProj_ne_bot (src tgt : E → V) {bdry : F → List (OrientedEdge E)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) :
    LinearMap.range (groundProj G src tgt bdry).mulVecLin ≠ ⊥ := by
  intro h
  have hmem : trivialGroundState G src tgt ∈
      LinearMap.range (groundProj G src tgt bdry).mulVecLin :=
    ⟨trivialGroundState G src tgt, groundProj_mulVec_trivialGroundState src tgt hbdry⟩
  rw [h, Submodule.mem_bot] at hmem
  exact trivialGroundState_ne_zero (G := G) src tgt hmem

section WithDecidableEqV

theorem vertexOp_mul_gaugeProj (src tgt : E → V) (v : V) (g : G) :
    vertexOp src tgt v g * gaugeProj G src tgt = gaugeProj G src tgt := by
  rw [vertexOp_def]
  exact gaugeOp_mul_gaugeProj src tgt _

theorem vertexProj_mul_gaugeProj (src tgt : E → V) (v : V) :
    vertexProj G src tgt v * gaugeProj G src tgt = gaugeProj G src tgt := by
  rw [vertexProj_def, Matrix.smul_mul, Finset.sum_mul]
  simp_rw [vertexOp_mul_gaugeProj, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

theorem gaugeProj_mul_vertexProj (src tgt : E → V) (v : V) :
    gaugeProj G src tgt * vertexProj G src tgt v = gaugeProj G src tgt := by
  rw [vertexProj_def, Matrix.mul_smul, Finset.mul_sum]
  simp_rw [vertexOp_def, gaugeProj_mul_gaugeOp, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

/-- The fixed points of `gaugeProj` are the vectors fixed by every vertex projector `A(v)`. -/
theorem gaugeProj_mulVec_eq_self_iff (src tgt : E → V) (ψ : (E → G) → ℂ) :
    gaugeProj G src tgt *ᵥ ψ = ψ ↔ ∀ v : V, vertexProj G src tgt v *ᵥ ψ = ψ := by
  constructor
  · intro h v
    rw [← h, mulVec_mulVec, vertexProj_mul_gaugeProj]
  · intro h
    have hfix : ∀ a : V → G, gaugeOp src tgt a *ᵥ ψ = ψ := by
      intro a
      rw [gaugeOp_eq_noncommProd src tgt a]
      have haux : ∀ s : Finset V,
          s.noncommProd (fun v => vertexOp src tgt v (a v))
            (fun _ _ _ _ hvw => commute_vertexOp src tgt hvw _ _) *ᵥ ψ = ψ := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          rw [show (∅ : Finset V).noncommProd (fun v => vertexOp src tgt v (a v))
              (fun _ _ _ _ hvw => commute_vertexOp src tgt hvw _ _) = 1 from
            Finset.noncommProd_empty _ _, one_mulVec]
        | cons v s hv ih =>
          rw [show (Finset.cons v s hv).noncommProd (fun v => vertexOp src tgt v (a v))
              (fun _ _ _ _ hvw => commute_vertexOp src tgt hvw _ _) =
              vertexOp src tgt v (a v) * s.noncommProd (fun v => vertexOp src tgt v (a v))
                (fun _ _ _ _ hvw => commute_vertexOp src tgt hvw _ _) from
            Finset.noncommProd_cons s v _ hv _, ← mulVec_mulVec, ih,
            (vertexProj_mulVec_eq_self_iff src tgt v ψ).mp (h v)]
      exact haux Finset.univ
    rw [gaugeProj_def, smul_mulVec, sum_mulVec]
    simp_rw [hfix, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

private theorem sum_vertexOp_mul_gaugeOp_filter (src tgt : E → V) {v : V} {s : Finset V}
    (hv : v ∉ s) :
    (∑ g : G, ∑ a ∈ Finset.univ.filter (fun a : V → G => ∀ u ∉ s, a u = 1),
        vertexOp src tgt v g * gaugeOp src tgt a) =
      ∑ b ∈ Finset.univ.filter (fun a : V → G => ∀ u ∉ insert v s, a u = 1),
        gaugeOp src tgt b := by
  have heq : (∑ g : G, ∑ a ∈ Finset.univ.filter (fun a : V → G => ∀ u ∉ s, a u = 1),
      vertexOp src tgt v g * gaugeOp src tgt a) =
      ∑ p ∈ (Finset.univ : Finset G) ×ˢ
        Finset.univ.filter (fun a : V → G => ∀ u ∉ s, a u = 1),
        gaugeOp src tgt (Pi.mulSingle v p.1 * p.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => ?_
    rw [vertexOp_def, ← map_mul]
  rw [heq]
  refine Finset.sum_bij (fun p _ => Pi.mulSingle v p.1 * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨g, a⟩ hp
    have ha : ∀ u ∉ s, a u = 1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩
    have huv : u ≠ v := fun h => hu (by simp [h])
    have hus : u ∉ s := fun h => hu (Finset.mem_insert_of_mem h)
    simp [Pi.mulSingle_eq_of_ne huv, ha u hus]
  · intro ⟨g₁, a₁⟩ hp₁ ⟨g₂, a₂⟩ hp₂ h
    have ha₁ : ∀ u ∉ s, a₁ u = 1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2
    have ha₂ : ∀ u ∉ s, a₂ u = 1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2
    have hg : g₁ = g₂ := by simpa [ha₁ v hv, ha₂ v hv] using congrFun h v
    subst hg
    refine Prod.ext rfl (funext fun u => ?_)
    by_cases huv : u = v
    · subst huv; simp [ha₁ u hv, ha₂ u hv]
    · simpa [Pi.mulSingle_eq_of_ne huv] using congrFun h u
  · intro b hb
    have hb' : ∀ u ∉ insert v s, b u = 1 := (Finset.mem_filter.mp hb).2
    refine ⟨(b v, Function.update b v 1), Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩⟩, funext fun u => ?_⟩
    · by_cases huv : u = v
      · subst huv; simp
      · simp [Function.update_of_ne huv, hb' u (by simp [huv, hu])]
    · by_cases huv : u = v
      · subst huv; simp
      · simp [Pi.mulSingle_eq_of_ne huv, Function.update_of_ne huv]

private theorem noncommProd_vertexProj_eq_sum (src tgt : E → V) (s : Finset V) :
    s.noncommProd (vertexProj G src tgt) (fun _ _ _ _ _ => commute_vertexProj src tgt _ _) =
      ((Fintype.card G : ℂ)⁻¹ ^ s.card) •
        ∑ a ∈ Finset.univ.filter (fun a : V → G => ∀ v ∉ s, a v = 1), gaugeOp src tgt a := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [show (∅ : Finset V).noncommProd (vertexProj G src tgt)
        (fun _ _ _ _ _ => commute_vertexProj src tgt _ _) = 1 from Finset.noncommProd_empty _ _]
    simp only [Finset.card_empty, pow_zero, one_smul]
    have hfilt : Finset.univ.filter (fun a : V → G => ∀ v ∉ (∅ : Finset V), a v = 1) = {1} := by
      ext a
      simp [funext_iff]
    rw [hfilt, Finset.sum_singleton, map_one]
  | cons v s hv ih =>
    rw [show (Finset.cons v s hv).noncommProd (vertexProj G src tgt)
        (fun _ _ _ _ _ => commute_vertexProj src tgt _ _) =
        vertexProj G src tgt v * s.noncommProd (vertexProj G src tgt)
          (fun _ _ _ _ _ => commute_vertexProj src tgt _ _) from
      Finset.noncommProd_cons s v _ hv _, Finset.cons_eq_insert, ih,
      Finset.card_insert_of_notMem hv, pow_succ, Matrix.mul_smul, vertexProj_def,
      Matrix.smul_mul, smul_smul, Finset.sum_mul, mul_comm ((Fintype.card G : ℂ)⁻¹ ^ s.card)]
    congr 1
    rw [show (∑ g : G, vertexOp src tgt v g *
        ∑ a ∈ Finset.univ.filter (fun a : V → G => ∀ u ∉ s, a u = 1), gaugeOp src tgt a) =
        ∑ g : G, ∑ a ∈ Finset.univ.filter (fun a : V → G => ∀ u ∉ s, a u = 1),
          vertexOp src tgt v g * gaugeOp src tgt a from
      Finset.sum_congr rfl fun g _ => Finset.mul_sum _ _ _]
    exact sum_vertexOp_mul_gaugeOp_filter src tgt hv

/-- The global gauge projector equals the unordered product of all vertex projectors `A(v)`. -/
theorem gaugeProj_eq_noncommProd_vertexProj (src tgt : E → V) :
    gaugeProj G src tgt =
      Finset.univ.noncommProd (vertexProj G src tgt)
        (fun _ _ _ _ _ => commute_vertexProj src tgt _ _) := by
  rw [noncommProd_vertexProj_eq_sum]
  simp [gaugeProj_def, inv_pow]

theorem groundProj_eq_noncommProd [Fintype F] (src tgt : E → V)
    (bdry : F → List (OrientedEdge E)) :
    groundProj G src tgt bdry =
      Finset.univ.noncommProd (vertexProj G src tgt)
        (fun _ _ _ _ _ => commute_vertexProj src tgt _ _) *
      Finset.univ.noncommProd (fun p => faceProj (G := G) (bdry p))
        (fun _ _ _ _ _ => commute_faceProj _ _) := by
  rw [groundProj_def, gaugeProj_eq_noncommProd_vertexProj, flatProj_eq_noncommProd_faceProj]

theorem vertexProj_mul_groundProj (src tgt : E → V) (bdry : F → List (OrientedEdge E)) (v : V) :
    vertexProj G src tgt v * groundProj G src tgt bdry = groundProj G src tgt bdry := by
  rw [groundProj_def, ← Matrix.mul_assoc, vertexProj_mul_gaugeProj]

theorem groundProj_mul_vertexProj (src tgt : E → V) {bdry : F → List (OrientedEdge E)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) (v : V) :
    groundProj G src tgt bdry * vertexProj G src tgt v = groundProj G src tgt bdry := by
  have h1 : Commute (vertexProj G src tgt v) (flatProj (G := G) bdry) := by
    rw [vertexProj_def]
    refine (Commute.sum_left _ _ _ fun g _ => ?_).smul_left _
    rw [vertexOp_def]
    exact commute_gaugeOp_flatProj src tgt hbdry _
  rw [groundProj_def, Matrix.mul_assoc, ← h1.eq, ← Matrix.mul_assoc, gaugeProj_mul_vertexProj]

/-- The fixed points of `groundProj` are the vectors fixed by every `A(v)` and every `B(p)`. -/
theorem groundProj_mulVec_eq_self_iff (src tgt : E → V) {bdry : F → List (OrientedEdge E)}
    (hbdry : ∀ p, IsClosedWalk src tgt (bdry p)) (ψ : (E → G) → ℂ) :
    groundProj G src tgt bdry *ᵥ ψ = ψ ↔
      (∀ v : V, vertexProj G src tgt v *ᵥ ψ = ψ) ∧
      (∀ p : F, faceProj (G := G) (bdry p) *ᵥ ψ = ψ) := by
  constructor
  · intro h
    refine ⟨fun v => ?_, fun p => ?_⟩
    · rw [← h, mulVec_mulVec, vertexProj_mul_groundProj]
    · rw [← h, mulVec_mulVec, faceProj_mul_groundProj src tgt hbdry p]
  · rintro ⟨hv, hf⟩
    rw [groundProj_def, ← mulVec_mulVec,
      (flatProj_mulVec_eq_self_iff bdry ψ).mpr hf,
      (gaugeProj_mulVec_eq_self_iff src tgt ψ).mpr hv]

end WithDecidableEqV

end GlobalProjectors

end TauCeti.QuantumDoubleModel
