/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Exponential
public import TauCeti.Analysis.CStarAlgebra.Projection.Equivalence
public import TauCeti.Topology.Algebra.Star.StarProjection
import TauCeti.Analysis.CStarAlgebra.CStarMatrix.Block.Norm
import TauCeti.Analysis.CStarAlgebra.Projection.Perturbation

/-!
# Stabilization and paths for projection equivalence

Stabilization results for `CStarMatrix.MurrayVonNeumannEquiv`
(`TauCeti.Analysis.CStarAlgebra.Projection.Equivalence`; descent from `Unitization R A` for a
commutative star semiring `R` acting compatibly on `A` is in
`TauCeti.Analysis.CStarAlgebra.Projection.Unitization`):
* over `[Ring A] [StarRing A]`, the self-adjoint unitary `stabilizedConjUnitary` sending
  `blockSum p 0` to `blockSum 0 q` (`isUnitarilyEquivalent_blockSum`,
  `isUnitarilyEquivalent_blockSum_iff`);
* over a star-ordered unital C⋆-algebra, `stabilizedConjUnitaryPath`,
  `expUnitary_conj_blockSum_eq_stabilizedProjRot`, and `exists_joined_one_unitary_conj_blockSum_eq`;
* over `[NonUnitalCStarAlgebra A]`, `stabilizedProjPath` (`joinedIn_blockSum`,
  `joinedIn_blockSum_iff`, `Matrix.IsMurrayVonNeumannEquivalent.exists_path_fromBlocks`).

Main constructors: `CStarMatrix.stabilizedNegProj`, `CStarMatrix.stabilizedProjRot`; plus
`CStarMatrix.IsPartialIsometry.stabilizedConjUnitary`, `stabilizedConjUnitaryPath`,
`stabilizedConjUnitaryPath_conj`, `expUnitary_conj_blockSum_eq_stabilizedProjRot`,
`stabilizedProjPath`. Reference: Blackadar, *K-Theory for Operator Algebras*, 2nd ed., §4.6, §5.1.
-/

public section

noncomputable section
open scoped Matrix ComplexOrder
namespace CStarMatrix
variable {k l m n o R A : Type*}

namespace IsPartialIsometry
private theorem ofMatrix_symm_mul_conjTranspose_self [Fintype n] [NonUnitalNonAssocSemiring A]
    [Star A] {v : CStarMatrix n m A} {p : CStarMatrix m m A} (hp : v.conjTranspose * v = p) :
    (ofMatrix.symm v)ᴴ * ofMatrix.symm v = ofMatrix.symm p := by
  simpa only [ofMatrix_symm_mul, ofMatrix_symm_conjTranspose] using congrArg ofMatrix.symm hp
private theorem ofMatrix_symm_self_mul_conjTranspose [Fintype m] [NonUnitalNonAssocSemiring A]
    [Star A] {v : CStarMatrix n m A} {q : CStarMatrix n n A} (hq : v * v.conjTranspose = q) :
    ofMatrix.symm v * (ofMatrix.symm v)ᴴ = ofMatrix.symm q := by
  simpa only [ofMatrix_symm_mul, ofMatrix_symm_conjTranspose] using congrArg ofMatrix.symm hq
private theorem ofMatrix_symm_mul_conjTranspose_mul_self [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring A] [Star A] {v : CStarMatrix n m A} (hv : v.IsPartialIsometry) :
    ofMatrix.symm v * (ofMatrix.symm v)ᴴ * ofMatrix.symm v = ofMatrix.symm v := by
  simpa only [ofMatrix_symm_mul, ofMatrix_symm_conjTranspose] using
    congrArg ofMatrix.symm hv.mul_conjTranspose_mul_self
section
variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Ring A] [StarRing A]
  {v : CStarMatrix n m A} {p : CStarMatrix m m A} {q : CStarMatrix n n A}
  (hv : v.IsPartialIsometry) (hp : v.conjTranspose * v = p) (hq : v * v.conjTranspose = q)
include hv hp hq
/-- Self-adjoint unitary `fromBlocks (1 - p) vᴴ v (1 - q)` sending `p ⊕ 0` to `0 ⊕ q`. -/
def stabilizedConjUnitary : unitary (CStarMatrix (m ⊕ n) (m ⊕ n) A) :=
  ⟨fromBlocks (1 - p) v.conjTranspose v (1 - q), ofMatrix_symm_mem_unitary_iff.mp <| by
    simpa only [ofMatrix_symm_fromBlocks, ofMatrix_symm_sub, ofMatrix_symm_one,
      ofMatrix_symm_conjTranspose] using Matrix.fromBlocks_one_sub_mem_unitary_of_mul_eq
        (ofMatrix_symm_mul_conjTranspose_mul_self hv)
        (ofMatrix_symm_mul_conjTranspose_self hp)
        (ofMatrix_symm_self_mul_conjTranspose hq)⟩
@[simp] theorem coe_stabilizedConjUnitary : ((hv.stabilizedConjUnitary hp hq : unitary _) :
    CStarMatrix (m ⊕ n) (m ⊕ n) A) = fromBlocks (1 - p) v.conjTranspose v (1 - q) := (rfl)
/-- The stabilized conjugating unitary `stabilizedConjUnitary` is self-adjoint. -/
theorem isSelfAdjoint_stabilizedConjUnitary :
    IsSelfAdjoint ((hv.stabilizedConjUnitary hp hq : unitary _) : CStarMatrix (m ⊕ n) (m ⊕ n) A) :=
  isSelfAdjoint_ofMatrix_symm_iff.mp <| by
    simpa only [coe_stabilizedConjUnitary, ofMatrix_symm_fromBlocks, ofMatrix_symm_sub,
      ofMatrix_symm_one, ofMatrix_symm_conjTranspose] using
      Matrix.isSelfAdjoint_fromBlocks_one_sub_of_mul_eq
        (ofMatrix_symm_mul_conjTranspose_self hp)
        (ofMatrix_symm_self_mul_conjTranspose hq)
/-- `stabilizedConjUnitary` conjugates `blockSum p 0` to `blockSum 0 q`. -/
theorem stabilizedConjUnitary_conj :
    (hv.stabilizedConjUnitary hp hq : CStarMatrix (m ⊕ n) (m ⊕ n) A) * blockSum p 0 *
      star (hv.stabilizedConjUnitary hp hq : CStarMatrix (m ⊕ n) (m ⊕ n) A) = blockSum 0 q :=
  ofMatrix.symm.injective <| by
    simpa only [coe_stabilizedConjUnitary, ofMatrix_symm_mul, ofMatrix_symm_star,
      ofMatrix_symm_fromBlocks, ofMatrix_symm_blockSum, ofMatrix_symm_sub, ofMatrix_symm_one,
      ofMatrix_symm_zero, ofMatrix_symm_conjTranspose, ← Matrix.star_eq_conjTranspose] using
      Matrix.fromBlocks_one_sub_mul_fromBlocks_mul_star_of_mul_eq
        (ofMatrix_symm_mul_conjTranspose_mul_self hv)
        (ofMatrix_symm_mul_conjTranspose_self hp)
        (ofMatrix_symm_self_mul_conjTranspose hq)
end
end IsPartialIsometry

section
variable (v : CStarMatrix n m A) (p : CStarMatrix m m A) (q : CStarMatrix n n A)
/-- Unit-free `(2⁻¹ : ℝ) • fromBlocks p (-v.conjTranspose) (-v) q`, defined with
`[Neg A] [Star A] [SMul ℝ A]`. Over a unital star ring with real action it equals
`(2⁻¹ : ℝ) • (1 - stabilizedConjUnitary)`; under real star-algebra scalar hypotheses it is a
star projection (`isStarProjection_stabilizedNegProj`). -/
def stabilizedNegProj [Neg A] [Star A] [SMul ℝ A] : CStarMatrix (m ⊕ n) (m ⊕ n) A :=
  (2⁻¹ : ℝ) • fromBlocks p (-v.conjTranspose) (-v) q
theorem stabilizedNegProj_def [Neg A] [Star A] [SMul ℝ A] :
    stabilizedNegProj v p q = (2⁻¹ : ℝ) • fromBlocks p (-v.conjTranspose) (-v) q := (rfl)
/-- Unit-free rotation curve
`fromBlocks ((c ^ 2) • p) ((I * s * c) • vᴴ) ((-I * s * c) • v) ((s ^ 2) • q)`
(`c = cos (π * t / 2)`, `s = sin (π * t / 2)`), joining `blockSum p 0` to `blockSum 0 q`. -/
def stabilizedProjRot [Star A] [SMul ℂ A] (t : ℝ) : CStarMatrix (m ⊕ n) (m ⊕ n) A :=
  let c : ℂ := ↑(Real.cos (Real.pi * t / 2)); let s : ℂ := ↑(Real.sin (Real.pi * t / 2))
  fromBlocks ((c ^ 2) • p) ((Complex.I * s * c) • v.conjTranspose)
    ((-Complex.I * s * c) • v) ((s ^ 2) • q)
theorem stabilizedProjRot_def [Star A] [SMul ℂ A] (t : ℝ) : stabilizedProjRot v p q t =
    fromBlocks (((Real.cos (Real.pi * t / 2) : ℂ) ^ 2) • p)
      ((Complex.I * ↑(Real.sin (Real.pi * t / 2)) * ↑(Real.cos (Real.pi * t / 2))) •
        v.conjTranspose)
      ((-Complex.I * ↑(Real.sin (Real.pi * t / 2)) * ↑(Real.cos (Real.pi * t / 2))) • v)
      (((Real.sin (Real.pi * t / 2) : ℂ) ^ 2) • q) := (rfl)
private def stabilizedProjRotRows [SMul ℂ A] (t : ℝ) : CStarMatrix (m ⊕ n) m A :=
  fromRows ((Real.cos (Real.pi * t / 2) : ℂ) • p) ((-Complex.I * ↑(Real.sin (Real.pi * t / 2))) • v)
@[simp] theorem stabilizedProjRot_zero [Zero A] [Star A] [MulActionWithZero ℂ A] :
    stabilizedProjRot v p q 0 = blockSum p 0 := by
  ext (_ | _) (_ | _) <;> simp [stabilizedProjRot]
@[simp] theorem stabilizedProjRot_one [Zero A] [Star A] [MulActionWithZero ℂ A] :
    stabilizedProjRot v p q 1 = blockSum 0 q := by
  ext (_ | _) (_ | _) <;> simp [stabilizedProjRot]
/-- Midpoint value of `stabilizedProjRot v p q` at `t = 1 / 2`. -/
theorem stabilizedProjRot_half [Star A] [SMul ℂ A] : stabilizedProjRot v p q (1 / 2) =
    fromBlocks ((2⁻¹ : ℂ) • p) ((Complex.I / 2) • v.conjTranspose)
      ((-Complex.I / 2) • v) ((2⁻¹ : ℂ) • q) := by
  have hs : (Real.sin (Real.pi / 4) : ℂ) = Real.cos (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hc2 : (Real.cos (Real.pi / 4) : ℂ) ^ 2 = 2⁻¹ := by
    rw [Real.cos_pi_div_four, ← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [stabilizedProjRot_def, show Real.pi * (1 / 2) / 2 = Real.pi / 4 by ring, hs, hc2]
  refine fromBlocks_inj.mpr ⟨rfl, ?_, ?_, rfl⟩ <;>
    · congr 1; rw [mul_assoc, ← sq, hc2]; ring
/-- `stabilizedProjRot v p q` is continuous on `ℝ` for any (possibly non-unital) C⋆-algebra `A`. -/
@[fun_prop] theorem continuous_stabilizedProjRot [NonUnitalCStarAlgebra A] :
    Continuous (stabilizedProjRot v p q) := by unfold stabilizedProjRot; fun_prop
end

namespace IsPartialIsometry
variable [Fintype m] [Fintype n] {v : CStarMatrix n m A}
  {p : CStarMatrix m m A} {q : CStarMatrix n n A}
/-- Over a unital star-ring with real scalar action, `stabilizedNegProj` is
`2⁻¹ • (1 - stabilizedConjUnitary)`. -/
theorem stabilizedNegProj_eq_half_one_sub [DecidableEq m] [DecidableEq n] [Ring A] [StarRing A]
    [SMul ℝ A] (hv : v.IsPartialIsometry) (hp : v.conjTranspose * v = p)
    (hq : v * v.conjTranspose = q) : stabilizedNegProj v p q =
      (2⁻¹ : ℝ) • (1 - (hv.stabilizedConjUnitary hp hq : CStarMatrix (m ⊕ n) (m ⊕ n) A)) := by
  rw [stabilizedNegProj_def, coe_stabilizedConjUnitary, ← fromBlocks_one, fromBlocks_sub]; simp
/-- `stabilizedNegProj v p q` is a star projection when `v` is a partial isometry with initial
projection `p = v.conjTranspose * v` and final projection `q = v * v.conjTranspose`, assuming
compatible real star-algebra scalar hypotheses (`Module ℝ A`, `IsScalarTower ℝ A A`,
`SMulCommClass ℝ A A`, `StarModule ℝ A`) rather than bare `[SMul ℝ A]`. -/
theorem isStarProjection_stabilizedNegProj [NonUnitalRing A] [StarRing A] [Module ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [StarModule ℝ A] (hv : v.IsPartialIsometry)
    (hp : v.conjTranspose * v = p) (hq : v * v.conjTranspose = q) :
    IsStarProjection (stabilizedNegProj v p q) := by
  have hp_proj : IsStarProjection p := hp ▸ hv.isStarProjection_conjTranspose_mul_self
  have hq_proj : IsStarProjection q := hq ▸ hv.isStarProjection_mul_conjTranspose_self
  refine ⟨?_, by simp [isSelfAdjoint_iff, stabilizedNegProj_def, hp_proj.isSelfAdjoint.star_eq,
    hq_proj.isSelfAdjoint.star_eq]⟩
  rw [IsIdempotentElem, stabilizedNegProj_def, CStarMatrix.smul_mul_smul, fromBlocks_mul]
  simp only [CStarMatrix.neg_mul, CStarMatrix.mul_neg, neg_neg, hp_proj.isIdempotentElem.eq,
    hq_proj.isIdempotentElem.eq, hp, hq, hv.mul_eq_self_of_conjTranspose_mul_self_eq hp,
    hv.mul_conjTranspose_eq_of_conjTranspose_mul_self_eq hp,
    hv.mul_eq_self_of_mul_conjTranspose_self_eq hq,
    hv.conjTranspose_mul_eq_of_mul_conjTranspose_self_eq hq, ← two_smul ℝ, fromBlocks_smul,
    smul_neg, smul_smul]; norm_num
private theorem stabilizedNegProj_mul_fromRows_zero [NonUnitalRing A] [StarRing A] [Module ℝ A]
    [IsScalarTower ℝ A A] (hv : v.IsPartialIsometry) (hp : v.conjTranspose * v = p) :
    stabilizedNegProj v p q * fromRows p (0 : CStarMatrix n m A) = (2⁻¹ : ℝ) • fromRows p (-v) := by
  have hp_idem : p * p = p := (hp ▸ hv.isStarProjection_conjTranspose_mul_self).isIdempotentElem.eq
  rw [stabilizedNegProj_def, CStarMatrix.smul_mul, fromBlocks_mul_fromRows]
  simp [hp_idem, hv.mul_eq_self_of_conjTranspose_mul_self_eq hp]
section
variable [NonUnitalSemiring A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [StarModule ℂ A] (hv : v.IsPartialIsometry) (hp : v.conjTranspose * v = p)
include hv hp
private theorem stabilizedProjRotRows_mul_conjTranspose (hq : v * v.conjTranspose = q) (t : ℝ) :
    stabilizedProjRotRows v p t * (stabilizedProjRotRows v p t).conjTranspose =
      stabilizedProjRot v p q t := by
  have hp_proj : IsStarProjection p := hp ▸ hv.isStarProjection_conjTranspose_mul_self
  rw [stabilizedProjRotRows, fromRows_mul_conjTranspose_fromRows, stabilizedProjRot_def]
  refine fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
  · simp only [conjTranspose_smul, hp_proj.isSelfAdjoint.conjTranspose_eq, Complex.star_def,
      Complex.conj_ofReal, CStarMatrix.smul_mul_smul, hp_proj.isIdempotentElem.eq]; congr 1; ring
  · simp only [conjTranspose_smul, star_mul, star_neg, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, neg_neg, CStarMatrix.smul_mul_smul,
      hv.mul_conjTranspose_eq_of_conjTranspose_mul_self_eq hp]; congr 1; ring
  · simp only [conjTranspose_smul, hp_proj.isSelfAdjoint.conjTranspose_eq, Complex.star_def,
      Complex.conj_ofReal, CStarMatrix.smul_mul_smul,
      hv.mul_eq_self_of_conjTranspose_mul_self_eq hp]
  · simp only [conjTranspose_smul, star_mul, star_neg, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, neg_neg, CStarMatrix.smul_mul_smul, hq]
    congr 1; linear_combination -(Real.sin (Real.pi * t / 2) : ℂ) ^ 2 * Complex.I_sq
private theorem isPartialIsometry_stabilizedProjRotRows (t : ℝ) :
    (stabilizedProjRotRows v p t).IsPartialIsometry := by
  have hp_proj : IsStarProjection p := hp ▸ hv.isStarProjection_conjTranspose_mul_self
  set c : ℂ := ↑(Real.cos (Real.pi * t / 2)); set s : ℂ := ↑(Real.sin (Real.pi * t / 2))
  have htrig : c * c + s * Complex.I * (-Complex.I * s) = 1 := by
    linear_combination (by simp [c, s] : c ^ 2 + s ^ 2 = 1) - s ^ 2 * Complex.I_sq
  have hinit : (stabilizedProjRotRows v p t).conjTranspose * stabilizedProjRotRows v p t = p := by
    rw [stabilizedProjRotRows, conjTranspose_fromRows_mul_fromRows]
    simp only [conjTranspose_smul, hp_proj.isSelfAdjoint.conjTranspose_eq, star_mul, star_neg,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_neg, CStarMatrix.smul_mul_smul,
      hp_proj.isIdempotentElem.eq, hp, ← add_smul]
    simpa only [c, s, one_smul] using congrArg (fun z : ℂ => z • p) htrig
  have hsupp : stabilizedProjRotRows v p t * p = stabilizedProjRotRows v p t := by
    rw [stabilizedProjRotRows, fromRows_mul]
    simp [hp_proj.isIdempotentElem.eq, hv.mul_eq_self_of_conjTranspose_mul_self_eq hp]
  rw [isPartialIsometry_iff, mul_assoc_rectangular, hinit, hsupp]
/-- Every point on `stabilizedProjRot v p q` is a star projection when `p = vᴴ * v` and
`q = v * vᴴ` are the initial and final projections of a partial isometry `v`. -/
theorem isStarProjection_stabilizedProjRot (hq : v * v.conjTranspose = q) (t : ℝ) :
    IsStarProjection (stabilizedProjRot v p q t) :=
  hv.stabilizedProjRotRows_mul_conjTranspose hp hq t ▸
    (hv.isPartialIsometry_stabilizedProjRotRows hp t).isStarProjection_mul_conjTranspose_self
end
section
variable [DecidableEq m] [DecidableEq n] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (hv : v.IsPartialIsometry) (hp : v.conjTranspose * v = p) (hq : v * v.conjTranspose = q)
private theorem expUnitary_smul_stabilizedNegProj_mul_fromRows (t : ℝ) :
    ((selfAdjoint.expUnitary ((t * Real.pi) • ⟨stabilizedNegProj v p q,
      (hv.isStarProjection_stabilizedNegProj hp hq).isSelfAdjoint⟩) : unitary _) :
      CStarMatrix (m ⊕ n) (m ⊕ n) A) * fromRows p (0 : CStarMatrix n m A) =
      (↑(Real.cos (Real.pi * t / 2)) + ↑(Real.sin (Real.pi * t / 2)) * Complex.I) •
        stabilizedProjRotRows v p t := by
  set c : ℂ := ↑(Real.cos (Real.pi * t / 2)); set s : ℂ := ↑(Real.sin (Real.pi * t / 2))
  set z : ℂ := c + s * Complex.I; have hcs : c ^ 2 + s ^ 2 = 1 := by simp [c, s]
  set α : ℂ := (Complex.exp (↑(t * Real.pi) * Complex.I) - 1) * 2⁻¹
  -- Write `exp (i π t) = z ^ 2` (`z = c + i s`), giving `1 + α = z * c` and `-α = z * (-i * s)`.
  have harg : (↑(t * Real.pi) * Complex.I : ℂ) = ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I +
      ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hα : α = (z ^ 2 - 1) * 2⁻¹ := by
    simp only [α, harg, Complex.exp_add, Complex.exp_ofReal_mul_I, c, s, z, sq]
  have h1α : 1 + α = z * c := by
    rw [hα]; linear_combination -((1 : ℂ) / 2) * hcs + (s ^ 2 / 2) * Complex.I_sq
  have hnα : -α = z * (-Complex.I * s) := by
    rw [hα]; linear_combination -((1 : ℂ) / 2) * hcs + (s ^ 2 / 2) * Complex.I_sq
  have hcast : (2⁻¹ : ℝ) • fromRows p (-v) = ((2⁻¹ : ℝ) : ℂ) • fromRows p (-v) :=
    ext fun _ _ => (Complex.coe_smul _ _).symm
  have hα_mul : (Complex.exp (↑(t * Real.pi) * Complex.I) - 1) * ((2⁻¹ : ℝ) : ℂ) = α := by
    rw [Complex.ofReal_inv, Complex.ofReal_ofNat]
  calc ((selfAdjoint.expUnitary ((t * Real.pi) • ⟨stabilizedNegProj v p q,
        (hv.isStarProjection_stabilizedNegProj hp hq).isSelfAdjoint⟩) : unitary _) :
        CStarMatrix (m ⊕ n) (m ⊕ n) A) * fromRows p (0 : CStarMatrix n m A)
      = (1 + (Complex.exp (↑(t * Real.pi) * Complex.I) - 1) • stabilizedNegProj v p q) *
          fromRows p 0 := congrArg (· * fromRows p 0)
            ((hv.isStarProjection_stabilizedNegProj hp hq).coe_expUnitary_smul (t * Real.pi))
    _ = fromRows p 0 + (Complex.exp (↑(t * Real.pi) * Complex.I) - 1) •
          ((2⁻¹ : ℝ) • fromRows p (-v)) := by rw [CStarMatrix.add_mul, CStarMatrix.one_mul,
            CStarMatrix.smul_mul, hv.stabilizedNegProj_mul_fromRows_zero hp]
    _ = fromRows p 0 + α • fromRows p (-v) := by rw [hcast, smul_smul, hα_mul]
    _ = fromRows ((1 + α) • p) ((-α) • v) := by
        rw [fromRows_smul, fromRows_add]
        exact fromRows_inj.mpr
          ⟨by rw [add_smul, one_smul], by rw [_root_.zero_add, smul_neg, neg_smul]⟩
    _ = z • stabilizedProjRotRows v p t := by
        rw [h1α, hnα, stabilizedProjRotRows, fromRows_smul, smul_smul, smul_smul]
/-- Over a star-ordered unital C⋆-algebra, `selfAdjoint.expUnitary` with generator
`(t * π) • stabilizedNegProj v p q` conjugates `blockSum p 0` to `stabilizedProjRot v p q t`. -/
theorem expUnitary_conj_blockSum_eq_stabilizedProjRot (t : ℝ) :
    ((selfAdjoint.expUnitary ((t * Real.pi) • ⟨stabilizedNegProj v p q,
      (hv.isStarProjection_stabilizedNegProj hp hq).isSelfAdjoint⟩) : unitary _) :
      CStarMatrix (m ⊕ n) (m ⊕ n) A) * blockSum p 0 *
      star ((selfAdjoint.expUnitary ((t * Real.pi) • ⟨stabilizedNegProj v p q,
        (hv.isStarProjection_stabilizedNegProj hp hq).isSelfAdjoint⟩) : unitary _) :
        CStarMatrix (m ⊕ n) (m ⊕ n) A) = stabilizedProjRot v p q t := by
  set z : ℂ := ↑(Real.cos (Real.pi * t / 2)) + ↑(Real.sin (Real.pi * t / 2)) * Complex.I with hz
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hz, Complex.normSq_add_mul_I]; simp
  have hp_proj : IsStarProjection p := hp ▸ hv.isStarProjection_conjTranspose_mul_self
  let U : CStarMatrix (m ⊕ n) (m ⊕ n) A := (selfAdjoint.expUnitary ((t * Real.pi) •
    ⟨stabilizedNegProj v p q, (hv.isStarProjection_stabilizedNegProj hp hq).isSelfAdjoint⟩) :
    unitary _)
  have hfact :
      U * blockSum p 0 * star U = (U * fromRows p 0) * (U * fromRows p 0).conjTranspose := by
    rw [star_eq_conjTranspose, ← hp_proj.fromRows_zero_mul_conjTranspose_fromRows_zero,
      conjTranspose_mul]
    simp only [mul_assoc_rectangular]
  rw [hfact, hv.expUnitary_smul_stabilizedNegProj_mul_fromRows hp hq t, conjTranspose_smul,
    CStarMatrix.smul_mul_smul, hzz, one_smul, hv.stabilizedProjRotRows_mul_conjTranspose hp hq t]
/-- Continuous path `t ↦ expUnitary ((t * π) • stabilizedNegProj v p q)` from `1` to
`stabilizedConjUnitary` over a star-ordered unital C⋆-algebra (`selfAdjoint.expUnitaryPath`). -/
def stabilizedConjUnitaryPath :
    Path (1 : unitary (CStarMatrix (m ⊕ n) (m ⊕ n) A)) (hv.stabilizedConjUnitary hp hq) :=
  (selfAdjoint.expUnitaryPath (Real.pi • ⟨stabilizedNegProj v p q,
    (hv.isStarProjection_stabilizedNegProj hp hq).isSelfAdjoint⟩)).cast rfl <|
    (Unitary.expUnitary_pi_smul_half_one_sub (hv.stabilizedConjUnitary hp hq)
      (hv.isSelfAdjoint_stabilizedConjUnitary hp hq)).symm.trans <| congrArg selfAdjoint.expUnitary
        (congrArg (Real.pi • ·) (Subtype.ext (hv.stabilizedNegProj_eq_half_one_sub hp hq).symm))
/-- Pointwise exponential evaluation of `stabilizedConjUnitaryPath`. -/
@[simp low] theorem stabilizedConjUnitaryPath_apply (t : unitInterval) :
    hv.stabilizedConjUnitaryPath hp hq t =
      selfAdjoint.expUnitary (((t : ℝ) * Real.pi) • ⟨stabilizedNegProj v p q,
        (hv.isStarProjection_stabilizedNegProj hp hq).isSelfAdjoint⟩) := by
  rw [stabilizedConjUnitaryPath, Path.cast_coe, selfAdjoint.expUnitaryPath_apply]
  congr 1; exact smul_smul (t : ℝ) Real.pi _
/-- Pointwise conjugation of `blockSum p 0` along `stabilizedConjUnitaryPath` yields
`stabilizedProjRot v p q t`. -/
theorem stabilizedConjUnitaryPath_conj (t : unitInterval) :
    ((hv.stabilizedConjUnitaryPath hp hq t : unitary _) : CStarMatrix (m ⊕ n) (m ⊕ n) A) *
      blockSum p 0 * star ((hv.stabilizedConjUnitaryPath hp hq t : unitary _) :
        CStarMatrix (m ⊕ n) (m ⊕ n) A) = stabilizedProjRot v p q t := by
  rw [hv.stabilizedConjUnitaryPath_apply hp hq t,
    hv.expUnitary_conj_blockSum_eq_stabilizedProjRot hp hq]
end
section
variable [NonUnitalCStarAlgebra A] (hv : v.IsPartialIsometry) (hp : v.conjTranspose * v = p)
  (hq : v * v.conjTranspose = q)
/-- Continuous path of star projections from `blockSum p 0` to `blockSum 0 q`. -/
def stabilizedProjPath : Path (⟨blockSum p 0, isStarProjection_blockSum_iff.mpr
        ⟨hp ▸ hv.isStarProjection_conjTranspose_mul_self, .zero _⟩⟩ :
        {P : CStarMatrix (m ⊕ n) (m ⊕ n) A // IsStarProjection P})
      ⟨blockSum 0 q, isStarProjection_blockSum_iff.mpr
        ⟨.zero _, hq ▸ hv.isStarProjection_mul_conjTranspose_self⟩⟩ :=
  ⟨⟨fun t => ⟨stabilizedProjRot v p q t, hv.isStarProjection_stabilizedProjRot hp hq t⟩,
    ((continuous_stabilizedProjRot v p q).comp continuous_subtypeVal).subtype_mk _⟩,
    Subtype.ext (stabilizedProjRot_zero v p q), Subtype.ext (stabilizedProjRot_one v p q)⟩
@[simp] theorem coe_stabilizedProjPath_apply (t : unitInterval) :
    ((hv.stabilizedProjPath hp hq t : {P : CStarMatrix (m ⊕ n) (m ⊕ n) A // IsStarProjection P}) :
      CStarMatrix (m ⊕ n) (m ⊕ n) A) = stabilizedProjRot v p q t := (rfl)
end
end IsPartialIsometry

section
variable [Fintype m] [Fintype n] {p : CStarMatrix m m A} {q : CStarMatrix n n A}
/-- Over a unital star ring, Murray–von Neumann equivalent projections `p` and `q` become
unitarily equivalent after stabilization (`blockSum p 0` to `blockSum 0 q`). -/
theorem MurrayVonNeumannEquiv.isUnitarilyEquivalent_blockSum [DecidableEq m] [DecidableEq n]
    [Ring A] [StarRing A] (h : p.MurrayVonNeumannEquiv q) :
    TauCeti.IsUnitarilyEquivalent (blockSum p (0 : CStarMatrix n n A))
      (blockSum (0 : CStarMatrix m m A) q) := by
  obtain ⟨w, -, hw, hw_conj⟩ := (murrayVonNeumannEquiv_iff_matrix.mp
    h).exists_isSelfAdjoint_mem_unitary_mul_fromBlocks_mul_star
  refine (TauCeti.isUnitarilyEquivalent_iff
    (isStarProjection_blockSum_iff.mpr ⟨h.isStarProjection_left, .zero _⟩)).mpr
    ⟨⟨ofMatrix w, ofMatrix_mem_unitary_iff.mpr hw⟩, ofMatrix.symm.injective ?_⟩
  simpa only [ofMatrix_symm_mul, ofMatrix_symm_star, Equiv.symm_apply_apply,
    ofMatrix_symm_blockSum, ofMatrix_symm_zero, ← Matrix.star_eq_conjTranspose] using hw_conj
/-- Over a unital star ring, `p` and `q` are Murray–von Neumann equivalent iff `blockSum p 0` and
`blockSum 0 q` are unitarily equivalent. -/
theorem isUnitarilyEquivalent_blockSum_iff [DecidableEq m] [DecidableEq n] [Ring A] [StarRing A] :
    TauCeti.IsUnitarilyEquivalent (blockSum p (0 : CStarMatrix n n A))
      (blockSum (0 : CStarMatrix m m A) q) ↔ p.MurrayVonNeumannEquiv q := by
  refine ⟨fun h => ?_, MurrayVonNeumannEquiv.isUnitarilyEquivalent_blockSum⟩
  have hp := (isStarProjection_blockSum_iff.mp h.isStarProjection_left).1
  obtain ⟨w, hw⟩ := h.exists_unitary
  refine murrayVonNeumannEquiv_iff_matrix.mpr <|
    Matrix.isMurrayVonNeumannEquivalent_of_mem_unitary_mul_fromBlocks_mul_star
      (isStarProjection_ofMatrix_symm_iff.mpr hp) (ofMatrix_symm_mem_unitary_iff.mpr w.prop) ?_
  simpa only [ofMatrix_symm_mul, ofMatrix_symm_star, ofMatrix_symm_blockSum, ofMatrix_symm_zero,
    ← Matrix.star_eq_conjTranspose] using congrArg ofMatrix.symm hw
/-- Over a unital C⋆-algebra, if `p` and `q` are Murray–von Neumann equivalent, a unitary joined
to `1` conjugates `blockSum p 0` to `blockSum 0 q`. -/
theorem MurrayVonNeumannEquiv.exists_joined_one_unitary_conj_blockSum_eq
    [DecidableEq m] [DecidableEq n] [CStarAlgebra A] (h : p.MurrayVonNeumannEquiv q) :
    ∃ w : unitary (CStarMatrix (m ⊕ n) (m ⊕ n) A), Joined 1 w ∧
      (w : CStarMatrix (m ⊕ n) (m ⊕ n) A) * blockSum p 0 *
        star (w : CStarMatrix (m ⊕ n) (m ⊕ n) A) = blockSum 0 q := by
  let _ := CStarAlgebra.spectralOrder A; have _ := CStarAlgebra.spectralOrderedRing A
  obtain ⟨w, hw_sa, hw, hw_conj⟩ := (murrayVonNeumannEquiv_iff_matrix.mp
    h).exists_isSelfAdjoint_mem_unitary_mul_fromBlocks_mul_star
  refine ⟨⟨ofMatrix w, ofMatrix_mem_unitary_iff.mpr hw⟩,
    Unitary.joined_one_of_isSelfAdjoint _ (isSelfAdjoint_ofMatrix_iff.mpr hw_sa),
    ofMatrix.symm.injective ?_⟩
  simpa only [ofMatrix_symm_mul, ofMatrix_symm_star, Equiv.symm_apply_apply,
    ofMatrix_symm_blockSum, ofMatrix_symm_zero, ← Matrix.star_eq_conjTranspose] using hw_conj
/-- Over any (possibly non-unital) C⋆-algebra, Murray–von Neumann equivalent projections `p` and
`q` are joined after stabilization by a path of star projections from `blockSum p 0` to
`blockSum 0 q`. -/
theorem MurrayVonNeumannEquiv.joinedIn_blockSum [NonUnitalCStarAlgebra A]
    (h : p.MurrayVonNeumannEquiv q) :
    JoinedIn {P : CStarMatrix (m ⊕ n) (m ⊕ n) A | IsStarProjection P}
      (blockSum p 0) (blockSum 0 q) :=
  let ⟨_, hv, hp, hq⟩ := h.exists_isPartialIsometry
  ⟨((hv.stabilizedProjPath hp hq).map continuous_subtypeVal).cast rfl rfl,
    fun t => (hv.stabilizedProjPath hp hq t).prop⟩
/-- Over any (possibly non-unital) C⋆-algebra, `p` and `q` are Murray–von Neumann equivalent iff
`blockSum p 0` and `blockSum 0 q` are joined by a path of star projections. -/
theorem joinedIn_blockSum_iff [NonUnitalCStarAlgebra A] :
    JoinedIn {P : CStarMatrix (m ⊕ n) (m ⊕ n) A | IsStarProjection P}
      (blockSum p 0) (blockSum 0 q) ↔ p.MurrayVonNeumannEquiv q := by
  refine ⟨fun h => ?_, MurrayVonNeumannEquiv.joinedIn_blockSum⟩
  have h1 := isStarProjection_blockSum_iff.mp h.source_mem
  have h2 := isStarProjection_blockSum_iff.mp h.target_mem
  have hm := h.murrayVonNeumannEquiv
  rw [murrayVonNeumannEquiv_iff_matrix, ofMatrix_symm_blockSum, ofMatrix_symm_blockSum,
    ofMatrix_symm_zero, ofMatrix_symm_zero] at hm
  exact murrayVonNeumannEquiv_iff_matrix.mpr <|
    ((isStarProjection_ofMatrix_symm_iff.mpr h1.1).isMurrayVonNeumannEquivalent_fromBlocks_iff
      (isStarProjection_ofMatrix_symm_iff.mpr h2.2)).mp hm
end
end CStarMatrix

/-- **Equivalent projections are homotopic after stabilization.** Murray–von Neumann equivalent
matrix projections `p` and `q` over any (possibly non-unital) C⋆-algebra are joined by a
continuous path of projections from `p ⊕ 0` to `0 ⊕ q`. -/
theorem Matrix.IsMurrayVonNeumannEquivalent.exists_path_fromBlocks {A : Type*}
    [NonUnitalCStarAlgebra A] {m n : Type*} [Fintype m] [Fintype n] {p : Matrix m m A}
    {q : Matrix n n A} (h : Matrix.IsMurrayVonNeumannEquivalent p q) :
    ∃ γ : Path (Matrix.fromBlocks p 0 0 0) (Matrix.fromBlocks 0 0 0 q),
      ∀ t, IsStarProjection (γ t) := by
  have h' : (CStarMatrix.ofMatrix p).MurrayVonNeumannEquiv (CStarMatrix.ofMatrix q) :=
    CStarMatrix.murrayVonNeumannEquiv_iff_matrix.mpr (by simpa using h)
  let γ := h'.joinedIn_blockSum.somePath
  refine ⟨(γ.map CStarMatrix.continuous_ofMatrix_symm).cast
    (by simp [CStarMatrix.ofMatrix_symm_blockSum]) (by simp [CStarMatrix.ofMatrix_symm_blockSum]),
    fun t ↦ CStarMatrix.isStarProjection_ofMatrix_symm_iff.mpr
      (h'.joinedIn_blockSum.somePath_mem t)⟩
