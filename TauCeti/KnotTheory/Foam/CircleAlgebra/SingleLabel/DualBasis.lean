/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.SingleLabel.Basic
public import TauCeti.KnotTheory.Foam.CircleAlgebra.Trace
public import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.DualBasis
import Mathlib.RingTheory.Trace.Basic

/-!
# Complementary dual bases for one-labelled circles

At positive evaluation rank `N`, the sphere-trace dual of `c₁^i` is
`σ⁻¹ (-1)^(N-1-i) b_(N-1-i)`, where `b₀ = 1`. Thus the complementary
Chern family supplies the equivariant corrections to the reversed power basis.
The formula gives an explicit neck-cutting coproduct over arbitrary commutative
base rings. It uses the actual top-Schur sphere trace, without inverting a
discriminant or imposing separability. The handle element of this Frobenius structure
(`singleLabelCoalgebra`) is `σ⁻¹ P_N'(c₁)`, the inverse unit times the class of the
derivative of the circle polynomial (`singleLabelEquiv_handleElem`).

The complementary-alphabet convention follows H. Wu, *Equivariant colored
sl(N)-homology for links*, arXiv:1002.2662v2, Theorem 2.10 and Remark 2.11.
The normalization follows M. Ehrig, D. Tubbenhauer and P. Wedrich,
*Functoriality of colored link homologies*, arXiv:1703.06691v2,
Example 2.5 and Remark 2.24. The proof identifies complementary Chern classes
with the Horner tails of the characteristic polynomial, using
`AdjoinRoot.lastCoeff_mk_iterate_divX_mul_root_pow`.
-/

public section

noncomputable section

namespace TauCeti.CircleAlgebra

open MvPolynomial Polynomial

variable (R : Type*) [CommRing R] (N : ℕ)

private theorem single_complementary_recurrence (hN : 0 < N) (r : ℕ) :
    (chernPolynomial (b (R := R) (N := N) (a := 1))).coeff (r + 1) +
      c 0 * (chernPolynomial (b (R := R) (N := N) (a := 1))).coeff r =
        (chernPolynomial (e (R := R) (N := N) (a := 1))).coeff (r + 1) := by
  have h := congrArg (fun p : Polynomial (CircleAlgebra R N 1) ↦ p.coeff (r + 1))
    (chernPolynomial_c_mul_chernPolynomial_b (R := R) (a := 1) (by omega : 1 ≤ N))
  simpa only [chernPolynomial_fin_one, add_mul, one_mul, mul_assoc, coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_mul] using h

private theorem horner_tail_eq_signed_complement (hN : 0 < N) (r : ℕ) (hr : r < N) :
    (singleLabelEquiv R N hN).symm
      (AdjoinRoot.mk (singleLabelPolynomial R N)
        (Polynomial.divX^[N - r] (singleLabelPolynomial R N))) =
      (-1 : CircleAlgebra R N 1) ^ r *
        (chernPolynomial (b (R := R) (N := N) (a := 1))).coeff r := by
  nontriviality R
  induction r with
  | zero =>
    have ht : Polynomial.divX^[N] (singleLabelPolynomial R N) = 1 := by
      rw [iterate_divX_eq_C_iff.mpr (by simp), singleLabelPolynomial_coeff R N N le_rfl]
      simp
    simp [ht]
  | succ r ih =>
    have hi : N - (r + 1) + 1 = N - r := by omega
    have h := AdjoinRoot.mk_iterate_divX_mul_root (g := singleLabelPolynomial R N)
      (N - (r + 1))
    apply_fun (singleLabelEquiv R N hN).symm at h
    rw [hi, map_mul, singleLabelEquiv_symm_root, ih (by omega),
      map_sub, AlgEquiv.commutes, singleLabelPolynomial_coeff R N _ (by omega)] at h
    have hsub : N - (N - (r + 1)) = r + 1 := by omega
    rw [hsub, map_mul, map_pow, map_neg, map_one] at h
    have hc : algebraMap (MvPolynomial (Fin N) R) (CircleAlgebra R N 1)
        ((chernPolynomial (X : Fin N → MvPolynomial (Fin N) R)).coeff (r + 1)) =
        (chernPolynomial (e (R := R) (N := N) (a := 1))).coeff (r + 1) := by
      rw [← Polynomial.coeff_map, RingHom.map_chernPolynomial]
      exact congrArg (fun f ↦ (chernPolynomial f).coeff (r + 1))
        (funext fun i ↦ (e_def i).symm)
    rw [hc, ← single_complementary_recurrence R N hN r] at h
    simp only [pow_succ] at h ⊢
    linear_combination -h

/-- Complementary Chern classes, with their signs and inverse normalization, pair
with the power basis as Kronecker deltas. In particular the equivariant corrections
are retained in every rank. -/
@[simp] theorem singleLabelSphereTrace_signed_complement_mul_pow (hN : 0 < N)
    (σ : (MvPolynomial (Fin N) R)ˣ) (i j : Fin N) :
    singleLabelSphereTrace R N hN σ
      ((((σ⁻¹ : (MvPolynomial (Fin N) R)ˣ) : MvPolynomial (Fin N) R) •
        ((-1 : CircleAlgebra R N 1) ^ (N - 1 - i.val) *
          (chernPolynomial (b (R := R) (N := N) (a := 1))).coeff (N - 1 - i.val))) *
        c 0 ^ j.val) = if i = j then 1 else 0 := by
  nontriviality R
  have hr : N - 1 - i.val < N := by omega
  have hi : N - (N - 1 - i.val) = i.val + 1 := by omega
  rw [← horner_tail_eq_signed_complement R N hN _ hr, hi]
  simp only [smul_mul_assoc, map_smul, smul_eq_mul]
  rw [singleLabelSphereTrace_apply]
  simp only [map_mul, map_pow, AlgEquiv.apply_symm_apply, singleLabelEquiv_c]
  rw [← mul_assoc, Units.inv_mul, one_mul, Function.iterate_succ_apply,
    AdjoinRoot.lastCoeff_mk_iterate_divX_mul_root_pow
      (singleLabelPolynomial_monic R N) _ (by simp)]
  simp only [Fin.ext_iff]

/-- The power-coordinate trace agrees with the normalized top-Schur functional. -/
theorem sphereTrace_singleLabel (hN : 0 < N) (σ : (MvPolynomial (Fin N) R)ˣ) :
    sphereTrace R N 1 (by omega) σ = singleLabelSphereTrace R N hN σ := by
  classical
  apply (singleLabelSchurBasis R N hN).ext
  intro μ
  have hcard : μ.val.card < N := by
    have := (YoungDiagram.rectOneEquivFin (N - 1) μ).isLt
    simp only [YoungDiagram.rectOneEquivFin_apply_val] at this
    omega
  have htop : μ.val = YoungDiagram.rect 1 (N - 1) ↔ μ.val.card + 1 = N := by
    constructor
    · rintro h
      simp only [h, YoungDiagram.card_rect, one_mul]
      omega
    · intro h
      suffices heq : μ = ⟨YoungDiagram.rect 1 (N - 1), by simp⟩ from
        congrArg Subtype.val heq
      apply (YoungDiagram.rectOneEquivFin (N - 1)).injective
      apply Fin.ext
      simp only [YoungDiagram.rectOneEquivFin_apply_val, YoungDiagram.card_rect, one_mul]
      omega
  rw [singleLabelSchurBasis_apply, sphereTrace_schur,
    schur_singleLabel_eq_pow R N μ (YoungDiagram.le_rect_iff.mp μ.property).1
      (YoungDiagram.le_rect_iff.mp μ.property).2,
    singleLabelSphereTrace_pow R N hN σ ⟨μ.val.card, hcard⟩]
  simp [htop]

/-- The trace-dual power basis is the signed reversed complementary Chern family,
scaled by the inverse sphere-normalization unit. -/
@[simp] theorem traceDualBasis_singleLabel (hN : 0 < N)
    (σ : (MvPolynomial (Fin N) R)ˣ) (i : Fin N) :
    (singleLabelSphereTrace R N hN σ).traceDualBasis (singleLabelBasis R N hN) i =
      ((σ⁻¹ : (MvPolynomial (Fin N) R)ˣ) : MvPolynomial (Fin N) R) •
        ((-1 : CircleAlgebra R N 1) ^ (N - 1 - i.val) *
          (chernPolynomial (b (R := R) (N := N) (a := 1))).coeff (N - 1 - i.val)) := by
  classical
  apply ((LinearMap.mul (MvPolynomial (Fin N) R) (CircleAlgebra R N 1)).compr₂
    (singleLabelSphereTrace R N hN σ)).toPerfPair.injective
  apply (singleLabelBasis R N hN).ext
  intro j
  simp only [LinearMap.toPerfPair_apply, LinearMap.compr₂_apply, LinearMap.mul_apply_apply]
  rw [LinearMap.traceDualBasis_mul (R := MvPolynomial (Fin N) R)
    (A := CircleAlgebra R N 1), Module.Basis.repr_self]
  simp only [singleLabelBasis_apply, singleLabelSphereTrace_signed_complement_mul_pow,
    Finsupp.single_apply]

/-- The Frobenius coalgebra structure on the one-labelled circle algebra whose counit is the
sphere trace normalized by `σ`. -/
@[instance_reducible]
def singleLabelCoalgebra (hN : 0 < N) (σ : (MvPolynomial (Fin N) R)ˣ) :
    Coalgebra (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
  letI : Module.Free (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
    .of_basis (singleLabelBasis R N hN)
  letI : Module.Finite (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
    .of_basis (singleLabelBasis R N hN)
  LinearMap.frobeniusCoalgebra (R := MvPolynomial (Fin N) R) (A := CircleAlgebra R N 1)
    (singleLabelSphereTrace R N hN σ)

/-- The coalgebra structure of the one-labelled circle is the Frobenius coalgebra of its normalized
sphere trace. -/
theorem singleLabelCoalgebra_def (hN : 0 < N) (σ : (MvPolynomial (Fin N) R)ˣ) :
    singleLabelCoalgebra R N hN σ =
      letI : Module.Free (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
        .of_basis (singleLabelBasis R N hN)
      letI : Module.Finite (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
        .of_basis (singleLabelBasis R N hN)
      LinearMap.frobeniusCoalgebra (R := MvPolynomial (Fin N) R) (A := CircleAlgebra R N 1)
        (singleLabelSphereTrace R N hN σ) := (rfl)

/-- The counit of the one-labelled circle is its normalized sphere trace. -/
@[simp] theorem singleLabelCoalgebra_counit (hN : 0 < N) (σ : (MvPolynomial (Fin N) R)ˣ) :
    (singleLabelCoalgebra R N hN σ).counit = singleLabelSphereTrace R N hN σ :=
  letI : Module.Free (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
    .of_basis (singleLabelBasis R N hN)
  letI : Module.Finite (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
    .of_basis (singleLabelBasis R N hN)
  LinearMap.frobeniusCoalgebra_counit (R := MvPolynomial (Fin N) R) (A := CircleAlgebra R N 1)
    (singleLabelSphereTrace R N hN σ)

/-- The coalgebra structure of the one-labelled circle satisfies the Frobenius law. -/
theorem singleLabelCoalgebra_isFrobenius (hN : 0 < N) (σ : (MvPolynomial (Fin N) R)ˣ) :
    letI := singleLabelCoalgebra R N hN σ
    Coalgebra.IsFrobenius (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
  letI : Module.Free (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
    .of_basis (singleLabelBasis R N hN)
  letI : Module.Finite (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
    .of_basis (singleLabelBasis R N hN)
  LinearMap.frobeniusCoalgebra_isFrobenius (R := MvPolynomial (Fin N) R) (A := CircleAlgebra R N 1)
    (singleLabelSphereTrace R N hN σ)

open scoped TensorProduct

/-- Neck cutting for a one-labelled circle in every positive rank. The displayed
complementary decorations include all equivariant corrections. -/
theorem singleLabel_comul (hN : 0 < N) (σ : (MvPolynomial (Fin N) R)ˣ)
    (z : CircleAlgebra R N 1) :
    (singleLabelCoalgebra R N hN σ).comul z =
      ((σ⁻¹ : (MvPolynomial (Fin N) R)ˣ) : MvPolynomial (Fin N) R) •
        ∑ i : Fin N, ((c (R := R) (N := N) (a := 1) 0) ^ i.val) ⊗ₜ[MvPolynomial (Fin N) R]
          (((-1 : CircleAlgebra R N 1) ^ (N - 1 - i.val) *
            (chernPolynomial (b (R := R) (N := N) (a := 1))).coeff (N - 1 - i.val)) * z) := by
  let : Module.Free (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
    .of_basis (singleLabelBasis R N hN)
  let : Module.Finite (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
    .of_basis (singleLabelBasis R N hN)
  simpa only [singleLabelBasis_apply, traceDualBasis_singleLabel, smul_mul_assoc,
    TensorProduct.tmul_smul, Finset.smul_sum] using
    (singleLabelSphereTrace R N hN σ).frobeniusCoalgebra_comul_eq_sum
      (singleLabelBasis R N hN) z

/-- The handle element of the one-labelled circle algebra, for the sphere trace normalized by `σ`,
is `σ⁻¹ P_N'(c₁)`, the inverse unit times the class of the derivative of the circle polynomial. -/
theorem singleLabelEquiv_handleElem (hN : 0 < N) (σ : (MvPolynomial (Fin N) R)ˣ) :
    letI := singleLabelCoalgebra R N hN σ
    singleLabelEquiv R N hN (Coalgebra.handleElem (MvPolynomial (Fin N) R) (CircleAlgebra R N 1)) =
      ((σ⁻¹ : (MvPolynomial (Fin N) R)ˣ) : MvPolynomial (Fin N) R) •
        AdjoinRoot.mk (singleLabelPolynomial R N) (derivative (singleLabelPolynomial R N)) := by
  have : Module.Free (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
    .of_basis (singleLabelBasis R N hN)
  let := singleLabelCoalgebra R N hN σ
  have := singleLabelCoalgebra_isFrobenius R N hN σ
  refine (singleLabelEquiv R N hN).eq_symm_apply.mp (Eq.symm ?_)
  refine (Coalgebra.eq_handleElem_iff (R := MvPolynomial (Fin N) R)
    (A := CircleAlgebra R N 1)).mpr fun a ↦ ?_
  rw [singleLabelCoalgebra_counit, ← Algebra.trace_eq_of_algEquiv (singleLabelEquiv R N hN) a,
    ← AdjoinRoot.lastCoeff_mul_mk_derivative (singleLabelPolynomial_monic R N)]
  simp [singleLabelSphereTrace_apply, -AdjoinRoot.smul_mk]

end TauCeti.CircleAlgebra
