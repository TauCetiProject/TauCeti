/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Quantum.Distance
public import TauCeti.InformationTheory.Coding.Quantum.Stabilizer.Symplectic
import TauCeti.Data.ZMod.Two
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Detection by stabilizer codes

A Pauli error `X(a) Z(b)` is detectable by the stabilizer code of a stabilizer group `G` if and
only if either a scalar multiple of `X(a) Z(b)` belongs to `G` (equivalently,
`(a, b) ∈ G.symplecticImage`), or `X(a) Z(b)` fails to commute with some element of `G`
(equivalently, `(a, b) ∉ TauCeti.symplecticForm.orthogonal G.symplecticImage`). Consequently,
`G.stabilizerCode.DetectsUpTo t` holds exactly when every element of the symplectic orthogonal of
`G.symplecticImage` outside `G.symplecticImage` has Pauli weight strictly greater than `t`.

## Main results

* `Subgroup.IsStabilizerGroup.isDetectable_pauliOp_iff_mem_symplecticImage_or_notMem_orthogonal`:
  detection criterion phrased in terms of `G.symplecticImage` and its symplectic orthogonal.
* `Subgroup.IsStabilizerGroup.isDetectable_pauliOp_iff`: detection criterion phrased directly
  in terms of membership and commutation in `G`.
* `Subgroup.IsStabilizerGroup.detectsUpTo_stabilizerCode_iff`: distance characterization of a
  stabilizer code.

## References

* D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum
  computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), §3, Theorem 5;
  arXiv:0904.2557.
* A. R. Calderbank, E. M. Rains, P. W. Shor and N. J. A. Sloane, *Quantum error correction via
  codes over GF(4)*, IEEE Transactions on Information Theory 44 (1998), Theorem 1;
  arXiv:quant-ph/9608006.
-/

public section

open Matrix Module

open scoped ComplexOrder

namespace Subgroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G : Subgroup (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ˣ}

private theorem IsStabilizerGroup.not_isDetectable_of_notMem_of_mem_orthogonal
    (hG : G.IsStabilizerGroup) {a b : ι → ZMod 2}
    (hnotmem : (a, b) ∉ G.symplecticImage)
    (horth : (a, b) ∈ TauCeti.symplecticForm.orthogonal G.symplecticImage) :
    ¬ G.stabilizerCode.IsDetectable (TauCeti.pauliOp a b) := by
  intro hdet
  let u := TauCeti.pauliHermUnit a b
  have hpos := hG.isStabilizerGroup_sup_zpowers_pauliHermUnit horth hnotmem
  have hneg := hG.isStabilizerGroup_sup_zpowers_neg_pauliHermUnit horth hnotmem
  obtain ⟨ψ, hψ, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hpos.stabilizerCode_ne_bot
  obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hneg.stabilizerCode_ne_bot
  rw [stabilizerCode_sup, Submodule.mem_inf, mem_stabilizerCode_zpowers] at hψ hφ
  have hφu : (u : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *ᵥ φ = -φ := by
    have := hφ.2
    rw [Units.val_neg, neg_mulVec] at this
    exact neg_eq_iff_eq_neg.mp this
  obtain ⟨c, hc⟩ := Submodule.isDetectable_iff.mp (hdet.smul (Complex.I ^ (a ⬝ᵥ b).val))
  have h1 := hc ψ hψ.1 ψ hψ.1
  rw [← TauCeti.coe_pauliHermUnit, hψ.2] at h1
  have hc1 : c = 1 :=
    mul_right_cancel₀ (mt dotProduct_star_self_eq_zero.mp hψ0) (by simpa using h1.symm)
  have h2 := hc φ hφ.1 φ hφ.1
  rw [← TauCeti.coe_pauliHermUnit, hφu, dotProduct_neg] at h2
  have hcm1 : c = -1 :=
    mul_right_cancel₀ (mt dotProduct_star_self_eq_zero.mp hφ0) (by simpa using h2.symm)
  norm_num [hc1] at hcm1

private theorem IsStabilizerGroup.isDetectable_of_mem_symplecticImage
    {a b : ι → ZMod 2} (hmem : (a, b) ∈ G.symplecticImage) :
    G.stabilizerCode.IsDetectable (TauCeti.pauliOp a b) := by
  obtain ⟨g, hg, c, hgc⟩ := mem_symplecticImage.mp hmem
  have hc : c ≠ 0 := left_ne_zero_of_smul (hgc ▸ g.ne_zero)
  refine Submodule.isDetectable_iff.mpr ⟨c⁻¹, fun ψ _ φ hφ ↦ ?_⟩
  have hact : TauCeti.pauliOp a b *ᵥ φ = c⁻¹ • φ := by
    have hfg : (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *ᵥ φ = φ :=
      mem_stabilizerCode.mp hφ g hg
    rw [hgc, smul_mulVec] at hfg
    simpa [smul_smul, hc] using congrArg (c⁻¹ • ·) hfg
  rw [hact, dotProduct_smul, smul_eq_mul]

private theorem IsStabilizerGroup.isDetectable_of_notMem_orthogonal
    (hG : G.IsStabilizerGroup) {a b : ι → ZMod 2}
    (hnotorth : (a, b) ∉ TauCeti.symplecticForm.orthogonal G.symplecticImage) :
    G.stabilizerCode.IsDetectable (TauCeti.pauliOp a b) := by
  have hnotcomm := mt hG.mem_orthogonal_symplecticImage_iff.mpr hnotorth
  push Not at hnotcomm
  obtain ⟨g, hg, hnc⟩ := hnotcomm
  obtain ⟨c, -, a', b', hgc⟩ := (isStabilizerGroup_iff.mp hG).1 g hg
  have hω : TauCeti.symplecticForm (a', b') (a, b) = 1 :=
    ZMod.ne_zero_iff_eq_one.mp fun h0 ↦
      hnc (hgc ▸ ((TauCeti.commute_pauliOp_iff a' b' a b).mpr h0).smul_left c)
  have hanti : (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) * TauCeti.pauliOp a b =
      -(TauCeti.pauliOp a b * (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)) := by
    rw [hgc, smul_mul_assoc, mul_smul_comm,
      (TauCeti.pauliOp_mul_pauliOp_eq_neg_iff a' b' a b).mpr hω, smul_neg]
  refine Submodule.isDetectable_iff.mpr ⟨0, fun ψ hψ φ hφ ↦ ?_⟩
  have hpair : star ψ ⬝ᵥ (TauCeti.pauliOp a b *ᵥ φ) =
      -(star ψ ⬝ᵥ (TauCeti.pauliOp a b *ᵥ φ)) := by
    calc
      star ψ ⬝ᵥ (TauCeti.pauliOp a b *ᵥ φ)
        = star ((g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *ᵥ ψ) ⬝ᵥ
            (TauCeti.pauliOp a b *ᵥ φ) := by rw [mem_stabilizerCode.mp hψ g hg]
      _ = star ψ ⬝ᵥ ((g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) * TauCeti.pauliOp a b) *ᵥ φ := by
            rw [star_mulVec_dotProduct, (hG.isHermitian hg).eq, mulVec_mulVec]
      _ = star ψ ⬝ᵥ
            (-(TauCeti.pauliOp a b * (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ))) *ᵥ φ := by
            rw [hanti]
      _ = -(star ψ ⬝ᵥ (TauCeti.pauliOp a b *ᵥ φ)) := by
            rw [neg_mulVec, dotProduct_neg, ← mulVec_mulVec, mem_stabilizerCode.mp hφ g hg]
  have : (2 : ℂ) * (star ψ ⬝ᵥ (TauCeti.pauliOp a b *ᵥ φ)) = 0 := by linear_combination hpair
  simpa using this

/-- **Detection criterion for stabilizer codes** (symplectic form): a Pauli error `X(a) Z(b)` is
detectable by `G.stabilizerCode` if and only if `(a, b)` lies in `G.symplecticImage` or fails to
lie in the symplectic orthogonal of `G.symplecticImage`. -/
theorem IsStabilizerGroup.isDetectable_pauliOp_iff_mem_symplecticImage_or_notMem_orthogonal
    (hG : G.IsStabilizerGroup) (a b : ι → ZMod 2) :
    G.stabilizerCode.IsDetectable (TauCeti.pauliOp a b) ↔
      (a, b) ∈ G.symplecticImage ∨
        (a, b) ∉ TauCeti.symplecticForm.orthogonal G.symplecticImage := by
  refine ⟨fun hdet ↦ ?_, fun h ↦ h.elim
    IsStabilizerGroup.isDetectable_of_mem_symplecticImage
    hG.isDetectable_of_notMem_orthogonal⟩
  by_contra h
  push Not at h
  exact hG.not_isDetectable_of_notMem_of_mem_orthogonal h.1 h.2 hdet

/-- **Detection criterion for stabilizer codes**: a Pauli error `X(a) Z(b)` is detectable by
`G.stabilizerCode` if and only if some element of `G` is a scalar multiple of `X(a) Z(b)` or
fails to commute with `X(a) Z(b)`. -/
theorem IsStabilizerGroup.isDetectable_pauliOp_iff (hG : G.IsStabilizerGroup)
    (a b : ι → ZMod 2) :
    G.stabilizerCode.IsDetectable (TauCeti.pauliOp a b) ↔
      (∃ g ∈ G, ∃ c : ℂ,
          (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • TauCeti.pauliOp a b) ∨
        ∃ g ∈ G, ¬ Commute (g : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (TauCeti.pauliOp a b) := by
  rw [hG.isDetectable_pauliOp_iff_mem_symplecticImage_or_notMem_orthogonal,
    mem_symplecticImage, hG.mem_orthogonal_symplecticImage_iff]
  simp only [not_forall, exists_prop]

/-- A stabilizer code detects every Pauli error of weight at most `t` if and only if every
symplectically orthogonal Pauli label outside `G.symplecticImage` has weight strictly greater
than `t`. -/
theorem IsStabilizerGroup.detectsUpTo_stabilizerCode_iff (hG : G.IsStabilizerGroup) {t : ℕ} :
    G.stabilizerCode.DetectsUpTo t ↔
      ∀ a b : ι → ZMod 2,
        (a, b) ∈ TauCeti.symplecticForm.orthogonal G.symplecticImage →
        (a, b) ∉ G.symplecticImage →
        t < TauCeti.pauliWeight a b := by
  rw [Submodule.detectsUpTo_iff]
  constructor
  · intro h a b horth hnotmem
    by_contra hle
    push Not at hle
    rcases (hG.isDetectable_pauliOp_iff_mem_symplecticImage_or_notMem_orthogonal a b).mp
        (h a b hle) with hm | hno
    · exact hnotmem hm
    · exact hno horth
  · intro h a b hab
    rw [hG.isDetectable_pauliOp_iff_mem_symplecticImage_or_notMem_orthogonal]
    by_cases horth : (a, b) ∈ TauCeti.symplecticForm.orthogonal G.symplecticImage
    · left
      by_contra hnotmem
      exact (h a b horth hnotmem).not_ge hab
    · exact Or.inr horth

end Subgroup
