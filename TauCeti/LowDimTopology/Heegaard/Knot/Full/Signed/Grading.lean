/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Flavor.Signed.Grading
public import TauCeti.LowDimTopology.Heegaard.Knot.Full.Grading
public import TauCeti.LowDimTopology.Heegaard.Knot.Full.Signed.Basic
import TauCeti.GroupTheory.QuotientGroup.Basic

/-!
# The Maslov grading of the signed full multi-pointed complex

For signs `ε(x, y, D) ∈ ℤˣ` on domains, standing for an orientation system, the signed full
differential of a multi-pointed Heegaard diagram
(`TauCeti.HeegaardRegionSystem.signedFullDifferential`) is an endomorphism of the free module on the
generators over `ℤ[X_{z₁}, …, X_{z_b}]`, with one variable for each basepoint. A grading `gr` of
the generators grades this integral chain group (`TauCeti.HeegaardRegionSystem.fullGrading` with
coefficients in `ℤ`): the chain `X^m x = ∏ᵢ X_{zᵢ} ^ m(zᵢ) · x` has degree `gr(x) - 2 ∑ᵢ m(zᵢ)`, so
**each variable `X_{zᵢ}` lowers the degree by two**
(`TauCeti.HeegaardRegionSystem.X_smul_mem_fullGradedPiece`).

* **The signed full differential has degree `-1`.** For a Maslov grading modulo a subgroup `Λ` of
  `ℚ` (`TauCeti.HeegaardRegionSystem.IsMaslovGradingMod`) it has degree `-1` modulo `Λ`
  (`IsMaslovGradingMod.isHomogeneous_signedFullDifferential`), and for a Maslov grading
  (`TauCeti.HeegaardRegionSystem.IsMaslovGrading`) it has degree `-1`
  (`IsMaslovGrading.isHomogeneous_signedFullDifferential`). A nonzero coefficient of the monomial
  `X^m` from `x` to `y` is a sum of signs of counted domains `D` with `n_{zᵢ}(D) = m(zᵢ)`, so
  there is such a domain; it has Maslov index one, so `gr(x) - gr(y) = 1 - 2 ∑ᵢ m(zᵢ)`. A sum of
  signs may vanish, but a vanishing coefficient imposes nothing, so the cancellations of an
  orientation system do not affect the degree.
* **The integral homology is graded.** When the signed full differential squares to zero, its
  homology (`TauCeti.HeegaardRegionSystem.signedFullHomology`) is graded by `ℚ`
  (`IsMaslovGrading.signedFullHomologyGrading`): a class has degree `q` when it is the class of a
  cycle of degree `q`. Each variable `X_{zᵢ}` lowers the degree of a class by two
  (`IsMaslovGrading.X_smul_mem_signedFullHomologyGrading_piece`), and a homogeneous polynomial of
  degree `k` lowers it by `2 k`.
* **The specializations preserve the degree.** Setting every variable to `U` maps the integral
  homology of the full complex to the integral `HF⁻`
  (`TauCeti.HeegaardRegionSystem.signedFullToMinus`), and, when the counts are finite, setting every
  variable to `0` maps it to the integral `HF̂` (`TauCeti.HeegaardRegionSystem.signedFullToHat`).
  Both send classes of degree `q` to classes of degree `q`
  (`IsMaslovGrading.signedFullToMinus_mem_signedMinusHomologyGrading_piece`,
  `IsMaslovGrading.signedFullToHat_mem_signedHatHomologyGrading_piece`). On chains, reduction
  modulo two also preserves the degree
  (`TauCeti.HeegaardRegionSystem.mapRange_map_mem_fullGradedPiece` along `ℤ → ℤ / 2`), and it sends
  the signed full differential to the full differential, of degree `-1` over `𝔽₂`.

The chain-level degree is an instance of the degree computation
`TauCeti.HeegaardRegionSystem.isHomogeneous_full_of_coeff_apply_single_ne_zero` for any coefficients
and any matrix, of which the full differential over `𝔽₂` is the other instance. As for the signed
differentials themselves, the signs `ε` are arbitrary, domains are counted in place of holomorphic
disks, and `∂ ∘ ∂ = 0` is a hypothesis where it is needed.

## Main definitions

* `TauCeti.HeegaardRegionSystem.signedFullHomology`: the homology of the signed full differential.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.signedFullHomologyGrading`: its grading.
* `TauCeti.HeegaardRegionSystem.signedFullToMinus` and
  `TauCeti.HeegaardRegionSystem.signedFullToHat`: the maps to the integral `HF⁻` and `HF̂` setting
  every variable to `U` and to `0`.

## Main results

* `TauCeti.HeegaardRegionSystem.IsMaslovGradingMod.isHomogeneous_signedFullDifferential` and
  `TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_signedFullDifferential`: the signed
  full differential has degree `-1`, modulo `Λ` and exactly.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.mem_signedFullHomologyGrading_piece_iff`: a class
  has degree `q` exactly when it is the class of a cycle of degree `q`.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.X_smul_mem_signedFullHomologyGrading_piece`: each
  variable lowers the degree of the integral homology by two.
* In the namespace `TauCeti.HeegaardRegionSystem.IsMaslovGrading`,
  `signedFullToMinus_mem_signedMinusHomologyGrading_piece` and
  `signedFullToHat_mem_signedHatHomologyGrading_piece`: the specializations to `HF⁻` and `HF̂`
  preserve the degree.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §3 (coherent orientation systems) and
  §4.1 (the grading `gr([x, i]) = gr(x) + 2 i`).
* P. Ozsváth and Z. Szabó, *Holomorphic disks, link invariants and the multi-variable Alexander
  polynomial*, Algebr. Geom. Topol. **8** (2008),
  [arXiv:math/0512286](https://arxiv.org/abs/math/0512286), §3: multi-pointed complexes with one
  variable for each basepoint.
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830): the
  Maslov grading `μ - 2 ∑ᵢ n_{zᵢ}` of multi-pointed diagrams.
-/

public section

open MvPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}
  [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  {ε : H.Generator → H.Generator → (Region → ℤ) → ℤˣ} {χ : Region → ℤ} {gr : H.Generator → ℚ}
  {Λ : AddSubgroup ℚ}

/-! ### The signed full differential has degree `-1` -/

namespace IsMaslovGradingMod

/-- **The signed full differential has degree `-1` modulo `Λ`** for a Maslov grading modulo `Λ`,
for any signs `ε`: a term `X^m y` of the signed full differential of `x` has
`gr(x) - gr(y) ≡ 1 - 2 ∑_z m z (mod Λ)`. -/
theorem isHomogeneous_signedFullDifferential (h : H.IsMaslovGradingMod Λ χ gr) :
    LinearMap.IsHomogeneous (H.signedFullDifferential ε χ)
      (coarsenGrading (H.fullGradedPiece ℤ gr) (QuotientAddGroup.mk' Λ))
      (coarsenGrading (H.fullGradedPiece ℤ gr) (QuotientAddGroup.mk' Λ))
      (QuotientAddGroup.mk' Λ (-1)) :=
  isHomogeneous_full_of_coeff_apply_single_ne_zero fun x y _ hm => by
    rw [signedFullDifferential_single_apply, one_mul] at hm
    obtain ⟨D, hD, hm⟩ := exists_mem_minusDomains_of_coeff_signedFullCoefficient_ne_zero hm
    obtain ⟨hD, -, hμ⟩ := mem_minusDomains_iff.mp hD
    rw [h.coe_sub_eq hD, hμ, Finsupp.degree_eq_sum]
    simp only [hm, Int.cast_natCast, ← Nat.cast_sum]

end IsMaslovGradingMod

namespace IsMaslovGrading

/-- **The signed full differential has degree `-1`** for a Maslov grading, for any signs `ε`: it
sends the degree-`q` piece of the integral full complex into the degree-`(q - 1)` piece. -/
theorem isHomogeneous_signedFullDifferential (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.signedFullDifferential ε χ) (H.fullGradedPiece ℤ gr)
      (H.fullGradedPiece ℤ gr) (-1) :=
  (h.isMaslovGradingMod ⊥).isHomogeneous_signedFullDifferential.of_coarsenGrading
    (f := QuotientAddGroup.mk' ⊥) QuotientAddGroup.mk'_bot_injective

end IsMaslovGrading

/-! ### The graded integral homology -/

variable (H ε χ) in
/-- The **homology of the signed full differential**, as a module over `ℤ[X_z : z]`, defined when
the signed full differential squares to zero. -/
abbrev signedFullHomology
    (hsq : H.signedFullDifferential ε χ ∘ₗ H.signedFullDifferential ε χ = 0) : Type _ :=
  (H.signedFullDifferential ε χ).homology hsq

variable {hsq : H.signedFullDifferential ε χ ∘ₗ H.signedFullDifferential ε χ = 0}

namespace IsMaslovGrading

variable (ε hsq) in
/-- The **grading of the homology of the signed full differential** by a Maslov grading `gr`: its
piece of degree `q` consists of the classes of cycles of degree `q`, in which `X^m x` has degree
`gr(x) - 2 ∑_z m z`. -/
noncomputable def signedFullHomologyGrading (h : H.IsMaslovGrading χ gr) :
    InternalGrading ℤ (H.signedFullHomology ε χ hsq) ℚ :=
  (H.fullGrading ℤ gr).homology
    (by rw [fullGrading_piece]; exact h.isHomogeneous_signedFullDifferential) hsq

/-- A class of the homology of the signed full differential has degree `q` exactly when it is the
class of a cycle of degree `q`. -/
theorem mem_signedFullHomologyGrading_piece_iff (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.signedFullHomology ε χ hsq} :
    y ∈ (h.signedFullHomologyGrading ε hsq).piece q ↔
      ∃ c : LinearMap.ker (H.signedFullDifferential ε χ),
        (c : H.Generator →₀ MvPolynomial Basepoint ℤ) ∈ H.fullGradedPiece ℤ gr q ∧
          (H.signedFullDifferential ε χ).homologyπ hsq c = y := by
  rw [signedFullHomologyGrading, InternalGrading.mem_homology_piece_iff, fullGrading_piece]

/-- **A homogeneous polynomial of degree `k` lowers the degree of the homology of the signed full
differential by `2 k`.** -/
theorem smul_mem_signedFullHomologyGrading_piece_of_isHomogeneous (h : H.IsMaslovGrading χ gr)
    {p : MvPolynomial Basepoint ℤ} {k : ℕ} (hp : p.IsHomogeneous k) {q : ℚ}
    {y : H.signedFullHomology ε χ hsq} (hy : y ∈ (h.signedFullHomologyGrading ε hsq).piece q) :
    p • y ∈ (h.signedFullHomologyGrading ε hsq).piece (q - 2 * k) :=
  smul_mem_fullGrading_homology_piece_of_isHomogeneous _ _ hp hy

/-- **Each variable `X_z` lowers the degree of the homology of the signed full differential by
two.** -/
theorem X_smul_mem_signedFullHomologyGrading_piece (h : H.IsMaslovGrading χ gr) (z : Basepoint)
    {q : ℚ} {y : H.signedFullHomology ε χ hsq}
    (hy : y ∈ (h.signedFullHomologyGrading ε hsq).piece q) :
    (X z : MvPolynomial Basepoint ℤ) • y ∈ (h.signedFullHomologyGrading ε hsq).piece (q - 2) :=
  X_smul_mem_fullGrading_homology_piece _ _ z hy

end IsMaslovGrading

/-! ### The specializations to `HF⁻` and `HF̂` -/

variable (hsq) in
/-- The **map from the homology of the signed full differential to the integral `HF⁻`** setting
every variable to `U`: the class of a cycle `c` goes to the class of the chain obtained by
evaluating every variable at `U` in the coefficients of `c`. It is semilinear along this
evaluation. -/
noncomputable def signedFullToMinus :
    H.signedFullHomology ε χ hsq →ₛₗ[(aeval (R := ℤ) fun _ : Basepoint =>
      (Polynomial.X : Polynomial ℤ)).toRingHom]
      H.signedMinusHomology ε χ (signedMinusDifferential_comp_self_eq_zero_of_signedFullDifferential
        hsq) :=
  LinearMap.homologyMap
    (Finsupp.mapRange.linearMap
      (aeval fun _ : Basepoint => (Polynomial.X : Polynomial ℤ)).toRingHom.toSemilinearMap)
    hsq _ (LinearMap.ext fun c => mapRange_aeval_X_signedFullDifferential c)

/-- `signedFullToMinus` sends the class of a cycle `c` to the class of the chain obtained by
evaluating every variable at `U` in the coefficients of `c`. -/
theorem signedFullToMinus_homologyπ {c : H.Generator →₀ MvPolynomial Basepoint ℤ}
    (hc : c ∈ LinearMap.ker (H.signedFullDifferential ε χ)) :
    H.signedFullToMinus hsq ((H.signedFullDifferential ε χ).homologyπ hsq ⟨c, hc⟩) =
      (H.signedMinusDifferential ε χ).homologyπ _
        ⟨Finsupp.mapRange (aeval fun _ => (Polynomial.X : Polynomial ℤ)) (map_zero _) c, by
          rw [LinearMap.mem_ker, ← mapRange_aeval_X_signedFullDifferential, LinearMap.mem_ker.mp hc,
            Finsupp.mapRange_zero]⟩ :=
  LinearMap.homologyMap_homologyπ _ _ _ _ hc

variable (hsq) in
/-- The **map from the homology of the signed full differential to the integral `HF̂`** setting
every variable to `0`, when the counts are finite: the class of a cycle `c` goes to the class of the
chain of constant coefficients of `c`. It is semilinear along the constant coefficient. -/
noncomputable def signedFullToHat (hfin : ∀ x y, (H.minusDomains χ x y).Finite) :
    H.signedFullHomology ε χ hsq →ₛₗ[(constantCoeff : MvPolynomial Basepoint ℤ →+* ℤ)]
      H.signedHatHomology ε χ (signedHatDifferential_comp_self_eq_zero_of_signedFullDifferential
        hfin hsq) :=
  LinearMap.homologyMap (Finsupp.mapRange.linearMap (constantCoeff (R := ℤ)).toSemilinearMap)
    hsq _ (LinearMap.ext fun c => mapRange_constantCoeff_signedFullDifferential hfin c)

/-- `signedFullToHat` sends the class of a cycle `c` to the class of the chain of constant
coefficients of `c`. -/
theorem signedFullToHat_homologyπ (hfin : ∀ x y, (H.minusDomains χ x y).Finite)
    {c : H.Generator →₀ MvPolynomial Basepoint ℤ}
    (hc : c ∈ LinearMap.ker (H.signedFullDifferential ε χ)) :
    H.signedFullToHat hsq hfin ((H.signedFullDifferential ε χ).homologyπ hsq ⟨c, hc⟩) =
      (H.signedHatDifferential ε χ).homologyπ _
        ⟨Finsupp.mapRange constantCoeff (map_zero _) c, by
          rw [LinearMap.mem_ker, ← mapRange_constantCoeff_signedFullDifferential hfin,
            LinearMap.mem_ker.mp hc, Finsupp.mapRange_zero]⟩ :=
  LinearMap.homologyMap_homologyπ _ _ _ _ hc

namespace IsMaslovGrading

/-- **Setting every variable to `U` preserves degrees on integral homology**: the map from the
homology of the signed full differential to the integral `HF⁻` sends classes of degree `q` to
classes of degree `q`. It is only semilinear, so this is stated on elements. -/
theorem signedFullToMinus_mem_signedMinusHomologyGrading_piece (h : H.IsMaslovGrading χ gr)
    {q : ℚ} {y : H.signedFullHomology ε χ hsq}
    (hy : y ∈ (h.signedFullHomologyGrading ε hsq).piece q) :
    H.signedFullToMinus hsq y ∈ (h.signedMinusHomologyGrading ε
      (signedMinusDifferential_comp_self_eq_zero_of_signedFullDifferential hsq)).piece q := by
  obtain ⟨⟨c, hc⟩, hcq, rfl⟩ := h.mem_signedFullHomologyGrading_piece_iff.mp hy
  rw [signedFullToMinus_homologyπ]
  exact h.mem_signedMinusHomologyGrading_piece_iff.mpr
    ⟨_, mapRange_aeval_X_mem_minusGradedPiece hcq, rfl⟩

/-- **Setting every variable to `0` preserves degrees on integral homology**: when the counts are
finite, the map from the homology of the signed full differential to the integral `HF̂` sends
classes of degree `q` to classes of degree `q`. It is only semilinear, so this is stated on
elements. -/
theorem signedFullToHat_mem_signedHatHomologyGrading_piece (h : H.IsMaslovGrading χ gr)
    (hfin : ∀ x y, (H.minusDomains χ x y).Finite) {q : ℚ} {y : H.signedFullHomology ε χ hsq}
    (hy : y ∈ (h.signedFullHomologyGrading ε hsq).piece q) :
    H.signedFullToHat hsq hfin y ∈ (h.signedHatHomologyGrading ε
      (signedHatDifferential_comp_self_eq_zero_of_signedFullDifferential hfin hsq)).piece q := by
  obtain ⟨⟨c, hc⟩, hcq, rfl⟩ := h.mem_signedFullHomologyGrading_piece_iff.mp hy
  rw [signedFullToHat_homologyπ]
  exact h.mem_signedHatHomologyGrading_piece_iff.mpr
    ⟨_, mapRange_constantCoeff_mem_hatGrading_piece_of_mem_fullGradedPiece hcq, rfl⟩

end IsMaslovGrading

end HeegaardRegionSystem

end TauCeti
