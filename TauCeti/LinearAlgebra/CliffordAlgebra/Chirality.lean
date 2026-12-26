/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Complex
-- Private: the orthogonal-basis computations are used only inside proofs.
import TauCeti.Algebra.CharP.Invertible
import TauCeti.Analysis.Normed.Module.QuadraticMap
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Chirality and self-duality in the Clifford algebra of an oriented four-space

Let `V` be an oriented real inner product space of dimension four and `Q` a quadratic form on `V`
with `Q v = -‖v‖²`, so that in `CliffordAlgebra Q` the generators satisfy the Clifford relation
`c(v) c(w) + c(w) c(v) = -2 ⟪v, w⟫` of the spinor representations of the Seiberg–Witten equations.

The **chirality element** is `Γ = -c(e₁) c(e₂) c(e₃) c(e₄)` for a positively oriented orthonormal
basis `e`. It is defined here without a frame, as minus the image of the unit volume element of
`⋀⁴ V` under the quantization map `CliffordAlgebra.equivExterior`, and `chirality_eq` recovers
the displayed formula for *every* positively oriented orthonormal basis; this is the frame
independence of `Γ`. Moreover `Γ² = 1`, `Γ` anticommutes with every generator, and `Γ` is fixed
by reversal and by the grade involution. The first fact splits every Clifford module over `ℝ` into
the `±1` eigenspaces `W⁺` and `W⁻` of `Γ`, the second makes the generators exchange them, and the
last is the algebraic input for `Γ` to act self-adjointly on a Hermitian Clifford module; that
Hermitian statement is not made here.

Two-forms act through the Clifford bivector map
`c₂ = CliffordAlgebra.bivectorExterior Q : ⋀² V → CliffordAlgebra Q`, which sends `eᵢ ∧ eⱼ` to
`c(eᵢ) c(eⱼ)` for `i ≠ j`. The central identity of this file is the **self-duality relation**

  `c₂(⋆α) = Γ c₂(α)`,

where `⋆` is the Hodge star of the oriented space (`Orientation.hodgeStar`). As `c₂(α)` commutes
with `Γ`, anti-self-dual two-forms (`⋆α = -α`) act by zero on `W⁺` and self-dual ones act by zero
on `W⁻`: on `W⁺` only `Λ⁺` survives, which is what lets the curvature equation of the
Seiberg–Witten equations be written as an equation between self-dual two-forms and trace-free
endomorphisms of `W⁺`.

The quantitative form of this identification is the **anticommutator formula**

  `c₂(α) c₂(β) + c₂(β) c₂(α) = -2 ⟪α, β⟫ - 2 ⟪⋆α, β⟫ Γ`,

for the inner product of `⋀² V` induced by that of `V`. For self-dual `α` the right-hand side is
`-2 ⟪α, β⟫ (1 + Γ)`, so on `W⁺` the two-forms anticommute up to `-4 ⟪α, β⟫` and a self-dual
`α` squares to `-2 ‖α‖²`. In particular self-dual two-forms act faithfully on every nonzero
positive spinor. Taking traces over a positive half-spinor space of complex dimension two, this is
the normalization `⟪C(iα), C(iβ)⟫ = 4 ⟪α, β⟫` of the Clifford map `C` from imaginary self-dual
two-forms to trace-free endomorphisms of `W⁺`; that trace statement is not made here.

Finally, `Γ` is natural: an isometry of the quadratic forms that carries `o` to `o'` carries the
chirality element of `o` to that of `o'`. Hence a map of Clifford modules that intertwines the
generators along an orientation-preserving isometry intertwines the chirality elements, and an
equivalence doing so restricts to the positive half-spinors. These are the frame changes and
`Spinᶜ` transformations under which the Seiberg–Witten equations are invariant. The same holds for
a semilinear map commuting with the generators whose twist fixes the real scalars, such as a
conjugate-linear map of complex Clifford modules: it maps each eigenspace of `Γ` to the eigenspace
of the twisted eigenvalue (`CliffordAlgebra.map_mem_eigenspace_chirality`), so it preserves the
half-spinors, whose eigenvalues `±1` are real. A conjugate-linear isometric equivalence of
Hermitian Clifford modules thus restricts to each eigenspace of `Γ`, with conjugated eigenvalue,
and in particular to the positive half-spinors, as charge conjugation of spinors does.

## Main definitions

* `CliffordAlgebra.chirality Q o`: the chirality element `Γ` of `CliffordAlgebra Q`.
* `CliffordAlgebra.positiveHalfSpinors o ρ`: the positive half-spinors `W⁺`, the `+1` eigenspace
  of `Γ` acting on a Clifford module `ρ : CliffordAlgebra Q → End_K W`.
* `CliffordAlgebra.positiveHalfSpinorsEquiv o ρ o' ρ' U hU`: the restriction `W⁺ ≃ W'⁺` of an
  equivalence of Clifford modules `U` that intertwines the chirality elements.
* `CliffordAlgebra.eigenspaceChiralityConjEquiv o ρ ρ' j hj hε`: the restriction
  `W^ε ≃ W'^ε'`, `ε' = conj ε`, of a conjugate-linear isometric equivalence `j` of Hermitian
  Clifford modules commuting with the generators to the eigenspaces of `Γ`.
* `CliffordAlgebra.positiveHalfSpinorsConjEquiv o ρ ρ' j hj`: the restriction `W⁺ ≃ W'⁺` of a
  conjugate-linear isometric equivalence `j` of Hermitian Clifford modules commuting with the
  generators.

## Main results

* `CliffordAlgebra.chirality_eq_neg_volumeElement`: `Γ` is minus the volume element
  `CliffordAlgebra.volumeElement Q o` of the oriented four-space, and
  `CliffordAlgebra.ofBaseChangeAux_chirality`: its image in the complexified Clifford algebra is
  the normalized complex volume element `CliffordAlgebra.complexVolume Q o`.
* `CliffordAlgebra.chirality_eq`: `Γ = -c(e₁) c(e₂) c(e₃) c(e₄)` for every positively
  oriented orthonormal basis `e`.
* `CliffordAlgebra.chirality_mul_self`: `Γ² = 1`.
* `CliffordAlgebra.chirality_mul_self_of_forall_eq_zero`: for the zero quadratic form the chirality
  element squares to zero.
* `CliffordAlgebra.chirality_mul_ι`: `Γ c(v) = -c(v) Γ`, and
  `CliffordAlgebra.ofBaseChangeAux_chirality_mul_ι`: the same for the image of `Γ` in the Clifford
  algebra of a base change, against every vector of `A ⊗[ℝ] V`.
* `CliffordAlgebra.reverse_chirality`, `CliffordAlgebra.involute_chirality`: `Γ` is
  fixed by reversal and by the grade involution.
* `CliffordAlgebra.chirality_mul`: `Γ x = involute(x) Γ`, and
  `CliffordAlgebra.commute_chirality_of_mem_even`: `Γ` commutes with every even element.
* `CliffordAlgebra.commute_chirality_bivectorExterior`: two-forms commute with `Γ`, and
  `CliffordAlgebra.mapsTo_positiveHalfSpinors`: such elements preserve `W⁺`.
* `CliffordAlgebra.bivectorExterior_hodgeStar`: the self-duality relation
  `c₂(⋆α) = Γ c₂(α)`.
* `CliffordAlgebra.bivectorExterior_smul_eq_zero_of_hodgeStar_eq_neg` and
  `CliffordAlgebra.bivectorExterior_smul_eq_zero_of_hodgeStar_eq_self`: anti-self-dual
  two-forms annihilate `W⁺`, and self-dual two-forms annihilate `W⁻`.
* `CliffordAlgebra.bivectorExterior_mul_bivectorExterior_add_swap`: the anticommutator formula
  `c₂(α) c₂(β) + c₂(β) c₂(α) = -2 ⟪α, β⟫ - 2 ⟪⋆α, β⟫ Γ`, and
  `CliffordAlgebra.bivectorExterior_mul_self`: `c₂(α)² = -‖α‖² - ⟪⋆α, α⟫ Γ`.
* `CliffordAlgebra.bivectorExterior_mul_bivectorExterior_add_swap_of_hodgeStar_eq_self` and
  `CliffordAlgebra.bivectorExterior_mul_bivectorExterior_add_swap_of_hodgeStar_eq_neg`: the
  anticommutator of a self-dual (anti-self-dual) two-form is `-2 ⟪α, β⟫ (1 ± Γ)`.
* `CliffordAlgebra.bivectorExterior_smul_bivectorExterior_smul_add_swap_of_hodgeStar_eq_self` and
  `CliffordAlgebra.bivectorExterior_smul_bivectorExterior_smul_self_of_hodgeStar_eq_self`: on
  positive spinors a self-dual `α` satisfies `c₂(α) c₂(β) + c₂(β) c₂(α) = -4 ⟪α, β⟫` and
  `c₂(α)² = -2 ‖α‖²`; the `_of_hodgeStar_eq_neg` versions are the same on negative spinors for
  anti-self-dual `α`.
* `CliffordAlgebra.bivectorExterior_smul_eq_zero_iff_of_hodgeStar_eq_self` and
  `CliffordAlgebra.bivectorExterior_smul_eq_zero_iff_of_hodgeStar_eq_neg`: self-dual two-forms
  act faithfully on nonzero positive spinors, and anti-self-dual ones on nonzero negative spinors.
* `CliffordAlgebra.mem_positiveHalfSpinors_of_bivectorExterior_apply_add_eq`: for self-dual `ω`
  and positive `u₀`, a solution `ψ` of `c₂(x) u₀ + c₂(ω) ψ = μ ψ` with `μ` regular on `W` is
  positive.
* `CliffordAlgebra.map_chirality`: the algebra map induced by an isometry `e` of the quadratic
  forms sends the chirality element of `o` to that of the transported orientation.
* `CliffordAlgebra.comp_chirality_eq_chirality_comp`: a map of Clifford modules intertwining the
  generators along an orientation-preserving linear isometry intertwines the chirality elements.
* `CliffordAlgebra.map_mem_positiveHalfSpinors`: a semilinear map of Clifford modules commuting
  with the generators, whose twist fixes the real scalars, preserves the positive half-spinors.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I, §5 and Chapter IV, §1.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1–§4.1.
-/

public section

noncomputable section

namespace CliffordAlgebra

open Module exteriorPower Set
open scoped RealInnerProductSpace TensorProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Q : QuadraticForm ℝ V}

variable [Fact (finrank ℝ V = 4)]

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 3

variable (Q) (o : Orientation ℝ V (Fin 4))

/-- The chirality element `Γ` of the Clifford algebra of an oriented four-dimensional real inner
product space: minus the quantization of the unit volume element of `⋀⁴ V`. When
`Q v = -‖v‖²`, it equals `-c(e₁) c(e₂) c(e₃) c(e₄)` for every positively oriented orthonormal
basis `e` (`CliffordAlgebra.chirality_eq`). -/
def chirality : CliffordAlgebra Q :=
  -(equivExterior Q).symm (o.volumeEquiv.symm 1 : ExteriorAlgebra ℝ V)

/-- Unfolding lemma for `CliffordAlgebra.chirality`. -/
theorem chirality_def :
    chirality Q o = -(equivExterior Q).symm (o.volumeEquiv.symm 1 : ExteriorAlgebra ℝ V) :=
  (rfl)

/-- The chirality element is minus the volume element `CliffordAlgebra.volumeElement Q o` of the
oriented four-space. -/
theorem chirality_eq_neg_volumeElement : chirality Q o = -volumeElement Q o := by
  rw [chirality_def, volumeElement_def]

variable {Q}

/-- **The chirality element is the normalized complex volume element**: the image of `Γ` in the
complexified Clifford algebra is `CliffordAlgebra.complexVolume Q o = i ^ 2 c(e₁) ⋯ c(e₄)`. -/
theorem ofBaseChangeAux_chirality : ofBaseChangeAux ℂ Q (chirality Q o) = complexVolume Q o := by
  rw [chirality_eq_neg_volumeElement, map_neg, complexVolume_def]
  norm_num

section Form

variable (hQ : ∀ v, Q v = -‖v‖ ^ 2)
include hQ

/-- **Frame independence of the chirality element**: `Γ = -c(e₁) c(e₂) c(e₃) c(e₄)` for every
positively oriented orthonormal basis `e`. -/
theorem chirality_eq (b : OrthonormalBasis (Fin 4) ℝ V) (hb : b.toBasis.orientation = o) :
    chirality Q o = -(ι Q (b 0) * ι Q (b 1) * ι Q (b 2) * ι Q (b 3)) := by
  rw [chirality_eq_neg_volumeElement, volumeElement_eq o b hb (b.isOrthoᵢ_associated hQ)]
  simp [List.finRange_succ, mul_assoc]

/-- A positively oriented orthonormal basis of the oriented four-space. -/
private abbrev frame : OrthonormalBasis (Fin 4) ℝ V :=
  o.finOrthonormalBasis (by norm_num) Fact.out

omit hQ in
private theorem frame_orientation : (frame o).toBasis.orientation = o :=
  o.finOrthonormalBasis_orientation _ _

/-- **The chirality element is an involution**: `Γ² = 1`. -/
@[simp]
theorem chirality_mul_self : chirality Q o * chirality Q o = 1 := by
  rw [chirality_eq_neg_volumeElement, neg_mul_neg, volumeElement_mul_self o hQ]
  norm_num

omit hQ in
/-- For the zero quadratic form the chirality element squares to zero, in contrast to
`CliffordAlgebra.chirality_mul_self`. -/
theorem chirality_mul_self_of_forall_eq_zero (hQ₀ : ∀ v, Q v = 0) :
    chirality Q o * chirality Q o = 0 := by
  rw [chirality_eq_neg_volumeElement, neg_mul_neg,
    volumeElement_mul_self_of_forall_eq_zero o four_ne_zero hQ₀]

omit hQ in
/-- **The chirality element anticommutes with every generator**: `Γ c(v) = -c(v) Γ`. -/
theorem chirality_mul_ι (v : V) : chirality Q o * ι Q v = -(ι Q v * chirality Q o) := by
  rw [chirality_eq_neg_volumeElement, neg_mul, mul_neg,
    volumeElement_mul_ι_of_even o (by decide) v]

omit hQ in
/-- **The base-changed chirality element anticommutes with every vector**: for a commutative
`ℝ`-algebra `A`, the image of `Γ` in `CliffordAlgebra (Q.baseChange A)` anticommutes with `ι z`
for every `z : A ⊗[ℝ] V`. -/
theorem ofBaseChangeAux_chirality_mul_ι (A : Type*) [CommRing A] [Algebra ℝ A] (z : A ⊗[ℝ] V) :
    ofBaseChangeAux A Q (chirality Q o) * ι (Q.baseChange A) z =
      -(ι (Q.baseChange A) z * ofBaseChangeAux A Q (chirality Q o)) := by
  induction z using TensorProduct.inductionOn with
  | tmul a v =>
    simp only [ι_baseChange_tmul_eq_smul_ofBaseChangeAux, mul_smul_comm, smul_mul_assoc,
      ← map_mul, chirality_mul_ι o, map_neg,
      smul_neg]
  | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy, neg_add]

omit hQ in
/-- The chirality element is fixed by reversal. Together with `involute_chirality`, it is fixed by
the Clifford conjugation `involute ∘ reverse`. -/
@[simp]
theorem reverse_chirality : reverse (chirality Q o) = chirality Q o := by
  simp [chirality_eq_neg_volumeElement]

omit hQ in
/-- The chirality element is even: it is fixed by the grade involution. -/
@[simp]
theorem involute_chirality : involute (chirality Q o) = chirality Q o := by
  norm_num [chirality_eq_neg_volumeElement]

omit hQ in
/-- `Γ x = involute(x) Γ` for every Clifford element `x`: the chirality element commutes with
even elements and anticommutes with odd ones. -/
theorem chirality_mul (x : CliffordAlgebra Q) :
    chirality Q o * x = involute x * chirality Q o := by
  rw [chirality_eq_neg_volumeElement, neg_mul, mul_neg,
    volumeElement_mul_eq_involute_mul o (by decide)]

omit hQ in
/-- **Even Clifford elements commute with the chirality element.** -/
theorem commute_chirality_of_mem_even {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 0) :
    Commute (chirality Q o) x := by
  rw [Commute, SemiconjBy, chirality_mul o, involute_eq_of_mem_even hx]

omit hQ in
/-- **Two-forms commute with the chirality element**, since `Γ` anticommutes with each of the two
generators in a bivector. -/
theorem commute_chirality_bivectorExterior (x : ⋀[ℝ]^2 V) :
    Commute (chirality Q o) (bivectorExterior Q x) := by
  have hι : ∀ a b : V, chirality Q o * (ι Q a * ι Q b) = ι Q a * ι Q b * chirality Q o := by
    intro a b
    rw [← mul_assoc, chirality_mul_ι o, neg_mul, mul_assoc, chirality_mul_ι o, mul_neg,
      neg_neg, mul_assoc]
  have hmem : bivectorExterior Q x ∈ Subalgebra.toSubmodule
      (Subalgebra.centralizer ℝ {chirality Q o}) := by
    refine bivectorExterior_range_le_of_bivector_mem Q _ (fun a b ↦ ?_)
      (LinearMap.mem_range_self _ x)
    rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    rw [bivector_def, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hι, hι]
  exact (Subalgebra.mem_centralizer_iff ℝ).1 hmem _ rfl

/-- For a two-element set `s` of frame indices, `e_s e_{sᶜ} = -ε Γ`, where `ε` is the shuffle
sign of `s`. -/
private theorem basis_mul_basis_compl (hcard : 2 + 2 = Fintype.card (Fin 4))
    (s : powersetCard (Fin 4) 2) :
    basis Q (frame o).toBasis s * basis Q (frame o).toBasis (powersetCard.compl hcard s) =
      powersetCard.sign s • -chirality Q o := by
  set t := powersetCard.compl hcard s
  have hst : Disjoint s.val t.val :=
    (powersetCard.disjoint_iff_eq_compl hcard).2
      ((powersetCard.compl hcard).symm_apply_apply s).symm
  have hunion : (powersetCard.disjUnion hst : Finset (Fin 4)) = Finset.univ :=
    Finset.eq_univ_of_card _ <| by
      rw [powersetCard.coe_disjUnion, Finset.card_disjUnion, powersetCard.mem_iff.1 s.property,
        powersetCard.mem_iff.1 t.property]
      exact hcard
  rw [basis_mul_basis_of_disjoint ((frame o).isOrthoᵢ_associated hQ) hst,
    ← powersetCard.sign_eq_permOfDisjoint_sign hcard s t hst, hunion,
    chirality_eq_neg_volumeElement, volumeElement_eq_basis o (frame o) (frame_orientation o),
    neg_neg]

/-- **The self-duality relation**: the Clifford action of the Hodge dual of a two-form is the
chirality element times the action of the two-form, `c₂(⋆α) = Γ c₂(α)`. -/
theorem bivectorExterior_hodgeStar (hkl : 2 + 2 = finrank ℝ V) (x : ⋀[ℝ]^2 V) :
    bivectorExterior Q (o.hodgeStar hkl x) = chirality Q o * bivectorExterior Q x := by
  set b := frame o
  have hcard : 2 + 2 = Fintype.card (Fin 4) := rfl
  -- Compare both sides as linear maps on the orthonormal basis `e_s` of `⋀² V`.
  refine LinearMap.congr_fun ((b.toBasis.exteriorPower 2).ext
    (f₁ := (bivectorExterior Q).comp (o.hodgeStar hkl).toLinearMap)
    (f₂ := (LinearMap.mulLeft ℝ (chirality Q o)).comp (bivectorExterior Q)) fun s ↦ ?_) x
  -- With `A = e_s`, `C = e_t` and `ε` the shuffle sign, `A C = -ε Γ` and `A² = -1`.
  set A := basis Q b.toBasis s
  set C := basis Q b.toBasis (powersetCard.compl hcard s)
  set ε := powersetCard.sign s
  have hAC : A * C = ε • -chirality Q o := basis_mul_basis_compl o hQ hcard s
  have hAA : A * A = -1 := by
    rw [basis_mul_self_of_orthonormal hQ, powersetCard.mem_iff.1 s.property]
    norm_num
  have hcomm : A * chirality Q o = chirality Q o * A := by
    have h := (commute_chirality_bivectorExterior (Q := Q) o (b.toBasis.exteriorPower 2 s)).eq.symm
    rwa [bivectorExterior_exteriorPower_basis] at h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.mulLeft_apply]
  rw [o.hodgeStar_basis b (frame_orientation o) hkl s, map_zsmul_unit,
    bivectorExterior_exteriorPower_basis, bivectorExterior_exteriorPower_basis]
  -- `C = -(A A) C = -A (A C) = ε A Γ`, and `ε² = 1`.
  calc ε • C = ε • (-(A * A) * C) := by rw [hAA, neg_neg, one_mul]
    _ = (ε * ε) • (A * chirality Q o) := by
      rw [neg_mul, mul_assoc, hAC, mul_smul_comm, mul_neg]
      simp only [smul_neg, neg_neg, smul_smul]
    _ = chirality Q o * A := by rw [Int.units_mul_self, one_smul, hcomm]

/-- An anti-self-dual two-form `α`, `⋆α = -α`, satisfies `c₂(α) Γ = -c₂(α)`. -/
theorem bivectorExterior_mul_chirality_of_hodgeStar_eq_neg (hkl : 2 + 2 = finrank ℝ V)
    {x : ⋀[ℝ]^2 V} (hx : o.hodgeStar hkl x = -x) :
    bivectorExterior Q x * chirality Q o = -bivectorExterior Q x := by
  rw [← (commute_chirality_bivectorExterior o x).eq, ← bivectorExterior_hodgeStar o hQ hkl,
    hx, map_neg]

/-- A self-dual two-form `α`, `⋆α = α`, satisfies `c₂(α) Γ = c₂(α)`. -/
theorem bivectorExterior_mul_chirality_of_hodgeStar_eq_self (hkl : 2 + 2 = finrank ℝ V)
    {x : ⋀[ℝ]^2 V} (hx : o.hodgeStar hkl x = x) :
    bivectorExterior Q x * chirality Q o = bivectorExterior Q x := by
  rw [← (commute_chirality_bivectorExterior o x).eq, ← bivectorExterior_hodgeStar o hQ hkl, hx]

/-! ### The anticommutator of two two-forms -/

/-- `e_s` anticommutes with the generators `c(e_i)` it contains. -/
private theorem basis_frame_mul_ι_of_mem (s : powersetCard (Fin 4) 2) {i : Fin 4}
    (hi : i ∈ s.val) : basis Q (frame o).toBasis s * ι Q (frame o i) =
      -(ι Q (frame o i) * basis Q (frame o).toBasis s) := by
  rw [← OrthonormalBasis.coe_toBasis, basis_mul_ι_of_mem ((frame o).isOrthoᵢ_associated hQ) hi,
    powersetCard.mem_iff.1 s.property]
  simp

/-- `e_s` commutes with the generators `c(e_i)` it does not contain. -/
private theorem basis_frame_mul_ι_of_notMem (s : powersetCard (Fin 4) 2) {i : Fin 4}
    (hi : i ∉ s.val) : basis Q (frame o).toBasis s * ι Q (frame o i) =
      ι Q (frame o i) * basis Q (frame o).toBasis s := by
  rw [← OrthonormalBasis.coe_toBasis, basis_mul_ι_of_notMem ((frame o).isOrthoᵢ_associated hQ) hi,
    powersetCard.mem_iff.1 s.property]
  simp

/-- `e_t` commutes with `e_s` when `s` and `t` are disjoint, since each generator of `e_t` is
absent from `s`. -/
private theorem basis_frame_mul_comm_of_disjoint {s t : powersetCard (Fin 4) 2}
    (hdisj : Disjoint s.val t.val) :
    basis Q (frame o).toBasis t * basis Q (frame o).toBasis s =
      basis Q (frame o).toBasis s * basis Q (frame o).toBasis t := by
  obtain ⟨k, l, hmem, ht⟩ := exists_basis_eq_ι_mul ((frame o).isOrthoᵢ_associated hQ) t
  rw [OrthonormalBasis.coe_toBasis] at ht
  have hk : k ∉ s.val := Finset.disjoint_right.1 hdisj ((hmem k).2 (Or.inl rfl))
  have hl : l ∉ s.val := Finset.disjoint_right.1 hdisj ((hmem l).2 (Or.inr rfl))
  rw [ht, mul_assoc, ← basis_frame_mul_ι_of_notMem o hQ s hl, ← mul_assoc,
    ← basis_frame_mul_ι_of_notMem o hQ s hk, mul_assoc]

/-- `e_s` anticommutes with `e_t` when `t` shares exactly one index with `s`. -/
private theorem basis_frame_mul_anticomm_of_one_shared {s t : powersetCard (Fin 4) 2}
    (hts : ¬ t.val ⊆ s.val) (hdisj : ¬ Disjoint s.val t.val) :
    basis Q (frame o).toBasis s * basis Q (frame o).toBasis t =
      -(basis Q (frame o).toBasis t * basis Q (frame o).toBasis s) := by
  obtain ⟨k, l, hmem, ht⟩ := exists_basis_eq_ι_mul ((frame o).isOrthoᵢ_associated hQ) t
  rw [OrthonormalBasis.coe_toBasis] at ht
  -- `t` shares exactly one index `i` with `s`; let `j` be the other one. Then `e_s` anticommutes
  -- with `c(e_i)` and commutes with `c(e_j)`, so it anticommutes with `e_t`.
  obtain ⟨j, hjt, hjs⟩ := Finset.not_subset.1 hts
  obtain ⟨i, his, hit⟩ := Finset.not_disjoint_iff.1 hdisj
  have hi : SemiconjBy (basis Q (frame o).toBasis s) (ι Q (frame o i)) (-ι Q (frame o i)) := by
    rw [SemiconjBy, basis_frame_mul_ι_of_mem o hQ s his, neg_mul]
  have hj : SemiconjBy (basis Q (frame o).toBasis s) (ι Q (frame o j)) (ι Q (frame o j)) :=
    basis_frame_mul_ι_of_notMem o hQ s hjs
  rw [ht]
  rcases (hmem i).1 hit with rfl | rfl <;> rcases (hmem j).1 hjt with rfl | rfl
  · exact absurd his hjs
  · rw [(hi.mul_right hj).eq, neg_mul, neg_mul]
  · rw [(hj.mul_right hi).eq, mul_neg, neg_mul]
  · exact absurd his hjs

/-- The anticommutator formula on the orthonormal basis `e_s` of `⋀² V` induced by the frame. -/
private theorem bivectorExterior_basis_mul_add_swap (hkl : 2 + 2 = finrank ℝ V)
    (s t : powersetCard (Fin 4) 2) :
    bivectorExterior Q ((frame o).toBasis.exteriorPower 2 s) *
        bivectorExterior Q ((frame o).toBasis.exteriorPower 2 t) +
      bivectorExterior Q ((frame o).toBasis.exteriorPower 2 t) *
        bivectorExterior Q ((frame o).toBasis.exteriorPower 2 s) =
      algebraMap ℝ (CliffordAlgebra Q)
          (-2 * ⟪(frame o).toBasis.exteriorPower 2 s, (frame o).toBasis.exteriorPower 2 t⟫) -
        (2 * ⟪o.hodgeStar hkl ((frame o).toBasis.exteriorPower 2 s),
          (frame o).toBasis.exteriorPower 2 t⟫) • chirality Q o := by
  have hcard : 2 + 2 = Fintype.card (Fin 4) := rfl
  -- The basis `e_s` is orthonormal, and `⋆ e_s = ε e_{sᶜ}`.
  rw [o.hodgeStar_basis (frame o) (frame_orientation o) hkl s, Units.smul_def,
    ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, (frame o).inner_toBasis_exteriorPower,
    (frame o).inner_toBasis_exteriorPower, bivectorExterior_exteriorPower_basis,
    bivectorExterior_exteriorPower_basis]
  by_cases hts : t.val ⊆ s.val
  · -- `t ⊆ s`, so `t = s` and `e_s² = -1`.
    have hts : t = s := Subtype.ext <| Finset.eq_of_subset_of_card_le hts
      (by rw [powersetCard.mem_iff.1 s.property, powersetCard.mem_iff.1 t.property])
    subst hts
    obtain ⟨k, l, hmem, -⟩ := exists_basis_eq_ι_mul ((frame o).isOrthoᵢ_associated hQ) t
    have hk : k ∈ t.val := (hmem k).2 (Or.inl rfl)
    have hne : powersetCard.compl hcard t ≠ t := fun h ↦ by
      have hk' : k ∈ powersetCard.compl hcard t := by rw [h]; exact hk
      exact powersetCard.mem_compl.1 hk' hk
    have hAA : basis Q (frame o).toBasis t * basis Q (frame o).toBasis t = -1 := by
      rw [basis_mul_self_of_orthonormal hQ, powersetCard.mem_iff.1 t.property]
      norm_num
    rw [ite_eq_left rfl, ite_eq_right hne, hAA, Algebra.algebraMap_eq_smul_one]
    module
  by_cases hdisj : Disjoint s.val t.val
  · -- `t` is disjoint from `s`, so `t = sᶜ`, and `e_s` commutes with `e_t`.
    obtain ⟨k, l, hmem, -⟩ := exists_basis_eq_ι_mul ((frame o).isOrthoᵢ_associated hQ) t
    have hk : k ∉ s.val := Finset.disjoint_right.1 hdisj ((hmem k).2 (Or.inl rfl))
    have hst : s ≠ t := fun h ↦ hk (h ▸ (hmem k).2 (Or.inl rfl))
    have hct : t = powersetCard.compl hcard s :=
      (powersetCard.disjoint_iff_eq_compl hcard).1 hdisj.symm
    rw [ite_eq_right hst, ite_eq_left hct.symm, basis_frame_mul_comm_of_disjoint o hQ hdisj, hct,
      basis_mul_basis_compl o hQ hcard s, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
    simp only [mul_zero, map_zero, zero_sub, mul_one, smul_neg]
    module
  -- `t` shares exactly one index with `s`, so `e_s` anticommutes with `e_t`.
  obtain ⟨j, hjt, hjs⟩ := Finset.not_subset.1 hts
  obtain ⟨i, his, hit⟩ := Finset.not_disjoint_iff.1 hdisj
  have hst : s ≠ t := fun h ↦ hjs (h ▸ hjt)
  have hct : powersetCard.compl hcard s ≠ t := fun h ↦
    powersetCard.mem_compl.1 (h ▸ hit : i ∈ powersetCard.compl hcard s) his
  rw [ite_eq_right hst, ite_eq_right hct, basis_frame_mul_anticomm_of_one_shared o hQ hts hdisj]
  simp

/-- **The anticommutator of two two-forms** in the Clifford algebra of an oriented four-space:
`c₂(α) c₂(β) + c₂(β) c₂(α) = -2 ⟪α, β⟫ - 2 ⟪⋆α, β⟫ Γ`. Since `α ∧ β = ⟪⋆α, β⟫ vol`, the
coefficient of `Γ` is minus twice the volume of `α ∧ β`. -/
theorem bivectorExterior_mul_bivectorExterior_add_swap (hkl : 2 + 2 = finrank ℝ V)
    (x y : ⋀[ℝ]^2 V) :
    bivectorExterior Q x * bivectorExterior Q y + bivectorExterior Q y * bivectorExterior Q x =
      algebraMap ℝ (CliffordAlgebra Q) (-2 * ⟪x, y⟫) -
        (2 * ⟪o.hodgeStar hkl x, y⟫) • chirality Q o := by
  -- Both sides are bilinear in `(α, β)`; compare them on the orthonormal basis of `⋀² V`.
  let B : ⋀[ℝ]^2 V →ₗ[ℝ] ⋀[ℝ]^2 V →ₗ[ℝ] CliffordAlgebra Q := LinearMap.mk₂ ℝ
    (fun x y ↦ bivectorExterior Q x * bivectorExterior Q y +
      bivectorExterior Q y * bivectorExterior Q x -
      ((-2 * ⟪x, y⟫) • 1 - (2 * ⟪o.hodgeStar hkl x, y⟫) • chirality Q o))
    (fun x x' y ↦ by
      simp only [map_add, add_mul, mul_add, inner_add_left]
      module)
    (fun r x y ↦ by
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, real_inner_smul_left]
      module)
    (fun x y y' ↦ by
      simp only [map_add, add_mul, mul_add, inner_add_right]
      module)
    (fun r x y ↦ by
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, real_inner_smul_right]
      module)
  have hB : B = 0 := LinearMap.ext_basis ((frame o).toBasis.exteriorPower 2)
    ((frame o).toBasis.exteriorPower 2) fun s t ↦ by
      simp only [B, LinearMap.mk₂_apply, LinearMap.zero_apply, sub_eq_zero,
        bivectorExterior_basis_mul_add_swap o hQ hkl s t, Algebra.algebraMap_eq_smul_one]
  have h := LinearMap.congr_fun₂ hB x y
  simp only [B, LinearMap.mk₂_apply, LinearMap.zero_apply, sub_eq_zero] at h
  rw [h, Algebra.algebraMap_eq_smul_one]

/-- **The square of a two-form**: `c₂(α)² = -‖α‖² - ⟪⋆α, α⟫ Γ`. -/
theorem bivectorExterior_mul_self (hkl : 2 + 2 = finrank ℝ V) (x : ⋀[ℝ]^2 V) :
    bivectorExterior Q x * bivectorExterior Q x =
      algebraMap ℝ (CliffordAlgebra Q) (-‖x‖ ^ 2) - ⟪o.hodgeStar hkl x, x⟫ • chirality Q o := by
  have h := bivectorExterior_mul_bivectorExterior_add_swap o hQ hkl x x
  rw [real_inner_self_eq_norm_sq, Algebra.algebraMap_eq_smul_one] at h
  rw [Algebra.algebraMap_eq_smul_one]
  refine smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0) ?_
  simp only [two_smul, h]
  module

/-- For a self-dual two-form `α`, `⋆α = α`, the anticommutator is
`c₂(α) c₂(β) + c₂(β) c₂(α) = -2 ⟪α, β⟫ (1 + Γ)`. -/
theorem bivectorExterior_mul_bivectorExterior_add_swap_of_hodgeStar_eq_self
    (hkl : 2 + 2 = finrank ℝ V) {x : ⋀[ℝ]^2 V} (hx : o.hodgeStar hkl x = x) (y : ⋀[ℝ]^2 V) :
    bivectorExterior Q x * bivectorExterior Q y + bivectorExterior Q y * bivectorExterior Q x =
      (-2 * ⟪x, y⟫) • (1 + chirality Q o) := by
  rw [bivectorExterior_mul_bivectorExterior_add_swap o hQ hkl, hx, Algebra.algebraMap_eq_smul_one]
  module

/-- For an anti-self-dual two-form `α`, `⋆α = -α`, the anticommutator is
`c₂(α) c₂(β) + c₂(β) c₂(α) = -2 ⟪α, β⟫ (1 - Γ)`. -/
theorem bivectorExterior_mul_bivectorExterior_add_swap_of_hodgeStar_eq_neg
    (hkl : 2 + 2 = finrank ℝ V) {x : ⋀[ℝ]^2 V} (hx : o.hodgeStar hkl x = -x) (y : ⋀[ℝ]^2 V) :
    bivectorExterior Q x * bivectorExterior Q y + bivectorExterior Q y * bivectorExterior Q x =
      (-2 * ⟪x, y⟫) • (1 - chirality Q o) := by
  rw [bivectorExterior_mul_bivectorExterior_add_swap o hQ hkl, hx, inner_neg_left,
    Algebra.algebraMap_eq_smul_one]
  module

variable {S : Type*} [AddCommGroup S] [Module (CliffordAlgebra Q) S]

/-- **Anti-self-dual two-forms annihilate positive spinors**: if `Γ ψ = ψ` and `⋆α = -α`, then
`c₂(α) ψ = 0`. -/
theorem bivectorExterior_smul_eq_zero_of_hodgeStar_eq_neg (hkl : 2 + 2 = finrank ℝ V)
    {x : ⋀[ℝ]^2 V} (hx : o.hodgeStar hkl x = -x) {ψ : S} (hψ : chirality Q o • ψ = ψ) :
    bivectorExterior Q x • ψ = 0 := by
  -- `2` is invertible in the real Clifford algebra, so a spinor equal to its negative is zero.
  let : Invertible (2 : CliffordAlgebra Q) :=
    (Invertible.map (algebraMap ℝ (CliffordAlgebra Q)) 2).copy 2 (map_ofNat _ 2).symm
  refine TauCeti.eq_zero_of_eq_neg_of_invertible_two (R := CliffordAlgebra Q) ?_
  conv_lhs => rw [← hψ, smul_smul, bivectorExterior_mul_chirality_of_hodgeStar_eq_neg o hQ hkl hx]
  rw [neg_smul]

/-- **Self-dual two-forms annihilate negative spinors**: if `Γ ψ = -ψ` and `⋆α = α`, then
`c₂(α) ψ = 0`. -/
theorem bivectorExterior_smul_eq_zero_of_hodgeStar_eq_self (hkl : 2 + 2 = finrank ℝ V)
    {x : ⋀[ℝ]^2 V} (hx : o.hodgeStar hkl x = x) {ψ : S} (hψ : chirality Q o • ψ = -ψ) :
    bivectorExterior Q x • ψ = 0 := by
  -- `2` is invertible in the real Clifford algebra, so a spinor equal to its negative is zero.
  let : Invertible (2 : CliffordAlgebra Q) :=
    (Invertible.map (algebraMap ℝ (CliffordAlgebra Q)) 2).copy 2 (map_ofNat _ 2).symm
  refine TauCeti.eq_zero_of_eq_neg_of_invertible_two (R := CliffordAlgebra Q) ?_
  conv_lhs => rw [← bivectorExterior_mul_chirality_of_hodgeStar_eq_self o hQ hkl hx, ← smul_smul,
    hψ, smul_neg]

section RealModule

variable [Module ℝ S] [IsScalarTower ℝ (CliffordAlgebra Q) S]

/-- **Self-dual two-forms anticommute on positive spinors up to their inner product**: if
`Γ ψ = ψ` and `⋆α = α`, then `c₂(α) c₂(β) ψ + c₂(β) c₂(α) ψ = -4 ⟪α, β⟫ ψ`. -/
theorem bivectorExterior_smul_bivectorExterior_smul_add_swap_of_hodgeStar_eq_self
    (hkl : 2 + 2 = finrank ℝ V) {x : ⋀[ℝ]^2 V} (hx : o.hodgeStar hkl x = x) (y : ⋀[ℝ]^2 V)
    {ψ : S} (hψ : chirality Q o • ψ = ψ) :
    bivectorExterior Q x • bivectorExterior Q y • ψ +
        bivectorExterior Q y • bivectorExterior Q x • ψ =
      (-4 * ⟪x, y⟫) • ψ := by
  rw [smul_smul, smul_smul, ← add_smul,
    bivectorExterior_mul_bivectorExterior_add_swap_of_hodgeStar_eq_self o hQ hkl hx, smul_assoc,
    add_smul, one_smul, hψ, ← two_smul ℝ ψ, smul_smul]
  ring_nf

/-- **Anti-self-dual two-forms anticommute on negative spinors up to their inner product**: if
`Γ ψ = -ψ` and `⋆α = -α`, then `c₂(α) c₂(β) ψ + c₂(β) c₂(α) ψ = -4 ⟪α, β⟫ ψ`. -/
theorem bivectorExterior_smul_bivectorExterior_smul_add_swap_of_hodgeStar_eq_neg
    (hkl : 2 + 2 = finrank ℝ V) {x : ⋀[ℝ]^2 V} (hx : o.hodgeStar hkl x = -x) (y : ⋀[ℝ]^2 V)
    {ψ : S} (hψ : chirality Q o • ψ = -ψ) :
    bivectorExterior Q x • bivectorExterior Q y • ψ +
        bivectorExterior Q y • bivectorExterior Q x • ψ =
      (-4 * ⟪x, y⟫) • ψ := by
  rw [smul_smul, smul_smul, ← add_smul,
    bivectorExterior_mul_bivectorExterior_add_swap_of_hodgeStar_eq_neg o hQ hkl hx, smul_assoc,
    sub_smul, one_smul, hψ, sub_neg_eq_add, ← two_smul ℝ ψ, smul_smul]
  ring_nf

/-- A self-dual two-form squares to `-2 ‖α‖²` on positive spinors: if `Γ ψ = ψ` and `⋆α = α`,
then `c₂(α) c₂(α) ψ = -2 ‖α‖² ψ`. -/
theorem bivectorExterior_smul_bivectorExterior_smul_self_of_hodgeStar_eq_self
    (hkl : 2 + 2 = finrank ℝ V) {x : ⋀[ℝ]^2 V} (hx : o.hodgeStar hkl x = x) {ψ : S}
    (hψ : chirality Q o • ψ = ψ) :
    bivectorExterior Q x • bivectorExterior Q x • ψ = (-2 * ‖x‖ ^ 2) • ψ := by
  rw [smul_smul, bivectorExterior_mul_self o hQ hkl, hx, real_inner_self_eq_norm_sq, sub_smul,
    smul_assoc, hψ, algebraMap_smul]
  module

/-- An anti-self-dual two-form squares to `-2 ‖α‖²` on negative spinors: if `Γ ψ = -ψ` and
`⋆α = -α`, then `c₂(α) c₂(α) ψ = -2 ‖α‖² ψ`. -/
theorem bivectorExterior_smul_bivectorExterior_smul_self_of_hodgeStar_eq_neg
    (hkl : 2 + 2 = finrank ℝ V) {x : ⋀[ℝ]^2 V} (hx : o.hodgeStar hkl x = -x) {ψ : S}
    (hψ : chirality Q o • ψ = -ψ) :
    bivectorExterior Q x • bivectorExterior Q x • ψ = (-2 * ‖x‖ ^ 2) • ψ := by
  rw [smul_smul, bivectorExterior_mul_self o hQ hkl, hx, inner_neg_left,
    real_inner_self_eq_norm_sq, sub_smul, smul_assoc, hψ, algebraMap_smul]
  module

omit [Module ℝ S] [IsScalarTower ℝ (CliffordAlgebra Q) S] in
/-- **Self-dual two-forms act faithfully on every nonzero positive spinor**: if `Γ ψ = ψ`,
`ψ ≠ 0` and `⋆α = α`, then `c₂(α) ψ = 0` only for `α = 0`. -/
theorem bivectorExterior_smul_eq_zero_iff_of_hodgeStar_eq_self (hkl : 2 + 2 = finrank ℝ V)
    {x : ⋀[ℝ]^2 V} (hx : o.hodgeStar hkl x = x) {ψ : S} (hψ : chirality Q o • ψ = ψ)
    (hψ₀ : ψ ≠ 0) :
    bivectorExterior Q x • ψ = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero, zero_smul]⟩
  let : Module ℝ S := Module.compHom S (algebraMap ℝ (CliffordAlgebra Q))
  have : IsScalarTower ℝ (CliffordAlgebra Q) S := IsScalarTower.of_compHom ℝ (CliffordAlgebra Q) S
  have hsq := bivectorExterior_smul_bivectorExterior_smul_self_of_hodgeStar_eq_self o hQ hkl hx hψ
  rw [h, smul_zero, eq_comm, smul_eq_zero] at hsq
  simpa [hψ₀] using hsq

omit [Module ℝ S] [IsScalarTower ℝ (CliffordAlgebra Q) S] in
/-- **Anti-self-dual two-forms act faithfully on every nonzero negative spinor**: if
`Γ ψ = -ψ`, `ψ ≠ 0` and `⋆α = -α`, then `c₂(α) ψ = 0` only for `α = 0`. -/
theorem bivectorExterior_smul_eq_zero_iff_of_hodgeStar_eq_neg (hkl : 2 + 2 = finrank ℝ V)
    {x : ⋀[ℝ]^2 V} (hx : o.hodgeStar hkl x = -x) {ψ : S} (hψ : chirality Q o • ψ = -ψ)
    (hψ₀ : ψ ≠ 0) :
    bivectorExterior Q x • ψ = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero, zero_smul]⟩
  let : Module ℝ S := Module.compHom S (algebraMap ℝ (CliffordAlgebra Q))
  have : IsScalarTower ℝ (CliffordAlgebra Q) S := IsScalarTower.of_compHom ℝ (CliffordAlgebra Q) S
  have hsq := bivectorExterior_smul_bivectorExterior_smul_self_of_hodgeStar_eq_neg o hQ hkl hx hψ
  rw [h, smul_zero, eq_comm, smul_eq_zero] at hsq
  simpa [hψ₀] using hsq

end RealModule

end Form

section HalfSpinors

variable {K W : Type*} [CommRing K] [Algebra ℝ K] [AddCommGroup W] [Module K W] [Module ℝ W]
  [IsScalarTower ℝ K W] (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End K W)

/-- The positive half-spinors `W⁺ = {ψ | Γ ψ = ψ}` of a Clifford module `W`. -/
def positiveHalfSpinors : Submodule K W :=
  Module.End.eigenspace (ρ (chirality Q o)) 1

/-- The positive half-spinors are the `1`-eigenspace of `Γ`, the space on which the half-spin
representations with `ε = 1` act. -/
theorem positiveHalfSpinors_eq_eigenspace :
    positiveHalfSpinors o ρ = Module.End.eigenspace (ρ (chirality Q o)) 1 :=
  (rfl)

variable {o ρ} in
/-- A vector is a positive half-spinor exactly when `Γ ψ = ψ`. -/
@[simp]
theorem mem_positiveHalfSpinors {ψ : W} :
    ψ ∈ positiveHalfSpinors o ρ ↔ ρ (chirality Q o) ψ = ψ := by
  simp [positiveHalfSpinors]

/-- Clifford elements commuting with `Γ`, such as two-forms, preserve `W⁺`. -/
theorem mapsTo_positiveHalfSpinors {a : CliffordAlgebra Q} (ha : Commute (chirality Q o) a) :
    ∀ ψ ∈ positiveHalfSpinors o ρ, ρ a ψ ∈ positiveHalfSpinors o ρ := fun _ hψ ↦
  Module.End.mapsTo_genEigenspace_of_comm (ha.map ρ) 1 1 hψ

variable {o ρ} in
/-- **Solutions of a differentiated eigenvalue equation are positive.** If `ω` is self-dual, `u₀`
is a positive half-spinor and `c₂(x) u₀ + c₂(ω) ψ = μ ψ` for a scalar `μ` that is not a zero
divisor on `W`, then `ψ` is a positive half-spinor. Applied to the derivative of the eigenvalue
equation of a section `u₀` of an eigenline of `c₂(ω)` in `W⁺`, this shows that the derivatives of
`u₀` stay positive, with no parallel chirality element assumed. -/
theorem mem_positiveHalfSpinors_of_bivectorExterior_apply_add_eq
    (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V) {ω x : ⋀[ℝ]^2 V}
    (hω : o.hodgeStar hkl ω = ω) {u₀ ψ : W} (hu₀ : u₀ ∈ positiveHalfSpinors o ρ) {μ : K}
    (hμ : IsSMulRegular W μ)
    (h : ρ (bivectorExterior Q x) u₀ + ρ (bivectorExterior Q ω) ψ = μ • ψ) :
    ψ ∈ positiveHalfSpinors o ρ := by
  rw [mem_positiveHalfSpinors] at hu₀ ⊢
  -- `Γ` commutes with every `c₂(y)`, and `c₂(ω) Γ = c₂(ω)` because `ω` is self-dual.
  have hc (y : ⋀[ℝ]^2 V) (w : W) : ρ (chirality Q o) (ρ (bivectorExterior Q y) w) =
      ρ (bivectorExterior Q y) (ρ (chirality Q o) w) :=
    LinearMap.congr_fun ((commute_chirality_bivectorExterior o y).map ρ).eq w
  have hωΓ : ρ (bivectorExterior Q ω) (ρ (chirality Q o) ψ) = ρ (bivectorExterior Q ω) ψ := by
    rw [← mul_apply_eq_comp, ← map_mul,
      bivectorExterior_mul_chirality_of_hodgeStar_eq_self o hQ hkl hω]
  have hΓ := congrArg (ρ (chirality Q o)) h
  rw [map_add, map_smul, hc, hc, hu₀, hωΓ, h] at hΓ
  exact (hμ hΓ).symm

end HalfSpinors

/-! ### Naturality under oriented isometries -/

section Naturality

variable {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] {Q' : QuadraticForm ℝ V'}
  [Fact (finrank ℝ V' = 4)]

/-- **Naturality of the chirality element**: when `Q v = -‖v‖²` and `Q' v = -‖v‖²`, the algebra
map induced by an isometry `e` of the quadratic forms sends the chirality element of `o` to that
of the transported orientation. -/
theorem map_chirality (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hQ' : ∀ v, Q' v = -‖v‖ ^ 2)
    (e : Q.IsometryEquiv Q') :
    map e.toIsometry (chirality Q o) = chirality Q' (o.map (Fin 4) e.toLinearEquiv) := by
  -- For these forms `e` preserves the norm.
  have he (v : V) : ‖e v‖ = ‖v‖ :=
    QuadraticForm.norm_eq_norm_of_eq_neg_norm_sq hQ' hQ (e.map_app v)
  rw [chirality_eq_neg_volumeElement, map_neg, map_volumeElement o e he,
    chirality_eq_neg_volumeElement]

variable {K W W' : Type*} [CommRing K] [Algebra ℝ K] [AddCommGroup W] [Module K W] [Module ℝ W]
  [IsScalarTower ℝ K W] [AddCommGroup W'] [Module K W'] [Module ℝ W'] [IsScalarTower ℝ K W']
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End K W) (o' : Orientation ℝ V' (Fin 4))
  (ρ' : CliffordAlgebra Q' →ₐ[ℝ] Module.End K W')

variable {o ρ o' ρ'} in
/-- A map `U` of Clifford modules that intertwines the generators along an orientation-preserving
linear isometry `f`, `U c(v) = c(f v) U`, intertwines the chirality elements: `U Γ = Γ' U`. No
normalization of the quadratic forms is needed: unless `U = 0`, the intertwining forces
`Q' (f v) = Q v` (`CliffordAlgebra.map_app_of_forall_ι`). -/
theorem comp_chirality_eq_chirality_comp
    {f : V ≃ₗᵢ[ℝ] V'} (ho : o.map (Fin 4) f.toLinearEquiv = o')
    {U : W →ₗ[K] W'} (hU : ∀ v, U ∘ₗ ρ (ι Q v) = ρ' (ι Q' (f v)) ∘ₗ U) :
    U ∘ₗ ρ (chirality Q o) = ρ' (chirality Q' o') ∘ₗ U := by
  by_cases hU₀ : U = 0
  · simp [hU₀]
  obtain ⟨w, hw⟩ : ∃ w, U w ≠ 0 := by simpa [LinearMap.ext_iff] using hU₀
  let e : Q.IsometryEquiv Q' :=
    { f.toLinearEquiv with map_app' := map_app_of_forall_ι hU hw }
  have he (v : V) : e.toIsometry v = f v := rfl
  rw [comp_eq_map_comp_of_forall_ι (f := e.toIsometry) (fun v ↦ he v ▸ hU v),
    chirality_eq_neg_volumeElement, chirality_eq_neg_volumeElement, map_neg,
    map_volumeElement o e fun v ↦ f.norm_map v, ← ho]

/-- An equivalence `U` of Clifford modules that intertwines the chirality elements, `U Γ = Γ' U`,
restricts to an equivalence of the positive half-spinors `W⁺ ≃ W'⁺`. By
`CliffordAlgebra.comp_chirality_eq_chirality_comp`, this applies to every equivalence that
intertwines the generators along an orientation-preserving isometry. -/
def positiveHalfSpinorsEquiv (U : W ≃ₗ[K] W')
    (hU : U.toLinearMap ∘ₗ ρ (chirality Q o) = ρ' (chirality Q' o') ∘ₗ U.toLinearMap) :
    positiveHalfSpinors o ρ ≃ₗ[K] positiveHalfSpinors o' ρ' :=
  U.ofSubmodules _ _ <| by
    ext w'
    have h := LinearMap.congr_fun hU (U.symm w')
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h
    simp only [Submodule.mem_map_equiv, mem_positiveHalfSpinors]
    rw [← h, U.eq_symm_apply]

/-- The restriction of `U` to the positive half-spinors is `U`. -/
@[simp]
theorem coe_positiveHalfSpinorsEquiv_apply (U : W ≃ₗ[K] W')
    (hU : U.toLinearMap ∘ₗ ρ (chirality Q o) = ρ' (chirality Q' o') ∘ₗ U.toLinearMap)
    (ψ : positiveHalfSpinors o ρ) :
    (positiveHalfSpinorsEquiv o ρ o' ρ' U hU ψ : W') = U ψ :=
  (rfl)

/-- The inverse of the restriction of `U` to the positive half-spinors is `U⁻¹`. -/
@[simp]
theorem coe_positiveHalfSpinorsEquiv_symm_apply (U : W ≃ₗ[K] W')
    (hU : U.toLinearMap ∘ₗ ρ (chirality Q o) = ρ' (chirality Q' o') ∘ₗ U.toLinearMap)
    (ψ : positiveHalfSpinors o' ρ') :
    ((positiveHalfSpinorsEquiv o ρ o' ρ' U hU).symm ψ : W) = U.symm ψ :=
  (rfl)

end Naturality

/-! ### Semilinear intertwiners -/

section Semilinear

variable {K W W' : Type*} [CommRing K] [Algebra ℝ K] [AddCommGroup W] [Module K W] [Module ℝ W]
  [IsScalarTower ℝ K W] [AddCommGroup W'] [Module K W'] [Module ℝ W'] [IsScalarTower ℝ K W']
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End K W} {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End K W'}
  {σ : K →+* K}

variable {o} in
/-- A semilinear map `U` of Clifford modules over the same quadratic space, whose twist `σ` fixes
the real scalars and which commutes with the generators, `U (c(v) w) = c(v) (U w)`, maps the
`ε`-eigenspace of the chirality element `Γ` to its `σ ε`-eigenspace. For complex modules `U` can
be conjugate-linear, as for charge conjugation of spinors; it then preserves the half-spinors
`W^±`, the eigenspaces for the real eigenvalues `±1`. -/
theorem map_mem_eigenspace_chirality (hσ : ∀ r : ℝ, σ (algebraMap ℝ K r) = algebraMap ℝ K r)
    {U : W →ₛₗ[σ] W'} (hU : ∀ v w, U (ρ (ι Q v) w) = ρ' (ι Q v) (U w)) {ε : K} {w : W}
    (hw : w ∈ Module.End.eigenspace (ρ (chirality Q o)) ε) :
    U w ∈ Module.End.eigenspace (ρ' (chirality Q o)) (σ ε) := by
  rw [Module.End.mem_eigenspace_iff] at hw ⊢
  rw [← map_apply_of_forall_ιₛₗ hσ hU, hw, map_smulₛₗ]

variable {o} in
/-- A semilinear map `U` of Clifford modules over the same quadratic space, whose twist `σ` fixes
the real scalars and which commutes with the generators, `U (c(v) w) = c(v) (U w)`, maps positive
half-spinors to positive half-spinors. For complex modules `U` can be conjugate-linear, as for
charge conjugation of spinors. -/
theorem map_mem_positiveHalfSpinors (hσ : ∀ r : ℝ, σ (algebraMap ℝ K r) = algebraMap ℝ K r)
    {U : W →ₛₗ[σ] W'} (hU : ∀ v w, U (ρ (ι Q v) w) = ρ' (ι Q v) (U w)) {w : W}
    (hw : w ∈ positiveHalfSpinors o ρ) : U w ∈ positiveHalfSpinors o ρ' := by
  rw [positiveHalfSpinors_eq_eigenspace] at hw ⊢
  simpa using map_mem_eigenspace_chirality hσ hU hw

end Semilinear

section Conjugate

variable {W W' : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup W']
  [InnerProductSpace ℂ W'] (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W') (j : W ≃ₗᵢ⋆[ℂ] W')
  (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w))

/-- **Charge conjugation of the eigenspaces of `Γ`**: a conjugate-linear isometric equivalence
`j` of Hermitian Clifford modules commuting with Clifford multiplication restricts to a
conjugate-linear isometric equivalence `W^ε ≃ W'^ε'` from the `ε`-eigenspace of the chirality
element to its `ε'`-eigenspace, for `ε' = conj ε`. -/
def eigenspaceChiralityConjEquiv {ε ε' : ℂ} (hε : starRingEnd ℂ ε = ε') :
    Module.End.eigenspace (ρ (chirality Q o)) ε ≃ₗᵢ⋆[ℂ]
      Module.End.eigenspace (ρ' (chirality Q o)) ε' where
  toFun ψ := ⟨j ψ, hε ▸ map_mem_eigenspace_chirality (fun r ↦ Complex.conj_ofReal r)
    (U := j.toLinearEquiv.toLinearMap) hj ψ.property⟩
  invFun ψ := ⟨j.symm ψ, (by rw [← hε, Complex.conj_conj] : starRingEnd ℂ ε' = ε) ▸
    map_mem_eigenspace_chirality (fun r ↦ Complex.conj_ofReal r)
      (U := j.symm.toLinearEquiv.toLinearMap)
      (fun v w ↦ by rw [LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
        j.symm_apply_eq, hj, j.apply_symm_apply]) ψ.property⟩
  map_add' ψ φ := Subtype.ext <| by simp
  map_smul' c ψ := Subtype.ext <| by simp [map_smulₛₗ]
  left_inv ψ := Subtype.ext (j.symm_apply_apply ψ)
  right_inv ψ := Subtype.ext (j.apply_symm_apply ψ)
  norm_map' ψ := j.norm_map (ψ : W)

/-- The restriction of `j` to the eigenspaces of `Γ` is `j`. -/
@[simp]
theorem coe_eigenspaceChiralityConjEquiv_apply {ε ε' : ℂ} (hε : starRingEnd ℂ ε = ε')
    (ψ : Module.End.eigenspace (ρ (chirality Q o)) ε) :
    (eigenspaceChiralityConjEquiv o ρ ρ' j hj hε ψ : W') = j ψ :=
  (rfl)

/-- The inverse of the restriction of `j` to the eigenspaces of `Γ` is `j⁻¹`. -/
@[simp]
theorem coe_eigenspaceChiralityConjEquiv_symm_apply {ε ε' : ℂ} (hε : starRingEnd ℂ ε = ε')
    (ψ : Module.End.eigenspace (ρ' (chirality Q o)) ε') :
    ((eigenspaceChiralityConjEquiv o ρ ρ' j hj hε).symm ψ : W) = j.symm ψ :=
  (rfl)

/-- **Charge conjugation of positive half-spinors**: a conjugate-linear isometric equivalence `j`
of Hermitian Clifford modules commuting with Clifford multiplication restricts to a
conjugate-linear isometric equivalence `W⁺ ≃ W'⁺` of the positive half-spinors. This is the case
`ε = 1` of `CliffordAlgebra.eigenspaceChiralityConjEquiv`. -/
def positiveHalfSpinorsConjEquiv :
    positiveHalfSpinors o ρ ≃ₗᵢ⋆[ℂ] positiveHalfSpinors o ρ' :=
  eigenspaceChiralityConjEquiv o ρ ρ' j hj (map_one _)

/-- The restriction of `j` to the positive half-spinors is `j`. -/
@[simp]
theorem coe_positiveHalfSpinorsConjEquiv_apply (ψ : positiveHalfSpinors o ρ) :
    (positiveHalfSpinorsConjEquiv o ρ ρ' j hj ψ : W') = j ψ :=
  (rfl)

/-- The inverse of the restriction of `j` to the positive half-spinors is `j⁻¹`. -/
@[simp]
theorem coe_positiveHalfSpinorsConjEquiv_symm_apply (ψ : positiveHalfSpinors o ρ') :
    ((positiveHalfSpinorsConjEquiv o ρ ρ' j hj).symm ψ : W) = j.symm ψ :=
  (rfl)

end Conjugate

end CliffordAlgebra
