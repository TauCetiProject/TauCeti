/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Exact
public import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero
public import TauCeti.Algebra.Homology.ModuleCat.MatrixBaseChange
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Periodic.Basic
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Periodic.Fold
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Periodic.Homology
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Transpose
public import TauCeti.LinearAlgebra.Determinant.Exact
public import TauCeti.LinearAlgebra.TensorProduct.Dual
import TauCeti.Algebra.Homology.ModuleCat.Finrank
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Fin
import TauCeti.RingTheory.PicardGroup.Contraction

/-!
# The determinant line of a two-periodic or bounded complex

Let `C` be a two-periodic complex of finite-dimensional vector spaces over a field `K`, a complex
for the shape `ComplexShape.up (ZMod 2)` with differentials `d₀ : C₀ → C₁` and `d₁ : C₁ → C₀`.
Write `Zᵢ`, `Bᵢ` and `Hᵢ` for its cycles, boundaries and homology, and `C₁ / B₁` for the opcycles
in odd degree. The determinant lines `det V = ⋀^top V` (`TauCeti.detLine`) of its terms and of its
homology are related by a canonical isomorphism, with no choice of bases,

`det C₀ ⊗ (det C₁)^* ≃ det H₀ ⊗ (det H₁)^*`

(`HomologicalComplex.parityDetLineEquiv`), the *determinant readout* of `C`, in the even-then-odd
order. It comes from the two exact sequences

`0 → Z₀ → C₀ → C₁ → C₁ / B₁ → 0` and `0 → H₁ → C₁ / B₁ → Z₀ → H₀ → 0`,

the second being Mathlib's `HomologicalComplex.HomologySequence.composableArrows₃`. By
`TauCeti.detLineFourTermEquiv` the first identifies `det C₀ ⊗ (det C₁)^*` with
`det Z₀ ⊗ (det (C₁ / B₁))^*`, and the second identifies `det (C₁ / B₁) ⊗ (det Z₀)^*` with
`det H₁ ⊗ (det H₀)^*`. The readout is the first isomorphism followed by the inverse transpose of
the second, through the canonical isomorphisms `L ⊗ M^* ≃ (M ⊗ L^*)^*`
(`TensorProduct.dualFlipEquiv`).

The readout is computed by Milnor's recipe for torsion. Choose bases `b₀` of `B₀` and `b₁` of
`B₁`, lifts `s₁ ∈ C₁` of `b₀` through `d₁` and `s₀ ∈ C₀` of `b₁` through `d₀`, and cycles `y₀`,
`y₁` representing bases `h₀`, `h₁` of `H₀`, `H₁`. Then the readout sends
`(b₀ ∧ y₀ ∧ s₀) ⊗ φ` to `φ (b₁ ∧ y₁ ∧ s₁) • (h₀ ⊗ ξ)`, where `ξ` is the functional on `det H₁`
with `ξ h₁ = 1` (`HomologicalComplex.parityDetLineEquiv_tmul`). In particular, for ordered bases
`c₀`, `c₁` of `C₀`, `C₁`, the readout of `c₀ ⊗ c₁^*` is the ratio
`[b₁ y₁ s₁ / c₁] · [b₀ y₀ s₀ / c₀]⁻¹` of the odd bracket by the even bracket times `h₀ ⊗ h₁^*`.

For ordered bases `c` of the chain spaces and `h` of the homology, the readout of `c₀ ⊗ c₁^*` is
the torsion with based homology `HomologicalComplex.parityTorsionWithHomology` times `h₀ ⊗ h₁^*`
(`HomologicalComplex.parityDetLineEquiv_tmul_eq_parityTorsionWithHomology_smul`). For an acyclic
complex the homology vanishes, its determinant lines are `⋀⁰ = K`, and the readout of `c₀ ⊗ c₁^*`
is the torsion `HomologicalComplex.parityTorsion` of the based complex
(`HomologicalComplex.parityDetLineEquiv_tmul_eq_parityTorsion_smul`), normalized so that
multiplication by `a` from the odd to the even degree has torsion `a⁻¹`. Unlike the torsion, which
is `0` on a complex that is not acyclic, the readout is an isomorphism for every complex; it is the
determinant-line refinement of the torsion of two-periodic complexes such as Floer–Novikov
complexes, and the torsion with based homology is its value in bases. It is natural: an
isomorphism of two-periodic complexes intertwines the readouts with the isomorphisms of determinant
lines it induces on the terms and on the homology (`HomologicalComplex.parityDetLineEquiv_congr`).

For a based two-periodic complex `C` over a commutative ring `A`, with bases `c`, and a ring
homomorphism `φ : A →+* K`, the coordinate base change `HomologicalComplex.matrixBaseChange c φ`
has a readout too. Changing the bases `c` to `c'` gives an isomorphic base change, through the
coordinate base change of the identity of `C` (`HomologicalComplex.matrixBaseChangeMapIso`). By
naturality, this isomorphism carries the readout of the standard bases for `c'` to
`φ [c'₀ / c₀] · φ [c₁ / c'₁]` times the readout of the standard bases for `c`, where `[c'ᵢ / cᵢ]`
is the determinant of `c' i` with respect to `c i`
(`HomologicalComplex.parityDetLineEquiv_matrixBaseChange_eq_mul_det`). On an acyclic base change
this is the basis-change formula for the torsion of a coordinate base change
(`HomologicalComplex.parityTorsion_matrixBaseChange_eq_mul_det`); the formula for the readout also
holds when the base change is not acyclic, where the torsion is `0` and records nothing.

The readout of the dual complex is the inverse of the readout, up to sign. Let `(D, e)` be a based
two-periodic complex whose differentials have, in the bases `e`, the transposes of the matrices of
the differentials of `(C, c)` in the opposite directions, the dual complex with the dual bases in
coordinates, and give the homology of `C` and of `D` bases represented by cycles that pair to the
identity matrix. Then the readout of `D` sends `e₀ ⊗ e₁^*` to
`(-1) ^ ((r₀ + r₁) (m₀ + m₁)) τ(C, c, h)⁻¹` times the homology bases, where `r₀`, `r₁` are the ranks
of the differentials of `C` and `m₀`, `m₁` the dimensions of its homology
(`HomologicalComplex.parityDetLineEquiv_tmul_of_toMatrix_eq_transpose`): this is the duality of
the torsion with based homology,
`HomologicalComplex.parityTorsionWithHomology_eq_of_toMatrix_eq_transpose`. Unlike the duality of
the torsion, it says something on a complex that is not acyclic.

A bounded `ℤ`-graded complex `C` of finite-dimensional spaces, vanishing outside a finite set `S`
of degrees, has a determinant readout too. Its parity fold `ChainComplex.parityFold C S` is the
two-periodic complex with the products `C_ev = ∏ C_j` over the even and `C_odd = ∏ C_j` over the
odd degrees `j ∈ S` as terms, and its homology in each parity is the product of the homologies of
`C` in the degrees of that parity (`ChainComplex.parityFoldHomologyEquiv`). Composing the readout
of the fold with these identifications gives the canonical isomorphism

`det C_ev ⊗ (det C_odd)^* ≃ det (∏_(j even) H_j) ⊗ (det (∏_(j odd) H_j))^*`

(`ChainComplex.parityFoldDetLineEquiv`), defined for every bounded complex, acyclic or not. It sends
the exterior products of chain bases built from bases of the `C_j` to the torsion with based
homology `HomologicalComplex.reidemeisterTorsionWithHomology` of `C` times the exterior products of
the homology bases built from bases of the `H_j`, up to a sign, which depends on the orders of
those bases and on the dimensions of the boundaries and the homology
(`ChainComplex.parityFoldDetLineEquiv_tmul_eq_reidemeisterTorsionWithHomology_smul_or_eq_neg_smul`).
On an acyclic complex this is the Reidemeister torsion `HomologicalComplex.reidemeisterTorsion`
(`ChainComplex.parityFoldDetLineEquiv_tmul_eq_reidemeisterTorsion_smul_or_eq_neg_smul`).

A two-periodic complex with one vanishing differential is a two-term complex, and its readout is
the determinant line `LinearMap.detLine d = det (ker d) ⊗ (det (coker d))^*` of the other
differential `d`. If `d₁ = 0`, then `H₀ = ker d₀` and `H₁ = coker d₀`
(`HomologicalComplex.homologyLinearEquivKerOfIncomingDEqZero`,
`HomologicalComplex.homologyLinearEquivQuotOfOutgoingDEqZero`), and through these identifications
the readout is the isomorphism `det C₀ ⊗ (det C₁)^* ≃ det d₀` of the exact sequence
`0 → ker d₀ → C₀ → C₁ → coker d₀ → 0` (`HomologicalComplex.congr_parityDetLineEquiv_of_d_one_zero`).
If `d₀ = 0`, then `H₀ = coker d₁` and `H₁ = ker d₁`, and the readout is the inverse transpose of the
isomorphism `det C₁ ⊗ (det C₀)^* ≃ det d₁` of `0 → ker d₁ → C₁ → C₀ → coker d₁ → 0`, for the
canonical pairings of `L ⊗ M^*` with `M ⊗ L^*`
(`HomologicalComplex.dualFlipEquiv_parityDetLineEquiv_of_d_zero_one`). The second case is the
two-term complex with its differential from degree `1` to degree `0`, whose torsion is the inverse
determinant (`HomologicalComplex.parityTorsion_of_d_zero_one`). These comparisons relate the
readout to determinant lines `LinearMap.detLine` of finite-dimensional maps, such as `1 - P` for
the linearized return map `P` of a periodic orbit.

## Main definitions

* `HomologicalComplex.parityDetLineEquiv`: the determinant readout
  `det C₀ ⊗ (det C₁)^* ≃ det H₀ ⊗ (det H₁)^*` of a two-periodic complex.
* `ChainComplex.parityFoldDetLineEquiv`: the determinant readout of a bounded complex.

## Main results

* `HomologicalComplex.parityDetLineEquiv_tmul`: its value on exterior products of bases made of
  boundaries, homology representatives and lifts.
* `HomologicalComplex.parityDetLineEquiv_tmul_eq_parityTorsionWithHomology_smul`: the readout of
  the chain bases is the torsion with based homology times the homology bases.
* `HomologicalComplex.parityDetLineEquiv_tmul_eq_parityTorsion_smul`: on an acyclic complex, the
  readout of the chain bases is the torsion.
* `HomologicalComplex.parityDetLineEquiv_congr`: naturality of the readout under isomorphisms of
  complexes.
* `HomologicalComplex.congr_parityDetLineEquiv_of_d_one_zero`,
  `HomologicalComplex.dualFlipEquiv_parityDetLineEquiv_of_d_zero_one`: the readout of a two-term
  complex is the four-term isomorphism of its differential, with values in `LinearMap.detLine`, or
  its inverse transpose.
* `HomologicalComplex.parityDetLineEquiv_matrixBaseChange_eq_mul_det`: the basis-change formula for
  the determinant readout of a coordinate base change.
* `HomologicalComplex.parityDetLineEquiv_tmul_of_toMatrix_eq_transpose`: the dualization formula
  for the determinant readout.
* `ChainComplex.parityFoldDetLineEquiv_tmul_eq_reidemeisterTorsionWithHomology_smul_or_eq_neg_smul`:
  on a bounded complex, the readout of the chain bases is the torsion with based homology times
  the homology bases, up to sign.
* `ChainComplex.parityFoldDetLineEquiv_tmul_eq_reidemeisterTorsion_smul_or_eq_neg_smul`: on an
  acyclic bounded complex, the readout of the chain bases is the Reidemeister torsion up to sign.

## References

* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. 72 (1966), §3.
* F. Knudsen, D. Mumford, *The projectivity of the moduli space of stable curves I: Preliminaries
  on "det" and "Div"*, Math. Scand. 39 (1976), 19–55 (determinant lines of complexes).
* V. Turaev, *Introduction to combinatorial torsions*, Birkhäuser 2001, Chapter I.
* M. Hutchings, Y.-J. Lee, *Circle-valued Morse theory, Reidemeister torsion, and Seiberg–Witten
  invariants of 3-manifolds*, Topology 38 (1999), §2 (torsion of two-periodic complexes).
-/

public section

noncomputable section

open CategoryTheory Module TensorProduct TauCeti
open CochainComplex (prev_zmod_two_zero next_zmod_two_zero prev_zmod_two_one next_zmod_two_one)

namespace HomologicalComplex

variable {K : Type*} [Field K]

/-- Transporting `x ⊗ ξQ` through the flips along an isomorphism `B : Q ⊗ Z^* ≃ H₁ ⊗ H₀^*` of
tensor products of lines, from its values on `ωQ ⊗ φ'` with `ξQ ωQ = 1`. -/
private theorem dualFlipEquiv_symm_dualMap_dualFlipEquiv_tmul {Z Q H₀ H₁ : Type*}
    [AddCommGroup Z] [Module K Z] [AddCommGroup Q] [Module K Q] [AddCommGroup H₀] [Module K H₀]
    [AddCommGroup H₁] [Module K H₁] [FiniteDimensional K Z] [FiniteDimensional K Q]
    [FiniteDimensional K H₀] [FiniteDimensional K H₁] (hQ : finrank K Q = 1)
    (B : Q ⊗[K] Dual K Z ≃ₗ[K] H₁ ⊗[K] Dual K H₀) {x : Z} {ωQ : Q} {ξQ : Dual K Q}
    {η₀ : H₀} {η₁ : H₁} {ξ₀ : Dual K H₀} {ξ : Dual K H₁} (hξQ : ξQ ωQ = 1)
    (hB : ∀ φ', B (ωQ ⊗ₜ φ') = φ' x • (η₁ ⊗ₜ ξ₀)) (hξ₀ : ξ₀ η₀ = 1) (hξ : ξ η₁ = 1) :
    (dualFlipEquiv K H₀ H₁).symm (B.symm.dualMap (dualFlipEquiv K Z Q (x ⊗ₜ ξQ))) =
      η₀ ⊗ₜ ξ := by
  have : Module.Invertible K Q := .of_finrank_eq_one hQ
  refine (LinearEquiv.symm_apply_eq _).2 (LinearMap.ext fun t ↦ ?_)
  obtain ⟨w, rfl⟩ := B.surjective t
  rw [LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul q φ' =>
    rw [← Module.Invertible.apply_smul_eq_self hξQ q]
    simp only [← smul_tmul', map_smul, hB, dualFlipEquiv_tmul_tmul, hξQ, hξ, hξ₀, smul_eq_mul,
      mul_one, one_mul]

variable (C : HomologicalComplex (ModuleCat K) (ComplexShape.up (ZMod 2)))
  [FiniteDimensional K (C.X 0)] [FiniteDimensional K (C.X 1)]

/-- The isomorphism `det C₀ ⊗ (det C₁)^* ≃ det Z₀ ⊗ (det (C₁ / B₁))^*` of the exact sequence
`0 → Z₀ → C₀ → C₁ → C₁ / B₁ → 0`. -/
private def evenFourTermEquiv :
    detLine K (C.X 0) ⊗[K] Dual K (detLine K (C.X 1)) ≃ₗ[K]
      detLine K (C.cycles 0) ⊗[K] Dual K (detLine K (C.opcycles 1)) :=
  detLineFourTermEquiv (C.moduleCat_iCycles_injective 0)
    (C.moduleCat_exact_iCycles_d next_zmod_two_zero)
    (C.moduleCat_exact_d_pOpcycles prev_zmod_two_one)
    (C.moduleCat_pOpcycles_surjective 1)

/-- The isomorphism `det (C₁ / B₁) ⊗ (det Z₀)^* ≃ det H₁ ⊗ (det H₀)^*` of the exact sequence
`0 → H₁ → C₁ / B₁ → Z₀ → H₀ → 0`. -/
private def oddFourTermEquiv :
    detLine K (C.opcycles 1) ⊗[K] Dual K (detLine K (C.cycles 0)) ≃ₗ[K]
      detLine K (C.homology 1) ⊗[K] Dual K (detLine K (C.homology 0)) :=
  detLineFourTermEquiv (C.moduleCat_homologyι_injective 1)
    (C.moduleCat_exact_homologyι_opcyclesToCycles (by decide))
    (C.moduleCat_exact_opcyclesToCycles_homologyπ (by decide))
    (C.moduleCat_homologyπ_surjective 0)

/-- The **determinant readout** of a two-periodic complex `C` of finite-dimensional vector spaces:
the canonical isomorphism `det C₀ ⊗ (det C₁)^* ≃ det H₀ ⊗ (det H₁)^*`. It is the isomorphism of
the exact sequence `0 → Z₀ → C₀ → C₁ → C₁ / B₁ → 0`, followed by the inverse transpose of that of
`0 → H₁ → C₁ / B₁ → Z₀ → H₀ → 0`. Its value on exterior products is `parityDetLineEquiv_tmul`; on
chain and homology bases it reads off the torsion with based homology
(`parityDetLineEquiv_tmul_eq_parityTorsionWithHomology_smul`). -/
def parityDetLineEquiv :
    detLine K (C.X 0) ⊗[K] Dual K (detLine K (C.X 1)) ≃ₗ[K]
      detLine K (C.homology 0) ⊗[K] Dual K (detLine K (C.homology 1)) :=
  evenFourTermEquiv C ≪≫ₗ dualFlipEquiv K _ _ ≪≫ₗ (oddFourTermEquiv C).symm.dualMap ≪≫ₗ
    (dualFlipEquiv K _ _).symm

/-- The determinant readout as the composite of its four steps. -/
private theorem parityDetLineEquiv_apply
    (t : detLine K (C.X 0) ⊗[K] Dual K (detLine K (C.X 1))) :
    C.parityDetLineEquiv t = (dualFlipEquiv K _ _).symm ((oddFourTermEquiv C).symm.dualMap
      (dualFlipEquiv K _ _ (evenFourTermEquiv C t))) :=
  rfl

variable {C}

/-- The value of the determinant readout, from the values of the two four-term isomorphisms on the
exterior products of bases. -/
private theorem parityDetLineEquiv_tmul_of {β : detLine K (C.X 0)} {φ : Dual K (detLine K (C.X 1))}
    {a : K} {x : detLine K (C.cycles 0)} {ωQ : detLine K (C.opcycles 1)}
    {ξQ : Dual K (detLine K (C.opcycles 1))} {η₀ : detLine K (C.homology 0)}
    {η₁ : detLine K (C.homology 1)} {ξ₀ : Dual K (detLine K (C.homology 0))}
    {ξ : Dual K (detLine K (C.homology 1))}
    (hA : evenFourTermEquiv C (β ⊗ₜ φ) = a • (x ⊗ₜ ξQ)) (hξQ : ξQ ωQ = 1)
    (hB : ∀ φ', oddFourTermEquiv C (ωQ ⊗ₜ φ') = φ' x • (η₁ ⊗ₜ ξ₀)) (hξ₀ : ξ₀ η₀ = 1)
    (hξ : ξ η₁ = 1) :
    C.parityDetLineEquiv (β ⊗ₜ φ) = a • (η₀ ⊗ₜ ξ) := by
  simp only [parityDetLineEquiv_apply, hA, map_smul]
  rw [dualFlipEquiv_symm_dualMap_dualFlipEquiv_tmul (finrank_detLine K _) _ hξQ hB hξ₀ hξ]

/-! ### Dimensions -/

omit [FiniteDimensional K (C.X 1)] in
/-- `dim Z₀ = dim B₀ + dim H₀`. -/
private theorem finrank_cycles_zero :
    finrank K (C.cycles 0) = finrank K (LinearMap.range (C.d 1 0).hom) +
      finrank K (C.homology 0) := by
  have h₁ :=
    C.finrank_X_eq_finrank_range_add_finrank_homology_add prev_zmod_two_zero next_zmod_two_zero
  have h₂ := (C.moduleCat_exact_iCycles_d next_zmod_two_zero).rangeRestrict.finrank_eq_add
    (C.moduleCat_iCycles_injective 0) (C.d 0 1).hom.surjective_rangeRestrict
  omega

omit [FiniteDimensional K (C.X 0)] in
/-- `dim (C₁ / B₁) = dim H₁ + dim B₀`. -/
private theorem finrank_opcycles_one :
    finrank K (C.opcycles 1) = finrank K (C.homology 1) +
      finrank K (LinearMap.range (C.d 1 0).hom) := by
  have h₁ :=
    C.finrank_X_eq_finrank_range_add_finrank_homology_add prev_zmod_two_one next_zmod_two_one
  have h₂ := (C.moduleCat_exact_d_pOpcycles prev_zmod_two_one).range_subtype.finrank_eq_add
    (Submodule.injective_subtype _) (C.moduleCat_pOpcycles_surjective 1)
  omega

omit [FiniteDimensional K (C.X 0)] in
/-- The image of `C₁ / B₁` in `Z₀` has the dimension of `B₀`. -/
private theorem finrank_range_opcyclesToCycles :
    finrank K (LinearMap.range (C.opcyclesToCycles 1 0).hom) =
      finrank K (LinearMap.range (C.d 1 0).hom) := by
  have h₁ := finrank_opcycles_one (C := C)
  have h₂ := (C.moduleCat_exact_homologyι_opcyclesToCycles (by decide)).rangeRestrict.finrank_eq_add
    (C.moduleCat_homologyι_injective 1) (C.opcyclesToCycles 1 0).hom.surjective_rangeRestrict
  omega

/-! ### The values of the two four-term isomorphisms -/

variable {p q m₀ m₁ : ℕ}
  {b₀ : Basis (Fin p) K (LinearMap.range (C.d 1 0).hom)}
  {b₁ : Basis (Fin q) K (LinearMap.range (C.d 0 1).hom)}
  {s₀ : Fin q → C.X 0} {s₁ : Fin p → C.X 1}
  {h₀ : Basis (Fin m₀) K (C.homology 0)} {y₀ : Fin m₀ → C.cycles 0}
  {h₁ : Basis (Fin m₁) K (C.homology 1)} {y₁ : Fin m₁ → C.cycles 1}

omit [FiniteDimensional K (C.X 0)] [FiniteDimensional K (C.X 1)] in
/-- The boundaries of the lifts `s₁` are the cycles `b₀`. -/
private theorem iCycles_toCycles_apply (hs₁ : ∀ l, (C.d 1 0).hom (s₁ l) = b₀ l) (l : Fin p) :
    C.iCycles 0 (C.toCycles 1 0 (s₁ l)) = b₀ l :=
  (C.moduleCat_iCycles_toCycles_apply 0 1 (s₁ l)).trans (hs₁ l)

omit [FiniteDimensional K (C.X 0)] [FiniteDimensional K (C.X 1)] in
/-- The images in `C₁ / B₁` of odd cycles representing homology classes are the images of those
classes. -/
private theorem pOpcycles_comp_iCycles (hy₁ : ∀ k, C.homologyπ 1 (y₁ k) = h₁ k) :
    ((C.pOpcycles 1).hom ∘ fun k ↦ C.iCycles 1 (y₁ k)) = (C.homologyι 1).hom ∘ h₁ :=
  funext fun k ↦ by
    rw [Function.comp_apply, Function.comp_apply, ← hy₁ k]
    exact (C.moduleCat_homologyι_homologyπ_apply 1 (y₁ k)).symm

omit [FiniteDimensional K (C.X 0)] [FiniteDimensional K (C.X 1)] in
/-- The images in `C₁ / B₁` of the odd cycles `y₁` and of the lifts `s₁` are linearly
independent. -/
private theorem linearIndependent_pOpcycles_comp_append (hs₁ : ∀ l, (C.d 1 0).hom (s₁ l) = b₀ l)
    (hy₁ : ∀ k, C.homologyπ 1 (y₁ k) = h₁ k) :
    LinearIndependent K ((C.pOpcycles 1).hom ∘ Fin.append (fun k ↦ C.iCycles 1 (y₁ k)) s₁) := by
  have hgs : LinearIndependent K ((C.opcyclesToCycles 1 0).hom ∘ (C.pOpcycles 1).hom ∘ s₁) :=
    LinearIndependent.of_comp (C.iCycles 0).hom (by
      convert b₀.linearIndependent.map' _ (Submodule.ker_subtype _) using 1
      ext l
      simp [iCycles_toCycles_apply hs₁])
  have hcomp : (C.pOpcycles 1).hom ∘ Fin.append (fun k ↦ C.iCycles 1 (y₁ k)) s₁ =
      Fin.append ((C.homologyι 1).hom ∘ h₁) ((C.pOpcycles 1).hom ∘ s₁) := by
    ext i
    induction i using Fin.addCases <;> simp [← hy₁]
  rw [hcomp]
  refine TauCeti.linearIndependent_fin_append.2
    ⟨h₁.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 (C.moduleCat_homologyι_injective 1)),
      hgs.of_comp _, ?_⟩
  -- The homology lies in the kernel of the map to the cycles, which is injective on the span of
  -- the images of the lifts `s₁`.
  refine ((Submodule.range_ker_disjoint hgs).mono_right ?_).symm
  rw [Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact (C.moduleCat_exact_homologyι_opcyclesToCycles (by decide) _).2 ⟨h₁ k, rfl⟩

/-- The value of the even four-term isomorphism on the exterior products of the bracket
families. -/
private theorem evenFourTermEquiv_tmul (hs₀ : ∀ l, (C.d 0 1).hom (s₀ l) = b₁ l)
    (hs₁ : ∀ l, (C.d 1 0).hom (s₁ l) = b₀ l) (hZ : finrank K (C.cycles 0) = p + m₀)
    (hq : finrank K (LinearMap.range (C.d 0 1).hom) = q) (hQ : finrank K (C.opcycles 1) = m₁ + p)
    {β : detLine K (C.X 0)}
    (hβ : (β : ExteriorAlgebra K (C.X 0)) = ExteriorAlgebra.ιMulti K _
      (Fin.append (Fin.append (fun l ↦ (b₀ l : C.X 0)) fun k ↦ C.iCycles 0 (y₀ k)) s₀))
    {γ : detLine K (C.X 1)}
    (hγ : (γ : ExteriorAlgebra K (C.X 1)) = ExteriorAlgebra.ιMulti K _
      (Fin.append (Fin.append (fun l ↦ (b₁ l : C.X 1)) fun k ↦ C.iCycles 1 (y₁ k)) s₁))
    (φ : Dual K (detLine K (C.X 1))) {ξQ : Dual K (detLine K (C.opcycles 1))}
    (hξQ : ξQ (exteriorPower.ιMulti K _ ((C.pOpcycles 1).hom ∘
      Fin.append (fun k ↦ C.iCycles 1 (y₁ k)) s₁ ∘ Fin.cast hQ)) = 1) :
    evenFourTermEquiv C (β ⊗ₜ φ) = φ γ • (exteriorPower.ιMulti K _
      (Fin.append (fun l ↦ C.toCycles 1 0 (s₁ l)) y₀ ∘ Fin.cast hZ) ⊗ₜ ξQ) := by
  have e₀ : (C.iCycles 0).hom ∘ Fin.append (fun l ↦ C.toCycles 1 0 (s₁ l)) y₀ =
      Fin.append (fun l ↦ (b₀ l : C.X 0)) fun k ↦ C.iCycles 0 (y₀ k) := by
    funext i
    induction i using Fin.addCases <;> simp [iCycles_toCycles_apply hs₁]
  have e₁ : (C.d 0 1).hom ∘ s₀ = fun l ↦ (b₁ l : C.X 1) := funext hs₀
  refine detLineFourTermEquiv_tmul_eq_smul_tmul _ _ _ _ _ (s₀ ∘ Fin.cast hq) _ ?_ ?_ φ hξQ
  · calc (β : ExteriorAlgebra K (C.X 0))
        = ExteriorAlgebra.ιMulti K (p + m₀) ((C.iCycles 0).hom ∘
            Fin.append (fun l ↦ C.toCycles 1 0 (s₁ l)) y₀) * ExteriorAlgebra.ιMulti K q s₀ := by
          rw [hβ, e₀, ExteriorAlgebra.ιMulti_mul_ιMulti]
      _ = _ := (TauCeti.ExteriorAlgebra.ιMulti_append_comp_cast _ _ hZ hq).symm
  · calc (γ : ExteriorAlgebra K (C.X 1))
        = ExteriorAlgebra.ιMulti K q (fun l ↦ (b₁ l : C.X 1)) *
            ExteriorAlgebra.ιMulti K (m₁ + p) (Fin.append (fun k ↦ C.iCycles 1 (y₁ k)) s₁) := by
          rw [hγ]
          simp only [← ExteriorAlgebra.ιMulti_mul_ιMulti, mul_assoc]
      _ = ExteriorAlgebra.ιMulti K q ((C.d 0 1).hom ∘ s₀) *
            ExteriorAlgebra.ιMulti K (m₁ + p) (Fin.append (fun k ↦ C.iCycles 1 (y₁ k)) s₁) := by
          rw [e₁]
      _ = _ := (TauCeti.ExteriorAlgebra.ιMulti_append_comp_cast _ _ hq hQ).symm

/-- The value of the odd four-term isomorphism on the exterior products of the bracket
families. -/
private theorem oddFourTermEquiv_tmul (hy₀ : ∀ k, C.homologyπ 0 (y₀ k) = h₀ k)
    (hy₁ : ∀ k, C.homologyπ 1 (y₁ k) = h₁ k) (hZ : finrank K (C.cycles 0) = p + m₀)
    (hQ : finrank K (C.opcycles 1) = m₁ + p)
    (hR : finrank K (LinearMap.range (C.opcyclesToCycles 1 0).hom) = p)
    (hm₀ : finrank K (C.homology 0) = m₀) (hm₁ : finrank K (C.homology 1) = m₁)
    (φ' : Dual K (detLine K (C.cycles 0))) {ξ₀ : Dual K (detLine K (C.homology 0))}
    (hξ₀ : ξ₀ (exteriorPower.ιMulti K _ (h₀ ∘ Fin.cast hm₀)) = 1) :
    oddFourTermEquiv C (exteriorPower.ιMulti K _ ((C.pOpcycles 1).hom ∘
        Fin.append (fun k ↦ C.iCycles 1 (y₁ k)) s₁ ∘ Fin.cast hQ) ⊗ₜ φ') =
      φ' (exteriorPower.ιMulti K _ (Fin.append (fun l ↦ C.toCycles 1 0 (s₁ l)) y₀ ∘
        Fin.cast hZ)) • (exteriorPower.ιMulti K _ (h₁ ∘ Fin.cast hm₁) ⊗ₜ ξ₀) := by
  have e : ((C.opcyclesToCycles 1 0).hom ∘ (C.pOpcycles 1).hom ∘ s₁) =
      fun l ↦ C.toCycles 1 0 (s₁ l) :=
    funext fun l ↦ C.moduleCat_opcyclesToCycles_pOpcycles_apply 1 0 (s₁ l)
  refine detLineFourTermEquiv_tmul_eq_smul_tmul _ _ _ _ (h₁ ∘ Fin.cast hm₁)
    ((C.pOpcycles 1).hom ∘ s₁ ∘ Fin.cast hR) (y₀ ∘ Fin.cast hm₀) ?_ ?_ φ' ?_
  · rw [exteriorPower.ιMulti_apply_coe]
    calc _ = ExteriorAlgebra.ιMulti K (m₁ + p)
            ((C.pOpcycles 1).hom ∘ Fin.append (fun k ↦ C.iCycles 1 (y₁ k)) s₁) :=
          TauCeti.ExteriorAlgebra.ιMulti_comp_cast hQ _
      _ = ExteriorAlgebra.ιMulti K m₁ ((C.homologyι 1).hom ∘ h₁) *
            ExteriorAlgebra.ιMulti K p ((C.pOpcycles 1).hom ∘ s₁) := by
          rw [TauCeti.ExteriorAlgebra.ιMulti_comp_append, pOpcycles_comp_iCycles hy₁]
      _ = _ := (TauCeti.ExteriorAlgebra.ιMulti_append_comp_cast _ _ hm₁ hR).symm
  · rw [exteriorPower.ιMulti_apply_coe]
    calc _ = ExteriorAlgebra.ιMulti K p (fun l ↦ C.toCycles 1 0 (s₁ l)) *
            ExteriorAlgebra.ιMulti K m₀ y₀ := by
          rw [TauCeti.ExteriorAlgebra.ιMulti_comp_cast, ExteriorAlgebra.ιMulti_mul_ιMulti]
      _ = ExteriorAlgebra.ιMulti K p
            ((C.opcyclesToCycles 1 0).hom ∘ (C.pOpcycles 1).hom ∘ s₁) *
            ExteriorAlgebra.ιMulti K m₀ y₀ := by
          rw [e]
      _ = _ := (TauCeti.ExteriorAlgebra.ιMulti_append_comp_cast _ _ hR hm₀).symm
  · convert hξ₀ using 3
    funext k
    exact hy₀ (Fin.cast hm₀ k)

/-- **The value of the determinant readout.** Let `b₀`, `b₁` be bases of the boundaries
`B₀ = im d₁` and `B₁ = im d₀`, `s₁` lifts of `b₀` through `d₁` and `s₀` lifts of `b₁` through
`d₀`, and `y₀`, `y₁` cycles representing bases `h₀`, `h₁` of the homology. Let `β ∈ det C₀` and
`γ ∈ det C₁` be the exterior products of `(b₀, y₀, s₀)` and `(b₁, y₁, s₁)`, `η₀`, `η₁` those of
`h₀`, `h₁`, and `ξ` a functional on `det H₁` with `ξ η₁ = 1`. Then the readout sends `β ⊗ φ` to
`φ γ • (η₀ ⊗ ξ)`. -/
theorem parityDetLineEquiv_tmul (hs₀ : ∀ l, (C.d 0 1).hom (s₀ l) = b₁ l)
    (hs₁ : ∀ l, (C.d 1 0).hom (s₁ l) = b₀ l) (hy₀ : ∀ k, C.homologyπ 0 (y₀ k) = h₀ k)
    (hy₁ : ∀ k, C.homologyπ 1 (y₁ k) = h₁ k) {β : detLine K (C.X 0)}
    (hβ : (β : ExteriorAlgebra K (C.X 0)) = ExteriorAlgebra.ιMulti K _
      (Fin.append (Fin.append (fun l ↦ (b₀ l : C.X 0)) fun k ↦ C.iCycles 0 (y₀ k)) s₀))
    {γ : detLine K (C.X 1)}
    (hγ : (γ : ExteriorAlgebra K (C.X 1)) = ExteriorAlgebra.ιMulti K _
      (Fin.append (Fin.append (fun l ↦ (b₁ l : C.X 1)) fun k ↦ C.iCycles 1 (y₁ k)) s₁))
    (φ : Dual K (detLine K (C.X 1))) {η₀ : detLine K (C.homology 0)}
    (hη₀ : (η₀ : ExteriorAlgebra K (C.homology 0)) = ExteriorAlgebra.ιMulti K m₀ h₀)
    {η₁ : detLine K (C.homology 1)}
    (hη₁ : (η₁ : ExteriorAlgebra K (C.homology 1)) = ExteriorAlgebra.ιMulti K m₁ h₁)
    {ξ : Dual K (detLine K (C.homology 1))} (hξ : ξ η₁ = 1) :
    C.parityDetLineEquiv (β ⊗ₜ φ) = φ γ • (η₀ ⊗ₜ ξ) := by
  have hp : finrank K (LinearMap.range (C.d 1 0).hom) = p := by
    rw [finrank_eq_card_basis b₀, Fintype.card_fin]
  have hq : finrank K (LinearMap.range (C.d 0 1).hom) = q := by
    rw [finrank_eq_card_basis b₁, Fintype.card_fin]
  have hm₀ : finrank K (C.homology 0) = m₀ := by rw [finrank_eq_card_basis h₀, Fintype.card_fin]
  have hm₁ : finrank K (C.homology 1) = m₁ := by rw [finrank_eq_card_basis h₁, Fintype.card_fin]
  have hZ : finrank K (C.cycles 0) = p + m₀ := by rw [finrank_cycles_zero, hp, hm₀]
  have hQ : finrank K (C.opcycles 1) = m₁ + p := by rw [finrank_opcycles_one, hm₁, hp]
  have hR : finrank K (LinearMap.range (C.opcyclesToCycles 1 0).hom) = p := by
    rw [finrank_range_opcyclesToCycles, hp]
  -- Functionals normalized on the exterior products of the bases of `C₁ / B₁` and of `H₀`.
  obtain ⟨ξQ, hξQ⟩ := Module.Projective.exists_dual_eq_one K
    ((exteriorPower.ιMulti_ne_zero_iff ((C.pOpcycles 1).hom ∘
      Fin.append (fun k ↦ C.iCycles 1 (y₁ k)) s₁ ∘ Fin.cast hQ)).2
      ((linearIndependent_pOpcycles_comp_append hs₁ hy₁).comp _ (Fin.cast_injective hQ)))
  obtain ⟨ξ₀, hξ₀⟩ := Module.Projective.exists_dual_eq_one K
    ((exteriorPower.ιMulti_ne_zero_iff (h₀ ∘ Fin.cast hm₀)).2
      (h₀.linearIndependent.comp _ (Fin.cast_injective hm₀)))
  have e₀ : exteriorPower.ιMulti K _ (h₀ ∘ Fin.cast hm₀) = η₀ := Subtype.ext (by
    rw [exteriorPower.ιMulti_apply_coe, TauCeti.ExteriorAlgebra.ιMulti_comp_cast, hη₀])
  have e₁ : exteriorPower.ιMulti K _ (h₁ ∘ Fin.cast hm₁) = η₁ := Subtype.ext (by
    rw [exteriorPower.ιMulti_apply_coe, TauCeti.ExteriorAlgebra.ιMulti_comp_cast, hη₁])
  exact parityDetLineEquiv_tmul_of (evenFourTermEquiv_tmul hs₀ hs₁ hZ hq hQ hβ hγ φ hξQ) hξQ
    (fun φ' ↦ (oddFourTermEquiv_tmul hy₀ hy₁ hZ hQ hR hm₀ hm₁ φ' hξ₀).trans (by rw [e₁]))
    (e₀ ▸ hξ₀) hξ

/-! ### Complexes with based homology -/

omit [FiniteDimensional K (C.X 0)] [FiniteDimensional K (C.X 1)] in
/-- The exterior product of a boundary basis, homology representatives and lifts is the bracket
with homology times the exterior product of the chain basis. -/
private theorem ιMulti_append_eq_torsionBracketWithHomology_smul {n : ZMod 2 → ℕ}
    (c : ∀ i, Basis (Fin (n i)) K (C.X i)) {i j k : ZMod 2}
    (hi : (ComplexShape.up (ZMod 2)).prev j = i) (hk : (ComplexShape.up (ZMod 2)).next j = k)
    {p m q : ℕ} (b : Basis (Fin p) K (LinearMap.range (C.d i j).hom))
    (h : Basis (Fin m) K (C.homology j)) (y : Fin m → C.cycles j)
    (hy : ∀ l, C.homologyπ j (y l) = h l) (b' : Basis (Fin q) K (LinearMap.range (C.d j k).hom))
    (s : Fin q → C.X j) (hs : ∀ l, (C.d j k).hom (s l) = b' l) {ω : detLine K (C.X j)}
    (hω : (ω : ExteriorAlgebra K (C.X j)) = ExteriorAlgebra.ιMulti K (n j) (c j)) :
    ExteriorAlgebra.ιMulti K (p + m + q)
        (Fin.append (Fin.append (fun l ↦ (b l : C.X j)) fun l ↦ C.iCycles j (y l)) s) =
      torsionBracketWithHomology c hi hk b h y hy b' s hs • (ω : ExteriorAlgebra K (C.X j)) := by
  have hn := eq_add_add_of_homology c hi hk b h y hy b' s hs
  rw [torsionBracketWithHomology_eq_det_append c hi hk b h y hy b' s hs hn, hω,
    ← TauCeti.ExteriorAlgebra.ιMulti_comp_cast hn]
  exact congrArg Subtype.val ((c j).exteriorPower_ιMulti_eq_det_smul _)

/-- **The determinant readout is the torsion with based homology.** Let `ω₀`, `ω₁` be the exterior
products of ordered bases `c 0`, `c 1` of `C₀`, `C₁`, and `ξ₁` the functional on `det C₁` with
`ξ₁ ω₁ = 1`. Let `η₀`, `η₁` be the exterior products of ordered bases `h 0`, `h 1` of the homology
`H₀`, `H₁`, and `ξ` the functional on `det H₁` with `ξ η₁ = 1`. Then the readout sends `ω₀ ⊗ ξ₁` to
`τ(C, c, h) • (η₀ ⊗ ξ)`, where `τ(C, c, h)` is the torsion
`HomologicalComplex.parityTorsionWithHomology` of the complex with based homology. This holds
whether or not `C` is acyclic. -/
theorem parityDetLineEquiv_tmul_eq_parityTorsionWithHomology_smul {n m : ZMod 2 → ℕ}
    (c : ∀ i, Basis (Fin (n i)) K (C.X i)) (h : ∀ i, Basis (Fin (m i)) K (C.homology i))
    {ω₀ : detLine K (C.X 0)}
    (hω₀ : (ω₀ : ExteriorAlgebra K (C.X 0)) = ExteriorAlgebra.ιMulti K (n 0) (c 0))
    {ω₁ : detLine K (C.X 1)}
    (hω₁ : (ω₁ : ExteriorAlgebra K (C.X 1)) = ExteriorAlgebra.ιMulti K (n 1) (c 1))
    {ξ₁ : Dual K (detLine K (C.X 1))} (hξ₁ : ξ₁ ω₁ = 1) {η₀ : detLine K (C.homology 0)}
    (hη₀ : (η₀ : ExteriorAlgebra K (C.homology 0)) = ExteriorAlgebra.ιMulti K (m 0) (h 0))
    {η₁ : detLine K (C.homology 1)}
    (hη₁ : (η₁ : ExteriorAlgebra K (C.homology 1)) = ExteriorAlgebra.ιMulti K (m 1) (h 1))
    {ξ : Dual K (detLine K (C.homology 1))} (hξ : ξ η₁ = 1) :
    C.parityDetLineEquiv (ω₀ ⊗ₜ ξ₁) = C.parityTorsionWithHomology c h • (η₀ ⊗ₜ ξ) := by
  -- Boundary bases, lifts and homology representatives, as opaque variables.
  obtain ⟨p, b₀, s₁, hs₁⟩ : ∃ p, ∃ b₀ : Basis (Fin p) K (LinearMap.range (C.d 1 0).hom),
      ∃ s₁ : Fin p → C.X 1, ∀ l, (C.d 1 0).hom (s₁ l) = b₀ l :=
    ⟨_, _, _, chosenBoundaryLift_spec C c 1 0⟩
  obtain ⟨q, b₁, s₀, hs₀⟩ : ∃ q, ∃ b₁ : Basis (Fin q) K (LinearMap.range (C.d 0 1).hom),
      ∃ s₀ : Fin q → C.X 0, ∀ l, (C.d 0 1).hom (s₀ l) = b₁ l :=
    ⟨_, _, _, chosenBoundaryLift_spec C c 0 1⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Fin (m 0) → C.cycles 0, ∀ l, C.homologyπ 0 (y₀ l) = h 0 l :=
    ⟨_, chosenCycle_spec C h 0⟩
  obtain ⟨y₁, hy₁⟩ : ∃ y₁ : Fin (m 1) → C.cycles 1, ∀ l, C.homologyπ 1 (y₁ l) = h 1 l :=
    ⟨_, chosenCycle_spec C h 1⟩
  rw [parityTorsionWithHomology_eq c h b₀ b₁ y₀ hy₀ y₁ hy₁ s₀ hs₀ s₁ hs₁]
  -- The bracket families are the brackets times the exterior products of the chain bases.
  have hβ := ιMulti_append_eq_torsionBracketWithHomology_smul c
    ((ComplexShape.up _).prev_eq' (CharTwo.add_self_eq_zero 1))
    ((ComplexShape.up _).next_eq' (zero_add 1)) b₀ (h 0) y₀ hy₀ b₁ s₀ hs₀ hω₀
  have hγ := ιMulti_append_eq_torsionBracketWithHomology_smul c
    ((ComplexShape.up _).prev_eq' (zero_add 1))
    ((ComplexShape.up _).next_eq' (CharTwo.add_self_eq_zero 1)) b₁ (h 1) y₁ hy₁ b₀ s₁ hs₁ hω₁
  have hB₀ := torsionBracketWithHomology_ne_zero c
    ((ComplexShape.up _).prev_eq' (CharTwo.add_self_eq_zero 1))
    ((ComplexShape.up _).next_eq' (zero_add 1)) b₀ (h 0) y₀ hy₀ b₁ s₀ hs₀
  generalize torsionBracketWithHomology c _ _ b₀ (h 0) y₀ hy₀ b₁ s₀ hs₀ = B₀ at hβ hB₀ ⊢
  generalize torsionBracketWithHomology c _ _ b₁ (h 1) y₁ hy₁ b₀ s₁ hs₁ = B₁ at hγ ⊢
  -- The value of the readout on the bracket families.
  have key := parityDetLineEquiv_tmul (C := C) hs₀ hs₁ hy₀ hy₁ (β := B₀ • ω₀) (γ := B₁ • ω₁)
    (by rw [Submodule.coe_smul, ← hβ]) (by rw [Submodule.coe_smul, ← hγ]) ξ₁ hη₀ hη₁ hξ
  rw [map_smul, hξ₁, smul_eq_mul, mul_one, ← smul_tmul', map_smul] at key
  rw [mul_comm, ← smul_smul, eq_inv_smul_iff₀ hB₀, key]

/-! ### Acyclic complexes -/

/-- **On an acyclic complex the determinant readout is the torsion.** Let `ω₀`, `ω₁` be the
exterior products of ordered bases `c 0`, `c 1` of `C₀`, `C₁`, and `ξ₁` the functional on `det C₁`
with `ξ₁ ω₁ = 1`. The homology of an acyclic complex vanishes; let `η₀ ∈ det H₀` and
`η₁ ∈ det H₁` be the empty exterior products `1`, and `ξ` the functional on `det H₁` with
`ξ η₁ = 1`. Then the readout sends `ω₀ ⊗ ξ₁` to `τ(C, c) • (η₀ ⊗ ξ)`, where `τ(C, c)` is the
torsion `HomologicalComplex.parityTorsion`. -/
theorem parityDetLineEquiv_tmul_eq_parityTorsion_smul (h : C.Acyclic) {n : ZMod 2 → ℕ}
    (c : ∀ i, Basis (Fin (n i)) K (C.X i)) {ω₀ : detLine K (C.X 0)}
    (hω₀ : (ω₀ : ExteriorAlgebra K (C.X 0)) = ExteriorAlgebra.ιMulti K (n 0) (c 0))
    {ω₁ : detLine K (C.X 1)}
    (hω₁ : (ω₁ : ExteriorAlgebra K (C.X 1)) = ExteriorAlgebra.ιMulti K (n 1) (c 1))
    {ξ₁ : Dual K (detLine K (C.X 1))} (hξ₁ : ξ₁ ω₁ = 1) {η₀ : detLine K (C.homology 0)}
    (hη₀ : (η₀ : ExteriorAlgebra K (C.homology 0)) = 1) {η₁ : detLine K (C.homology 1)}
    (hη₁ : (η₁ : ExteriorAlgebra K (C.homology 1)) = 1) {ξ : Dual K (detLine K (C.homology 1))}
    (hξ : ξ η₁ = 1) :
    C.parityDetLineEquiv (ω₀ ⊗ₜ ξ₁) = C.parityTorsion c • (η₀ ⊗ₜ ξ) := by
  -- The homology vanishes, so its bases are empty.
  have (i : ZMod 2) : Subsingleton (C.homology i) :=
    ModuleCat.subsingleton_of_isZero (h i).isZero_homology
  let e : ∀ i, Basis (Fin 0) K (C.homology i) := fun _ ↦ Basis.empty _
  rw [← parityTorsionWithHomology_eq_parityTorsion c e h]
  exact parityDetLineEquiv_tmul_eq_parityTorsionWithHomology_smul c e hω₀ hω₁ hξ₁
    (by rw [hη₀, ExteriorAlgebra.ιMulti_zero_apply])
    (by rw [hη₁, ExteriorAlgebra.ιMulti_zero_apply]) hξ

/-! ### Naturality -/

section Naturality

variable {C' : HomologicalComplex (ModuleCat K) (ComplexShape.up (ZMod 2))}
  [FiniteDimensional K (C'.X 0)] [FiniteDimensional K (C'.X 1)] (e : C ≅ C')

/-- Naturality of `evenFourTermEquiv` under an isomorphism of complexes. -/
private theorem evenFourTermEquiv_congr (t : detLine K (C.X 0) ⊗[K] Dual K (detLine K (C.X 1))) :
    evenFourTermEquiv C' (TensorProduct.congr (Hom.isoApp e 0).toLinearEquiv.detLineCongr
        (Hom.isoApp e 1).toLinearEquiv.detLineCongr.symm.dualMap t) =
      TensorProduct.congr (cyclesMapIso e 0).toLinearEquiv.detLineCongr
        (opcyclesMapIso e 1).toLinearEquiv.detLineCongr.symm.dualMap (evenFourTermEquiv C t) :=
  detLineFourTermEquiv_congr _ _ _ _ _ _ _ _ _ _ _ _
    (LinearMap.ext fun x ↦ ConcreteCategory.congr_hom (cyclesMap_i e.hom 0) x)
    (LinearMap.ext fun x ↦ ConcreteCategory.congr_hom (e.hom.comm 0 1) x)
    (LinearMap.ext fun x ↦ (ConcreteCategory.congr_hom (p_opcyclesMap e.hom 1) x).symm) t

/-- Naturality of `oddFourTermEquiv` under an isomorphism of complexes. -/
private theorem oddFourTermEquiv_congr
    (t : detLine K (C.opcycles 1) ⊗[K] Dual K (detLine K (C.cycles 0))) :
    oddFourTermEquiv C' (TensorProduct.congr (opcyclesMapIso e 1).toLinearEquiv.detLineCongr
        (cyclesMapIso e 0).toLinearEquiv.detLineCongr.symm.dualMap t) =
      TensorProduct.congr (homologyMapIso e 1).toLinearEquiv.detLineCongr
        (homologyMapIso e 0).toLinearEquiv.detLineCongr.symm.dualMap (oddFourTermEquiv C t) :=
  detLineFourTermEquiv_congr _ _ _ _ _ _ _ _ _ _ _ _
    (LinearMap.ext fun x ↦ ConcreteCategory.congr_hom (homologyι_naturality e.hom 1) x)
    (LinearMap.ext fun x ↦ ConcreteCategory.congr_hom (opcyclesToCycles_naturality e.hom 1 0) x)
    (LinearMap.ext fun x ↦ (ConcreteCategory.congr_hom (homologyπ_naturality e.hom 0) x).symm) t

/-- **Naturality of the determinant readout.** An isomorphism `e : C ≅ C'` of two-periodic
complexes intertwines their determinant readouts with the isomorphisms of determinant lines that
`e` induces on the terms and on the homology. -/
theorem parityDetLineEquiv_congr (t : detLine K (C.X 0) ⊗[K] Dual K (detLine K (C.X 1))) :
    C'.parityDetLineEquiv (TensorProduct.congr (Hom.isoApp e 0).toLinearEquiv.detLineCongr
        (Hom.isoApp e 1).toLinearEquiv.detLineCongr.symm.dualMap t) =
      TensorProduct.congr (homologyMapIso e 0).toLinearEquiv.detLineCongr
        (homologyMapIso e 1).toLinearEquiv.detLineCongr.symm.dualMap (C.parityDetLineEquiv t) := by
  rw [parityDetLineEquiv_apply, parityDetLineEquiv_apply, evenFourTermEquiv_congr,
    dualFlipEquiv_congr]
  generalize dualFlipEquiv K _ _ (evenFourTermEquiv C t) = φ
  -- The inverse transpose of the odd four-term isomorphism is natural, since the isomorphism is.
  have hodd : (oddFourTermEquiv C').symm.dualMap ((TensorProduct.congr
      (opcyclesMapIso e 1).toLinearEquiv.detLineCongr
      (cyclesMapIso e 0).toLinearEquiv.detLineCongr.symm.dualMap).symm.dualMap φ) =
      (TensorProduct.congr (homologyMapIso e 1).toLinearEquiv.detLineCongr
        (homologyMapIso e 0).toLinearEquiv.detLineCongr.symm.dualMap).symm.dualMap
        ((oddFourTermEquiv C).symm.dualMap φ) := by
    refine LinearMap.ext fun y ↦ ?_
    simp only [LinearEquiv.dualMap_apply]
    congr 1
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_eq, oddFourTermEquiv_congr,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [hodd, LinearEquiv.symm_apply_eq, dualFlipEquiv_congr, LinearEquiv.apply_symm_apply]

end Naturality

/-! ### Two-term complexes -/

section TwoTerm

omit [FiniteDimensional K (C.X 0)] [FiniteDimensional K (C.X 1)] in
/-- If `d₁ = 0`, the identification `Z₀ ≃ H₀ ≃ ker d₀` is compatible with the inclusions into
`C₀`. -/
private theorem subtype_comp_homologyLinearEquivKerOfIncomingDEqZero (hd : C.d 1 0 = 0)
    (hπ : Function.Bijective (C.homologyπ 0).hom) :
    (LinearMap.ker (C.d 0 1).hom).subtype ∘ₗ (LinearEquiv.ofBijective _ hπ ≪≫ₗ
      C.homologyLinearEquivKerOfIncomingDEqZero prev_zmod_two_zero next_zmod_two_zero
        hd).toLinearMap =
      (LinearEquiv.refl K (C.X 0)).toLinearMap ∘ₗ (C.iCycles 0).hom := by
  refine LinearMap.ext fun z ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    LinearEquiv.ofBijective_apply, LinearEquiv.refl_apply]
  rw [homologyLinearEquivKerOfIncomingDEqZero_homologyπ, Submodule.subtype_apply,
    coe_moduleCatCyclesToKer]

omit [FiniteDimensional K (C.X 0)] [FiniteDimensional K (C.X 1)] in
/-- If `d₁ = 0`, the identification `C₁ / B₁ ≃ H₁ ≃ coker d₀` is compatible with the projections
from `C₁`. -/
private theorem mkQ_comp_homologyLinearEquivQuotOfOutgoingDEqZero (hd : C.d 1 0 = 0)
    (hι : Function.Bijective (C.homologyι 1).hom) :
    (LinearMap.range (C.d 0 1).hom).mkQ ∘ₗ (LinearEquiv.refl K (C.X 1)).toLinearMap =
      ((LinearEquiv.ofBijective _ hι).symm ≪≫ₗ C.homologyLinearEquivQuotOfOutgoingDEqZero
        prev_zmod_two_one next_zmod_two_one hd).toLinearMap ∘ₗ (C.pOpcycles 1).hom := by
  refine LinearMap.ext fun x ↦ ?_
  have hx : (LinearEquiv.ofBijective _ hι).symm ((C.pOpcycles 1).hom x) =
      (C.homologyLinearEquivQuotOfOutgoingDEqZero prev_zmod_two_one next_zmod_two_one hd).symm
        (Submodule.Quotient.mk x) := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply]
    exact (C.homologyι_homologyLinearEquivQuotOfOutgoingDEqZero_symm_mk prev_zmod_two_one _ hd
      x).symm
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
  rw [hx, LinearEquiv.apply_symm_apply, LinearEquiv.refl_apply, Submodule.mkQ_apply]

omit [FiniteDimensional K (C.X 0)] [FiniteDimensional K (C.X 1)] in
/-- If `d₀ = 0`, the identification `H₁ ≃ ker d₁` is compatible with `H₁ → C₁ / B₁ ≃ C₁`. -/
private theorem subtype_comp_homologyLinearEquivKerOfIncomingDEqZero_eq (hd : C.d 0 1 = 0)
    (hp : Function.Bijective (C.pOpcycles 1).hom) :
    (LinearMap.ker (C.d 1 0).hom).subtype ∘ₗ
      (C.homologyLinearEquivKerOfIncomingDEqZero prev_zmod_two_one next_zmod_two_one
        hd).toLinearMap =
      (LinearEquiv.ofBijective _ hp).symm.toLinearMap ∘ₗ (C.homologyι 1).hom := by
  refine LinearMap.ext fun h ↦ ?_
  obtain ⟨y, rfl⟩ := C.moduleCat_homologyπ_surjective 1 h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [homologyLinearEquivKerOfIncomingDEqZero_homologyπ, Submodule.subtype_apply,
    coe_moduleCatCyclesToKer, C.moduleCat_homologyι_homologyπ_apply,
    LinearEquiv.ofBijective_symm_apply_apply]

omit [FiniteDimensional K (C.X 0)] [FiniteDimensional K (C.X 1)] in
/-- The differential `d₁` is compatible with the map `C₁ / B₁ → Z₀` it induces, through
`C₁ ≃ C₁ / B₁` and `Z₀ ≃ C₀` when these are isomorphisms. -/
private theorem d_comp_symm_eq_comp_opcyclesToCycles (hp : Function.Bijective (C.pOpcycles 1).hom)
    (hi : Function.Bijective (C.iCycles 0).hom) :
    (C.d 1 0).hom ∘ₗ (LinearEquiv.ofBijective _ hp).symm.toLinearMap =
      (LinearEquiv.ofBijective _ hi).toLinearMap ∘ₗ (C.opcyclesToCycles 1 0).hom := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := C.moduleCat_pOpcycles_surjective 1 q
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.ofBijective_apply]
  rw [LinearEquiv.ofBijective_symm_apply_apply, C.moduleCat_opcyclesToCycles_pOpcycles_apply]
  exact (C.moduleCat_iCycles_toCycles_apply _ _ x).symm

/-- **The determinant readout of a complex with `d₁ = 0`.** If `d₁ : C₁ → C₀` vanishes, then
`H₀ = ker d₀` and `H₁ = coker d₀`, and the readout, read through these identifications, is the
isomorphism `det C₀ ⊗ (det C₁)^* ≃ det (ker d₀) ⊗ (det (coker d₀))^*` of the exact sequence
`0 → ker d₀ → C₀ → C₁ → coker d₀ → 0`, with values in the determinant line `LinearMap.detLine` of
`d₀`. -/
theorem congr_parityDetLineEquiv_of_d_one_zero (hd : C.d 1 0 = 0)
    (t : detLine K (C.X 0) ⊗[K] Dual K (detLine K (C.X 1))) :
    TensorProduct.congr
        (C.homologyLinearEquivKerOfIncomingDEqZero prev_zmod_two_zero next_zmod_two_zero
          hd).detLineCongr
        (C.homologyLinearEquivQuotOfOutgoingDEqZero prev_zmod_two_one next_zmod_two_one
          hd).detLineCongr.symm.dualMap (C.parityDetLineEquiv t) =
      detLineFourTermEquiv (LinearMap.ker (C.d 0 1).hom).injective_subtype
        (C.d 0 1).hom.exact_subtype_ker_map (C.d 0 1).hom.exact_map_mkQ_range
        (LinearMap.range (C.d 0 1).hom).mkQ_surjective t := by
  set E₀ := C.homologyLinearEquivKerOfIncomingDEqZero prev_zmod_two_zero next_zmod_two_zero hd
  set E₁ := C.homologyLinearEquivQuotOfOutgoingDEqZero prev_zmod_two_one next_zmod_two_one hd
  have h₀ : (C.opcyclesToCycles 1 0).hom = 0 := by
    rw [C.opcyclesToCycles_eq_zero_of_d_eq_zero hd, ModuleCat.hom_zero]
  -- The odd sequence `0 → H₁ → C₁ / B₁ → Z₀ → H₀ → 0` has zero middle map.
  set eι := LinearEquiv.ofBijective (C.homologyι 1).hom ⟨C.moduleCat_homologyι_injective 1,
    (LinearMap.surjective_iff_eq_zero_of_exact
      (C.moduleCat_exact_homologyι_opcyclesToCycles (by decide))).2 h₀⟩
  set eπ := LinearEquiv.ofBijective (C.homologyπ 0).hom
    ⟨(LinearMap.injective_iff_eq_zero_of_exact
      (C.moduleCat_exact_opcyclesToCycles_homologyπ (by decide))).2 h₀,
      C.moduleCat_homologyπ_surjective 0⟩
  have hodd : oddFourTermEquiv C =
      TensorProduct.congr eι.symm.detLineCongr eπ.detLineCongr.symm.dualMap :=
    LinearEquiv.ext (detLineFourTermEquiv_of_eq_zero _ _ _ _ h₀)
  -- So the readout is the even four-term isomorphism followed by `Z₀ ≃ H₀` and `C₁ / B₁ ≃ H₁`.
  have hread : C.parityDetLineEquiv t = TensorProduct.congr eπ.detLineCongr
      eι.symm.detLineCongr.symm.dualMap (evenFourTermEquiv C t) := by
    rw [parityDetLineEquiv_apply, hodd, ← dualFlipEquiv_congr, LinearEquiv.symm_apply_apply]
  -- The even sequence is isomorphic to `0 → ker d₀ → C₀ → C₁ → coker d₀ → 0`.
  have hcongr := detLineFourTermEquiv_congr (C.moduleCat_iCycles_injective 0)
    (C.moduleCat_exact_iCycles_d next_zmod_two_zero)
    (C.moduleCat_exact_d_pOpcycles prev_zmod_two_one) (C.moduleCat_pOpcycles_surjective 1)
    (LinearMap.ker (C.d 0 1).hom).injective_subtype
    (C.d 0 1).hom.exact_subtype_ker_map (C.d 0 1).hom.exact_map_mkQ_range
    (LinearMap.range (C.d 0 1).hom).mkQ_surjective (eπ ≪≫ₗ E₀) (LinearEquiv.refl K _)
    (LinearEquiv.refl K _) (eι.symm ≪≫ₗ E₁)
    (subtype_comp_homologyLinearEquivKerOfIncomingDEqZero hd _) rfl
    (mkQ_comp_homologyLinearEquivQuotOfOutgoingDEqZero hd _) t
  rw [hread]
  simp only [LinearEquiv.detLineCongr_refl, LinearEquiv.refl_symm, LinearEquiv.dualMap_refl,
    TensorProduct.congr_refl_refl, LinearEquiv.refl_apply] at hcongr
  -- Composing the identifications of the homology with `Z₀ ≃ H₀` and `C₁ / B₁ ≃ H₁`.
  rw [← LinearEquiv.trans_apply, LinearEquiv.tensorProductCongr_detLineCongr_trans]
  -- `evenFourTermEquiv C` is by definition the four-term isomorphism of the even sequence.
  exact hcongr.symm

/-- **The determinant readout of a complex with `d₀ = 0`.** If `d₀ : C₀ → C₁` vanishes, then
`H₀ = coker d₁` and `H₁ = ker d₁`, and the readout is the inverse transpose of the isomorphism
`Φ : det C₁ ⊗ (det C₀)^* ≃ det (ker d₁) ⊗ (det (coker d₁))^*` of the exact sequence
`0 → ker d₁ → C₁ → C₀ → coker d₁ → 0`, with values in the determinant line `LinearMap.detLine` of
`d₁`. Precisely, under the canonical pairings `(L ⊗ M^*) × (M ⊗ L^*) → K`
(`TensorProduct.dualFlipEquiv`), the readout of `t` pairs with `Φ w`, read in
`det H₁ ⊗ (det H₀)^*` through `H₁ ≃ ker d₁` and `H₀ ≃ coker d₁`, as `t` pairs with `w`. -/
theorem dualFlipEquiv_parityDetLineEquiv_of_d_zero_one (hd : C.d 0 1 = 0)
    (t : detLine K (C.X 0) ⊗[K] Dual K (detLine K (C.X 1)))
    (w : detLine K (C.X 1) ⊗[K] Dual K (detLine K (C.X 0))) :
    dualFlipEquiv K (detLine K (C.homology 0)) (detLine K (C.homology 1)) (C.parityDetLineEquiv t)
        (TensorProduct.congr
          (C.homologyLinearEquivKerOfIncomingDEqZero prev_zmod_two_one next_zmod_two_one
            hd).symm.detLineCongr
          (C.homologyLinearEquivQuotOfOutgoingDEqZero prev_zmod_two_zero next_zmod_two_zero
            hd).symm.detLineCongr.symm.dualMap
          (detLineFourTermEquiv (LinearMap.ker (C.d 1 0).hom).injective_subtype
            (C.d 1 0).hom.exact_subtype_ker_map (C.d 1 0).hom.exact_map_mkQ_range
            (LinearMap.range (C.d 1 0).hom).mkQ_surjective w)) =
      dualFlipEquiv K (detLine K (C.X 0)) (detLine K (C.X 1)) t w := by
  set E₀ := C.homologyLinearEquivQuotOfOutgoingDEqZero prev_zmod_two_zero next_zmod_two_zero hd
  set E₁ := C.homologyLinearEquivKerOfIncomingDEqZero prev_zmod_two_one next_zmod_two_one hd
  have hd' : (C.d 0 1).hom = 0 := by rw [hd, ModuleCat.hom_zero]
  -- The even sequence `0 → Z₀ → C₀ → C₁ → C₁ / B₁ → 0` has zero middle map.
  set eZ := LinearEquiv.ofBijective (C.iCycles 0).hom ⟨C.moduleCat_iCycles_injective 0,
    (LinearMap.surjective_iff_eq_zero_of_exact (C.moduleCat_exact_iCycles_d next_zmod_two_zero)).2
      hd'⟩
  set eQ := LinearEquiv.ofBijective (C.pOpcycles 1).hom
    ⟨(LinearMap.injective_iff_eq_zero_of_exact
      (C.moduleCat_exact_d_pOpcycles prev_zmod_two_one)).2 hd', C.moduleCat_pOpcycles_surjective 1⟩
  have heven : evenFourTermEquiv C t =
      TensorProduct.congr eZ.symm.detLineCongr eQ.detLineCongr.symm.dualMap t :=
    detLineFourTermEquiv_of_eq_zero _ _ _ _ hd' t
  -- The odd sequence is isomorphic to `0 → ker d₁ → C₁ → C₀ → coker d₁ → 0`.
  -- The transports along `E₁⁻¹, E₀⁻¹` and along `eQ, eZ⁻¹` are inverse to those along `E₁, E₀`
  -- and along `eQ⁻¹, eZ`.
  have hM := (LinearEquiv.tensorProductCongr_detLineCongr_symm E₁ E₀).symm
  have hN : TensorProduct.congr eQ.symm.detLineCongr eZ.detLineCongr.symm.dualMap =
      (TensorProduct.congr eQ.detLineCongr eZ.symm.detLineCongr.symm.dualMap).symm := by
    rw [LinearEquiv.tensorProductCongr_detLineCongr_symm, LinearEquiv.symm_symm]
  -- So the odd four-term isomorphism carries the transport of `w` to the transport of `Φ w`.
  have key : TensorProduct.congr E₁.symm.detLineCongr E₀.symm.detLineCongr.symm.dualMap
      (detLineFourTermEquiv (LinearMap.ker (C.d 1 0).hom).injective_subtype
        (C.d 1 0).hom.exact_subtype_ker_map (C.d 1 0).hom.exact_map_mkQ_range
        (LinearMap.range (C.d 1 0).hom).mkQ_surjective w) =
      oddFourTermEquiv C
        (TensorProduct.congr eQ.detLineCongr eZ.symm.detLineCongr.symm.dualMap w) := by
    have h := detLineFourTermEquiv_congr (C.moduleCat_homologyι_injective 1)
      (C.moduleCat_exact_homologyι_opcyclesToCycles (by decide))
      (C.moduleCat_exact_opcyclesToCycles_homologyπ (by decide))
      (C.moduleCat_homologyπ_surjective 0) (LinearMap.ker (C.d 1 0).hom).injective_subtype
      (C.d 1 0).hom.exact_subtype_ker_map (C.d 1 0).hom.exact_map_mkQ_range
      (LinearMap.range (C.d 1 0).hom).mkQ_surjective E₁ eQ.symm eZ E₀
      (subtype_comp_homologyLinearEquivKerOfIncomingDEqZero_eq hd _)
      (d_comp_symm_eq_comp_opcyclesToCycles _ _)
      (LinearMap.ext fun z ↦ (C.homologyLinearEquivQuotOfOutgoingDEqZero_homologyπ _ _ hd z).symm)
      (TensorProduct.congr eQ.detLineCongr eZ.symm.detLineCongr.symm.dualMap w)
    rw [hN, LinearEquiv.symm_apply_apply] at h
    rw [h, hM, LinearEquiv.symm_apply_apply]
    -- `oddFourTermEquiv C` is by definition the four-term isomorphism of the odd sequence.
    rfl
  have hread : dualFlipEquiv K _ _ (C.parityDetLineEquiv t) =
      (oddFourTermEquiv C).symm.dualMap (dualFlipEquiv K _ _ (evenFourTermEquiv C t)) := by
    rw [parityDetLineEquiv_apply, LinearEquiv.apply_symm_apply]
  rw [hread, heven, dualFlipEquiv_congr, LinearEquiv.dualMap_apply, LinearEquiv.dualMap_apply, key,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

end TwoTerm

end HomologicalComplex

namespace ChainComplex

open HomologicalComplex Limits

variable {K : Type*} [Field K] {C : ChainComplex (ModuleCat K) ℤ} {S : Finset ℤ}
  (hS : ∀ j ∉ S, IsZero (C.X j))
  [FiniteDimensional K ((C.parityFold S).X 0)] [FiniteDimensional K ((C.parityFold S).X 1)]

/-- The **determinant readout** of a bounded complex `C` of finite-dimensional vector spaces,
vanishing outside the finite set `S` of degrees: the canonical isomorphism

`det C_ev ⊗ (det C_odd)^* ≃ det (∏_(j even) H_j) ⊗ (det (∏_(j odd) H_j))^*`,

where `C_ev` and `C_odd`, the terms of the parity fold of `C`, are the products of the terms of `C`
in the even and in the odd degrees of `S`, and `H_j` is the homology of `C` in degree `j`. It is
the readout `HomologicalComplex.parityDetLineEquiv` of the parity fold, followed by the
identification of the homology of the fold with the products of the homologies of `C`
(`ChainComplex.parityFoldHomologyEquiv`). -/
def parityFoldDetLineEquiv :
    detLine K ((C.parityFold S).X 0) ⊗[K] Dual K (detLine K ((C.parityFold S).X 1)) ≃ₗ[K]
      detLine K (∀ j : parityFoldDegrees S 0, C.homology j) ⊗[K]
        Dual K (detLine K (∀ j : parityFoldDegrees S 1, C.homology j)) :=
  (C.parityFold S).parityDetLineEquiv ≪≫ₗ
    TensorProduct.congr (LinearEquiv.detLineCongr (parityFoldHomologyEquiv hS 0))
      (LinearEquiv.detLineCongr (parityFoldHomologyEquiv hS 1)).symm.dualMap

/-- The determinant readout of a bounded complex is that of its parity fold, followed by the
identification of the homology of the fold with the products of the homologies of `C`. -/
theorem parityFoldDetLineEquiv_apply
    (t : detLine K ((C.parityFold S).X 0) ⊗[K] Dual K (detLine K ((C.parityFold S).X 1))) :
    parityFoldDetLineEquiv hS t =
      TensorProduct.congr (LinearEquiv.detLineCongr (parityFoldHomologyEquiv hS 0))
        (LinearEquiv.detLineCongr (parityFoldHomologyEquiv hS 1)).symm.dualMap
        ((C.parityFold S).parityDetLineEquiv t) :=
  (rfl)

omit [FiniteDimensional K ((C.parityFold S).X 0)] [FiniteDimensional K ((C.parityFold S).X 1)] in
/-- The element of the determinant line of the homology of the parity fold corresponding to the
exterior product of a basis of a product of homologies of `C` is the exterior product of the
corresponding basis of the homology of the fold. -/
private theorem coe_detLineCongr_symm_parityFoldHomologyEquiv {k : ℤ → ℕ}
    (h : ∀ j, Basis (Fin (k j)) K (C.homology j)) {μ : ZMod 2 → ℕ}
    (f : ∀ r, (Σ j : parityFoldDegrees S r, Fin (k j)) ≃ Fin (μ r)) (r : ZMod 2)
    {η : detLine K (∀ j : parityFoldDegrees S r, C.homology j)}
    (hη : (η : ExteriorAlgebra K (∀ j : parityFoldDegrees S r, C.homology j)) =
      ExteriorAlgebra.ιMulti K (μ r)
        ((Pi.basis fun j : parityFoldDegrees S r ↦ h j).reindex (f r))) :
    ((LinearEquiv.detLineCongr (parityFoldHomologyEquiv hS r)).symm η :
        ExteriorAlgebra K ((C.parityFold S).homology r)) =
      ExteriorAlgebra.ιMulti K (μ r) (parityFoldHomologyBasis h f hS r) := by
  rw [LinearEquiv.detLineCongr_symm, LinearEquiv.coe_detLineCongr_of_coe_eq_ιMulti _ hη]
  congr 1
  funext t
  simp

/-- **The determinant readout of a bounded complex is its torsion with based homology, up to
sign.** Let `ω₀`, `ω₁` be the exterior products of the bases `ChainComplex.parityFoldBasis S c e`
of the even and odd terms of the parity fold of `C`, made of ordered bases `c j` of the terms of `C`
in the orders `e`, and `ξ₁` the functional on `det C_odd` with `ξ₁ ω₁ = 1`. Let `η₀`, `η₁` be the
exterior products of the bases of the products of the even and odd homologies of `C` made of
ordered bases `h j` of the homologies in the orders `f`, and `ξ` the functional with `ξ η₁ = 1`.
Then the readout sends `ω₀ ⊗ ξ₁` to `± τ(C, c, h) • (η₀ ⊗ ξ)`, where `τ(C, c, h)` is the torsion
`HomologicalComplex.reidemeisterTorsionWithHomology` of `C` with based homology; the sign depends
on the orders `e`, `f` and on the dimensions of the boundaries and the homology. This holds
whether or not `C` is acyclic. -/
theorem parityFoldDetLineEquiv_tmul_eq_reidemeisterTorsionWithHomology_smul_or_eq_neg_smul
    {n : ℤ → ℕ} (c : ∀ j, Basis (Fin (n j)) K (C.X j)) {m : ZMod 2 → ℕ}
    (e : ∀ r, (Σ j : parityFoldDegrees S r, Fin (n j)) ≃ Fin (m r)) {k : ℤ → ℕ}
    (h : ∀ j, Basis (Fin (k j)) K (C.homology j)) {μ : ZMod 2 → ℕ}
    (f : ∀ r, (Σ j : parityFoldDegrees S r, Fin (k j)) ≃ Fin (μ r))
    {ω₀ : detLine K ((C.parityFold S).X 0)}
    (hω₀ : (ω₀ : ExteriorAlgebra K ((C.parityFold S).X 0)) =
      ExteriorAlgebra.ιMulti K (m 0) (parityFoldBasis S c e 0))
    {ω₁ : detLine K ((C.parityFold S).X 1)}
    (hω₁ : (ω₁ : ExteriorAlgebra K ((C.parityFold S).X 1)) =
      ExteriorAlgebra.ιMulti K (m 1) (parityFoldBasis S c e 1))
    {ξ₁ : Dual K (detLine K ((C.parityFold S).X 1))} (hξ₁ : ξ₁ ω₁ = 1)
    {η₀ : detLine K (∀ j : parityFoldDegrees S 0, C.homology j)}
    (hη₀ : (η₀ : ExteriorAlgebra K (∀ j : parityFoldDegrees S 0, C.homology j)) =
      ExteriorAlgebra.ιMulti K (μ 0) ((Pi.basis fun j : parityFoldDegrees S 0 ↦ h j).reindex (f 0)))
    {η₁ : detLine K (∀ j : parityFoldDegrees S 1, C.homology j)}
    (hη₁ : (η₁ : ExteriorAlgebra K (∀ j : parityFoldDegrees S 1, C.homology j)) =
      ExteriorAlgebra.ιMulti K (μ 1) ((Pi.basis fun j : parityFoldDegrees S 1 ↦ h j).reindex (f 1)))
    {ξ : Dual K (detLine K (∀ j : parityFoldDegrees S 1, C.homology j))} (hξ : ξ η₁ = 1) :
    parityFoldDetLineEquiv hS (ω₀ ⊗ₜ ξ₁) = C.reidemeisterTorsionWithHomology c h • (η₀ ⊗ₜ ξ) ∨
      parityFoldDetLineEquiv hS (ω₀ ⊗ₜ ξ₁) =
        -C.reidemeisterTorsionWithHomology c h • (η₀ ⊗ₜ ξ) := by
  set e₁ := LinearEquiv.detLineCongr (parityFoldHomologyEquiv hS 1)
  -- The readout of the fold, with the elements of the determinant lines of its homology that
  -- correspond to `η₀`, `η₁` and `ξ`.
  have key := parityDetLineEquiv_tmul_eq_parityTorsionWithHomology_smul (parityFoldBasis S c e)
    (parityFoldHomologyBasis h f hS) hω₀ hω₁ hξ₁
    (coe_detLineCongr_symm_parityFoldHomologyEquiv hS h f 0 hη₀)
    (coe_detLineCongr_symm_parityFoldHomologyEquiv hS h f 1 hη₁) (ξ := e₁.dualMap ξ)
    (by rw [LinearEquiv.dualMap_apply, LinearEquiv.apply_symm_apply, hξ])
  have hval : parityFoldDetLineEquiv hS (ω₀ ⊗ₜ ξ₁) =
      (C.parityFold S).parityTorsionWithHomology (parityFoldBasis S c e)
        (parityFoldHomologyBasis h f hS) • (η₀ ⊗ₜ ξ) := by
    rw [parityFoldDetLineEquiv_apply, key]
    simp only [map_smul, TensorProduct.congr_tmul, ← LinearEquiv.dualMap_symm, e₁,
      LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  rcases parityTorsionWithHomology_parityFold_eq_reidemeisterTorsionWithHomology_or_eq_neg c e h f
    hS with hτ | hτ
  · exact Or.inl (by rw [hval, hτ])
  · exact Or.inr (by rw [hval, hτ])

/-- **On an acyclic bounded complex the determinant readout is the Reidemeister torsion, up to
sign.** Let `C` be acyclic, with ordered bases `c j` of its terms, and let `ω₀`, `ω₁` be the
exterior products of the bases `ChainComplex.parityFoldBasis S c e` of the even and odd terms of
its parity fold, made of the bases `c j` in the orders `e`, and `ξ₁` the functional on `det C_odd`
with `ξ₁ ω₁ = 1`. The homology of `C` vanishes; let `η₀`, `η₁` be the empty exterior products `1`
of the products of its even and odd homologies, and `ξ` the functional with `ξ η₁ = 1`. Then the
readout sends `ω₀ ⊗ ξ₁` to `± τ(C, c) • (η₀ ⊗ ξ)`, where `τ(C, c)` is
`HomologicalComplex.reidemeisterTorsion`; the sign depends on the orders `e` and on the
dimensions of the boundaries. -/
theorem parityFoldDetLineEquiv_tmul_eq_reidemeisterTorsion_smul_or_eq_neg_smul (h : C.Acyclic)
    {n : ℤ → ℕ} (c : ∀ j, Basis (Fin (n j)) K (C.X j)) {m : ZMod 2 → ℕ}
    (e : ∀ r, (Σ j : parityFoldDegrees S r, Fin (n j)) ≃ Fin (m r))
    {ω₀ : detLine K ((C.parityFold S).X 0)}
    (hω₀ : (ω₀ : ExteriorAlgebra K ((C.parityFold S).X 0)) =
      ExteriorAlgebra.ιMulti K (m 0) (parityFoldBasis S c e 0))
    {ω₁ : detLine K ((C.parityFold S).X 1)}
    (hω₁ : (ω₁ : ExteriorAlgebra K ((C.parityFold S).X 1)) =
      ExteriorAlgebra.ιMulti K (m 1) (parityFoldBasis S c e 1))
    {ξ₁ : Dual K (detLine K ((C.parityFold S).X 1))} (hξ₁ : ξ₁ ω₁ = 1)
    {η₀ : detLine K (∀ j : parityFoldDegrees S 0, C.homology j)}
    (hη₀ : (η₀ : ExteriorAlgebra K (∀ j : parityFoldDegrees S 0, C.homology j)) = 1)
    {η₁ : detLine K (∀ j : parityFoldDegrees S 1, C.homology j)}
    (hη₁ : (η₁ : ExteriorAlgebra K (∀ j : parityFoldDegrees S 1, C.homology j)) = 1)
    {ξ : Dual K (detLine K (∀ j : parityFoldDegrees S 1, C.homology j))} (hξ : ξ η₁ = 1) :
    parityFoldDetLineEquiv hS (ω₀ ⊗ₜ ξ₁) = C.reidemeisterTorsion c • (η₀ ⊗ₜ ξ) ∨
      parityFoldDetLineEquiv hS (ω₀ ⊗ₜ ξ₁) = -C.reidemeisterTorsion c • (η₀ ⊗ₜ ξ) := by
  -- The homology vanishes, so its bases are empty.
  have (j : ℤ) : Subsingleton (C.homology j) :=
    ModuleCat.subsingleton_of_isZero (h j).isZero_homology
  let h₀ : ∀ j, Basis (Fin 0) K (C.homology j) := fun _ ↦ Basis.empty _
  let f₀ : ∀ r, (Σ _ : parityFoldDegrees S r, Fin 0) ≃ Fin 0 := fun _ ↦ Equiv.equivOfIsEmpty _ _
  rw [← reidemeisterTorsionWithHomology_eq_reidemeisterTorsion (h := h₀) h]
  exact parityFoldDetLineEquiv_tmul_eq_reidemeisterTorsionWithHomology_smul_or_eq_neg_smul hS c e
    h₀ f₀ hω₀ hω₁ hξ₁ (by rw [hη₀, ExteriorAlgebra.ιMulti_zero_apply])
    (by rw [hη₁, ExteriorAlgebra.ιMulti_zero_apply]) hξ

end ChainComplex

namespace HomologicalComplex

/-! ### Coordinate base changes -/

variable {A : Type*} [CommRing A] {C : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))}
  {n : ZMod 2 → ℕ} {K : Type*} [Field K] (φ : A →+* K) (c c' : ∀ i, Basis (Fin (n i)) A (C.X i))

/-- **The basis-change formula for the determinant readout of a coordinate base change.** Let
`ω₀`, `ω₁` be the exterior products of the standard bases of the coordinate base change of `C`
along `φ : A →+* K` for the bases `c`, `ξ₁` the functional on its odd determinant line with
`ξ₁ ω₁ = 1`, and `ω₀'`, `ω₁'`, `ξ₁'` the same for the bases `c'`. The isomorphism of the two
coordinate base changes given by the coordinate base change of the identity of `C` carries the
readout of `ω₀' ⊗ ξ₁'` to `φ [c'₀ / c₀] · φ [c₁ / c'₁]` times the readout of `ω₀ ⊗ ξ₁`, where
`[c'ᵢ / cᵢ]` is the determinant of `c' i` with respect to `c i`. This holds whether or not the
base changes are acyclic. -/
theorem parityDetLineEquiv_matrixBaseChange_eq_mul_det
    {ω₀ : detLine K ((C.matrixBaseChange c φ).X 0)}
    (hω₀ : (ω₀ : ExteriorAlgebra K _) =
      ExteriorAlgebra.ιMulti K (n 0) (C.matrixBaseChangeBasis c φ 0))
    {ω₁ : detLine K ((C.matrixBaseChange c φ).X 1)}
    (hω₁ : (ω₁ : ExteriorAlgebra K _) =
      ExteriorAlgebra.ιMulti K (n 1) (C.matrixBaseChangeBasis c φ 1))
    {ξ₁ : Dual K (detLine K ((C.matrixBaseChange c φ).X 1))} (hξ₁ : ξ₁ ω₁ = 1)
    {ω₀' : detLine K ((C.matrixBaseChange c' φ).X 0)}
    (hω₀' : (ω₀' : ExteriorAlgebra K _) =
      ExteriorAlgebra.ιMulti K (n 0) (C.matrixBaseChangeBasis c' φ 0))
    {ω₁' : detLine K ((C.matrixBaseChange c' φ).X 1)}
    (hω₁' : (ω₁' : ExteriorAlgebra K _) =
      ExteriorAlgebra.ιMulti K (n 1) (C.matrixBaseChangeBasis c' φ 1))
    {ξ₁' : Dual K (detLine K ((C.matrixBaseChange c' φ).X 1))} (hξ₁' : ξ₁' ω₁' = 1) :
    TensorProduct.congr
        (homologyMapIso (matrixBaseChangeMapIso c φ c' (Iso.refl C)) 0).toLinearEquiv.detLineCongr
        (homologyMapIso (matrixBaseChangeMapIso c φ c' (Iso.refl C))
          1).toLinearEquiv.detLineCongr.symm.dualMap
        ((C.matrixBaseChange c' φ).parityDetLineEquiv (ω₀' ⊗ₜ ξ₁')) =
      (φ ((c 0).det (c' 0)) * φ ((c' 1).det (c 1))) •
        (C.matrixBaseChange c φ).parityDetLineEquiv (ω₀ ⊗ₜ ξ₁) := by
  set E := matrixBaseChangeMapIso c φ c' (Iso.refl C)
  have hE₀ : ((Hom.isoApp E 0).toLinearEquiv : _ →ₗ[K] _) =
      ((matrixBaseChangeMap c φ c' (𝟙 C)).f 0).hom := by
    simp [E]
  have hE₁ : ((Hom.isoApp E 1).toLinearEquiv.symm : _ →ₗ[K] _) =
      ((matrixBaseChangeMap c' φ c (𝟙 C)).f 1).hom := by
    simp [E]
  -- The isomorphism `E` multiplies `ω₀'` by `φ [c'₀ / c₀]`.
  have h₀ : (Hom.isoApp E 0).toLinearEquiv.detLineCongr ω₀' = φ ((c 0).det (c' 0)) • ω₀ := by
    rw [LinearEquiv.detLineCongr_eq_det_toMatrix_smul _ _ _ hω₀' hω₀, hE₀]
    exact congrArg (· • ω₀) (det_toMatrix_matrixBaseChangeMap_id c φ c' 0)
  -- Its inverse multiplies `ω₁` by `φ [c₁ / c'₁]`, so its transpose multiplies `ξ₁'` by the same.
  have h₁ : (Hom.isoApp E 1).toLinearEquiv.detLineCongr.symm.dualMap ξ₁' =
      φ ((c' 1).det (c 1)) • ξ₁ := by
    have hω : (Hom.isoApp E 1).toLinearEquiv.detLineCongr.symm ω₁ =
        φ ((c' 1).det (c 1)) • ω₁' := by
      rw [LinearEquiv.detLineCongr_symm, LinearEquiv.detLineCongr_eq_det_toMatrix_smul _ _ _ hω₁
        hω₁', hE₁]
      exact congrArg (· • ω₁') (det_toMatrix_matrixBaseChangeMap_id c' φ c 1)
    have hne : ω₁ ≠ 0 := by
      rintro rfl
      simp at hξ₁
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' ω₁ hne).1 (finrank_detLine K _) y
    simp only [map_smul, LinearMap.smul_apply, LinearEquiv.dualMap_apply, hω, hξ₁, hξ₁',
      smul_eq_mul, mul_comm]
  rw [← parityDetLineEquiv_congr, TensorProduct.congr_tmul, h₀, h₁, TensorProduct.smul_tmul_smul,
    map_smul]

/-! ### The dual complex -/

section Dual

variable {K : Type*} [Field K] {C D : HomologicalComplex (ModuleCat K) (ComplexShape.up (ZMod 2))}
  [FiniteDimensional K (D.X 0)] [FiniteDimensional K (D.X 1)] {n m : ZMod 2 → ℕ}
  {c : ∀ i, Basis (Fin (n i)) K (C.X i)} {e : ∀ i, Basis (Fin (n i)) K (D.X i)}

open scoped Matrix in
/-- **The dualization formula for the determinant readout.** Let the differentials of a based
two-periodic complex `(D, e)` have the transposes of the matrices of the differentials of `(C, c)`
in the opposite directions, the coordinate form of the dual complex with the dual bases, and let
`h` and `h'` be bases of the homology of `C` and of `D` represented by cycles `z` and `z'` whose
coordinates pair to the identity matrix. Let `ω₀`, `ω₁` be the exterior products of `e 0`, `e 1`,
`ξ₁` the functional on `det D₁` with `ξ₁ ω₁ = 1`, `η₀`, `η₁` the exterior products of `h' 0`,
`h' 1` and `ξ` the functional on `det H₁(D)` with `ξ η₁ = 1`. Then the readout of `D` sends
`ω₀ ⊗ ξ₁` to `(-1) ^ ((r₀ + r₁) (m₀ + m₁)) τ(C, c, h)⁻¹ • (η₀ ⊗ ξ)`, where `τ(C, c, h)` is the
value of the readout of `C` on its own bases
(`parityDetLineEquiv_tmul_eq_parityTorsionWithHomology_smul`), `r₀`, `r₁` are the ranks of the
differentials of `C` and `m₀`, `m₁` the dimensions of its homology. This holds whether or not `C` is
acyclic. -/
theorem parityDetLineEquiv_tmul_of_toMatrix_eq_transpose
    (h₀₁ : LinearMap.toMatrix (e 0) (e 1) (D.d 0 1).hom =
      (LinearMap.toMatrix (c 1) (c 0) (C.d 1 0).hom)ᵀ)
    (h₁₀ : LinearMap.toMatrix (e 1) (e 0) (D.d 1 0).hom =
      (LinearMap.toMatrix (c 0) (c 1) (C.d 0 1).hom)ᵀ)
    (h : ∀ i, Basis (Fin (m i)) K (C.homology i)) (h' : ∀ i, Basis (Fin (m i)) K (D.homology i))
    (z : ∀ i, Fin (m i) → C.cycles i) (hz : ∀ i l, C.homologyπ i (z i l) = h i l)
    (z' : ∀ i, Fin (m i) → D.cycles i) (hz' : ∀ i l, D.homologyπ i (z' i l) = h' i l)
    (hzz' : ∀ i k l, (e i).equivFun (D.iCycles i (z' i k)) ⬝ᵥ
      (c i).equivFun (C.iCycles i (z i l)) = if k = l then 1 else 0)
    {ω₀ : detLine K (D.X 0)}
    (hω₀ : (ω₀ : ExteriorAlgebra K (D.X 0)) = ExteriorAlgebra.ιMulti K (n 0) (e 0))
    {ω₁ : detLine K (D.X 1)}
    (hω₁ : (ω₁ : ExteriorAlgebra K (D.X 1)) = ExteriorAlgebra.ιMulti K (n 1) (e 1))
    {ξ₁ : Dual K (detLine K (D.X 1))} (hξ₁ : ξ₁ ω₁ = 1) {η₀ : detLine K (D.homology 0)}
    (hη₀ : (η₀ : ExteriorAlgebra K (D.homology 0)) = ExteriorAlgebra.ιMulti K (m 0) (h' 0))
    {η₁ : detLine K (D.homology 1)}
    (hη₁ : (η₁ : ExteriorAlgebra K (D.homology 1)) = ExteriorAlgebra.ιMulti K (m 1) (h' 1))
    {ξ : Dual K (detLine K (D.homology 1))} (hξ : ξ η₁ = 1) :
    D.parityDetLineEquiv (ω₀ ⊗ₜ ξ₁) =
      ((-1) ^ ((finrank K (LinearMap.range (C.d 0 1).hom) +
        finrank K (LinearMap.range (C.d 1 0).hom)) * (m 0 + m 1)) *
        (C.parityTorsionWithHomology c h)⁻¹) • (η₀ ⊗ₜ ξ) := by
  rw [parityDetLineEquiv_tmul_eq_parityTorsionWithHomology_smul e h' hω₀ hω₁ hξ₁ hη₀ hη₁ hξ,
    parityTorsionWithHomology_eq_of_toMatrix_eq_transpose h₀₁ h₁₀ h h' z hz z' hz' hzz']

end Dual

end HomologicalComplex
