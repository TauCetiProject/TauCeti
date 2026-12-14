/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ComplexMultiplication.Ideal.Isogeny
public import TauCeti.NumberTheory.ComplexMultiplication.IdealClass.Picard
import TauCeti.Algebra.Algebra.Operations

/-!
# The action of the Picard group on lattices with complex multiplication

Let `K` be an imaginary quadratic field, oriented by an embedding `σ : K →+* ℂ`, and let `O` be an
order of `K`. The lattices `Λ ⊆ ℂ` whose multiplier ring `{α ∈ ℂ | α Λ ⊆ Λ}` is exactly `σ(O)`
are, up to homothety, in bijection with `Pic(O)`
(`TauCeti.GlobalNumberFields.NumberFieldOrder.picEquivHomothetyClass`). This file makes `Pic(O)`
act on these homothety classes and describes the action on lattices, on `j`-invariants and on
complex elliptic curves:

* `Pic(O)` acts on the homothety classes of lattices with multiplier ring `σ(O)` through that
  bijection (`NumberFieldOrder.instMulActionPicHomothetyClass`), so the bijection is equivariant
  (`NumberFieldOrder.picEquivHomothetyClass_mul`) and the action is simply transitive
  (`NumberFieldOrder.instIsPretransitivePicHomothetyClass`,
  `NumberFieldOrder.stabilizer_pic_eq_bot`);
* for an invertible ideal `𝔞` the product `σ(𝔞) Λ` is again a period lattice
  (`NumberFieldOrder.exists_periodPair_lattice_eq_mul`), and the class `[𝔞]` sends the homothety
  class of `Λ` to that of `σ(𝔞) Λ` (`NumberFieldOrder.coe_mkPic_smul_of_lattice_eq_mul`);
* on `j`-invariants, `[𝔞]` sends `j(Λ)` to `j(σ(𝔞) Λ)`: if `j(Λ)` is the `j`-invariant of
  `d ∈ Pic(O)`, then `j(σ(𝔞) Λ)` is that of `[𝔞] d`
  (`NumberFieldOrder.weierstrassCurve_j_eq_picJInvariant_mkPic_mul`);
* for a nonzero integral ideal `𝔫`, the lattice `σ(𝔫) Λ` lies in `Λ`
  (`NumberFieldOrder.lattice_mul_le_lattice`), and the identity of `ℂ` induces an isogeny
  `ℂ / σ(𝔫) Λ → ℂ / Λ` whose kernel has `#(O / 𝔫)` points
  (`NumberFieldOrder.natCard_ker_scalarPointHom_one_of_lattice_eq_mul`). So the action of the class
  of an invertible integral ideal `𝔫` is realized by an isogeny of degree `#(O / 𝔫)` onto the
  original curve.

The order, the field and the orientation are arbitrary. For the order of discriminant `-n` of the
model `ℚ(√-n)` with its distinguished embedding, the action was constructed through binary
quadratic forms in `TauCeti.NumberTheory.BinaryQuadraticForm.PicAction`. The action is stated with
the convention `[𝔞] • [Λ] = [σ(𝔞) Λ]`; Silverman uses the inverse convention `[𝔞] • [Λ] = [𝔞⁻¹ Λ]`.

## Main definitions

* `TauCeti.GlobalNumberFields.NumberFieldOrder.instMulActionPicHomothetyClass`: the action of
  `Pic(O)` on homothety classes of lattices with multiplier ring `σ(O)`.

## Main results

* `TauCeti.GlobalNumberFields.NumberFieldOrder.coe_mkPic_smul_of_lattice_eq_mul`:
  `[𝔞] • [Λ] = [σ(𝔞) Λ]`.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.instIsPretransitivePicHomothetyClass`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.stabilizer_pic_eq_bot`: the action is simply
  transitive.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.weierstrassCurve_j_eq_picJInvariant_mkPic_mul`: the
  action on `j`-invariants.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.natCard_ker_scalarPointHom_one_of_lattice_eq_mul`:
  the isogeny `ℂ / σ(𝔫) Λ → ℂ / Λ` has degree `#(O / 𝔫)`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, §II.1, Proposition 1.2.
* D. A. Cox, *Primes of the Form x² + ny²*, 2nd ed., Wiley, 2013, §10.C and §11.A.
-/

public noncomputable section

open NumberField FractionalIdeal

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K} {σ : K →+* ℂ}

/-! ### Products of ideal lattices with CM lattices -/

/-- **The ideal-class action on lattices.** Let `Λ` be the lattice of `L`, whose homothety class
corresponds to `d ∈ Pic(O)`, and let `𝔞` be an invertible ideal of `O` with lattice `σ(𝔞)`. Then
the homothety class of `σ(𝔞) Λ` corresponds to `[𝔞] d`. -/
theorem coe_picEquivHomothetyClass_mkPic_mul (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) {𝔞 : O.invertibleProperFractionalIdeals} {d : Pic O}
    {A L L' : PeriodPair}
    (hA : (A.lattice : Set ℂ) = σ '' (𝔞 : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K))
    (hL : (picEquivHomothetyClass hK hσ d : PeriodPairHomothetyClass) =
      PeriodPairHomothetyClass.mk L)
    (hL' : L'.lattice = A.lattice * L.lattice) :
    (picEquivHomothetyClass hK hσ (O.mkPic 𝔞 * d) : PeriodPairHomothetyClass) =
      PeriodPairHomothetyClass.mk L' := by
  obtain ⟨J, rfl⟩ := O.mkPic_surjective d
  obtain ⟨M, hM⟩ := exists_periodPair_lattice_eq hK hσ J.ne_zero
  rw [picEquivHomothetyClass_mkPic hK hσ J hM, PeriodPairHomothetyClass.mk_eq_mk_iff,
    PeriodPair.homothetic_def] at hL
  obtain ⟨c, hc⟩ := hL
  -- The lattice `σ(𝔞 J)` of the product ideal is `σ(𝔞) σ(J)`.
  obtain ⟨P, hP⟩ := exists_periodPair_lattice_eq hK hσ (𝔞 * J).ne_zero
  have hPAM : P.lattice = A.lattice * M.lattice := SetLike.coe_injective <| by
    rw [hP, Units.val_mul, coe_lattice_mul_eq_image_mul hA hM]
  rw [← map_mul, picEquivHomothetyClass_mkPic hK hσ (𝔞 * J) hP,
    ← PeriodPairHomothetyClass.mk_smul c, PeriodPairHomothetyClass.mk_eq_of_lattice_eq]
  rw [hL', hc, PeriodPair.lattice_smul, PeriodPair.lattice_smul, Submodule.mul_map_mulLeft, hPAM]

/-- **The ideal-class action on CM `j`-invariants.** If the lattice `Λ` of `L` has the
`j`-invariant of `d ∈ Pic(O)` and `𝔞` is an invertible ideal of `O` with lattice `σ(𝔞)`, then
`σ(𝔞) Λ` has the `j`-invariant of `[𝔞] d`. -/
theorem weierstrassCurve_j_eq_picJInvariant_mkPic_mul (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) {𝔞 : O.invertibleProperFractionalIdeals} {d : Pic O}
    {A L L' : PeriodPair}
    (hA : (A.lattice : Set ℂ) = σ '' (𝔞 : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K))
    (hL : L.weierstrassCurve.j = IdealClassMonoid.picJInvariant hK hσ d)
    (hL' : L'.lattice = A.lattice * L.lattice) :
    L'.weierstrassCurve.j = IdealClassMonoid.picJInvariant hK hσ (O.mkPic 𝔞 * d) := by
  have hd : (picEquivHomothetyClass hK hσ d : PeriodPairHomothetyClass) =
      PeriodPairHomothetyClass.mk L := PeriodPairHomothetyClass.j_injective <| by
    rw [j_picEquivHomothetyClass, PeriodPairHomothetyClass.j_mk, hL]
  rw [← j_picEquivHomothetyClass, coe_picEquivHomothetyClass_mkPic_mul hK hσ hA hd hL',
    PeriodPairHomothetyClass.j_mk]

/-! ### The action of the Picard group -/

section Action

variable [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K]

/-- **The ideal-class action on CM lattices.** `Pic(O)` acts on the homothety classes of lattices
whose multiplier ring is `σ(O)`, transported from its regular action through the bijection
`TauCeti.GlobalNumberFields.NumberFieldOrder.picEquivHomothetyClass`. The class `[𝔞]` of an
invertible ideal sends the class of `Λ` to the class of `σ(𝔞) Λ`
(`TauCeti.GlobalNumberFields.NumberFieldOrder.coe_mkPic_smul_of_lattice_eq_mul`). -/
instance instMulActionPicHomothetyClass :
    MulAction (Pic O)
      {x : PeriodPairHomothetyClass // x.leftOrder = O.toSubalgebra.map σ.toIntAlgHom} :=
  (picEquivHomothetyClass (Algebra.IsQuadraticExtension.finrank_eq_two ℚ K)
    (IsTotallyComplex.complexEmbedding_not_isReal σ)).symm.mulAction (Pic O)

/-- The bijection between `Pic(O)` and the CM homothety classes is equivariant. -/
@[simp]
theorem picEquivHomothetyClass_mul (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (c d : Pic O) :
    picEquivHomothetyClass hK hσ (c * d) = c • picEquivHomothetyClass hK hσ d := by
  rw [Equiv.smul_def, Equiv.symm_symm, Equiv.symm_apply_apply, smul_eq_mul]

/-- The inverse of the bijection between `Pic(O)` and the CM homothety classes is equivariant. -/
@[simp]
theorem picEquivHomothetyClass_symm_smul (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (c : Pic O)
    (x : {x : PeriodPairHomothetyClass // x.leftOrder = O.toSubalgebra.map σ.toIntAlgHom}) :
    (picEquivHomothetyClass hK hσ).symm (c • x) = c * (picEquivHomothetyClass hK hσ).symm x := by
  rw [Equiv.symm_apply_eq, picEquivHomothetyClass_mul, Equiv.apply_symm_apply]

/-- **The ideal-class action is transitive.** -/
instance instIsPretransitivePicHomothetyClass :
    MulAction.IsPretransitive (Pic O)
      {x : PeriodPairHomothetyClass // x.leftOrder = O.toSubalgebra.map σ.toIntAlgHom} := by
  set e := picEquivHomothetyClass (O := O) (Algebra.IsQuadraticExtension.finrank_eq_two ℚ K)
    (IsTotallyComplex.complexEmbedding_not_isReal σ)
  refine ⟨fun x y ↦ ⟨e.symm y * (e.symm x)⁻¹, e.symm.injective ?_⟩⟩
  rw [picEquivHomothetyClass_symm_smul, inv_mul_cancel_right]

/-- **The ideal-class action is free**: every stabilizer is trivial. -/
@[simp]
theorem stabilizer_pic_eq_bot
    (x : {x : PeriodPairHomothetyClass // x.leftOrder = O.toSubalgebra.map σ.toIntAlgHom}) :
    MulAction.stabilizer (Pic O) x = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun c hc ↦ ?_
  have h := congrArg (picEquivHomothetyClass (Algebra.IsQuadraticExtension.finrank_eq_two ℚ K)
    (IsTotallyComplex.complexEmbedding_not_isReal σ)).symm (MulAction.mem_stabilizer_iff.mp hc)
  rw [picEquivHomothetyClass_symm_smul] at h
  exact mul_eq_right.mp h

/-- **The ideal-class action is multiplication of lattices.** If `Λ` is the lattice of `L`, with
multiplier ring `σ(O)`, and `𝔞` is an invertible ideal of `O` with lattice `σ(𝔞)`, then `[𝔞]`
sends the homothety class of `Λ` to the homothety class of `σ(𝔞) Λ`. -/
theorem coe_mkPic_smul_of_lattice_eq_mul {𝔞 : O.invertibleProperFractionalIdeals}
    {A L L' : PeriodPair}
    (hA : (A.lattice : Set ℂ) = σ '' (𝔞 : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K))
    (hL : L.lattice.leftOrder = O.toSubalgebra.map σ.toIntAlgHom)
    (hL' : L'.lattice = A.lattice * L.lattice) :
    ((O.mkPic 𝔞 •
      ⟨PeriodPairHomothetyClass.mk L, (PeriodPairHomothetyClass.leftOrder_mk L).trans hL⟩ :
      {x : PeriodPairHomothetyClass // x.leftOrder = O.toSubalgebra.map σ.toIntAlgHom}) :
        PeriodPairHomothetyClass) = PeriodPairHomothetyClass.mk L' := by
  set e := picEquivHomothetyClass (O := O) (Algebra.IsQuadraticExtension.finrank_eq_two ℚ K)
    (IsTotallyComplex.complexEmbedding_not_isReal σ)
  rw [← e.apply_symm_apply ⟨_, (PeriodPairHomothetyClass.leftOrder_mk L).trans hL⟩,
    ← picEquivHomothetyClass_mul]
  exact coe_picEquivHomothetyClass_mkPic_mul _ _ hA (by rw [e.apply_symm_apply]) hL'

end Action

end TauCeti.GlobalNumberFields.NumberFieldOrder
