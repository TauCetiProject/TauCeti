/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.StrongUnitary.Basic
public import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.UnitaryAntiunitary.Topology

/-!
# The unitary–antiunitary group of a Hilbert space as a Polish group

For a complex Hilbert space `H`, the unitary–antiunitary group `UA(H)`
(`TauCeti.unitaryAntiunitary H`) carries the strong operator topology. This file compares it with
the strong unitary group `U(H)_s` (`TauCeti.StrongUnitary ℂ H`) and proves that it is Polish when
`H` is separable.

The inclusion `U(H)_s → UA(H)` of the unitary operators is a homomorphism onto the even part, the
kernel of the grade, which is clopen; and both groups carry the topology of pointwise convergence.
Hence the inclusion is an open and closed embedding: `UA(H)` is topologically the union of two
open copies of `U(H)_s`, the even elements and, if `H ≠ 0`, the odd ones.

Forgetting the complex structure, `UA(H)` is a subgroup of the real-linear isometric
equivalences of `H`, that is of the strong unitary group of the underlying real Hilbert space
`H_ℝ`. In that group it is closed, being cut out by complex linearity or conjugate linearity,
both closed conditions under pointwise convergence. Since `U(H_ℝ)_s` is Polish for separable `H`,
so is `UA(H)`.

## Main definitions

* `TauCeti.unitaryAntiunitary.ofStrongUnitary`: the inclusion `U(H)_s →* UA(H)`.

## Main statements

* `TauCeti.unitaryAntiunitary.range_ofStrongUnitary`: its range is the even part.
* `TauCeti.unitaryAntiunitary.isOpenEmbedding_ofStrongUnitary`,
  `TauCeti.unitaryAntiunitary.isClosedEmbedding_ofStrongUnitary`: it is an open and closed
  embedding.
* The instance `PolishSpace (TauCeti.unitaryAntiunitary H)` for separable `H`.

## References

* D. S. Freed, *On Wigner's theorem*, Geometry & Topology Monographs 18 (2012), 83–89.
-/

public section

noncomputable section

open Topology
open scoped ComplexConjugate

namespace TauCeti

namespace unitaryAntiunitary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (H) in
/-- The inclusion of the strong unitary group `U(H)_s` into `UA(H)` as its even part. -/
def ofStrongUnitary : StrongUnitary ℂ H →* unitaryAntiunitary H :=
  (ofLinearIsometryEquiv H).comp StrongUnitary.linearIsometryEquiv.toMonoidHom

@[simp]
theorem ofStrongUnitary_apply (u : StrongUnitary ℂ H) (x : H) :
    (ofStrongUnitary H u : H ≃ₗᵢ[ℝ] H) x = u x := by
  simp [ofStrongUnitary]

/-- The image of `U(H)_s` in `UA(H)` is the even part. -/
theorem range_ofStrongUnitary : (ofStrongUnitary H).range = (grade H).ker := by
  rw [← range_ofLinearIsometryEquiv]
  ext g
  simp only [MonoidHom.mem_range, ofStrongUnitary, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom]
  exact (StrongUnitary.linearIsometryEquiv.surjective.exists
    (p := (ofLinearIsometryEquiv H · = g))).symm

/-- The strong topology on `U(H)_s` is the subspace topology induced from `UA(H)`. -/
theorem isEmbedding_ofStrongUnitary : IsEmbedding (ofStrongUnitary H) := by
  refine (isEmbedding_coe.of_comp_iff).1 ?_
  convert StrongUnitary.isEmbedding_coe (𝕜 := ℂ) (H := H) using 1
  ext u x
  exact ofStrongUnitary_apply u x

/-- The inclusion `U(H)_s → UA(H)` is an open embedding onto the even part. -/
theorem isOpenEmbedding_ofStrongUnitary : IsOpenEmbedding (ofStrongUnitary H) :=
  ⟨isEmbedding_ofStrongUnitary, by
    rw [← MonoidHom.coe_range, range_ofStrongUnitary]
    exact isClopen_ker_grade.isOpen⟩

/-- The inclusion `U(H)_s → UA(H)` is a closed embedding onto the even part. -/
theorem isClosedEmbedding_ofStrongUnitary : IsClosedEmbedding (ofStrongUnitary H) :=
  ⟨isEmbedding_ofStrongUnitary, by
    rw [← MonoidHom.coe_range, range_ofStrongUnitary]
    exact isClopen_ker_grade.isClosed⟩

/-- For a separable complex Hilbert space `H`, the unitary–antiunitary group `UA(H)` is Polish. -/
instance [TopologicalSpace.SeparableSpace H] : PolishSpace (unitaryAntiunitary H) := by
  -- Embed `UA(H)` in the strong unitary group of the underlying real Hilbert space.
  let _ : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let ι : unitaryAntiunitary H → StrongUnitary ℝ H :=
    fun g ↦ StrongUnitary.linearIsometryEquiv.symm (g : H ≃ₗᵢ[ℝ] H)
  have hι : IsEmbedding ι := by
    refine (StrongUnitary.isEmbedding_coe.of_comp_iff).1 ?_
    convert isEmbedding_coe (H := H) using 1
    ext g x
    exact StrongUnitary.linearIsometryEquiv_symm_apply _ x
  refine IsClosedEmbedding.polishSpace ⟨hι, ?_⟩
  have hrange : Set.range ι = {u : StrongUnitary ℝ H | (∀ (c : ℂ) (x : H), u (c • x) = c • u x) ∨
      ∀ (c : ℂ) (x : H), u (c • x) = conj c • u x} := by
    refine Set.Subset.antisymm ?_ fun u hu ↦ ?_
    · rintro _ ⟨g, rfl⟩
      simpa [ι] using mem_unitaryAntiunitary_iff.1 g.property
    · exact ⟨⟨StrongUnitary.linearIsometryEquiv u,
        mem_unitaryAntiunitary_iff.2 (by simpa using hu)⟩, by simp [ι]⟩
  rw [hrange, Set.ofPred_or]
  exact .union
    ((isClosed_setOfPred_map_smul H H id).preimage StrongUnitary.isEmbedding_coe.continuous)
    ((isClosed_setOfPred_map_smul H H conj).preimage StrongUnitary.isEmbedding_coe.continuous)

end unitaryAntiunitary

end TauCeti
