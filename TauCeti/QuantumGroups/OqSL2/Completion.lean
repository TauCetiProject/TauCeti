/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.OqSL2.UniversalSeminorm
public import TauCeti.Algebra.HopfAlgebra.Integral.Universal.Completion
import TauCeti.Algebra.Coalgebra.Comodule.Unitary.Coefficients
import TauCeti.QuantumGroups.OqSL2.FundamentalComodule
import Mathlib.Topology.Algebra.StarSubalgebra

/-!
# The compact matrix quantum group SU_q(2)

For a nonzero real parameter, the fundamental coefficients generate the Hopf star core
and their tensor products give a spanning family of unitary coefficients. The resulting
compact-type Haar functional makes the universal C*-seminorm faithful.

The universal completion has the presentation by two generators whose fundamental matrix
is unitary. Its coproduct is coassociative, has the matrix coproduct formula, and satisfies
both norm-dense cancellation laws. The entries of the fundamental matrix generate the
completion as a C*-algebra, and the entrywise star of this matrix is invertible.

## References

* T. Timmermann, *An Invitation to Quantum Groups and Duality*, Chapter 6, §2.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*,
  Theorem 1.6.6, for compact type from generation by unitary coefficients.
-/

public noncomputable section

open scoped TensorProduct
open TauCeti.CStarAlgebra TauCeti.CStarAlgebra.UniversalCompletion

namespace TauCeti

namespace OqSL2

variable (q : ℂ) [Fact (IsSelfAdjoint q)] [Fact (q ≠ 0)]

/-- The algebraic core of SU_q(2) is spanned by its finite unitary coefficients. -/
theorem span_unitaryCoefficientSet_eq_top :
    Submodule.span ℂ (unitaryCoefficientSet (OqSL2 q)) = ⊤ := by
  apply span_unitaryCoefficientSet_eq_top_of_adjoin_eq_top _ (adjoin_range_generator q)
  rintro _ ⟨g, rfl⟩
  let _ := fundamentalComodule q
  let b := Pi.basisFun ℂ (Fin 2)
  have hb : Comodule.coefficientMatrix (C := OqSL2 q) b ∈ unitary _ := by
    rw [coefficientMatrix_fundamentalComodule q]
    exact fundamentalMatrix_mem_unitary q
  have h := b.coefficientMatrix_mem_unitaryCoefficientSet hb g.row g.col
  dsimp only [b] at h
  rwa [coefficientMatrix_fundamentalComodule q, fundamentalMatrix_row_col] at h

/-- The algebraic core of SU_q(2) admits a normalized positive Haar functional. -/
theorem nonempty_algebraicHaar : Nonempty (AlgebraicHaar (OqSL2 q)) :=
  compactType_iff.mpr (span_unitaryCoefficientSet_eq_top q)

end OqSL2

/-- The universal C*-algebra of the compact real form of `OqSL2 q`, for nonzero real `q`. -/
abbrev SUq2 (q : ℂ) [Fact (IsSelfAdjoint q)] [Fact (q ≠ 0)] :=
  UniversalCompletion (OqSL2.bddAbove_representationSeminorms q)

namespace OqSL2

variable (q : ℂ) [Fact (IsSelfAdjoint q)] [Fact (q ≠ 0)]

/-- The canonical star algebra map from the coordinate Hopf star algebra into SU_q(2). -/
abbrev toSUq2 : OqSL2 q →⋆ₐ[ℂ] SUq2 q :=
  UniversalCompletion.of (bddAbove_representationSeminorms q)

/-- The completion contains a faithful copy of the coordinate algebra. -/
theorem toSUq2_injective : Function.Injective (toSUq2 q) := by
  obtain ⟨h⟩ := nonempty_algebraicHaar q
  exact h.universalCompletionOf_injective

/-- The coordinate algebra is norm dense in the universal completion. -/
theorem denseRange_toSUq2 : DenseRange (toSUq2 q) :=
  denseRange_of _

end OqSL2

namespace SUq2

variable (q : ℂ) [Fact (IsSelfAdjoint q)] [Fact (q ≠ 0)]

local notation "ι" => OqSL2.toSUq2 q

/-- The upper-left generator in the fundamental matrix. -/
abbrev a : SUq2 q := ι (OqSL2.a q)

/-- The lower-left generator in the fundamental matrix. -/
abbrev c : SUq2 q := ι (OqSL2.c q)

/-- The fundamental matrix in the universal C*-algebra, obtained from the coordinate core. -/
def fundamentalMatrix : Matrix (Fin 2) (Fin 2) (SUq2 q) :=
  (OqSL2.fundamentalMatrix q).map ι

/-- Each coefficient of the completed fundamental matrix is the image of the core coefficient. -/
theorem fundamentalMatrix_apply (i j : Fin 2) :
    fundamentalMatrix q i j = ι (OqSL2.fundamentalMatrix q i j) := (rfl)

/-- The fundamental matrix expressed using the two star algebra generators. -/
theorem fundamentalMatrix_eq :
    fundamentalMatrix q = !![a q, -q • star (c q); c q, star (a q)] := by
  rw [fundamentalMatrix, OqSL2.fundamentalMatrix_eq]
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_smul, map_star, and_self]

/-- The fundamental matrix of SU_q(2) is unitary. -/
theorem fundamentalMatrix_mem_unitary :
    fundamentalMatrix q ∈ unitary (Matrix (Fin 2) (Fin 2) (SUq2 q)) := by
  rw [fundamentalMatrix_eq]
  exact (OqSL2.isSUq2Pair_iff_mem_unitary (Fact.out : IsSelfAdjoint q) _ _).mp
    ((OqSL2.isSUq2Pair_a_c q).map ι)

/-- The entrywise star of the fundamental matrix is invertible. -/
theorem isUnit_fundamentalMatrix_map_star : IsUnit ((fundamentalMatrix q).map star) := by
  let _ := OqSL2.fundamentalComodule q
  let b := Pi.basisFun ℂ (Fin 2)
  have hb : Comodule.coefficientMatrix (C := OqSL2 q) b ∈ unitary _ := by
    rw [OqSL2.coefficientMatrix_fundamentalComodule q]
    exact OqSL2.fundamentalMatrix_mem_unitary q
  have h := b.isUnit_map_star_coefficientMatrix hb
  rw [OqSL2.coefficientMatrix_fundamentalComodule q] at h
  have himage := h.map ((ι).toAlgHom.toRingHom.mapMatrix (m := Fin 2))
  rw [RingHom.mapMatrix_apply] at himage
  convert himage using 1
  ext i j
  rw [Matrix.map_apply, Matrix.map_apply, fundamentalMatrix_apply, Matrix.map_apply]
  exact (map_star ι _).symm

/-- The fundamental coefficients generate SU_q(2) as a C*-algebra. -/
theorem topologicalClosure_adjoin_fundamentalMatrix :
    (StarAlgebra.adjoin ℂ (Set.range fun ij : Fin 2 × Fin 2 ↦
      fundamentalMatrix q ij.1 ij.2)).topologicalClosure = ⊤ := by
  let s := Set.range fun ij : Fin 2 × Fin 2 ↦ fundamentalMatrix q ij.1 ij.2
  have hgen : ι '' Set.range (OqSL2.generator q) ⊆ s := by
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨(g.row, g.col), by simp [fundamentalMatrix_apply]⟩
  have hle : (ι).toAlgHom.range ≤ (StarAlgebra.adjoin ℂ s).toSubalgebra := by
    rw [← Algebra.map_top, ← OqSL2.adjoin_range_generator q, ← Algebra.adjoin_image]
    exact Algebra.adjoin_le fun _ hx ↦ StarAlgebra.subset_adjoin ℂ s (hgen hx)
  apply top_unique
  intro x _
  rw [← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe]
  exact closure_mono (fun _ hx ↦ hle hx) (OqSL2.denseRange_toSUq2 q x)

/-- Star homomorphisms from SU_q(2) to a unital C*-algebra are classified by pairs
satisfying the five defining relations. -/
def homEquiv {B : Type*} [CStarAlgebra B] :
    (SUq2 q →⋆ₐ[ℂ] B) ≃ {p : B × B // OqSL2.IsSUq2Pair q p.1 p.2} :=
  (UniversalCompletion.homEquiv _).trans OqSL2.starLiftEquiv

/-- The universal property evaluates a homomorphism on the two generators. -/
@[simp]
theorem homEquiv_apply {B : Type*} [CStarAlgebra B] (f : SUq2 q →⋆ₐ[ℂ] B) :
    ((homEquiv q f).val : B × B) = (f (a q), f (c q)) := by
  simp [homEquiv]

/-- The map attached to a pair restricts to the algebraic presentation map. -/
@[simp]
theorem homEquiv_symm_apply_toSUq2 {B : Type*} [CStarAlgebra B]
    (p : {p : B × B // OqSL2.IsSUq2Pair q p.1 p.2}) (x : OqSL2 q) :
    (homEquiv q).symm p (ι x) = OqSL2.starLift p.property x := by
  simp [homEquiv]

open MinTensorProduct CStarTensorProduct

/-- The coproduct of SU_q(2), valued in the minimal C*-tensor square. -/
def comul : SUq2 q →⋆ₐ[ℂ] MinTensorProduct (SUq2 q) (SUq2 q) :=
  universalComul (OqSL2.bddAbove_representationSeminorms q)

/-- The coproduct restricts to the algebraic coproduct followed by the tensor of the inclusions. -/
@[simp]
theorem comul_toSUq2 (x : OqSL2 q) : comul q (ι x) = tensorMap ι ι (Coalgebra.comul x) :=
  universalComul_of _ _

local notation "N" => minCStarTensorNorm (SUq2 q) (SUq2 q)

/-- The coproduct of a fundamental coefficient is the corresponding matrix product of the
two tensor legs of the fundamental matrix. -/
theorem comul_fundamentalMatrix (i j : Fin 2) :
    comul q (fundamentalMatrix q i j) =
      ∑ k, CStarTensorProduct.of N (fundamentalMatrix q i k ⊗ₜ[ℂ] fundamentalMatrix q k j) := by
  simp only [fundamentalMatrix_apply, comul_toSUq2, OqSL2.comul_fundamentalMatrix,
    map_sum, tensorMap_tmul]

/-- The coproduct sends the upper-left generator to `a ⊗ a - q c* ⊗ c`. -/
theorem comul_a :
    comul q (a q) =
      CStarTensorProduct.of N (a q ⊗ₜ[ℂ] a q) -
        CStarTensorProduct.of N ((q • star (c q)) ⊗ₜ[ℂ] c q) := by
  simp only [a, c, comul_toSUq2, OqSL2.comul_a_eq_star, map_sub, tensorMap_tmul,
    map_smul, map_star]

/-- The coproduct sends the lower-left generator to `c ⊗ a + a* ⊗ c`. -/
theorem comul_c :
    comul q (c q) =
      CStarTensorProduct.of N (c q ⊗ₜ[ℂ] a q) +
        CStarTensorProduct.of N (star (a q) ⊗ₜ[ℂ] c q) := by
  simp only [a, c, comul_toSUq2, OqSL2.comul_c_eq_star, map_add, tensorMap_tmul, map_star]

/-- The coproduct is coassociative for the minimal C*-tensor associator. -/
theorem comul_coassoc (x : SUq2 q) :
    assoc (SUq2 q) (SUq2 q) (SUq2 q)
      (mapStarAlgHom (comul q) (StarAlgHom.id ℂ (SUq2 q)) (comul q x)) =
      mapStarAlgHom (StarAlgHom.id ℂ (SUq2 q)) (comul q) (comul q x) :=
  universalComul_coassoc _ x

/-- The linear span of the coproduct times the right tensor leg is norm dense. -/
theorem dense_span_comul_mul_includeRight :
    Dense (Submodule.span ℂ {z | ∃ x y, comul q x * includeRight N y = z} :
      Set (MinTensorProduct (SUq2 q) (SUq2 q))) :=
  dense_span_universalComul_mul_includeRight _

/-- The linear span of the coproduct times the left tensor leg is norm dense. -/
theorem dense_span_comul_mul_includeLeft :
    Dense (Submodule.span ℂ {z | ∃ x y, comul q x * includeLeft N y = z} :
      Set (MinTensorProduct (SUq2 q) (SUq2 q))) :=
  dense_span_universalComul_mul_includeLeft _

/-- The counit of the core gives a unital character of the completion, so SU_q(2) is nonzero. -/
instance : Nontrivial (SUq2 q) :=
  (universalCounit (OqSL2.bddAbove_representationSeminorms q)).toAlgHom.toRingHom.domain_nontrivial

end SUq2

end TauCeti
