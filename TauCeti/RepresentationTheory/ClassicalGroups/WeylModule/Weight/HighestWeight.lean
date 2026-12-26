/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rational
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.HighestWeight
import TauCeti.RepresentationTheory.Subrepresentation.PolynomialFamily

/-!
# The highest weight determines a Weyl module

Over a field `k` that is a `ℚ`-algebra, the rational Weyl module `V_λ = det ^ λₙ ⊗ 𝕊^μ(kⁿ)` of a
dominant weight `λ` of `GL n k` has `λ` as its **highest weight** in the dominance order: `λ` is a
weight of `V_λ`, and every weight `a` of `V_λ` satisfies

`∑_{j < m} a j ≤ ∑_{j < m} λ j` for every bound `m`.

The weights of a representation are an isomorphism invariant
(`Representation.Equiv.weightSpace_eq_bot_iff`), and the dominance order is antisymmetric, so a
representation has at most one weight that occurs and dominates all of its weights. Hence
**distinct dominant weights give non-isomorphic rational Weyl modules**: `V_λ ≅ V_λ'` exactly when
`λ = λ'`. In the same way, when `μ` has at most `n` rows, the Weyl module `𝕊^ν(kⁿ)` of a Young
diagram `ν` is isomorphic to `𝕊^μ(kⁿ)` exactly when `ν = μ`; the row bound is needed, since every
diagram with more than `n` rows has the zero Weyl module.

Together with the irreducibility of `V_λ` (`TauCeti.isIrreducible_rationalWeylRep`), this says
that `λ ↦ V_λ` is an injective map from the dominant weights of `GL n` to the isomorphism classes
of irreducible representations, `TauCeti.SimpleFDRepClasses k (GL n k)`
(`TauCeti.rationalWeylFDRepClass_injective`): half of the theorem of the highest weight for
`GL n`. The other half, that every irreducible rational representation is some `V_λ`, is
`TauCeti.IsRationalRep.exists_nonempty_equiv_rationalWeylRep` in
`TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Classification`.

## Main results

* `TauCeti.eq_of_forall_sum_filter_lt_le`: the dominance order on integer vectors is
  antisymmetric.
* `Representation.Equiv.eq_of_forall_sum_filter_lt_le`: a weight that occurs in a representation
  and dominates all of its weights is an isomorphism invariant.
* `TauCeti.weightSpace_rationalWeylRep_self_ne_bot` and
  `TauCeti.sum_le_sum_of_weightSpace_rationalWeylRep_ne_bot`: **`λ` is the highest weight of the
  rational Weyl module of `λ`.**
* `TauCeti.rationalWeylRep_apply_transvectionUnit_eq_self`: over a field `k` that is a
  `ℚ`-algebra, the vectors of weight `λ` in `V_λ` are fixed by every transvection `xᵢⱼ(c)` with
  `i < j`, so they are highest weight vectors;
  `TauCeti.weylRepOfShape_apply_transvectionUnit_eq_self` is the same for the vectors of weight `μ`
  in the Weyl module `𝕊^μ(kⁿ)` of a Young diagram `μ`.
* `TauCeti.nonempty_equiv_rationalWeylRep_iff` and `TauCeti.nonempty_iso_rationalWeylFDRep_iff`:
  **rational Weyl modules of distinct dominant weights are not isomorphic.**
* `TauCeti.rationalWeylFDRepClass` and `TauCeti.rationalWeylFDRepClass_injective`: the
  isomorphism class of `V_λ` as a simple object, and **`λ ↦ V_λ` is injective on the isomorphism
  classes of irreducible representations.**
* `TauCeti.finrank_hom_rationalWeylFDRep`: over an algebraically closed field of characteristic
  zero, `Hom(V_γ, V_σ)` has dimension `1` when `γ = σ` and `0` otherwise.
* `TauCeti.nonempty_equiv_weylRepOfShape_iff` and `TauCeti.nonempty_iso_weylFDRepOfShape_iff`:
  a Young diagram with at most `n` rows is recovered from its Weyl module.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), Lecture 15, where the
  Weyl modules are identified as the irreducible representations of `GL n` with given highest
  weight, and their determinant twists as the rational ones.
-/

public section

open Matrix CategoryTheory

universe u

namespace TauCeti

variable {n : ℕ}

/-! ## The highest weight of a rational Weyl module -/

/-- Removing the determinant shift `λₙ` from a dominant weight `λ` leaves the weight of its
polynomial part. -/
private theorem sub_detShift_eq_weightOfShape (l : DominantWeight n) :
    l.val - (fun _ ↦ l.detShift) = (weightOfShape n l.detShiftShape).val := by
  funext i
  rw [Pi.sub_apply, weightOfShape_apply, ← l.natCast_rowLen_detShiftShape_add_detShift i,
    add_sub_cancel_right]

/-- **A dominant weight is a weight of its own rational Weyl module**: the twist by `det ^ λₙ`
moves the highest weight of the Weyl module of the polynomial part of `λ` back to `λ`. -/
theorem weightSpace_rationalWeylRep_self_ne_bot (k : Type u) [CommRing k] [Algebra ℚ k]
    [Nontrivial k] (l : DominantWeight n) :
    weightSpace (W := ↥(weylModuleOfShape k n l.detShiftShape).toSubmodule)
      (rationalWeylRep k n l) l.val ≠ ⊥ := by
  rw [weightSpace_rationalWeylRep, sub_detShift_eq_weightOfShape]
  exact weightSpace_weylRepOfShape_weightOfShape_ne_bot l.colLen_zero_detShiftShape_le

/-- **Every weight of the rational Weyl module of `λ` is dominated by `λ`**: the weights are those
of the Weyl module of the polynomial part of `λ`, which are dominated by its shape, translated by
the constant `λₙ`. -/
theorem sum_le_sum_of_weightSpace_rationalWeylRep_ne_bot {k : Type u} [Field k] [Algebra ℚ k]
    {l : DominantWeight n} {a : Fin n → ℤ}
    (ha : weightSpace (W := ↥(weylModuleOfShape k n l.detShiftShape).toSubmodule)
      (rationalWeylRep k n l) a ≠ ⊥) (m : ℕ) :
    ∑ j ∈ Finset.univ.filter fun j : Fin n => (j : ℕ) < m, a j ≤
      ∑ j ∈ Finset.univ.filter fun j : Fin n => (j : ℕ) < m, l.val j := by
  rw [weightSpace_rationalWeylRep] at ha
  have h := sum_le_sum_weightOfShape_of_weightSpace_weylRepOfShape_ne_bot ha m
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, weightOfShape_apply] at h
  have hl (j : Fin n) : (l.detShiftShape.rowLen j : ℤ) = l.val j - l.detShift := by
    rw [← l.natCast_rowLen_detShiftShape_add_detShift j, add_sub_cancel_right]
  simp only [hl, Finset.sum_sub_distrib] at h
  linarith

/-- **The vectors of weight `μ` in the Weyl module `𝕊^μ(kⁿ)` are highest weight vectors**: over
a field `k` that is a `ℚ`-algebra, every transvection `xᵢⱼ(c)` with `i < j` fixes each vector of
the weight of the shape `μ`. -/
theorem weylRepOfShape_apply_transvectionUnit_eq_self {k : Type u} [Field k] [Algebra ℚ k]
    (μ : YoungDiagram) {i j : Fin n} (hij : i < j) {v : (weylModuleOfShape k n μ).toSubmodule}
    (hv : v ∈ weightSpace (weylRepOfShape k n μ) (weightOfShape n μ).val) (c : k) :
    weylRepOfShape k n μ (transvectionUnit hij.ne c) v = v := by
  -- The action of `xᵢⱼ(c)` on the tensor power is polynomial in `c`, so its coefficients carry a
  -- vector of weight `μ` to weights above `μ`, which do not occur.
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ k).injective
  have : Infinite k := CharZero.infinite k
  obtain ⟨D, A, hA⟩ := exists_forall_tensorPowerRep_transvectionUnit_eq_sum_smul
    (k := k) (d := μ.card) hij.ne
  obtain ⟨A', hA'⟩ :=
    (weylModuleOfShape k n μ).exists_forall_toRepresentation_eq_sum_smul hA
  exact apply_transvectionUnit_eq_self_of_forall_transvectionUnit_eq_sum_smul hij.ne hA' hv
    (fun _ hm ↦ weightSpace_add_nsmul_single_sub_single_eq_bot_of_forall_sum_le
      (fun _ ha ↦ sum_le_sum_weightOfShape_of_weightSpace_weylRepOfShape_ne_bot ha) hij hm) c

/-- **The vectors of weight `λ` in the rational Weyl module `V_λ` are highest weight vectors**:
over a field `k` that is a `ℚ`-algebra, every transvection `xᵢⱼ(c)` with `i < j` fixes each vector
of weight `λ`. -/
theorem rationalWeylRep_apply_transvectionUnit_eq_self {k : Type u} [Field k] [Algebra ℚ k]
    (l : DominantWeight n) {i j : Fin n} (hij : i < j)
    {v : (weylModuleOfShape k n l.detShiftShape).toSubmodule}
    (hv : v ∈ weightSpace (rationalWeylRep k n l) l.val) (c : k) :
    rationalWeylRep k n l (transvectionUnit hij.ne c) v = v := by
  rw [weightSpace_rationalWeylRep, sub_detShift_eq_weightOfShape] at hv
  rw [rationalWeylRep_apply, det_transvectionUnit, _root_.one_zpow, Units.val_one, one_smul,
    weylRepOfShape_apply_transvectionUnit_eq_self _ hij hv]

section Field

variable (k : Type u) [Field k] [Algebra ℚ k]

/-! ## Distinct highest weights give non-isomorphic Weyl modules -/

/-- **Rational Weyl modules of distinct dominant weights are not isomorphic**: the dominant weight
is recovered from the representation as its highest weight. -/
theorem nonempty_equiv_rationalWeylRep_iff {l l' : DominantWeight n} :
    Nonempty ((rationalWeylRep k n l).Equiv (rationalWeylRep k n l')) ↔ l = l' := by
  refine ⟨fun ⟨e⟩ => Subtype.ext ?_, fun h => h ▸ ⟨.refl _⟩⟩
  exact e.eq_of_forall_sum_filter_lt_le (weightSpace_rationalWeylRep_self_ne_bot k l)
    (fun _ ha => sum_le_sum_of_weightSpace_rationalWeylRep_ne_bot ha)
    (weightSpace_rationalWeylRep_self_ne_bot k l')
    (fun _ ha => sum_le_sum_of_weightSpace_rationalWeylRep_ne_bot ha)

/-- **The rational Weyl modules of distinct dominant weights are non-isomorphic objects of
`FDRep`.** -/
theorem nonempty_iso_rationalWeylFDRep_iff {l l' : DominantWeight n} :
    Nonempty (rationalWeylFDRep k n l ≅ rationalWeylFDRep k n l') ↔ l = l' := by
  refine ⟨fun ⟨i⟩ => (nonempty_equiv_rationalWeylRep_iff k).mp ⟨FDRep.isoToEquiv i⟩,
    fun h => h ▸ ⟨Iso.refl _⟩⟩

/-- **A Young diagram with at most `n` rows is recovered from its Weyl module**: a Weyl module
isomorphic to that of `μ` is the Weyl module of `μ` itself. The Weyl module of `μ` is nonzero, so
the other diagram has at most `n` rows as well, and the shape is then read off as the highest
weight. Without the row bound the statement fails, since all diagrams with more than `n` rows have
the zero Weyl module. -/
theorem nonempty_equiv_weylRepOfShape_iff {μ ν : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    Nonempty ((weylRepOfShape k n μ).Equiv (weylRepOfShape k n ν)) ↔ μ = ν := by
  refine ⟨fun ⟨e⟩ => ?_, fun h => h ▸ ⟨.refl _⟩⟩
  have hν : ν.colLen 0 ≤ n := by
    have := nontrivial_weylModuleOfShape k n μ hμ
    have : Nontrivial (weylModuleOfShape k n ν).toSubmodule :=
      e.toLinearEquiv.symm.toEquiv.nontrivial
    refine not_lt.mp fun hn => Submodule.nontrivial_iff_ne_bot.mp this ?_
    rw [(weylModuleOfShape_eq_bot_iff k n ν).mpr hn, Subrepresentation.toSubmodule_bot]
  have h := e.eq_of_forall_sum_filter_lt_le
    (weightSpace_weylRepOfShape_weightOfShape_ne_bot hμ)
    (fun _ ha => sum_le_sum_weightOfShape_of_weightSpace_weylRepOfShape_ne_bot ha)
    (weightSpace_weylRepOfShape_weightOfShape_ne_bot hν)
    (fun _ ha => sum_le_sum_weightOfShape_of_weightSpace_weylRepOfShape_ne_bot ha)
  rw [← shape_weightOfShape hμ, ← shape_weightOfShape hν, Subtype.ext h]

/-- **A Young diagram with at most `n` rows is recovered from its Weyl module as an object of
`FDRep`.** -/
theorem nonempty_iso_weylFDRepOfShape_iff {μ ν : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    Nonempty (weylFDRepOfShape k n μ ≅ weylFDRepOfShape k n ν) ↔ μ = ν := by
  refine ⟨fun ⟨i⟩ => (nonempty_equiv_weylRepOfShape_iff k hμ).mp ⟨FDRep.isoToEquiv i⟩,
    fun h => h ▸ ⟨Iso.refl _⟩⟩

end Field

/-! ## The isomorphism class of a rational Weyl module -/

section Classes

variable (k : Type u) [Field k] [CharZero k]

/-- **The isomorphism class of the rational Weyl module `V_λ` as a simple object of
`FDRep k (GL n k)`**, in parallel with `TauCeti.spechtModuleFDRepClass`. Naming the class needs
`V_λ` to be simple, so the hypotheses are those of `TauCeti.isIrreducible_rationalWeylRep`:
characteristic zero rather than a bare `ℚ`-algebra structure. -/
noncomputable def rationalWeylFDRepClass (l : DominantWeight n) :
    SimpleFDRepClasses k (GL (Fin n) k) :=
  SimpleFDRepClasses.mk (rationalWeylFDRep k n l)

@[simp]
theorem rationalWeylFDRepClass_def (l : DominantWeight n) :
    rationalWeylFDRepClass k l = SimpleFDRepClasses.mk (rationalWeylFDRep k n l) :=
  (rfl)

/-- **`λ ↦ V_λ` is injective on isomorphism classes**: distinct dominant weights of `GL n` name
distinct isomorphism classes of irreducible rational representations. This is the injectivity half
of the highest-weight classification; that every irreducible rational representation is some
`V_λ` is `TauCeti.IsRationalRep.exists_nonempty_equiv_rationalWeylRep`. -/
theorem rationalWeylFDRepClass_injective :
    Function.Injective (rationalWeylFDRepClass k (n := n)) := fun _ _ hl => by
  rw [rationalWeylFDRepClass_def, rationalWeylFDRepClass_def,
    SimpleFDRepClasses.mk_eq_mk_iff] at hl
  exact (nonempty_iso_rationalWeylFDRep_iff k).mp hl

/-- **Schur's lemma on rational Weyl modules**: over an algebraically closed characteristic-zero
field, `Hom(V_γ, V_σ)` in `FDRep k (GL n k)` has dimension `1` if `γ = σ` and `0` otherwise. -/
theorem finrank_hom_rationalWeylFDRep [IsAlgClosed k] (γ σ : DominantWeight n) :
    Module.finrank k (rationalWeylFDRep k n γ ⟶ rationalWeylFDRep k n σ) =
      if γ = σ then 1 else 0 := by
  classical
  rw [FDRep.finrank_hom_simple_simple, if_congr (nonempty_iso_rationalWeylFDRep_iff k) rfl rfl]

end Classes

end TauCeti
