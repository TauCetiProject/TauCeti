/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
public import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.RepresentationTheory.Intertwining.Conj

/-!
# Reductive homomorphisms to the points of an affine group

Let `A` be a commutative Hopf algebra over a field `k` and let `G` be a subgroup of the group of
`k`-points `WithConv (A →ₐ[k] k)` of `Spec A`. A homomorphism `ρ : Γ →* G` is *reductive* if
`Ad ∘ ρ` is a semisimple representation of `Γ` over `k` on the Lie algebra of `Spec A`, where `Ad`
is `Derivation.adjointRepresentation k A k`.

The case `k = ℝ`, with `Spec A` reductive and `G` open in the real points, is the notion used for
representations of surface groups in real reductive groups.

Reductivity depends only on the image of `ρ` (`TauCeti.isReductiveRep_congr_range`), so it is
invariant under precomposition with surjections, in particular with automorphisms of `Γ`. It is
invariant under conjugation by `G`, so the reductive homomorphisms form a `ConjAct G`-stable subset
`TauCeti.reductiveHoms` of `Γ →* G`.

## Main declarations

* `TauCeti.IsReductiveRep G ρ`: the homomorphism `ρ : Γ →* G` is reductive.
* `TauCeti.reductiveHoms Γ G`: the reductive homomorphisms, with their conjugation action of `G`.
* `TauCeti.isReductiveRep_congr_range`: reductivity depends only on the image.
* `TauCeti.isReductiveRep_comp_iff_of_surjective`: invariance under precomposition with
  surjections.
* `TauCeti.isReductiveRep_mulAut_smul_iff`: precomposition with an automorphism preserves and
  reflects reductivity.
* `TauCeti.isReductiveRep_of_isCocomm`: every homomorphism to a commutative group is reductive.

## References

* S. Bradlow, B. Collier, O. García-Prada, P. Gothen, A. Oliveira, *A general Cayley
  correspondence and higher Teichmüller spaces*, Ann. of Math. 200 (2024); arXiv:2101.09377v2,
  §8.1 (reductive homomorphisms: `Ad ∘ ρ` semisimple).
* A. S. Sikora, *Character varieties*, Trans. Amer. Math. Soc. 364 (2012), 5173–5208;
  arXiv:0902.2589v3, §3 (complete reducibility as semisimplicity of the representation).
-/

public section

open Derivation

namespace TauCeti

variable {k A Γ Γ' : Type*} [Field k] [CommRing A] [HopfAlgebra k A] [Group Γ] [Group Γ']
variable {G : Subgroup (WithConv (A →ₐ[k] k))}

variable (G) in
/-- A homomorphism `ρ : Γ →* G` to a subgroup of the `k`-points of the affine group `Spec A` is
**reductive** if `Ad ∘ ρ` is a semisimple representation on the Lie algebra of `Spec A`. -/
def IsReductiveRep (ρ : Γ →* G) : Prop :=
  Representation.IsSemisimpleRepresentation
    ((adjointRepresentation k A k).comp (G.subtype.comp ρ))

/-- The definition of a reductive homomorphism. -/
theorem isReductiveRep_def {ρ : Γ →* G} :
    IsReductiveRep G ρ ↔ Representation.IsSemisimpleRepresentation
      ((adjointRepresentation k A k).comp (G.subtype.comp ρ)) :=
  .rfl

/-- **Precomposition with a surjective homomorphism preserves and reflects reductivity.** -/
theorem isReductiveRep_comp_iff_of_surjective {f : Γ' →* Γ} (hf : Function.Surjective f)
    {ρ : Γ →* G} : IsReductiveRep G (ρ.comp f) ↔ IsReductiveRep G ρ :=
  f.isSemisimpleRepresentation_comp_surjective_iff hf
    ((adjointRepresentation k A k).comp (G.subtype.comp ρ))

/-- Precomposition with an isomorphism preserves and reflects reductivity. -/
@[simp]
theorem isReductiveRep_comp_mulEquiv_iff (e : Γ' ≃* Γ) {ρ : Γ →* G} :
    IsReductiveRep G (ρ.comp (e : Γ' →* Γ)) ↔ IsReductiveRep G ρ :=
  isReductiveRep_comp_iff_of_surjective e.surjective

/-- **Automorphisms of the source preserve and reflect reductivity.** -/
@[simp]
theorem isReductiveRep_mulAut_smul_iff (φ : MulAut Γ) {ρ : Γ →* G} :
    IsReductiveRep G (φ • ρ) ↔ IsReductiveRep G ρ := by
  rw [MonoidHom.mulAut_smul_def]
  exact isReductiveRep_comp_iff_of_surjective φ.symm.surjective

/-- A homomorphism is reductive exactly when the inclusion of its image is. -/
theorem isReductiveRep_subtype_range_iff {ρ : Γ →* G} :
    IsReductiveRep G ρ.range.subtype ↔ IsReductiveRep G ρ := by
  conv_rhs => rw [← ρ.subtype_comp_rangeRestrict]
  exact (isReductiveRep_comp_iff_of_surjective ρ.rangeRestrict_surjective).symm

/-- **Reductivity depends only on the image**: two homomorphisms to `G`, possibly from different
groups, with the same image are both reductive or both not. -/
theorem isReductiveRep_congr_range {ρ : Γ →* G} {ρ' : Γ' →* G} (h : ρ.range = ρ'.range) :
    IsReductiveRep G ρ ↔ IsReductiveRep G ρ' := by
  rw [← isReductiveRep_subtype_range_iff, h, isReductiveRep_subtype_range_iff]

/-- Reductivity does not change when the target `G` is enlarged. -/
@[simp]
theorem isReductiveRep_inclusion_comp_iff {G' : Subgroup (WithConv (A →ₐ[k] k))} (h : G ≤ G')
    {ρ : Γ →* G} : IsReductiveRep G' ((Subgroup.inclusion h).comp ρ) ↔ IsReductiveRep G ρ := by
  rw [isReductiveRep_def, isReductiveRep_def,
    ← MonoidHom.comp_assoc ρ (Subgroup.inclusion h) G'.subtype, Subgroup.subtype_comp_inclusion]

/-- **Reductivity is invariant under conjugation** by elements of `G`. -/
@[simp]
theorem isReductiveRep_conjAct_smul_iff (g : ConjAct G) {ρ : Γ →* G} :
    IsReductiveRep G (g • ρ) ↔ IsReductiveRep G ρ := by
  have h : G.subtype.comp (g • ρ) =
      (MulAut.conj ((ConjAct.ofConjAct g : G) : WithConv (A →ₐ[k] k))).toMonoidHom.comp
        (G.subtype.comp ρ) := by
    ext1 γ
    simp [MonoidHom.conjAct_smul_def]
  rw [isReductiveRep_def, h, MonoidHom.isSemisimpleRepresentation_comp_conj_iff,
    isReductiveRep_def]

/-- A homomorphism whose image acts trivially on the Lie algebra is reductive. -/
theorem isReductiveRep_of_adjointRepresentation_eq_one {ρ : Γ →* G}
    (h : ∀ γ, adjointRepresentation k A k (ρ γ) = 1) : IsReductiveRep G ρ := by
  have h' : (adjointRepresentation k A k).comp (G.subtype.comp ρ) =
      Representation.trivial k Γ _ := MonoidHom.ext h
  rw [isReductiveRep_def, h']
  infer_instance

/-- The trivial homomorphism is reductive. -/
@[simp]
theorem isReductiveRep_one : IsReductiveRep G (1 : Γ →* G) :=
  isReductiveRep_of_adjointRepresentation_eq_one fun _ ↦ map_one _

/-- Every homomorphism to the points of a commutative affine group, such as a torus, is
reductive. -/
@[simp]
theorem isReductiveRep_of_isCocomm [Coalgebra.IsCocomm k A] (ρ : Γ →* G) : IsReductiveRep G ρ :=
  isReductiveRep_of_adjointRepresentation_eq_one fun _ ↦ LinearMap.ext fun _ ↦ by
    rw [adjointRepresentation_eq_trivial_of_isCocomm, Representation.trivial_apply,
      one_apply_eq_self]

variable (Γ G) in
/-- The reductive homomorphisms `Γ →* G`, as a subset stable under the conjugation action of
`G`. -/
def reductiveHoms : SubMulAction (ConjAct G) (Γ →* G) where
  carrier := {ρ | IsReductiveRep G ρ}
  smul_mem' g _ hρ := (isReductiveRep_conjAct_smul_iff g).2 hρ

@[simp]
theorem mem_reductiveHoms {ρ : Γ →* G} : ρ ∈ reductiveHoms Γ G ↔ IsReductiveRep G ρ :=
  .rfl

/-- Automorphisms of `Γ` act on the reductive homomorphisms by `φ • ρ = ρ ∘ φ⁻¹`. -/
noncomputable instance instMulActionMulAutReductiveHoms :
    MulAction (MulAut Γ) (reductiveHoms Γ G) where
  smul φ ρ := ⟨φ • (ρ : Γ →* G), mem_reductiveHoms.2 <|
    (isReductiveRep_mulAut_smul_iff φ).2 (mem_reductiveHoms.1 ρ.property)⟩
  one_smul ρ := Subtype.ext (one_smul (MulAut Γ) (ρ : Γ →* G))
  mul_smul φ ψ ρ := Subtype.ext (mul_smul φ ψ (ρ : Γ →* G))

@[simp]
theorem coe_mulAut_smul_reductiveHoms (φ : MulAut Γ) (ρ : reductiveHoms Γ G) :
    ((φ • ρ : reductiveHoms Γ G) : Γ →* G) = φ • (ρ : Γ →* G) :=
  (rfl)

/-- Automorphisms of `Γ` commute with conjugation by `G` on the reductive homomorphisms. -/
instance instSMulCommClassMulAutConjActReductiveHoms :
    SMulCommClass (MulAut Γ) (ConjAct G) (reductiveHoms Γ G) where
  smul_comm φ g ρ := Subtype.ext <| by
    rw [coe_mulAut_smul_reductiveHoms, SubMulAction.val_smul, SubMulAction.val_smul,
      coe_mulAut_smul_reductiveHoms, smul_comm]

/-- Every homomorphism to the points of a commutative affine group lies in `reductiveHoms`. -/
@[simp]
theorem reductiveHoms_eq_top_of_isCocomm [Coalgebra.IsCocomm k A] : reductiveHoms Γ G = ⊤ :=
  SetLike.ext fun ρ ↦ iff_of_true (isReductiveRep_of_isCocomm ρ) trivial

end TauCeti
