/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CharacterVariety.Basic
public import TauCeti.GroupTheory.Automorphism.Outer.Basic
public import TauCeti.Topology.Algebra.ConstMulAction.HomeomorphHom

/-!
# The outer automorphism group acts on the character variety

Let `Γ` be a group, `k` a field, `A` a commutative Hopf algebra over `k` and `G` a subgroup of the
`k`-points of `Spec A`. An automorphism `φ` of `Γ` acts on homomorphisms `ρ : Γ →* G` by
`φ • ρ = ρ ∘ φ⁻¹`. This preserves reductivity (`TauCeti.isReductiveRep_mulAut_smul_iff`) and
commutes with conjugation, so `MulAut Γ` acts on `CharacterVariety Γ G`. Inner automorphisms act
trivially, so the action descends to `OuterAut Γ`:

`[φ] • [ρ] = [ρ ∘ φ⁻¹]`.

For a topology on `k`, the action is by homeomorphisms
(`TauCeti.CharacterVariety.outerAutHomeomorphHom`). It is the restriction of the action of
`OuterAut Γ` on all conjugacy classes of homomorphisms
(`TauCeti.CharacterVariety.toConjugacyClass_outerAut_smul`). Neither finite generation of `Γ` nor
reductivity of `Spec A` is assumed.

## Main declarations

* `TauCeti.isReductiveRep_mulAut_smul_iff`: precomposition with an automorphism preserves and
  reflects reductivity.
* `TauCeti.CharacterVariety.instMulActionOuterAut`: the action of `OuterAut Γ`.
* `TauCeti.CharacterVariety.outerAutHomeomorphHom`: the action as a homomorphism to the
  homeomorphism group of the character variety.
* `TauCeti.CharacterVariety.congr_outerAut_smul`: equivariance under isomorphisms of `Γ`.

## References

* S. Bradlow, B. Collier, O. García-Prada, P. Gothen, A. Oliveira, *A general Cayley
  correspondence and higher Teichmüller spaces*, Ann. of Math. 200 (2024); arXiv:2101.09377v2,
  Definition 8.1 (the character variety).
* A. Landesman, D. Litt, *Canonical representations of surface groups*, Ann. of Math. 199 (2024),
  §1.1 (the action on conjugacy classes of representations).
-/

public section

noncomputable section

open scoped TauCeti.PointTopology TauCeti.PointwiseTopology

namespace TauCeti

variable {k A Γ Γ' : Type*} [Field k] [CommRing A] [HopfAlgebra k A] [Group Γ] [Group Γ']
variable {G : Subgroup (WithConv (A →ₐ[k] k))}

/-- **Automorphisms of the source preserve and reflect reductivity.** -/
@[simp]
theorem isReductiveRep_mulAut_smul_iff (φ : MulAut Γ) {ρ : Γ →* G} :
    IsReductiveRep G (φ • ρ) ↔ IsReductiveRep G ρ := by
  rw [MonoidHom.mulAut_smul_def]
  exact isReductiveRep_comp_iff_of_surjective φ.symm.surjective

/-- Automorphisms of `Γ` act on the reductive homomorphisms by `φ • ρ = ρ ∘ φ⁻¹`. -/
instance instMulActionMulAutReductiveHoms : MulAction (MulAut Γ) (reductiveHoms Γ G) where
  smul φ ρ := ⟨φ • (ρ : Γ →* G), mem_reductiveHoms.2 <|
    (isReductiveRep_mulAut_smul_iff φ).2 (mem_reductiveHoms.1 ρ.property)⟩
  one_smul ρ := Subtype.ext (one_smul (MulAut Γ) (ρ : Γ →* G))
  mul_smul φ ψ ρ := Subtype.ext (mul_smul φ ψ (ρ : Γ →* G))

@[simp]
theorem coe_mulAut_smul_reductiveHoms (φ : MulAut Γ) (ρ : reductiveHoms Γ G) :
    ((φ • ρ : reductiveHoms Γ G) : Γ →* G) = φ • (ρ : Γ →* G) :=
  (rfl)

namespace CharacterVariety

/-- Precomposition with the inverse of an automorphism is its action on the reductive
homomorphisms. -/
theorem reductiveHomsPrecomp_symm (φ : MulAut Γ) (ρ : reductiveHoms Γ G) :
    reductiveHomsPrecomp φ.symm.toMonoidHom φ.symm.surjective ρ = φ • ρ :=
  Subtype.ext <| by
    rw [coe_reductiveHomsPrecomp φ.symm.toMonoidHom φ.symm.surjective,
      coe_mulAut_smul_reductiveHoms, MonoidHom.mulAut_smul_def]

/-! ### The action of automorphisms -/

/-- Automorphisms of `Γ` act on the character variety by pullback along their inverses. -/
instance instMulActionMulAut : MulAction (MulAut Γ) (CharacterVariety Γ G) where
  smul φ := pullback φ.symm.toMonoidHom φ.symm.surjective
  one_smul x := pullback_id x
  mul_smul φ ψ x :=
    pullback_comp ψ.symm.toMonoidHom ψ.symm.surjective φ.symm.toMonoidHom φ.symm.surjective x

theorem mulAut_smul_def (φ : MulAut Γ) (x : CharacterVariety Γ G) :
    φ • x = pullback φ.symm.toMonoidHom φ.symm.surjective x :=
  (rfl)

/-- The quotient map onto the character variety is equivariant: `φ • [ρ] = [ρ ∘ φ⁻¹]`. -/
@[simp]
theorem mulAut_smul_mk (φ : MulAut Γ) (ρ : reductiveHoms Γ G) : φ • mk ρ = mk (φ • ρ) := by
  rw [mulAut_smul_def, pullback_mk φ.symm.toMonoidHom φ.symm.surjective,
    reductiveHomsPrecomp_symm]

/-- The action on the character variety is the restriction of the action on conjugacy classes. -/
@[simp]
theorem toConjugacyClass_mulAut_smul (φ : MulAut Γ) (x : CharacterVariety Γ G) :
    toConjugacyClass (φ • x) = φ • toConjugacyClass x := by
  rw [mulAut_smul_def, toConjugacyClass_pullback φ.symm.toMonoidHom φ.symm.surjective,
    MonoidHom.ConjugacyClass.smul_def]

/-- An inner automorphism acts trivially on the character variety. -/
@[simp]
theorem conj_smul (γ : Γ) (x : CharacterVariety Γ G) : MulAut.conj γ • x = x :=
  toConjugacyClass_injective <| by
    rw [toConjugacyClass_mulAut_smul, MonoidHom.ConjugacyClass.conj_smul]

/-! ### The action of outer automorphisms -/

/-- **`Out(Γ)` acts on the character variety**, by `[φ] • [ρ] = [ρ ∘ φ⁻¹]`. -/
instance instMulActionOuterAut : MulAction (OuterAut Γ) (CharacterVariety Γ G) :=
  MulAction.ofEndHom <| QuotientGroup.lift _
    (MulAction.toEndHom (M := MulAut Γ) (α := CharacterVariety Γ G)) <| by
      rintro _ ⟨γ, rfl⟩
      exact funext (conj_smul γ)

/-- The outer class of an automorphism acts as the automorphism. -/
@[simp]
theorem outerAut_coe_smul (φ : MulAut Γ) (x : CharacterVariety Γ G) :
    (φ : OuterAut Γ) • x = φ • x :=
  (rfl)

/-- The action of `Out(Γ)` on the character variety is the restriction of its action on all
conjugacy classes of homomorphisms. -/
@[simp]
theorem toConjugacyClass_outerAut_smul (a : OuterAut Γ) (x : CharacterVariety Γ G) :
    toConjugacyClass (a • x) = a • toConjugacyClass x := by
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective a
  rw [outerAut_coe_smul, toConjugacyClass_mulAut_smul, MonoidHom.ConjugacyClass.outerAut_coe_smul]

/-- An outer automorphism neither moves a class into the character variety nor out of it. -/
theorem outerAut_smul_mem_range_toConjugacyClass_iff (a : OuterAut Γ)
    {c : MonoidHom.ConjugacyClass Γ G} :
    a • c ∈ Set.range (toConjugacyClass : CharacterVariety Γ G → _) ↔
      c ∈ Set.range (toConjugacyClass : CharacterVariety Γ G → _) := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨a⁻¹ • x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨a • x, ?_⟩⟩
  · rw [toConjugacyClass_outerAut_smul, hx, inv_smul_smul]
  · rw [toConjugacyClass_outerAut_smul, hx]

/-- The class of the trivial homomorphism is fixed by all outer automorphisms. -/
@[simp]
theorem outerAut_smul_mk_one (a : OuterAut Γ) :
    a • mk (⟨1, mem_reductiveHoms.2 isReductiveRep_one⟩ : reductiveHoms Γ G) =
      mk ⟨1, mem_reductiveHoms.2 isReductiveRep_one⟩ := by
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective a
  rw [outerAut_coe_smul, mulAut_smul_mk]
  refine congrArg mk (Subtype.ext ?_)
  rw [coe_mulAut_smul_reductiveHoms, MonoidHom.mulAut_smul_def, MonoidHom.one_comp]

/-! ### Continuity -/

section Topology

variable [TopologicalSpace k]

instance instContinuousConstSMulMulAut :
    ContinuousConstSMul (MulAut Γ) (CharacterVariety Γ G) where
  continuous_const_smul φ :=
    (continuous_pullback φ.symm.toMonoidHom φ.symm.surjective).congr fun x ↦
      (mulAut_smul_def φ x).symm

/-- Outer automorphisms act on the character variety by continuous maps. -/
instance instContinuousConstSMulOuterAut :
    ContinuousConstSMul (OuterAut Γ) (CharacterVariety Γ G) where
  continuous_const_smul a := by
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective a
    exact (continuous_const_smul φ).congr fun x ↦ (outerAut_coe_smul φ x).symm

variable (Γ G) in
/-- **The outer action by homeomorphisms**: the homomorphism from `Out(Γ)` to the homeomorphism
group of the character variety, sending `[φ]` to `[ρ] ↦ [ρ ∘ φ⁻¹]`. -/
def outerAutHomeomorphHom : OuterAut Γ →* (CharacterVariety Γ G ≃ₜ CharacterVariety Γ G) :=
  MulAction.toHomeomorphHom (OuterAut Γ) (CharacterVariety Γ G)

@[simp]
theorem outerAutHomeomorphHom_apply (a : OuterAut Γ) (x : CharacterVariety Γ G) :
    outerAutHomeomorphHom Γ G a x = a • x :=
  MulAction.toHomeomorphHom_apply a x

/-- The homeomorphism `congr G φ` induced by an automorphism is its action. -/
theorem congr_eq_smul (φ : MulAut Γ) (x : CharacterVariety Γ G) : congr G φ x = φ • x := by
  rw [congr_apply, mulAut_smul_def]

/-- The homeomorphism of character varieties induced by an isomorphism of groups intertwines the
outer actions. -/
theorem congr_outerAut_smul (e : Γ ≃* Γ') (a : OuterAut Γ) (x : CharacterVariety Γ G) :
    congr G e (a • x) = OuterAut.congr e a • congr G e x :=
  toConjugacyClass_injective <| by
    rw [toConjugacyClass_congr, toConjugacyClass_outerAut_smul, toConjugacyClass_outerAut_smul,
      toConjugacyClass_congr, MonoidHom.ConjugacyClass.congr_outerAut_smul]

/-- For a commutative affine group, the identification of the character variety with the space of
homomorphisms is equivariant. -/
theorem homeomorphOfIsCocomm_mulAut_smul [Coalgebra.IsCocomm k A] (φ : MulAut Γ)
    (x : CharacterVariety Γ G) :
    homeomorphOfIsCocomm Γ G (φ • x) = φ • homeomorphOfIsCocomm Γ G x := by
  induction x with | _ ρ
  rw [mulAut_smul_mk, homeomorphOfIsCocomm_mk, homeomorphOfIsCocomm_mk,
    coe_mulAut_smul_reductiveHoms]

end Topology

end CharacterVariety

end TauCeti
