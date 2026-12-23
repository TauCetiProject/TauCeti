/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Hodge.Adjoint
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Dominant

/-!
# Shimura axiom SV1

Shimura axiom SV1 requires the adjoint Hodge components of a Deligne torus homomorphism
to vanish outside `{(-1, 1), (0, 0), (1, -1)}`. This condition is invariant under real
conjugation, passes to quotient groups, gives a Hodge decomposition of weight zero and holds for
commutative targets.

See J. S. Milne, *Introduction to Shimura varieties*, Definition 5.5.
-/

public section

open CategoryTheory

namespace TauCeti.DeligneTorus

variable {H : CommHopfAlgCat ℝ} [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ H)]

local notation "𝔤" => Module.Dual ℝ (Bialgebra.CotangentSpace ℝ H)

/-- Shimura axiom SV1 for a homomorphism from the Deligne torus. The only permitted adjoint
Hodge types are `(-1,1)`, `(0,0)` and `(1,-1)`. -/
def HasShimuraAdjointHodgeTypes (h : H ⟶ CommHopfAlgCat.of ℝ S) : Prop :=
  ∀ p q, p + q ≠ 0 ∨ p < -1 ∨ 1 < p → adjointHodgeComponent h p q = ⊥

/-- The adjoint Hodge condition is the vanishing of the components outside weight zero and
first index between `-1` and `1`. -/
theorem hasShimuraAdjointHodgeTypes_iff (h : H ⟶ CommHopfAlgCat.of ℝ S) :
    HasShimuraAdjointHodgeTypes h ↔
      ∀ p q, p + q ≠ 0 ∨ p < -1 ∨ 1 < p → adjointHodgeComponent h p q = ⊥ :=
  (Iff.rfl)

/-- Shimura axiom SV1 is invariant under real conjugation of the Deligne torus homomorphism. -/
@[simp]
theorem HasShimuraAdjointHodgeTypes.innerConjugationIso_iff
    {h : H ⟶ CommHopfAlgCat.of ℝ S} (g : HopfAlgebra.points (H := H) (CommAlgCat.of ℝ ℝ)) :
    HasShimuraAdjointHodgeTypes ((H.innerConjugationIso g).hom ≫ h) ↔
      HasShimuraAdjointHodgeTypes h := by
  simp only [hasShimuraAdjointHodgeTypes_iff, ← map_adjointHodgeComponent_innerConjugationIso,
    Submodule.map_eq_bot_iff]

/-- Shimura axiom SV1 passes to the composite with a schematically dominant homomorphism, that
is, one with injective coordinate map `f`: its differential is surjective in characteristic zero.
In particular SV1 passes to quotient groups. -/
theorem HasShimuraAdjointHodgeTypes.comp_of_injective {K : CommHopfAlgCat ℝ}
    [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ K)] {h : H ⟶ CommHopfAlgCat.of ℝ S}
    (hh : HasShimuraAdjointHodgeTypes h) (f : K ⟶ H) (hf : Function.Injective f.hom) :
    HasShimuraAdjointHodgeTypes (f ≫ h) := by
  rw [hasShimuraAdjointHodgeTypes_iff] at hh ⊢
  intro p q hpq
  rw [← map_baseChange_dualCotangentMap_adjointHodgeComponent f
    (f.dualCotangentMap_surjective_of_injective hf) h, hh p q hpq,
    Submodule.map_bot]

/-- Under SV1 the adjoint Hodge components give a real Hodge decomposition of weight zero. -/
theorem HasShimuraAdjointHodgeTypes.isHodgeDecomposition
    {h : H ⟶ CommHopfAlgCat.of ℝ S} (hh : HasShimuraAdjointHodgeTypes h) :
    Hodge.IsHodgeDecomposition (Hodge.complexificationConjugation 𝔤) 0
      (fun p ↦ adjointHodgeComponent h p (-p)) := by
  let := Derivation.adjointComodule (R := ℝ) (H := H)
  let := Comodule.Corestrict (M := 𝔤) h.hom.toCoalgHom
  simp only [hasShimuraAdjointHodgeTypes_iff, adjointHodgeComponent_def] at hh
  simp only [adjointHodgeComponent_def]
  simpa only [zero_sub] using
    isHodgeDecomposition_hodgeComponent (V := 𝔤) (n := 0) (fun p q hpq ↦ hh p q (Or.inl hpq))

/-- Every Deligne torus homomorphism into a commutative group satisfies SV1. -/
theorem hasShimuraAdjointHodgeTypes_of_isCocomm [_root_.Coalgebra.IsCocomm ℝ H]
    (h : H ⟶ CommHopfAlgCat.of ℝ S) : HasShimuraAdjointHodgeTypes h := by
  rw [hasShimuraAdjointHodgeTypes_iff]
  intro p q hpq
  have hne : (p, q) ≠ (0, 0) := by
    rintro he
    have hp : p = 0 := congrArg Prod.fst he
    have hq : q = 0 := congrArg Prod.snd he
    omega
  have hi := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
    (isInternal_adjointHodgeComponent h)
  have hd := hi.1.pairwiseDisjoint hne
  simpa only [Function.onFun, adjointHodgeComponent_zero_zero_eq_top_of_isCocomm,
    disjoint_top] using hd

end TauCeti.DeligneTorus
