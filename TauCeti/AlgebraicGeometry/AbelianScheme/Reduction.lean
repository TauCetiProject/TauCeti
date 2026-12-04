/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Reduction
import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety

/-!
# Reduction on the point groups of the fibres of an abelian scheme

Over a valuation ring, points of the generic fibre of an abelian scheme extend uniquely to
integral points by properness. Restricting the extension to the special fibre defines a group
homomorphism between the point groups of the two base-changed abelian schemes. Over a
Noetherian valuation ring, this homomorphism is injective on the torsion killed by an
invertible integer.

## References

* AxiomMath, *Mordell*, `Mordell/AbelianVariety/Reduction/Basic.lean` and
  `Mordell/AbelianVariety/Reduction/Torsion.lean` at commit
  `5678849972bbad0fb58362c61b553f413a33c86a`, for the reduction map and torsion statement.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [ValuationRing R] (K : Type u) [Field K]
  [Algebra R K] [IsFractionRing R K] (A : AbelianScheme (Spec (.of R)))

/-- Reduction of a section of the generic fibre to a section of the special fibre. -/
noncomputable def fractionRingReductionHom :
    (𝟙_ (Over (Spec (.of K))) ⟶
      (A.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))).toOver) →*
    (𝟙_ (Over (Spec (.of (IsLocalRing.ResidueField R)))) ⟶
      (A.baseChange (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))).toOver) :=
  let eK := GroupScheme.baseChangeSectionMulEquiv
    (Spec.map (CommRingCat.ofHom (algebraMap R K))) (Grp.mk A.toOver)
  let eκ := GroupScheme.baseChangeSectionMulEquiv
    (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) (Grp.mk A.toOver)
  eκ.symm.toMonoidHom.comp ((GroupScheme.fractionRingReductionHom A.toOver K).comp eK.toMonoidHom)

/-- Viewing fibre sections as relative points identifies abelian-scheme reduction with
group-scheme reduction. -/
theorem baseChangeSectionMulEquiv_fractionRingReductionHom
    (P : 𝟙_ (Over (Spec (.of K))) ⟶
      (A.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))).toOver) :
    GroupScheme.baseChangeSectionMulEquiv (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
        (Grp.mk A.toOver) (A.fractionRingReductionHom K P) =
      GroupScheme.fractionRingReductionHom A.toOver K
        (GroupScheme.baseChangeSectionMulEquiv (Spec.map (CommRingCat.ofHom (algebraMap R K)))
          (Grp.mk A.toOver) P) := by
  unfold fractionRingReductionHom
  exact MulEquiv.apply_symm_apply _ _

private noncomputable abbrev sectionEquiv {S T : Scheme.{u}} (B : AbelianScheme S) (f : T ⟶ S) :
    (𝟙_ (Over T) ⟶ (B.baseChange f).toOver) ≃* (Over.mk f ⟶ B.toOver) :=
  GroupScheme.baseChangeSectionMulEquiv f (Grp.mk B.toOver)

/-- Reduction is injective on the `n`-torsion of the generic fibre when `n` is invertible in
`R`. The point groups are those of the two base-changed abelian schemes. -/
theorem fractionRingReductionHom_injOn_torsion [IsNoetherianRing R] {n : ℕ}
    (hn : IsUnit (n : R)) :
    Set.InjOn (A.fractionRingReductionHom K) {P | P ^ n = 1} := by
  let s := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let e := sectionEquiv A s
  let := (A.baseChange s).isCommMonObj_toOver
  intro P hP Q hQ hred
  simp only [Set.mem_ofPred_eq] at hP hQ
  have hc : Commute P Q := Commute.all _ _
  have heP : e P ^ n = 1 := (map_pow e P n).symm.trans
    ((congrArg e hP).trans (map_one e))
  have heQ : e Q ^ n = 1 := (map_pow e Q n).symm.trans
    ((congrArg e hQ).trans (map_one e))
  have hpq : (e P / e Q) ^ n = 1 := by
    rw [(hc.map e).div_pow, heP, heQ]
    exact div_self' _
  let red := GroupScheme.fractionRingReductionHom A.toOver K
  have hpeq := A.baseChangeSectionMulEquiv_fractionRingReductionHom K P
  have hqeq := A.baseChangeSectionMulEquiv_fractionRingReductionHom K Q
  have hred' : red (e P) = red (e Q) :=
    hpeq.symm.trans ((congrArg (sectionEquiv A r) hred).trans hqeq)
  have hredDiv : red (e P / e Q) = 1 := by
    rw [map_div, hred']
    exact div_self' _
  have h := GroupScheme.eq_one_of_fractionRingReductionHom_eq_one_of_pow_eq_one
    A.toOver K hn hredDiv hpq
  exact e.injective (div_eq_one.mp h)

end TauCeti.AlgebraicGeometry.AbelianScheme
