/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Reduction
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Points
import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety

/-!
# Reduction on the point groups of the fibres of an abelian scheme

Over a valuation ring, points of the generic fibre of an abelian scheme extend uniquely to
integral points by properness. Restricting the extension to the special fibre defines a group
homomorphism between the point groups of the two base-changed abelian schemes. Over a valuation
ring separated for its maximal-ideal-adic topology, this homomorphism is injective on the
torsion killed by an invertible integer.

## References

* AxiomMath, *Mordell*, `Mordell/AbelianVariety/Reduction/Basic.lean` and
  `Mordell/AbelianVariety/Reduction/Torsion.lean` at commit
  `5678849972bbad0fb58362c61b553f413a33c86a`, for the reduction map and torsion statement.
-/

public section

open scoped CategoryTheory.Obj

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
  let s := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let eK := Over.sectionsMulEquivPullback s A.toOver
  let eκ := Over.sectionsMulEquivPullback r A.toOver
  -- `eK` and `eκ` are about sections of `(Over.pullback _).obj A.toOver`. These are the sections of
  -- `(A.baseChange _).toOver`, with the same group law, by definition: see `baseChange_toOver` and
  -- `grpMk_baseChange_toOver`. The two proofs below use the same identification.
  eκ.symm.toMonoidHom.comp ((GroupScheme.fractionRingReductionHom A.toOver K).comp eK.toMonoidHom)

-- Simplify before descending into the dependent point-group coercions.
/-- Viewing fibre sections as relative points identifies abelian-scheme reduction with
group-scheme reduction. -/
@[simp↓]
theorem sectionsMulEquivPullback_fractionRingReductionHom
    (P : 𝟙_ (Over (Spec (.of K))) ⟶
      (A.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))).toOver) :
    let s := Spec.map (CommRingCat.ofHom (algebraMap R K))
    let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    Over.sectionsMulEquivPullback r A.toOver (A.fractionRingReductionHom K P) =
      GroupScheme.fractionRingReductionHom A.toOver K
        (Over.sectionsMulEquivPullback s A.toOver P) := by
  unfold fractionRingReductionHom
  -- `P` is a section of the base change of `A`, which is the pullback of `A.toOver` by definition
  -- (`baseChange_toOver`), but not syntactically, so `rw` does not find `MonoidHom.comp_apply` or
  -- `MulEquiv.apply_symm_apply`.
  exact MulEquiv.apply_symm_apply _ _

/-- Reduction is injective on the `n`-torsion of the generic fibre when `n` is invertible in
`R`. The point groups are those of the two base-changed abelian schemes. -/
theorem fractionRingReductionHom_injOn_pow_eq_one_of_isUnit
    [IsHausdorff (IsLocalRing.maximalIdeal R) R] {n : ℕ} (hn : IsUnit (n : R)) :
    Set.InjOn (A.fractionRingReductionHom K) {P | P ^ n = 1} := by
  let s := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let e : (𝟙_ (Over (Spec (.of K))) ⟶ (A.baseChange s).toOver) ≃* _ :=
    Over.sectionsMulEquivPullback s A.toOver
  let : IsCommMonObj
      (A.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))).toOver :=
    (A.baseChange s).toAbelianVariety.isCommMonObj
  intro P hP Q hQ hred
  simp only [Set.mem_ofPred_eq] at hP hQ
  have hc : Commute P Q := Commute.all _ _
  have map_torsion (T : 𝟙_ (Over (Spec (.of K))) ⟶ (A.baseChange s).toOver)
      (hT : T ^ n = 1) : e T ^ n = 1 := by
    rw [← map_pow e T n, hT, map_one]
  apply e.injective
  apply GroupScheme.eq_of_fractionRingReductionHom_eq_of_pow_eq_one A.toOver K hn
    (hc.map e) (map_torsion P hP) (map_torsion Q hQ)
  -- `hred` is about sections of `(A.baseChange r).toOver`. This is `(Over.pullback r).obj A.toOver`
  -- by definition (`baseChange_toOver`).
  have h := congrArg (Over.sectionsMulEquivPullback r A.toOver) hred
  rwa [A.sectionsMulEquivPullback_fractionRingReductionHom K P,
    A.sectionsMulEquivPullback_fractionRingReductionHom K Q] at h

end TauCeti.AlgebraicGeometry.AbelianScheme
