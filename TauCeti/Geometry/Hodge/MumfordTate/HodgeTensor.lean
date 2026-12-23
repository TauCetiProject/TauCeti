/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.HodgeTensor
public import TauCeti.Geometry.Hodge.MumfordTate.Reductive
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.LinearlyReductive.Basic

/-!
# The Mumford–Tate group of a polarizable Hodge structure fixes its Hodge tensors

Let `V` be a rational Hodge structure, pure of weight `n`, with a basis `b` of `V_ℚ`, so that
`GL_V ≅ GL_d`. A **Hodge tensor** of `V` is a rational mixed tensor, an element of
`TensorAlgebra ℚ (V × Vᵛ)` in the coordinates `V_ℚ ≅ ℚ^d`, that is of type `(0, 0)` for the
representation of the Deligne torus defined by `V`. No Tate twist occurs: a polarization is not a
Hodge tensor in this sense unless `n = 0`.

A mixed tensor is a Hodge tensor exactly when the Mumford–Tate group `MT(V) ⊆ GL_V` fixes it. If `V`
is polarizable, `MT(V)` is reductive
(`TauCeti.Hodge.HodgeStructureOn.reductiveCommHopfAlgProperty_quotient_mumfordTateHopfIdeal`), hence
linearly reductive, so `MT(V)` is the common fixer of finitely many Hodge tensors. Both statements
hold scheme-theoretically, as equalities of Hopf ideals of `O(GL_V)` and on points with values in
every commutative `ℚ`-algebra. They specialize the statements for an arbitrary homomorphism from
the Deligne torus in `TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.HodgeTensor`.

## Main definitions

* `TauCeti.Hodge.HodgeStructureOn.hodgeTensors`: the subalgebra of Hodge tensors.

## Main results

* `TauCeti.Hodge.HodgeStructureOn.stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_mem_hodgeTensors`:
  a rational mixed tensor is fixed by `MT(V)` exactly when it is of type `(0, 0)`.
* `TauCeti.Hodge.HodgeStructureOn.exists_hodgeTensors_iSup_stabilizerHopfIdeal_eq` and
  `TauCeti.Hodge.HodgeStructureOn.exists_hodgeTensors_mem_quotientPointsSubgroup_iff`: **`MT(V)` is
  the fixer of finitely many Hodge tensors** when `V` is polarizable, as a Hopf ideal and on points.
* `TauCeti.Hodge.HodgeStructureOn.iSup_stabilizerHopfIdeal_hodgeTensors_eq` and
  `TauCeti.Hodge.HodgeStructureOn.mem_quotientPointsSubgroup_mumfordTateHopfIdeal_iff`: `MT(V)` is
  the fixer of all Hodge tensors.
* `TauCeti.Hodge.HodgeStructureOn.mem_hodgeClasses_iff_mem_piece`: in weight zero, a rational vector
  of `V` is a Hodge class exactly when it lies in `H^{0,0}`; in nonzero weight
  `TauCeti.Hodge.HodgeStructureOn.hodgeClasses_eq_bot` says that `V` has no nonzero Hodge class.

## References

* P. Deligne, *Hodge cycles on abelian varieties* (notes by J. S. Milne), §3, Proposition 3.1(c),
  p. 22, and Proposition 3.4, p. 24.
* J. S. Milne, *Introduction to Shimura varieties*, §2, p. 31 (the aside after Definition 2.16).
-/

public section

open TauCeti.DeligneTorus TauCeti.GeneralLinear TauCeti.CommHopfAlgCat
open scoped TensorProduct

namespace TauCeti.Hodge.HodgeStructureOn

variable {Vℤ Vℚ Vℂ : Type*} [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
  [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
  (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {d : ℕ}
  (b : Module.Basis (Fin d) ℚ Vℚ) (hs : HodgeStructureOn Vℂ (latticeConjugation hℂ) n)

attribute [local instance] standardComodule Comodule.dual Comodule.Prod Comodule.tensorAlgebra

/-! ### Hodge classes of the standard representation -/

/-- A rational vector, in the coordinates of `b`, is a Hodge class of the standard representation
exactly when it is of type `(0, 0)` in `V`: it lies in `H^{0,0}` if `V` has weight zero, and
vanishes otherwise. -/
private theorem mem_hodgeClasses_iff_mem_ite (v : Fin d → ℚ) :
    v ∈ hodgeClasses (Fin d → ℚ) (hs.deligneHom hℚ b) ↔
      rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] b.equivFun.symm v) ∈
        if 0 + 0 = n then hs.piece 0 else ⊥ := by
  let he := latticeConjugation_toEquiv_rationalBasis hℚ (hℂ := hℂ) b
  let _ := realComodule (Fin d → ℚ) (hs.deligneHom hℚ b)
  let _ := corestrictStandardComodule ℝ d (hs.realCoordinateBialgHom he)
  -- `S` fixes `1 ⊗ v` exactly when it fixes the image of `v` in `ℝ^d`
  rw [mem_hodgeClasses_iff_coact_realComodule, ← Comodule.stabilizerHopfIdeal_eq_bot_iff,
    ← Comodule.stabilizerHopfIdeal_map_of_injective (hs.realComoduleHom hℚ b)
      (fun _ _ hxy ↦ (TensorProduct.piScalarRight ℚ ℝ ℝ (Fin d)).injective <| by
        simpa only [realComoduleHom_apply] using hxy),
    Comodule.stabilizerHopfIdeal_eq_bot_iff, ← one_tmul_mem_hodgeComponent_zero_zero_iff,
    hs.hodgeComponent_corestrictStandardComodule he, realComoduleHom_apply,
    ← tensorPiEquiv_rationalBasis_one_tmul_piScalarRight hℚ b]
  split_ifs
  · rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm]
  · rw [Submodule.mem_bot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff]

/-- **In weight zero, the Hodge classes of `V` are the rational vectors of `H^{0,0}`.** -/
theorem mem_hodgeClasses_iff_mem_piece (hn : n = 0) (v : Fin d → ℚ) :
    v ∈ hodgeClasses (Fin d → ℚ) (hs.deligneHom hℚ b) ↔
      rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] b.equivFun.symm v) ∈ hs.piece 0 := by
  rw [mem_hodgeClasses_iff_mem_ite, ite_eq_left (by simp [hn])]

/-- **A Hodge structure of nonzero weight has no nonzero Hodge class.** -/
theorem hodgeClasses_eq_bot (hn : n ≠ 0) :
    hodgeClasses (Fin d → ℚ) (hs.deligneHom hℚ b) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_
  rw [mem_hodgeClasses_iff_mem_ite, ite_eq_right (by simpa using hn.symm),
    Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hv
  refine b.equivFun.symm.map_eq_zero_iff.mp <|
    Module.FaithfullyFlat.tensorProduct_mk_injective (A := ℚ) (B := ℂ) Vℚ ?_
  rw [TensorProduct.mk_apply, hv, map_zero]

/-! ### Hodge tensors -/

/-- **The Hodge tensors of a rational Hodge structure** `V`, in the coordinates given by a basis `b`
of `V_ℚ`: the subalgebra of the mixed tensors `TensorAlgebra ℚ (V × Vᵛ)` formed by the rational
tensors of type `(0, 0)` for the homomorphism `h_V : S → GL_{V,ℝ}`
(`TauCeti.DeligneTorus.hodgeTensors`). -/
noncomputable def hodgeTensors :
    Subalgebra ℚ (TensorAlgebra ℚ ((Fin d → ℚ) × Module.Dual ℚ (Fin d → ℚ))) :=
  DeligneTorus.hodgeTensors (Fin d → ℚ) (hs.deligneHom hℚ b)

/-- The Hodge tensors of `V` are the Hodge tensors of the standard representation for the
homomorphism `h_V`. -/
theorem hodgeTensors_def :
    hs.hodgeTensors hℚ b = DeligneTorus.hodgeTensors (Fin d → ℚ) (hs.deligneHom hℚ b) :=
  (rfl)

/-- **`MT(V)` fixes exactly the Hodge tensors.** A rational mixed tensor of `V` is of type `(0, 0)`
exactly when its stabilizer in `GL_V` contains `MT(V)`. No polarization is needed. -/
theorem stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_mem_hodgeTensors
    {t : TensorAlgebra ℚ ((Fin d → ℚ) × Module.Dual ℚ (Fin d → ℚ))} :
    Comodule.stabilizerHopfIdeal ℚ (coordinateHopfAlgebra ℚ d) t ≤ hs.mumfordTateHopfIdeal hℚ b ↔
      t ∈ hs.hodgeTensors hℚ b := by
  rw [mumfordTateHopfIdeal_eq_mumfordTateHopfIdeal_deligneHom, hodgeTensors_def]
  exact DeligneTorus.stabilizerHopfIdeal_le_mumfordTateHopfIdeal_iff_mem_hodgeTensors

variable (hpol : IsPolarizable hℂ hs)

include hpol

/-- The Mumford–Tate group of a polarizable rational Hodge structure is linearly reductive: every
representation is completely reducible. -/
theorem isLinearlyReductive_quotient_mumfordTateHopfIdeal :
    Coalgebra.IsLinearlyReductive.{0, 0, 0} ℚ
      (coordinateHopfAlgebra ℚ d ⧸ (hs.mumfordTateHopfIdeal hℚ b).toIdeal) :=
  (linearlyReductiveCommHopfAlgProperty_iff ℚ _).mp
    (hs.reductiveCommHopfAlgProperty_quotient_mumfordTateHopfIdeal hℚ b hpol).linearlyReductive

/-- **The Mumford–Tate group of a polarizable Hodge structure is the fixer of finitely many Hodge
tensors**: there are finitely many rational mixed tensors of type `(0, 0)` whose common stabilizer
in `GL_V`, as a closed subgroup scheme, is `MT(V)`. -/
theorem exists_hodgeTensors_iSup_stabilizerHopfIdeal_eq :
    ∃ (m : ℕ) (t : Fin m → hs.hodgeTensors hℚ b),
      ⨆ i, Comodule.stabilizerHopfIdeal ℚ (coordinateHopfAlgebra ℚ d)
        (t i : TensorAlgebra ℚ ((Fin d → ℚ) × Module.Dual ℚ (Fin d → ℚ))) =
          hs.mumfordTateHopfIdeal hℚ b := by
  have hMT := hs.isLinearlyReductive_quotient_mumfordTateHopfIdeal hℚ b hpol
  rw [mumfordTateHopfIdeal_eq_mumfordTateHopfIdeal_deligneHom] at hMT
  -- `hs.hodgeTensors hℚ b` is the subalgebra of Hodge tensors of `h_V` by definition
  simp only [mumfordTateHopfIdeal_eq_mumfordTateHopfIdeal_deligneHom]
  exact exists_hodgeTensors_iSup_stabilizerHopfIdeal_eq_mumfordTateHopfIdeal
    (isFaithful_standardComodule ℚ d)
    ((linearlyReductiveCommHopfAlgProperty_iff ℚ _).mp
      (linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra ℚ d))
    (hs.deligneHom hℚ b) hMT

/-- **The Mumford–Tate group of a polarizable Hodge structure is the fixer of its Hodge tensors**,
as a closed subgroup scheme of `GL_V`. -/
theorem iSup_stabilizerHopfIdeal_hodgeTensors_eq :
    ⨆ t : hs.hodgeTensors hℚ b, Comodule.stabilizerHopfIdeal ℚ (coordinateHopfAlgebra ℚ d)
        (t : TensorAlgebra ℚ ((Fin d → ℚ) × Module.Dual ℚ (Fin d → ℚ))) =
      hs.mumfordTateHopfIdeal hℚ b := by
  have hMT := hs.isLinearlyReductive_quotient_mumfordTateHopfIdeal hℚ b hpol
  rw [mumfordTateHopfIdeal_eq_mumfordTateHopfIdeal_deligneHom] at hMT
  -- `hs.hodgeTensors hℚ b` is the subalgebra of Hodge tensors of `h_V` by definition
  simp only [mumfordTateHopfIdeal_eq_mumfordTateHopfIdeal_deligneHom]
  exact iSup_stabilizerHopfIdeal_hodgeTensors_eq_mumfordTateHopfIdeal
    (isFaithful_standardComodule ℚ d)
    ((linearlyReductiveCommHopfAlgProperty_iff ℚ _).mp
      (linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra ℚ d))
    (hs.deligneHom hℚ b) hMT

/-- **`MT(V)` on points, by finitely many Hodge tensors.** For a polarizable rational Hodge
structure `V` there are finitely many Hodge tensors such that, over every commutative `ℚ`-algebra
`A`, a point of `GL_V(A)` lies in `MT(V)(A)` exactly when it fixes each of them. -/
theorem exists_hodgeTensors_mem_quotientPointsSubgroup_iff :
    ∃ (m : ℕ) (t : Fin m → hs.hodgeTensors hℚ b),
      ∀ (A : Type*) [CommRing A] [Algebra ℚ A] (g : WithConv (coordinateHopfAlgebra ℚ d →ₐ[ℚ] A)),
        g ∈ quotientPointsSubgroup (coordinateHopfAlgebra ℚ d) (hs.mumfordTateHopfIdeal hℚ b)
            (CommAlgCat.of ℚ A) ↔
          ∀ i, Comodule.endOfPoint (TensorAlgebra ℚ ((Fin d → ℚ) × Module.Dual ℚ (Fin d → ℚ)))
            g.ofConv (1 ⊗ₜ[ℚ] ↑(t i)) = 1 ⊗ₜ[ℚ] ↑(t i) := by
  have hMT := hs.isLinearlyReductive_quotient_mumfordTateHopfIdeal hℚ b hpol
  rw [mumfordTateHopfIdeal_eq_mumfordTateHopfIdeal_deligneHom] at hMT
  -- `hs.hodgeTensors hℚ b` is the subalgebra of Hodge tensors of `h_V` by definition
  simp only [mumfordTateHopfIdeal_eq_mumfordTateHopfIdeal_deligneHom]
  exact DeligneTorus.exists_hodgeTensors_mem_quotientPointsSubgroup_iff
    (isFaithful_standardComodule ℚ d)
    ((linearlyReductiveCommHopfAlgProperty_iff ℚ _).mp
      (linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra ℚ d))
    (hs.deligneHom hℚ b) hMT

/-- **`MT(V)` on points, by all Hodge tensors.** For a polarizable rational Hodge structure `V`, a
point of `GL_V` with values in a commutative `ℚ`-algebra lies in `MT(V)` exactly when it fixes every
Hodge tensor of `V`. -/
theorem mem_quotientPointsSubgroup_mumfordTateHopfIdeal_iff {A : Type*} [CommRing A] [Algebra ℚ A]
    (g : WithConv (coordinateHopfAlgebra ℚ d →ₐ[ℚ] A)) :
    g ∈ quotientPointsSubgroup (coordinateHopfAlgebra ℚ d) (hs.mumfordTateHopfIdeal hℚ b)
        (CommAlgCat.of ℚ A) ↔
      ∀ t ∈ hs.hodgeTensors hℚ b,
        Comodule.endOfPoint (TensorAlgebra ℚ ((Fin d → ℚ) × Module.Dual ℚ (Fin d → ℚ))) g.ofConv
          (1 ⊗ₜ[ℚ] t) = 1 ⊗ₜ[ℚ] t := by
  have hMT := hs.isLinearlyReductive_quotient_mumfordTateHopfIdeal hℚ b hpol
  rw [mumfordTateHopfIdeal_eq_mumfordTateHopfIdeal_deligneHom] at hMT
  simp only [mumfordTateHopfIdeal_eq_mumfordTateHopfIdeal_deligneHom, hodgeTensors_def]
  exact DeligneTorus.mem_quotientPointsSubgroup_mumfordTateHopfIdeal_iff
    (isFaithful_standardComodule ℚ d)
    ((linearlyReductiveCommHopfAlgProperty_iff ℚ _).mp
      (linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra ℚ d))
    (hs.deligneHom hℚ b) hMT g

end TauCeti.Hodge.HodgeStructureOn
