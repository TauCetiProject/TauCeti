/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Homology.Unblocked
public import TauCeti.LowDimTopology.Heegaard.Grid.Minus.Differential

/-!
# The homology of the Heegaard diagram of a grid diagram with `X = 0`

Let `G` be an `n × n` grid diagram and `H` its multi-pointed genus-one Heegaard diagram
(`TauCeti.GridDiagram.heegaardRegionSystem`), whose basepoints are the `n` markings `O`, the
`w`'s, and the `n` markings `X`, the `z`'s, with Euler characteristic `1` on every square. Its full
differential records the multiplicity of a counted domain at each marking by its own variable.
Keeping the variable `V_c` of the `O`-marking of each column `c` and setting the variables of the
`X`-markings to `0` (`TauCeti.HeegaardRegionSystem.aevalFullDifferential`) gives the minus link
Floer differential of `H`, with domains counted in place of holomorphic disks: an
`𝔽₂[V₀, …, V_{n-1}]`-linear endomorphism of the free module on the generators. Under the
identification of grid states with generators it is the unblocked grid differential `∂⁻`, and so it
squares to zero (`TauCeti.GridDiagram.aevalFullDifferential_sumElim_X_zero_comp_domLCongr` and
`TauCeti.GridDiagram.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero`, in
`TauCeti.LowDimTopology.Heegaard.Grid.Minus.Differential`).

This file passes that identification to homology: the homology of the `X = 0` specialization is
the unblocked grid homology `GH⁻(G)` as a module over `𝔽₂[V₀, …, V_{n-1}]`
(`TauCeti.GridDiagram.aevalFullDifferentialHomologyEquivUnblockedHomology`), the class of a cycle
going to the class of the corresponding chain of grid states. So the action of the variables on
`GH⁻(G)` is that on the homology of `H`. In particular two variables whose `O`-markings lie on the
same component of the link act identically on the homology of `H`
(`TauCeti.GridDiagram.X_smul_aevalFullDifferentialHomology_eq_of_sameCycle`), the property which
lets the homology of a knot grid be read as a module over `𝔽₂[U]`.

The comparison is combinatorial: it identifies complexes whose differentials count index-one
domains. That each empty rectangle carries exactly one holomorphic disk modulo translation is
analytic and is not formalized here.

## Main definitions

* `TauCeti.GridDiagram.aevalFullDifferentialHomologyEquivUnblockedHomology`: the homology of the
  full differential with `X = 0` is `GH⁻(G)`.

## Main results

* `TauCeti.GridDiagram.aevalFullDifferentialHomologyEquivUnblockedHomology_mk` and its inverse
  form `aevalFullDifferentialHomologyEquivUnblockedHomology_symm_unblockedHomologyClass`: the
  identification on classes of cycles.
* `TauCeti.GridDiagram.X_smul_aevalFullDifferentialHomology_eq_of_sameCycle`: variables of the
  same component act identically on the homology.

## References

* C. Manolescu, P. Ozsváth and S. Sarkar, *A combinatorial description of knot Floer homology*,
  Ann. of Math. **169** (2009), [arXiv:math/0607691](https://arxiv.org/abs/math/0607691), §2,
  where the knot Floer complex of the multi-pointed Heegaard diagram of a grid diagram, with one
  variable for each `O`-marking, is identified with the grid complex.
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical Surveys
  and Monographs **208**, AMS, 2015, Chapter 4, for the unblocked grid complex and the action of
  the variables on `GH⁻` (Lemma 4.6.9).
-/

public section

open CategoryTheory MvPolynomial

namespace TauCeti

namespace GridDiagram

variable {n : ℕ} [NeZero n] (G : GridDiagram n)

local notation "𝔽" => ZMod 2

local notation "A" => MvPolynomial (Fin n) (ZMod 2)

/-- The identification of chains of grid states with chains of generators, over `𝔽₂[V]`. -/
local notation "ι" => Finsupp.domLCongr (M := A) (R := A) (gridStateEquivGenerator G)

/-- The values of the variables of the markings for the associated graded differential: `V_c` at
the `O`-marking of column `c`, and `0` at every `X`-marking. -/
local notation "g₀" => (Sum.elim MvPolynomial.X 0 : Fin n ⊕ Fin n → A)

/-! ### Homology -/

/-- **The homology of the Heegaard diagram of a grid diagram with `X = 0` is the unblocked grid
homology `GH⁻(G)`.** Under the identification of grid states with generators, the homology of the
full differential with the variable of each `O`-marking kept and those of the `X`-markings set to
`0` is `GH⁻(G)`, as a module over `𝔽₂[V₀, …, V_{n-1}]`. -/
noncomputable def aevalFullDifferentialHomologyEquivUnblockedHomology :
    (G.heegaardRegionSystem.aevalFullDifferential 1 g₀).homology
        G.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero ≃ₗ[A]
      G.unblockedHomology 𝔽 :=
  ((ι).homologyEquiv (G.unblockedDifferential_comp_self_eq_zero 𝔽)
      G.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero
      G.aevalFullDifferential_sumElim_X_zero_comp_domLCongr.symm).symm.trans
    (G.unblockedHomologyIso 𝔽).symm.toLinearEquiv

/-- The chain of grid states of a cycle of the full differential with `X = 0` is a cycle of the
unblocked grid differential. -/
theorem domLCongr_symm_mem_ker_unblockedDifferential
    {z : G.heegaardRegionSystem.Generator →₀ A}
    (hz : z ∈ LinearMap.ker (G.heegaardRegionSystem.aevalFullDifferential 1 g₀)) :
    (ι).symm z ∈ LinearMap.ker (G.unblockedDifferential 𝔽) := by
  have h := LinearMap.congr_fun G.aevalFullDifferential_sumElim_X_zero_comp_domLCongr ((ι).symm z)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
  rw [LinearMap.mem_ker] at hz ⊢
  apply (ι).injective
  rw [← h, hz, map_zero]

/-- The identification of the homology with `X = 0` with `GH⁻` sends the class of a cycle `z` to
the class of its chain of grid states. -/
@[simp]
theorem aevalFullDifferentialHomologyEquivUnblockedHomology_mk
    (z : LinearMap.ker (G.heegaardRegionSystem.aevalFullDifferential 1 g₀)) :
    G.aevalFullDifferentialHomologyEquivUnblockedHomology (Submodule.Quotient.mk z) =
      G.unblockedHomologyClass 𝔽
        ⟨(ι).symm z, G.domLCongr_symm_mem_ker_unblockedDifferential z.property⟩ := by
  apply (G.unblockedHomologyIso 𝔽).toLinearEquiv.injective
  rw [aevalFullDifferentialHomologyEquivUnblockedHomology, LinearEquiv.trans_apply,
    ← Iso.toLinearEquiv_symm, LinearEquiv.apply_symm_apply, Iso.toLinearEquiv_apply,
    unblockedHomologyIso_hom_unblockedHomologyClass, LinearEquiv.symm_apply_eq,
    LinearMap.homologyπ_apply, LinearEquiv.homologyEquiv_mk]
  congr 1
  exact Subtype.ext ((ι).apply_symm_apply _).symm

/-- The inverse identification sends the class in `GH⁻` of a cycle `z` of `∂⁻` to the class of
its chain of generators. -/
@[simp]
theorem aevalFullDifferentialHomologyEquivUnblockedHomology_symm_unblockedHomologyClass
    (z : LinearMap.ker (G.unblockedDifferential 𝔽)) :
    G.aevalFullDifferentialHomologyEquivUnblockedHomology.symm (G.unblockedHomologyClass 𝔽 z) =
      Submodule.Quotient.mk ⟨ι z, LinearMap.map_mem_ker_of_comp_eq _
        G.aevalFullDifferential_sumElim_X_zero_comp_domLCongr.symm z.property⟩ := by
  rw [LinearEquiv.symm_apply_eq, aevalFullDifferentialHomologyEquivUnblockedHomology_mk]
  congr 2
  exact Subtype.ext ((ι).symm_apply_apply _).symm

/-- **Variables of the same link component act identically on the homology with `X = 0`.** On the
homology of the full differential of the Heegaard diagram of a grid diagram with `X = 0`, the
variables of two `O`-markings whose columns lie on the same component of the link act identically.
-/
theorem X_smul_aevalFullDifferentialHomology_eq_of_sameCycle {c c' : Fin n}
    (h : G.componentPerm.SameCycle c c')
    (x : (G.heegaardRegionSystem.aevalFullDifferential 1 g₀).homology
      G.aevalFullDifferential_sumElim_X_zero_comp_self_eq_zero) :
    (MvPolynomial.X c : A) • x = (MvPolynomial.X c' : A) • x := by
  apply G.aevalFullDifferentialHomologyEquivUnblockedHomology.injective
  rw [map_smul, map_smul]
  exact X_smul_unblockedHomology_eq_of_sameCycle h _

end GridDiagram

end TauCeti
