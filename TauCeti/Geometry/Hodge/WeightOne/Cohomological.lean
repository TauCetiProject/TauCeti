/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.Dual.Basic
public import TauCeti.Geometry.Hodge.WeightOne.Homological

/-!
# The cohomological Hodge structure of a lattice with a complex structure

For a complex torus `V_ℝ / Λ` with complex structure `J`, the lattice `Λ = H₁` carries the
homological Hodge structure `TauCeti.AlmostComplexStructure.RiemannForm.homological` of weight
`-1`, with Weil operator `C = -J`. Its dual, carried by `H¹ = Hom(Λ, ℤ)`, is the **cohomological**
Hodge structure of weight one (`TauCeti.AlmostComplexStructure.RiemannForm.cohomological`). Its
filtration step `F¹` is the annihilator of the `-i`-eigenspace of `J`, that is the complex-linear
functionals on `(V_ℝ, J)`, and its Weil operator is the transpose of `J`.

The construction follows the Stanford VIGRE notes, *Complex theory of abelian varieties*,
Definitions 1.13–1.14.

## Main declarations

* `TauCeti.AlmostComplexStructure.RiemannForm.cohomological`: the weight-one structure on
  `Hom(Λ, ℤ)`, the dual of the homological structure.
* `TauCeti.AlmostComplexStructure.RiemannForm.cohomological_F`: its Hodge filtration.
* `TauCeti.AlmostComplexStructure.RiemannForm.cohomological_piece_one`,
  `TauCeti.AlmostComplexStructure.RiemannForm.cohomological_piece_zero`: `H^{1,0}` and `H^{0,1}`
  are the annihilators of the `-i`- and `+i`-eigenspaces of `J`.
* `TauCeti.AlmostComplexStructure.RiemannForm.cohomological_weilOperator`: its Weil operator is
  the transpose of `J`.
* `TauCeti.AlmostComplexStructure.RiemannForm.two_mul_cohomological_hodgeNumber`: its nonzero Hodge
  numbers are half the rank of `Λ`.
* `TauCeti.AlmostComplexStructure.RiemannForm.cohomologicalHom`: the transpose of an integral map
  whose real extension is complex linear is a morphism of cohomological Hodge structures,
  compatibly with identities and composites.
-/

public section

namespace TauCeti.AlmostComplexStructure

open scoped TensorProduct

universe u v

variable {V : Type u} {Vℂ : Type v}
variable [AddCommGroup V] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℂ : V →ₗ[ℤ] Vℂ}

namespace RiemannForm

variable (J : AlmostComplexStructure (Hodge.Realification V)) (hℂ : IsBaseChange ℂ ιℂ)
variable [Module.Free ℤ V] [Module.Finite ℤ V]

/-- The **cohomological Hodge structure** of a lattice with a complex structure `J` on its
realification: the weight-one structure on `H¹ = Hom(Λ, ℤ)` dual to the homological structure on
`Λ = H₁`. Its step `F¹` is the annihilator of the `-i`-eigenspace of `J` (`cohomological_F`) and
its Weil operator is the transpose of `J` (`cohomological_weilOperator`). -/
noncomputable def cohomological :
    Hodge.HodgeStructure (Hodge.isBaseChange_dualLatticeMap hℂ) 1 :=
  (homological J hℂ).dual

/-- The cohomological structure is the dual of the homological structure. -/
theorem cohomological_def : cohomological J hℂ = (homological J hℂ).dual :=
  (rfl)

/-- The Hodge filtration of the cohomological structure is top in degrees at most zero, the
annihilator of the `-i`-eigenspace of `J` in degree one, and bottom above. -/
@[simp]
theorem cohomological_F (p : ℤ) :
    (cohomological J hℂ).F p = if p ≤ 0 then ⊤ else if p = 1 then
      (Module.End.eigenspace (J.latticeComplexification hℂ) (-Complex.I)).dualAnnihilator
      else ⊥ := by
  rw [cohomological_def, Hodge.HodgeStructure.dual_F, Hodge.HodgeStructureOn.dual_F,
    homological_F]
  split_ifs <;> first
    | (exfalso; omega)
    | rfl
    | simp

/-- The step `F¹` of the cohomological structure is the annihilator of the `-i`-eigenspace
of `J`: the functionals that are complex linear for `J`. -/
theorem cohomological_F_one :
    (cohomological J hℂ).F 1 =
      (Module.End.eigenspace (J.latticeComplexification hℂ) (-Complex.I)).dualAnnihilator := by
  simp

/-- The component `H^{1,0}` of the cohomological structure is the annihilator of the
`-i`-eigenspace of `J`: the functionals that are complex linear for `J`. -/
@[simp]
theorem cohomological_piece_one :
    (cohomological J hℂ).piece 1 =
      (Module.End.eigenspace (J.latticeComplexification hℂ) (-Complex.I)).dualAnnihilator := by
  rw [cohomological_def, Hodge.HodgeStructure.dual_piece, Hodge.HodgeStructureOn.dual_piece,
    Hodge.HodgeStructureOn.conjF_def]
  simp

/-- The component `H^{0,1}` of the cohomological structure is the annihilator of the
`+i`-eigenspace of `J`: the functionals that are conjugate linear for `J`. -/
@[simp]
theorem cohomological_piece_zero :
    (cohomological J hℂ).piece 0 =
      (Module.End.eigenspace (J.latticeComplexification hℂ) Complex.I).dualAnnihilator := by
  have hconj : (homological J hℂ).conjF 0 =
      Module.End.eigenspace (J.latticeComplexification hℂ) Complex.I := by
    rw [← homological_piece_neg_one, Hodge.HodgeStructureOn.piece_def, homological_F]
    simp
  rw [cohomological_def, Hodge.HodgeStructure.dual_piece, Hodge.HodgeStructureOn.dual_piece]
  simp [hconj]

/-- Every Hodge component of the cohomological structure other than `H^{1,0}` and `H^{0,1}`
vanishes. -/
theorem cohomological_piece_eq_bot {p : ℤ} (hp : p ≠ 0) (hp' : p ≠ 1) :
    (cohomological J hℂ).piece p = ⊥ := by
  by_cases hneg : p < 0
  · exact (cohomological J hℂ).piece_eq_bot_of_F_eq_top (a := 0) (by simp) hneg
  · exact (cohomological J hℂ).piece_eq_bot_of_F_eq_bot (b := 2) (by simp) (by omega)

/-- **The Weil operator of the cohomological structure is the transpose of `J`.** It is the
transpose of the inverse of the homological Weil operator `C = -J`, and `(-J)⁻¹ = J`. -/
@[simp]
theorem cohomological_weilOperator :
    (cohomological J hℂ).weilOperator = (J.latticeComplexification hℂ).dualMap := by
  rw [cohomological_def, Hodge.HodgeStructure.dual_weilOperator]
  congr 1
  ext x
  simp

/-- **The Hodge numbers of the cohomological structure**: `h^{1,0} = h^{0,1}` is half the rank of
the lattice, and all other Hodge numbers vanish. -/
theorem two_mul_cohomological_hodgeNumber (p : ℤ) :
    2 * (cohomological J hℂ).hodgeNumber p =
      if p = 0 ∨ p = 1 then Module.finrank ℤ V else 0 := by
  have hfin : Module.Finite ℂ Vℂ := hℂ.finite
  have hrank : Module.finrank ℂ Vℂ = Module.finrank ℤ V := hℂ.finrank_eq_of_free
  split_ifs with hp
  · obtain ⟨q, hq, hpiece⟩ : ∃ q : ℤ, (q = -1 ∨ q = 0) ∧
        (cohomological J hℂ).piece p = ((homological J hℂ).piece q).dualAnnihilator := by
      obtain rfl | rfl := hp
      · exact ⟨-1, by simp, by rw [cohomological_piece_zero, homological_piece_neg_one]⟩
      · exact ⟨0, by simp, by rw [cohomological_piece_one, homological_piece_zero]⟩
    have h := two_mul_homological_hodgeNumber J hℂ q
    rw [ite_eq_left hq, Hodge.HodgeStructureOn.hodgeNumber_def] at h
    have h' := Subspace.finrank_add_finrank_dualAnnihilator_eq ((homological J hℂ).piece q)
    rw [Hodge.HodgeStructureOn.hodgeNumber_def, hpiece]
    omega
  · rw [not_or] at hp
    rw [Hodge.HodgeStructureOn.hodgeNumber_def, cohomological_piece_eq_bot J hℂ hp.1 hp.2,
      finrank_bot, mul_zero]

section Hom

variable {V' V'' Vℂ' Vℂ'' : Type*} [AddCommGroup V'] [AddCommGroup Vℂ']
  [Module ℂ Vℂ'] [AddCommGroup V''] [AddCommGroup Vℂ''] [Module ℂ Vℂ'']
  [Module.Free ℤ V'] [Module.Finite ℤ V'] [Module.Free ℤ V''] [Module.Finite ℤ V'']
  {ιℂ' : V' →ₗ[ℤ] Vℂ'} {ιℂ'' : V'' →ₗ[ℤ] Vℂ''}
  {J : AlmostComplexStructure (Hodge.Realification V)}
  {J' : AlmostComplexStructure (Hodge.Realification V')}
  {J'' : AlmostComplexStructure (Hodge.Realification V'')}
  (hℂ : IsBaseChange ℂ ιℂ) (hℂ' : IsBaseChange ℂ ιℂ') (hℂ'' : IsBaseChange ℂ ιℂ'')

/-- **The cohomological Hodge morphism of a complex-linear lattice map.** The transpose
`Hom(V', ℤ) → Hom(V, ℤ)` of an integral linear map `f : V → V'` whose real extension is complex
linear for `J` and `J'` is a morphism of the cohomological Hodge structures. -/
noncomputable def cohomologicalHom (f : V →ₗ[ℤ] V')
    (hf : IsComplexLinearMap J J' (f.baseChange ℝ)) :
    Hodge.HodgeStructure.Hom (cohomological J' hℂ') (cohomological J hℂ) :=
  (homologicalHom hℂ hℂ' f hf).dualMap

/-- The integral map underlying `cohomologicalHom` is the transpose of the given one. -/
@[simp]
theorem cohomologicalHom_toIntLinearMap (f : V →ₗ[ℤ] V')
    (hf : IsComplexLinearMap J J' (f.baseChange ℝ)) :
    (cohomologicalHom hℂ hℂ' f hf).toIntLinearMap = f.dualMap :=
  (Hodge.HodgeStructure.Hom.dualMap_toIntLinearMap _).trans <| by
    rw [homologicalHom_toIntLinearMap]

/-- The identity of `V` gives the identity Hodge morphism of `cohomological J`. -/
@[simp]
theorem cohomologicalHom_id :
    cohomologicalHom hℂ hℂ LinearMap.id (isComplexLinearMap_baseChange_id J) =
      Hodge.HodgeStructure.Hom.id _ :=
  Hodge.HodgeStructure.Hom.ext fun _ ↦ by simp

/-- The cohomological Hodge morphism of a composite is the composite of the Hodge morphisms in the
opposite order. -/
theorem cohomologicalHom_comp {f : V →ₗ[ℤ] V'} {g : V' →ₗ[ℤ] V''}
    (hf : IsComplexLinearMap J J' (f.baseChange ℝ))
    (hg : IsComplexLinearMap J' J'' (g.baseChange ℝ)) :
    cohomologicalHom hℂ hℂ'' (g ∘ₗ f) (isComplexLinearMap_baseChange_comp hg hf) =
      (cohomologicalHom hℂ hℂ' f hf).comp (cohomologicalHom hℂ' hℂ'' g hg) :=
  Hodge.HodgeStructure.Hom.ext fun _ ↦ by simp [LinearMap.dualMap_comp_dualMap]

end Hom

end RiemannForm

end TauCeti.AlmostComplexStructure
