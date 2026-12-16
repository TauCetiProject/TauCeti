/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.FreeLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic

/-!
# Dimensions at residue levels

For a family of distinct places whose conjugates all lie outside the family, the level index
equals the index of the residue subgroup. When the level has trivial class stabilizers, this
computes the dimension of algebraic modular forms from the mass at integral level.
-/

public section

open IsDedekindDomain IsLocalRing Matrix Module NumberField

namespace TauCeti.FramedHermitianSpace

/-- For a family of distinct places whose conjugates all lie outside the family, suppose the
residue level has trivial class stabilizers. The dimension of its algebraic modular forms of
trivial level character is the index of the residue subgroup times the integral-level mass
times the coefficient dimension. -/
theorem finrank_algebraicModularFormsOfLevel_residueLevel
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {sign : ι → ℤˣ} (V : FramedHermitianSpace E sign)
    {k W : Type*} [CommSemiring k] [StrongRankCondition k] [AddCommMonoid W] [Module k W]
    [Module.Free k W] (ρ : Representation k (infiniteAdelicUnitaryGroup E sign) W)
    {σ : Type*} [Finite σ] (w : σ → HeightOneSpectrum (𝓞 E))
    (H : Subgroup (∀ j, GL ι (ResidueField ((w j).adicCompletionIntegers E))))
    (hw : Function.Injective w) (hconj : ∀ i j, (w i).conjPlace ≠ w j)
    (hfree : ∀ g, mackeySubgroup g (residueLevel E ι w H) V.finiteRationalPoints = ⊥) :
    (finrank k (V.algebraicModularFormsOfLevel ρ (residueLevel E ι w H) 1) : ℚ) =
      H.index * orbitMass (integralAdelicUnitaryGroup E ι)
        (finiteAdelicUnitaryGroup E ι ⧸ V.finiteRationalPoints) * finrank k W := by
  let K := residueLevel E ι w H
  have hK : IsUnitaryLevel K := isUnitaryLevel_residueLevel (Set.finite_range w)
  have : K.IsFiniteRelIndex (integralAdelicUnitaryGroup E ι) := ⟨hK.relIndex_ne_zero⟩
  rw [V.finrank_algebraicModularFormsOfLevel_eq_relIndex_mul_orbitMass_mul ρ
    hK.le_integralAdelicUnitaryGroup hK.isOpen hfree, relIndex_residueLevel hw hconj]

end TauCeti.FramedHermitianSpace
