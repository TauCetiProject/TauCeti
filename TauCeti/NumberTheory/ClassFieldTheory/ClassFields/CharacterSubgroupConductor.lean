/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber
public import TauCeti.NumberTheory.NumberField.Cyclotomic.CharacterSubfield
import TauCeti.FieldTheory.IntermediateField.NormalSubfield.Basic

/-!
# The finite conductor of a cyclotomic subfield

For a subfield of a rational cyclotomic field, the finite class field conductor is computed
by the least common multiple of the conductors of its character group. In particular,
forming composita takes least common multiples of the finite conductors.

The comparison uses `nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd` and
`Subgroup.characterSubfield_le_iff_dirichletConductor_dvd`. See L. C. Washington,
*Introduction to Cyclotomic Fields*, Chapter 3, for the character-group description.
-/

public section

open IntermediateField IsCyclotomicExtension.Rat

namespace TauCeti.ClassFieldTheory

variable {N : ℕ} [NeZero N] {L : Type} [Field L] [NumberField L]
  [IsCyclotomicExtension {N} ℚ L] [IsAbelianGalois ℚ L]

omit [NeZero N] [IsCyclotomicExtension {N} ℚ L] in
/-- An intermediate field lies in an `m`-th cyclotomic subfield `F` exactly when its finite
conductor divides `m`. -/
theorem le_iff_absNorm_abelianConductor_finitePart_dvd (E F : IntermediateField ℚ L) (m : ℕ)
    [NeZero m] [IsCyclotomicExtension {m} ℚ F] :
    E ≤ F ↔ Ideal.absNorm (abelianConductor ℚ E).finitePart ∣ m := by
  rw [← nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd E m F]
  exact ⟨fun h ↦ ⟨inclusion h⟩, fun ⟨g⟩ ↦ le_of_algHom_of_normal le_rfl g⟩

/-- A cyclotomic subfield has finite conductor equal to the least common multiple of the
conductors of the characters that cut it out. -/
theorem absNorm_abelianConductor_finitePart_eq_dirichletConductor
    (E : IntermediateField ℚ L) :
    Ideal.absNorm (abelianConductor ℚ E).finitePart =
      (intermediateFieldEquivSubgroupChar N L ℂ E).dirichletConductor := by
  let Y := intermediateFieldEquivSubgroupChar N L ℂ E
  let f := Ideal.absNorm (abelianConductor ℚ E).finitePart
  have hfN : f ∣ N :=
    (nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd E N L).mp ⟨E.val⟩
  have hcriterion {m : ℕ} (hmN : m ∣ N) : f ∣ m ↔ Y.dirichletConductor ∣ m := by
    have : NeZero m := ⟨fun hm ↦ NeZero.ne N (Nat.eq_zero_of_zero_dvd (hm ▸ hmN))⟩
    have hζ := (IsCyclotomicExtension.zeta_spec N ℚ L).pow (NeZero.pos N)
      (Nat.div_mul_cancel hmN).symm
    let F := ℚ⟮IsCyclotomicExtension.zeta N ℚ L ^ (N / m)⟯
    have : IsCyclotomicExtension {m} ℚ F := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
    rw [← le_iff_absNorm_abelianConductor_finitePart_dvd E F m,
      ← Y.characterSubfield_le_iff_dirichletConductor_dvd F hmN, OrderIso.symm_apply_apply]
  exact Nat.dvd_antisymm ((hcriterion Y.dirichletConductor_dvd_level).mpr dvd_rfl)
    ((hcriterion hfN).mp dvd_rfl)

omit [NeZero N] [IsCyclotomicExtension {N} ℚ L] in
/-- The finite conductor of a compositum of abelian extensions of `ℚ` is the least common
multiple of their finite conductors. -/
theorem absNorm_abelianConductor_finitePart_sup (E F : IntermediateField ℚ L) :
    Ideal.absNorm (abelianConductor ℚ (E ⊔ F : IntermediateField ℚ L)).finitePart =
      (Ideal.absNorm (abelianConductor ℚ E).finitePart).lcm
        (Ideal.absNorm (abelianConductor ℚ F).finitePart) := by
  obtain ⟨n, hn, ⟨g⟩⟩ := kroneckerWeber L
  have : NeZero n := ⟨hn⟩
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  have := IsCyclotomicExtension.isAbelianGalois {n} ℚ (CyclotomicField n ℚ)
  rw [abelianConductor_eq_of_algEquiv ((E ⊔ F).equivMap g), IntermediateField.map_sup,
    abelianConductor_eq_of_algEquiv (E.equivMap g), abelianConductor_eq_of_algEquiv (F.equivMap g)]
  simp only [absNorm_abelianConductor_finitePart_eq_dirichletConductor (N := n), OrderIso.map_sup,
    Subgroup.dirichletConductor_sup]

end TauCeti.ClassFieldTheory
