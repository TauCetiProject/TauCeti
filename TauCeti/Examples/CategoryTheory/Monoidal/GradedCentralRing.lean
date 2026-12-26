/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.GradedCentralRing.Commutativity

/-!
# A graded central ring with the commutation relation of the quantum torus

Let `C` be a braided monoidal category and `q` an automorphism of its unit. The constant family
`m ↦ 𝟙_ C` over `ℤ × ℤ` is a monoidal functor for the structure maps
`𝟙_ C ⊗ 𝟙_ C ≅ 𝟙_ C ⟶ 𝟙_ C` given by `q ^ (m.1 * n.2)`. Its graded central ring has homogeneous
elements `x` of degree `(1, 0)` and `y` of degree `(0, 1)` with `x * y = q * (y * x)`, the relation
that defines the quantum torus. That the ring is isomorphic to a quantum torus over `End (𝟙_ C)` is
the motivation for the name of the family, and is not proved here.

So the sign function of a graded central ring can have values other than `1` and `-1`, although all
objects of the family are the unit. The example also fixes the direction of the sign. The
braiding `φ m ⊗ φ n ⟶ φ n ⊗ φ m`, read as an endomorphism of `φ (m + n)`, is the action of the
_inverse_ of the sign: here it is `q⁻¹` for `m = (1, 0)` and `n = (0, 1)`.

## Main declarations

* `TauCeti.Examples.quantumTorusFamily q`: the family, with a `Monoidal` instance;
* `TauCeti.Examples.braidingSign_quantumTorusFamily`: its sign function is
  `q ^ (m.1 * n.2 - m.2 * n.1)`;
* `TauCeti.Examples.of_mul_of_quantumTorusFamily`: the relation `x * y = q * (y * x)`.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.Examples

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The constant family with value `𝟙_ C` over `ℤ × ℤ`. Its structure maps are twisted by the
automorphism `q` of the unit. -/
@[expose]
def quantumTorusFamily (_q : Aut (𝟙_ C)) : Discrete (ℤ × ℤ) ⥤ C := (Functor.const _).obj (𝟙_ C)

/-- The structure maps of the family are the unitor followed by `q ^ (m.1 * n.2)`. -/
def quantumTorusFamilyCore (q : Aut (𝟙_ C)) : (quantumTorusFamily q).CoreMonoidal where
  εIso := Iso.refl _
  μIso m n := λ_ (𝟙_ C) ≪≫ (q ^ (m.as.1 * n.as.2)).asIso
  μIso_hom_natural_left {m m'} f n := by
    obtain rfl : m = m' := Discrete.ext (Discrete.eq_of_hom f)
    simp [quantumTorusFamily]
  μIso_hom_natural_right {m m'} n f := by
    obtain rfl : m = m' := Discrete.ext (Discrete.eq_of_hom f)
    simp [quantumTorusFamily]
  associativity m n p := by
    have h : q ^ ((m.as.1 + n.as.1) * p.as.2) * q ^ (m.as.1 * n.as.2) =
        q ^ (m.as.1 * (n.as.2 + p.as.2)) * q ^ (n.as.1 * p.as.2) := by
      rw [← zpow_add, ← zpow_add]
      ring_nf
    have h' := congrArg (fun a : Aut (𝟙_ C) ↦ a.asIso.hom) h
    simp only [Aut.mul_asIso, Iso.trans_hom] at h'
    have hu : (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = 𝟙 _ := by simp [← unitors_equal]
    simp [quantumTorusFamily, unitors_equal, h', reassoc_of% hu]
  left_unitality m := by simp [quantumTorusFamily]
  right_unitality m := by simp [quantumTorusFamily, ← unitors_equal]

instance (q : Aut (𝟙_ C)) : (quantumTorusFamily q).Monoidal :=
  (quantumTorusFamilyCore q).toMonoidal

/-- The unit map of the family is the identity. -/
theorem discreteε_quantumTorusFamily (q : Aut (𝟙_ C)) :
    (quantumTorusFamily q).discreteε = 𝟙 (𝟙_ C) := by
  rw [Functor.discreteε_def, Functor.CoreMonoidal.toMonoidal_toLaxMonoidal,
    Functor.CoreMonoidal.toLaxMonoidal_ε]
  simp [quantumTorusFamilyCore, quantumTorusFamily]

/-- The structure map `φ m ⊗ φ n ⟶ φ k` of the family is the unitor followed by
`q ^ (m.1 * n.2)`. -/
theorem discreteμ_quantumTorusFamily (q : Aut (𝟙_ C)) {m n k : ℤ × ℤ} (h : m + n = k) :
    (quantumTorusFamily q).discreteμ h =
      (λ_ (𝟙_ C)).hom ≫ (q ^ (m.1 * n.2)).asIso.hom := by
  rw [Functor.discreteμ_def, Functor.CoreMonoidal.toMonoidal_toLaxMonoidal,
    Functor.CoreMonoidal.toLaxMonoidal_μ]
  simp [quantumTorusFamilyCore, quantumTorusFamily]

section Braided

variable [BraidedCategory C] (q : Aut (𝟙_ C))

/-- The sign function of the family is `q ^ (m.1 * n.2 - m.2 * n.1)`. -/
theorem braidingSign_quantumTorusFamily (m n : ℤ × ℤ) :
    (GradedCentralRing.braidingSign (quantumTorusFamily q) m n : End (𝟙_ C)) =
      Aut.toEnd (q ^ (m.1 * n.2 - m.2 * n.1)) := by
  symm
  rw [GradedCentralRing.eq_braidingSign_iff _ rfl (add_comm n m), discreteμ_quantumTorusFamily,
    discreteμ_quantumTorusFamily]
  have hβ : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by simp [← unitors_equal]
  have h : q ^ (m.1 * n.2) = q ^ (m.1 * n.2 - m.2 * n.1) * q ^ (n.1 * m.2) := by
    rw [← zpow_add]
    ring_nf
  -- The objects of the family are the unit by definition.
  have he (r : End (𝟙_ C)) :
      (scalarRightHom ((quantumTorusFamily q).obj ⟨m + n⟩) r).asHom = r.asHom :=
    congrArg End.asHom (DFunLike.congr_fun scalarRightHom_tensorUnit r)
  rw [he, h]
  simp [quantumTorusFamily, hβ]

variable [Preadditive C]

/-- The relation `x * y = q * (y * x)` of the quantum torus, for the elements `x` of degree `(1, 0)`
and `y` of degree `(0, 1)` given by the identity of the unit. -/
theorem of_mul_of_quantumTorusFamily :
    let x := GradedCentralRing.of (quantumTorusFamily q) (1, 0) (𝟙 (𝟙_ C))
    let y := GradedCentralRing.of (quantumTorusFamily q) (0, 1) (𝟙 (𝟙_ C))
    x * y = GradedCentralRing.scalarRingHom (quantumTorusFamily q) (Aut.toEnd q) * (y * x) := by
  intro _ _
  simpa [braidingSign_quantumTorusFamily] using
    GradedCentralRing.of_mul_of_eq_sign_mul (quantumTorusFamily q) (m := (1, 0)) (n := (0, 1))
      (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C))

end Braided

end TauCeti.Examples
