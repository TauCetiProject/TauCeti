/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AlgebraicInnerTwist.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.AlgebraicInnerTwist.Cohomology
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.KottwitzSet.Basic
import TauCeti.Algebra.GroupWithZero.Units.Basic

/-!
# Extended pure inner twists over an archimedean local field

Let `F` be `ℝ` or `ℂ` and let `G` be an affine group over `F`. An **extended pure inner twist** of
`G` is a triple `(G', ψ, b)` of an affine group `G'` over `F`, an isomorphism `ψ : G_ℂ ≅ G'_ℂ`, and
an algebraic 1-cocycle `b = (ν, x)` of the Weil group `W_F` in `G(ℂ)`, such that
`ψ⁻¹ ∘ σ(ψ) = Ad(x(w))` if `w ∈ W_F` maps to `σ ∈ Gal(ℂ/F)`. This file applies the general theory of
`TauCeti.AlgebraicInnerTwist` to the two Weil groups. In particular the isomorphism classes embed in
the basic subset of Kottwitz's set `B(F, G)`
(`TauCeti.AlgebraicInnerTwist.isoClassToAlgebraicH1_injective`), and the automorphism group of
`(G', ψ, b)` is `G'(F)` (`TauCeti.AlgebraicInnerTwist.autEquiv`).

For `F = ℝ` the cocycle `b` is a pair `(ν, J)`, where `J = x(j)`. If `ν` is central, all relations
between `ψ` and `b` follow from the relation `σ(ψ) = ψ ∘ Ad(J)` for the complex conjugation `σ`.

For `F = ℂ` the isomorphism classes are in bijection with the central cocharacters of `G`.

## Main definitions

* `TauCeti.ClassFieldTheory.WeilGroupReal.ExtendedPureInnerTwist H`,
  `TauCeti.ClassFieldTheory.WeilGroupComplex.ExtendedPureInnerTwist H`: the extended pure inner
  twists over `ℝ` and `ℂ` of the affine group `G` with coordinate Hopf algebra `H`.
* `TauCeti.ClassFieldTheory.WeilGroupReal.extendedPureInnerTwistOfJ`: the extended pure inner twist
  over `ℝ` of an isomorphism `ψ` and a pair `(ν, J)`.
* `TauCeti.ClassFieldTheory.WeilGroupComplex.extendedPureInnerTwistOfCocharacter`: the extended pure
  inner twist `(G, id, ν)` over `ℂ` of a central cocharacter `ν`.
* `TauCeti.ClassFieldTheory.WeilGroupComplex.extendedPureInnerTwistEquiv`: the classification over
  `ℂ` by central cocharacters.

## Main results

* `TauCeti.ClassFieldTheory.WeilGroupReal.extendedPureInnerTwist_nonempty_iso_iff`: isomorphism over
  `ℝ` in terms of the pairs `(ν, J)`.
* `TauCeti.ClassFieldTheory.WeilGroupReal.extendedPureInnerTwist_mapOver_mem_range_ofRational_iff`:
  the group `G'(ℝ)` as the group of the `g ∈ G(ℂ)` with `g J = J σ(g)`.
* `TauCeti.ClassFieldTheory.WeilGroupComplex.extendedPureInnerTwist_nonempty_form_iso`: over `ℂ` the
  group `G'` is isomorphic to `G`.

## References

* T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018), §4, for the
  definition over `p`-adic fields.
* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014), §§2.3–2.7, §10,
  for the algebraic 1-cocycles, which take the place of isocrystals.
-/

public section

open CategoryTheory TauCeti.GaloisPoints TauCeti.CommHopfAlgCat
open scoped TensorProduct

namespace TauCeti.ClassFieldTheory

namespace WeilGroupReal

variable (H : _root_.CommHopfAlgCat.{0} ℝ)

/-- **The extended pure inner twists over `ℝ`** of the affine group `G` over `ℝ` with coordinate
Hopf algebra `H`: the triples `(G', ψ, b)` with an algebraic 1-cocycle `b` of the Weil group `W_ℝ`
in `G(ℂ)`. -/
abbrev ExtendedPureInnerTwist : Type _ := AlgebraicInnerTwist extension H

variable {H}

/-- **Isomorphism of extended pure inner twists over `ℝ`** in terms of the pairs `(ν, J)`: some
`g ∈ G(ℂ)` satisfies `g ν g⁻¹ = ν'` and `g J σ(g)⁻¹ = J'`. -/
theorem extendedPureInnerTwist_nonempty_iso_iff {P Q : ExtendedPureInnerTwist H} :
    Nonempty (P ≅ Q) ↔ P.cocycle.newtonPoint = Q.cocycle.newtonPoint ∧
      ∃ g : GaloisPoints ℝ H ℂ, g * P.cocycle.toCrossedCocycle j * (Complex.conjAe • g)⁻¹ =
        Q.cocycle.toCrossedCocycle j := by
  have hP (g : GaloisPoints ℝ H ℂ) : g • P.cocycle.newtonPoint = P.cocycle.newtonPoint :=
    smul_cocharacter_eq_self_of_isCentralPoint g <|
      AlgebraicH1.isBasic_mk_iff.mp P.isBasic_mk_cocycle
  rw [AlgebraicInnerTwist.nonempty_iso_iff, AlgebraicInnerTwist.algebraicClass_def,
    AlgebraicInnerTwist.algebraicClass_def, kottwitzSet_mk_eq_mk_iff]
  simp only [hP, exists_and_left]

/-- **The real points of an extended pure inner twist `(G', ψ, (ν, J))`**: the point `ψ(g)` of
`G'(ℂ)` is real exactly when `g J = J σ(g)`, where `σ` is complex conjugation. -/
theorem extendedPureInnerTwist_mapOver_mem_range_ofRational_iff (P : ExtendedPureInnerTwist H)
    {g : GaloisPoints ℝ H ℂ} : mapOver P.iso.hom g ∈ (ofRational ℝ P.form ℂ).range ↔
      g * P.cocycle.toCrossedCocycle j = P.cocycle.toCrossedCocycle j * Complex.conjAe • g := by
  have hν : g • P.cocycle.newtonPoint = P.cocycle.newtonPoint :=
    smul_cocharacter_eq_self_of_isCentralPoint g <|
      AlgebraicH1.isBasic_mk_iff.mp P.isBasic_mk_cocycle
  rw [mem_range_ofRational_iff, ← FixedPoints.mem_subgroup,
    P.mapOver_iso_hom_mem_fixedPoints_iff, MulAction.mem_stabilizer_iff, ← mul_inv_eq_iff_eq_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ algebraicCocycle_ext_j hν (by simpa using h)⟩
  simpa using congrArg (fun b ↦ b.toCrossedCocycle j) h

section OfJ

variable {G' : _root_.CommHopfAlgCat.{0} ℝ}
  (ψ : baseChange (K := ℂ) G' ≅ baseChange (K := ℂ) H)
  (ν : ℂ ⊗[ℝ] H →ₐc[ℂ] LaurentPolynomial ℂ) (J : GaloisPoints ℝ H ℂ)
  (hν : HopfAlgebra.IsCentralPoint (R := ℂ) (H := ℂ ⊗[ℝ] H) (WithConv.toConv ν.toAlgHom))
  (hσν : ν.scalarConjCocharacter Complex.conjAe = ν)
  (hJ : J * Complex.conjAe • J = ofCocharacter ν (-1))
  (hψ : ψ.hom.hom.scalarConj Complex.conjAe = (ψ.hom ≫ (conjIso J).hom).hom)

/-- **An extended pure inner twist over `ℝ` from its value at `j`**: let `ν` be a central
cocharacter of `G` with `σ(ν) = ν`, let `J ∈ G(ℂ)` with `J σ(J) = ν(-1)`, and let `ψ : G_ℂ ≅ G'_ℂ`
with `σ(ψ) = ψ ∘ Ad(J)`, where `σ` is complex conjugation. Then `(G', ψ, (ν, J))` is an extended
pure inner twist of `G`. -/
-- Exposed because the types of the other components depend on the component `form`.
@[expose, simps]
noncomputable def extendedPureInnerTwistOfJ : ExtendedPureInnerTwist H where
  form := G'
  iso := ψ
  cocycle := algebraicCocycleOfJ ν J hJ (by
    rw [hσν, smul_cocharacter_eq_self_of_isCentralPoint J hν])
  scalarConj_iso w := by
    have hz (z : ℂˣ) : conjIso (ofCocharacter ν z) = Iso.refl _ :=
      conjIso_eq_refl_iff.mpr (isCentralPoint_cocharacter_iff_forall_ofCocharacter.mp hν z)
    obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := exists_includeComplex_or_j_mul w
    · simp [hz]
    · have hσz : Complex.conjAe • ofCocharacter ν z = ofCocharacter ν (Complex.conjAe • z) := by
        rw [smul_ofCocharacter, hσν]
      simp [AlgebraicCocycle.apply_mul, hσz, hz, hψ]

end OfJ

end WeilGroupReal

namespace WeilGroupComplex

variable (H : _root_.CommHopfAlgCat.{0} ℂ)

/-- **The extended pure inner twists over `ℂ`** of the affine group `G` over `ℂ` with coordinate
Hopf algebra `H`: the triples `(G', ψ, b)` with an algebraic 1-cocycle `b` of the Weil group
`W_ℂ = ℂˣ` in `G(ℂ)`. -/
abbrev ExtendedPureInnerTwist : Type _ := AlgebraicInnerTwist extension H

variable {H}

/-- The extended pure inner twist `(G, id, ν)` over `ℂ` of a central cocharacter `ν` of `G`. -/
-- Exposed because the types of the other components depend on the component `form`.
@[expose, simps]
noncomputable def extendedPureInnerTwistOfCocharacter (ν : ℂ ⊗[ℂ] H →ₐc[ℂ] LaurentPolynomial ℂ)
    (hν : HopfAlgebra.IsCentralPoint (R := ℂ) (H := ℂ ⊗[ℂ] H) (WithConv.toConv ν.toAlgHom)) :
    ExtendedPureInnerTwist H where
  form := H
  iso := Iso.refl _
  cocycle := .ofCocharacter ν
  scalarConj_iso w := by
    have hw : conjIso (ofCocharacter ν w) = Iso.refl _ :=
      conjIso_eq_refl_iff.mpr (isCentralPoint_cocharacter_iff_forall_ofCocharacter.mp hν w)
    simp [hw]

variable (H) in
/-- **Extended pure inner twists over `ℂ` are classified by the central cocharacters of `G`**: the
isomorphism class of `(G', ψ, b)` corresponds to the Newton point of `b`. -/
noncomputable def extendedPureInnerTwistEquiv :
    Quotient (isIsomorphicSetoid (ExtendedPureInnerTwist H)) ≃
      {ν : ℂ ⊗[ℂ] H →ₐc[ℂ] LaurentPolynomial ℂ //
        HopfAlgebra.IsCentralPoint (R := ℂ) (H := ℂ ⊗[ℂ] H) (WithConv.toConv ν.toAlgHom)} where
  toFun := Quotient.lift
    (fun P ↦ ⟨P.cocycle.newtonPoint, AlgebraicH1.isBasic_mk_iff.mp P.isBasic_mk_cocycle⟩)
    fun _ _ ⟨e⟩ ↦ Subtype.ext (AlgebraicInnerTwist.Hom.newtonPoint_eq e.hom)
  invFun ν := Quotient.mk _ (extendedPureInnerTwistOfCocharacter ν.val ν.property)
  left_inv := by
    rintro ⟨P⟩
    refine Quotient.sound (AlgebraicInnerTwist.nonempty_iso_iff.mpr ?_)
    rw [AlgebraicInnerTwist.algebraicClass_def, AlgebraicInnerTwist.algebraicClass_def]
    exact congrArg AlgebraicH1.mk <| AlgebraicCocycle.newtonPoint_bijective.injective <|
      AlgebraicCocycle.newtonPoint_ofCocharacter _
  right_inv ν := Subtype.ext (by simp)

@[simp]
theorem coe_extendedPureInnerTwistEquiv_mk (P : ExtendedPureInnerTwist H) :
    (extendedPureInnerTwistEquiv H (Quotient.mk _ P)).val = P.cocycle.newtonPoint :=
  (rfl)

@[simp]
theorem extendedPureInnerTwistEquiv_symm_apply
    (ν : {ν : ℂ ⊗[ℂ] H →ₐc[ℂ] LaurentPolynomial ℂ //
      HopfAlgebra.IsCentralPoint (R := ℂ) (H := ℂ ⊗[ℂ] H) (WithConv.toConv ν.toAlgHom)}) :
    (extendedPureInnerTwistEquiv H).symm ν =
      Quotient.mk _ (extendedPureInnerTwistOfCocharacter ν.val ν.property) :=
  (rfl)

/-- Over `ℂ` the group underlying an extended pure inner twist of `G` is isomorphic to `G`. -/
theorem extendedPureInnerTwist_nonempty_form_iso (P : ExtendedPureInnerTwist H) :
    Nonempty (P.form ≅ H) := by
  obtain ⟨e⟩ := Quotient.exact ((extendedPureInnerTwistEquiv H).symm_apply_apply (Quotient.mk _ P))
  exact ⟨AlgebraicInnerTwist.Hom.iso e.hom⟩

end WeilGroupComplex

end TauCeti.ClassFieldTheory
