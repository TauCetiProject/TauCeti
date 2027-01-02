/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AlgebraicInnerTwist.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.AlgebraicInnerTwist.Cohomology
public import TauCeti.Algebra.GroupWithZero.Units.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.KottwitzSet.Basic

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

For `F = ℂ` the isomorphism classes are in bijection with the central cocharacters of `G`
(`TauCeti.AlgebraicInnerTwist.isoClassEquivCentralCocharacter`). A central cocharacter `ν`
corresponds to the triple `(G, id, ν)` (`TauCeti.AlgebraicInnerTwist.ofCentralCocharacter`). The
group `G'` of every extended pure inner twist is isomorphic to `G`
(`TauCeti.AlgebraicInnerTwist.nonempty_form_iso`).

## Main definitions

* `TauCeti.ClassFieldTheory.WeilGroupReal.ExtendedPureInnerTwist H`,
  `TauCeti.ClassFieldTheory.WeilGroupComplex.ExtendedPureInnerTwist H`: the extended pure inner
  twists over `ℝ` and `ℂ` of the affine group `G` with coordinate Hopf algebra `H`.
* `TauCeti.ClassFieldTheory.WeilGroupReal.extendedPureInnerTwistOfJ`: the extended pure inner twist
  over `ℝ` of an isomorphism `ψ` and a pair `(ν, J)`.

## Main results

* `TauCeti.ClassFieldTheory.WeilGroupReal.extendedPureInnerTwist_nonempty_iso_iff`: isomorphism over
  `ℝ` in terms of the pairs `(ν, J)`.
* `TauCeti.ClassFieldTheory.WeilGroupReal.extendedPureInnerTwist_mapOver_mem_range_ofRational_iff`:
  the group `G'(ℝ)` as the group of the `g ∈ G(ℂ)` with `g J = J σ(g)`.
* `TauCeti.ClassFieldTheory.WeilGroupReal.extendedPureInnerTwistOfJ_iso_newtonPoint_apply_j`: an
  extended pure inner twist over `ℝ` is recovered from `ψ` and `(ν, J)`.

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

/-- **Isomorphism of extended pure inner twists over `ℝ`** in terms of the pairs `(ν, J)`: two
extended pure inner twists with the pairs `(ν, J)` and `(ν', J')` are isomorphic exactly when
`ν = ν'` and some `g ∈ G(ℂ)` satisfies `g J σ(g)⁻¹ = J'`. The cocharacters are equal, and not only
conjugate, because they are central. -/
theorem extendedPureInnerTwist_nonempty_iso_iff {P Q : ExtendedPureInnerTwist H} :
    Nonempty (P ≅ Q) ↔ P.cocycle.newtonPoint = Q.cocycle.newtonPoint ∧
      ∃ g : GaloisPoints ℝ H ℂ, g * P.cocycle.toCrossedCocycle j * (Complex.conjAe • g)⁻¹ =
        Q.cocycle.toCrossedCocycle j := by
  rw [AlgebraicInnerTwist.nonempty_iso_iff, AlgebraicInnerTwist.algebraicClass_def,
    AlgebraicInnerTwist.algebraicClass_def, kottwitzSet_mk_eq_mk_iff]
  simp only [P.smul_newtonPoint, exists_and_left]

/-- **The real points of an extended pure inner twist `(G', ψ, (ν, J))`**: the point `ψ(g)` of
`G'(ℂ)` is real exactly when `g J = J σ(g)`, where `σ` is complex conjugation. -/
theorem extendedPureInnerTwist_mapOver_mem_range_ofRational_iff (P : ExtendedPureInnerTwist H)
    {g : GaloisPoints ℝ H ℂ} : mapOver P.iso.hom g ∈ (ofRational ℝ P.form ℂ).range ↔
      g * P.cocycle.toCrossedCocycle j = P.cocycle.toCrossedCocycle j * Complex.conjAe • g := by
  rw [mem_range_ofRational_iff, ← FixedPoints.mem_subgroup,
    P.mapOver_iso_hom_mem_fixedPoints_iff, MulAction.mem_stabilizer_iff, ← mul_inv_eq_iff_eq_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ algebraicCocycle_ext_j (by simp) (by simpa using h)⟩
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
      conjIso_eq_refl_iff.mpr (isCentralPoint_ofCocharacter hν z)
    obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := exists_includeComplex_or_j_mul w
    · simp [hz]
    · have hσz : Complex.conjAe • ofCocharacter ν z = ofCocharacter ν (Complex.conjAe • z) := by
        rw [smul_ofCocharacter, hσν]
      simp [AlgebraicCocycle.apply_mul, hσz, hz, hψ]

end OfJ

/-- An extended pure inner twist `(G', ψ, b)` over `ℝ` is recovered from `ψ` and the pair `(ν, J)`
of `b`. -/
@[simp]
theorem extendedPureInnerTwistOfJ_iso_newtonPoint_apply_j (P : ExtendedPureInnerTwist H) :
    extendedPureInnerTwistOfJ P.iso P.cocycle.newtonPoint (P.cocycle.toCrossedCocycle j)
      (AlgebraicH1.isBasic_mk_iff.mp P.isBasic_mk_cocycle)
      (P.isBasic_mk_cocycle.scalarConjCocharacter_newtonPoint _)
      (algebraicCocycle_apply_j_mul_conj_smul_apply_j P.cocycle)
      (by simpa using P.scalarConj_iso j) = P :=
  AlgebraicInnerTwist.ext rfl HEq.rfl (algebraicCocycleOfJ_newtonPoint_apply_j P.cocycle)

end WeilGroupReal

namespace WeilGroupComplex

variable (H : _root_.CommHopfAlgCat.{0} ℂ)

/-- **The extended pure inner twists over `ℂ`** of the affine group `G` over `ℂ` with coordinate
Hopf algebra `H`: the triples `(G', ψ, b)` with an algebraic 1-cocycle `b` of the Weil group
`W_ℂ = ℂˣ` in `G(ℂ)`. -/
abbrev ExtendedPureInnerTwist : Type _ := AlgebraicInnerTwist extension H

end WeilGroupComplex

end TauCeti.ClassFieldTheory
