/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Isomonodromy
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.OperFamily
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.OperFiber
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.SpecialLinear

/-!
# Lifts of the critical categories of opers over Artinian coefficients

Let `K` be a field of characteristic zero, and let `Û` be the completed enveloping algebra for the
Lie algebra of `SL₂` at the critical level, with center `Z`. For a local Artinian `K`-algebra `R`
with residue field `K`, let `Γ_R` be the isomonodromy groupoid of `PGL₂`-opers over `R`: its objects
are the Laurent series `q ∈ R⸨X⸩`, the coordinates of the connections `d + [[0, q], [1, 0]] dt`, and
its arrows are the gauge transformations in `PGL₂(R⸨X⸩)` between these connections, which need not
preserve the oper structure. The central characters `χ_q : Z → R` are compatible with maps of
coefficients, so the critical categories `C_R(q)` form a family over the groupoids `Γ_R`.

In the local geometric Langlands correspondence it is conjectured that `C_K(q)` depends only on the
connection of `q`, up to equivalences which are coherent and equivariant for the loop group. This
file defines the types of such data in families over Artinian coefficients.

* `TauCeti.CurrentAlgebra.ArtinianOperLift`: functors `C_R(q) ⥤ C_R(q')` for all `R` and all arrows
  `q ⟶ q'` of `Γ_R`, coherently compatible with composition, with the twists by loops of `SL₂` with
  coefficients in `R` and with base change in `R`, and linear over `R`.
* `TauCeti.CurrentAlgebra.JetOperLift n`: the same data for the algebras `R` whose maximal ideal has
  `(n + 1)`-st power zero. The case `n = 2`, where the maximal ideal has cube zero, is that of
  two-jets.

The first restricts to the second (`TauCeti.CurrentAlgebra.ArtinianLift.toJetLift`), and has a value
at the point `K` (`TauCeti.CurrentAlgebra.ArtinianLift.toPointLift`), which is a coherent system of
equivariant functors between the categories attached to the opers over `K`. That the two types are
nonempty is stated as the propositions `TauCeti.CurrentAlgebra.ArtinianOperLiftConjecture` and
`TauCeti.CurrentAlgebra.JetOperLiftConjecture`, which are not proved here. They have consequences
for the categories themselves: isomorphic families of opers, for instance any two families without a
pole, would have linearly equivalent critical categories.

## Main results

* `TauCeti.CurrentAlgebra.map_comp_artinianOperCharacter`: the characters `χ_q` are compatible with
  the maps of the groupoids `Γ_R`.
* `TauCeti.CurrentAlgebra.residueCharacter_artinianOperCharacter_artinianOper`: over the residue
  field they are the central characters of the opers over `K`.
* `TauCeti.CurrentAlgebra.ArtinianOperLiftConjecture.jet`: the first conjecture implies the second.
* `TauCeti.CurrentAlgebra.JetOperLiftConjecture.exists_linear_equivalence`,
  `TauCeti.CurrentAlgebra.ArtinianOperLiftConjecture.exists_linear_equivalence`: under either
  conjecture, isomorphic families of opers have linearly equivalent critical categories.
* `TauCeti.CurrentAlgebra.isIsomorphic_artinianOper_ofPowerSeries`: families of opers without a pole
  are isomorphic.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of modules whose central character varies over a commutative base.
* Edward Frenkel, *Langlands Correspondence for Loop Groups* (2007), §10.1, Conjecture 10.1.2, and
  §10.3, Conjecture 10.3.10, for the conjectural equivalences between the categories attached to
  opers with isomorphic connections.
-/

public section

noncomputable section

open CategoryTheory Derivation
open TauCeti.Deformation TauCeti.ProjectiveGeneralLinear TauCeti.SpecialLinear
open scoped LaurentSeries PowerSeries TensorProduct ModuleCat.Algebra

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

universe u

/-! ### Opers over Artinian coefficients -/

/-- **The isomonodromy groupoids of `PGL₂`-opers over Artinian coefficients**: the groupoid of
Laurent series over `R`, as `PGL₂`-opers in canonical form, and gauge transformations in
`PGL₂(R⸨X⸩)`, functorially in the local Artinian `K`-algebra `R` with residue field `K`. -/
abbrev artinianOperGroupoid (K : Type u) [Field K] : ArtinLocalAlg K K ⥤ Cat.{u, u} :=
  ArtinLocalAlg.forget K K ⋙ operTangentIsomonodromyGroupoidFunctor.{u, u} K ⋙ Grpd.forgetToCat

/-- The family of opers over `R` with coordinate `q ∈ R⸨X⸩`, as an object of
`TauCeti.CurrentAlgebra.artinianOperGroupoid`. -/
abbrev artinianOper {K : Type u} [Field K] {R : ArtinLocalAlg K K}
    (q : ((ArtinLocalAlg.forget K K).obj R)⸨X⸩) : (artinianOperGroupoid K).obj R :=
  IsomonodromyGroupoid.objEquiv
    (relativeLaurentSeriesDerivation K ((ArtinLocalAlg.forget K K).obj R)) (operTangent K) q

/-- A map `f : R ⟶ S` of coefficients carries the family of opers with coordinate `q` to the family
with coordinate `f q`. -/
theorem artinianOperGroupoid_map_obj_artinianOper {K : Type u} [Field K] {R S : ArtinLocalAlg K K}
    (f : R ⟶ S) (q : ((ArtinLocalAlg.forget K K).obj R)⸨X⸩) :
    ((artinianOperGroupoid K).map f).toFunctor.obj (artinianOper q) =
      artinianOper (HahnSeries.mapAlgHom ((ArtinLocalAlg.forget K K).map f).hom q) :=
  operTangentIsomonodromyGroupoidFunctor_map_obj_objEquiv _ q

/-- **Families of opers without a pole are isomorphic**: for power series `q` and `q'` over `R`,
some loop in `PGL₂(R⸨X⸩)` carries the connection of the family with coordinate `q` to that of the
family with coordinate `q'`. -/
theorem isIsomorphic_artinianOper_ofPowerSeries {K : Type u} [Field K] [CharZero K]
    {R : ArtinLocalAlg K K} (q q' : ((ArtinLocalAlg.forget K K).obj R)⟦X⟧) :
    IsIsomorphic (artinianOper (q : ((ArtinLocalAlg.forget K K).obj R)⸨X⸩))
      (artinianOper (q' : ((ArtinLocalAlg.forget K K).obj R)⸨X⸩)) :=
  letI : Algebra ℚ ((ArtinLocalAlg.forget K K).obj R) := Algebra.compHom _ (algebraMap ℚ K)
  isIsomorphic_objEquiv_ofPowerSeries q q'

variable {K : Type u} [Field K] [CharZero K] {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}
  (hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2))))
  (hΦs : Φ.IsSymm) {a : K}
  (h : (2 * a) • Φ =
    killingForm K (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2))))

/-- **The central characters of families of opers over Artinian coefficients**: the character
`χ_q : Z → R` of the critical center, for the coordinate `q ∈ R⸨X⸩` of the family `p`. -/
def artinianOperCharacter (R : ArtinLocalAlg K K) (p : (artinianOperGroupoid K).obj R) :
    Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] (ArtinLocalAlg.forget K K).obj R :=
  specialLinearTwoOperCharacter h ((IsomonodromyGroupoid.objEquiv
    (relativeLaurentSeriesDerivation K ((ArtinLocalAlg.forget K K).obj R)) (operTangent K)).symm p)

/-- The character of the family with coordinate `q` is `χ_q`. -/
@[simp]
theorem artinianOperCharacter_artinianOper {R : ArtinLocalAlg K K}
    (q : ((ArtinLocalAlg.forget K K).obj R)⸨X⸩) :
    artinianOperCharacter hΦ hΦs h R (artinianOper q) = specialLinearTwoOperCharacter h q := by
  rw [artinianOperCharacter, Equiv.symm_apply_apply]

/-- The central characters of families of opers are compatible with maps of coefficients. -/
theorem map_comp_artinianOperCharacter {R S : ArtinLocalAlg K K} (f : R ⟶ S)
    (p : (artinianOperGroupoid K).obj R) :
    ((ArtinLocalAlg.forget K K).map f).hom.comp (artinianOperCharacter hΦ hΦs h R p) =
      artinianOperCharacter hΦ hΦs h S (((artinianOperGroupoid K).map f).toFunctor.obj p) := by
  obtain ⟨q, rfl⟩ := (IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation K
    ((ArtinLocalAlg.forget K K).obj R)) (operTangent K)).surjective p
  rw [artinianOperGroupoid_map_obj_artinianOper, artinianOperCharacter_artinianOper,
    artinianOperCharacter_artinianOper, HahnSeries.mapAlgHom_apply]
  exact (operCentralCharacter_map h _ _ q).symm

/-- Over the residue field, the character attached to the oper with coordinate `q ∈ K⸨X⸩` is its
central character `χ_q : Z → K`. -/
@[simp]
theorem residueCharacter_artinianOperCharacter_artinianOper (q : K⸨X⸩) :
    residueCharacter hΦ hΦs a (artinianOperCharacter hΦ hΦs h)
        (artinianOper (R := ArtinLocalAlg.residue K K) q) = specialLinearTwoOperCharacter h q := by
  ext z
  -- The algebra underlying the residue field is `K`, by definition, so the character of the family
  -- with coordinate `q` applies, and the augmentation is the identity.
  exact (residueCharacter_apply ..).trans ((congrArg (ArtinLocalAlg.residue K K).augmentation
    (DFunLike.congr_fun (artinianOperCharacter_artinianOper hΦ hΦs h
      (R := ArtinLocalAlg.residue K K) q) z)).trans
    (DFunLike.congr_fun ArtinLocalAlg.augmentation_residue (specialLinearTwoOperCharacter h q z)))

/-! ### The types of lifts -/

/-- **Lifts of the critical categories of opers over all Artinian coefficients**: coherent systems
of `R`-linear functors `C_R(q) ⥤ C_R(q')`, for the local Artinian `K`-algebras `R` with residue
field `K` and the gauge transformations between the `PGL₂`-opers with coordinates `q` and `q'` over
`R`, equivariant for the loops of `SL₂` with coefficients in `R` and compatible with base change. -/
abbrev ArtinianOperLift : Type _ :=
  ArtinianLift hΦ hΦs a (artinianOperCharacter hΦ hΦs h)
    (fun R g z ↦ baseChangeLoopCompletedEnvelopingRingAut_forget_specialLinear_tmul_of_mem_center
      hΦ hΦs a R g 1 z.property) (map_comp_artinianOperCharacter hΦ hΦs h)

/-- **Lifts of the critical categories of opers over jets of order `n`**: the data of
`TauCeti.CurrentAlgebra.ArtinianOperLift` for the algebras `R` whose maximal ideal has `(n + 1)`-st
power zero. For `n = 2` these are the lifts over two-jets, where the maximal ideal has cube zero. -/
abbrev JetOperLift (n : ℕ) : Type _ :=
  JetLift hΦ hΦs a (artinianOperCharacter hΦ hΦs h)
    (fun R g z ↦ baseChangeLoopCompletedEnvelopingRingAut_forget_specialLinear_tmul_of_mem_center
      hΦ hΦs a R g 1 z.property) (map_comp_artinianOperCharacter hΦ hΦs h) n

/-- **The value at the point.** A lift over all Artinian coefficients has a value over `K`, a
coherent system of `K`-linear functors, equivariant for the loops of `SL₂`, between the categories
of discrete `Û`-modules with central characters `χ_q`, by
`TauCeti.CurrentAlgebra.residueCharacter_artinianOperCharacter_artinianOper`. -/
example (L : ArtinianOperLift hΦ hΦs h) :
    PointLift hΦ hΦs a (residueCharacter hΦ hΦs a (artinianOperCharacter hΦ hΦs h))
      (residueCharacter_comp_centerCongr_symm hΦ hΦs a _ fun R g z ↦
        baseChangeLoopCompletedEnvelopingRingAut_forget_specialLinear_tmul_of_mem_center
          hΦ hΦs a R g 1 z.property) :=
  L.toPointLift

/-- **The conjecture over all Artinian coefficients**: the critical categories of `PGL₂`-opers over
local Artinian algebras depend only on the underlying connections, coherently, equivariantly for
loops, linearly and compatibly with base change. This is a statement, which is not proved here. -/
def ArtinianOperLiftConjecture : Prop := Nonempty (ArtinianOperLift hΦ hΦs h)

/-- **The conjecture over jets of order `n`**: the restriction of
`TauCeti.CurrentAlgebra.ArtinianOperLiftConjecture` to the algebras whose maximal ideal has
`(n + 1)`-st power zero. This is a statement, which is not proved here. -/
def JetOperLiftConjecture (n : ℕ) : Prop := Nonempty (JetOperLift hΦ hΦs h n)

variable {hΦ hΦs h}

/-- The conjecture over all Artinian coefficients says that a lift exists. -/
theorem artinianOperLiftConjecture_iff :
    ArtinianOperLiftConjecture hΦ hΦs h ↔ Nonempty (ArtinianOperLift hΦ hΦs h) := Iff.rfl

/-- The conjecture over jets of order `n` says that a lift over these jets exists. -/
theorem jetOperLiftConjecture_iff {n : ℕ} :
    JetOperLiftConjecture hΦ hΦs h n ↔ Nonempty (JetOperLift hΦ hΦs h n) := Iff.rfl

/-- The conjecture over all Artinian coefficients implies the conjecture over jets of every order,
by restriction. -/
theorem ArtinianOperLiftConjecture.jet (H : ArtinianOperLiftConjecture hΦ hΦs h) (n : ℕ) :
    JetOperLiftConjecture hΦ hΦs h n :=
  H.map fun L ↦ L.toJetLift n

/-! ### Isomorphic families of opers -/

/-- **Isomorphic families of opers have equivalent critical categories over jets**, if the critical
categories lift over jets of order `n`: if `R` has maximal ideal with `(n + 1)`-st power zero and a
gauge transformation carries the connection of the family with coordinate `q` to that of the family
with coordinate `q'`, the critical categories `C_R(q)` and `C_R(q')` are `R`-linearly equivalent. -/
theorem JetOperLiftConjecture.exists_linear_equivalence {n : ℕ}
    (H : JetOperLiftConjecture hΦ hΦs h n) {R : ArtinLocalAlg K K}
    (hR : ArtinLocalAlg.maximalIdealPowEqBot K K (n + 1) R)
    {q q' : ((ArtinLocalAlg.forget K K).obj R)⸨X⸩}
    (hq : IsIsomorphic (artinianOper q) (artinianOper q')) :
    ∃ e : (relativeOperModules.{u} (hΦ := hΦ) (hΦs := hΦs) h
          (sugawaraCenterHom_specialLinearTwo_surjective h) q).FullSubcategory ≌
        (relativeOperModules.{u} (hΦ := hΦ) (hΦs := hΦs) h
          (sugawaraCenterHom_specialLinearTwo_surjective h) q').FullSubcategory,
      e.functor.Linear ((ArtinLocalAlg.forget K K).obj R) := by
  obtain ⟨L⟩ := H
  obtain ⟨g⟩ := hq
  -- The prescribed fibers of the family over `R` are these full subcategories, by definition.
  have key : ∃ e : (relativeDiscreteCentralCharacterModules.{u}
        (artinianOperCharacter hΦ hΦs h R (artinianOper q))).FullSubcategory ≌
      (relativeDiscreteCentralCharacterModules.{u}
        (artinianOperCharacter hΦ hΦs h R (artinianOper q'))).FullSubcategory,
      e.functor.Linear ((ArtinLocalAlg.forget K K).obj R) :=
    ⟨(L.val.lift ⟨R, hR⟩).transportEquivalence g,
      (L.isLinear.isLinear_lift ⟨R, hR⟩).linear_transport g.hom⟩
  rwa [artinianOperCharacter_artinianOper, artinianOperCharacter_artinianOper] at key

/-- **Isomorphic families of opers have equivalent critical categories**, if the critical categories
lift over all Artinian coefficients: if a gauge transformation carries the connection of the family
with coordinate `q` to that of the family with coordinate `q'`, the critical categories `C_R(q)` and
`C_R(q')` are `R`-linearly equivalent. -/
theorem ArtinianOperLiftConjecture.exists_linear_equivalence
    (H : ArtinianOperLiftConjecture hΦ hΦs h)
    {R : ArtinLocalAlg K K} {q q' : ((ArtinLocalAlg.forget K K).obj R)⸨X⸩}
    (hq : IsIsomorphic (artinianOper q) (artinianOper q')) :
    ∃ e : (relativeOperModules.{u} (hΦ := hΦ) (hΦs := hΦs) h
          (sugawaraCenterHom_specialLinearTwo_surjective h) q).FullSubcategory ≌
        (relativeOperModules.{u} (hΦ := hΦ) (hΦs := hΦs) h
          (sugawaraCenterHom_specialLinearTwo_surjective h) q').FullSubcategory,
      e.functor.Linear ((ArtinLocalAlg.forget K K).obj R) := by
  obtain ⟨n, hn⟩ := ArtinLocalAlg.exists_maximalIdealPowEqBot R
  exact (H.jet n).exists_linear_equivalence
    (ArtinLocalAlg.maximalIdealPowEqBot_mono n.le_succ _ hn) hq

end TauCeti.CurrentAlgebra
