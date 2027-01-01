/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Isomonodromy
public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.Action
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.OperFamily
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Oper.Fiber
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
for the categories themselves: isomorphic families of opers would have linearly equivalent critical
categories. By `TauCeti.ProjectiveGeneralLinear.isIsomorphic_objEquiv_ofPowerSeries` this applies to
any two families without a pole.

These types consist of the relative lifts alone. A refinement of the correspondence to first and
second order also asks for infinitesimal data compatible with the lift: comparisons of the transport
over `K[ε]/(ε²)` with the self-extensions given by outer derivations of `Û`, with their inner and
central automorphisms and their equivariance for loops, and comparisons of commutators over
`K[ε, η]/(ε², η²)`. None of these are part of the types here, so the two conjectures assert less
than the existence of such a refinement. One part of the first-order data for a given lift is
defined in `TauCeti.CurrentAlgebra.ArtinianLift.InfinitesimalComparison`: an equivariant comparison
of the transport along infinitesimal arrows with restriction of scalars along `1 + ε D_f`, for a
fixed choice of derivations `D_f`. The lifts with such a comparison which is compatible with
reduction modulo `ε` form the type `TauCeti.CurrentAlgebra.ArtinianOperFirstOrderRefinement`, and
for them transport along an infinitesimal arrow adds the class of the self-extension given by a
derivation over the arrow to the class of a first-order deformation. This type does not include the
inner and central automorphisms of the self-extensions, or the second-order data.

A lift over all Artinian coefficients has a value over each algebra `R`
(`TauCeti.CurrentAlgebra.ArtinianLift.operValue`), which is a coherent equivariant lift of the
categories `C_R(q)` over the groupoid `Γ_R`. The type `TauCeti.CurrentAlgebra.IsomonodromyOperLift`
of lifts over the groupoid of opers with fixed coefficients is defined for every finite-dimensional
commutative `K`-algebra.

## Main results

* `TauCeti.CurrentAlgebra.map_comp_artinianOperCharacter`: the characters `χ_q` are compatible with
  the maps of the groupoids `Γ_R`.
* `TauCeti.CurrentAlgebra.residueCharacter_artinianOperCharacter_artinianOper`: over the residue
  field they are the central characters of the opers over `K`.
* `TauCeti.CurrentAlgebra.ArtinianOperLiftConjecture.jetOperLiftConjecture`: the first conjecture
  implies the second.
* `TauCeti.CurrentAlgebra.JetOperLiftConjecture.exists_linear_equivalence`,
  `TauCeti.CurrentAlgebra.ArtinianOperLiftConjecture.exists_linear_equivalence`: under either
  conjecture, isomorphic families of opers have linearly equivalent critical categories.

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

open CategoryTheory MonoidalCategory Derivation
open TauCeti.Deformation TauCeti.ProjectiveGeneralLinear TauCeti.SpecialLinear
open scoped LaurentSeries PowerSeries TensorProduct ModuleCat.Algebra

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

universe w v u

/-! ### Opers over Artinian coefficients -/

/-- **The isomonodromy groupoids of `PGL₂`-opers over Artinian coefficients**: the groupoid of
Laurent series over `R`, as `PGL₂`-opers in canonical form, and gauge transformations in
`PGL₂(R⸨X⸩)`, functorially in the local Artinian `K`-algebra `R` with residue field `K`. -/
abbrev artinianOperGroupoid (K : Type u) [Field K] : ArtinLocalAlg K K ⥤ Cat.{u, u} :=
  ArtinLocalAlg.forget K K ⋙ operTangentIsomonodromyGroupoidFunctor.{u, u} K ⋙ Grpd.forgetToCat

/-- Every gauge transformation between families of opers over `R` is invertible. -/
instance isGroupoid_artinianOperGroupoid_obj {K : Type u} [Field K] (R : ArtinLocalAlg K K) :
    IsGroupoid ((artinianOperGroupoid K).obj R) :=
  -- The value at `R` is the isomonodromy groupoid of opers over `R`, by definition.
  inferInstanceAs (IsGroupoid (IsomonodromyGroupoid
    (relativeLaurentSeriesDerivation K ((ArtinLocalAlg.forget K K).obj R)) (operTangent K)))

/-- The family of opers over `R` with coordinate `q ∈ R⸨X⸩`, as an object of
`TauCeti.CurrentAlgebra.artinianOperGroupoid`. -/
abbrev artinianOper {K : Type u} [Field K] {R : ArtinLocalAlg K K}
    (q : ((ArtinLocalAlg.forget K K).obj R)⸨X⸩) : (artinianOperGroupoid K).obj R :=
  IsomonodromyGroupoid.objEquiv
    (relativeLaurentSeriesDerivation K ((ArtinLocalAlg.forget K K).obj R)) (operTangent K) q

/-- A map `f : R ⟶ S` of coefficients carries the family of opers with coordinate `q` to the family
with coordinate `f q`. -/
-- `simp↓`, because `simp` unfolds the functor inside the left-hand side otherwise.
@[simp↓]
theorem artinianOperGroupoid_map_obj_artinianOper {K : Type u} [Field K] {R S : ArtinLocalAlg K K}
    (f : R ⟶ S) (q : ((ArtinLocalAlg.forget K K).obj R)⸨X⸩) :
    ((artinianOperGroupoid K).map f).toFunctor.obj (artinianOper q) =
      artinianOper (HahnSeries.mapAlgHom ((ArtinLocalAlg.forget K K).map f).hom q) :=
  operTangentIsomonodromyGroupoidFunctor_map_obj_objEquiv _ q

variable {K : Type u} [Field K] [CharZero K] {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}
  (hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2))))
  (hΦs : Φ.IsSymm) {a : K}
  (h : (2 * a) • Φ =
    killingForm K (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2))))

/-- The central character `χ_p : Z → S` of an oper `p` over `S`, as a function on the objects of the
isomonodromy groupoid of opers over `S`. -/
abbrev isomonodromyOperCharacter {S : Type v} [CommRing S] [Algebra K S]
    (p : IsomonodromyGroupoid (relativeLaurentSeriesDerivation K S) (operTangent K)) :
    Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] S :=
  specialLinearTwoOperCharacter h ((IsomonodromyGroupoid.objEquiv _ _).symm p)

-- `no_index` is needed for the same reason as in
-- `TauCeti.ProjectiveGeneralLinear.gauge_cotangentOperArrow`. Without it `simp` does not apply the
-- lemma.
/-- The central character of the oper with coordinate `x` is `χ_x`. -/
@[simp]
theorem isomonodromyOperCharacter_objEquiv {S : Type v} [CommRing S] [Algebra K S] (x : S⸨X⸩) :
    isomonodromyOperCharacter hΦ hΦs h
        (IsomonodromyGroupoid.objEquiv (H := no_index _) _ (no_index _) x) =
      specialLinearTwoOperCharacter h x := by
  rw [isomonodromyOperCharacter, Equiv.symm_apply_apply]

/-- **The central characters of families of opers over Artinian coefficients**: the character
`χ_q : Z → R` of the critical center, for the coordinate `q ∈ R⸨X⸩` of the family `p`. -/
-- Exposed so that the prescribed fibers over a given `R` are, by definition, the categories
-- `relativeOperModules` of the coordinates.
@[expose] def artinianOperCharacter (R : ArtinLocalAlg K K) (p : (artinianOperGroupoid K).obj R) :
    Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] (ArtinLocalAlg.forget K K).obj R :=
  isomonodromyOperCharacter hΦ hΦs h p

/-- The character of the family with coordinate `q` is `χ_q`. -/
@[simp]
theorem artinianOperCharacter_artinianOper {R : ArtinLocalAlg K K}
    (q : ((ArtinLocalAlg.forget K K).obj R)⸨X⸩) :
    artinianOperCharacter hΦ hΦs h R (artinianOper q) = specialLinearTwoOperCharacter h q := by
  rw [artinianOperCharacter, isomonodromyOperCharacter_objEquiv]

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
`R`, equivariant for the loops of `SL₂` with coefficients in `R` and compatible with base change.
This is the relative lift only: no comparison with extensions given by derivations of `Û` over the
dual numbers, and no second-order comparison, is part of the data. -/
abbrev ArtinianOperLift : Type _ :=
  ArtinianLift hΦ hΦs a (artinianOperCharacter hΦ hΦs h)
    (fun _ g z ↦
      baseChangeLoopCompletedEnvelopingRingAut_specialLinear_tmul_of_mem_center_of_charZero
        hΦ hΦs a g 1 z.property) (map_comp_artinianOperCharacter hΦ hΦs h)

/-- **Lifts of the critical categories of opers over jets of order `n`**: the data of
`TauCeti.CurrentAlgebra.ArtinianOperLift` for the algebras `R` whose maximal ideal has `(n + 1)`-st
power zero. For `n = 2` these are the lifts over two-jets, where the maximal ideal has cube zero. As
there, this is the relative lift only, without first-order or second-order comparison data. -/
abbrev JetOperLift (n : ℕ) : Type _ :=
  JetLift hΦ hΦs a (artinianOperCharacter hΦ hΦs h)
    (fun _ g z ↦
      baseChangeLoopCompletedEnvelopingRingAut_specialLinear_tmul_of_mem_center_of_charZero
        hΦ hΦs a g 1 z.property) (map_comp_artinianOperCharacter hΦ hΦs h) n

/-- **The value at the point.** A lift over all Artinian coefficients has a value over `K`, a
coherent system of `K`-linear functors, equivariant for the loops of `SL₂`, between the categories
of discrete `Û`-modules with central characters `χ_q`, by
`TauCeti.CurrentAlgebra.residueCharacter_artinianOperCharacter_artinianOper`. -/
example (L : ArtinianOperLift hΦ hΦs h) :
    PointLift hΦ hΦs a (residueCharacter hΦ hΦs a (artinianOperCharacter hΦ hΦs h))
      (residueCharacter_comp_centerCongr_symm hΦ hΦs a _ fun _ g z ↦
        baseChangeLoopCompletedEnvelopingRingAut_specialLinear_tmul_of_mem_center_of_charZero
          hΦ hΦs a g 1 z.property) :=
  L.toPointLift

/-! ### Lifts over a fixed algebra of coefficients -/

section FixedCoefficients

variable {S : Type v} [CommRing S] [Algebra K S] [Module.Finite K S]

variable {hΦ hΦs} in
/-- The twisting action of the loops of `SL₂` with coefficients in `S` on the category `C(χ)` of a
character `χ : Z → S`. -/
abbrev specialLinearTwoLoopAction
    (χ : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] S) :
    MonoidalLeftAction (Discrete (Derivation.adjointFormStabilizer S⸨X⸩ Φ))
      (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory :=
  relativeDiscreteCentralCharacterMonoidalLeftActionLoop.{w} χ
    baseChangeLoopCompletedEnvelopingRingAut_specialLinear_one_tmul_center

attribute [local instance] specialLinearTwoLoopAction

variable (S) in
/-- **Lifts of the critical categories over all gauge transformations** between `PGL₂`-opers over
`S`: coherent systems of equivalences `C(p) ≌ C(q)` for the arrows `p ⟶ q` of the isomonodromy
groupoid, equivariant for the twists by loops of `SL₂` with coefficients in `S`. -/
abbrev IsomonodromyOperLift : Type _ :=
  EquivariantGroupoidLift
    (IsomonodromyGroupoid (relativeLaurentSeriesDerivation K S) (operTangent K))
    fun p ↦ MonoidalLeftAction.pseudofunctor (Derivation.adjointFormStabilizer S⸨X⸩ Φ)
      (relativeDiscreteCentralCharacterModules.{w}
        (isomonodromyOperCharacter hΦ hΦs h p)).FullSubcategory

end FixedCoefficients

variable {hΦ hΦs h} in
/-- **The value over `R` of a relative lift**, as a lift of the critical categories `C_R(p)` over
the gauge transformations between opers over `R`, for the twists by loops of `SL₂` with coefficients
in `R`. -/
def ArtinianLift.operValue (L : ArtinianOperLift hΦ hΦs h) (R : ArtinLocalAlg K K) :
    IsomonodromyOperLift.{u} hΦ hΦs h ((ArtinLocalAlg.forget K K).obj R) :=
  -- The characters `artinianOperCharacter` are by definition those of `isomonodromyOperCharacter`,
  -- and the twisting actions of the relative lift are those by loops of `SL₂`.
  L.val.twistLift R

variable {hΦ hΦs h} in
/-- The value over `R` of a relative lift is its value
`TauCeti.RelativeEquivariantLift.twistLift` for the twisting action. -/
-- The types of the two sides agree by definition, as in `ArtinianLift.operValue`.
theorem ArtinianLift.operValue_eq (L : ArtinianOperLift hΦ hΦs h) (R : ArtinLocalAlg K K) :
    L.operValue R = L.val.twistLift R :=
  (rfl)

variable {hΦ hΦs h} in
/-- The value over `R` of a relative lift is linear over `R`. -/
instance ArtinianLift.isLinear_operValue (L : ArtinianOperLift hΦ hΦs h) (R : ArtinLocalAlg K K) :
    (L.operValue R).IsLinear ((ArtinLocalAlg.forget K K).obj R) := by
  rw [ArtinianLift.operValue_eq]
  exact (L.val.isLinear_twistLift_iff R ((ArtinLocalAlg.forget K K).obj R)).2
    (L.isLinear.isLinear_lift R)

/-- **The conjecture over all Artinian coefficients**: the critical categories of `PGL₂`-opers over
local Artinian algebras depend only on the underlying connections, coherently, equivariantly for
loops, linearly and compatibly with base change. This is a statement, which is not proved here. It
concerns the relative lift only, and does not assert that a lift exists together with compatible
infinitesimal comparison data. -/
def ArtinianOperLiftConjecture : Prop := Nonempty (ArtinianOperLift hΦ hΦs h)

/-- **The conjecture over jets of order `n`**: the restriction of
`TauCeti.CurrentAlgebra.ArtinianOperLiftConjecture` to the algebras whose maximal ideal has
`(n + 1)`-st power zero. This is a statement, which is not proved here. Like that conjecture, it
concerns the relative lift only, without infinitesimal comparison data. -/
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
theorem ArtinianOperLiftConjecture.jetOperLiftConjecture
    (H : ArtinianOperLiftConjecture hΦ hΦs h) (n : ℕ) : JetOperLiftConjecture hΦ hΦs h n :=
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
  have key := L.exists_linear_equivalence hR hq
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
  obtain ⟨L⟩ := H
  have key := L.exists_linear_equivalence hq
  rwa [artinianOperCharacter_artinianOper, artinianOperCharacter_artinianOper] at key

end TauCeti.CurrentAlgebra
