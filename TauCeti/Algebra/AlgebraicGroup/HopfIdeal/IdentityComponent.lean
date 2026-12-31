/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.Characteristic
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Reduction
import TauCeti.Algebra.AlgebraicGroup.Connected.Descent
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Reduction
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Dimension
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.RationalPoint
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.Algebra.AlgebraicGroup.Smooth.IdentityComponent
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Identity components of closed subgroups

For a closed subgroup `N` of an affine group `G`, `HopfIdeal.identityComponent` cuts out
`N°` as a closed subgroup of `G`. Its quotient coordinate algebra is canonically isomorphic
to the coordinate algebra obtained by taking the identity component inside `N`.

For a reduced closed subgroup its identity component has a prime defining ideal.
The identity component has the same tangent Lie algebra as `N`, and hence the same dimension
when `N` is smooth. Conjugating `N` by a rational point `g` conjugates `N°`:
`(gNg⁻¹)° = gN°g⁻¹`, an equality of closed subgroup schemes. When `G` and `N` are reduced,
normality of `N` implies normality of `N°` in `G`: the identity component is characteristic
in `N`, and normality can be tested on rational points. Only this normality statement needs
the base field to be algebraically closed; no connectedness of the ambient group is required.

The identity component of a closed subgroup commutes with extension of the base field:
`(N°)_K = (N_K)°`. Hence every reduced geometrically connected closed subgroup of `G_K` lies in
`((G_red)°)_K`, which is defined over the base field.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 2.37 and Chapter 10.
* The conjugation law `HopfIdeal.identityComponent_conjugate` is adapted from the closed
  Tau Ceti pull request https://github.com/TauCetiProject/TauCeti/pull/24762.
* The construction uses `CommHopfAlgCat.Hom.quotientIsoOfSurjective`; normality uses
  `HopfIdeal.IsNormal.comapOfSurjective_of_forall_iso`; conjugation uses
  `HopfIdeal.quotientConjugationEquiv`.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u

noncomputable section

variable {k : Type u} [Field k]
variable {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- The defining Hopf ideal of the identity component of a closed subgroup, viewed as a
closed subgroup of the original ambient group. -/
def identityComponent (I : HopfIdeal k H) : HopfIdeal k H :=
  (HopfAlgebra.identityComponentHopfIdeal
    (k := k) (H := FiniteTypeCommHopfAlgCat.quotient H I)).comapOfSurjective
      (CommHopfAlgCat.mkQuotient H.obj I).hom (CommHopfAlgCat.mkQuotient_surjective _ _)

/-- A function vanishes on `N°` exactly when its restriction to `N` vanishes on the identity
component of `N`. -/
@[simp]
theorem mem_identityComponent (I : HopfIdeal k H) (x : H) :
    x ∈ I.identityComponent ↔
      (CommHopfAlgCat.mkQuotient H.obj I).hom x ∈
        HopfAlgebra.identityComponentHopfIdeal
          (k := k) (H := FiniteTypeCommHopfAlgCat.quotient H I) :=
  by rw [identityComponent, mem_comapOfSurjective]

/-- An `A`-point of the closed subgroup `N` cut out by `I` lies in `N°`, viewed in the ambient
group, exactly when it lies in the identity component of `N`. -/
theorem quotientPointsHom_mem_quotientPointsSubgroup_identityComponent_iff (I : HopfIdeal k H)
    {A : CommAlgCat k}
    (q : HopfAlgebra.points (R := k) (H := FiniteTypeCommHopfAlgCat.quotient H I) A) :
    CommHopfAlgCat.quotientPointsHom H.obj I A q ∈
        CommHopfAlgCat.quotientPointsSubgroup H.obj I.identityComponent A ↔
      q ∈ CommHopfAlgCat.quotientPointsSubgroup (FiniteTypeCommHopfAlgCat.quotient H I).obj
        (HopfAlgebra.identityComponentHopfIdeal
          (k := k) (H := FiniteTypeCommHopfAlgCat.quotient H I)) A := by
  rw [CommHopfAlgCat.coe_quotientPointsHom, identityComponent]
  exact BialgHom.mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff _ _ _ _ q

/-- The identity component of a closed subgroup is contained in that subgroup.
The inequality is reversed on defining ideals. -/
theorem le_identityComponent (I : HopfIdeal k H) : I ≤ I.identityComponent := by
  rw [identityComponent]
  exact CommHopfAlgCat.le_comapOfSurjective_mkQuotient _

/-- A connected closed subgroup of a closed subgroup `N` is contained in the identity
component of `N`. The inequalities are reversed because they compare defining ideals. -/
theorem identityComponent_le_of_le {I J : HopfIdeal k H} (hIJ : I ≤ J)
    (hJ : geometricallyConnectedCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H J).obj) :
    I.identityComponent ≤ J := by
  let f := CommHopfAlgCat.quotientMapOfLe H.obj hIJ
  let _ : ConnectedSpace (PrimeSpectrum (FiniteTypeCommHopfAlgCat.quotient H J)) :=
    geometricallyConnectedCommHopfAlgProperty.connectedSpace hJ
  intro x hx
  apply (CommHopfAlgCat.mkQuotient_eq_zero_iff H.obj J x).mp
  rw [← CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe H.obj hIJ]
  exact HopfAlgebra.identityComponentHopfIdeal_toIdeal_le_ker f.hom
    (HopfIdeal.mem_toIdeal.mpr ((mem_identityComponent I x).mp hx))

/-- Computing the coordinate algebra of `N°` inside `G` or inside `N` gives isomorphic
commutative Hopf algebras. -/
def identityComponentQuotientIso (I : HopfIdeal k H) :
    (FiniteTypeCommHopfAlgCat.quotient H I.identityComponent).obj ≅
      (FiniteTypeCommHopfAlgCat.identityComponent
        (FiniteTypeCommHopfAlgCat.quotient H I)).obj :=
  (CommHopfAlgCat.mkQuotient H.obj I).quotientIsoOfSurjective
    (CommHopfAlgCat.mkQuotient_surjective _ _)
    (HopfAlgebra.identityComponentHopfIdeal
      (k := k) (H := FiniteTypeCommHopfAlgCat.quotient H I))

/-- The comparison of the two coordinate algebras of `N°` respects restriction of functions
from the ambient group. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_identityComponentQuotientIso_hom (I : HopfIdeal k H) :
    CommHopfAlgCat.mkQuotient H.obj I.identityComponent ≫
        I.identityComponentQuotientIso.hom =
      CommHopfAlgCat.mkQuotient H.obj I ≫
        CommHopfAlgCat.mkQuotient (CommHopfAlgCat.quotient H.obj I)
          (HopfAlgebra.identityComponentHopfIdeal
            (k := k) (H := FiniteTypeCommHopfAlgCat.quotient H I)) := by
  exact (CommHopfAlgCat.mkQuotient H.obj I).mkQuotient_comp_quotientIsoOfSurjective_hom _ _

/-- **The identity component of a closed subgroup commutes with extension of the base field**:
`(N°)_K = (N_K)°` as closed subgroups of `G_K`. -/
@[simp]
theorem baseChangeHopfIdeal_identityComponent {K : Type u} [Field K] [Algebra k K]
    (I : HopfIdeal k H) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) I.identityComponent =
      identityComponent (H := FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) := by
  ext x
  rw [identityComponent, CommHopfAlgCat.baseChangeHopfIdeal_comapOfSurjective,
    CommHopfAlgCat.baseChangeHopfIdeal_identityComponentHopfIdeal, mem_comapOfSurjective,
    mem_identityComponent, ← CommHopfAlgCat.mkQuotient_comp_quotientBaseChangeIso_hom]
  exact HopfAlgebra.apply_mem_identityComponentHopfIdeal_iff
    (_root_.CommHopfAlgCat.ofIso (CommHopfAlgCat.quotientBaseChangeIso (K := K) I))

/-- Every reduced geometrically connected closed subgroup of `G` lies in the identity component
`(G_red)°` of the reduction of `G`. The inequality is reversed on defining ideals. -/
theorem identityComponent_reduction_le_of_isReduced_quotient
    [IsReduced ((H ⧸ nilradical H) ⊗[k] (H ⧸ nilradical H))] (I : HopfIdeal k H)
    [IsReduced (H ⧸ I.toIdeal)]
    (hI : geometricallyConnectedCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H I).obj) :
    (reduction k H).identityComponent ≤ I :=
  identityComponent_le_of_le (reduction_le_of_isReduced_quotient k H I) hI

/-- Every reduced geometrically connected closed subgroup of `G_K` lies in the base change of the
identity component `(G_red)°` of the reduction of `G`, a closed subgroup defined over `k`. -/
theorem baseChangeHopfIdeal_identityComponent_reduction_le_of_isReduced_quotient
    [IsReduced ((H ⧸ nilradical H) ⊗[k] (H ⧸ nilradical H))] {K : Type u} [Field K] [Algebra k K]
    (I : HopfIdeal K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H))
    [IsReduced ((K ⊗[k] H) ⧸ I.toIdeal)]
    (hI : geometricallyConnectedCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) I).obj) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (reduction k H).identityComponent ≤ I := by
  rw [baseChangeHopfIdeal_identityComponent]
  exact identityComponent_le_of_le (H := FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
    (CommHopfAlgCat.baseChangeHopfIdeal_reduction_le_of_isReduced_quotient I) hI

/-- The identity component of a closed subgroup is geometrically connected. -/
theorem geometricallyConnected_identityComponent (I : HopfIdeal k H) :
    geometricallyConnectedCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H I.identityComponent).obj :=
  (geometricallyConnectedCommHopfAlgProperty k).prop_of_iso
    I.identityComponentQuotientIso.symm
    (FiniteTypeCommHopfAlgCat.geometricallyConnected_identityComponent _)

/-- The identity component of a reduced closed subgroup of an affine group of
finite type over a field has a prime defining ideal. -/
theorem isPrime_identityComponent (I : HopfIdeal k H)
    [IsReduced (FiniteTypeCommHopfAlgCat.quotient H I)] :
    I.identityComponent.toIdeal.IsPrime := by
  let Q := FiniteTypeCommHopfAlgCat.quotient H I.identityComponent
  let e := _root_.CommHopfAlgCat.ofIso I.identityComponentQuotientIso
  have hiRed := FiniteTypeCommHopfAlgCat.isReduced_identityComponent
    (FiniteTypeCommHopfAlgCat.quotient H I)
  have hr : IsReduced Q := isReduced_of_injective e.toAlgEquiv.toRingHom e.injective
  have hi : IrreducibleSpace (PrimeSpectrum Q) :=
    I.geometricallyConnected_identityComponent.irreducibleSpace k Q.obj
  have hp : (⊥ : Ideal Q).IsPrime := by
    simpa using PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp hi
  exact (Ideal.Quotient.isDomain_iff_prime _).mp (IsDomain.of_bot_isPrime Q)

/-- The identity component of a smooth closed subgroup is smooth. -/
theorem smooth_identityComponent (I : HopfIdeal k H)
    [Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient H I)] :
    Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient H I.identityComponent) :=
  (smoothCommHopfAlgProperty_iff _).mp <|
    (smoothCommHopfAlgProperty k).prop_of_iso I.identityComponentQuotientIso.symm
      ((smoothCommHopfAlgProperty_iff _).mpr
        (FiniteTypeCommHopfAlgCat.smooth_identityComponent _))

/-- The identity component of a reduced normal closed subgroup is normal in a reduced
ambient affine group over an algebraically closed field. -/
theorem IsNormal.identityComponent [IsAlgClosed k] {I : HopfIdeal k H} (hI : I.IsNormal)
    [IsReduced H] [IsReduced (FiniteTypeCommHopfAlgCat.quotient H I)] :
    I.identityComponent.IsNormal := by
  let _ : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient H I) :=
    (smoothCommHopfAlgProperty_iff _).mp
      (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k _)
  let _ := I.smooth_identityComponent
  let _ : IsReduced (H ⧸ I.identityComponent.toIdeal) := isReduced_of_smooth k _
  let C := HopfAlgebra.identityComponentHopfIdeal
    (k := k) (H := FiniteTypeCommHopfAlgCat.quotient H I)
  let _ : IsReduced (H ⧸ (C.comapOfSurjective
      (CommHopfAlgCat.mkQuotient H.obj I).hom
      (CommHopfAlgCat.mkQuotient_surjective _ _)).toIdeal) :=
    ‹IsReduced (H ⧸ I.identityComponent.toIdeal)›
  exact hI.comapOfSurjective_of_forall_iso C
    HopfAlgebra.comapOfSurjective_identityComponentHopfIdeal

/-- A closed subgroup and its identity component have the same tangent Lie algebra in the
ambient group. -/
@[simp]
theorem lieSubalgebra_identityComponent (I : HopfIdeal k H) :
    I.identityComponent.lieSubalgebra (B := k) = I.lieSubalgebra (B := k) := by
  apply le_antisymm
  · exact lieSubalgebra_antitone I.le_identityComponent
  · intro d hd
    obtain ⟨d', hd'⟩ := (I.quotientLieEquiv (B := k)).surjective ⟨d, hd⟩
    have heq : (I.quotientLieEquiv d' :
        Derivation k H (Bialgebra.CounitAlgebra k H k)) = d := congrArg Subtype.val hd'
    rw [← heq]
    rw [quotientLieEquiv_apply_coe, quotientLieHom_apply]
    rw [identityComponent]
    apply (derivationComp_mem_lieSubalgebra_comapOfSurjective_iff _ _ _ _).mpr
    rw [lieSubalgebra_identityComponentHopfIdeal_eq_top]
    exact LieSubalgebra.mem_top _

/-- A smooth closed subgroup and its identity component have the same Krull dimension. -/
@[simp]
theorem ringKrullDim_quotient_identityComponent_of_smooth (I : HopfIdeal k H)
    [Algebra.Smooth k (H ⧸ I.toIdeal)] :
    ringKrullDim (H ⧸ I.identityComponent.toIdeal) = ringKrullDim (H ⧸ I.toIdeal) := by
  let _ := I.smooth_identityComponent
  rw [ringKrullDim_quotient_eq_finrank_lieSubalgebra_of_smooth,
    lieSubalgebra_identityComponent, ringKrullDim_quotient_eq_finrank_lieSubalgebra_of_smooth]

/-- **Identity components of conjugate subgroups.** Conjugating a closed subgroup `N` by a
rational point `g` conjugates its identity component: `(gNg⁻¹)° = gN°g⁻¹`. -/
@[simp]
theorem identityComponent_conjugate (I : HopfIdeal k H) (g : WithConv (H →ₐ[k] k)) :
    (I.conjugate g).identityComponent = I.identityComponent.conjugate g := by
  ext x
  -- Transport membership along the coordinate isomorphism `H ⧸ I.conjugate g ≃ H ⧸ I`.
  rw [mem_identityComponent, mem_conjugate, mem_identityComponent,
    ← HopfAlgebra.apply_mem_identityComponentHopfIdeal_iff
      (I.quotientConjugationEquiv (I.conjugate g) g rfl)]
  simp only [ConcreteCategory.hom_ofHom, Bialgebra.Quotient.mkBialgHom_apply,
    quotientConjugationEquiv_mk]

end

end TauCeti.HopfIdeal
