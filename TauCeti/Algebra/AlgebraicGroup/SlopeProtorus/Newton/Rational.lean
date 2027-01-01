/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.GeneralLinear
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.BasicClass
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.BreveCentralizer
import TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.DecentPoint.Newton.Morphism
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Semilinear
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Weight
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.TwistedConj
import TauCeti.RingTheory.Isocrystal.DecentBasis.LocalField
import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.Newton.Slopes

/-!
# Rational Newton representatives

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, `σ` its arithmetic Frobenius, and `G` an affine group over `E`. The Newton morphism
`ν_b : D → G_{Breve E}` of `b ∈ G(Breve E)` is usually not defined over `E`, and a class in
Kottwitz's set `B(G)` determines it only up to conjugation by `G(Breve E)`. A *rational Newton
representative* of a class `x` is a homomorphism `ν : D → G` over `E` whose base change to `Breve E`
is the Newton morphism of an element of `x`. For a given `b` in `x` this means that some
`g ∈ G(Breve E)` conjugates `ν_b` to the base change of `ν`.

A class is basic exactly when it has a central rational Newton representative, and it then has no
other one. In general, let `ν : D → G` be a homomorphism over `E`, with centralizer `M = Z_G(ν)`,
which is a closed subgroup of `G` over `E`. The elements `b` whose Newton morphism is the base
change of `ν` lie in `M(Breve E)`, and `B(M) → B(G)` restricts to a bijection from the classes with
representative `ν : D → M`, which are basic because `ν` is central in `M`, to the classes with
representative `ν : D → G`. This is the reduction of a class to a basic class of a Levi subgroup.
Neither finite type nor reductivity is used, and `M` is not shown to be a Levi subgroup here.

For `G = GL_n` every class has a rational Newton representative: the diagonal homomorphism with the
Newton slopes as weights. It is unique if the slopes are required to decrease.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.KottwitzSet.IsNewtonRepresentative x ν`: the homomorphism
  `ν : D → G` over `E` is a rational Newton representative of the class `x`.

## Main results

The names are in the namespace `TauCeti.MaxUnramifiedCompletion`.

* `KottwitzSet.isNewtonRepresentative_mk_iff`: the definition in terms of a given element of the
  class and a conjugating element.
* `KottwitzSet.IsNewtonRepresentative.exists_comp_eq`: two rational representatives of one class are
  conjugate over `Breve E`.
* `KottwitzSet.IsNewtonRepresentative.mapDomain`: functoriality in `G`.
* `KottwitzSet.isBasic_iff_exists_isNewtonRepresentative_isCentralPoint`,
  `KottwitzSet.IsBasic.existsUnique_isNewtonRepresentative`: a class is basic exactly when it has a
  central representative, and a basic class has exactly one representative.
* `KottwitzSet.IsNewtonRepresentative.isBasic_iff_centralizerHopfIdeal_eq_bot`: the class is basic
  exactly when the centralizer of a representative is `G`.
* `KottwitzSet.isNewtonRepresentative_mk_pointsHom`: a cocharacter `l` over `E` is a representative
  of the class of `l(ϖ)`, for a uniformizer `ϖ` of `E`.
* `KottwitzSet.IsNewtonRepresentative.isBasic_of_character_comp`: the class is basic if a
  representative factors through a central cocharacter.
* `apply_val_eq_single_of_newtonHom_eq`: if `ν_b` is the base change of `ν`, the slope of `ν` on a
  character over `E` is the normalized valuation of the value of the character at `b`.
* `mapValue_mul_newtonCentralizerHom_mul_inv`: a conjugator from `ν_b` to `ν` carries the
  homomorphism `D → J_b` to `ν`.
* `KottwitzSet.bijOn_mapDomain_centralizer`: the reduction to the centralizer of a representative.
* `KottwitzSet.IsNewtonRepresentative.exists_mul_mul_mapValue_inv_eq_mapDomain`: the same reduction
  for an element of the class.
* `KottwitzSet.isNewtonRepresentative_mk_diagonalCoordinateMap_iff`,
  `KottwitzSet.existsUnique_antitone_isNewtonRepresentative`: the diagonal representatives for
  `GL_n`.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, §1.1.3,
  condition (1.1.3.1), for rational Newton representatives.
* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§4–6.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §§3–5.
* M. Rapoport, M. Richartz, *On the classification and specialization of F-isocrystals with
  additional structure*, Compositio Math. 103 (1996), §1.
-/

public section

open Multiplicative ValuativeRel WithConv
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

universe u

variable {E H : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-! ### Points whose Newton morphism is defined over `E` -/

/-- Let `q` be the surjective coordinate map of a closed immersion `G' → G`. The Newton morphism of
`c ∈ G'(Breve E)` is the base change of `ν' : D → G'` as soon as this holds in `G`. -/
theorem newtonHom_mapDomain_eq_iff [Semiring H] [HopfAlgebra E H] {H' : Type*} [Semiring H']
    [HopfAlgebra E H'] {q : H →ₐc[E] H'} (hq : Function.Surjective q)
    {c : WithConv (H' →ₐ[E] Breve E)}
    {ν' : H' →ₐc[E] SlopeProtorus.CoordinateRing E} :
    newtonHom (BialgHom.mapDomain (A := Breve E) q c) =
        (ν'.comp q).monoidAlgebraBaseChange (Breve E) ↔
      newtonHom c = ν'.monoidAlgebraBaseChange (Breve E) := by
  have hqL : Function.Surjective
      (Bialgebra.TensorProduct.map (BialgHom.id (Breve E) (Breve E)) q) := by
    rw [BialgHom.coe_tensorProduct_map_id]
    exact LinearMap.lTensor_surjective _ hq
  rw [← newtonHom_comp_map, BialgHom.monoidAlgebraBaseChange_comp]
  refine ⟨fun h ↦ BialgHom.ext fun x ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨y, rfl⟩ := hqL x
  simpa only [BialgHom.comp_apply] using DFunLike.congr_fun h y

section Newton

variable [CommRing H] [HopfAlgebra E H] {ν : H →ₐc[E] SlopeProtorus.CoordinateRing E}
  {b : WithConv (H →ₐ[E] Breve E)}

/-- The Newton morphism of a point `c` of `Z_G(ν)` is `ν : D → Z_G(ν)` if and only if the Newton
morphism of the image of `c` in `G` is `ν : D → G`. -/
theorem _root_.BialgHom.newtonHom_mapDomain_mkBialgHom_centralizer_eq_iff
    (ν : H →ₐc[E] SlopeProtorus.CoordinateRing E)
    {c : WithConv (H ⧸ (BialgHom.centralizerHopfIdeal ν).toIdeal →ₐ[E] Breve E)} :
    newtonHom (BialgHom.mapDomain (A := Breve E) (Bialgebra.Quotient.mkBialgHom (R := E)
        (BialgHom.centralizerHopfIdeal ν).toIdeal) c) = ν.monoidAlgebraBaseChange (Breve E) ↔
      newtonHom c = ν.toCentralizer.monoidAlgebraBaseChange (Breve E) := by
  have h := newtonHom_mapDomain_eq_iff (Bialgebra.Quotient.mkBialgHom_surjective (R := E)
    (BialgHom.centralizerHopfIdeal ν).toIdeal) (c := c) (ν' := ν.toCentralizer)
  rwa [BialgHom.toCentralizer_comp_mkBialgHom] at h

/-- **A point whose Newton morphism is defined over `E` centralizes it**: if `ν_b` is the base
change of `ν : D → G`, then `b` lies in the centralizer of `ν`. -/
theorem mem_centralizerPointsSubgroup_of_newtonHom_eq
    (hb : newtonHom b = ν.monoidAlgebraBaseChange (Breve E)) :
    b ∈ BialgHom.centralizerPointsSubgroup ν (.of E (Breve E)) := by
  have h := newtonHom_mapValue_frobenius_eq_comp_pointConjugationBialgEquiv_inv b
  rw [(exists_monoidAlgebraBaseChange_eq_newtonHom_iff b).1 ⟨ν, hb.symm⟩, hb] at h
  exact inv_mem_iff.1 ((BialgHom.mem_centralizerPointsSubgroup_iff_monoidAlgebraBaseChange_comp_eq
    ν b⁻¹).2 h.symm)

/-- If `ν_b` is the base change of `ν : D → G`, then the `σ`-centralizer of `b`, the group of the
`g ∈ G(Breve E)` with `g b σ(g)⁻¹ = b`, lies in the centralizer of `ν`. -/
theorem mem_centralizerPointsSubgroup_of_mul_mul_mapValue_inv_eq
    (hb : newtonHom b = ν.monoidAlgebraBaseChange (Breve E)) {g : WithConv (H →ₐ[E] Breve E)}
    (hg : g * b * (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) g)⁻¹ = b) :
    g ∈ BialgHom.centralizerPointsSubgroup ν (.of E (Breve E)) := by
  rw [BialgHom.mem_centralizerPointsSubgroup_iff_monoidAlgebraBaseChange_comp_eq, ← hb]
  exact newtonHom_comp_pointConjugationBialgEquiv_of_mul_mul_mapValue_inv_eq b hg

/-- If the Newton morphism of `b` is the base change of `ν : D → G`, then the composite of a
character `x` of `G` over `E` with `ν` is the character of `D` whose slope is the normalized
valuation of `x(b)`. -/
theorem apply_val_eq_single_of_newtonHom_eq
    (hb : newtonHom b = ν.monoidAlgebraBaseChange (Breve E)) (x : GroupLike E H) :
    ν x.val = MonoidAlgebra.single (ofAdd (((valuation
      (Breve E)).normalizedValuation (x.characterValue (Breve E) b)).toAdd : ℚ)) 1 := by
  have h := b.newtonHom_one_tmul_groupLike x
  rw [hb, BialgHom.monoidAlgebraBaseChange_tmul, one_smul] at h
  -- The coefficients of `ν x` lie in `E`, so its value can be computed over `Breve E`.
  exact MonoidAlgebra.mapAlgHom_injective (f := Algebra.ofId E (Breve E))
    (algebraMap E (Breve E)).injective (h.trans (by simp))

end Newton

/-- **Transport of the central homomorphism `D → J_b` to a rational representative.** Let
`g ∈ G(Breve E)` conjugate `ν_b` to the base change of `ν : D → G`. Then conjugation by `g` carries
the value at `z ∈ D(A)` of the homomorphism `D(A) → J_b(A) ⊆ G(A ⊗[E] Breve E)` to `ν(z)`, for every
commutative `E`-algebra `A`. -/
theorem mapValue_mul_newtonCentralizerHom_mul_inv [CommSemiring H] [HopfAlgebra E H]
    {ν : H →ₐc[E] SlopeProtorus.CoordinateRing E} {b g : WithConv (H →ₐ[E] Breve E)} {A : Type*}
    [CommSemiring A] [Algebra E A]
    (hg : (newtonHom b).comp (HopfAlgebra.pointConjugationBialgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := Breve E) g)).toBialgHom =
        ν.monoidAlgebraBaseChange (Breve E))
    (z : WithConv (SlopeProtorus.CoordinateRing E →ₐ[E] A)) :
    AlgHom.mapValue (Algebra.TensorProduct.includeRight : Breve E →ₐ[E] A ⊗[E] Breve E) g *
        (newtonCentralizerHom A b z : WithConv (H →ₐ[E] A ⊗[E] Breve E)) *
        (AlgHom.mapValue (Algebra.TensorProduct.includeRight : Breve E →ₐ[E] A ⊗[E] Breve E) g)⁻¹ =
      AlgHom.mapValue (Algebra.TensorProduct.includeLeft : A →ₐ[E] A ⊗[E] Breve E)
        (BialgHom.mapDomain ν z) := by
  rw [coe_newtonCentralizerHom_apply,
    ← DiagonalizableGroup.pointsHomOfBaseChange_comp_pointConjugationBialgEquiv, hg,
    DiagonalizableGroup.pointsHomOfBaseChange_monoidAlgebraBaseChange,
    BialgHom.mapDomain_mapValue_apply]

namespace KottwitzSet

/-! ### Rational representatives of a class -/

section Definition

variable [Semiring H] [HopfAlgebra E H]

/-- **Rational Newton representatives.** A homomorphism `ν : D → G` over `E`, given by its
coordinate map, is a rational Newton representative of a class `x` in Kottwitz's set `B(G)` if its
base change to `Breve E` is the Newton morphism `ν_b` of some element `b` of `x`. Equivalently, for
each `b` in `x`, it is conjugate to `ν_b` by an element of `G(Breve E)`
(`isNewtonRepresentative_mk_iff`). -/
def IsNewtonRepresentative (x : KottwitzSet E H) (ν : H →ₐc[E] SlopeProtorus.CoordinateRing E) :
    Prop :=
  ∃ b : WithConv (H →ₐ[E] Breve E), .mk _ b = x ∧ newtonHom b = ν.monoidAlgebraBaseChange (Breve E)

/-- The definition of a rational Newton representative. -/
theorem isNewtonRepresentative_def {x : KottwitzSet E H}
    {ν : H →ₐc[E] SlopeProtorus.CoordinateRing E} :
    x.IsNewtonRepresentative ν ↔ ∃ b : WithConv (H →ₐ[E] Breve E),
      .mk _ b = x ∧ newtonHom b = ν.monoidAlgebraBaseChange (Breve E) :=
  Iff.rfl

/-- **Functoriality of rational representatives**: if `f` is the coordinate map of a homomorphism
`G → G'` over `E`, then the composite `D → G → G'` is a representative of the image of `x` in
`B(G')`. -/
theorem IsNewtonRepresentative.mapDomain {H' : Type*} [Semiring H'] [HopfAlgebra E H']
    {x : KottwitzSet E H} {ν : H →ₐc[E] SlopeProtorus.CoordinateRing E}
    (h : x.IsNewtonRepresentative ν) (f : H' →ₐc[E] H) :
    IsNewtonRepresentative (AlgHom.TwistedConjClasses.mapDomain _ f x) (ν.comp f) := by
  obtain ⟨b, rfl, hb⟩ := h
  exact ⟨_, (AlgHom.TwistedConjClasses.mapDomain_mk ..).symm, by
    rw [← newtonHom_comp_map, hb, BialgHom.monoidAlgebraBaseChange_comp]⟩

variable (E H) in
/-- The trivial homomorphism is a representative of the class of `1`. -/
theorem isNewtonRepresentative_mk_one :
    IsNewtonRepresentative (.mk _ 1 : KottwitzSet E H)
      ((Bialgebra.unitBialgHom E (SlopeProtorus.CoordinateRing E)).comp
        (Bialgebra.counitBialgHom E H)) :=
  ⟨1, rfl, by
    rw [newtonHom_one]
    exact (BialgHom.monoidAlgebraBaseChange_unitBialgHom_comp_counitBialgHom E H _ _).symm⟩

/-- **Representatives of the classes `l(ϖ)`.** Let `l` be a cocharacter of `G` over `E`, and let `ϖ`
be a uniformizer of `E`. Then `l`, regarded as a homomorphism from the slope protorus, is a rational
representative of the class of `l(ϖ)`. So every cocharacter over `E` occurs as a representative. -/
theorem isNewtonRepresentative_mk_pointsHom {π : 𝒪[E]} (hπ : Irreducible π) {ϖ : (Breve E)ˣ}
    (hϖ : (ϖ : Breve E) = algebraMap E (Breve E) π)
    (l : H →ₐc[E] LaurentPolynomial E) :
    IsNewtonRepresentative (.mk _ (Cocharacter.pointsHom (Breve E) l ϖ) : KottwitzSet E H)
      ((SlopeProtorus.character E 1).comp l) := by
  refine isNewtonRepresentative_def.2 ⟨_, rfl, ?_⟩
  have h := (isDecentPoint_pointsHom (frobenius E) ϖ l)
    |>.character_one_comp_eq_maxUnramifiedCompletion_newtonHom hπ hϖ
  rw [Nat.cast_one, SlopeProtorus.scale_one, BialgHom.id_comp] at h
  rw [SlopeProtorus.monoidAlgebraBaseChange_character_comp, h]

end Definition

section Conjugation

variable [CommSemiring H] [HopfAlgebra E H] {ν ν' : H →ₐc[E] SlopeProtorus.CoordinateRing E}

/-- **`ν` is a rational representative of the class of `b` if and only if some `g ∈ G(Breve E)`
conjugates `ν_b` to the base change of `ν`.** -/
theorem isNewtonRepresentative_mk_iff {b : WithConv (H →ₐ[E] Breve E)} :
    IsNewtonRepresentative (.mk _ b : KottwitzSet E H) ν ↔
      ∃ g : WithConv (H →ₐ[E] Breve E), (newtonHom b).comp (HopfAlgebra.pointConjugationBialgEquiv
        (AlgHom.baseChangePointsMulEquiv (K := Breve E) g)).toBialgHom =
          ν.monoidAlgebraBaseChange (Breve E) := by
  simp only [isNewtonRepresentative_def, MonoidHom.TwistedConjClasses.mk_eq_mk_iff]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, h⟩
    exact ⟨g, (newtonHom_mul_mul_mapValue_inv b g).symm.trans h⟩
  · rintro ⟨g, h⟩
    exact ⟨_, ⟨g, rfl⟩, (newtonHom_mul_mul_mapValue_inv b g).trans h⟩

/-- Two rational representatives of one class are conjugate by an element of `G(Breve E)`. -/
theorem IsNewtonRepresentative.exists_comp_eq {x : KottwitzSet E H}
    (h : x.IsNewtonRepresentative ν) (h' : x.IsNewtonRepresentative ν') :
    ∃ g : WithConv (H →ₐ[E] Breve E), (ν.monoidAlgebraBaseChange (Breve E)).comp
      (HopfAlgebra.pointConjugationBialgEquiv
        (AlgHom.baseChangePointsMulEquiv (K := Breve E) g)).toBialgHom =
          ν'.monoidAlgebraBaseChange (Breve E) := by
  obtain ⟨b, rfl, hb⟩ := h
  simpa only [hb] using isNewtonRepresentative_mk_iff.1 h'

end Conjugation

/-! ### Basic classes -/

section Basic

variable [CommRing H] [HopfAlgebra E H] {ν : H →ₐc[E] SlopeProtorus.CoordinateRing E}
  {x : KottwitzSet E H}

/-- A class with a rational representative `ν` is basic if and only if `ν` is central. -/
theorem IsNewtonRepresentative.isBasic_iff (h : x.IsNewtonRepresentative ν) :
    x.IsBasic ↔ HopfAlgebra.IsCentralPoint (toConv ν.toAlgHom) := by
  obtain ⟨b, rfl, hb⟩ := h
  rw [isBasic_mk_iff, hb]
  exact BialgHom.isCentralPoint_monoidAlgebraBaseChange_iff (K := Breve E) ν

/-- A class with a rational representative which factors through a central cocharacter `l` of `G`
over `E` and a character of the slope protorus is basic. -/
theorem IsNewtonRepresentative.isBasic_of_character_comp {l : H →ₐc[E] LaurentPolynomial E} {q : ℚ}
    (h : x.IsNewtonRepresentative ((SlopeProtorus.character E q).comp l))
    (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom)) : x.IsBasic :=
  h.isBasic_iff.2 <| by
    simpa only [AlgHom.mapValue_apply, ofConv_toConv, BialgHom.comp_toAlgHom] using
      hl.mapValue (SlopeProtorus.character E q).toAlgHom

/-- A class with a rational representative `ν` is basic if and only if `ν` centralizes all of `G`,
that is, the ideal of its centralizer is zero. -/
theorem IsNewtonRepresentative.isBasic_iff_centralizerHopfIdeal_eq_bot
    (h : x.IsNewtonRepresentative ν) : x.IsBasic ↔ BialgHom.centralizerHopfIdeal ν = ⊥ :=
  h.isBasic_iff.trans (BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentralPoint ν).symm

/-- **A class is basic if and only if it has a central rational representative.** In particular the
Newton morphisms of the elements of a basic class are defined over `E`. -/
theorem isBasic_iff_exists_isNewtonRepresentative_isCentralPoint :
    x.IsBasic ↔ ∃ ν, x.IsNewtonRepresentative ν ∧
      HopfAlgebra.IsCentralPoint (toConv ν.toAlgHom) := by
  refine ⟨fun hx ↦ ?_, fun ⟨ν, hν, h⟩ ↦ hν.isBasic_iff.2 h⟩
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ x
  obtain ⟨ν, hν⟩ := (exists_monoidAlgebraBaseChange_eq_newtonHom_iff b).2
    (hx.newtonHom_eq (MonoidHom.TwistedConjClasses.mk_eq_mk_iff.2 ⟨b, by simp⟩)).symm
  have hrep : IsNewtonRepresentative (.mk _ b : KottwitzSet E H) ν := ⟨b, rfl, hν.symm⟩
  exact ⟨ν, hrep, hrep.isBasic_iff.1 hx⟩

/-- **A basic class has exactly one rational representative.** -/
theorem IsBasic.existsUnique_isNewtonRepresentative (hx : x.IsBasic) :
    ∃! ν, x.IsNewtonRepresentative ν := by
  obtain ⟨ν, hν, -⟩ := isBasic_iff_exists_isNewtonRepresentative_isCentralPoint.1 hx
  refine ⟨ν, hν, fun ν' ⟨b', hb', h'⟩ ↦ ?_⟩
  obtain ⟨b, rfl, h⟩ := hν
  exact BialgHom.monoidAlgebraBaseChange_injective (algebraMap E (Breve E)).injective
    (h'.symm.trans ((hx.newtonHom_eq hb'.symm).symm.trans h))

end Basic

/-! ### Reduction to the centralizer of a representative -/

section Centralizer

variable [CommRing H] [HopfAlgebra E H] (ν : H →ₐc[E] SlopeProtorus.CoordinateRing E)

/-- A class in `B(Z_G(ν))` with rational representative `ν : D → Z_G(ν)` is basic. -/
theorem IsNewtonRepresentative.isBasic_of_toCentralizer
    {y : KottwitzSet E (H ⧸ (BialgHom.centralizerHopfIdeal ν).toIdeal)}
    (hy : y.IsNewtonRepresentative ν.toCentralizer) : y.IsBasic :=
  hy.isBasic_iff.2 ν.isCentralPoint_toCentralizer

variable {ν} in
/-- An element of `Z_G(ν)(Breve E)` whose Newton morphism is `ν : D → Z_G(ν)` is basic. -/
theorem isBasic_mk_of_newtonHom_eq_toCentralizer
    {c : WithConv (H ⧸ (BialgHom.centralizerHopfIdeal ν).toIdeal →ₐ[E] Breve E)}
    (hc : newtonHom c = ν.toCentralizer.monoidAlgebraBaseChange (Breve E)) :
    IsBasic (.mk _ c : KottwitzSet E (H ⧸ (BialgHom.centralizerHopfIdeal ν).toIdeal)) :=
  IsNewtonRepresentative.isBasic_of_toCentralizer ν ⟨c, rfl, hc⟩

/-- **Reduction to the centralizer.** Let `ν : D → G` be a homomorphism over `E`, and let `Z_G(ν)`
be its centralizer. The map `B(Z_G(ν)) → B(G)` restricts to a bijection from the classes with
rational representative `ν : D → Z_G(ν)` to the classes with rational representative `ν : D → G`.
The former are basic by `IsNewtonRepresentative.isBasic_of_toCentralizer`. -/
theorem bijOn_mapDomain_centralizer :
    Set.BijOn (AlgHom.TwistedConjClasses.mapDomain (frobenius E : Breve E →ₐ[E] Breve E)
        (Bialgebra.Quotient.mkBialgHom (R := E) (BialgHom.centralizerHopfIdeal ν).toIdeal))
      {y | IsNewtonRepresentative y ν.toCentralizer} {x | IsNewtonRepresentative x ν} := by
  have hmem (g : WithConv (H →ₐ[E] Breve E))
      (hg : g ∈ BialgHom.centralizerPointsSubgroup ν (.of E (Breve E))) :=
    (BialgHom.centralizerHopfIdeal ν).mem_range_mapDomain_mkBialgHom_iff.2
      ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).1 hg)
  have hq := Bialgebra.Quotient.mkBialgHom_surjective (R := E)
    (BialgHom.centralizerHopfIdeal ν).toIdeal
  have hrep (c) := ν.newtonHom_mapDomain_mkBialgHom_centralizer_eq_iff (c := c)
  refine ⟨fun y hy ↦ ?_, ?_, ?_⟩
  · simpa only [Set.mem_ofPred_eq, BialgHom.toCentralizer_comp_mkBialgHom] using
      IsNewtonRepresentative.mapDomain hy (Bialgebra.Quotient.mkBialgHom _)
  · rintro _ ⟨c, rfl, hc⟩ _ ⟨c', rfl, hc'⟩ h
    rw [AlgHom.TwistedConjClasses.mapDomain_mk, AlgHom.TwistedConjClasses.mapDomain_mk,
      MonoidHom.TwistedConjClasses.mk_eq_mk_iff] at h
    obtain ⟨g, hg⟩ := h
    obtain ⟨g, rfl⟩ := hmem g <|
      (BialgHom.mem_centralizerPointsSubgroup_iff_monoidAlgebraBaseChange_comp_eq ν g).2 <| by
        rw [← (hrep c').2 hc', ← newtonHom_mul_mul_mapValue_inv, hg, (hrep c).2 hc, (hrep c').2 hc']
    refine MonoidHom.TwistedConjClasses.mk_eq_mk_iff.2
      ⟨g, BialgHom.mapDomain_injective_of_surjective _ hq ?_⟩
    rw [map_mul, map_mul, map_inv, ← hg, BialgHom.mapDomain_mapValue_apply]
  · rintro _ ⟨b, rfl, hb⟩
    obtain ⟨c, rfl⟩ := hmem b (mem_centralizerPointsSubgroup_of_newtonHom_eq hb)
    exact ⟨_, ⟨c, rfl, (hrep c).1 hb⟩, AlgHom.TwistedConjClasses.mapDomain_mk ..⟩

variable {ν} in
/-- **Reduction of an element to the centralizer.** Let `ν : D → G` be a rational Newton
representative of the class of `b`. Then there is `g ∈ G(Breve E)` such that `g b σ(g)⁻¹` is the
image of an element `c` of `Z_G(ν)(Breve E)` whose Newton morphism is `ν : D → Z_G(ν)`. -/
theorem IsNewtonRepresentative.exists_mul_mul_mapValue_inv_eq_mapDomain
    {b : WithConv (H →ₐ[E] Breve E)}
    (hν : IsNewtonRepresentative (.mk _ b : KottwitzSet E H) ν) :
    ∃ (g : WithConv (H →ₐ[E] Breve E))
      (c : WithConv (H ⧸ (BialgHom.centralizerHopfIdeal ν).toIdeal →ₐ[E] Breve E)),
      g * b * (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) g)⁻¹ =
          BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom (R := E) _) c ∧
        newtonHom c = ν.toCentralizer.monoidAlgebraBaseChange (Breve E) := by
  obtain ⟨_, ⟨c, rfl, hc⟩, h⟩ := (bijOn_mapDomain_centralizer ν).surjOn hν
  rw [AlgHom.TwistedConjClasses.mapDomain_mk, MonoidHom.TwistedConjClasses.mk_eq_mk_iff] at h
  obtain ⟨g, hg⟩ := h
  exact ⟨g, c, hg, hc⟩

end Centralizer

/-! ### The general linear group -/

section GeneralLinear

attribute [local instance] Comodule.baseChange GeneralLinear.standardComodule

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {π : 𝒪[E]} {n : ℕ}

/-- The diagonal homomorphism whose weights are Newton slopes of the isocrystal attached to `b` and
the standard representation is a representative of the class of `b`. -/
private theorem isNewtonRepresentative_mk_diagonalCoordinateMap (hπ : Irreducible π)
    {b : WithConv (GeneralLinear.coordinateHopfAlgebra E n →ₐ[E] Breve E)} {s : Fin n → ℚ}
    (hs : (Comodule.semilinearEndOfPoint (Fin n → E) (frobenius E : Breve E →ₐ[E] Breve E)
      b).HasNewtonSlopes (algebraMap E (Breve E) π) s) :
    IsNewtonRepresentative (.mk _ b : KottwitzSet E (GeneralLinear.coordinateHopfAlgebra E n))
      (DiagonalizableGroup.diagonalCoordinateMap (Pi.basisFun E (Fin n)) (ofAdd ∘ s)) := by
  obtain ⟨e, r, a, hr, ha, he⟩ := LinearMap.hasNewtonSlopes_iff.1 hs
  -- `g` is the matrix which maps the basis `e` of slope vectors to the standard basis.
  let ε := TensorProduct.piScalarRight E (Breve E) (Breve E) (Fin n)
  let g := GeneralLinear.generalLinearToPoint (R := E) n
    (Matrix.GeneralLinearGroup.toLin.symm (.ofLinearEquiv (ε.symm.trans e.equivFun)))
  have hg (i : Fin n) : Comodule.endOfPoint (Fin n → E) g.ofConv (e i) = 1 ⊗ₜ Pi.single i 1 := by
    have hε : ε (1 ⊗ₜ Pi.single i 1) = Pi.single i 1 :=
      (LinearEquiv.symm_apply_eq _).1 (TensorProduct.piScalarRight_symm_single ..) |>.symm
    refine ε.injective ((LinearMap.congr_fun
      (GeneralLinear.piScalarRight_comp_endOfPoint E n g) (e i)).trans (Eq.trans ?_ hε.symm))
    ext j
    simp [g, ε, Pi.single_apply, eq_comm, -TensorProduct.piScalarRight_apply]
  refine isNewtonRepresentative_mk_iff.2 ⟨g, ?_⟩
  rw [← newtonHom_mul_mul_mapValue_inv]
  refine GeneralLinear.eq_monoidAlgebraBaseChange_diagonalCoordinateMap_iff.2 fun i ↦ ?_
  rw [Function.comp_apply, weightSpace_newtonHom _ hπ, ← hg i]
  exact LinearMap.map_mem_slopeSpace _ (Comodule.endOfPoint_semilinearEndOfPoint _ g b)
    (LinearMap.mem_slopeSpace_of_iterate_eq hr (ha i) (he i))

/-- **Diagonal representatives for `GL_n`.** For `b ∈ GL_n(Breve E)`, the diagonal homomorphism with
weights `s` is a rational representative of the class of `b` if and only if `s` is a tuple of Newton
slopes of `x ↦ b σ(x)`. -/
theorem isNewtonRepresentative_mk_diagonalCoordinateMap_iff (hπ : Irreducible π)
    {b : WithConv (GeneralLinear.coordinateHopfAlgebra E n →ₐ[E] Breve E)} {s : Fin n → ℚ} :
    IsNewtonRepresentative (.mk _ b : KottwitzSet E (GeneralLinear.coordinateHopfAlgebra E n))
      (DiagonalizableGroup.diagonalCoordinateMap (Pi.basisFun E (Fin n)) (ofAdd ∘ s)) ↔
    (Matrix.mulVecSemilinear (frobenius E : Breve E →+* Breve E)
      (GeneralLinear.pointToGeneralLinear n b : Matrix (Fin n) (Fin n) (Breve E))).HasNewtonSlopes
        (algebraMap E (Breve E) π) s := by
  rw [← AlgEquiv.toAlgHom_toRingHom]
  refine ⟨fun ⟨b', hb', h⟩ ↦ ?_, fun h ↦ isNewtonRepresentative_mk_diagonalCoordinateMap hπ
    ((GeneralLinear.hasNewtonSlopes_semilinearEndOfPoint_iff n).2 h)⟩
  -- The slopes of `b` are those of `b'`, for which the `i`-th standard basis vector has slope
  -- `s i`.
  have hbb' := congrArg (GeneralLinear.twistedConjClassesEquiv n _) hb'
  simp only [GeneralLinear.twistedConjClassesEquiv_mk, GeneralLinear.pointsMulEquiv_apply] at hbb'
  rw [← MonoidHom.TwistedConjClasses.hasNewtonSlopes_mk, ← hbb',
    MonoidHom.TwistedConjClasses.hasNewtonSlopes_mk,
    ← GeneralLinear.hasNewtonSlopes_semilinearEndOfPoint_iff]
  rw [GeneralLinear.eq_monoidAlgebraBaseChange_diagonalCoordinateMap_iff] at h
  simp only [Function.comp_apply, weightSpace_newtonHom b' hπ] at h
  obtain ⟨t, ⟨-, ht⟩, -⟩ := existsUnique_isNewtonVector_hasNewtonSlopes hπ
    (Φ := Comodule.semilinearEndOfPoint (Fin n → E) (frobenius E : Breve E →ₐ[E] Breve E) b')
    (Comodule.semilinearEndOfPoint_injective (frobenius E).injective b') rfl
  exact ht.of_forall_mem_slopeSpace (frobenius_valuation_eq (E := E))
    hπ.algebraMap_breve_ne_zero hπ.valuation_algebraMap_breve_lt_one.ne
    ((Pi.basisFun E (Fin n)).baseChange (Breve E)) (by simpa using h)

/-- **Every class in `B(GL_n)` has a rational Newton representative, and exactly one which is
diagonal with decreasing weights.** -/
theorem existsUnique_antitone_isNewtonRepresentative
    (x : KottwitzSet E (GeneralLinear.coordinateHopfAlgebra E n)) :
    ∃! s : Fin n → ℚ, Antitone s ∧ x.IsNewtonRepresentative
      (DiagonalizableGroup.diagonalCoordinateMap (Pi.basisFun E (Fin n)) (ofAdd ∘ s)) := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ x
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  simp only [isNewtonRepresentative_mk_diagonalCoordinateMap_iff hπ]
  obtain ⟨s, ⟨hs, hbs⟩, -⟩ := existsUnique_isNewtonVector_hasNewtonSlopes hπ
    (Φ := Matrix.mulVecSemilinear (frobenius E : Breve E →+* Breve E)
      (GeneralLinear.pointToGeneralLinear n b : Matrix (Fin n) (Fin n) (Breve E)))
    (Matrix.mulVecSemilinear_injective (frobenius E).injective
      (Matrix.mulVec_injective_of_isUnit (Units.isUnit _))) (Module.finrank_fin_fun _)
  exact ⟨s, ⟨hs.antitone, hbs⟩, fun t ⟨ht, hbt⟩ ↦
    hbt.eq_of_antitone (frobenius_valuation_eq (E := E))
    hπ.algebraMap_breve_ne_zero hπ.valuation_algebraMap_breve_lt_one.ne hbs ht hs.antitone⟩

/-- The diagonal homomorphism with integral weights `μ` is a representative of the class of the
diagonal matrix of the `π ^ μ i`. For `n = 2` and `μ = (1, 0)` this is the class with the Newton
slopes `1` and `0`. -/
theorem isNewtonRepresentative_mk_diagonal_zpow (hπ : Irreducible π) (μ : Fin n → ℤ)
    {b : WithConv (GeneralLinear.coordinateHopfAlgebra E n →ₐ[E] Breve E)}
    (hb : (GeneralLinear.pointToGeneralLinear n b : Matrix (Fin n) (Fin n) (Breve E)) =
      Matrix.diagonal fun i ↦ algebraMap E (Breve E) π ^ μ i) :
    IsNewtonRepresentative (.mk _ b : KottwitzSet E (GeneralLinear.coordinateHopfAlgebra E n))
      (DiagonalizableGroup.diagonalCoordinateMap (Pi.basisFun E (Fin n))
        fun i ↦ ofAdd (μ i : ℚ)) :=
  (isNewtonRepresentative_mk_diagonalCoordinateMap_iff hπ (s := fun i ↦ (μ i : ℚ))).2 <| by
    rw [hb]
    exact LinearMap.hasNewtonSlopes_mulVecSemilinear_diagonal_zpow _ _ μ

end GeneralLinear

end KottwitzSet

end TauCeti.MaxUnramifiedCompletion
