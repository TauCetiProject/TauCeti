/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.BelyiPair.Basic

import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# Isomorphisms of analytic Belyi pairs

An isomorphism of analytic Belyi pairs is a biholomorphism of their surfaces over the sphere
(`TauCeti.AnalyticBelyiPair.Iso`). It restricts to an isomorphism of the attached covers of
`ℂ ∖ {0, 1}`, so isomorphic pairs have the same degree and isomorphic monodromy triples, and the
permutation triple is a well-defined function of the isomorphism class of a pair of degree `n`
(`TauCeti.AnalyticBelyiPair.toIsoClass`). This is the map from analytic Belyi pairs to permutation
triples through which the analytic Riemann existence theorem for three-point covers compares the
two classifications.

## Main declarations

* `TauCeti.AnalyticBelyiPair.Iso`: isomorphisms of analytic Belyi pairs, with
  `TauCeti.AnalyticBelyiPair.Iso.restrict` the isomorphism of the attached covers of `ℂ ∖ {0, 1}`.
* `TauCeti.AnalyticBelyiPair.Iso.degree_eq` and
  `TauCeti.AnalyticBelyiPair.Iso.isoClass_monodromyTriple_eq`: isomorphic pairs have the same
  degree and isomorphic monodromy triples.
* `TauCeti.AnalyticBelyiPair.isoSetoid`, `TauCeti.AnalyticBelyiPair.toIsoClass`: isomorphism of
  pairs of degree `n`, and the permutation triple of an isomorphism class of such pairs.
* `TauCeti.AnalyticBelyiPair.Iso.eq_of_apply_eq`: an isomorphism of pairs is determined by the
  image of one point over `ℂ ∖ {0, 1}`.
* `TauCeti.AnalyticBelyiPair.Iso.natCard_le_degree`: there are finitely many isomorphisms of
  pairs `P ≅ Q`, at most the degree of `Q`.
* `TauCeti.AnalyticBelyiPair.toTopBranchedCoverIsoClass`: the induced map on isomorphism classes.
* `TauCeti.AnalyticBelyiPair.Iso.ofHomeomorph`: a homeomorphism over the sphere is an isomorphism
  of analytic Belyi pairs.
* `TauCeti.AnalyticBelyiPair.toTopBranchedCoverIsoClass_injective`: analytic Belyi pairs with
  isomorphic underlying topological branched covers are isomorphic.
* `TauCeti.AnalyticBelyiPair.isoOfDegreeEqOne`,
  `TauCeti.AnalyticBelyiPair.degree_β_eq_one_iff_nonempty_iso`: pairs of degree one are isomorphic
  to each other and to the trivial pair.
-/

public noncomputable section

open Function OnePoint Set Topology

open scoped Manifold

universe u

namespace TauCeti

open RiemannSurface ThricePuncturedSphere

open scoped ContDiff in
/-- An **isomorphism of analytic Belyi pairs** `P ≅ Q`: a biholomorphism of the Riemann surfaces
`P.X ≃ Q.X` lying over the Riemann sphere, that is, carrying the Belyi map of `Q` back to the
Belyi map of `P`. -/
structure AnalyticBelyiPair.Iso (P Q : AnalyticBelyiPair.{u}) : Type u where
  /-- The underlying biholomorphism of Riemann surfaces. -/
  toDiffeomorph : P.X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.X
  /-- The biholomorphism lies over the Riemann sphere. -/
  β_toDiffeomorph : ∀ x, Q.β (toDiffeomorph x) = P.β x

namespace AnalyticBelyiPair.Iso

variable {P Q R : AnalyticBelyiPair.{u}}

instance : EquivLike (P.Iso Q) P.X Q.X where
  coe e := e.toDiffeomorph
  inv e := e.toDiffeomorph.symm
  left_inv e := e.toDiffeomorph.symm_apply_apply
  right_inv e := e.toDiffeomorph.apply_symm_apply
  coe_injective' e e' h _ := by
    obtain ⟨f, _⟩ := e
    obtain ⟨f', _⟩ := e'
    congr
    exact Diffeomorph.coeFn_injective h

@[simp]
theorem coe_toDiffeomorph (e : P.Iso Q) : ⇑e.toDiffeomorph = e :=
  (rfl)

@[ext]
theorem ext {e e' : P.Iso Q} (h : ∀ x, e x = e' x) : e = e' :=
  DFunLike.ext _ _ h

/-- An isomorphism of analytic Belyi pairs lies over the Riemann sphere. -/
@[simp]
theorem β_apply (e : P.Iso Q) (x : P.X) : Q.β (e x) = P.β x :=
  e.β_toDiffeomorph x

/-- An isomorphism of analytic Belyi pairs lies over the Riemann sphere. -/
theorem β_comp (e : P.Iso Q) : Q.β ∘ e = P.β :=
  funext e.β_apply

/-- The identity isomorphism of an analytic Belyi pair. -/
@[refl]
protected def refl (P : AnalyticBelyiPair.{u}) : P.Iso P where
  toDiffeomorph := .refl _ _ _
  β_toDiffeomorph _ := rfl

/-- The inverse of an isomorphism of analytic Belyi pairs. -/
@[symm]
protected def symm (e : P.Iso Q) : Q.Iso P where
  toDiffeomorph := e.toDiffeomorph.symm
  β_toDiffeomorph y := by
    rw [← e.β_toDiffeomorph, Diffeomorph.apply_symm_apply]

/-- The composite of two isomorphisms of analytic Belyi pairs. -/
@[trans]
protected def trans (e : P.Iso Q) (e' : Q.Iso R) : P.Iso R where
  toDiffeomorph := e.toDiffeomorph.trans e'.toDiffeomorph
  β_toDiffeomorph x := by
    simp

@[simp]
theorem refl_apply (x : P.X) : Iso.refl P x = x :=
  (rfl)

@[simp]
theorem trans_apply (e : P.Iso Q) (e' : Q.Iso R) (x : P.X) : e.trans e' x = e' (e x) :=
  (rfl)

@[simp]
theorem symm_apply_apply (e : P.Iso Q) (x : P.X) : e.symm (e x) = x :=
  e.toDiffeomorph.symm_apply_apply x

@[simp]
theorem apply_symm_apply (e : P.Iso Q) (y : Q.X) : e (e.symm y) = y :=
  e.toDiffeomorph.apply_symm_apply y

@[simp]
theorem symm_symm (e : P.Iso Q) : e.symm.symm = e :=
  ext fun _ ↦ rfl

theorem trans_assoc (e : P.Iso Q) (e' : Q.Iso R) {S : AnalyticBelyiPair.{u}} (e'' : R.Iso S) :
    (e.trans e').trans e'' = e.trans (e'.trans e'') :=
  ext fun _ ↦ by simp

@[simp]
theorem trans_refl (e : P.Iso Q) : e.trans (.refl Q) = e :=
  ext fun _ ↦ by simp

@[simp]
theorem refl_trans (e : P.Iso Q) : (Iso.refl P).trans e = e :=
  ext fun _ ↦ by simp

@[simp]
theorem self_trans_symm (e : P.Iso Q) : e.trans e.symm = .refl P :=
  ext fun _ ↦ by simp

@[simp]
theorem symm_trans_self (e : P.Iso Q) : e.symm.trans e = .refl Q :=
  ext fun _ ↦ by simp

/-- The homeomorphism of Riemann surfaces underlying an isomorphism of analytic Belyi pairs. -/
def toHomeomorph (e : P.Iso Q) : P.X ≃ₜ Q.X :=
  e.toDiffeomorph.toHomeomorph

@[simp]
theorem coe_toHomeomorph (e : P.Iso Q) : ⇑e.toHomeomorph = e :=
  (rfl)

/-- The inverse of the underlying homeomorphism acts as the inverse isomorphism. -/
@[simp] theorem coe_toHomeomorph_symm (e : P.Iso Q) : ⇑e.toHomeomorph.symm = e.symm :=
  Diffeomorph.coe_toHomeomorph_symm e.toDiffeomorph

/-- **A homeomorphism over the sphere is an isomorphism of analytic Belyi pairs**: it is
holomorphic by `TauCeti.AnalyticBelyiPair.mdifferentiable_of_β`, hence so is its inverse. -/
def ofHomeomorph (e : P.X ≃ₜ Q.X) (he : ∀ x, Q.β (e x) = P.β x) : P.Iso Q where
  toDiffeomorph :=
    have hf := mdifferentiable_of_β e.continuous he
    { toEquiv := e.toEquiv
      contMDiff_toFun := hf.contMDiff
      contMDiff_invFun := (e.mdifferentiable_symm hf).contMDiff }
  β_toDiffeomorph := he

@[simp]
theorem coe_ofHomeomorph (e : P.X ≃ₜ Q.X) (he : ∀ x, Q.β (e x) = P.β x) :
    ⇑(ofHomeomorph e he) = e :=
  (rfl)

/-- The isomorphism of covers of `ℂ ∖ {0, 1}` underlying an isomorphism of analytic Belyi pairs:
its restriction to the points over the thrice-punctured sphere, which commutes with the restricted
Belyi maps (`TauCeti.AnalyticBelyiPair.Iso.restrict_restrict`). -/
def restrict (e : P.Iso Q) : P.β ⁻¹' range toOnePoint ≃ₜ Q.β ⁻¹' range toOnePoint :=
  e.toHomeomorph.subtype fun x ↦ by simp

@[simp]
theorem coe_restrict_apply (e : P.Iso Q) (x : P.β ⁻¹' range toOnePoint) :
    (e.restrict x : Q.X) = e x :=
  (rfl)

/-- The restriction of an isomorphism of analytic Belyi pairs is a map of covers over
`ℂ ∖ {0, 1}`. -/
@[simp]
theorem restrict_restrict (e : P.Iso Q) (x : P.β ⁻¹' range toOnePoint) :
    Q.restrict (e.restrict x) = P.restrict x := by
  apply isOpenEmbedding_toOnePoint.injective
  simp only [toOnePoint_apply, coe_restrict_apply, AnalyticBelyiPair.coe_restrict_apply, β_apply]

/-- The restriction of an isomorphism of analytic Belyi pairs is a map of covers over
`ℂ ∖ {0, 1}`. -/
theorem restrict_comp_restrict (e : P.Iso Q) : Q.restrict ∘ e.restrict = P.restrict :=
  funext e.restrict_restrict

/-- **Isomorphic analytic Belyi pairs have the same degree.** -/
theorem degree_eq (e : P.Iso Q) : degree P.β = degree Q.β := by
  rw [← P.ncard_restrict_preimage_singleton basePt, ← Q.ncard_restrict_preimage_singleton basePt,
    ← e.restrict_comp_restrict, preimage_comp, ncard_preimage_of_injective_subset_range
      e.restrict.injective (by simp [e.restrict.surjective.range_eq])]

/-- An isomorphism of analytic Belyi pairs is an isomorphism of their underlying topological
branched covers. -/
def toTopBranchedCover (e : P.Iso Q) {n : ℕ} (hP : degree P.β = n) :
    TopBranchedCover.Iso (P.toTopBranchedCover hP)
      (Q.toTopBranchedCover (e.degree_eq.symm.trans hP)) where
  toHomeomorph := e.toHomeomorph
  π_apply := e.β_apply

/-- The homeomorphism underlying the induced isomorphism of topological branched covers is the
homeomorphism underlying the isomorphism of analytic Belyi pairs. -/
@[simp]
theorem toTopBranchedCover_toHomeomorph (e : P.Iso Q) {n : ℕ} (hP : degree P.β = n) :
    (e.toTopBranchedCover hP).toHomeomorph = e.toHomeomorph := (rfl)

/-- Isomorphic analytic Belyi pairs have the same ramification partitions over `0`, `1` and `∞`. -/
theorem ramificationPartitions_eq (e : P.Iso Q) :
    P.ramificationPartitions = Q.ramificationPartitions := by
  rw [← P.ramificationPartitions_toTopBranchedCover rfl,
    ← Q.ramificationPartitions_toTopBranchedCover e.degree_eq.symm]
  exact (e.toTopBranchedCover rfl).ramificationPartitions_eq

/-- **Isomorphic analytic Belyi pairs have isomorphic monodromy triples**, whatever the
numberings of the fibres over `1/2`. -/
theorem isoClass_monodromyTriple_eq {n : ℕ} (e : P.Iso Q) (ν : P.restrict ⁻¹' {basePt} ≃ Fin n)
    (ν' : Q.restrict ⁻¹' {basePt} ≃ Fin n) :
    PermutationTriple.IsoClass.mk (Q.isCoveringMap_restrict.monodromyTriple ν') =
      PermutationTriple.IsoClass.mk (P.isCoveringMap_restrict.monodromyTriple ν) :=
  P.isCoveringMap_restrict.isoClass_monodromyTriple_eq_of_homeomorph ν
    Q.isCoveringMap_restrict ν' e.restrict e.restrict_comp_restrict

/-! ### Rigidity and finiteness of isomorphisms -/

/-- **An isomorphism of analytic Belyi pairs is determined by the image of one point** over
`ℂ ∖ {0, 1}`. -/
theorem eq_of_apply_eq {e e' : P.Iso Q} (x : P.β ⁻¹' range toOnePoint) (h : e x = e' x) :
    e = e' := by
  -- The restrictions are lifts of the same map through the connected cover attached to `Q`, and
  -- the points over `ℂ ∖ {0, 1}` are dense in `P.X`.
  have hres : ⇑e.restrict = e'.restrict :=
    Q.isCoveringMap_restrict.eq_of_comp_eq e.restrict.continuous e'.restrict.continuous
      (by rw [e.restrict_comp_restrict, e'.restrict_comp_restrict]) x (Subtype.ext h)
  apply ext
  intro y
  refine congrFun (Continuous.ext_on (P.toTopBranchedCover rfl).dense_preimage_range
    e.toHomeomorph.continuous e'.toHomeomorph.continuous fun z hz ↦ ?_) y
  exact congrArg Subtype.val (congrFun hres ⟨z, hz⟩)

/-- Evaluation at a point of the fibre over `1/2` embeds the isomorphisms `P ≅ Q` into the fibre
of `Q` over `1/2`. -/
private theorem exists_injective_restrict_preimage_basePt :
    ∃ f : P.Iso Q → Q.restrict ⁻¹' {basePt}, Injective f := by
  obtain ⟨x, hx⟩ : (P.restrict ⁻¹' {basePt}).Nonempty := by
    rw [← ncard_pos (P.finite_restrict_preimage_singleton basePt),
      P.ncard_restrict_preimage_singleton]
    exact degree_pos (f := P.β)
  refine ⟨fun e ↦ ⟨e.restrict x, by simpa using hx⟩, fun e e' h ↦ eq_of_apply_eq x ?_⟩
  simpa using congrArg (fun y : Q.restrict ⁻¹' {basePt} ↦ (y : Q.X)) h

/-- There are only finitely many isomorphisms between two analytic Belyi pairs. -/
instance : Finite (P.Iso Q) :=
  have := (Q.finite_restrict_preimage_singleton basePt).to_subtype
  let ⟨_, hf⟩ := exists_injective_restrict_preimage_basePt (P := P) (Q := Q)
  .of_injective _ hf

/-- **There are at most as many isomorphisms between two analytic Belyi pairs as the degree.** -/
theorem natCard_le_degree : Nat.card (P.Iso Q) ≤ degree Q.β := by
  have := (Q.finite_restrict_preimage_singleton basePt).to_subtype
  obtain ⟨f, hf⟩ := exists_injective_restrict_preimage_basePt (P := P) (Q := Q)
  rw [← Q.ncard_restrict_preimage_singleton basePt, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f hf

end AnalyticBelyiPair.Iso

/-! ### Isomorphism classes of analytic Belyi pairs -/

namespace AnalyticBelyiPair

/-- Isomorphism of analytic Belyi pairs of degree `n`, as an equivalence relation. -/
def isoSetoid (n : ℕ) : Setoid {P : AnalyticBelyiPair.{u} // degree P.β = n} where
  r P Q := Nonempty (P.val.Iso Q.val)
  iseqv := ⟨fun P ↦ ⟨Iso.refl P.val⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ ↦ ⟨e.trans e'⟩⟩

theorem isoSetoid_r {n : ℕ} {P Q : {P : AnalyticBelyiPair.{u} // degree P.β = n}} :
    (isoSetoid n).r P Q ↔ Nonempty (P.val.Iso Q.val) :=
  Iff.rfl

/-- **The permutation triple of an isomorphism class of analytic Belyi pairs** of degree `n`: the
isomorphism class of the monodromy triple of any representative, for any numbering of its fibre
over `1/2` (`TauCeti.AnalyticBelyiPair.toIsoClass_mk`). It is well defined because isomorphic
pairs have isomorphic monodromy triples
(`TauCeti.AnalyticBelyiPair.Iso.isoClass_monodromyTriple_eq`). -/
def toIsoClass (n : ℕ) : Quotient (isoSetoid.{u} n) → PermutationTriple.IsoClass n :=
  Quotient.lift
    (fun P ↦ .mk (P.val.isCoveringMap_restrict.monodromyTriple
      ((P.val.nonempty_restrict_preimage_singleton_equiv basePt).some.trans (finCongr P.property))))
    fun _ _ ⟨e⟩ ↦ (e.isoClass_monodromyTriple_eq _ _).symm

/-- **The topological branched cover of an isomorphism class of analytic Belyi pairs.** This is
the analytic-to-topological map in the classification of Belyi pairs: it forgets the complex
structure and retains the same map to the sphere. -/
def toTopBranchedCoverIsoClass (n : ℕ) : Quotient (isoSetoid.{u} n) → TopBranchedCover.IsoClass n :=
  Quotient.lift (fun P ↦ TopBranchedCover.IsoClass.mk (P.val.toTopBranchedCover P.property))
    fun _ _ ⟨e⟩ ↦ TopBranchedCover.IsoClass.mk_eq_mk_iff.2 ⟨e.toTopBranchedCover _⟩

/-- The topological branched-cover class of a pair is represented by its underlying topological
branched cover. -/
@[simp] theorem toTopBranchedCoverIsoClass_mk {n : ℕ}
    (P : {P : AnalyticBelyiPair.{u} // degree P.β = n}) :
    toTopBranchedCoverIsoClass n ⟦P⟧ =
      TopBranchedCover.IsoClass.mk (P.val.toTopBranchedCover P.property) := (rfl)

/-- **Analytic Belyi pairs are determined by their underlying topological branched covers**: two
analytic Belyi pairs of degree `n` whose topological branched covers are isomorphic are isomorphic,
since a homeomorphism over the sphere is holomorphic (`TauCeti.AnalyticBelyiPair.Iso.ofHomeomorph`).
-/
theorem toTopBranchedCoverIsoClass_injective (n : ℕ) :
    Injective (toTopBranchedCoverIsoClass.{u} n) := by
  rintro ⟨P⟩ ⟨Q⟩ h
  obtain ⟨e⟩ := TopBranchedCover.IsoClass.mk_eq_mk_iff.1 h
  exact Quotient.sound ⟨.ofHomeomorph e.toHomeomorph e.π_apply⟩

/-- The permutation triple of the class of an analytic Belyi pair of degree `n` is the class of
its monodromy triple, for any numbering of the fibre over `1/2`. -/
theorem toIsoClass_mk {n : ℕ} (P : {P : AnalyticBelyiPair.{u} // degree P.β = n})
    (ν : P.val.restrict ⁻¹' {basePt} ≃ Fin n) :
    toIsoClass n ⟦P⟧ = .mk (P.val.isCoveringMap_restrict.monodromyTriple ν) := by
  rw [toIsoClass, Quotient.lift_mk]
  exact P.val.isCoveringMap_restrict.isoClass_monodromyTriple_eq _ _

/-- The ordered triple of ramification partitions over `0`, `1` and `∞` on `isoSetoid`. -/
def isoClassRamificationPartitions (n : ℕ) :
    Quotient (isoSetoid.{u} n) → Multiset ℕ × Multiset ℕ × Multiset ℕ :=
  Quotient.lift (fun P ↦ P.val.ramificationPartitions) fun _ _ ⟨e⟩ ↦ e.ramificationPartitions_eq

/-- Evaluating `isoClassRamificationPartitions` on `⟦P⟧` gives `P.val.ramificationPartitions`. -/
@[simp] theorem isoClassRamificationPartitions_mk {n : ℕ}
    (P : {P : AnalyticBelyiPair.{u} // degree P.β = n}) :
    isoClassRamificationPartitions n ⟦P⟧ = P.val.ramificationPartitions := (rfl)

/-- Forgetting the complex structure preserves the ramification partitions over `0`, `1` and `∞`. -/
@[simp] theorem ramificationPartitions_toTopBranchedCoverIsoClass {n : ℕ}
    (P : Quotient (isoSetoid.{u} n)) :
    (toTopBranchedCoverIsoClass n P).ramificationPartitions = isoClassRamificationPartitions n P :=
  Quotient.inductionOn P fun _ ↦ by simp

/-! ### Pairs of degree one -/

/-- **Analytic Belyi pairs of degree one are isomorphic**: each Belyi map is then a biholomorphism
onto the sphere. -/
def isoOfDegreeEqOne {P Q : AnalyticBelyiPair.{u}} (hP : degree P.β = 1)
    (hQ : degree Q.β = 1) : P.Iso Q where
  toDiffeomorph := (biholomorphOfDegreeEqOne P.β hP).trans (biholomorphOfDegreeEqOne Q.β hQ).symm
  β_toDiffeomorph x := by
    have h := (biholomorphOfDegreeEqOne Q.β hQ).apply_symm_apply (P.β x)
    rw [biholomorphOfDegreeEqOne_toFun] at h
    simpa only [Diffeomorph.coe_trans, comp_apply, biholomorphOfDegreeEqOne_toFun] using h

/-- **An analytic Belyi pair has degree one exactly when it is trivial**, that is, isomorphic to
the identity of the sphere. -/
theorem degree_β_eq_one_iff_nonempty_iso {P : AnalyticBelyiPair.{0}} :
    degree P.β = 1 ↔ Nonempty (P.Iso (pow one_ne_zero)) :=
  ⟨fun h ↦ ⟨isoOfDegreeEqOne h (degree_β_pow one_ne_zero)⟩,
    fun ⟨e⟩ ↦ e.degree_eq.trans (degree_β_pow one_ne_zero)⟩

/-- There is at most one isomorphism class of analytic Belyi pairs of degree one. -/
instance : Subsingleton (Quotient (isoSetoid.{u} 1)) :=
  ⟨Quotient.ind₂ fun P Q ↦ Quotient.sound (isoSetoid_r.2 ⟨isoOfDegreeEqOne P.property Q.property⟩)⟩

/-- The class of the trivial pair is the only isomorphism class of analytic Belyi pairs of degree
one. -/
instance : Unique (Quotient (isoSetoid.{0} 1)) where
  default := ⟦⟨pow one_ne_zero, degree_β_pow one_ne_zero⟩⟧
  uniq _ := Subsingleton.elim _ _

end AnalyticBelyiPair

end TauCeti
